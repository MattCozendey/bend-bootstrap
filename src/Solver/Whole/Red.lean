import Solver.Sound.Numbers
import Solver.Fill
import Solver.Generated.Whole

-- Red
-- ===
--
-- reds!, vals and Code of src/Solver/Sound (as wreds!, wvals and Whole) for the defs of wholeVersion. theoryVersion is the
-- smaller book, that of Proven alone: proven_is_well_typed asks for no law of the program.

open Quan Term

-- wholeVersion holds copies of defs that theoryVersion and the reader have: they are the same defs
run_cmd do
  let bad := ((theoryVersion ++ reader).filter fun d => wholeVersion.any fun e => e.k == d.k && !(e.T == d.T && e.v == d.v && e.o == d.o)).map (·.k)
  unless bad.isEmpty do throwError "other defs: {bad}"

namespace Sound

class Whole (B : Book) : Prop extends Code B where
  whole : Contains B wholeVersion

theorem holds_whole [Whole B] (i : Nat) (h : wholeVersion[i]? = some d) (ht : Holds B tb) : Holds B (d :: tb) := by
  intro e he
  rcases List.mem_cons.1 he with rfl | he
  · have := Whole.whole (B := B) e (List.mem_of_getElem? h)
    exact ⟨this, (Code.lv (B := B)).1 _ _ this⟩
  · exact ht e he

end Sound

namespace WRed
open Lean Meta Elab Command Red

def table : Std.HashMap String _root_.Term := wholeVersion.foldl (fun m d => if Red.isType d then m else m.insert d.k d.v) {}

partial def ev (keep : List String) (tr : Bool) : _root_.Term → List _root_.Arg → M (Option _root_.Term)
  | .App q f x, xs =>
    if tr && !(takes (unspine f []).1) then pure (some (spine (.App q f x) xs)) else ev keep tr f ((q, x) :: xs)
  | .Lam _ f, (_, x) :: xs => ev keep tr (inst f x) xs
  | .Prj h, (q, x) :: xs => do
    match ← ev keep false x [] with
    | some (.Tup r a b) => ev keep tr h ((Quan.fld r q, a) :: (q, b) :: xs)
    | _ => pure (if tr then none else some (spine (.App q (.Prj h) x) xs))
  | .Mat k h m, (q, x) :: xs => do
    match ← ev keep false x [] with
    | some (.Lab j) => if j = k then ev keep tr h xs else ev keep tr m ((q, .Lab j) :: xs)
    | _ => pure (if tr then none else some (spine (.App q (.Mat k h m) x) xs))
  | .Ref k, xs => do
    if tr then return some (spine (.Ref k) xs)
    if keep.contains k then return some (spine (.Ref k) xs)
    let some v := table[k]? | return some (spine (.Ref k) xs)
    let used ← get
    match ← ev keep true v xs with
    | some t => modify (fun l => if l.contains k then l else k :: l); ev keep false t []
    | none => set used; return some (spine (.Ref k) xs)
  | t, xs => pure (if tr && takes t then none else some (spine t xs))

partial def nf (keep : List String) (t : _root_.Term) : M _root_.Term := do
  match (← ev keep false t []).getD t with
  | .All q A B => return .All q (← nf keep A) (← nf keep B)
  | .App q f x => return .App q (← nf keep f) (← nf keep x)
  | .Sig q A B => return .Sig q (← nf keep A) (← nf keep B)
  | .Tup q a b => return .Tup q (← nf keep a) (← nf keep b)
  | .Eql a b T => return .Eql (← nf keep a) (← nf keep b) (← nf keep T)
  | .Typ a => return .Typ (← nf keep a)
  | u => return u

def prove (keep : List String) (a : _root_.Term) : MetaM (_root_.Term × (Expr → MetaM Expr) × Expr) := do
  let (b, used) := (nf keep a).run []
  let ds := wholeVersion.map (·.k)
  let mut tb := mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``Def)
  let mut is : List (Nat × Expr) := []
  for k in used do
    let some i := ds.findIdx? (· == k) | throwError "no def {k}"
    let d := Lean.mkConst (.str .anonymous s!"wholeVersion.{k}")
    tb := mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``Def) d tb
    is := is ++ [(i, d)]
  let is' := is
  let holds (B : Expr) : MetaM Expr := do
    let mut p := mkApp (mkConst ``Sound.holds_nil) B
    let mut l := mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``Def)
    for (i, d) in is' do
      let h ← mkEqRefl (← mkAppM ``Option.some #[d])
      p ← mkAppOptM ``Sound.holds_whole #[some B, some d, some l, none, some (mkNatLit i), some h, some p]
      l := mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``Def) d l
    return p
  return (b, holds, tb)

def add (name : Name) (keep : List String) (a : _root_.Term) : MetaM Unit := do
  let fv := free a
  let r (i : Nat) := (fv.findIdx? (· == i)).getD 0
  let a := _root_.Term.ren r a
  let (b, holds, tb) ← prove keep a
  let nfE := mkApp3 (mkConst ``Sound.nf) tb (mkNatLit 100) (toExpr a)
  let hn := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``_root_.Term) (toExpr b)
  addDecl (.thmDecl { name := name ++ `nf, levelParams := [], type := ← mkEq nfE (toExpr b), value := hn })
  withLocalDecl `B .implicit (mkConst ``Book) fun B => do
  withLocalDecl `c .instImplicit (← mkAppM ``Sound.Whole #[B]) fun c => do
    let Q := mkApp (mkConst ``Sound.Qt) B
    let decls := (Array.range fv.length).map fun i => (Name.mkSimple s!"x{i}", fun (_ : Array Expr) => pure Q)
    withLocalDeclsD decls fun xs => do
      let l ← mkListLit Q xs.toList
      let ty ← mkEq (← Red.den B xs a) (← Red.den B xs b)
      let p ← mkAppOptM ``Sound.den_red #[some B, some tb, some (mkNatLit 100), some (toExpr a), some (toExpr b),
        some (← holds B), some (mkConst (name ++ `nf)), some l]
      addDecl (.thmDecl { name, levelParams := [], type := ← mkForallFVars (#[B, c] ++ xs) ty,
                          value := ← mkLambdaFVars (#[B, c] ++ xs) p })

syntax "wreds! " ident (ppSpace term:max)? " := " term : command
def addReds (name : Ident) (keep : Option Lean.Term) (ts : Lean.Term) : CommandElabM Unit := liftTermElabM do
  let ts ← Elab.Term.elabTermEnsuringType ts (toTypeExpr (List (String × _root_.Term)))
  Elab.Term.synthesizeSyntheticMVarsNoPostponing
  let ts ← evalTerms (← instantiateMVars ts)
  let keep ← match keep with
    | none => pure []
    | some k => do
      let k ← Elab.Term.elabTermEnsuringType k (toTypeExpr (List String))
      Elab.Term.synthesizeSyntheticMVarsNoPostponing
      evalStrings (← instantiateMVars k)
  for (k, a) in ts do
    add (name.getId ++ Name.mkSimple k) keep a
elab_rules : command
  | `(wreds! $n:ident := $t) => addReds n none t
  | `(wreds! $n:ident $k:term := $t) => addReds n (some k) t

elab "wvals " name:ident " := " t:term : command => liftTermElabM do
  let t ← Elab.Term.elabTermEnsuringType t (mkConst ``_root_.Term)
  Elab.Term.synthesizeSyntheticMVarsNoPostponing
  let T ← evalTerm (← instantiateMVars t)
  let (.Ref k, _) := unspine T [] | throwError "no type"
  let ds := wholeVersion
  let some (i, d) := (ds.zipIdx.map fun (d, i) => (i, d)).find? (·.2.k == k) | throwError "no def"
  let some (j, a) := (ds.zipIdx.map fun (d, i) => (i, d)).find? (·.2.k == k ++ ".arms") | throwError "no arms"
  let arms := Sound.armsOf [d] [a] T
  let c (k : String) := Lean.mkConst (.str .anonymous s!"wholeVersion.{k}")
  let D := mkConst ``Def
  let ty ← mkListLit D [c k]
  let tb ← mkListLit D [c (k ++ ".arms")]
  let armsN := name.getId ++ `arms
  let armsT ← mkAppM ``List #[← mkAppM ``Prod #[mkConst ``String, mkConst ``_root_.Term]]
  addAndCompile (.defnDecl { name := armsN, levelParams := [], type := armsT, value := toExpr arms, hints := .abbrev, safety := .safe })
  enableRealizationsForConst armsN
  let chk := mkApp4 (mkConst ``Sound.isArms) ty tb (toExpr T) (mkConst armsN)
  addDecl (.thmDecl { name := name.getId ++ `chk, levelParams := [], type := ← mkEq chk (mkConst ``Bool.true),
                      value := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true) })
  withLocalDecl `B .implicit (mkConst ``Book) fun B => do
  withLocalDecl `c .instImplicit (← mkAppM ``Sound.Whole #[B]) fun cd => do
  withLocalDecl `w .implicit (mkConst ``_root_.Term) fun w => do
  withLocalDecl `l .implicit (← mkAppM ``List #[mkApp (mkConst ``Sound.Qt) B]) fun l => do
    let nil := mkApp (mkConst ``List.nil [Level.zero]) D
    let h (i : Nat) (d l p : Expr) : MetaM Expr := do
      mkAppOptM ``Sound.holds_whole #[some B, some d, some l, none, some (mkNatLit i), some (← mkEqRefl (← mkAppM ``Option.some #[d])), some p]
    let p1 ← h j (c (k ++ ".arms")) nil (mkApp (mkConst ``Sound.holds_nil) B)
    let p2 ← h i (c k) nil (mkApp (mkConst ``Sound.holds_nil) B)
    let p ← mkAppOptM ``Sound.type_iff #[none, none, some l, some w, some ty, some tb, some (toExpr T), some (mkConst armsN), some p2, some p1, some (mkConst (name.getId ++ `chk))]
    addDecl (.thmDecl { name := name.getId ++ `iff, levelParams := [], type := ← mkForallFVars #[B, cd, w, l] (← instantiateMVars (← inferType p)),
                        value := ← mkLambdaFVars #[B, cd, w, l] p })
end WRed

-- a short form of a term, to write lemmas from: q marks the quantity of an argument, the number of a variable is as in Var
def natOfF : Term → Option Nat
  | Tup .Q1 (Lab "Zero") (Lab "()") => some 0
  | Tup .Q1 (Lab "Succ") (Tup .Q1 t (Lab "()")) => (natOfF t).map (· + 1)
  | _ => none
def fieldsOf : Term → Option (List Term)
  | Lab "()" => some []
  | Tup .Q1 a b => (fieldsOf b).map (a :: ·)
  | _ => none
def qs : Quan → String
  | Q0 => "0" | Q1 => "" | Q2 => "2"
partial def short (t : Term) : String :=
  match natOfF t with
  | some n => s!"{n}n"
  | none => match t with
    | Tup .Q1 (Lab k) b => match fieldsOf b with
      | some fs => k ++ "{" ++ ", ".intercalate (fs.map short) ++ "}"
      | none => s!"(#{k}, {short b})"
    | App .. =>
      let (f, xs) := unspine t []
      short f ++ "(" ++ ", ".intercalate (xs.map fun (q, x) => qs q ++ (if q == Q1 then "" else ":") ++ short x) ++ ")"
    | Var i => s!"v{i}"
    | Ref k => k
    | Lab k => "#" ++ k
    | Enu ks => s!"Enu{ks}"
    | All q a b => s!"@{qs q} {short a} -> {short b}"
    | Sig q a b => s!"Sig{qs q} {short a} & {short b}"
    | Lam q f => s!"(λ{qs q} {short f})"
    | Eql a b T => "{" ++ short a ++ " == " ++ short b ++ " : " ++ short T ++ "}"
    | Tup q a b => s!"({qs q}{short a}, {short b})"
    | Typ q => s!"*{short q}"
    | Prj h => s!"Prj({short h})"
    | Mat k h m => s!"[{k}: {short h}; {short m}]"
    | _ => "?"
def showTerm (keep : List String) (t : Term) : IO Unit := IO.println (short ((WRed.nf keep t).run [] |>.1))
