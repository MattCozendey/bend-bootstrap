import Lean
import Joining
import Solver.scripts.Lean.Version

-- Norm
-- ====
--
-- An evaluator of kernel terms, open ones too, that Lean's kernel runs: nf tb n t is a term that t
-- reduces to, with the defs of the table tb, in any book that has them (nf_sound). A call unfolds only
-- when its case tree takes the whole walk, as the kernel's does, so a call on a variable stays. By
-- conv_sub each instance of the open terms converts too (red), and that is how Bend code is run on
-- constructors with unknown parts: red_eq gives the equation in Qt, terms up to conversion.

open Quan Term

namespace Sound

-- a def's body, by its name
def body (tb : List Def) (k : String) : Option Term := (tb.find? (·.k == k)).map (·.v)

-- t on the spine xs, reduced at its head; in a case tree (tr), some leaf of it when xs takes the whole
-- walk, and none else
def ev (tb : List Def) : Nat → Bool → Term → List Arg → Option Term
  | 0, tr, t, xs => if tr then none else some (spine t xs)
  | n + 1, tr, App q f x, xs =>
    if tr && !(takes (unspine f []).1) then some (spine (App q f x) xs) else ev tb n tr f ((q, x) :: xs)
  | n + 1, tr, Lam p f, xs =>
    match xs with
    | (_, x) :: xs => ev tb n tr (inst f x) xs
    | [] => if tr then none else some (Lam p f)
  | n + 1, tr, Prj h, xs =>
    match xs with
    | (q, x) :: xs =>
      match ev tb n false x [] with
      | some (Tup r a b) => ev tb n tr h ((Quan.fld r q, a) :: (q, b) :: xs)
      | _ => if tr then none else some (spine (App q (Prj h) x) xs)
    | [] => if tr then none else some (Prj h)
  | n + 1, tr, Mat k h m, xs =>
    match xs with
    | (q, x) :: xs =>
      match ev tb n false x [] with
      | some (Lab j) => if j = k then ev tb n tr h xs else ev tb n tr m ((q, Lab j) :: xs)
      | _ => if tr then none else some (spine (App q (Mat k h m) x) xs)
    | [] => if tr then none else some (Mat k h m)
  | n + 1, tr, Ref k, xs =>
    if tr then some (spine (Ref k) xs)
    else match body tb k with
      | some v =>
        match ev tb n true v xs with
        | some t => ev tb n false t []
        | none => some (spine (Ref k) xs)
      | none => some (spine (Ref k) xs)
  | _ + 1, tr, t, xs => if tr && takes t then none else some (spine t xs)

-- t, reduced in each part, as far as n goes
def nf (tb : List Def) : Nat → Term → Term
  | 0, t => t
  | n + 1, t =>
    match (ev tb 400 false t []).getD t with
    | All q A B => All q (nf tb n A) (nf tb n B)
    | App q f x => App q (nf tb n f) (nf tb n x)
    | Sig q A B => Sig q (nf tb n A) (nf tb n B)
    | Tup q a b => Tup q (nf tb n a) (nf tb n b)
    | Eql a b T => Eql (nf tb n a) (nf tb n b) (nf tb n T)
    | Typ a => Typ (nf tb n a)
    | u => u

-- the defs of tb are in the book, and closed
def Holds (B : Book) (tb : List Def) : Prop := ∀ d ∈ tb, Book.get B d.k = some d ∧ Term.Closed d.v

theorem ev_sound (hb : Holds B tb) : ∀ {n tr t xs u}, ev tb n tr t xs = some u → Pars B (spine t xs) u := by
  intro n
  have S {a b : Term} {xs} (p : Pars B a b) : Pars B (spine a xs) (spine b xs) := pars_map (spine · xs) par_spine p
  have K {q t x b u xs} (p : Pars B (App q t x) b) (h : Pars B (spine b xs) u) : Pars B (spine t ((q, x) :: xs)) u :=
    pars_trans (S (xs := xs) p) h
  induction n with
  | zero => intro tr t xs u h; unfold ev at h; split at h <;> cases h; exact .refl
  | succ n ih =>
    intro tr t xs u h
    unfold ev at h
    split at h
    · contradiction
    · rename_i e; cases e
      split at h
      · cases h; exact .refl
      · exact ih (t := _) (xs := (_, _) :: _) h
    · rename_i e; cases e
      split at h
      · exact K (.step (.beta par_refl par_refl) .refl) (ih h)
      · split at h <;> cases h; exact .refl
    · rename_i e; cases e
      split at h
      · split at h
        · rename_i q x xs _ r a b hx
          have hx := ih hx
          exact K (pars_trans (pars2 (App _) .app .refl hx) (.step (.split par_refl par_refl par_refl) .refl)) (ih (t := _) (xs := (_, _) :: (_, _) :: _) h)
        · split at h <;> cases h; exact .refl
      · split at h <;> cases h; exact .refl
    · rename_i e; cases e
      split at h
      · split at h
        · rename_i q x xs _ j hx
          have hx := ih hx
          split at h
          · subst_vars
            exact K (pars_trans (pars2 (App _) .app .refl hx) (.step (.hit par_refl) .refl)) (ih h)
          · exact K (pars_trans (pars2 (App _) .app .refl hx) (.step (.miss ‹_› par_refl) .refl)) (ih (t := _) (xs := (_, _) :: _) h)
        · split at h <;> cases h; exact .refl
      · split at h <;> cases h; exact .refl
    · rename_i e; cases e
      split at h
      · cases h; exact .refl
      · split at h
        · rename_i v hv
          split at h
          · rename_i t ht
            unfold body at hv
            obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 hv
            have hk := List.find?_some hd
            simp only [beq_iff_eq] at hk
            obtain ⟨hg, hc⟩ := hb d (List.mem_of_find?_eq_some hd)
            rw [hk] at hg
            exact pars_trans (S (xs := _) (.step (.delta hg hc) .refl)) (pars_trans (ih ht) (ih (xs := []) h))
          · cases h; exact .refl
        · cases h; exact .refl
    · split at h <;> cases h; exact .refl

theorem nf_sound (hb : Holds B tb) : ∀ {n t}, Pars B t (nf tb n t) := by
  intro n
  induction n with
  | zero => exact .refl
  | succ n ih =>
    intro t
    have h : Pars B t ((ev tb 400 false t []).getD t) := by
      cases h : ev tb 400 false t [] with
      | none => exact .refl
      | some u => exact ev_sound (xs := []) hb h
    unfold nf
    generalize (ev tb 400 false t []).getD t = u at h ⊢
    refine pars_trans h ?_
    split
    · exact pars2 (All _) .all ih ih
    · exact pars2 (App _) .app ih ih
    · exact pars2 (Sig _) .sig ih ih
    · exact pars2 (Tup _) .tup ih ih
    · exact pars3 Eql .eql ih ih ih
    · exact pars_map Typ .typ ih
    · exact .refl

-- Terms up to conversion
-- ----------------------

def setoid (B : Book) : Setoid Term := ⟨Conv B, fun _ => crefl, csym, conv_trans⟩

def Qt (B : Book) : Type := Quotient (setoid B)

def mk (B : Book) (t : Term) : Qt B := Quotient.mk (setoid B) t

theorem mk_eq : mk B a = mk B b ↔ Conv B a b := ⟨fun h => Quotient.exact (s := setoid B) h, fun h => Quotient.sound (s := setoid B) h⟩

theorem conv2 (C : Term → Term → Term)
    (hC : ∀ {a a' b b'}, Par bk a a' → Par bk b b' → Par bk (C a b) (C a' b')) :
    Conv bk a a' → Conv bk b b' → Conv bk (C a b) (C a' b') :=
  fun ⟨_, h1, h2⟩ ⟨_, h3, h4⟩ => ⟨_, pars2 C hC h1 h3, pars2 C hC h2 h4⟩

def qApp (q : Quan) (f x : Qt B) : Qt B :=
  Quotient.liftOn₂ (s₁ := setoid B) (s₂ := setoid B) f x (fun f x => mk B (App q f x))
    fun _ _ _ _ h1 h2 => mk_eq.2 (conv2 (App q) .app h1 h2)

def qTup (q : Quan) (f x : Qt B) : Qt B :=
  Quotient.liftOn₂ (s₁ := setoid B) (s₂ := setoid B) f x (fun f x => mk B (Tup q f x))
    fun _ _ _ _ h1 h2 => mk_eq.2 (conv2 (Tup q) .tup h1 h2)

theorem mk_App : mk B (App q f x) = qApp q (mk B f) (mk B x) := rfl
theorem mk_Tup : mk B (Tup q f x) = qTup q (mk B f) (mk B x) := rfl

noncomputable def out (x : Qt B) : Term := (Quotient.exists_rep x).choose

theorem mk_out (x : Qt B) : mk B (out x) = x := (Quotient.exists_rep x).choose_spec

-- a list of values for the variables of an open term
def env (l : List Term) (i : Nat) : Term := (l[i]?).getD (Var (i - l.length))

theorem red (hb : Holds B tb) (h : nf tb n a = b) (l : List Term) : mk B (sub (env l) a) = mk B (sub (env l) b) := by
  subst h; exact mk_eq.2 (conv_sub ⟨_, nf_sound hb, .refl⟩)

-- an open term, at classes of terms for its variables
noncomputable def den (l : List (Qt B)) : Term → Qt B
  | Var i => (l[i]?).getD (mk B (Var (i - l.length)))
  | App q f x => qApp q (den l f) (den l x)
  | Tup q a b => qTup q (den l a) (den l b)
  | t => mk B (sub (env (l.map out)) t)

theorem den_eq (l : List (Qt B)) (t : Term) : den l t = mk B (sub (env (l.map out)) t) := by
  induction t <;> try rfl
  case Var i => simp only [den, sub, env, List.getElem?_map, List.length_map]; cases l[i]? <;> simp [mk_out]
  case App ih1 ih2 => simp only [den, ih1, ih2]; rfl
  case Tup ih1 ih2 => simp only [den, ih1, ih2]; rfl

-- a book that is well typed and live, and has the defs of our theory
class Code (B : Book) : Prop where
  wt : Book.WellTyped B
  lv : Book.Live B
  has : Contains B theoryVersion

theorem holds_nil : Holds B [] := nofun

theorem holds_cons [Code B] (i : Nat) (h : theoryVersion[i]? = some d) (ht : Holds B tb) : Holds B (d :: tb) := by
  intro e he
  rcases List.mem_cons.1 he with rfl | he
  · have := Code.has (B := B) e (List.mem_of_getElem? h)
    exact ⟨this, (Code.lv (B := B)).1 _ _ this⟩
  · exact ht e he

theorem den_red (hb : Holds B tb) (h : nf tb n a = b) (l : List (Qt B)) : den l a = den l b := by
  rw [den_eq, den_eq]; exact red hb h _

end Sound

-- Reductions, computed when Lean elaborates
-- -----------------------------------------

open Lean Meta Elab Command

deriving instance ToExpr for Quan
deriving instance ToExpr for _root_.Term

unsafe def evalTermUnsafe (e : Expr) : MetaM _root_.Term := evalExpr _root_.Term (mkConst ``_root_.Term) e
@[implemented_by evalTermUnsafe] opaque evalTerm (e : Expr) : MetaM _root_.Term

namespace Red

-- the state: the names of the defs that a reduction unfolds
abbrev M := StateM (List String)

-- the names that stay as they are: the types that are a Σ of their constructors, and Word
def isType (d : Def) : Bool := go d.v || d.k == "Word"
where go : _root_.Term → Bool
  | .Lam _ f => go f
  | .Sig _ _ _ => true
  | _ => false

def table : Std.HashMap String _root_.Term := theoryVersion.foldl (fun m d => if isType d then m else m.insert d.k d.v) {}

-- as Sound.ev and Sound.nf, but they say which defs they unfold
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

-- the free variables of t
def free (t : _root_.Term) : List Nat := (go 0 t []).eraseDups.mergeSort
where go (d : Nat) : _root_.Term → List Nat → List Nat
  | .Var i, l => if i < d then l else (i - d) :: l
  | .Ann a b, l | .Min a b, l | .App _ a b, l | .Tup _ a b, l | .Mat _ a b, l => go d a (go d b l)
  | .Let _ a b, l | .All _ a b, l | .Sig _ a b, l => go d a (go (d + 1) b l)
  | .Typ a, l | .Prj a, l => go d a l
  | .Lam _ a, l => go (d + 1) a l
  | .Eql a b c, l => go d a (go d b (go d c l))
  | .Rwt a b c, l => go d a (go (d + 2) b (go d c l))
  | _, l => l

-- den, as an expression whose variables have the values xs
def den (B : Expr) (xs : Array Expr) : _root_.Term → MetaM Expr
  | .Var i => pure xs[i]!
  | .App q f x => do return mkApp4 (mkConst ``Sound.qApp) B (toExpr q) (← den B xs f) (← den B xs x)
  | .Tup q f x => do return mkApp4 (mkConst ``Sound.qTup) B (toExpr q) (← den B xs f) (← den B xs x)
  | .Ref k => pure (mkApp2 (mkConst ``Sound.mk) B (toExpr (_root_.Term.Ref k)))
  | .Lab k => pure (mkApp2 (mkConst ``Sound.mk) B (toExpr (_root_.Term.Lab k)))
  | .Enu ks => pure (mkApp2 (mkConst ``Sound.mk) B (toExpr (_root_.Term.Enu ks)))
  | t => do
    let l ← mkListLit (← mkAppM ``Sound.Qt #[B]) xs.toList
    let o ← withLocalDeclD `x (← mkAppM ``Sound.Qt #[B]) fun x => do mkLambdaFVars #[x] (mkApp2 (mkConst ``Sound.out) B x)
    let e ← mkAppM ``Sound.env #[← mkAppM ``List.map #[o, l]]
    return mkApp2 (mkConst ``Sound.mk) B (← mkAppM ``_root_.Term.sub #[e, toExpr t])

initialize ext : SimpExtension ← registerSimpAttr `bend "unfoldings of the Bend theory's defs on constructors"

-- the proof that a, an open term, reduces to b, with the defs that this unfolds
def prove (keep : List String) (a : _root_.Term) : MetaM (_root_.Term × (Expr → MetaM Expr) × Expr) := do
  let (b, used) := (nf keep a).run []
  let ds := theoryVersion.map (·.k)
  let mut tb := mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``Def)
  let mut is : List (Nat × Expr) := []
  for k in used do
    let some i := ds.findIdx? (· == k) | throwError "no def {k}"
    let d := Lean.mkConst (.str .anonymous s!"theoryVersion.{k}")
    tb := mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``Def) d tb
    is := is ++ [(i, d)]
  let is' := is
  let holds (B : Expr) : MetaM Expr := do
    let mut p := mkApp (mkConst ``Sound.holds_nil) B
    let mut l := mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``Def)
    for (i, d) in is' do
      let h ← mkEqRefl (← mkAppM ``Option.some #[d])
      p ← mkAppOptM ``Sound.holds_cons #[some B, some d, some l, none, some (mkNatLit i), some h, some p]
      l := mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``Def) d l
    return p
  return (b, holds, tb)

-- adds the theorem name: a, at any classes of terms for its variables, is its normal form
def add (name : Name) (keep : List String) (a : _root_.Term) (simp : Bool := true) : MetaM Unit := do
  let fv := free a
  let r (i : Nat) := (fv.findIdx? (· == i)).getD 0
  let a := _root_.Term.ren r a
  let (b, holds, tb) ← prove keep a
  let nfE := mkApp3 (mkConst ``Sound.nf) tb (mkNatLit 100) (toExpr a)
  let hn := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``_root_.Term) (toExpr b)
  addDecl (.thmDecl { name := name ++ `nf, levelParams := [], type := ← mkEq nfE (toExpr b), value := hn })
  withLocalDecl `B .implicit (mkConst ``Book) fun B => do
  withLocalDecl `c .instImplicit (← mkAppM ``Sound.Code #[B]) fun c => do
    let Q := mkApp (mkConst ``Sound.Qt) B
    let decls := (Array.range fv.length).map fun i => (Name.mkSimple s!"x{i}", fun (_ : Array Expr) => pure Q)
    withLocalDeclsD decls fun xs => do
      let l ← mkListLit Q xs.toList
      let ty ← mkEq (← den B xs a) (← den B xs b)
      let p ← mkAppOptM ``Sound.den_red #[some B, some tb, some (mkNatLit 100), some (toExpr a), some (toExpr b),
        some (← holds B), some (mkConst (name ++ `nf)), some l]
      addDecl (.thmDecl { name, levelParams := [], type := ← mkForallFVars (#[B, c] ++ xs) ty,
                          value := ← mkLambdaFVars (#[B, c] ++ xs) p })
  if simp then addSimpTheorem ext name true false .global (eval_prio default)

end Red

-- the constructors of our data, with the number of their fields
def Forms.nat : List (String × Nat) := [("Zero", 0), ("Succ", 1)]
def Forms.bool : List (String × Nat) := [("False", 0), ("True", 0)]
def Forms.list : List (String × Nat) := [("Nil", 0), ("Con", 2)]
def Forms.maybe : List (String × Nat) := [("None", 0), ("Some", 1)]
def Forms.cmp : List (String × Nat) := [("LT", 0), ("EQ", 0), ("GT", 0)]
def Forms.quan : List (String × Nat) := [("Quan.Q0", 0), ("Quan.Q1", 0), ("Quan.Q2", 0)]
def Forms.term : List (String × Nat) :=
  [("Term.Var", 1), ("Term.Ref", 1), ("Term.Ann", 2), ("Term.Let", 3), ("Term.Typ", 1), ("Term.Min", 2), ("Term.All", 3),
   ("Term.Lam", 2), ("Term.App", 3), ("Term.Sig", 3), ("Term.Tup", 3), ("Term.Prj", 1), ("Term.Enu", 1), ("Term.Lab", 1),
   ("Term.Mat", 3), ("Term.Efq", 0), ("Term.Eql", 3), ("Term.Rfl", 0), ("Term.Rwt", 3)]

-- the constructor k with n variables, from i on, as its fields
def Forms.at (i : Nat) (c : String × Nat) : _root_.Term := ctor c.1 ((List.range n).map fun j => .Var (i + j))
where n := c.2

unsafe def evalTermsUnsafe (e : Expr) : MetaM (List (String × _root_.Term)) :=
  evalExpr (List (String × _root_.Term)) (toTypeExpr (List (String × _root_.Term))) e
@[implemented_by evalTermsUnsafe] opaque evalTerms (e : Expr) : MetaM (List (String × _root_.Term))

unsafe def evalStringsUnsafe (e : Expr) : MetaM (List String) := evalExpr (List String) (toTypeExpr (List String)) e
@[implemented_by evalStringsUnsafe] opaque evalStrings (e : Expr) : MetaM (List String)

-- reds name [keep] ts: a theorem name.k in the simp set bend for each (k, a) of ts; reds! leaves them out of the set
syntax "reds " ident (ppSpace term:max)? " := " term : command
syntax "reds! " ident (ppSpace term:max)? " := " term : command
def addReds (simp : Bool) (name : Ident) (keep : Option Lean.Term) (ts : Lean.Term) : CommandElabM Unit := liftTermElabM do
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
    Red.add (name.getId ++ Name.mkSimple k) keep a simp

elab_rules : command
  | `(reds $n:ident := $t) => addReds true n none t
  | `(reds $n:ident $k:term := $t) => addReds true n (some k) t
  | `(reds! $n:ident := $t) => addReds false n none t
  | `(reds! $n:ident $k:term := $t) => addReds false n (some k) t

-- a on each constructor of a data type, whose fields are the variables from 0 on
def each (fs : List (String × Nat)) (a : _root_.Term → _root_.Term) : List (String × _root_.Term) :=
  fs.map fun c => (c.1, a (Forms.at 0 c))
def each2 (fs gs : List (String × Nat)) (a : _root_.Term → _root_.Term → _root_.Term) : List (String × _root_.Term) :=
  fs.flatMap fun c => gs.map fun d => (c.1 ++ "_" ++ d.1, a (Forms.at 0 c) (Forms.at 5 d))
