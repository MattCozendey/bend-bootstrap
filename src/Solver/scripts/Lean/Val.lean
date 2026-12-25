import Solver.scripts.Lean.FunsT

-- Val
-- ===
--
-- Closed values at a type of the theory, a type up to conversion. A Bend inductive type is a Σ of a
-- label and that constructor's fields; type_iff says that its values are just the constructors on
-- values of the fields' types, where an equation field is an equation of classes.

open Quan Term

namespace Sound

theorem conv3 (C : Term → Term → Term → Term)
    (hC : ∀ {a a' b b' c c'}, Par bk a a' → Par bk b b' → Par bk c c' → Par bk (C a b c) (C a' b' c')) :
    Conv bk a a' → Conv bk b b' → Conv bk c c' → Conv bk (C a b c) (C a' b' c') :=
  fun ⟨_, h1, h2⟩ ⟨_, h3, h4⟩ ⟨_, h5, h6⟩ => ⟨_, pars3 C hC h1 h3 h5, pars3 C hC h2 h4 h6⟩

theorem conv1 (C : Term → Term) (hC : ∀ {a a'}, Par bk a a' → Par bk (C a) (C a')) :
    Conv bk a a' → Conv bk (C a) (C a') := fun ⟨_, h1, h2⟩ => ⟨_, pars_map C hC h1, pars_map C hC h2⟩

theorem conv_up (h : ∀ i, Conv B (σ i) (τ i)) : ∀ i, Conv B (Subst.up σ i) (Subst.up τ i)
  | 0 => crefl
  | i + 1 => by simp only [Subst.up, ren_as_sub]; exact conv_sub (h i)

theorem conv_subs {σ τ : Subst} (h : ∀ i, Conv B (σ i) (τ i)) : Conv B (sub σ t) (sub τ t) := by
  induction t generalizing σ τ with
  | Var i => exact h i
  | Ref | Enu | Lab | Efq | Rfl => exact crefl
  | Ann _ _ a b => exact conv2 Ann .ann (a h) (b h)
  | Let q _ _ a b => exact conv2 (Let q) .lett (a h) (b (conv_up h))
  | Typ _ a => exact conv1 Typ .typ (a h)
  | Min _ _ a b => exact conv2 Term.Min .min (a h) (b h)
  | All q _ _ a b => exact conv2 (All q) .all (a h) (b (conv_up h))
  | Lam q _ a => exact conv1 (Lam q) (.lam · (.inl rfl)) (a (conv_up h))
  | App q _ _ a b => exact conv2 (App q) .app (a h) (b h)
  | Sig q _ _ a b => exact conv2 (Sig q) .sig (a h) (b (conv_up h))
  | Tup q _ _ a b => exact conv2 (Tup q) .tup (a h) (b h)
  | Prj _ a => exact conv1 Prj .prj (a h)
  | Mat k _ _ a b => exact conv2 (Mat k) .mat (a h) (b h)
  | Eql _ _ _ a b c => exact conv3 Eql .eql (a h) (b h) (c h)
  | Rwt _ _ _ a b c => exact conv3 Rwt .rwt (a h) (b (conv_up (conv_up h))) (c h)

-- the values l of an open term's variables, as terms
noncomputable abbrev outs (l : List (Qt B)) : Subst := env (l.map out)

theorem env_cons : inst (sub (Subst.up (env l)) t) a = sub (env (a :: l)) t := by
  rw [inst, sub_sub]; congr 1; funext i
  cases i with
  | zero => rfl
  | succ i => simp only [Function.comp, Subst.up, sub_ren]; show sub Var (env l i) = _; rw [sub_var]; simp [env]

theorem sub_env_inst : sub (env l) (inst t a) = sub (env (sub (env l) a :: l)) t := by rw [inst_sub, env_cons]

theorem den_cons {l : List (Qt B)} : den (mk B a :: l) t = mk B (sub (env (a :: l.map out)) t) := by
  rw [den_eq]
  refine mk_eq.2 (conv_subs fun i => ?_)
  cases i with
  | zero => exact mk_eq.1 (mk_out (mk B a))
  | succ i => exact crefl

theorem den_inst {l : List (Qt B)} : den l (inst t a) = den (den l a :: l) t := by
  rw [den_eq l a, den_cons, den_eq, sub_env_inst]

theorem tup_parts (h : Term.Closed (Tup Q1 a b)) (lv : Term.Live B (Tup Q1 a b)) :
    (Term.Closed a ∧ Term.Live B a) ∧ (Term.Closed b ∧ Term.Live B b) := tup_inv ⟨h, lv⟩

-- w is a closed, live value at the type X
structure Val (w : Term) (X : Qt B) : Prop where intro ::
  val : Value B w
  closed : Term.Closed w
  live : Term.Live B w
  typed : ∃ T, Typed B [] w T ∧ mk B T = X

theorem Val.at (h : Val w (mk B T)) : Typed B [] w T := by
  obtain ⟨U, h, e⟩ := h.typed; exact .conv h (.conv (mk_eq.1 e))

variable {B : Book} [Code B] {l : List (Qt B)} {w : Term}

theorem val_sig : Val w (den l (Sig Q1 A S)) ↔ ∃ a b, w = Tup Q1 a b ∧ Val a (den l A) ∧ Val b (den (mk B a :: l) S) := by
  rw [den_eq l (Sig Q1 A S)]
  constructor
  · intro h
    obtain ⟨a, b, rfl, ha, hb⟩ := canon_sig (Code.wt (B := B)) h.val h.at crefl
    obtain ⟨⟨c1, l1⟩, ⟨c2, l2⟩⟩ := tup_parts h.closed h.live
    obtain ⟨v1, v2⟩ := value_tup h.val
    refine ⟨a, b, rfl, ⟨v1 rfl, c1, l1, _, ha, (den_eq l A).symm⟩, ⟨v2, c2, l2, _, hb, ?_⟩⟩
    rw [env_cons, den_cons]
  · rintro ⟨a, b, rfl, ha, hb⟩
    rw [den_eq l A] at ha; rw [den_cons, ← env_cons] at hb
    refine ⟨.tup (fun _ => ha.val) hb.val, fun s => by rw [sub, ha.closed, hb.closed], ?_, _, .tup ha.at hb.at, rfl⟩
    have h1 := ha.live; have h2 := hb.live
    simp only [Term.Live, Term.live] at h1 h2 ⊢; simp [h1, h2]

theorem val_enu : Val w (den l (Enu ks)) ↔ ∃ k ∈ ks, w = Lab k := by
  constructor
  · intro h
    obtain ⟨k, hk, rfl⟩ := canon_enu (Code.wt (B := B)) h.val h.at
    exact ⟨k, hk, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨.lab, fun _ => rfl, rfl, _, .lab hk, rfl⟩

theorem val_eql : Val w (den l (Eql a b T)) ↔ w = Rfl ∧ den l a = den l b := by
  rw [den_eq l a, den_eq l b]
  constructor
  · intro h
    obtain ⟨rfl, c⟩ := canon_eql (Code.wt (B := B)) h.val h.at
    exact ⟨rfl, mk_eq.2 c⟩
  · rintro ⟨rfl, c⟩
    exact ⟨.rfl, fun _ => rfl, rfl, _, .rfl (mk_eq.1 c), rfl⟩

-- Fields
-- ------

-- w is a value at the type A of a field, where l has the values of the earlier fields
def Field (l : List (Qt B)) (w : Term) : Term → Prop
  | Eql a b _ => w = Rfl ∧ den l a = den l b
  | A => Val w (den l A)

theorem field_iff : Val w (den l A) ↔ Field l w A := by
  cases A <;> first | exact val_eql | exact Iff.rfl

-- w is the tuple of the fields that the telescope S has
def Fields (l : List (Qt B)) : Term → Term → Prop
  | Sig _ A S, w => ∃ a b, w = Tup Q1 a b ∧ Field l a A ∧ Fields (mk B a :: l) S b
  | Enu _, w => w = Lab "()"
  | _, _ => False

def isTele : Term → Bool
  | Sig Q1 _ S => isTele S
  | Enu ["()"] => true
  | _ => false

omit [Code B] in
theorem fields_iff [Code B] : ∀ {S : Term} {l : List (Qt B)} {w}, isTele S = true → (Val w (den l S) ↔ Fields l S w)
  | Sig Q1 A S, l, w, h => by
    have h : isTele S = true := h
    rw [val_sig]; simp only [Fields, ← field_iff, fields_iff h]
  | Enu ["()"], l, w, _ => by rw [val_enu]; simp [Fields]
  | Sig Q0 _ _, _, _, h | Sig Q2 _ _, _, _, h => by simp [isTele] at h
  | Enu [], _, _, h => by simp [isTele] at h
  | Enu (k :: _ :: _), _, _, h => by simp [isTele] at h
  | Enu [k], _, _, h => by
    unfold isTele at h; split at h <;> simp_all
    rw [val_enu]; simp [Fields]

-- the constructors of the type T, each with its fields
def armsOf (ty tb : List Def) (T : Term) : List (String × Term) :=
  match ev ty 100 false T [] with
  | some (Sig Q1 (Enu ks) S) => ks.map fun k => (k, nf tb 100 (inst S (Lab k)))
  | _ => []

def isArms (ty tb : List Def) (T : Term) (arms : List (String × Term)) : Bool :=
  match ev ty 100 false T [] with
  | some (Sig Q1 (Enu ks) S) => ks == arms.map (·.1) && arms.all fun p => isTele p.2 && nf tb 100 (inst S (Lab p.1)) == p.2
  | _ => false

theorem type_iff (hy : Holds B ty) (hb : Holds B tb) (h : isArms ty tb T arms = true) :
    Val w (den l T) ↔ ∃ p ∈ arms, ∃ b, w = Tup Q1 (Lab p.1) b ∧ Fields l p.2 b := by
  unfold isArms at h
  split at h
  · rename_i ks S hS
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
    obtain ⟨rfl, h⟩ := h
    have eT : den l T = den l (Sig Q1 (Enu (arms.map (·.1))) S) := by
      rw [den_eq, den_eq]; exact mk_eq.2 (conv_sub ⟨_, ev_sound (xs := []) hy hS, .refl⟩)
    rw [eT, val_sig]
    have go p (hp : p ∈ arms) b : Val b (den (mk B (Lab p.1) :: l) S) ↔ Fields l p.2 b := by
      rw [← fields_iff (h p hp).1, ← den_red hb (h p hp).2, den_inst]; rfl
    constructor
    · rintro ⟨a, b, rfl, ha, hb⟩
      obtain ⟨k, hk, rfl⟩ := val_enu.1 ha
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hk
      exact ⟨p, hp, b, rfl, (go p hp b).1 hb⟩
    · rintro ⟨p, hp, b, rfl, h'⟩
      exact ⟨_, _, rfl, val_enu.2 ⟨_, List.mem_map_of_mem hp, rfl⟩, (go p hp b).2 h'⟩
  · contradiction

end Sound

-- a term, computed when Lean elaborates
open Lean Meta Elab in
elab "lit% " t:term : term => do
  let t ← Elab.Term.elabTermEnsuringType t (mkConst ``_root_.Term)
  Elab.Term.synthesizeSyntheticMVarsNoPostponing
  return toExpr (← evalTerm (← instantiateMVars t))

-- vals name := T, a call of a type of the theory on variables: name.arms has its constructors, and
-- name.iff says what its values are
open Lean Meta Elab Command in
elab "vals " name:ident " := " t:term : command => liftTermElabM do
  let t ← Elab.Term.elabTermEnsuringType t (mkConst ``_root_.Term)
  Elab.Term.synthesizeSyntheticMVarsNoPostponing
  let T ← evalTerm (← instantiateMVars t)
  let (.Ref k, _) := unspine T [] | throwError "no type"
  let ds := theoryVersion
  let some (i, d) := (ds.zipIdx.map fun (d, i) => (i, d)).find? (·.2.k == k) | throwError "no def"
  let some (j, a) := (ds.zipIdx.map fun (d, i) => (i, d)).find? (·.2.k == k ++ ".arms") | throwError "no arms"
  let arms := Sound.armsOf [d] [a] T
  let c (k : String) := Lean.mkConst (.str .anonymous s!"theoryVersion.{k}")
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
  withLocalDecl `c .instImplicit (← mkAppM ``Sound.Code #[B]) fun cd => do
  withLocalDecl `w .implicit (mkConst ``_root_.Term) fun w => do
  withLocalDecl `l .implicit (← mkAppM ``List #[mkApp (mkConst ``Sound.Qt) B]) fun l => do
    let nil := mkApp (mkConst ``List.nil [Level.zero]) D
    let h (i : Nat) (d l p : Expr) : MetaM Expr := do
      mkAppOptM ``Sound.holds_cons #[some B, some d, some l, none, some (mkNatLit i), some (← mkEqRefl (← mkAppM ``Option.some #[d])), some p]
    let p1 ← h j (c (k ++ ".arms")) nil (mkApp (mkConst ``Sound.holds_nil) B)
    let p2 ← h i (c k) nil (mkApp (mkConst ``Sound.holds_nil) B)
    let p ← mkAppOptM ``Sound.type_iff #[none, some cd, some l, some w, some ty, some tb, some (toExpr T), some (mkConst armsN), some p2, some p1, some (mkConst (name.getId ++ `chk))]
    addDecl (.thmDecl { name := name.getId ++ `iff, levelParams := [], type := ← mkForallFVars #[B, cd, w, l] (← instantiateMVars (← inferType p)),
                        value := ← mkLambdaFVars #[B, cd, w, l] p })
