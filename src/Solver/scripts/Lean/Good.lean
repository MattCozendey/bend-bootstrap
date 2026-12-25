import Solver.scripts.Lean.Typing
import Solver.scripts.Lean.Tree

-- Good
-- ====
--
-- A closed value of the type Defs.Good, on the data form of ds, makes Book.of ds well typed and live in
-- the kernel's theory, and one of Defs.Distinct says that no name is twice in ds.

open Quan Term

namespace Sound

vals defTypedV := cl "Def.Typed" [(Q0, Var 0), (Q0, Var 1)]
vals sigmaV := cl "Sigma" [(Q0, Lab "Q1"), (Q0, Lab "Q1"), (Q0, Var 0), (Q0, Var 1)]
vals goodV := cl "Good" [(Q0, Var 0), (Q0, Var 1)]
reds! def_good ["Def.is__live", "Sigma"] := [("all", cl "Def.Good" [(Q1, Var 0), (Q1, Var 1), (Q1, ctor "Def" [Var 2, Var 3, Var 4, Var 5])])]
reds! defs_good ["Def.Good", "Sigma"] := each Forms.list fun t => cl "Defs.Good" [(Q1, Var 10), (Q1, Var 11), (Q1, t)]
reds! distinct ["List.get", "Book.index", "Def.name"] := [("all", cl "Defs.Distinct" [(Q1, Var 0)])]
reds! list_get := [("Nil", cl "List.get" [(Q0, Lab "Q2"), (Q0, Var 0), (Q1, ctor "Nil" []), (Q1, Var 1)]),
  ("Zero", cl "List.get" [(Q0, Lab "Q2"), (Q0, Var 0), (Q1, ctor "Con" [Var 1, Var 2]), (Q1, ctor "Zero" [])]),
  ("Succ", cl "List.get" [(Q0, Lab "Q2"), (Q0, Var 0), (Q1, ctor "Con" [Var 1, Var 2]), (Q1, ctor "Succ" [Var 3])])]
reds! def_name := [("all", cl "Def.name" [(Q1, ctor "Def" [Var 0, Var 1, Var 2, Var 3])])]

variable {B : Book} [Code B] (nm : Naming) [Quans nm] {l : List (Qt B)} {ds : List Def}

omit [Quans nm] in
theorem val_sigma {X : Qt B} (h : Val w (⟪"Sigma" Q0 (mk B (Lab "Q1")) Q0 (mk B (Lab "Q1")) Q0 X Q0 (den l (Lam p C))⟫)) :
    ∃ a b, Val a X ∧ Val b (den (mk B a :: l) C) := by
  have g0 := (sigmaV.iff (l := [X, den l (Lam p C)])).1 h
  rcases arms_cons.1 g0 with ⟨_, rfl, s0⟩ | g0
  · obtain ⟨a, _, rfl, ha, s1⟩ := fields_val.1 s0
    obtain ⟨b, _, rfl, hb, s2⟩ := fields_val.1 s1
    exact ⟨a, b, ha, hb.to den_beta⟩
  · exact (arms_nil.1 g0).elim

-- what the kernel asks of the def d at the index i of ds
structure DefGood (ds : List Def) (i : Nat) (d : Def) : Prop where
  type : Typed (Book.of ds) [] d.T T1
  body : Typed (Book.of ds) [] d.v d.T
  closed : Term.Closed d.v
  live : Term.tree ⟨Book.of ds, i, [], [], []⟩ [] d.v = true

theorem def_typed_of {d : Def} (h : Val w (⟪"Def.Typed" Q0 (mk B (defsF nm ds)) Q0 (mk B (defF nm d))⟫)) :
    Typed (Book.of ds) [] d.T T1 ∧ Typed (Book.of ds) [] d.v d.T ∧ Term.Closed d.v := by
  have g0 := (defTypedV.iff (l := [mk B (defsF nm ds), mk B (defF nm d)])).1 h
  rcases arms_cons.1 g0 with ⟨_, rfl, s0⟩ | g0
  · obtain ⟨k, _, rfl, s1⟩ := (fields_name nm).1 s0
    obtain ⟨T, _, rfl, s2⟩ := (fields_term nm).1 s1
    obtain ⟨v, _, rfl, s3⟩ := (fields_term nm).1 s2
    obtain ⟨o, _, rfl, s4⟩ := fields_bool.1 s3
    obtain ⟨p, _, rfl, hp, s5⟩ := fields_val.1 s4
    obtain ⟨q, _, rfl, hq, s6⟩ := fields_val.1 s5
    obtain ⟨_, rfl, e1, s7⟩ := fields_eql.1 s6
    obtain ⟨_, rfl, e2, s8⟩ := fields_eql.1 s7
    obtain rfl : d = ⟨k, T, v, o⟩ := defF_inj nm (plain_eq (plain_def nm) (plain_def nm) e2)
    refine ⟨typed_of nm (G := []) hp rfl rfl (T1_q nm), typed_of nm (G := []) hq rfl rfl rfl, below_closed ?_⟩
    exact bl ((is_closed_q nm (t := v) (d := 0)).symm.trans e1)
  · exact (arms_nil.1 g0).elim

theorem def_good_of {d : Def} (h : Val w (⟪"Def.Good" Q1 (mk B (defsF nm ds)) Q1 (mk B (Form.nat i)) Q1 (mk B (defF nm d))⟫)) : DefGood ds i d := by
  have h := h.to (def_good.all (mk B (defsF nm ds)) (mk B (Form.nat i)) (mk B (nameF nm d.k)) (mk B (termF nm d.T)) (mk B (termF nm d.v)) (mk B (Form.bool d.o)))
  obtain ⟨a, b, ha, hb⟩ := val_sigma h
  obtain ⟨h1, h2, h3⟩ := def_typed_of nm (d := d) ha
  exact ⟨h1, h2, h3, bl ((is_live_q nm (ds := ds) (i := i) (v := d.v)).symm.trans (val_eql.1 hb).2)⟩

theorem defs_good_of : ∀ {rest : List Def} {i w}, Val w (⟪"Defs.Good" Q1 (mk B (defsF nm ds)) Q1 (mk B (Form.nat i)) Q1 (mk B (defsF nm rest))⟫) →
    ∀ n d, rest[n]? = some d → DefGood ds (i + n) d
  | [], _, _, _, _, _, e => by simp at e
  | d :: rest, i, w, h, n, d', e => by
    have h := h.to (defs_good.Con (mk B (defF nm d)) (mk B (defsF nm rest)) (mk B (defsF nm ds)) (mk B (Form.nat i)))
    obtain ⟨a, b, ha, hb⟩ := val_sigma h
    cases n with
    | zero => obtain rfl : d = d' := by simpa using e
              exact def_good_of nm ha
    | succ n =>
      have := defs_good_of (rest := rest) (i := i + 1) hb n d' (by simpa using e)
      rwa [show i + (n + 1) = i + 1 + n by omega]

omit [Quans nm] in
theorem list_get_q {A : Qt B} : ∀ {ds : List Def} {i : Nat}, ⟪"List.get" Q0 (mk B (Lab "Q2")) Q0 A Q1 (mk B (defsF nm ds)) Q1 (mk B (Form.nat i))⟫ =
    mk B (Form.maybe (defF nm) ds[i]?)
  | [], i => list_get.Nil A (mk B (Form.nat i))
  | d :: ds, 0 => list_get.Zero A (mk B (defF nm d)) (mk B (defsF nm ds))
  | d :: ds, i + 1 => (list_get.Succ A (mk B (defF nm d)) (mk B (defsF nm ds)) (mk B (Form.nat i))).trans list_get_q

omit [Quans nm] in
theorem distinct_of (h : Val w (⟪"Defs.Distinct" Q1 (mk B (defsF nm ds))⟫)) {i : Nat} {d : Def} (e : ds[i]? = some d) :
    Book.index (Book.of ds) d.k = some i := by
  have h := h.to (distinct.all (mk B (defsF nm ds)))
  obtain ⟨v, h⟩ := val_app h (val_nat.2 ⟨i, rfl⟩)
  obtain ⟨v, h⟩ := val_app h ((val_def nm).2 ⟨d, rfl⟩)
  have g := list_get_q nm (B := B) (A := mk B (Ref "Def")) (ds := ds) (i := i)
  rw [e] at g
  obtain ⟨v, h⟩ := val_app (x := Rfl) h (val_eql.2 ⟨rfl, g⟩)
  have h := (val_eql.1 h).2
  have n : ⟪"Def.name" Q1 (mk B (defF nm d))⟫ = mk B (nameF nm d.k) :=
    def_name.all (mk B (nameF nm d.k)) (mk B (termF nm d.T)) (mk B (termF nm d.v)) (mk B (Form.bool d.o))
  have h : ⟪"Book.index" Q1 (mk B (defsF nm ds)) Q2 ⟪"Def.name" Q1 (mk B (defF nm d))⟫⟫ = mk B (Form.maybe Form.nat (some i)) := h
  rw [n, index_q] at h
  exact maybe_inj nat_inj' (plain_eq (plain_maybe fun _ => plain_nat) (plain_maybe fun _ => plain_nat) h)


-- Good<ds, i>, what the law of one def gives
theorem good_of (h : Val w (⟪"Good" Q0 (mk B (defsF nm ds)) Q0 (mk B (Form.nat i))⟫)) :
    ∃ d, ds[i]? = some d ∧ DefGood ds i d ∧ Book.index (Book.of ds) d.k = some i := by
  have g0 := (goodV.iff (l := [mk B (defsF nm ds), mk B (Form.nat i)])).1 h
  rcases arms_cons.1 g0 with ⟨_, rfl, s0⟩ | g0
  · obtain ⟨d, _, rfl, s1⟩ := (fields_def nm).1 s0
    obtain ⟨_, rfl, e1, s2⟩ := fields_eql.1 s1
    obtain ⟨g, _, rfl, hg, s3⟩ := fields_val.1 s2
    obtain ⟨_, rfl, e2, s4⟩ := fields_eql.1 s3
    have n : ⟪"Def.name" Q1 (mk B (defF nm d))⟫ = mk B (nameF nm d.k) :=
      def_name.all (mk B (nameF nm d.k)) (mk B (termF nm d.T)) (mk B (termF nm d.v)) (mk B (Form.bool d.o))
    have e2 : ⟪"Book.index" Q1 (mk B (defsF nm ds)) Q2 ⟪"Def.name" Q1 (mk B (defF nm d))⟫⟫ = mk B (Form.maybe Form.nat (some i)) := e2
    rw [n, index_q] at e2
    exact ⟨d, md nm ((list_get_q nm (B := B) (A := mk B (Ref "Def")) (ds := ds) (i := i)).symm.trans e1), def_good_of nm hg,
      maybe_inj nat_inj' (plain_eq (plain_maybe fun _ => plain_nat) (plain_maybe fun _ => plain_nat) e2)⟩
  · exact (arms_nil.1 g0).elim

end Sound
