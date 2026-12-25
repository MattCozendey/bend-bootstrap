import Solver.scripts.Lean.Val

-- Types
-- =====
--
-- The closed values at each data type of the theory are the data forms of Forms.lean.

open Quan Term

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Sound

vals natV := Ref "Nat"
vals boolV := Ref "Bool"
vals quanV := Ref "Quan"
vals nilV := Ref "Word.Nil"
vals conV := cl "Word.Con" [(Q0, Var 0)]
vals listV := cl "List" [(Q0, Lab "Q2"), (Q0, Var 0)]
vals termV := Ref "Term"
vals defV := Ref "Def"

variable {B : Book} [Code B] {l : List (Qt B)} {w : Term}

-- the arms of a type, one by one
theorem arms_cons {P : String × Term → Prop} : (∃ p ∈ x :: xs, P p) ↔ P x ∨ ∃ p ∈ xs, P p := by simp
theorem arms_nil {P : String × Term → Prop} : (∃ p ∈ ([] : List (String × Term)), P p) ↔ False := by simp

-- a field whose values are the forms f of the elements of α
theorem fields_data {f : α → Term} (H : ∀ w, Val w (den l A) ↔ ∃ a, w = f a) :
    Fields l (Sig Q1 A S) w ↔ ∃ a b, w = Tup Q1 (f a) b ∧ Fields (mk B (f a) :: l) S b := by
  simp only [Fields, ← field_iff, H]
  constructor
  · rintro ⟨_, b, rfl, ⟨a, rfl⟩, h⟩; exact ⟨a, b, rfl, h⟩
  · rintro ⟨a, b, rfl, h⟩; exact ⟨_, b, rfl, ⟨a, rfl⟩, h⟩

omit [Code B] in
theorem fields_eql : Fields l (Sig Q1 (Eql a c A) S) w ↔ ∃ b, w = Tup Q1 Rfl b ∧ den l a = den l c ∧ Fields (mk B Rfl :: l) S b := by
  simp only [Fields, Field]
  constructor
  · rintro ⟨_, b, rfl, ⟨rfl, e⟩, h⟩; exact ⟨b, rfl, e, h⟩
  · rintro ⟨b, rfl, e, h⟩; exact ⟨_, b, rfl, ⟨rfl, e⟩, h⟩

theorem fields_val : Fields l (Sig Q1 A S) w ↔ ∃ a b, w = Tup Q1 a b ∧ Val a (den l A) ∧ Fields (mk B a :: l) S b := by
  simp only [Fields, field_iff]

omit [Code B] in
theorem fields_end : Fields l (Enu ks) w ↔ w = Lab "()" := by simp only [Fields]

theorem val_nat : Val w (den l (Ref "Nat")) ↔ ∃ n, w = Form.nat n := by
  constructor
  · intro h
    generalize hs : sizeOf w = s
    induction s using Nat.strongRecOn generalizing w with
    | _ s ih =>
    subst hs
    have h := (natV.iff (l := l)).1 h
    simp only [natV.arms, arms_cons, arms_nil, fields_end, fields_val, or_false] at h
    rcases h with ⟨_, rfl, rfl⟩ | ⟨_, rfl, a, _, rfl, ha, rfl⟩
    · exact ⟨0, rfl⟩
    · obtain ⟨n, rfl⟩ := ih _ (by simp only [Tup.sizeOf_spec]; omega) ha rfl
      exact ⟨n + 1, rfl⟩
  · rintro ⟨n, rfl⟩
    induction n with
    | zero =>
      refine (natV.iff (l := l)).2 ?_
      simp only [natV.arms, arms_cons, arms_nil, fields_end]; exact .inl ⟨_, rfl, rfl⟩
    | succ n ih =>
      refine (natV.iff (l := l)).2 ?_
      simp only [natV.arms, arms_cons, arms_nil, fields_end, fields_val]; exact .inr (.inl ⟨_, rfl, _, _, rfl, ih, rfl⟩)

theorem val_bool : Val w (den l (Ref "Bool")) ↔ ∃ b, w = Form.bool b := by
  rw [boolV.iff]; simp only [boolV.arms, arms_cons, arms_nil, fields_end]
  constructor
  · rintro (⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | h)
    · first | exact ⟨false, rfl⟩ | exact ⟨true, rfl⟩
    · first | exact ⟨true, rfl⟩ | exact ⟨false, rfl⟩
    · exact h.elim
  · rintro ⟨_ | _, rfl⟩ <;> first | exact .inl ⟨_, rfl, rfl⟩ | exact .inr (.inl ⟨_, rfl, rfl⟩)

theorem val_quan : Val w (den l (Ref "Quan")) ↔ ∃ q, w = Form.quan q := by
  rw [quanV.iff]; simp only [quanV.arms, arms_cons, arms_nil, fields_end]
  constructor
  · rintro (⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | h)
    · exact ⟨Q0, rfl⟩
    · exact ⟨Q1, rfl⟩
    · exact ⟨Q2, rfl⟩
    · exact h.elim
  · rintro ⟨_ | _ | _, rfl⟩
    · exact .inl ⟨_, rfl, rfl⟩
    · exact .inr (.inl ⟨_, rfl, rfl⟩)
    · exact .inr (.inr (.inl ⟨_, rfl, rfl⟩))

theorem word_zero (l : List (Qt B)) : den l (App Q1 (Ref "Word") (ctor "Zero" [])) = den l (Ref "Word.Nil") :=
  den_red (tb := [«theoryVersion.Word»]) (n := 100) (holds_cons (theoryVersion.findIdx (·.k == "Word")) rfl holds_nil) rfl l
theorem word_succ (l : List (Qt B)) : den l (App Q1 (Ref "Word") (ctor "Succ" [Var 0])) = den l (App Q0 (Ref "Word.Con") (Var 0)) :=
  den_red (tb := [«theoryVersion.Word»]) (n := 100) (holds_cons (theoryVersion.findIdx (·.k == "Word")) rfl holds_nil) rfl l

theorem val_word : Val w (qApp Q1 (mk B (Ref "Word")) (mk B (Form.nat n))) ↔ ∃ v, v < 2 ^ n ∧ w = bits n v := by
  induction n generalizing w with
  | zero =>
    rw [show qApp Q1 (mk B (Ref "Word")) (mk B (Form.nat 0)) = _ from word_zero [], nilV.iff]
    simp only [nilV.arms, arms_cons, arms_nil, fields_end]
    constructor
    · rintro (⟨_, rfl, rfl⟩ | h)
      · exact ⟨0, by decide, rfl⟩
      · exact h.elim
    · rintro ⟨v, -, rfl⟩; exact .inl ⟨_, rfl, rfl⟩
  | succ n ih =>
    rw [show qApp Q1 (mk B (Ref "Word")) (mk B (Form.nat (n + 1))) = _ from word_succ [mk B (Form.nat n)]]
    have e : den [mk B (Form.nat n)] (App Q0 (Ref "Word.Con") (Var 0)) = den [mk B (Form.nat n)] (cl "Word.Con" [(Q0, Var 0)]) := rfl
    rw [e, show cl "Word.Con" [(Q0, Var 0)] = App Q0 (Ref "Word.Con") (Var 0) from rfl, conV.iff]
    simp only [conV.arms, arms_cons, arms_nil, fields_end, fields_val, val_bool]
    constructor
    · rintro (⟨_, rfl, _, _, rfl, ⟨b, rfl⟩, x, _, rfl, hx, rfl⟩ | h)
      · obtain ⟨v, hv, rfl⟩ := ih.1 hx
        refine ⟨b.toNat + 2 * v, by rw [Nat.pow_succ]; have := b.toNat_le; omega, ?_⟩
        have h1 : (b.toNat + 2 * v) / 2 = v := by have := b.toNat_le; cases b <;> simp <;> omega
        have h2 : bitF (b.toNat + 2 * v) = b := by cases b <;> simp [bitF] <;> omega
        rw [bits_succ, h1, h2]; rfl
      · exact h.elim
    · rintro ⟨v, hv, rfl⟩
      rw [bits_succ]
      exact .inl ⟨_, rfl, _, _, rfl, ⟨_, rfl⟩, _, _, rfl, ih.2 ⟨v / 2, by rw [Nat.pow_succ] at hv; omega, rfl⟩, rfl⟩

theorem val_list {A : Term} {f : α → Term} (H : ∀ {l : List (Qt B)} {w}, Val w (den l A) ↔ ∃ a, w = f a) :
    Val w (den l (App Q0 (App Q0 (Ref "List") (Lab "Q2")) A)) ↔ ∃ xs : List α, w = list (xs.map f) := by
  have e : den l (App Q0 (App Q0 (Ref "List") (Lab "Q2")) A) = den [den l A] (cl "List" [(Q0, Lab "Q2"), (Q0, Var 0)]) := rfl
  rw [e]
  constructor
  · intro h
    generalize hs : sizeOf w = s
    induction s using Nat.strongRecOn generalizing w with
    | _ s ih =>
    subst hs
    have h := listV.iff.1 h
    simp only [listV.arms, arms_cons, arms_nil, fields_end, fields_val, or_false] at h
    rcases h with ⟨_, rfl, rfl⟩ | ⟨_, rfl, a, _, rfl, ha, b, _, rfl, hb, rfl⟩
    · exact ⟨[], rfl⟩
    · obtain ⟨xs, rfl⟩ := ih _ (by simp only [Tup.sizeOf_spec]; omega) hb rfl
      obtain ⟨x, rfl⟩ := H.1 ha
      exact ⟨x :: xs, rfl⟩
  · rintro ⟨xs, rfl⟩
    induction xs with
    | nil => refine listV.iff.2 ?_; simp only [listV.arms, arms_cons, arms_nil, fields_end]; exact .inl ⟨_, rfl, rfl⟩
    | cons x xs ih =>
      refine listV.iff.2 ?_
      simp only [listV.arms, arms_cons, arms_nil, fields_end, fields_val]
      exact .inr (.inl ⟨_, rfl, _, _, rfl, H.2 ⟨x, rfl⟩, _, _, rfl, ih, rfl⟩)

-- the types of names, of lists of names, of terms and of defs
abbrev byteT : Term := lit% (App Q1 (Ref "Word") (Form.nat 8))
abbrev nameT : Term := lit% (App Q0 (App Q0 (Ref "List") (Lab "Q2")) (App Q1 (Ref "Word") (Form.nat 8)))
abbrev namesT : Term := lit% (App Q0 (App Q0 (Ref "List") (Lab "Q2")) (App Q0 (App Q0 (Ref "List") (Lab "Q2")) (App Q1 (Ref "Word") (Form.nat 8))))
abbrev termsT : Term := App Q0 (App Q0 (Ref "List") (Lab "Q2")) (Ref "Term")
abbrev defsT : Term := App Q0 (App Q0 (Ref "List") (Lab "Q2")) (Ref "Def")

theorem val_byte : Val w (den l byteT) ↔ ∃ b, w = byte b := by
  refine (val_word (n := 8)).trans ⟨?_, ?_⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨UInt8.ofNat v, by simp [byte, Nat.mod_eq_of_lt hv]⟩
  · rintro ⟨b, rfl⟩; exact ⟨b.toNat, b.toNat_lt, rfl⟩

variable (nm : Naming)

theorem val_name : Val w (den l nameT) ↔ ∃ k, w = nameF nm k := by
  refine (val_list (f := byte) val_byte).trans ⟨?_, ?_⟩
  · rintro ⟨xs, rfl⟩; exact ⟨nm.of xs, by simp [nameF, nm.to_of, bytes]⟩
  · rintro ⟨k, rfl⟩; exact ⟨nm.to k, rfl⟩

theorem val_names : Val w (den l namesT) ↔ ∃ ks, w = namesF nm ks := val_list (val_name nm)

theorem fields_nat : Fields l (Sig Q1 (Ref "Nat") S) w ↔ ∃ a b, w = Tup Q1 (Form.nat a) b ∧ Fields (mk B (Form.nat a) :: l) S b :=
  fields_data fun _ => val_nat
theorem fields_bool : Fields l (Sig Q1 (Ref "Bool") S) w ↔ ∃ a b, w = Tup Q1 (Form.bool a) b ∧ Fields (mk B (Form.bool a) :: l) S b :=
  fields_data fun _ => val_bool
theorem fields_quan : Fields l (Sig Q1 (Ref "Quan") S) w ↔ ∃ a b, w = Tup Q1 (Form.quan a) b ∧ Fields (mk B (Form.quan a) :: l) S b :=
  fields_data fun _ => val_quan
theorem fields_name : Fields l (Sig Q1 nameT S) w ↔ ∃ a b, w = Tup Q1 (nameF nm a) b ∧ Fields (mk B (nameF nm a) :: l) S b :=
  fields_data fun _ => val_name nm
theorem fields_names : Fields l (Sig Q1 namesT S) w ↔ ∃ a b, w = Tup Q1 (namesF nm a) b ∧ Fields (mk B (namesF nm a) :: l) S b :=
  fields_data fun _ => val_names nm

theorem term_of {w : Term} : Val w (den l (Ref "Term")) → ∃ t, w = termF nm t := by
  intro h0
  generalize hs : sizeOf w = s
  induction s using Nat.strongRecOn generalizing w with
  | _ s ih =>
  subst hs
  have g := (termV.iff (l := l)).1 h0
  have L1 (x a b : Term) : sizeOf a < sizeOf (Tup Q1 x (Tup Q1 a b)) := by simp only [Tup.sizeOf_spec]; omega
  have L2 (x y a b : Term) : sizeOf a < sizeOf (Tup Q1 x (Tup Q1 y (Tup Q1 a b))) := by simp only [Tup.sizeOf_spec]; omega
  have L3 (x y z a b : Term) : sizeOf a < sizeOf (Tup Q1 x (Tup Q1 y (Tup Q1 z (Tup Q1 a b)))) := by simp only [Tup.sizeOf_spec]; omega
  rcases arms_cons.1 g with ⟨_, rfl, s0⟩ | g
  · obtain ⟨x, _, rfl, s1⟩ := fields_nat.1 s0
    cases fields_end.1 s1
    exact ⟨Var x, rfl⟩
  rcases arms_cons.1 g with ⟨_, rfl, s0⟩ | g
  · obtain ⟨x, _, rfl, s1⟩ := (fields_name nm).1 s0
    cases fields_end.1 s1
    exact ⟨Ref x, rfl⟩
  rcases arms_cons.1 g with ⟨_, rfl, s0⟩ | g
  · obtain ⟨x, _, rfl, hx, s1⟩ := fields_val.1 s0
    obtain ⟨y, _, rfl, hy, s2⟩ := fields_val.1 s1
    cases fields_end.1 s2
    obtain ⟨x, rfl⟩ := ih _ (L1 ..) hx rfl
    obtain ⟨y, rfl⟩ := ih _ (L2 ..) hy rfl
    exact ⟨Ann x y, rfl⟩
  rcases arms_cons.1 g with ⟨_, rfl, s0⟩ | g
  · obtain ⟨x, _, rfl, s1⟩ := fields_quan.1 s0
    obtain ⟨y, _, rfl, hy, s2⟩ := fields_val.1 s1
    obtain ⟨z, _, rfl, hz, s3⟩ := fields_val.1 s2
    cases fields_end.1 s3
    obtain ⟨y, rfl⟩ := ih _ (L2 ..) hy rfl
    obtain ⟨z, rfl⟩ := ih _ (L3 ..) hz rfl
    exact ⟨Let x y z, rfl⟩
  rcases arms_cons.1 g with ⟨_, rfl, s0⟩ | g
  · obtain ⟨x, _, rfl, hx, s1⟩ := fields_val.1 s0
    cases fields_end.1 s1
    obtain ⟨x, rfl⟩ := ih _ (L1 ..) hx rfl
    exact ⟨Typ x, rfl⟩
  rcases arms_cons.1 g with ⟨_, rfl, s0⟩ | g
  · obtain ⟨x, _, rfl, hx, s1⟩ := fields_val.1 s0
    obtain ⟨y, _, rfl, hy, s2⟩ := fields_val.1 s1
    cases fields_end.1 s2
    obtain ⟨x, rfl⟩ := ih _ (L1 ..) hx rfl
    obtain ⟨y, rfl⟩ := ih _ (L2 ..) hy rfl
    exact ⟨Term.Min x y, rfl⟩
  rcases arms_cons.1 g with ⟨_, rfl, s0⟩ | g
  · obtain ⟨x, _, rfl, s1⟩ := fields_quan.1 s0
    obtain ⟨y, _, rfl, hy, s2⟩ := fields_val.1 s1
    obtain ⟨z, _, rfl, hz, s3⟩ := fields_val.1 s2
    cases fields_end.1 s3
    obtain ⟨y, rfl⟩ := ih _ (L2 ..) hy rfl
    obtain ⟨z, rfl⟩ := ih _ (L3 ..) hz rfl
    exact ⟨All x y z, rfl⟩
  rcases arms_cons.1 g with ⟨_, rfl, s0⟩ | g
  · obtain ⟨x, _, rfl, s1⟩ := fields_quan.1 s0
    obtain ⟨y, _, rfl, hy, s2⟩ := fields_val.1 s1
    cases fields_end.1 s2
    obtain ⟨y, rfl⟩ := ih _ (L2 ..) hy rfl
    exact ⟨Lam x y, rfl⟩
  rcases arms_cons.1 g with ⟨_, rfl, s0⟩ | g
  · obtain ⟨x, _, rfl, s1⟩ := fields_quan.1 s0
    obtain ⟨y, _, rfl, hy, s2⟩ := fields_val.1 s1
    obtain ⟨z, _, rfl, hz, s3⟩ := fields_val.1 s2
    cases fields_end.1 s3
    obtain ⟨y, rfl⟩ := ih _ (L2 ..) hy rfl
    obtain ⟨z, rfl⟩ := ih _ (L3 ..) hz rfl
    exact ⟨App x y z, rfl⟩
  rcases arms_cons.1 g with ⟨_, rfl, s0⟩ | g
  · obtain ⟨x, _, rfl, s1⟩ := fields_quan.1 s0
    obtain ⟨y, _, rfl, hy, s2⟩ := fields_val.1 s1
    obtain ⟨z, _, rfl, hz, s3⟩ := fields_val.1 s2
    cases fields_end.1 s3
    obtain ⟨y, rfl⟩ := ih _ (L2 ..) hy rfl
    obtain ⟨z, rfl⟩ := ih _ (L3 ..) hz rfl
    exact ⟨Sig x y z, rfl⟩
  rcases arms_cons.1 g with ⟨_, rfl, s0⟩ | g
  · obtain ⟨x, _, rfl, s1⟩ := fields_quan.1 s0
    obtain ⟨y, _, rfl, hy, s2⟩ := fields_val.1 s1
    obtain ⟨z, _, rfl, hz, s3⟩ := fields_val.1 s2
    cases fields_end.1 s3
    obtain ⟨y, rfl⟩ := ih _ (L2 ..) hy rfl
    obtain ⟨z, rfl⟩ := ih _ (L3 ..) hz rfl
    exact ⟨Tup x y z, rfl⟩
  rcases arms_cons.1 g with ⟨_, rfl, s0⟩ | g
  · obtain ⟨x, _, rfl, hx, s1⟩ := fields_val.1 s0
    cases fields_end.1 s1
    obtain ⟨x, rfl⟩ := ih _ (L1 ..) hx rfl
    exact ⟨Prj x, rfl⟩
  rcases arms_cons.1 g with ⟨_, rfl, s0⟩ | g
  · obtain ⟨x, _, rfl, s1⟩ := (fields_names nm).1 s0
    cases fields_end.1 s1
    exact ⟨Enu x, rfl⟩
  rcases arms_cons.1 g with ⟨_, rfl, s0⟩ | g
  · obtain ⟨x, _, rfl, s1⟩ := (fields_name nm).1 s0
    cases fields_end.1 s1
    exact ⟨Lab x, rfl⟩
  rcases arms_cons.1 g with ⟨_, rfl, s0⟩ | g
  · obtain ⟨x, _, rfl, s1⟩ := (fields_name nm).1 s0
    obtain ⟨y, _, rfl, hy, s2⟩ := fields_val.1 s1
    obtain ⟨z, _, rfl, hz, s3⟩ := fields_val.1 s2
    cases fields_end.1 s3
    obtain ⟨y, rfl⟩ := ih _ (L2 ..) hy rfl
    obtain ⟨z, rfl⟩ := ih _ (L3 ..) hz rfl
    exact ⟨Mat x y z, rfl⟩
  rcases arms_cons.1 g with ⟨_, rfl, s0⟩ | g
  · cases fields_end.1 s0
    exact ⟨Efq, rfl⟩
  rcases arms_cons.1 g with ⟨_, rfl, s0⟩ | g
  · obtain ⟨x, _, rfl, hx, s1⟩ := fields_val.1 s0
    obtain ⟨y, _, rfl, hy, s2⟩ := fields_val.1 s1
    obtain ⟨z, _, rfl, hz, s3⟩ := fields_val.1 s2
    cases fields_end.1 s3
    obtain ⟨x, rfl⟩ := ih _ (L1 ..) hx rfl
    obtain ⟨y, rfl⟩ := ih _ (L2 ..) hy rfl
    obtain ⟨z, rfl⟩ := ih _ (L3 ..) hz rfl
    exact ⟨Eql x y z, rfl⟩
  rcases arms_cons.1 g with ⟨_, rfl, s0⟩ | g
  · cases fields_end.1 s0
    exact ⟨Rfl, rfl⟩
  rcases arms_cons.1 g with ⟨_, rfl, s0⟩ | g
  · obtain ⟨x, _, rfl, hx, s1⟩ := fields_val.1 s0
    obtain ⟨y, _, rfl, hy, s2⟩ := fields_val.1 s1
    obtain ⟨z, _, rfl, hz, s3⟩ := fields_val.1 s2
    cases fields_end.1 s3
    obtain ⟨x, rfl⟩ := ih _ (L1 ..) hx rfl
    obtain ⟨y, rfl⟩ := ih _ (L2 ..) hy rfl
    obtain ⟨z, rfl⟩ := ih _ (L3 ..) hz rfl
    exact ⟨Rwt x y z, rfl⟩
  exact (arms_nil.1 g).elim

-- the arm at i of a type
theorem arm_at {arms : List (String × Term)} (i : Nat) (h : arms[i]? = some (k, S)) (hf : Fields l S b) :
    ∃ p ∈ arms, ∃ b', Tup Q1 (Lab k) b = Tup Q1 (Lab p.1) b' ∧ Fields l p.2 b' := ⟨_, List.mem_of_getElem? h, _, rfl, hf⟩

theorem term_val : ∀ t, ∀ {l : List (Qt B)}, Val (termF nm t) (den l (Ref "Term"))
  | Var x, _ => termV.iff.2 (arm_at 0 rfl (fields_nat.2 ⟨x, _, rfl, fields_end.2 rfl⟩))
  | Ref x, _ => termV.iff.2 (arm_at 1 rfl ((fields_name nm).2 ⟨x, _, rfl, fields_end.2 rfl⟩))
  | Ann x y, _ => termV.iff.2 (arm_at 2 rfl (fields_val.2 ⟨_, _, rfl, term_val x, fields_val.2 ⟨_, _, rfl, term_val y, fields_end.2 rfl⟩⟩))
  | Let x y z, _ => termV.iff.2 (arm_at 3 rfl (fields_quan.2 ⟨x, _, rfl, fields_val.2 ⟨_, _, rfl, term_val y, fields_val.2 ⟨_, _, rfl, term_val z, fields_end.2 rfl⟩⟩⟩))
  | Typ x, _ => termV.iff.2 (arm_at 4 rfl (fields_val.2 ⟨_, _, rfl, term_val x, fields_end.2 rfl⟩))
  | Term.Min x y, _ => termV.iff.2 (arm_at 5 rfl (fields_val.2 ⟨_, _, rfl, term_val x, fields_val.2 ⟨_, _, rfl, term_val y, fields_end.2 rfl⟩⟩))
  | All x y z, _ => termV.iff.2 (arm_at 6 rfl (fields_quan.2 ⟨x, _, rfl, fields_val.2 ⟨_, _, rfl, term_val y, fields_val.2 ⟨_, _, rfl, term_val z, fields_end.2 rfl⟩⟩⟩))
  | Lam x y, _ => termV.iff.2 (arm_at 7 rfl (fields_quan.2 ⟨x, _, rfl, fields_val.2 ⟨_, _, rfl, term_val y, fields_end.2 rfl⟩⟩))
  | App x y z, _ => termV.iff.2 (arm_at 8 rfl (fields_quan.2 ⟨x, _, rfl, fields_val.2 ⟨_, _, rfl, term_val y, fields_val.2 ⟨_, _, rfl, term_val z, fields_end.2 rfl⟩⟩⟩))
  | Sig x y z, _ => termV.iff.2 (arm_at 9 rfl (fields_quan.2 ⟨x, _, rfl, fields_val.2 ⟨_, _, rfl, term_val y, fields_val.2 ⟨_, _, rfl, term_val z, fields_end.2 rfl⟩⟩⟩))
  | Tup x y z, _ => termV.iff.2 (arm_at 10 rfl (fields_quan.2 ⟨x, _, rfl, fields_val.2 ⟨_, _, rfl, term_val y, fields_val.2 ⟨_, _, rfl, term_val z, fields_end.2 rfl⟩⟩⟩))
  | Prj x, _ => termV.iff.2 (arm_at 11 rfl (fields_val.2 ⟨_, _, rfl, term_val x, fields_end.2 rfl⟩))
  | Enu x, _ => termV.iff.2 (arm_at 12 rfl ((fields_names nm).2 ⟨x, _, rfl, fields_end.2 rfl⟩))
  | Lab x, _ => termV.iff.2 (arm_at 13 rfl ((fields_name nm).2 ⟨x, _, rfl, fields_end.2 rfl⟩))
  | Mat x y z, _ => termV.iff.2 (arm_at 14 rfl ((fields_name nm).2 ⟨x, _, rfl, fields_val.2 ⟨_, _, rfl, term_val y, fields_val.2 ⟨_, _, rfl, term_val z, fields_end.2 rfl⟩⟩⟩))
  | Efq, _ => termV.iff.2 (arm_at 15 rfl (fields_end.2 rfl))
  | Eql x y z, _ => termV.iff.2 (arm_at 16 rfl (fields_val.2 ⟨_, _, rfl, term_val x, fields_val.2 ⟨_, _, rfl, term_val y, fields_val.2 ⟨_, _, rfl, term_val z, fields_end.2 rfl⟩⟩⟩))
  | Rfl, _ => termV.iff.2 (arm_at 17 rfl (fields_end.2 rfl))
  | Rwt x y z, _ => termV.iff.2 (arm_at 18 rfl (fields_val.2 ⟨_, _, rfl, term_val x, fields_val.2 ⟨_, _, rfl, term_val y, fields_val.2 ⟨_, _, rfl, term_val z, fields_end.2 rfl⟩⟩⟩))

theorem val_term : Val w (den l (Ref "Term")) ↔ ∃ t, w = termF nm t := ⟨term_of nm, fun ⟨_, h⟩ => h ▸ term_val nm _⟩
theorem val_terms : Val w (den l termsT) ↔ ∃ ts, w = termsF nm ts := val_list (val_term nm)
theorem fields_term : Fields l (Sig Q1 (Ref "Term") S) w ↔ ∃ a b, w = Tup Q1 (termF nm a) b ∧ Fields (mk B (termF nm a) :: l) S b :=
  fields_data fun _ => val_term nm
theorem fields_terms : Fields l (Sig Q1 termsT S) w ↔ ∃ a b, w = Tup Q1 (termsF nm a) b ∧ Fields (mk B (termsF nm a) :: l) S b :=
  fields_data fun _ => val_terms nm

theorem val_def : Val w (den l (Ref "Def")) ↔ ∃ d, w = defF nm d := by
  constructor
  · intro h
    rcases arms_cons.1 (defV.iff.1 h) with ⟨_, rfl, s0⟩ | h
    · obtain ⟨k, _, rfl, s1⟩ := (fields_name nm).1 s0
      obtain ⟨T, _, rfl, s2⟩ := (fields_term nm).1 s1
      obtain ⟨v, _, rfl, s3⟩ := (fields_term nm).1 s2
      obtain ⟨o, _, rfl, s4⟩ := fields_bool.1 s3
      cases fields_end.1 s4
      exact ⟨⟨k, T, v, o⟩, rfl⟩
    · exact (arms_nil.1 h).elim
  · rintro ⟨d, rfl⟩
    exact defV.iff.2 (arm_at 0 rfl ((fields_name nm).2 ⟨_, _, rfl, (fields_term nm).2 ⟨_, _, rfl, (fields_term nm).2 ⟨_, _, rfl,
      fields_bool.2 ⟨_, _, rfl, fields_end.2 rfl⟩⟩⟩⟩))
theorem val_defs : Val w (den l defsT) ↔ ∃ ds, w = defsF nm ds := val_list (val_def nm)
theorem fields_def : Fields l (Sig Q1 (Ref "Def") S) w ↔ ∃ a b, w = Tup Q1 (defF nm a) b ∧ Fields (mk B (defF nm a) :: l) S b :=
  fields_data fun _ => val_def nm

end Sound
