import Solver.scripts.Lean.Forms

-- Funs
-- ====
--
-- The functions of the Bend theory on data forms: each gives the form of what the kernel's function
-- gives, up to conversion. ⟪"f" Q1 x Q2 y⟫ is the call f(x, y) at classes of terms.

open Quan Term

set_option linter.unusedSimpArgs false

namespace Sound

syntax "⟪" str (ppSpace term:max ppSpace term:max)* "⟫" : term
macro_rules
  | `(⟪$k:str⟫) => `(mk _ (Ref $k))
  | `(⟪$k:str $qs:term $xs:term $[$rs:term $ys:term]*⟫) => do
    let mut e ← `(qApp $qs (mk _ (Ref $k)) $xs)
    for r in rs, y in ys do e ← `(qApp $r $e $y)
    return e

-- a call on terms, for the commands reds
def cl (k : String) (xs : List Arg) : Term := spine (Ref k) xs

reds and' := each Forms.bool fun b => cl "Bool.and" [(Q1, b), (Q1, Var 10)]
reds or' := each Forms.bool fun b => cl "Bool.or" [(Q1, b), (Q1, Var 10)]
reds not' := each Forms.bool fun b => cl "Bool.not" [(Q1, b)]
reds cmp_is_eq := each Forms.cmp fun b => cl "Cmp.is__eq" [(Q1, b)]
reds cmp_is_lt := each Forms.cmp fun b => cl "Cmp.is__lt" [(Q1, b)]
reds cmp_is_le := each Forms.cmp fun b => cl "Cmp.is__le" [(Q1, b)]
reds bool_cmp := each2 Forms.bool Forms.bool fun a b => cl "Bool.cmp" [(Q1, a), (Q1, b)]
reds word_fin := each Forms.cmp fun o => cl "Word.cmp.fin" [(Q1, Var 10), (Q1, Var 11), (Q1, o)]
reds word_cmp_0 := [("Zero", cl "Word.cmp" [(Q1, ctor "Zero" []), (Q1, Var 0), (Q1, Var 1)])]
reds word_cmp_1 := [("Succ", cl "Word.cmp" [(Q1, ctor "Succ" [Var 0]), (Q1, ctor "WCon" [Var 1, Var 2]), (Q1, ctor "WCon" [Var 3, Var 4])])]
reds! byte_is_eq ["Word.cmp"] := [("all", cl "Byte.is__eq" [(Q1, Var 0), (Q1, Var 1)])]
reds name_is_eq ["Byte.is__eq"] := each2 Forms.list Forms.list fun a b => cl "Name.is__eq" [(Q1, a), (Q1, b)]
reds nat_cmp := each2 Forms.nat Forms.nat fun a b => cl "Nat.cmp" [(Q1, a), (Q1, b)]
reds! nat_lt ["Nat.cmp"] := [("all", cl "Nat.is__lt" [(Q1, Var 0), (Q1, Var 1)])]
reds! nat_le ["Nat.cmp"] := [("all", cl "Nat.is__le" [(Q1, Var 0), (Q1, Var 1)])]
reds! nat_eq ["Nat.cmp"] := [("all", cl "Nat.is__eq" [(Q1, Var 0), (Q1, Var 1)])]
reds nat_add := each Forms.nat fun a => cl "Nat.add" [(Q1, a), (Q1, Var 10)]
reds nat_sub := each2 Forms.nat Forms.nat fun a b => cl "Nat.sub" [(Q1, a), (Q1, b)]

reds env_sub := [("Nil", cl "Env.sub" [(Q1, ctor "Nil" []), (Q1, Var 0)]),
  ("Con_Zero", cl "Env.sub" [(Q1, ctor "Con" [Var 0, Var 1]), (Q1, ctor "Zero" [])]),
  ("Con_Succ", cl "Env.sub" [(Q1, ctor "Con" [Var 0, Var 1]), (Q1, ctor "Succ" [Var 2])])]
reds shift_at ["Nat.add"] := each Forms.bool fun b => cl "Term.shift.at" [(Q1, b), (Q1, Var 10), (Q1, Var 11)]
reds shift ["Nat.is__lt", "Term.shift.at"] := each Forms.term fun t => cl "Term.shift" [(Q1, t), (Q2, Var 10), (Q2, Var 11)]
reds lift_at := each Forms.bool fun b => cl "Term.lift.at" [(Q1, b), (Q1, Var 10), (Q1, Var 11)]
reds lift ["Nat.is__lt", "Term.lift.at", "Env.sub", "Nat.sub", "Term.shift"] :=
  each Forms.nat fun d => cl "Term.lift" [(Q2, Var 10), (Q2, d), (Q2, Var 11)]
reds subst ["Term.lift"] := each Forms.term fun t => cl "Term.subst" [(Q1, t), (Q2, Var 10), (Q2, Var 11)]
reds! inst' ["Term.subst"] := [("all", cl "Term.inst" [(Q1, Var 0), (Q1, Var 1)])]
reds! up' ["Term.shift"] := [("all", cl "Term.up" [(Q1, Var 0)])]
reds! at_pair ["Term.shift", "Term.subst"] := [("all", cl "Term.at__pair" [(Q1, Var 0), (Q1, Var 1)])]
reds is_closed ["Nat.is__lt", "Bool.and"] := each Forms.term fun t => cl "Term.is__closed" [(Q1, t), (Q2, Var 10)]

variable {B : Book} [Code B]

-- Bools and Nats
-- --------------

omit [Code B] in
theorem nat_zero : qTup Q1 (mk B (Lab "Zero")) (mk B (Lab "()")) = mk B (Form.nat 0) := rfl
omit [Code B] in
theorem nat_succ : qTup Q1 (mk B (Lab "Succ")) (qTup Q1 (mk B (Form.nat n)) (mk B (Lab "()"))) = mk B (Form.nat (n + 1)) := rfl

-- the simp sets: push takes a form apart, up to its unknown parts
macro "push" : tactic => `(tactic| simp only [ctor, List.foldr, mk_App, mk_Tup, bend, Form.bool, Form.nat, ite_true, ite_false, Bool.false_eq_true])

theorem and_q : ⟪"Bool.and" Q1 (mk B (Form.bool a)) Q1 (mk B (Form.bool b))⟫ = mk B (Form.bool (a && b)) := by
  cases a <;> push <;> simp
theorem or_q : ⟪"Bool.or" Q1 (mk B (Form.bool a)) Q1 (mk B (Form.bool b))⟫ = mk B (Form.bool (a || b)) := by
  cases a <;> push <;> simp
theorem not_q : ⟪"Bool.not" Q1 (mk B (Form.bool a))⟫ = mk B (Form.bool !a) := by cases a <;> push <;> simp

theorem cmp_is_eq_q : ⟪"Cmp.is__eq" Q1 (mk B (cmpF o))⟫ = mk B (Form.bool (o == .eq)) := by cases o <;> simp only [cmpF] <;> push <;> rfl
theorem cmp_is_lt_q : ⟪"Cmp.is__lt" Q1 (mk B (cmpF o))⟫ = mk B (Form.bool (o == .lt)) := by cases o <;> simp only [cmpF] <;> push <;> rfl
theorem cmp_is_le_q : ⟪"Cmp.is__le" Q1 (mk B (cmpF o))⟫ = mk B (Form.bool (o != .gt)) := by cases o <;> simp only [cmpF] <;> push <;> rfl

theorem nat_cmp_q : ∀ {a b : Nat}, ⟪"Nat.cmp" Q1 (mk B (Form.nat a)) Q1 (mk B (Form.nat b))⟫ = mk B (cmpF (compare a b))
  | 0, 0 => by push; rfl
  | 0, b + 1 => by push; rfl
  | a + 1, 0 => by push; rfl
  | a + 1, b + 1 => by
    push; rw [nat_cmp_q]
    have : compare (a + 1) (b + 1) = compare a b := by simp [Nat.compare_eq_ite_lt]
    rw [this]

theorem nat_lt_q : ⟪"Nat.is__lt" Q1 (mk B (Form.nat a)) Q1 (mk B (Form.nat b))⟫ = mk B (Form.bool (decide (a < b))) := by
  rw [nat_lt.all, nat_cmp_q, cmp_is_lt_q]; congr 2; rw [Bool.eq_iff_iff]; simp [Nat.compare_eq_lt]
theorem nat_le_q : ⟪"Nat.is__le" Q1 (mk B (Form.nat a)) Q1 (mk B (Form.nat b))⟫ = mk B (Form.bool (decide (a ≤ b))) := by
  rw [nat_le.all, nat_cmp_q, cmp_is_le_q]; congr 2; rw [Bool.eq_iff_iff]; simp [Nat.compare_ne_gt]
theorem nat_eq_q : ⟪"Nat.is__eq" Q1 (mk B (Form.nat a)) Q1 (mk B (Form.nat b))⟫ = mk B (Form.bool (decide (a = b))) := by
  rw [nat_eq.all, nat_cmp_q, cmp_is_eq_q]; congr 2; rw [Bool.eq_iff_iff]; simp [Nat.compare_eq_eq]
theorem nat_add_q : ⟪"Nat.add" Q1 (mk B (Form.nat a)) Q1 (mk B (Form.nat b))⟫ = mk B (Form.nat (a + b)) := by
  induction a with
  | zero => push; simp
  | succ a ih => push; rw [ih, nat_succ]; congr 2; omega
theorem nat_sub_q : ∀ {a b : Nat}, ⟪"Nat.sub" Q1 (mk B (Form.nat a)) Q1 (mk B (Form.nat b))⟫ = mk B (Form.nat (a - b))
  | 0, 0 => by push; rfl
  | 0, b + 1 => by push; simp [Form.nat, ctor, mk_Tup]
  | a + 1, 0 => by push; rfl
  | a + 1, b + 1 => by push; rw [nat_sub_q]; congr 2; omega

-- Names
-- -----

-- a bit, as bits writes it
def bitF (v : Nat) : Bool := decide (v % 2 = 1)
theorem bits_succ : bits (n + 1) v = ctor "WCon" [Form.bool (bitF v), bits n (v / 2)] := by simp [bits, Form.bool, bitF]

theorem word_cmp_q : ∀ {n v w : Nat}, ∃ o,
    ⟪"Word.cmp" Q1 (mk B (Form.nat n)) Q1 (mk B (bits n v)) Q1 (mk B (bits n w))⟫ = mk B (cmpF o) ∧ (o = .eq ↔ v % 2 ^ n = w % 2 ^ n)
  | 0, v, w => ⟨.eq, by simp only [bits]; push; rfl, by simp [Nat.mod_one]⟩
  | n + 1, v, w => by
    obtain ⟨o, h, e⟩ := word_cmp_q (n := n) (v := v / 2) (w := w / 2)
    have ev : v % 2 ^ (n + 1) = v % 2 + 2 * (v / 2 % 2 ^ n) := by rw [Nat.pow_succ', Nat.mod_mul]
    have ew : w % 2 ^ (n + 1) = w % 2 + 2 * (w / 2 % 2 ^ n) := by rw [Nat.pow_succ', Nat.mod_mul]
    simp only [bits_succ]
    simp only [ctor, List.foldr, mk_App, mk_Tup, bend, Form.nat, h]
    cases o with
    | lt => refine ⟨.lt, by simp only [cmpF]; push, ?_⟩; simp only [reduceCtorEq, false_iff] at e ⊢; omega
    | gt => refine ⟨.gt, by simp only [cmpF]; push, ?_⟩; simp only [reduceCtorEq, false_iff] at e ⊢; omega
    | eq =>
      have e := e.1 rfl
      rcases Nat.mod_two_eq_zero_or_one v with hv | hv <;> rcases Nat.mod_two_eq_zero_or_one w with hw | hw <;>
        simp only [bitF, hv, hw, cmpF] <;> simp only [decide_true, show decide (0 = 1) = false from rfl] <;> push
      · exact ⟨.eq, rfl, by simp; omega⟩
      · exact ⟨.lt, rfl, by simp; omega⟩
      · exact ⟨.gt, rfl, by simp; omega⟩
      · exact ⟨.eq, rfl, by simp; omega⟩

theorem byte_is_eq_q {x y : UInt8} : ⟪"Byte.is__eq" Q1 (mk B (byte x)) Q1 (mk B (byte y))⟫ = mk B (Form.bool (x == y)) := by
  obtain ⟨o, h, e⟩ := word_cmp_q (B := B) (n := 8) (v := x.toNat) (w := y.toNat)
  rw [byte_is_eq.all]
  refine (congrArg (qApp Q1 (mk B (Ref "Cmp.is__eq"))) h).trans (cmp_is_eq_q.trans ?_)
  congr 2
  rw [Nat.mod_eq_of_lt x.toNat_lt, Nat.mod_eq_of_lt y.toNat_lt, UInt8.toNat_inj] at e
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, e]

theorem bytes_is_eq_q : ∀ {xs ys : List UInt8}, ⟪"Name.is__eq" Q1 (mk B (bytes xs)) Q1 (mk B (bytes ys))⟫ = mk B (Form.bool (xs == ys))
  | [], [] => by simp only [bytes, List.map, list]; push; rfl
  | [], _ :: _ => by simp only [bytes, List.map, list]; push; rfl
  | _ :: _, [] => by simp only [bytes, List.map, list]; push; rfl
  | x :: xs, y :: ys => by
    have := bytes_is_eq_q (xs := xs) (ys := ys)
    simp only [bytes, List.map, list] at this ⊢
    simp only [ctor, List.foldr, mk_App, mk_Tup, bend, this, byte_is_eq_q, and_q, List.cons_beq_cons]

theorem name_is_eq_q (nm : Naming) : ⟪"Name.is__eq" Q1 (mk B (nameF nm j)) Q1 (mk B (nameF nm k))⟫ = mk B (Form.bool (decide (j = k))) := by
  refine bytes_is_eq_q.trans ?_
  congr 2; rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]; exact ⟨nm.inj, congrArg _⟩

-- Terms
-- -----

variable (nm : Naming)

-- the variables from c on move up by d
def shifts (d c : Nat) (i : Nat) : Nat := if i < c then i else i + d

theorem shifts_succ : shifts d (c + 1) = Ren.up (shifts d c) := by
  funext i; cases i <;> simp [shifts, Ren.up] <;> split <;> omega

theorem shifts_zero : shifts d 0 = (· + d) := by funext i; simp [shifts]

theorem env_sub_q : ∀ {e : List Term} {i : Nat},
    ⟪"Env.sub" Q1 (mk B (termsF nm e)) Q1 (mk B (Form.nat i))⟫ = mk B (termF nm (Env.sub e i))
  | [], i => by simp only [termsF, List.map, list, Env.sub, termF]; push
  | x :: e, 0 => by simp only [termsF, List.map, list, Env.sub, termF]; push
  | x :: e, i + 1 => by
    have := env_sub_q (e := e) (i := i)
    simp only [termsF, List.map, list, Env.sub, termF] at this ⊢; push; exact this

theorem shift_q : ⟪"Term.shift" Q1 (mk B (termF nm t)) Q2 (mk B (Form.nat d)) Q2 (mk B (Form.nat c))⟫ = mk B (termF nm (ren (shifts d c) t)) := by
  induction t generalizing c
  case Var i =>
    simp only [termF, ren, ctor, List.foldr, mk_Tup, bend, nat_lt_q]
    by_cases h : i < c <;> simp only [h, shifts, decide_true, decide_false, Form.bool, ctor, List.foldr, mk_Tup, bend, ite_true, ite_false, Bool.false_eq_true, nat_add_q]
  all_goals simp only [termF, ren, ctor, List.foldr, mk_Tup, bend, nat_succ, *, shifts_succ]

theorem lift_q : ⟪"Term.lift" Q2 (mk B (termsF nm e)) Q2 (mk B (Form.nat d)) Q2 (mk B (Form.nat i))⟫ = mk B (termF nm (Subst.lift (Env.sub e) d i)) := by
  cases d with
  | zero =>
    have := env_sub_q (B := B) nm (e := e) (i := i)
    simp only [Form.nat, ctor, List.foldr, mk_Tup, bend, this]
    simp [Subst.lift]
  | succ p =>
    simp only [Form.nat, ctor, List.foldr, mk_Tup, bend]
    simp only [nat_succ, nat_zero, nat_sub_q, env_sub_q, shift_q, nat_lt_q]
    by_cases h : i < p + 1 <;> simp only [h, Subst.lift, decide_true, decide_false, Form.bool, ctor, List.foldr, mk_Tup, bend, ite_true, ite_false, Bool.false_eq_true, shifts_zero, Nat.add_one_ne_zero, termF]

theorem subk_q : ⟪"Term.subst" Q1 (mk B (termF nm t)) Q2 (mk B (termsF nm e)) Q2 (mk B (Form.nat d))⟫ = mk B (termF nm (subk (Env.sub e) d t)) := by
  induction t generalizing d
  case Var i => simp only [termF, subk, ctor, List.foldr, mk_Tup, bend, lift_q]
  all_goals simp only [termF, subk, ctor, List.foldr, mk_Tup, bend, nat_succ, *]

theorem lift_zero : Subst.lift s 0 = s := by funext i; simp [Subst.lift]

theorem subst_q : ⟪"Term.subst" Q1 (mk B (termF nm t)) Q2 (mk B (termsF nm e)) Q2 (mk B (Form.nat 0))⟫ = mk B (termF nm (sub (Env.sub e) t)) := by
  rw [subk_q, subk_sub, lift_zero]

theorem one_env : Subst.one v = Env.sub [v] := by funext i; cases i <;> rfl

theorem inst_q : ⟪"Term.inst" Q1 (mk B (termF nm f)) Q1 (mk B (termF nm v))⟫ = mk B (termF nm (inst f v)) := by
  rw [inst, one_env, ← subst_q, inst'.all]; rfl

theorem up_q : ⟪"Term.up" Q1 (mk B (termF nm t))⟫ = mk B (termF nm (ren Nat.succ t)) := by
  have := shift_q (B := B) nm (t := t) (d := 1) (c := 0)
  rw [shifts_zero] at this
  rw [up'.all]; exact this

theorem at_pair_q : ⟪"Term.at__pair" Q1 (mk B (Form.quan r)) Q1 (mk B (termF nm P))⟫ = mk B (termF nm (sub (Subst.tup r) P)) := by
  have h1 := shift_q (B := B) nm (t := P) (d := 2) (c := 1)
  have h2 := subst_q (B := B) nm (t := ren (shifts 2 1) P) (e := [Tup r (Var 1) (Var 0)])
  have e : sub (Env.sub [Tup r (Var 1) (Var 0)]) (ren (shifts 2 1) P) = sub (Subst.tup r) P := by
    rw [sub_ren]; congr 1; funext i
    cases i with
    | zero => rfl
    | succ i => simp [shifts, Env.sub, Subst.tup]
  rw [e, ← h1] at h2
  rw [at_pair.all]; exact h2

-- each free variable of t is below d
def below : Term → Nat → Bool
  | Var i, d => decide (i < d)
  | Ref _, _ | Enu _, _ | Lab _, _ | Efq, _ | Rfl, _ => true
  | Ann a b, d | Term.Min a b, d | App _ a b, d | Tup _ a b, d | Mat _ a b, d => below a d && below b d
  | Let _ a b, d | All _ a b, d | Sig _ a b, d => below a d && below b (d + 1)
  | Typ a, d | Prj a, d => below a d
  | Lam _ a, d => below a (d + 1)
  | Eql a b c, d => below a d && below b d && below c d
  | Rwt a b c, d => below a d && below b (d + 2) && below c d

theorem is_closed_q : ⟪"Term.is__closed" Q1 (mk B (termF nm t)) Q2 (mk B (Form.nat d))⟫ = mk B (Form.bool (below t d)) := by
  induction t generalizing d
  case Var i => simp only [termF, ctor, List.foldr, mk_Tup, bend, nat_lt_q, below]
  all_goals simp only [termF, ctor, List.foldr, mk_Tup, bend, nat_succ, *, and_q, below] <;> rfl

theorem up_fix {s : Subst} {d : Nat} (h : ∀ i < d, s i = Var i) : ∀ i < d + 1, Subst.up s i = Var i
  | 0, _ => rfl
  | i + 1, l => by simp [Subst.up, h i (by omega), ren]

theorem below_sub : ∀ {t : Term} {d s}, below t d = true → (∀ i < d, s i = Var i) → sub s t = t
  | Var i, _, _, hb, h => by simp only [below, decide_eq_true_iff] at hb; exact h i hb
  | Ref _, _, _, _, _ | Enu _, _, _, _, _ | Lab _, _, _, _, _ | Efq, _, _, _, _ | Rfl, _, _, _, _ => rfl
  | Ann _ _, _, _, hb, h => by simp only [below, Bool.and_eq_true] at hb; simp only [sub, below_sub hb.1 h, below_sub hb.2 h]
  | Term.Min _ _, _, _, hb, h => by simp only [below, Bool.and_eq_true] at hb; simp only [sub, below_sub hb.1 h, below_sub hb.2 h]
  | App _ _ _, _, _, hb, h => by simp only [below, Bool.and_eq_true] at hb; simp only [sub, below_sub hb.1 h, below_sub hb.2 h]
  | Tup _ _ _, _, _, hb, h => by simp only [below, Bool.and_eq_true] at hb; simp only [sub, below_sub hb.1 h, below_sub hb.2 h]
  | Mat _ _ _, _, _, hb, h => by simp only [below, Bool.and_eq_true] at hb; simp only [sub, below_sub hb.1 h, below_sub hb.2 h]
  | Let _ _ _, _, _, hb, h => by simp only [below, Bool.and_eq_true] at hb; simp only [sub, below_sub hb.1 h, below_sub hb.2 (up_fix h)]
  | All _ _ _, _, _, hb, h => by simp only [below, Bool.and_eq_true] at hb; simp only [sub, below_sub hb.1 h, below_sub hb.2 (up_fix h)]
  | Sig _ _ _, _, _, hb, h => by simp only [below, Bool.and_eq_true] at hb; simp only [sub, below_sub hb.1 h, below_sub hb.2 (up_fix h)]
  | Typ _, _, _, hb, h | Prj _, _, _, hb, h => by simp only [below] at hb; simp only [sub, below_sub hb h]
  | Lam _ _, _, _, hb, h => by simp only [below] at hb; simp only [sub, below_sub hb (up_fix h)]
  | Eql _ _ _, _, _, hb, h => by
    simp only [below, Bool.and_eq_true] at hb; simp only [sub, below_sub hb.1.1 h, below_sub hb.1.2 h, below_sub hb.2 h]
  | Rwt _ _ _, _, _, hb, h => by
    simp only [below, Bool.and_eq_true] at hb
    simp only [sub, below_sub hb.1.1 h, below_sub hb.1.2 (up_fix (up_fix h)), below_sub hb.2 h]

theorem below_closed (h : below t 0 = true) : Term.Closed t := fun _ => below_sub h nofun

-- a term that a shift from d on keeps has its variables below d
theorem ren_below : ren (shifts 1 d) t = t → below t d = true := by
  induction t generalizing d <;> intro h <;> simp only [ren, ← shifts_succ, Term.Var.injEq, Term.Ann.injEq, Term.Let.injEq, Term.Typ.injEq,
      Term.Min.injEq, Term.All.injEq, Term.Lam.injEq, Term.App.injEq, Term.Sig.injEq,
      Term.Tup.injEq, Term.Prj.injEq, Term.Enu.injEq, Term.Lab.injEq, Term.Mat.injEq,
      Term.Eql.injEq, Term.Rwt.injEq, true_and] at h <;> simp only [below, Bool.and_eq_true, decide_eq_true_iff]
  case Var i => unfold shifts at h; split at h <;> omega
  all_goals simp_all

theorem closed_below (h : Term.Closed t) : below t 0 = true := ren_below (closed_ren h)

end Sound
