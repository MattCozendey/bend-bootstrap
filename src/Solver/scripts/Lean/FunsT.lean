import Solver.scripts.Lean.Funs

-- FunsT
-- =====
--
-- The functions of src/Theory/impl.bend and what they use of src/Eval/impl.bend, on data forms.

open Quan Term

set_option linter.unusedSimpArgs false

namespace Sound

reds! quan_eq := each2 Forms.quan Forms.quan fun a b => cl "Quan.is__eq" [(Q1, a), (Q1, b)]
reds! quan_lin := each Forms.quan fun a => cl "Quan.lin" [(Q1, a)]
reds! lams_as ["Bool.or", "Quan.is__eq", "Quan.lin"] := [("all", cl "Quan.lams__as" [(Q2, Var 0), (Q2, Var 1)])]
reds! term_quan ["Quan.name"] := [("all", cl "Term.quan" [(Q1, Var 0)])]
reds! T1' ["Quan.name", "Term.quan"] := [("all", cl "Term.T1" [])]
reds! T2' ["Quan.name", "Term.quan"] := [("all", cl "Term.T2" [])]
reds! kindof' ["Term.T1", "Term.T2"] := each Forms.quan fun a => cl "Term.kindof" [(Q1, a), (Q1, Var 10)]
reds! quans ["Quan.name"] := [("all", cl "Names.quans" [])]
reds! quan_name := each Forms.quan fun a => cl "Quan.name" [(Q1, a)]
reds is_quan ["Name.is__eq", "Quan.name"] := each Forms.term fun t => cl "Term.is__quan" [(Q1, t), (Q1, Var 10)]
reds! qmin' ["Term.is__quan", "Bool.and", "Term.qmin.pick"] := [("all", cl "Term.qmin" [(Q2, Var 0), (Q2, Var 1)])]
reds names_has ["Name.is__eq", "Bool.or"] := each Forms.list fun t => cl "Names.has" [(Q1, t), (Q2, Var 10)]
reds names_within ["Names.has", "Bool.and"] := each Forms.list fun t => cl "Names.within" [(Q1, t), (Q2, Var 10)]
reds erase_if := each Forms.bool fun t => cl "Names.erase.if" [(Q1, t), (Q1, Var 10), (Q1, Var 11), (Q1, Var 12)]
reds names_erase ["Name.is__eq", "Names.erase.if"] := each Forms.list fun t => cl "Names.erase" [(Q1, t), (Q2, Var 10)]
reds ctx_get := [("Nil", cl "Ctx.get" [(Q1, ctor "Nil" []), (Q1, Var 0)]),
  ("Con_Zero", cl "Ctx.get" [(Q1, ctor "Con" [Var 0, Var 1]), (Q1, ctor "Zero" [])]),
  ("Con_Succ", cl "Ctx.get" [(Q1, ctor "Con" [Var 0, Var 1]), (Q1, ctor "Succ" [Var 2])])]
reds! quan_live := each Forms.quan fun a => cl "Quan.live" [(Q1, a)]
reds! lives_as := each2 Forms.quan Forms.quan fun a b => cl "Quan.lives__as" [(Q1, a), (Q1, b)]
reds! quan_fld := each Forms.quan fun a => cl "Quan.fld" [(Q1, a), (Q1, Var 10)]
reds get_if := each Forms.bool fun t => cl "Book.get.if" [(Q1, t), (Q1, Var 10), (Q1, Var 11)]
reds book_get ["Name.is__eq", "Book.get.if"] := [("Nil", cl "Book.get" [(Q1, ctor "Nil" []), (Q2, Var 0)]),
  ("Con", cl "Book.get" [(Q1, ctor "Con" [ctor "Def" [Var 0, Var 1, Var 2, Var 3], Var 4]), (Q2, Var 10)])]

variable {B : Book} [Code B]

theorem quan_eq_q : ⟪"Quan.is__eq" Q1 (mk B (Form.quan p)) Q1 (mk B (Form.quan q))⟫ = mk B (Form.bool (decide (p = q))) := by
  cases p <;> cases q <;> first
    | exact quan_eq.«Quan.Q0_Quan.Q0» | exact quan_eq.«Quan.Q0_Quan.Q1» | exact quan_eq.«Quan.Q0_Quan.Q2»
    | exact quan_eq.«Quan.Q1_Quan.Q0» | exact quan_eq.«Quan.Q1_Quan.Q1» | exact quan_eq.«Quan.Q1_Quan.Q2»
    | exact quan_eq.«Quan.Q2_Quan.Q0» | exact quan_eq.«Quan.Q2_Quan.Q1» | exact quan_eq.«Quan.Q2_Quan.Q2»

theorem lives_as_q : ⟪"Quan.lives__as" Q1 (mk B (Form.quan p)) Q1 (mk B (Form.quan q))⟫ = mk B (Form.bool (decide (p.live = q.live))) := by
  cases p <;> cases q <;> first
    | exact lives_as.«Quan.Q0_Quan.Q0» | exact lives_as.«Quan.Q0_Quan.Q1» | exact lives_as.«Quan.Q0_Quan.Q2»
    | exact lives_as.«Quan.Q1_Quan.Q0» | exact lives_as.«Quan.Q1_Quan.Q1» | exact lives_as.«Quan.Q1_Quan.Q2»
    | exact lives_as.«Quan.Q2_Quan.Q0» | exact lives_as.«Quan.Q2_Quan.Q1» | exact lives_as.«Quan.Q2_Quan.Q2»

theorem quan_lin_q : ⟪"Quan.lin" Q1 (mk B (Form.quan p))⟫ = mk B (Form.quan p.lin) := by
  cases p <;> first | exact quan_lin.«Quan.Q0» | exact quan_lin.«Quan.Q1» | exact quan_lin.«Quan.Q2»

theorem quan_live_q : ⟪"Quan.live" Q1 (mk B (Form.quan p))⟫ = mk B (Form.bool p.live) := by
  cases p <;> first | exact quan_live.«Quan.Q0» | exact quan_live.«Quan.Q1» | exact quan_live.«Quan.Q2»

theorem quan_fld_q : ⟪"Quan.fld" Q1 (mk B (Form.quan p)) Q1 (mk B (Form.quan q))⟫ = mk B (Form.quan (Quan.fld p q)) := by
  cases p <;> first | exact quan_fld.«Quan.Q0» _ | exact quan_fld.«Quan.Q1» _ | exact quan_fld.«Quan.Q2» _

theorem lams_as_q : ⟪"Quan.lams__as" Q2 (mk B (Form.quan p)) Q2 (mk B (Form.quan q))⟫ = mk B (Form.bool (decide (p = q ∨ p = q.lin))) := by
  rw [lams_as.all]
  simp only [quan_lin_q, quan_eq_q, or_q, Bool.decide_or]

section
variable (nm : Naming)

theorem names_has_q : ⟪"Names.has" Q1 (mk B (namesF nm ks)) Q2 (mk B (nameF nm k))⟫ = mk B (Form.bool (decide (k ∈ ks))) := by
  induction ks with
  | nil => simp only [namesF, List.map, list]; push; simp
  | cons j ks ih =>
    simp only [namesF, List.map, list] at ih ⊢
    simp only [ctor, List.foldr, mk_Tup, bend, ih, name_is_eq_q, or_q]
    congr 2; rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, decide_eq_true_iff, List.mem_cons]; rw [@eq_comm _ j k]

theorem names_within_q : ⟪"Names.within" Q1 (mk B (namesF nm ks)) Q2 (mk B (namesF nm js))⟫ = mk B (Form.bool (decide (ks ⊆ js))) := by
  induction ks with
  | nil => simp only [namesF, List.map, list]; push; simp
  | cons j ks ih =>
    unfold namesF at ih ⊢
    have h := names_has_q (B := B) nm (ks := js) (k := j)
    unfold namesF at h
    simp only [List.map, list, ctor, List.foldr, mk_Tup, bend, ih, h, and_q, List.cons_subset, Bool.decide_and]

theorem names_erase_q : ⟪"Names.erase" Q1 (mk B (namesF nm ks)) Q2 (mk B (nameF nm k))⟫ = mk B (namesF nm (ks.erase k)) := by
  induction ks with
  | nil => simp only [namesF, List.map, list, List.erase]; push
  | cons j ks ih =>
    simp only [namesF, List.map, list] at ih ⊢
    simp only [ctor, List.foldr, mk_Tup, bend, ih, name_is_eq_q, List.erase]
    by_cases h : j = k
    · simp only [h, decide_true, beq_self_eq_true, Form.bool, ite_true, ctor, List.foldr, mk_Tup, bend]
    · simp only [h, decide_false, beq_eq_false_iff_ne.2 h, Form.bool, ite_false, Bool.false_eq_true, ctor, List.foldr, mk_Tup, bend, List.map, list]

theorem ctx_get_q : ∀ {G : List Term} {i : Nat}, ⟪"Ctx.get" Q1 (mk B (termsF nm G)) Q1 (mk B (Form.nat i))⟫ = mk B (Form.maybe (termF nm) G[i]?)
  | [], i => by simp only [termsF, List.map, list, List.getElem?_nil, Form.maybe]; push
  | A :: G, 0 => by simp only [termsF, List.map, list, List.getElem?_cons_zero, Form.maybe, Form.some]; push
  | A :: G, i + 1 => by
    have := ctx_get_q (G := G) (i := i)
    simp only [termsF, List.map, list, List.getElem?_cons_succ] at this ⊢; push; exact this

theorem book_get_q : ⟪"Book.get" Q1 (mk B (defsF nm ds)) Q2 (mk B (nameF nm k))⟫ = mk B (Form.maybe (defF nm) (Book.get (Book.of ds) k)) := by
  rw [get_find]
  show _ = mk B (Form.maybe (defF nm) (ds.find? (·.k == k)))
  induction ds with
  | nil => simp only [defsF, List.map, list, List.find?_nil, Form.maybe]; push
  | cons d ds ih =>
    simp only [defsF, List.map, list] at ih ⊢
    simp only [defF, ctor, List.foldr, mk_Tup] at ih ⊢
    simp only [bend, ih, name_is_eq_q, List.find?]
    by_cases h : d.k = k
    · simp only [h, decide_true, beq_self_eq_true, Form.bool, ite_true, ctor, List.foldr, mk_Tup, bend, Form.maybe, Form.some, defF]
    · simp only [h, decide_false, beq_eq_false_iff_ne.2 h, Form.bool, ite_false, Bool.false_eq_true, ctor, List.foldr, mk_Tup, bend]

end

-- the label of a quantity
def qlab : Quan → Term
  | Q0 => Lab "Q0"
  | Q1 => Lab "Q1"
  | Q2 => Lab "Q2"
def qname : Quan → String
  | Q0 => "Q0"
  | Q1 => "Q1"
  | Q2 => "Q2"

-- nm gives the names of the quantities their UTF-8 bytes
class Quans (nm : Naming) : Prop where
  quans : ∀ q, nm.to (qname q) = utf (qname q)

variable (nm : Naming) [hq : Quans nm]

theorem quan_name_q : ⟪"Quan.name" Q1 (mk B (Form.quan p))⟫ = mk B (nameF nm (qname p)) := by
  have h0 : utf "Q0" = [81, 48] := by decide +kernel
  have h1 : utf "Q1" = [81, 49] := by decide +kernel
  have h2 : utf "Q2" = [81, 50] := by decide +kernel
  unfold nameF; rw [hq.quans]
  cases p
  · rw [qname, h0]; exact quan_name.«Quan.Q0»
  · rw [qname, h1]; exact quan_name.«Quan.Q1»
  · rw [qname, h2]; exact quan_name.«Quan.Q2»

theorem term_quan_q : ⟪"Term.quan" Q1 (mk B (Form.quan p))⟫ = mk B (termF nm (Lab (qname p))) := by
  rw [term_quan.all, quan_name_q nm]; rfl

theorem T1_q : ⟪"Term.T1"⟫ = mk B (termF nm T1) := by
  rw [T1'.all]; exact congrArg (fun x => qTup Q1 (mk B (Lab "Term.Typ")) (qTup Q1 x (mk B (Lab "()")))) (term_quan_q nm (p := Q1))
theorem T2_q : ⟪"Term.T2"⟫ = mk B (termF nm T2) := by
  rw [T2'.all]; exact congrArg (fun x => qTup Q1 (mk B (Lab "Term.Typ")) (qTup Q1 x (mk B (Lab "()")))) (term_quan_q nm (p := Q2))

theorem kindof_q : ⟪"Term.kindof" Q1 (mk B (Form.quan p)) Q1 (mk B (termF nm K))⟫ = mk B (termF nm (kindof p K)) := by
  cases p
  · exact (kindof'.«Quan.Q0» _).trans (T1_q nm)
  · exact kindof'.«Quan.Q1» _
  · exact (kindof'.«Quan.Q2» _).trans (T2_q nm)

theorem quans_q : ⟪"Names.quans"⟫ = mk B (namesF nm QS) := by
  rw [quans.all]
  have h0 := quan_name_q (B := B) nm (p := Q0)
  have h1 := quan_name_q (B := B) nm (p := Q1)
  have h2 := quan_name_q (B := B) nm (p := Q2)
  simp only [Form.quan, ctor, List.foldr, mk_Tup] at h0 h1 h2
  rw [h0, h1, h2]; rfl

theorem is_quan_q : ⟪"Term.is__quan" Q1 (mk B (termF nm t)) Q1 (mk B (Form.quan p))⟫ = mk B (Form.bool (decide (t = Lab (qname p)))) := by
  cases t <;> simp only [termF, ctor, List.foldr, mk_Tup, bend, reduceCtorEq, decide_false, Form.bool, ite_false, Bool.false_eq_true]
  rw [quan_name_q nm, name_is_eq_q]; simp [Form.bool, ctor, mk_Tup]

reds! pick := [("1", cl "Term.qmin.pick" [(Q1, Form.bool true), (Q1, Var 0), (Q1, Var 1), (Q1, Var 2), (Q1, Var 3), (Q1, Var 4), (Q1, Var 5)]),
  ("2", cl "Term.qmin.pick" [(Q1, Form.bool false), (Q1, Form.bool true), (Q1, Var 1), (Q1, Var 2), (Q1, Var 3), (Q1, Var 4), (Q1, Var 5)])]
reds! pick' ["Term.quan"] := [
  ("3", cl "Term.qmin.pick" [(Q1, Form.bool false), (Q1, Form.bool false), (Q1, Form.bool true), (Q1, Var 2), (Q1, Var 3), (Q1, Var 4), (Q1, Var 5)]),
  ("4", cl "Term.qmin.pick" [(Q1, Form.bool false), (Q1, Form.bool false), (Q1, Form.bool false), (Q1, Form.bool true), (Q1, Var 3), (Q1, Var 4), (Q1, Var 5)]),
  ("5", cl "Term.qmin.pick" [(Q1, Form.bool false), (Q1, Form.bool false), (Q1, Form.bool false), (Q1, Form.bool false), (Q1, Form.bool true), (Q1, Var 4), (Q1, Var 5)]),
  ("6", cl "Term.qmin.pick" [(Q1, Form.bool false), (Q1, Form.bool false), (Q1, Form.bool false), (Q1, Form.bool false), (Q1, Form.bool false), (Q1, Var 4), (Q1, Var 5)])]

theorem qmin_cases (a b : Term) : qmin a b = if a = Lab "Q2" then b else if b = Lab "Q2" then a else
    if a = Lab "Q0" then Lab "Q0" else if b = Lab "Q0" then Lab "Q0" else
    if a = Lab "Q1" ∧ b = Lab "Q1" then Lab "Q1" else Term.Min a b := by
  unfold qmin; split <;> simp_all <;> grind

theorem qmin_q : ⟪"Term.qmin" Q2 (mk B (termF nm a)) Q2 (mk B (termF nm b))⟫ = mk B (termF nm (qmin a b)) := by
  rw [qmin'.all]
  have e0 (t) : qApp Q1 (qApp Q1 (mk B (Ref "Term.is__quan")) (mk B (termF nm t))) (qTup Q1 (mk B (Lab "Quan.Q0")) (mk B (Lab "()"))) =
      mk B (Form.bool (decide (t = Lab "Q0"))) := is_quan_q (B := B) nm (p := Q0)
  have e1 (t) : qApp Q1 (qApp Q1 (mk B (Ref "Term.is__quan")) (mk B (termF nm t))) (qTup Q1 (mk B (Lab "Quan.Q1")) (mk B (Lab "()"))) =
      mk B (Form.bool (decide (t = Lab "Q1"))) := is_quan_q (B := B) nm (p := Q1)
  have e2 (t) : qApp Q1 (qApp Q1 (mk B (Ref "Term.is__quan")) (mk B (termF nm t))) (qTup Q1 (mk B (Lab "Quan.Q2")) (mk B (Lab "()"))) =
      mk B (Form.bool (decide (t = Lab "Q2"))) := is_quan_q (B := B) nm (p := Q2)
  have l0 := term_quan_q (B := B) nm (p := Q0)
  have l1 := term_quan_q (B := B) nm (p := Q1)
  simp only [Form.quan, ctor, List.foldr, mk_Tup, qname] at l0 l1
  simp only [e0, e1, e2, and_q, qmin_cases]
  by_cases h1 : a = Lab "Q2"
  · rw [ite_eq_left h1, decide_eq_true h1]; exact pick.«1» ..
  rw [ite_eq_right h1, decide_eq_false h1]
  by_cases h2 : b = Lab "Q2"
  · rw [ite_eq_left h2, decide_eq_true h2]; exact pick.«2» ..
  rw [ite_eq_right h2, decide_eq_false h2]
  by_cases h3 : a = Lab "Q0"
  · rw [ite_eq_left h3, decide_eq_true h3]; exact (pick'.«3» ..).trans l0
  rw [ite_eq_right h3, decide_eq_false h3]
  by_cases h4 : b = Lab "Q0"
  · rw [ite_eq_left h4, decide_eq_true h4]; exact (pick'.«4» ..).trans l0
  rw [ite_eq_right h4, decide_eq_false h4]
  by_cases h5 : a = Lab "Q1" ∧ b = Lab "Q1"
  · rw [ite_eq_left h5, ← Bool.decide_and, decide_eq_true h5]; exact (pick'.«5» ..).trans l1
  · rw [ite_eq_right h5, ← Bool.decide_and, decide_eq_false h5]; exact pick'.«6» ..


end Sound
