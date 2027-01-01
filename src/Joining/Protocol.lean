import Joining.Turns

-- Protocol
-- ========
--
-- What the functions of Session/Server/spec.bend give on Lean's own letters, lengths and lists: whether some of the requests
-- of a host are compiles or halts, whether they only ask for parts and logs, whether the last reply is the last part of a
-- module and each reply is small, and the lists of requests that the laws of the compile server speak of. Server.lean uses it
-- to state these laws for the running server. Each fact is a reduction (Pars) in a book that holds these functions
-- (serverVersion) and what they need of Base (baseVersion).

open Quan Term

set_option linter.unusedSimpArgs false
set_option maxRecDepth 20000

-- a letter of the commands and replies (Session/Server/impl.bend)
def letter (c : Char) : UInt8 := c.toNat.toUInt8

namespace Protocol

variable {B : Book}

-- Reductions
-- ----------

-- the walk of a call into the body of its def
macro "walks" : tactic =>
  `(tactic| simp [walk, ctor, bindsAt, Quan.live, Quan.fld, takes, unspine, Term.node, Term.sub, Env.sub, Term.spine, data, own,
    Gives.dbytes, Gives.dnat, Turns.dtexts, Turns.texts_nil, Turns.texts_cons])

-- a def of the server's files, and one of Base
theorem sv (hS : Contains B serverVersion) (d : Def) (h : d ∈ serverVersion := by simp [serverVersion]) : Book.get B d.k = some d := hS d h
theorem bs (hb : Contains B baseVersion) (d : Def) (h : d ∈ baseVersion := by simp [baseVersion]) : Book.get B d.k = some d := hb d h

theorem conv_app (c : Conv B x y) : Conv B (App q f x) (App q f y) :=
  have ⟨_, p1, p2⟩ := c
  ⟨_, pars_app .refl p1, pars_app .refl p2⟩

-- two plain terms that convert are the same
theorem plain_conv (c : Conv B x y) (hx : Plain x) (hy : Plain y) : x = y :=
  have ⟨_, p1, p2⟩ := c
  (hx.fix p1).symm.trans (hy.fix p2)

theorem to_plain (p : Pars B t u) (q : Pars B t v) (hv : Plain v) : Pars B u v := by
  obtain ⟨w, p1, p2⟩ := confluent _ _ _ _ p q
  rwa [hv.fix p2] at p1

-- List.append(&2, Bytes(), xs, ys)
def appendOf (xs ys : Term) : Term :=
  App Q1 (App Q1 (App Q0 (App Q0 (Ref "List.append") (Lab "Q2")) (Ref "Session_2f_Server_2f_spec_3a_Bytes")) xs) ys

theorem append_pars (cl : Book.Closed B) (hb : Contains B baseVersion) :
    Pars B (appendOf (Form.texts xs) (Form.texts ys)) (Form.texts (xs ++ ys)) := by
  have hk := bs hb «baseVersion.List.append»
  induction xs with
  | nil => exact pars_call (xs := [(Q0, _), (Q0, _), (Q1, _), (Q1, _)]) cl hk (by simp only [«baseVersion.List.append»]; walks)
  | cons x xs ih =>
    refine pars_trans (pars_call (xs := [(Q0, _), (Q0, _), (Q1, _), (Q1, _)]) cl hk
      (u := Tup Q1 (Lab "Con") (Tup Q1 (bytes x) (Tup Q1 (appendOf (Form.texts xs) (Form.texts ys)) (Lab "()"))))
      (by simp only [«baseVersion.List.append», appendOf]; walks)) ?_
    exact pars_tup .refl (pars_tup .refl (pars_tup ih .refl))

-- Numbers
-- -------

theorem nat_zero : Form.nat 0 = Tup Q1 (Lab "Zero") (Lab "()") := rfl
theorem nat_succ : Form.nat (n + 1) = Tup Q1 (Lab "Succ") (Tup Q1 (Form.nat n) (Lab "()")) := rfl
theorem bits_zero : bits 0 v = Tup Q1 (Lab "WNil") (Lab "()") := rfl
theorem bits_succ : bits (n + 1) v =
    Tup Q1 (Lab "WCon") (Tup Q1 (Tup Q1 (Lab (if v % 2 = 1 then "True" else "False")) (Lab "()")) (Tup Q1 (bits n (v / 2)) (Lab "()"))) := rfl

macro "walks_num" : tactic =>
  `(tactic| simp [walk, ctor, bindsAt, Quan.live, Quan.fld, takes, unspine, Term.node, Term.sub, Env.sub, Term.spine, data, own, Form.bool,
    Gives.dbytes, Gives.dnat, Gives.dbits, Turns.dtexts, nat_zero, nat_succ, bits_zero, bits_succ, *])

theorem double_pars (cl : Book.Closed B) (hb : Contains B baseVersion) :
    Pars B (App Q1 (Ref "Nat.double") (Form.nat n)) (Form.nat (2 * n)) := by
  have hk := bs hb «baseVersion.Nat.double»
  induction n with
  | zero => exact pars_call (xs := [(Q1, _)]) cl hk (by simp only [«baseVersion.Nat.double»]; walks_num)
  | succ n ih =>
    refine pars_trans (pars_call (xs := [(Q1, _)]) cl hk
      (u := Tup Q1 (Lab "Succ") (Tup Q1 (Tup Q1 (Lab "Succ") (Tup Q1 (App Q1 (Ref "Nat.double") (Form.nat n)) (Lab "()"))) (Lab "()")))
      (by simp only [«baseVersion.Nat.double»]; walks_num)) ?_
    exact pars_tup .refl (pars_tup (pars_tup .refl (pars_tup ih .refl)) .refl)

theorem add_pars (cl : Book.Closed B) (hb : Contains B baseVersion) :
    Pars B (App Q1 (App Q1 (Ref "Nat.add") (Form.nat a)) (Form.nat b)) (Form.nat (a + b)) := by
  have hk := bs hb «baseVersion.Nat.add»
  induction a with
  | zero => rw [Nat.zero_add]; exact pars_call (xs := [(Q1, _), (Q1, _)]) cl hk (by simp only [«baseVersion.Nat.add»]; walks_num)
  | succ a ih =>
    rw [Nat.add_right_comm]
    refine pars_trans (pars_call (xs := [(Q1, _), (Q1, _)]) cl hk
      (u := Tup Q1 (Lab "Succ") (Tup Q1 (App Q1 (App Q1 (Ref "Nat.add") (Form.nat a)) (Form.nat b)) (Lab "()")))
      (by simp only [«baseVersion.Nat.add»]; walks_num)) ?_
    exact pars_tup .refl (pars_tup ih .refl)

theorem word_to_nat (cl : Book.Closed B) (hb : Contains B baseVersion) :
    Pars B (App Q1 (App Q1 (Ref "Word.to__nat") (Form.nat n)) (bits n v)) (Form.nat (v % 2 ^ n)) := by
  have hk := bs hb «baseVersion.Word.to__nat»
  induction n generalizing v with
  | zero =>
    rw [Nat.pow_zero, Nat.mod_one]
    exact pars_call (xs := [(Q1, _), (Q1, _)]) cl hk (by simp only [«baseVersion.Word.to__nat»]; walks_num)
  | succ n ih =>
    have e : v % 2 ^ (n + 1) = v % 2 + 2 * (v / 2 % 2 ^ n) := by rw [Nat.pow_succ, Nat.mul_comm, Nat.mod_mul]
    have d := pars_trans (pars_app (q := Q1) (.refl (t := Ref "Nat.double")) (ih (v := v / 2))) (double_pars cl hb)
    by_cases h : v % 2 = 1
    · rw [e, h, Nat.add_comm 1]
      refine pars_trans (pars_call (xs := [(Q1, _), (Q1, _)]) cl hk
        (u := Tup Q1 (Lab "Succ") (Tup Q1 (App Q1 (Ref "Nat.double") (App Q1 (App Q1 (Ref "Word.to__nat") (Form.nat n)) (bits n (v / 2)))) (Lab "()")))
        (by simp only [«baseVersion.Word.to__nat»]; walks_num)) ?_
      exact pars_tup .refl (pars_tup d .refl)
    · rw [e, show v % 2 = 0 by omega, Nat.zero_add]
      exact pars_trans (pars_call (xs := [(Q1, _), (Q1, _)]) cl hk
        (u := App Q1 (Ref "Nat.double") (App Q1 (App Q1 (Ref "Word.to__nat") (Form.nat n)) (bits n (v / 2))))
        (by simp only [«baseVersion.Word.to__nat»]; walks_num)) d

-- U32{v}
def u32 (v : Nat) : Term := ctor "U32" [bits 32 v]

theorem u32_to_nat (cl : Book.Closed B) (hb : Contains B baseVersion) :
    Pars B (App Q1 (Ref "U32.to__nat") (u32 v)) (Form.nat (v % 2 ^ 32)) :=
  pars_trans (pars_call (xs := [(Q1, _)]) cl (bs hb «baseVersion.U32.to__nat»)
    (u := App Q1 (App Q1 (Ref "Word.to__nat") (Form.nat 32)) (bits 32 v)) (by simp only [«baseVersion.U32.to__nat», u32]; walks)) (word_to_nat cl hb)

theorem word_inc (cl : Book.Closed B) (hb : Contains B baseVersion) :
    Pars B (App Q1 (App Q1 (Ref "Word.inc") (Form.nat n)) (bits n v)) (bits n (v + 1)) := by
  have hk := bs hb «baseVersion.Word.inc»
  induction n generalizing v with
  | zero => exact pars_call (xs := [(Q1, _), (Q1, _)]) cl hk (by simp only [«baseVersion.Word.inc»]; walks_num)
  | succ n ih =>
    by_cases h : v % 2 = 1
    · have h1 : (v + 1) % 2 = 0 := by omega
      have h2 : (v + 1) / 2 = v / 2 + 1 := by omega
      refine pars_trans (pars_call (xs := [(Q1, _), (Q1, _)]) cl hk
        (u := Tup Q1 (Lab "WCon") (Tup Q1 (Tup Q1 (Lab "False") (Lab "()")) (Tup Q1 (App Q1 (App Q1 (Ref "Word.inc") (Form.nat n)) (bits n (v / 2))) (Lab "()"))))
        (by simp only [«baseVersion.Word.inc»]; walks_num)) ?_
      rw [bits_succ, h1, h2]
      exact pars_tup .refl (pars_tup .refl (pars_tup ih .refl))
    · have h1 : (v + 1) % 2 = 1 := by omega
      have h2 : (v + 1) / 2 = v / 2 := by omega
      exact pars_call (xs := [(Q1, _), (Q1, _)]) cl hk (by simp only [«baseVersion.Word.inc»]; walks_num)

theorem lit_pars (cl : Book.Closed B) (hb : Contains B baseVersion) (d : Def) (hd : d ∈ baseVersion) (hv : d.v = u32 v) : Pars B (Ref d.k) (u32 v) := by
  have h := hb d hd
  exact hv ▸ .step (.delta h (cl _ _ h)) .refl

theorem u32_inc (cl : Book.Closed B) (hb : Contains B baseVersion) : Pars B (App Q1 (Ref "U32.inc") (u32 n)) (u32 (n + 1)) := by
  refine pars_trans (pars_call (xs := [(Q1, _)]) cl (bs hb «baseVersion.U32.inc»)
    (u := ctor "U32" [App Q1 (App Q1 (Ref "Word.inc") (Form.nat 32)) (bits 32 n)]) (by simp only [«baseVersion.U32.inc», u32]; walks)) ?_
  exact pars_tup .refl (pars_tup (word_inc cl hb) .refl)

theorem from_nat (cl : Book.Closed B) (hb : Contains B baseVersion) : Pars B (App Q1 (Ref "U32.from__nat") (Form.nat n)) (u32 n) := by
  have hk := bs hb «baseVersion.U32.from__nat»
  induction n with
  | zero =>
    exact pars_trans (pars_call (xs := [(Q1, _)]) cl hk (u := Ref "U32.lit0") (by simp only [«baseVersion.U32.from__nat»]; walks_num))
      (lit_pars cl hb «baseVersion.U32.lit0» (by simp [baseVersion]) rfl)
  | succ n ih =>
    exact pars_trans (pars_call (xs := [(Q1, _)]) cl hk (u := App Q1 (Ref "U32.inc") (App Q1 (Ref "U32.from__nat") (Form.nat n)))
      (by simp only [«baseVersion.U32.from__nat»]; walks_num)) (pars_trans (pars_app .refl ih) (u32_inc cl hb))

-- the constructor of Cmp for v and w
def order (v w : Nat) : String := if v < w then "LT" else if v = w then "EQ" else "GT"

theorem order_lt (h : v < w) : order v w = "LT" := by simp [order, h]
theorem order_eq (h : v = w) : order v w = "EQ" := by simp [order, h]
theorem order_gt (h : w < v) : order v w = "GT" := by simp [order, Nat.not_lt.2 (Nat.le_of_lt h), Nat.ne_of_gt h]

theorem word_cmp (cl : Book.Closed B) (hb : Contains B baseVersion) :
    Pars B (App Q1 (App Q1 (App Q1 (Ref "Word.cmp") (Form.nat n)) (bits n v)) (bits n w)) (ctor (order (v % 2 ^ n) (w % 2 ^ n)) []) := by
  have hk := bs hb «baseVersion.Word.cmp»
  have hf := bs hb «baseVersion.Word.cmp.fin»
  have hc := bs hb «baseVersion.Bool.cmp»
  induction n generalizing v w with
  | zero =>
    rw [order_eq (by simp [Nat.mod_one])]
    exact pars_call (xs := [(Q1, _), (Q1, _), (Q1, _)]) cl hk (by simp only [«baseVersion.Word.cmp»]; walks_num)
  | succ n ih =>
    have e (v : Nat) : v % 2 ^ (n + 1) = v % 2 + 2 * (v / 2 % 2 ^ n) := by rw [Nat.pow_succ, Nat.mul_comm, Nat.mod_mul]
    have q := pars_trans (pars_call (xs := [(Q1, Form.nat (n + 1)), (Q1, bits (n + 1) v), (Q1, bits (n + 1) w)]) cl hk
      (u := App Q1 (App Q1 (App Q1 (Ref "Word.cmp.fin") (Tup Q1 (Lab (if v % 2 = 1 then "True" else "False")) (Lab "()")))
        (Tup Q1 (Lab (if w % 2 = 1 then "True" else "False")) (Lab "()"))) (App Q1 (App Q1 (App Q1 (Ref "Word.cmp") (Form.nat n)) (bits n (v / 2))) (bits n (w / 2))))
      (by simp only [«baseVersion.Word.cmp»]; walks_num)) (pars_app .refl (ih (v := v / 2) (w := w / 2)))
    refine pars_trans q ?_
    rw [e v, e w]
    rcases Nat.lt_trichotomy (v / 2 % 2 ^ n) (w / 2 % 2 ^ n) with h | h | h
    · rw [order_lt h, order_lt (by omega)]
      exact pars_call (xs := [(Q1, _), (Q1, _), (Q1, _)]) cl hf (by simp only [«baseVersion.Word.cmp.fin»]; walks)
    · rw [order_eq h]
      refine pars_trans (pars_call (xs := [(Q1, _), (Q1, _), (Q1, _)]) cl hf
        (u := App Q1 (App Q1 (Ref "Bool.cmp") (Tup Q1 (Lab (if v % 2 = 1 then "True" else "False")) (Lab "()")))
          (Tup Q1 (Lab (if w % 2 = 1 then "True" else "False")) (Lab "()"))) (by simp only [«baseVersion.Word.cmp.fin»]; walks)) ?_
      by_cases h1 : v % 2 = 1 <;> by_cases h2 : w % 2 = 1 <;> simp only [h1, h2, ite_true, ite_false]
      · rw [order_eq (by omega)]; exact pars_call (xs := [(Q1, _), (Q1, _)]) cl hc (by simp only [«baseVersion.Bool.cmp»]; walks)
      · rw [order_gt (by omega)]; exact pars_call (xs := [(Q1, _), (Q1, _)]) cl hc (by simp only [«baseVersion.Bool.cmp»]; walks)
      · rw [order_lt (by omega)]; exact pars_call (xs := [(Q1, _), (Q1, _)]) cl hc (by simp only [«baseVersion.Bool.cmp»]; walks)
      · rw [order_eq (by omega)]; exact pars_call (xs := [(Q1, _), (Q1, _)]) cl hc (by simp only [«baseVersion.Bool.cmp»]; walks)
    · rw [order_gt h, order_gt (by omega)]
      exact pars_call (xs := [(Q1, _), (Q1, _), (Q1, _)]) cl hf (by simp only [«baseVersion.Word.cmp.fin»]; walks)

theorem u32_cmp (cl : Book.Closed B) (hb : Contains B baseVersion) (px : Pars B X (u32 v)) (py : Pars B Y (u32 w))
    (hv : v < 2 ^ 32) (hw : w < 2 ^ 32) : Pars B (App Q1 (App Q1 (Ref "U32.cmp") X) Y) (ctor (order v w) []) := by
  refine pars_trans (pars_app (pars_app .refl px) py) (pars_trans (pars_call (xs := [(Q1, _), (Q1, _)]) cl (bs hb «baseVersion.U32.cmp»)
    (u := App Q1 (App Q1 (App Q1 (Ref "Word.cmp") (Form.nat 32)) (bits 32 v)) (bits 32 w)) (by simp only [«baseVersion.U32.cmp», u32]; walks)) ?_)
  have := word_cmp cl hb (n := 32) (v := v) (w := w)
  rwa [Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hw] at this

-- Cmp.is_eq and Cmp.is_lt
theorem cmp_is_eq (cl : Book.Closed B) (hb : Contains B baseVersion) :
    Pars B (App Q1 (Ref "Cmp.is__eq") (ctor (order v w) [])) (Form.bool (decide (v = w))) := by
  have hk := bs hb «baseVersion.Cmp.is__eq»
  rcases Nat.lt_trichotomy v w with h | h | h
  · rw [order_lt h, decide_eq_false (Nat.ne_of_lt h)]
    exact pars_call (xs := [(Q1, _)]) cl hk (by simp only [«baseVersion.Cmp.is__eq»]; walks_num)
  · rw [order_eq h, decide_eq_true h]
    exact pars_call (xs := [(Q1, _)]) cl hk (by simp only [«baseVersion.Cmp.is__eq»]; walks_num)
  · rw [order_gt h, decide_eq_false (Nat.ne_of_gt h)]
    exact pars_call (xs := [(Q1, _)]) cl hk (by simp only [«baseVersion.Cmp.is__eq»]; walks_num)

theorem cmp_is_lt (cl : Book.Closed B) (hb : Contains B baseVersion) :
    Pars B (App Q1 (Ref "Cmp.is__lt") (ctor (order v w) [])) (Form.bool (decide (v < w))) := by
  have hk := bs hb «baseVersion.Cmp.is__lt»
  rcases Nat.lt_trichotomy v w with h | h | h
  · rw [order_lt h, decide_eq_true h]
    exact pars_call (xs := [(Q1, _)]) cl hk (by simp only [«baseVersion.Cmp.is__lt»]; walks_num)
  · rw [order_eq h, decide_eq_false (h ▸ Nat.lt_irrefl _)]
    exact pars_call (xs := [(Q1, _)]) cl hk (by simp only [«baseVersion.Cmp.is__lt»]; walks_num)
  · rw [order_gt h, decide_eq_false (Nat.not_lt.2 (Nat.le_of_lt h))]
    exact pars_call (xs := [(Q1, _)]) cl hk (by simp only [«baseVersion.Cmp.is__lt»]; walks_num)

theorem u32_is_eq (cl : Book.Closed B) (hb : Contains B baseVersion) (px : Pars B X (u32 v)) (py : Pars B Y (u32 w))
    (hv : v < 2 ^ 32) (hw : w < 2 ^ 32) : Pars B (App Q1 (App Q1 (Ref "U32.is__eq") X) Y) (Form.bool (decide (v = w))) :=
  pars_trans (pars_call (xs := [(Q1, _), (Q1, _)]) cl (bs hb «baseVersion.U32.is__eq») (u := App Q1 (Ref "Cmp.is__eq") (App Q1 (App Q1 (Ref "U32.cmp") X) Y))
    (by simp only [«baseVersion.U32.is__eq»]; walks)) (pars_trans (pars_app .refl (u32_cmp cl hb px py hv hw)) (cmp_is_eq cl hb))

theorem u32_is_lt (cl : Book.Closed B) (hb : Contains B baseVersion) (px : Pars B X (u32 v)) (py : Pars B Y (u32 w))
    (hv : v < 2 ^ 32) (hw : w < 2 ^ 32) : Pars B (App Q1 (App Q1 (Ref "U32.is__lt") X) Y) (Form.bool (decide (v < w))) :=
  pars_trans (pars_call (xs := [(Q1, _), (Q1, _)]) cl (bs hb «baseVersion.U32.is__lt») (u := App Q1 (Ref "Cmp.is__lt") (App Q1 (App Q1 (Ref "U32.cmp") X) Y))
    (by simp only [«baseVersion.U32.is__lt»]; walks)) (pars_trans (pars_app .refl (u32_cmp cl hb px py hv hw)) (cmp_is_lt cl hb))

-- Letters
-- -------

theorem word_zero (cl : Book.Closed B) (hb : Contains B baseVersion) : Pars B (App Q1 (Ref "Word.zero") (Form.nat n)) (bits n 0) := by
  have hk := bs hb «baseVersion.Word.zero»
  induction n with
  | zero => exact pars_call (xs := [(Q1, _)]) cl hk (by simp only [«baseVersion.Word.zero»]; walks_num)
  | succ n ih =>
    refine pars_trans (pars_call (xs := [(Q1, _)]) cl hk
      (u := Tup Q1 (Lab "WCon") (Tup Q1 (Tup Q1 (Lab "False") (Lab "()")) (Tup Q1 (App Q1 (Ref "Word.zero") (Form.nat n)) (Lab "()"))))
      (by simp only [«baseVersion.Word.zero»]; walks_num)) ?_
    exact pars_tup .refl (pars_tup .refl (pars_tup ih .refl))

theorem word_pad (cl : Book.Closed B) (hb : Contains B baseVersion)
    (hk : Book.get B "Shared_2f_shared_3a_Word.pad" = some «serverVersion.Shared_2f_shared_3a_Word.pad») (hv : v < 2 ^ n) :
    Pars B (App Q1 (App Q1 (App Q1 (Ref "Shared_2f_shared_3a_Word.pad") (Form.nat n)) (Form.nat m)) (bits n v)) (bits (n + m) v) := by
  induction n generalizing v with
  | zero =>
    obtain rfl : v = 0 := by omega
    rw [Nat.zero_add]
    exact pars_trans (pars_call (xs := [(Q1, _), (Q1, _), (Q1, _)]) cl hk (u := App Q1 (Ref "Word.zero") (Form.nat m))
      (by simp only [«serverVersion.Shared_2f_shared_3a_Word.pad»]; walks_num)) (word_zero cl hb)
  | succ n ih =>
    rw [Nat.add_right_comm, bits_succ (n := n + m)]
    refine pars_trans (pars_call (xs := [(Q1, _), (Q1, _), (Q1, _)]) cl hk
      (u := Tup Q1 (Lab "WCon") (Tup Q1 (Tup Q1 (Lab (if v % 2 = 1 then "True" else "False")) (Lab "()"))
        (Tup Q1 (App Q1 (App Q1 (App Q1 (Ref "Shared_2f_shared_3a_Word.pad") (Form.nat n)) (Form.nat m)) (bits n (v / 2))) (Lab "()"))))
      (by simp only [«serverVersion.Shared_2f_shared_3a_Word.pad»]; walks_num)) ?_
    exact pars_tup .refl (pars_tup .refl (pars_tup (ih (by omega)) .refl))

theorem to_u32 (cl : Book.Closed B) (hb : Contains B baseVersion)
    (hp : Book.get B "Shared_2f_shared_3a_Word.pad" = some «serverVersion.Shared_2f_shared_3a_Word.pad»)
    (hk : Book.get B "Shared_2f_shared_3a_Byte.to__u32" = some «serverVersion.Shared_2f_shared_3a_Byte.to__u32») {b : UInt8} :
    Pars B (App Q1 (Ref "Shared_2f_shared_3a_Byte.to__u32") (byte b)) (u32 b.toNat) := by
  refine pars_trans (pars_call (xs := [(Q1, _)]) cl hk
    (u := ctor "U32" [App Q1 (App Q1 (App Q1 (Ref "Shared_2f_shared_3a_Word.pad") (Form.nat 8)) (Form.nat 24)) (byte b)])
    (by simp only [«serverVersion.Shared_2f_shared_3a_Byte.to__u32»]; walks)) ?_
  exact pars_tup .refl (pars_tup (word_pad cl hb hp (n := 8) (m := 24) b.toNat_lt) .refl)

-- a def U32.litN
macro "litd" d:term : term => `(lit_pars (by assumption) (by assumption) $d (by simp [baseVersion]) rfl)

-- whether the byte b is the literal L
theorem is_letter (cl : Book.Closed B) (hb : Contains B baseVersion) {b : UInt8} (pl : Pars B L (u32 n)) (hn : n < 2 ^ 32) :
    Pars B (App Q1 (App Q1 (Ref "U32.is__eq") (u32 b.toNat)) L) (Form.bool (decide (b.toNat = n))) :=
  u32_is_eq cl hb .refl pl (Nat.lt_trans b.toNat_lt (by decide)) hn

-- Commands
-- --------

-- one of the questions of Cmd.of: whether the letter b is the one with the number n
theorem ask_letter (cl : Book.Closed B) (hb : Contains B baseVersion) (hS : Contains B serverVersion) {b : UInt8} (pl : Pars B L (u32 n)) (hn : n < 2 ^ 32)
    (ht : Pars B (Term.inst f (ctor "Unit" [])) u) (he : Pars B (Term.inst g (ctor "Unit" [])) v) :
    Pars B (App Q1 (App Q1 (App Q1 (Ref "Shared_2f_ctrl_3a_If.qv_3") (App Q1 (App Q1 (Ref "U32.is__eq") (u32 b.toNat)) L)) (Lam Q1 f)) (Lam Q1 g))
      (if b.toNat = n then u else v) := by
  have hk := sv hS «serverVersion.Shared_2f_ctrl_3a_If.qv_3»
  refine pars_trans (pars_app (pars_app (pars_app .refl (is_letter cl hb pl hn)) .refl) .refl) ?_
  by_cases h : b.toNat = n
  · simp only [h, decide_true, ite_true]
    exact pars_trans (pars_call (xs := [(Q1, _), (Q1, _), (Q1, _)]) cl hk (u := App Q1 (Lam Q1 f) (ctor "Unit" []))
      (by simp only [«serverVersion.Shared_2f_ctrl_3a_If.qv_3»]; walks_num)) (.step (.beta par_refl par_refl) ht)
  · simp only [h, decide_false, ite_false]
    exact pars_trans (pars_call (xs := [(Q1, _), (Q1, _), (Q1, _)]) cl hk (u := App Q1 (Lam Q1 g) (ctor "Unit" []))
      (by simp only [«serverVersion.Shared_2f_ctrl_3a_If.qv_3»]; walks_num)) (.step (.beta par_refl par_refl) he)

-- the command of the bytes b :: p
def cmdOf (b : UInt8) (p : List UInt8) : Term :=
  if b.toNat = 76 then ctor "Session_2f_Server_2f_core_3a_Cmd.load" [bytes p]
  else if b.toNat = 85 then ctor "Session_2f_Server_2f_core_3a_Cmd.upsert" [bytes p]
  else if b.toNat = 82 then ctor "Session_2f_Server_2f_core_3a_Cmd.remove" [bytes p]
  else if b.toNat = 67 then ctor "Session_2f_Server_2f_core_3a_Cmd.compile" []
  else if b.toNat = 71 then match p with
    | [] => ctor "Session_2f_Server_2f_core_3a_Cmd.bad" []
    | s :: k => ctor "Session_2f_Server_2f_core_3a_Cmd.log" [App Q1 (Ref "Session_2f_Server_2f_core_3a_Side.read")
        (App Q1 (App Q1 (Ref "U32.is__eq") (App Q1 (Ref "Shared_2f_shared_3a_Byte.to__u32") (byte s))) (Ref "U32.lit118")), bytes k]
  else if b.toNat = 78 then ctor "Session_2f_Server_2f_core_3a_Cmd.next" []
  else if b.toNat = 72 then ctor "Session_2f_Server_2f_core_3a_Cmd.halt" []
  else if b.toNat = 87 then ctor "Session_2f_Server_2f_core_3a_Cmd.work" []
  else ctor "Session_2f_Server_2f_core_3a_Cmd.bad" []

theorem plain_u32 : Plain (u32 n) := plain_ctor (by simpa using plain_bits)
theorem sub_u32 : Term.sub s (u32 n) = u32 n := plain_u32.sub
theorem ren_u32 : Term.ren r (u32 n) = u32 n := plain_u32.ren
theorem data_u32 : data (u32 n) = true := data_iff.2 plain_u32.data

theorem bytes_nil : bytes [] = Tup Q1 (Lab "Nil") (Lab "()") := rfl
theorem bytes_cons : bytes (b :: p) = Tup Q1 (Lab "Con") (Tup Q1 (byte b) (Tup Q1 (bytes p) (Lab "()"))) := rfl

-- the server's Cmd.read is that of any target (Session/Server/core.bend)
theorem read_core (cl : Book.Closed B) (hS : Contains B serverVersion) {q : List UInt8} :
    Pars B (App Q1 (Ref "Session_2f_Server_2f_impl_3a_Cmd.read") (bytes q)) (App Q1 (Ref "Session_2f_Server_2f_core_3a_Cmd.read") (bytes q)) :=
  pars_call (xs := [(Q1, _)]) cl (sv hS «serverVersion.Session_2f_Server_2f_impl_3a_Cmd.read»)
    (by simp only [«serverVersion.Session_2f_Server_2f_impl_3a_Cmd.read»]; walks)

theorem read_nil (cl : Book.Closed B) (hS : Contains B serverVersion) :
    Pars B (App Q1 (Ref "Session_2f_Server_2f_impl_3a_Cmd.read") (bytes [])) (ctor "Session_2f_Server_2f_core_3a_Cmd.bad" []) :=
  pars_trans (read_core cl hS) (pars_call (xs := [(Q1, _)]) cl (sv hS «serverVersion.Session_2f_Server_2f_core_3a_Cmd.read»)
    (by simp only [«serverVersion.Session_2f_Server_2f_core_3a_Cmd.read», bytes_nil]; walks))

theorem cmd_read (cl : Book.Closed B) (hb : Contains B baseVersion) (hS : Contains B serverVersion) {b : UInt8} {p : List UInt8} :
    Pars B (App Q1 (Ref "Session_2f_Server_2f_impl_3a_Cmd.read") (bytes (b :: p))) (cmdOf b p) := by
  have hl := sv hS «serverVersion.Session_2f_Server_2f_core_3a_Cmd.log.read»
  refine pars_trans (read_core cl hS) (pars_trans (pars_call (xs := [(Q1, _)]) cl (sv hS «serverVersion.Session_2f_Server_2f_core_3a_Cmd.read»)
    (u := App Q2 (App Q2 (Ref "Session_2f_Server_2f_core_3a_Cmd.of") (App Q1 (Ref "Shared_2f_shared_3a_Byte.to__u32") (byte b))) (bytes p))
    (by simp only [«serverVersion.Session_2f_Server_2f_core_3a_Cmd.read», bytes_cons]; walks)) ?_)
  refine pars_trans (pars_app (pars_app .refl (to_u32 cl hb (sv hS «serverVersion.Shared_2f_shared_3a_Word.pad») (sv hS «serverVersion.Shared_2f_shared_3a_Byte.to__u32»))) .refl) ?_
  refine pars_trans (pars_call (xs := [(Q2, _), (Q2, _)]) cl (sv hS «serverVersion.Session_2f_Server_2f_core_3a_Cmd.of»)
    (by simp only [«serverVersion.Session_2f_Server_2f_core_3a_Cmd.of»]
        simp [walk, bindsAt, Quan.live, data_u32, Gives.dbytes, unspine, Term.node, takes, Term.sub, Env.sub, Term.spine, Subst.up, Term.ren, ren_u32]
        rfl)) ?_
  unfold cmdOf
  refine ask_letter cl hb hS (litd «baseVersion.U32.lit76») (by decide) (by simp only [Term.inst, Term.sub, sub_bytes]; exact .refl) ?_
  simp only [Term.inst, Term.sub, sub_bytes, sub_u32]
  refine ask_letter cl hb hS (litd «baseVersion.U32.lit85») (by decide) (by simp only [Term.inst, Term.sub, sub_bytes]; exact .refl) ?_
  simp only [Term.inst, Term.sub, sub_bytes, sub_u32]
  refine ask_letter cl hb hS (litd «baseVersion.U32.lit82») (by decide) (by simp only [Term.inst, Term.sub, sub_bytes]; exact .refl) ?_
  simp only [Term.inst, Term.sub, sub_bytes, sub_u32]
  refine ask_letter cl hb hS (litd «baseVersion.U32.lit67») (by decide) (by simp only [Term.inst, Term.sub, sub_bytes]; exact .refl) ?_
  simp only [Term.inst, Term.sub, sub_bytes, sub_u32]
  refine ask_letter cl hb hS (litd «baseVersion.U32.lit71») (by decide) ?_ ?_
  · simp only [Term.inst, Term.sub, sub_bytes]
    cases p with
    | nil => exact pars_call (xs := [(Q1, _)]) cl hl (by simp only [«serverVersion.Session_2f_Server_2f_core_3a_Cmd.log.read», bytes_nil]; walks)
    | cons s k => exact pars_call (xs := [(Q1, _)]) cl hl (by simp only [«serverVersion.Session_2f_Server_2f_core_3a_Cmd.log.read», bytes_cons]; walks)
  simp only [Term.inst, Term.sub, sub_bytes, sub_u32]
  refine ask_letter cl hb hS (litd «baseVersion.U32.lit78») (by decide) (by simp only [Term.inst, Term.sub]; exact .refl) ?_
  simp only [Term.inst, Term.sub, sub_bytes, sub_u32]
  refine ask_letter cl hb hS (litd «baseVersion.U32.lit72») (by decide) (by simp only [Term.inst, Term.sub]; exact .refl) ?_
  simp only [Term.inst, Term.sub, sub_bytes, sub_u32]
  exact ask_letter cl hb hS (litd «baseVersion.U32.lit87») (by decide) (by simp only [Term.inst, Term.sub]; exact .refl) (by simp only [Term.inst, Term.sub]; exact .refl)

theorem is_compile (cl : Book.Closed B) (hb : Contains B baseVersion) (hS : Contains B serverVersion) {q : List UInt8} (h : q.head? ≠ some 67) :
    Pars B (App Q1 (Ref "Session_2f_Server_2f_spec_3a_Cmd.is__compile") (App Q1 (Ref "Session_2f_Server_2f_impl_3a_Cmd.read") (bytes q))) (Form.bool false) := by
  have hk := sv hS «serverVersion.Session_2f_Server_2f_spec_3a_Cmd.is__compile»
  cases q with
  | nil =>
    refine pars_trans (pars_app .refl (read_nil cl hS)) ?_
    exact pars_call (xs := [(Q1, _)]) cl hk (by simp only [«serverVersion.Session_2f_Server_2f_spec_3a_Cmd.is__compile»]; walks_num)
  | cons b p =>
    have hb67 : b.toNat ≠ 67 := by
      intro e; apply h; simp only [List.head?_cons, Option.some.injEq]; exact UInt8.toNat_inj.1 e
    refine pars_trans (pars_app .refl (cmd_read cl hb hS)) ?_
    unfold cmdOf
    repeat' split
    all_goals first
      | exact absurd ‹_› hb67
      | exact pars_call (xs := [(Q1, _)]) cl hk (by simp only [«serverVersion.Session_2f_Server_2f_spec_3a_Cmd.is__compile»]; walks_num)

theorem is_halt (cl : Book.Closed B) (hb : Contains B baseVersion) (hS : Contains B serverVersion) {q : List UInt8} (h : q.head? ≠ some 72) :
    Pars B (App Q1 (Ref "Session_2f_Server_2f_spec_3a_Cmd.is__halt") (App Q1 (Ref "Session_2f_Server_2f_impl_3a_Cmd.read") (bytes q))) (Form.bool false) := by
  have hk := sv hS «serverVersion.Session_2f_Server_2f_spec_3a_Cmd.is__halt»
  cases q with
  | nil =>
    refine pars_trans (pars_app .refl (read_nil cl hS)) ?_
    exact pars_call (xs := [(Q1, _)]) cl hk (by simp only [«serverVersion.Session_2f_Server_2f_spec_3a_Cmd.is__halt»]; walks_num)
  | cons b p =>
    have hb72 : b.toNat ≠ 72 := by
      intro e; apply h; simp only [List.head?_cons, Option.some.injEq]; exact UInt8.toNat_inj.1 e
    refine pars_trans (pars_app .refl (cmd_read cl hb hS)) ?_
    unfold cmdOf
    repeat' split
    all_goals first
      | exact absurd ‹_› hb72
      | exact pars_call (xs := [(Q1, _)]) cl hk (by simp only [«serverVersion.Session_2f_Server_2f_spec_3a_Cmd.is__halt»]; walks_num)

theorem is_quiet (cl : Book.Closed B) (hb : Contains B baseVersion) (hS : Contains B serverVersion) {q : List UInt8}
    (h : q.head? = some 78 ∨ ∃ s j, q = 71 :: s :: j) :
    Pars B (App Q1 (Ref "Session_2f_Server_2f_spec_3a_Cmd.is__quiet") (App Q1 (Ref "Session_2f_Server_2f_impl_3a_Cmd.read") (bytes q))) (Form.bool true) := by
  have hk := sv hS «serverVersion.Session_2f_Server_2f_spec_3a_Cmd.is__quiet»
  rcases h with h | ⟨s, j, rfl⟩
  · cases q with
    | nil => cases h
    | cons b p =>
      obtain rfl : b = 78 := by simpa using h
      exact pars_trans (pars_app .refl (cmd_read cl hb hS))
        (pars_call (xs := [(Q1, _)]) cl hk (by simp only [«serverVersion.Session_2f_Server_2f_spec_3a_Cmd.is__quiet», cmdOf]; walks_num))
  · exact pars_trans (pars_app .refl (cmd_read cl hb hS))
      (pars_call (xs := [(Q1, _)]) cl hk (by simp only [«serverVersion.Session_2f_Server_2f_spec_3a_Cmd.is__quiet», cmdOf]; walks_num))

-- Lists of requests and replies
-- -----------------------------

-- Requests.have_compile(qs), Requests.have_halt(qs), Requests.are_quiet(qs), Replies.are_done(rs), Replies.are_small(rs)
def haveCompile (qs : List (List UInt8)) : Term := App Q1 (Ref "Session_2f_Server_2f_spec_3a_Requests.have__compile") (Form.texts qs)
def haveHalt (qs : List (List UInt8)) : Term := App Q1 (Ref "Session_2f_Server_2f_spec_3a_Requests.have__halt") (Form.texts qs)
def areQuiet (qs : List (List UInt8)) : Term := App Q1 (Ref "Session_2f_Server_2f_spec_3a_Requests.are__quiet") (Form.texts qs)
def areDone (rs : List (List UInt8)) : Term := App Q1 (Ref "Session_2f_Server_2f_spec_3a_Replies.are__done") (Form.texts rs)
def areSmall (rs : List (List UInt8)) : Term := App Q1 (Ref "Session_2f_Server_2f_spec_3a_Replies.are__small") (Form.texts rs)

theorem or_false_pars (cl : Book.Closed B) (hb : Contains B baseVersion) (p : Pars B X (Form.bool false)) (q : Pars B Y y) :
    Pars B (App Q1 (App Q1 (Ref "Bool.or") X) Y) y :=
  pars_trans (pars_app (pars_app .refl p) q) (pars_call (xs := [(Q1, _), (Q1, _)]) cl (bs hb «baseVersion.Bool.or»)
    (by simp only [«baseVersion.Bool.or»]; walks_num))

theorem and_true_pars (cl : Book.Closed B) (hb : Contains B baseVersion) (p : Pars B X (Form.bool true)) (q : Pars B Y y) :
    Pars B (App Q1 (App Q1 (Ref "Bool.and") X) Y) y :=
  pars_trans (pars_app (pars_app .refl p) q) (pars_call (xs := [(Q1, _), (Q1, _)]) cl (bs hb «baseVersion.Bool.and»)
    (by simp only [«baseVersion.Bool.and»]; walks_num))

theorem no_compile (cl : Book.Closed B) (hb : Contains B baseVersion) (hS : Contains B serverVersion)
    (h : ∀ q ∈ qs, q.head? ≠ some 67) : Pars B (haveCompile qs) (Form.bool false) := by
  have hk := sv hS «serverVersion.Session_2f_Server_2f_spec_3a_Requests.have__compile»
  induction qs with
  | nil => exact pars_call (xs := [(Q1, _)]) cl hk (by simp only [«serverVersion.Session_2f_Server_2f_spec_3a_Requests.have__compile»]; walks; rfl)
  | cons q qs ih =>
    refine pars_trans (pars_call (xs := [(Q1, _)]) cl hk
      (u := App Q1 (App Q1 (Ref "Bool.or") (App Q1 (Ref "Session_2f_Server_2f_spec_3a_Cmd.is__compile") (App Q1 (Ref "Session_2f_Server_2f_impl_3a_Cmd.read") (bytes q))))
        (haveCompile qs)) (by simp only [«serverVersion.Session_2f_Server_2f_spec_3a_Requests.have__compile», haveCompile]; walks)) ?_
    exact or_false_pars cl hb (is_compile cl hb hS (h q (by simp))) (ih fun q hq => h q (by simp [hq]))

theorem no_halt (cl : Book.Closed B) (hb : Contains B baseVersion) (hS : Contains B serverVersion)
    (h : ∀ q ∈ qs, q.head? ≠ some 72) : Pars B (haveHalt qs) (Form.bool false) := by
  have hk := sv hS «serverVersion.Session_2f_Server_2f_spec_3a_Requests.have__halt»
  induction qs with
  | nil => exact pars_call (xs := [(Q1, _)]) cl hk (by simp only [«serverVersion.Session_2f_Server_2f_spec_3a_Requests.have__halt»]; walks; rfl)
  | cons q qs ih =>
    refine pars_trans (pars_call (xs := [(Q1, _)]) cl hk
      (u := App Q1 (App Q1 (Ref "Bool.or") (App Q1 (Ref "Session_2f_Server_2f_spec_3a_Cmd.is__halt") (App Q1 (Ref "Session_2f_Server_2f_impl_3a_Cmd.read") (bytes q))))
        (haveHalt qs)) (by simp only [«serverVersion.Session_2f_Server_2f_spec_3a_Requests.have__halt», haveHalt]; walks)) ?_
    exact or_false_pars cl hb (is_halt cl hb hS (h q (by simp))) (ih fun q hq => h q (by simp [hq]))

theorem all_quiet (cl : Book.Closed B) (hb : Contains B baseVersion) (hS : Contains B serverVersion)
    (h : ∀ q ∈ qs, q.head? = some 78 ∨ ∃ s j, q = 71 :: s :: j) : Pars B (areQuiet qs) (Form.bool true) := by
  have hk := sv hS «serverVersion.Session_2f_Server_2f_spec_3a_Requests.are__quiet»
  induction qs with
  | nil => exact pars_call (xs := [(Q1, _)]) cl hk (by simp only [«serverVersion.Session_2f_Server_2f_spec_3a_Requests.are__quiet»]; walks; rfl)
  | cons q qs ih =>
    refine pars_trans (pars_call (xs := [(Q1, _)]) cl hk
      (u := App Q1 (App Q1 (Ref "Bool.and") (App Q1 (Ref "Session_2f_Server_2f_spec_3a_Cmd.is__quiet") (App Q1 (Ref "Session_2f_Server_2f_impl_3a_Cmd.read") (bytes q))))
        (areQuiet qs)) (by simp only [«serverVersion.Session_2f_Server_2f_spec_3a_Requests.are__quiet», areQuiet]; walks)) ?_
    exact and_true_pars cl hb (is_quiet cl hb hS (h q (by simp))) (ih fun q hq => h q (by simp [hq]))

theorem is_last (cl : Book.Closed B) (hb : Contains B baseVersion) (hS : Contains B serverVersion) {r : List UInt8} :
    Pars B (App Q1 (Ref "Session_2f_Server_2f_spec_3a_Reply.is__last") (bytes r)) (Form.bool (decide (r.head? = some 77))) := by
  have hk := sv hS «serverVersion.Session_2f_Server_2f_spec_3a_Reply.is__last»
  cases r with
  | nil => exact pars_call (xs := [(Q1, _)]) cl hk (by simp only [«serverVersion.Session_2f_Server_2f_spec_3a_Reply.is__last», bytes_nil]; walks_num)
  | cons b p =>
    refine pars_trans (pars_call (xs := [(Q1, _)]) cl hk
      (u := App Q1 (App Q1 (Ref "U32.is__eq") (App Q1 (Ref "Shared_2f_shared_3a_Byte.to__u32") (byte b))) (Ref "U32.lit77"))
      (by simp only [«serverVersion.Session_2f_Server_2f_spec_3a_Reply.is__last», bytes_cons]; walks)) ?_
    refine pars_trans (pars_app (pars_app .refl (to_u32 cl hb (sv hS «serverVersion.Shared_2f_shared_3a_Word.pad») (sv hS «serverVersion.Shared_2f_shared_3a_Byte.to__u32»))) .refl) ?_
    have h := is_letter cl hb (b := b) (litd «baseVersion.U32.lit77») (n := 77) (by decide)
    have e : decide ((b :: p).head? = some 77) = decide (b.toNat = 77) := by
      simp only [List.head?_cons, Option.some.injEq, decide_eq_decide]
      exact ⟨fun e => by rw [e]; rfl, fun e => UInt8.toNat_inj.1 e⟩
    rw [e]; exact h

theorem are_done (cl : Book.Closed B) (hb : Contains B baseVersion) (hS : Contains B serverVersion) {rs : List (List UInt8)} :
    Pars B (areDone rs) (Form.bool (decide (∃ r ∈ rs.getLast?, r.head? = some 77))) := by
  have hk := sv hS «serverVersion.Session_2f_Server_2f_spec_3a_Replies.are__done»
  induction rs with
  | nil => exact pars_call (xs := [(Q1, _)]) cl hk (by simp only [«serverVersion.Session_2f_Server_2f_spec_3a_Replies.are__done», Turns.texts_nil]; walks_num)
  | cons r rs ih =>
    cases rs with
    | nil =>
      have e : decide (∃ x ∈ [r].getLast?, x.head? = some 77) = decide (r.head? = some 77) := by simp
      rw [e]
      exact pars_trans (pars_call (xs := [(Q1, _)]) cl hk (u := App Q1 (Ref "Session_2f_Server_2f_spec_3a_Reply.is__last") (bytes r))
        (by simp only [«serverVersion.Session_2f_Server_2f_spec_3a_Replies.are__done»]; walks)) (is_last cl hb hS)
    | cons s rs =>
      rw [List.getLast?_cons_cons]
      exact pars_trans (pars_call (xs := [(Q1, _)]) cl hk (u := areDone (s :: rs))
        (by simp only [«serverVersion.Session_2f_Server_2f_spec_3a_Replies.are__done», areDone]; walks)) ih

theorem nat_eq_pars (cl : Book.Closed B) (hb : Contains B baseVersion) :
    Pars B (App Q1 (App Q1 (Ref "Nat.is__eq") (Form.nat n)) (Form.nat n)) (Form.bool true) := by
  have hk := bs hb «baseVersion.Nat.cmp»
  have hc : Pars B (App Q1 (App Q1 (Ref "Nat.cmp") (Form.nat n)) (Form.nat n)) (ctor (order 0 0) []) := by
    induction n with
    | zero => exact pars_call (xs := [(Q1, _), (Q1, _)]) cl hk (by simp only [«baseVersion.Nat.cmp»]; walks_num; rfl)
    | succ n ih =>
      exact pars_trans (pars_call (xs := [(Q1, _), (Q1, _)]) cl hk (u := App Q1 (App Q1 (Ref "Nat.cmp") (Form.nat n)) (Form.nat n))
        (by simp only [«baseVersion.Nat.cmp»]; walks_num)) ih
  refine pars_trans (pars_call (xs := [(Q1, _), (Q1, _)]) cl (bs hb «baseVersion.Nat.is__eq»)
    (u := App Q1 (Ref "Cmp.is__eq") (App Q1 (App Q1 (Ref "Nat.cmp") (Form.nat n)) (Form.nat n)))
    (by simp only [«baseVersion.Nat.is__eq»]; walks_num)) (pars_trans (pars_app .refl hc) ?_)
  exact cmp_is_eq cl hb

-- List.length(&2, A, xs)
def lengthOf (A xs : Term) : Term := App Q1 (App Q0 (App Q0 (Ref "List.length") (Lab "Q2")) A) xs

theorem list_nil : list [] = Tup Q1 (Lab "Nil") (Lab "()") := rfl
theorem list_cons : list (x :: xs) = Tup Q1 (Lab "Con") (Tup Q1 x (Tup Q1 (list xs) (Lab "()"))) := rfl

theorem length_pars (cl : Book.Closed B) (hb : Contains B baseVersion) : Pars B (lengthOf A (list xs)) (Form.nat xs.length) := by
  have hk := bs hb «baseVersion.List.length»
  induction xs with
  | nil => exact pars_call (xs := [(Q0, _), (Q0, _), (Q1, _)]) cl hk (by simp only [«baseVersion.List.length», list_nil]; walks_num)
  | cons x xs ih =>
    refine pars_trans (pars_call (xs := [(Q0, _), (Q0, _), (Q1, _)]) cl hk
      (u := Tup Q1 (Lab "Succ") (Tup Q1 (lengthOf A (list xs)) (Lab "()"))) (by simp only [«baseVersion.List.length», list_cons, lengthOf]; walks)) ?_
    exact pars_tup .refl (pars_tup ih .refl)

theorem small (cl : Book.Closed B) (hb : Contains B baseVersion) (hS : Contains B serverVersion)
    (h : ∀ r ∈ rs, r.length < 2 ^ 32) : Pars B (areSmall rs) (Form.bool true) := by
  have hk := sv hS «serverVersion.Session_2f_Server_2f_spec_3a_Replies.are__small»
  induction rs with
  | nil => exact pars_call (xs := [(Q1, _)]) cl hk (by simp only [«serverVersion.Session_2f_Server_2f_spec_3a_Replies.are__small»]; walks; rfl)
  | cons r rs ih =>
    refine pars_trans (pars_call (xs := [(Q1, _)]) cl hk
      (u := App Q1 (App Q1 (Ref "Bool.and") (App Q2 (Ref "Compiler_2f_Native_2f_impl_3a_Nat.fits") (lengthOf (App Q1 (Ref "Word") (Form.nat 8)) (bytes r))))
        (areSmall rs)) (by simp only [«serverVersion.Session_2f_Server_2f_spec_3a_Replies.are__small», areSmall, lengthOf]; walks)) ?_
    refine and_true_pars cl hb ?_ (ih fun q hq => h q (by simp [hq]))
    have hl : Pars B (lengthOf (App Q1 (Ref "Word") (Form.nat 8)) (bytes r)) (Form.nat r.length) := by
      simpa [bytes] using length_pars cl hb (A := App Q1 (Ref "Word") (Form.nat 8)) (xs := r.map byte)
    refine pars_trans (pars_app .refl hl) (pars_trans (pars_call (xs := [(Q2, _)]) cl (sv hS «serverVersion.Compiler_2f_Native_2f_impl_3a_Nat.fits»)
      (u := App Q1 (App Q1 (Ref "Nat.is__eq") (App Q1 (Ref "U32.to__nat") (App Q1 (Ref "U32.from__nat") (Form.nat r.length)))) (Form.nat r.length))
      (by simp only [«serverVersion.Compiler_2f_Native_2f_impl_3a_Nat.fits»]; walks)) ?_)
    refine pars_trans (pars_app (pars_app .refl (pars_trans (pars_app .refl (from_nat cl hb)) (u32_to_nat cl hb))) .refl) ?_
    rw [Nat.mod_eq_of_lt (h r (by simp))]
    exact nat_eq_pars cl hb

-- the letters that spec.bend writes
theorem letters : impl "U32.lit67" = "U32.lit67" ∧ impl "U32.lit71" = "U32.lit71" ∧ impl "U32.lit78" = "U32.lit78" ∧
    impl "U32.lit99" = "U32.lit99" ∧ impl "U32.lit118" = "U32.lit118" ∧ impl "U32.lit87" = "U32.lit87" := by decide +kernel

theorem letter_pars (hB : Trusted B) (cl : Book.Closed B) (hb : Contains B baseVersion) (hS : Contains B serverVersion) (d : Def) (hd : d ∈ baseVersion)
    (hv : d.v = u32 b.toNat) (hi : impl d.k = d.k) (hT : d.T = Ref "U32") (ho : d.o = false) (px : Pars B X (Ref d.k)) :
    Pars B (App Q1 (Ref "Session_2f_Server_2f_spec_3a_Letter") X) (byte b) := by
  have u : impl "U32" = "U32" := impl_kept (by decide)
  have e : Rename.defn impl d = d := by
    obtain ⟨k, T, v, o⟩ := d
    simp only at hv hi hT
    subst hv hT
    simp [Rename.defn, Rename.term, u32, ctor, hi, u]
  have hk : Book.get (Rename.book impl B) d.k = some d := by
    rw [Rename.get_book impl_ok, hi, hb d hd, Option.map_some, e]
  have r := (Rename.runs_iff' impl_ok).1 (Gives.lit_run (b := b) hB.holds hk hv)
  have n : impl "Byte.from__u32" = "Shared_2f_shared_3a_Byte.from__u32" := by rw [← impl_names.2.2.2.2.2.2.2.2.1, impl_impl]
  have r : Runs B (App Q1 (Ref "Shared_2f_shared_3a_Byte.from__u32") (Ref d.k)) (byte b) := by
    simpa [EvalVersion.fromLit, Rename.term, n, hi, byte] using r
  refine pars_trans (pars_app .refl px) (pars_trans (pars_call (xs := [(Q1, _)]) cl (sv hS «serverVersion.Session_2f_Server_2f_spec_3a_Letter»)
    (u := App Q1 (Ref "Shared_2f_shared_3a_Byte.from__u32") (Ref d.k)) (by simp only [«serverVersion.Session_2f_Server_2f_spec_3a_Letter»]; walks)) (r.pars cl))

-- What a host sends
-- -----------------

theorem compile_pars (hB : Trusted B) (cl : Book.Closed B) (hb : Contains B baseVersion) (hS : Contains B serverVersion) :
    Pars B (Ref "Session_2f_Server_2f_spec_3a_Compile") (bytes [letter 'C']) := by
  have h := sv hS «serverVersion.Session_2f_Server_2f_spec_3a_Compile»
  refine .step (.delta h (cl _ _ h)) ?_
  exact pars_tup .refl (pars_tup (letter_pars (b := letter 'C') hB cl hb hS «baseVersion.U32.lit67» (by simp [baseVersion]) rfl letters.1 rfl rfl .refl) .refl)

theorem next_pars (hB : Trusted B) (cl : Book.Closed B) (hb : Contains B baseVersion) (hS : Contains B serverVersion) :
    Pars B (Ref "Session_2f_Server_2f_spec_3a_Next") (bytes [letter 'N']) := by
  have h := sv hS «serverVersion.Session_2f_Server_2f_spec_3a_Next»
  refine .step (.delta h (cl _ _ h)) ?_
  exact pars_tup .refl (pars_tup (letter_pars (b := letter 'N') hB cl hb hS «baseVersion.U32.lit78» (by simp [baseVersion]) rfl letters.2.2.1 rfl rfl .refl) .refl)

theorem log_pars (hB : Trusted B) (cl : Book.Closed B) (hb : Contains B baseVersion) (hS : Contains B serverVersion) {value : Bool} {k : List UInt8} :
    Pars B (App Q1 (App Q1 (Ref "Session_2f_Server_2f_spec_3a_Log") (Form.bool value)) (bytes k))
      (bytes (letter 'G' :: letter (if value then 'v' else 'c') :: k)) := by
  have hk := sv hS «serverVersion.Session_2f_Server_2f_spec_3a_Side.letter»
  refine pars_trans (pars_call (xs := [(Q1, _), (Q1, _)]) cl (sv hS «serverVersion.Session_2f_Server_2f_spec_3a_Log»)
    (u := Tup Q1 (Lab "Con") (Tup Q1 (App Q1 (Ref "Session_2f_Server_2f_spec_3a_Letter") (Ref "U32.lit71"))
      (Tup Q1 (Tup Q1 (Lab "Con") (Tup Q1 (App Q1 (Ref "Session_2f_Server_2f_spec_3a_Letter") (App Q1 (Ref "Session_2f_Server_2f_spec_3a_Side.letter") (Form.bool value)))
        (Tup Q1 (bytes k) (Lab "()")))) (Lab "()"))))
    (by simp only [«serverVersion.Session_2f_Server_2f_spec_3a_Log»]; walks)) ?_
  refine pars_tup .refl (pars_tup (letter_pars (b := letter 'G') hB cl hb hS «baseVersion.U32.lit71» (by simp [baseVersion]) rfl letters.2.1 rfl rfl .refl)
    (pars_tup (pars_tup .refl (pars_tup ?_ .refl)) .refl))
  cases value
  · exact letter_pars (b := letter 'c') hB cl hb hS «baseVersion.U32.lit99» (by simp [baseVersion]) rfl letters.2.2.2.1 rfl rfl
      (pars_call (xs := [(Q1, _)]) cl hk (by simp only [«serverVersion.Session_2f_Server_2f_spec_3a_Side.letter»]; walks_num; rfl))
  · exact letter_pars (b := letter 'v') hB cl hb hS «baseVersion.U32.lit118» (by simp [baseVersion]) rfl letters.2.2.2.2.1 rfl rfl
      (pars_call (xs := [(Q1, _)]) cl hk (by simp only [«serverVersion.Session_2f_Server_2f_spec_3a_Side.letter»]; walks_num; rfl))

theorem then_pars (hB : Trusted B) (cl : Book.Closed B) (hb : Contains B baseVersion) (hS : Contains B serverVersion) :
    Pars B (compileThen before after) (Form.texts (before ++ [letter 'C'] :: after)) :=
  pars_trans (pars_app .refl (pars_tup .refl (pars_tup (compile_pars hB cl hb hS) .refl)))
    (append_pars (xs := before) (ys := [letter 'C'] :: after) cl hb)

theorem whole_pars (hB : Trusted B) (cl : Book.Closed B) (hb : Contains B baseVersion) (hS : Contains B serverVersion) :
    Pars B (wholeOf before m) (Form.texts (before ++ [letter 'C'] :: List.replicate m [letter 'N'])) := by
  have hk := bs hb «baseVersion.List.replicate»
  have hr : Pars B (App Q2 (App Q1 (App Q0 (Ref "List.replicate") (Ref "Session_2f_Server_2f_spec_3a_Bytes")) (Form.nat m)) (Ref "Session_2f_Server_2f_spec_3a_Next"))
      (Form.texts (List.replicate m [letter 'N'])) := by
    refine pars_trans (pars_app .refl (next_pars hB cl hb hS)) ?_
    induction m with
    | zero => exact pars_call (xs := [(Q0, _), (Q1, _), (Q2, _)]) cl hk (by simp only [«baseVersion.List.replicate», List.replicate, Turns.texts_nil]; walks_num)
    | succ m ih =>
      refine pars_trans (pars_call (xs := [(Q0, _), (Q1, _), (Q2, _)]) cl hk
        (u := Tup Q1 (Lab "Con") (Tup Q1 (bytes [letter 'N']) (Tup Q1 (App Q2 (App Q1 (App Q0 (Ref "List.replicate") (Ref "Session_2f_Server_2f_spec_3a_Bytes")) (Form.nat m))
          (bytes [letter 'N'])) (Lab "()")))) (by simp only [«baseVersion.List.replicate»]; walks_num)) ?_
      exact pars_tup .refl (pars_tup .refl (pars_tup ih .refl))
  refine pars_trans (pars_call (xs := [(Q1, _), (Q1, _)]) cl (sv hS «serverVersion.Session_2f_Server_2f_spec_3a_Requests.whole»)
    (u := appendOf (Form.texts before) (Tup Q1 (Lab "Con") (Tup Q1 (Ref "Session_2f_Server_2f_spec_3a_Compile")
      (Tup Q1 (App Q2 (App Q1 (App Q0 (Ref "List.replicate") (Ref "Session_2f_Server_2f_spec_3a_Bytes")) (Form.nat m)) (Ref "Session_2f_Server_2f_spec_3a_Next")) (Lab "()")))))
    (by simp only [«serverVersion.Session_2f_Server_2f_spec_3a_Requests.whole», appendOf]; walks)) ?_
  exact pars_trans (pars_app .refl (pars_tup .refl (pars_tup (compile_pars hB cl hb hS) (pars_tup hr .refl))))
    (append_pars (xs := before) (ys := [letter 'C'] :: List.replicate m [letter 'N']) cl hb)

theorem logs_pars (hB : Trusted B) (cl : Book.Closed B) (hb : Contains B baseVersion) (hS : Contains B serverVersion) {value : Bool} {k : List UInt8} :
    Pars B (logAfter before quiet value k)
      (Form.texts (before ++ [letter 'C'] :: (quiet ++ [letter 'G' :: letter (if value then 'v' else 'c') :: k]))) := by
  refine pars_trans (pars_call (xs := [(Q1, _), (Q1, _), (Q1, _), (Q1, _)]) cl (sv hS «serverVersion.Session_2f_Server_2f_spec_3a_Requests.log»)
    (u := appendOf (Form.texts before) (Tup Q1 (Lab "Con") (Tup Q1 (Ref "Session_2f_Server_2f_spec_3a_Compile")
      (Tup Q1 (appendOf (Form.texts quiet) (Tup Q1 (Lab "Con") (Tup Q1 (App Q1 (App Q1 (Ref "Session_2f_Server_2f_spec_3a_Log") (Form.bool value)) (bytes k))
        (Tup Q1 (Tup Q1 (Lab "Nil") (Lab "()")) (Lab "()"))))) (Lab "()")))))
    (by simp only [«serverVersion.Session_2f_Server_2f_spec_3a_Requests.log», appendOf]; cases value <;> walks)) ?_
  have hl : Pars B (Tup Q1 (Lab "Con") (Tup Q1 (App Q1 (App Q1 (Ref "Session_2f_Server_2f_spec_3a_Log") (Form.bool value)) (bytes k))
      (Tup Q1 (Tup Q1 (Lab "Nil") (Lab "()")) (Lab "()")))) (Form.texts [letter 'G' :: letter (if value then 'v' else 'c') :: k]) :=
    pars_tup .refl (pars_tup (log_pars hB cl hb hS) .refl)
  exact pars_trans (pars_app .refl (pars_tup .refl (pars_tup (compile_pars hB cl hb hS)
    (pars_tup (pars_trans (pars_app .refl hl) (append_pars cl hb)) .refl))))
    (append_pars (xs := before) (ys := [letter 'C'] :: (quiet ++ [letter 'G' :: letter (if value then 'v' else 'c') :: k])) cl hb)

theorem last_pars (cl : Book.Closed B) (hb : Contains B baseVersion) (hS : Contains B serverVersion) (h : rs.getLast? = some r) :
    Pars B (lastOf (Form.texts rs)) (bytes r) := by
  have hg := bs hb «baseVersion.List.last.go»
  have go {x : List UInt8} {xs : List (List UInt8)} : Pars B (App Q1 (App Q1 (App Q0 (App Q0 (Ref "List.last.go") (Lab "Q2")) (Ref "Session_2f_Server_2f_spec_3a_Bytes")) (Form.texts xs)) (bytes x))
      (bytes ((x :: xs).getLast (by simp))) := by
    induction xs generalizing x with
    | nil => exact pars_call (xs := [(Q0, _), (Q0, _), (Q1, _), (Q1, _)]) cl hg (by simp only [«baseVersion.List.last.go»]; walks)
    | cons y ys ih =>
      rw [List.getLast_cons_cons]
      exact pars_trans (pars_call (xs := [(Q0, _), (Q0, _), (Q1, _), (Q1, _)]) cl hg
        (u := App Q1 (App Q1 (App Q0 (App Q0 (Ref "List.last.go") (Lab "Q2")) (Ref "Session_2f_Server_2f_spec_3a_Bytes")) (Form.texts ys)) (bytes y))
        (by simp only [«baseVersion.List.last.go»]; walks)) ih
  cases rs with
  | nil => simp at h
  | cons x xs =>
    have e : (x :: xs).getLast (by simp) = r := by
      rw [List.getLast?_eq_some_getLast (by simp)] at h; exact Option.some.inj h
    refine pars_trans (pars_call (xs := [(Q1, _)]) cl (sv hS «serverVersion.Session_2f_Server_2f_spec_3a_Replies.last»)
      (u := App Q1 (App Q1 (App Q0 (App Q0 (Ref "Maybe.default") (Lab "Q2")) (Ref "Session_2f_Server_2f_spec_3a_Bytes"))
        (App Q1 (App Q0 (App Q0 (Ref "List.last") (Lab "Q2")) (Ref "Session_2f_Server_2f_spec_3a_Bytes")) (Form.texts (x :: xs)))) (Tup Q1 (Lab "Nil") (Lab "()")))
      (by simp only [«serverVersion.Session_2f_Server_2f_spec_3a_Replies.last»]; walks)) ?_
    refine pars_trans (pars_app (pars_app .refl (pars_trans (pars_call (xs := [(Q0, _), (Q0, _), (Q1, _)]) cl (bs hb «baseVersion.List.last»)
      (u := Tup Q1 (Lab "Some") (Tup Q1 (App Q1 (App Q1 (App Q0 (App Q0 (Ref "List.last.go") (Lab "Q2")) (Ref "Session_2f_Server_2f_spec_3a_Bytes")) (Form.texts xs)) (bytes x)) (Lab "()")))
      (by simp only [«baseVersion.List.last»]; walks)) (pars_tup .refl (pars_tup go .refl)))) .refl) ?_
    rw [e]
    exact pars_call (xs := [(Q0, _), (Q0, _), (Q1, _), (Q1, _)]) cl (bs hb «baseVersion.Maybe.default») (by simp only [«baseVersion.Maybe.default»]; walks)

-- Server.serves(t, ..): the replies of a server that takes the requests, and t more
theorem serves_pars (cl : Book.Closed B) (hb : Contains B baseVersion) (hS : Contains B serverVersion) :
    Pars B (servesOf (Form.nat t) n (Form.texts qs)) (repliesOf (Form.nat (qs.length + t)) n (Form.texts qs)) := by
  refine pars_trans (pars_call (xs := [(Q1, _), (Q1, _), (Q1, _), (Q2, _)]) cl (sv hS «serverVersion.Session_2f_Server_2f_spec_3a_Server.serves»)
    (u := repliesOf (App Q1 (App Q1 (Ref "Nat.add") (lengthOf (Ref "Session_2f_Server_2f_spec_3a_Bytes") (Form.texts qs))) (Form.nat t)) n (Form.texts qs))
    (by simp only [«serverVersion.Session_2f_Server_2f_spec_3a_Server.serves», repliesOf, lengthOf]; walks)) ?_
  have hl : Pars B (lengthOf (Ref "Session_2f_Server_2f_spec_3a_Bytes") (Form.texts qs)) (Form.nat qs.length) := by
    simpa [Form.texts] using length_pars cl hb (A := Ref "Session_2f_Server_2f_spec_3a_Bytes") (xs := qs.map bytes)
  exact pars_app (pars_app (pars_app (pars_app .refl (pars_trans (pars_app (pars_app .refl hl) .refl) (add_pars cl hb))) .refl) .refl) .refl

end Protocol
