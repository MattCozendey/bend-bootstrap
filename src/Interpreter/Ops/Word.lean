import Interpreter.Ops.Add
import Interpreter.Ops.Nat

-- Ops.Word
-- ========
--
-- The steps of Word.zero, Word.not, Word.xor, Word.shl.out, Word.mul.go and
-- Word.mul, at any width.

open Quan Term

set_option linter.unusedSimpArgs false

set_option maxRecDepth 4000

namespace Ops

-- a bit is the Bool of its lowest bit
theorem bit_bool : bit v = Form.bool (v % 2 = 1) := by
  unfold bit Form.bool; split <;> simp_all

theorem bit_mod : bit (v % 2) = bit v := by simp [bit, Nat.mod_mod]

-- Zero
-- ----

theorem word_zero_steps (h : Has bk "Word.zero" «opsDefs.Word.zero».v) :
    Steps bk (n + 1) (App Q1 (Ref "Word.zero") (Form.nat n)) (bits n 0) := by
  induction n with
  | zero =>
    exact step_call (xs := [(Q1, _)]) h (.cons (fun _ => value_nat) .nil)
      (by simp [walk, «opsDefs.Word.zero», Form.nat, bits, ctor, takes, Quan.live, Quan.fld, Term.sub,
        spine]) .refl
  | succ n ih =>
    exact step_call (xs := [(Q1, _)]) h (.cons (fun _ => value_nat) .nil)
      (u := ctor "WCon" [bit 0, App Q1 (Ref "Word.zero") (Form.nat n)])
      (by simp [walk, «opsDefs.Word.zero», nat_succ, ctor, takes, Quan.live, Quan.fld, Term.sub, spine,
        bindsAt, Env.sub, sub_nat])
      (ctor2v value_bit ih)

-- Not
-- ---

-- Word.not n w: each bit of w flipped
def notV : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => (1 - v % 2) + 2 * notV n (v / 2)

theorem bit_not_steps (h : Has bk "Bool.not" «opsDefs.Bool.not».v) :
    Steps bk 1 (App Q1 (Ref "Bool.not") (bit v)) (bit (1 - v % 2)) := by
  have := not_steps (b := decide (v % 2 = 1)) h
  rw [bit_bool, bit_bool]
  rcases Nat.mod_two_eq_zero_or_one v with hv | hv <;> simp_all

theorem word_not_steps (h : Has bk "Word.not" «opsDefs.Word.not».v)
    (hb : Has bk "Bool.not" «opsDefs.Bool.not».v) :
    Steps bk (2 * n + 1) (App Q1 (App Q1 (Ref "Word.not") (Form.nat n)) (bits n v)) (bits n (notV n v)) := by
  have vs : ∀ n v, Values bk [(Q1, Form.nat n), (Q1, bits n v)] := fun _ _ =>
    .cons (fun _ => value_nat) (.cons (fun _ => value_bits) .nil)
  induction n generalizing v with
  | zero =>
    exact step_call (xs := [(Q1, _), (Q1, _)]) h (vs _ _)
      (by simp [walk, «opsDefs.Word.not», Form.nat, bits, ctor, takes, Quan.live, Quan.fld, Term.sub,
        spine, bindsAt]) .refl
  | succ n ih =>
    exact steps_eq (step_call (xs := [(Q1, _), (Q1, _)]) h (vs _ _)
      (u := ctor "WCon" [App Q1 (Ref "Bool.not") (bit v),
        App Q1 (App Q1 (Ref "Word.not") (Form.nat n)) (bits n (v / 2))])
      (by simp [walk, «opsDefs.Word.not», nat_succ, bits_succ, ctor, takes, Quan.live, Quan.fld, Term.sub,
        spine, bindsAt, Env.sub, sub_nat, sub_bits])
      (ctor2 (bit_not_steps hb) value_bit ih)) (by omega)
      (by rw [notV, bits_cons (by omega)])

-- Xor
-- ---

-- Word.xor n a b: the bits of a and b xor'ed, and its steps: Bool.xor takes
-- one more step on a True bit of a
def xorV : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, v, w => (if (v % 2 = 1) ^^ (w % 2 = 1) then 1 else 0) + 2 * xorV n (v / 2) (w / 2)

def xorC : Nat → Nat → Nat
  | 0, _ => 1
  | n + 1, v => xorC n (v / 2) + 2 + v % 2

theorem bit_xor_steps (h : Has bk "Bool.xor" «opsDefs.Bool.xor».v) (hn : Has bk "Bool.not" «opsDefs.Bool.not».v) :
    Steps bk (1 + v % 2) (App Q1 (App Q1 (Ref "Bool.xor") (bit v)) (bit w))
      (bit (if (v % 2 = 1) ^^ (w % 2 = 1) then 1 else 0)) := by
  have := xor_steps (y := decide (v % 2 = 1)) (z := decide (w % 2 = 1)) h hn
  rw [bit_bool, bit_bool, bit_bool]
  rcases Nat.mod_two_eq_zero_or_one v with hv | hv <;>
  rcases Nat.mod_two_eq_zero_or_one w with hw | hw <;> simp_all

theorem word_xor_steps (h : Has bk "Word.xor" «opsDefs.Word.xor».v)
    (hx : Has bk "Bool.xor" «opsDefs.Bool.xor».v) (hn : Has bk "Bool.not" «opsDefs.Bool.not».v) :
    Steps bk (xorC n v) (App Q1 (App Q1 (App Q1 (Ref "Word.xor") (Form.nat n)) (bits n v)) (bits n w))
      (bits n (xorV n v w)) := by
  have vs : ∀ n v w, Values bk [(Q1, Form.nat n), (Q1, bits n v), (Q1, bits n w)] := fun _ _ _ =>
    .cons (fun _ => value_nat) (.cons (fun _ => value_bits) (.cons (fun _ => value_bits) .nil))
  induction n generalizing v w with
  | zero =>
    exact step_call (xs := [(Q1, _), (Q1, _), (Q1, _)]) h (vs _ _ _)
      (by simp [walk, «opsDefs.Word.xor», Form.nat, bits, ctor, takes, Quan.live, Quan.fld, Term.sub,
        spine, bindsAt]) .refl
  | succ n ih =>
    exact steps_eq (step_call (xs := [(Q1, _), (Q1, _), (Q1, _)]) h (vs _ _ _)
      (u := ctor "WCon" [App Q1 (App Q1 (Ref "Bool.xor") (bit v)) (bit w),
        App Q1 (App Q1 (App Q1 (Ref "Word.xor") (Form.nat n)) (bits n (v / 2))) (bits n (w / 2))])
      (by simp [walk, «opsDefs.Word.xor», nat_succ, bits_succ, ctor, takes, Quan.live, Quan.fld, Term.sub,
        spine, bindsAt, Env.sub, sub_nat, sub_bits])
      (ctor2 (bit_xor_steps hx hn) value_bit ih)) (by simp only [xorC]; omega)
      (by rw [xorV, bits_cons (by split <;> omega)])

-- Shl.out
-- -------

-- Word.shl.out n c w: the top bit of w (c when n = 0), and w shifted left
-- with c put in
def outH : Nat → Nat → Nat → Nat
  | 0, c, _ => c % 2
  | n + 1, _, v => outH n v (v / 2)

def outW : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, c, v => c % 2 + 2 * outW n v (v / 2)

-- a pair, as `bend -o` writes it
abbrev tuple (a b : Term) : Term := ctor "Tuple" [a, b]

theorem value_out_con (h : Has bk "Word.shl.out.con" «opsDefs.Word.shl.out.con».v) :
    Value bk (App Q1 (App Q0 (Ref "Word.shl.out.con") (Form.nat n)) (bit c)) :=
  part (xs := [(Q0, _), (Q1, _)]) h (.cons (fun h => nomatch h) (.cons (fun _ => value_bit) .nil))
    (by simp [walk, «opsDefs.Word.shl.out.con», takes, bindsAt, Quan.live])

theorem word_out_steps (h : Has bk "Word.shl.out" «opsDefs.Word.shl.out».v)
    (hc : Has bk "Word.shl.out.con" «opsDefs.Word.shl.out.con».v) :
    Steps bk (2 * n + 1) (App Q1 (App Q1 (App Q1 (Ref "Word.shl.out") (Form.nat n)) (bit c)) (bits n v))
      (tuple (bit (outH n c v)) (bits n (outW n c v))) := by
  have vs : ∀ n c v, Values bk [(Q1, Form.nat n), (Q1, bit c), (Q1, bits n v)] := fun _ _ _ =>
    .cons (fun _ => value_nat) (.cons (fun _ => value_bit) (.cons (fun _ => value_bits) .nil))
  induction n generalizing c v with
  | zero =>
    refine steps_eq (step_call (xs := [(Q1, _), (Q1, _), (Q1, _)]) h (vs _ _ _)
      (u := tuple (bit c) (bits 0 0))
      (by simp [walk, «opsDefs.Word.shl.out», Form.nat, bits, ctor, takes, Quan.live, Quan.fld, Term.sub,
        spine, bindsAt, Env.sub]) .refl) rfl ?_
    rw [outH, outW, bit_mod]
  | succ n ih =>
    have con : ∀ hb w, Steps bk 1 (App Q1 (App Q1 (App Q0 (Ref "Word.shl.out.con") (Form.nat n)) (bit c))
        (tuple (bit hb) (bits n w))) (tuple (bit hb) (ctor "WCon" [bit c, bits n w])) := fun hb w =>
      step_call (xs := [(Q0, _), (Q1, _), (Q1, _)]) hc
        (.cons (fun h => nomatch h) (.cons (fun _ => value_bit)
          (.cons (fun _ => value_ctor (by simpa using ⟨value_bit, value_bits⟩)) .nil)))
        (by simp [walk, «opsDefs.Word.shl.out.con», ctor, takes, Quan.live, Quan.fld, Term.sub, spine,
          bindsAt, Env.sub, sub_bits]) .refl
    refine steps_eq (step_call (xs := [(Q1, _), (Q1, _), (Q1, _)]) h (vs _ _ _)
      (u := App Q1 (App Q1 (App Q0 (Ref "Word.shl.out.con") (Form.nat n)) (bit c))
        (App Q1 (App Q1 (App Q1 (Ref "Word.shl.out") (Form.nat n)) (bit v)) (bits n (v / 2))))
      (by simp [walk, «opsDefs.Word.shl.out», nat_succ, bits_succ, ctor, takes, Quan.live, Quan.fld,
        Term.sub, spine, bindsAt, Env.sub, sub_nat, sub_bits])
      (arg (value_out_con hc) rfl ih (con _ _))) (by omega) ?_
    rw [outH, outW, bits_cons (by omega), bit_mod]

-- Mul
-- ---

-- a call of Word.mul.go n m a b acc
abbrev goT (n m : Nat) (a b acc : Term) : Term :=
  App Q1 (App Q2 (App Q1 (App Q1 (App Q2 (Ref "Word.mul.go") (Form.nat n)) (Form.nat m)) a) b) acc

-- Word.mul.go n m a b acc: acc plus the product of the m bits of a and b, and
-- its steps: per bit of a, the shift of b, and the add of b when the bit is True
def goCV (n : Nat) : Nat → Nat → Nat → Nat → Nat × Nat
  | 0, _, _, acc => (acc, 1)
  | m + 1, a, b, acc =>
    if a % 2 = 1 then
      let r := adcCV n acc b false false
      let g := goCV n m (a / 2) (shlV n b) r.1
      (g.1, g.2 + 1 + shrC n + (r.2 + 2))
    else
      let g := goCV n m (a / 2) (shlV n b) acc
      (g.1, g.2 + 1 + shrC n)

-- the defs that Word.mul reaches
structure MulDefs (bk : Book) : Prop where
  mul : Has bk "Word.mul" «opsDefs.Word.mul».v
  go : Has bk "Word.mul.go" «opsDefs.Word.mul.go».v
  zero : Has bk "Word.zero" «opsDefs.Word.zero».v
  shl : Has bk "Word.shl" «opsDefs.Word.shl».v
  put : Has bk "Word.shl.put" «opsDefs.Word.shl.put».v
  add : Has bk "Word.add" «opsDefs.Word.add».v
  adc : AdcDefs bk

theorem value_go3 (h : Has bk "Word.mul.go" «opsDefs.Word.mul.go».v) :
    Value bk (App Q1 (App Q1 (App Q2 (Ref "Word.mul.go") (Form.nat n)) (Form.nat m)) (bits m a)) := by
  refine part (xs := [(Q2, _), (Q1, _), (Q1, _)]) h
    (.cons (fun _ => value_nat) (.cons (fun _ => value_nat) (.cons (fun _ => value_bits) .nil))) ?_
  cases m with
  | zero =>
    simp [walk, «opsDefs.Word.mul.go», Form.nat, bits, ctor, takes, bindsAt, Quan.live, Quan.fld, data_nat']
  | succ m =>
    rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    simp [walk, «opsDefs.Word.mul.go», nat_succ, bits_succ, ctor, takes, bindsAt, Quan.live, Quan.fld,
      data_nat', ha]

theorem value_go4 (h : Has bk "Word.mul.go" «opsDefs.Word.mul.go».v) :
    Value bk (App Q2 (App Q1 (App Q1 (App Q2 (Ref "Word.mul.go") (Form.nat n)) (Form.nat m)) (bits m a))
      (bits n b)) := by
  refine part (xs := [(Q2, _), (Q1, _), (Q1, _), (Q2, _)]) h
    (.cons (fun _ => value_nat) (.cons (fun _ => value_nat) (.cons (fun _ => value_bits)
      (.cons (fun _ => value_bits) .nil)))) ?_
  cases m with
  | zero =>
    simp [walk, «opsDefs.Word.mul.go», Form.nat, bits, ctor, takes, bindsAt, Quan.live, Quan.fld, data_nat',
      data_bits']
  | succ m =>
    rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    simp [walk, «opsDefs.Word.mul.go», nat_succ, bits_succ, ctor, takes, bindsAt, Quan.live, Quan.fld,
      data_nat', data_bits', ha]

theorem go_steps (h : MulDefs bk) :
    Steps bk (goCV n m a b acc).2 (goT n m (bits m a) (bits n b) (bits n acc)) (bits n (goCV n m a b acc).1) := by
  have vs : ∀ m a b acc, Values bk [(Q2, Form.nat n), (Q1, Form.nat m), (Q1, bits m a), (Q2, bits n b),
      (Q1, bits n acc)] := fun _ _ _ _ =>
    .cons (fun _ => value_nat) (.cons (fun _ => value_nat) (.cons (fun _ => value_bits)
      (.cons (fun _ => value_bits) (.cons (fun _ => value_bits) .nil))))
  induction m generalizing a b acc with
  | zero =>
    exact step_call (xs := [(Q2, _), (Q1, _), (Q1, _), (Q2, _), (Q1, _)]) h.go (vs _ _ _ _)
      (by simp [walk, «opsDefs.Word.mul.go», Form.nat, bits, ctor, takes, bindsAt, Quan.live, Quan.fld,
        data_nat', data_bits', Term.sub, spine, Env.sub, sub_bits, goCV]) .refl
  | succ m ih =>
    have shl := word_shl_steps (n := n) (v := b) h.shl h.put
    rcases Nat.mod_two_eq_zero_or_one a with ha | ha
    · refine steps_eq (step_call (xs := [(Q2, _), (Q1, _), (Q1, _), (Q2, _), (Q1, _)]) h.go (vs _ _ _ _)
        (u := goT n m (bits m (a / 2)) (App Q1 (App Q1 (Ref "Word.shl") (Form.nat n)) (bits n b)) (bits n acc))
        (by simp [walk, «opsDefs.Word.mul.go», nat_succ, bits_succ, ctor, takes, bindsAt, Quan.live, Quan.fld,
          data_nat', data_bits', Term.sub, spine, Env.sub, sub_nat, sub_bits, ha])
        (fn (arg (value_go3 h.go) rfl shl .refl) ih)) ?_ ?_
      · simp only [goCV, ha]; simp; omega
      · simp only [goCV, ha]; simp
    · refine steps_eq (step_call (xs := [(Q2, _), (Q1, _), (Q1, _), (Q2, _), (Q1, _)]) h.go (vs _ _ _ _)
        (u := goT n m (bits m (a / 2)) (App Q1 (App Q1 (Ref "Word.shl") (Form.nat n)) (bits n b))
          (App Q1 (App Q1 (App Q1 (Ref "Word.add") (Form.nat n)) (bits n acc)) (bits n b)))
        (by simp [walk, «opsDefs.Word.mul.go», nat_succ, bits_succ, ctor, takes, bindsAt, Quan.live, Quan.fld,
          data_nat', data_bits', Term.sub, spine, Env.sub, sub_nat, sub_bits, ha])
        (fn (arg (value_go3 h.go) rfl shl .refl)
          (arg (value_go4 h.go) rfl (word_adc_steps (word_add_eq ▸ h.add) h.adc)
            (ih (a := a / 2) (b := shlV n b) (acc := adcV n acc b false false))))) ?_ ?_
      · simp only [goCV, ha, adcCV_eq]; simp; omega
      · simp only [goCV, ha, adcCV_eq]; simp

theorem word_mul_steps (h : MulDefs bk) :
    Steps bk (n + 2 + (goCV n n a b 0).2)
      (App Q1 (App Q1 (App Q2 (Ref "Word.mul") (Form.nat n)) (bits n a)) (bits n b)) (bits n (goCV n n a b 0).1) :=
  steps_eq (step_call (xs := [(Q2, _), (Q1, _), (Q1, _)]) h.mul
    (.cons (fun _ => value_nat) (.cons (fun _ => value_bits) (.cons (fun _ => value_bits) .nil)))
    (u := goT n n (bits n a) (bits n b) (App Q1 (Ref "Word.zero") (Form.nat n)))
    (by simp [walk, «opsDefs.Word.mul», takes, bindsAt, Quan.live, data_nat', Term.sub, spine, Env.sub, sub_nat,
      sub_bits])
    (arg (value_go4 h.go) rfl (word_zero_steps h.zero) (go_steps h))) (by omega) rfl

-- Values
-- ------

theorem shrV_eq (hv : v < 2 ^ n) : shrV n v = v / 2 := by
  cases n with
  | zero => simp_all [shrV]
  | succ n => rw [shrV, padV_eq, Nat.mod_eq_of_lt (by rw [Nat.pow_succ] at hv; omega)]

theorem notV_eq (hv : v < 2 ^ n) : notV n v = 2 ^ n - 1 - v := by
  induction n generalizing v with
  | zero => simp_all [notV]
  | succ n ih =>
    have h2 : v / 2 < 2 ^ n := by rw [Nat.pow_succ] at hv; omega
    rw [notV, ih h2, Nat.pow_succ]
    have := Nat.two_pow_pos n
    omega

theorem outW_eq : outW n c v = putV n c v := by
  induction n generalizing c v with
  | zero => rfl
  | succ n ih => rw [outW, putV, ih]

theorem outH_eq : outH n c v = (c % 2 + 2 * v) / 2 ^ n % 2 := by
  induction n generalizing c v with
  | zero => simp [outH, Nat.mod_mod]
  | succ n ih =>
    rw [outH, ih, Nat.pow_succ', ← Nat.div_div_eq_div_mul,
      show (v % 2 + 2 * (v / 2)) = v by omega, show (c % 2 + 2 * v) / 2 = v by omega]

-- Word.mul.go, computed: m is 2 ^ n
def goF (n M : Nat) : Nat → Nat → Nat → Nat → Nat × Nat
  | 0, _, _, acc => (acc, 1)
  | m + 1, a, b, acc =>
    if a % 2 = 1 then
      let r := adcCV n acc b false false
      let g := goF n M m (a / 2) (2 * b % M) r.1
      (g.1, g.2 + 1 + shrC n + (r.2 + 2))
    else
      let g := goF n M m (a / 2) (2 * b % M) acc
      (g.1, g.2 + 1 + shrC n)

theorem goF_eq : goF n (2 ^ n) m a b acc = goCV n m a b acc := by
  induction m generalizing a b acc with
  | zero => rfl
  | succ m ih => simp only [goF, goCV, ih, shlV_eq]

end Ops
