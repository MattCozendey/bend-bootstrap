import Solver.Proved
import Interpreter.Ops.Nat

-- Numbers
-- =======
--
-- What the defs of Base and Shared for bytes and U32s give, for the proofs of src/Solver/Whole.

open Quan Term

set_option maxRecDepth 100000

namespace Sound

variable {B : Book}

theorem types_of [Code B] : Contains B baseTypes := by
  intro d hd
  simp only [baseTypes, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Code.has «theoryVersion.Nat» (by simp [theoryVersion])
  · exact Code.has «theoryVersion.Nat.arms» (by simp [theoryVersion])
  · exact Code.has «theoryVersion.List» (by simp [theoryVersion])
  · exact Code.has «theoryVersion.List.arms» (by simp [theoryVersion])
  · exact Code.has «theoryVersion.Word» (by simp [theoryVersion])
  · exact Code.has «theoryVersion.Word.Nil» (by simp [theoryVersion])
  · exact Code.has «theoryVersion.Word.Nil.arms» (by simp [theoryVersion])
  · exact Code.has «theoryVersion.Word.Con» (by simp [theoryVersion])
  · exact Code.has «theoryVersion.Word.Con.arms» (by simp [theoryVersion])
  · exact Code.has «theoryVersion.Bool» (by simp [theoryVersion])
  · exact Code.has «theoryVersion.Bool.arms» (by simp [theoryVersion])
  · exact Code.has «theoryVersion.Maybe» (by simp [theoryVersion])
  · exact Code.has «theoryVersion.Maybe.arms» (by simp [theoryVersion])

theorem ops [Code B] (d : Def) (h : d ∈ theoryVersion := by simp [theoryVersion]) (e : d.v = v := by rfl) : Ops.Has B d.k v :=
  ⟨d, Code.has d h, e⟩

theorem steps_q [Code B] (s : Steps B n a b) (hb : Plain b) : mk B a = mk B b :=
  mk_eq.2 ⟨_, Runs.pars (Code.lv (B := B)).1 ⟨n, s, hb.value⟩, .refl⟩

theorem plain_u32 : Plain (Ops.u32 v) := plain_ctor (by simp [plain_bits])

theorem to_nat_q [Code B] : ⟪"U32.to__nat" Q1 (mk B (Ops.u32 v))⟫ = mk B (Form.nat (v % 2 ^ 32)) := by
  have := steps_q (B := B) (Ops.u32_to_nat_steps (v := v)
    ⟨ops «theoryVersion.U32.to__nat», ops «theoryVersion.Word.to__nat», ops «theoryVersion.Nat.double»⟩) plain_nat
  rw [Ops.padV_eq] at this
  exact this

reds! zero := [("Zero", cl "Word.zero" [(Q1, ctor "Zero" [])]), ("Succ", cl "Word.zero" [(Q1, ctor "Succ" [Var 0])])]
reds! pad ["Word.zero"] := [("Zero", cl "Word.pad" [(Q1, ctor "Zero" []), (Q1, Var 0), (Q1, Var 1)]),
  ("Succ", cl "Word.pad" [(Q1, ctor "Succ" [Var 0]), (Q1, Var 1), (Q1, ctor "WCon" [Var 2, Var 3])])]
reds! byte_to ["Word.pad"] := [("all", cl "Byte.to__u32" [(Q1, Var 0)])]
reds! u32_eq ["Word.cmp"] := [("all", cl "U32.is__eq" [(Q1, ctor "U32" [Var 0]), (Q1, ctor "U32" [Var 1])])]

theorem zero_q [Code B] : ∀ {n : Nat}, ⟪"Word.zero" Q1 (mk B (Form.nat n))⟫ = mk B (bits n 0)
  | 0 => zero.Zero
  | n + 1 => by
    rw [bits_succ]
    refine (zero.Succ (mk B (Form.nat n))).trans ?_
    rw [zero_q]; rfl

theorem pad_q [Code B] : ∀ {n v : Nat}, ⟪"Word.pad" Q1 (mk B (Form.nat n)) Q1 (mk B (Form.nat m)) Q1 (mk B (bits n v))⟫ = mk B (bits (n + m) (v % 2 ^ n))
  | 0, v => by
    refine (pad.Zero (mk B (Form.nat m)) (mk B (bits 0 v))).trans ?_
    rw [zero_q, Nat.zero_add, Nat.pow_zero, Nat.mod_one]
  | n + 1, v => by
    rw [show n + 1 + m = n + m + 1 by omega, bits_succ, bits_succ]
    refine (pad.Succ (mk B (Form.nat n)) (mk B (Form.nat m)) (mk B (Form.bool (bitF v))) (mk B (bits n (v / 2)))).trans ?_
    rw [pad_q, show v % 2 ^ (n + 1) / 2 = v / 2 % 2 ^ n by rw [Nat.pow_succ', Nat.mod_mul]; omega,
      show bitF (v % 2 ^ (n + 1)) = bitF v by unfold bitF; rw [Nat.pow_succ', Nat.mod_mul]; congr 2; omega]
    rfl

theorem is_letter [Code B] {b : UInt8} (hv : v < 256) :
    ⟪"U32.is__eq" Q1 (⟪"Byte.to__u32" Q1 (mk B (byte b))⟫) Q1 (mk B (Ops.u32 v))⟫ = mk B (Form.bool (b == UInt8.ofNat v)) := by
  have h : ⟪"Byte.to__u32" Q1 (mk B (byte b))⟫ = mk B (Ops.u32 b.toNat) := by
    refine (byte_to.all (mk B (byte b))).trans ?_
    have := pad_q (B := B) (n := 8) (m := 24) (v := b.toNat)
    rw [Nat.mod_eq_of_lt b.toNat_lt] at this
    exact congrArg (fun x => qTup Q1 (mk B (Lab "U32")) (qTup Q1 x (mk B (Lab "()")))) this
  rw [h]
  obtain ⟨o, h, e⟩ := word_cmp_q (B := B) (n := 32) (v := b.toNat) (w := v)
  refine (u32_eq.all (mk B (bits 32 b.toNat)) (mk B (bits 32 v))).trans ?_
  refine (congrArg (qApp Q1 (mk B (Ref "Cmp.is__eq"))) h).trans (cmp_is_eq_q.trans ?_)
  congr 2
  have := b.toNat_lt
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, e, ← UInt8.toNat_inj, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]

end Sound
