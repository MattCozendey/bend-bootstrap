import Solver.Sound.SessionAt
import Interpreter.Ops.Nat
import Interpreter.Ops.Add

-- Session
-- =======
--
-- What a proof of Law.Session about the def m says, in a book that has the reader too: when a session of m got the
-- bytes of the book bk and then answers 1 for a def, that def is good in bk, and it is the first of its name.

open Quan Term

set_option maxRecDepth 100000

namespace Sound

open Supersolver (four askDefs sentAfter sentBook)

variable {B : Book}

-- Numbers
-- -------

theorem ops [Code B] (d : Def) (h : d ∈ theoryVersion := by simp [theoryVersion]) (e : d.v = v := by rfl) : Ops.Has B d.k v :=
  ⟨d, Code.has d h, e⟩

theorem steps_q [Code B] (s : Steps B n a b) (hb : Plain b) : mk B a = mk B b :=
  mk_eq.2 ⟨_, Runs.pars (Code.lv (B := B)).1 ⟨n, s, hb.value⟩, .refl⟩

theorem plain_u32 : Plain (Ops.u32 v) := plain_ctor (by simp [plain_bits])

theorem shr_defs [Code B] : Ops.ShrnDefs B where
  shrn := ops «theoryVersion.U32.shrn»
  shr := ⟨ops «theoryVersion.U32.shr», ops «theoryVersion.Word.shr», ops «theoryVersion.Word.shr.pad»⟩

theorem shrn_q [Code B] (hv : v < 2 ^ 32) : ⟪"U32.shrn" Q1 (mk B (Ops.u32 v)) Q1 (mk B (Form.nat m))⟫ = mk B (Ops.u32 (v / 2 ^ m)) := by
  have := steps_q (B := B) (Ops.u32_shrn_steps (m := m) (v := v) shr_defs) plain_u32
  rw [Ops.shrnV_eq hv, Nat.shiftRight_eq_div_pow] at this
  exact this

theorem from_nat_q [Code B] : ⟪"U32.from__nat" Q1 (mk B (Form.nat m))⟫ = mk B (Ops.u32 (m % 2 ^ 32)) := by
  have := steps_q (B := B) (Ops.u32_from_nat_steps (m := m)
    ⟨ops «theoryVersion.U32.from__nat», ops «theoryVersion.U32.lit0», ops «theoryVersion.U32.inc», ops «theoryVersion.Word.inc»⟩) plain_u32
  rw [Ops.u32_fnV] at this
  exact this

theorem to_nat_q [Code B] : ⟪"U32.to__nat" Q1 (mk B (Ops.u32 v))⟫ = mk B (Form.nat (v % 2 ^ 32)) := by
  have := steps_q (B := B) (Ops.u32_to_nat_steps (v := v)
    ⟨ops «theoryVersion.U32.to__nat», ops «theoryVersion.Word.to__nat», ops «theoryVersion.Nat.double»⟩) plain_nat
  rw [Ops.padV_eq] at this
  exact this

theorem adc_mod : Ops.adcV n a b false c = (a + b + c.toNat) % 2 ^ n := by
  induction n generalizing a b c with
  | zero => simp [Ops.adcV, Nat.mod_one]
  | succ n ih =>
    have h : (a + b + c.toNat) / 2 = a / 2 + b / 2 + (Ops.kB (a % 2 = 1) ((b % 2 = 1) ^^ false) c).toNat ∧
        (a + b + c.toNat) % 2 = if Ops.sB (a % 2 = 1) ((b % 2 = 1) ^^ false) c then 1 else 0 := by
      rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;> rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;> cases c <;>
        simp [Ops.sB, Ops.kB, ha, hb] <;> omega
    rw [Ops.adcV, ih, Nat.pow_succ', Nat.mod_mul, h.1, h.2]

theorem add_q [Code B] : ⟪"U32.add" Q1 (mk B (Ops.u32 v)) Q1 (mk B (Ops.u32 w))⟫ = mk B (Ops.u32 ((v + w) % 2 ^ 32)) := by
  have := steps_q (B := B) (Ops.u32_adc_steps (v := v) (w := w) (f := false) (ops «theoryVersion.U32.add») (ops «theoryVersion.Word.add»)
    ⟨ops «theoryVersion.Word.adc.group», ops «theoryVersion.Bool.full__add», ops «theoryVersion.Bool.xor», ops «theoryVersion.Bool.not»,
      ops «theoryVersion.Bool.and», ops «theoryVersion.Bool.or»⟩) plain_u32
  rw [adc_mod] at this
  exact this

-- Bytes
-- -----

reds! low := [("Zero", cl "Word.low" [(Q1, ctor "Zero" []), (Q1, Var 0), (Q1, Var 1)]),
  ("Succ", cl "Word.low" [(Q1, ctor "Succ" [Var 0]), (Q1, Var 1), (Q1, ctor "WCon" [Var 2, Var 3])])]
reds! zero := [("Zero", cl "Word.zero" [(Q1, ctor "Zero" [])]), ("Succ", cl "Word.zero" [(Q1, ctor "Succ" [Var 0])])]
reds! pad ["Word.zero"] := [("Zero", cl "Word.pad" [(Q1, ctor "Zero" []), (Q1, Var 0), (Q1, Var 1)]),
  ("Succ", cl "Word.pad" [(Q1, ctor "Succ" [Var 0]), (Q1, Var 1), (Q1, ctor "WCon" [Var 2, Var 3])])]
reds! byte_of ["Word.low"] := [("all", cl "Byte.from__u32" [(Q1, ctor "U32" [Var 0])])]
reds! byte_to ["Word.pad"] := [("all", cl "Byte.to__u32" [(Q1, Var 0)])]
reds! u32_eq ["Word.cmp"] := [("all", cl "U32.is__eq" [(Q1, ctor "U32" [Var 0]), (Q1, ctor "U32" [Var 1])])]
reds! lits := [("I", Ref "U32.lit73"), ("B", Ref "U32.lit66"), ("C", Ref "U32.lit67"), ("one", Ref "U32.lit49")]
reds! append := [("Nil", cl "List.append" [(Q0, Var 0), (Q0, Var 1), (Q1, ctor "Nil" []), (Q1, Var 2)]),
  ("Con", cl "List.append" [(Q0, Var 0), (Q0, Var 1), (Q1, ctor "Con" [Var 2, Var 3]), (Q1, Var 4)])]
reds! book_if ["List.append"] := (Forms.bool.map fun b => ("True_" ++ b.1, cl "Command.book.if" [(Q1, ctor "True" []), (Q1, ctor b.1 []), (Q1, Var 0), (Q1, Var 1)])) ++
  (Forms.bool.map fun b => ("False_" ++ b.1, cl "Command.book.if" [(Q1, ctor "False" []), (Q1, ctor b.1 []), (Q1, Var 0), (Q1, Var 1)]))
reds! command ["U32.is__eq", "Byte.to__u32", "Command.book.if", "U32.lit73", "U32.lit66"] :=
  [("Nil", cl "Command.book" [(Q1, ctor "Nil" []), (Q1, Var 0)]), ("Con", cl "Command.book" [(Q1, ctor "Con" [Var 0, Var 1]), (Q1, Var 2)])]
reds! commands ["Command.book"] :=
  [("Nil", cl "Commands.book" [(Q1, ctor "Nil" []), (Q1, Var 0)]), ("Con", cl "Commands.book" [(Q1, ctor "Con" [Var 0, Var 1]), (Q1, Var 2)])]
reds! bytes_at := [("Zero", cl "Bytes.at" [(Q1, ctor "Con" [Var 0, Var 1]), (Q1, ctor "Zero" [])]),
  ("Succ", cl "Bytes.at" [(Q1, ctor "Con" [Var 0, Var 1]), (Q1, ctor "Succ" [Var 2])])]
reds! ask ["Bytes.four", "Byte.from__u32", "U32.lit67"] := [("all", cl "Command.ask" [(Q1, Var 0), (Q1, Var 1)])]
reds! four' ["Byte.from__u32", "U32.shrn"] := [("all", cl "Bytes.four" [(Q2, Var 0), (Q1, Var 1)])]

theorem low_q [Code B] : ∀ {n v : Nat}, ⟪"Word.low" Q1 (mk B (Form.nat n)) Q1 (mk B (Form.nat m)) Q1 (mk B (bits (n + m) v))⟫ = mk B (bits n v)
  | 0, v => low.Zero _ _
  | n + 1, v => by
    rw [show n + 1 + m = n + m + 1 by omega, bits_succ, bits_succ]
    refine (low.Succ (mk B (Form.nat n)) (mk B (Form.nat m)) (mk B (Form.bool (bitF v))) (mk B (bits (n + m) (v / 2)))).trans ?_
    rw [low_q]; rfl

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

theorem byte_of_q [Code B] : ⟪"Byte.from__u32" Q1 (mk B (Ops.u32 v))⟫ = mk B (byte (UInt8.ofNat v)) := by
  refine (byte_of.all (mk B (bits 32 v))).trans ((low_q (m := 24) (n := 8)).trans ?_)
  rw [byte, UInt8.toNat_ofNat', Ops.bits_mod]

theorem lit_q [Code B] : mk B (Ref "U32.lit73") = mk B (Ops.u32 73) ∧ mk B (Ref "U32.lit66") = mk B (Ops.u32 66) ∧ mk B (Ref "U32.lit67") = mk B (Ops.u32 67) :=
  ⟨lits.I, lits.B, lits.C⟩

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

theorem append_q [Code B] {A : Qt B} : ∀ {a b : List UInt8},
    ⟪"List.append" Q0 (mk B (Lab "Q2")) Q0 A Q1 (mk B (bytes a)) Q1 (mk B (bytes b))⟫ = mk B (bytes (a ++ b))
  | [], b => append.Nil _ _ _
  | x :: a, b => by
    refine (append.Con (mk B (Lab "Q2")) A (mk B (byte x)) (mk B (bytes a)) (mk B (bytes b))).trans ?_
    rw [append_q]; rfl

theorem command_q [Code B] : ∀ {i bs : List UInt8}, ⟪"Command.book" Q1 (mk B (bytes i)) Q1 (mk B (bytes bs))⟫ = mk B (bytes (sentAfter bs i))
  | [], bs => command.Nil _
  | t :: i, bs => by
    refine (command.Con (mk B (byte t)) (mk B (bytes i)) (mk B (bytes bs))).trans ?_
    rw [lit_q.1, lit_q.2.1, is_letter (by omega), is_letter (by omega)]
    by_cases h1 : t = 73
    · subst h1; exact book_if.True_False _ _
    · by_cases h2 : t = 66
      · subst h2; exact (book_if.False_True (mk B (bytes i)) (mk B (bytes bs))).trans append_q
      · rw [show (t == UInt8.ofNat 73) = false from beq_false_of_ne h1, show (t == UInt8.ofNat 66) = false from beq_false_of_ne h2]
        refine (book_if.False_False (mk B (bytes i)) (mk B (bytes bs))).trans ?_
        rw [show sentAfter bs (t :: i) = bs by unfold sentAfter; split <;> simp_all]

theorem commands_q [Code B] : ∀ {cs : List (List UInt8)} {bs : List UInt8},
    ⟪"Commands.book" Q1 (mk B (Form.texts cs)) Q1 (mk B (bytes bs))⟫ = mk B (bytes (cs.foldl sentAfter bs))
  | [], bs => commands.Nil _
  | c :: cs, bs => by
    refine (commands.Con (mk B (bytes c)) (mk B (Form.texts cs)) (mk B (bytes bs))).trans ?_
    rw [command_q, commands_q]; rfl

theorem four_q [Code B] (hv : v < 2 ^ 32) : ⟪"Bytes.four" Q2 (mk B (Ops.u32 v)) Q1 (mk B (bytes bs))⟫ = mk B (bytes (four v ++ bs)) := by
  refine (four'.all (mk B (Ops.u32 v)) (mk B (bytes bs))).trans ?_
  have s m := shrn_q (B := B) (v := v) (m := m) hv
  have h m := (congrArg (qApp Q1 (mk B (Ref "Byte.from__u32"))) (s m)).trans byte_of_q
  have c {x y} {a b : Qt B} (h1 : x = a) (h2 : y = b) : qTup Q1 (mk B (Lab "Con")) (qTup Q1 x (qTup Q1 y (mk B (Lab "()")))) =
    qTup Q1 (mk B (Lab "Con")) (qTup Q1 a (qTup Q1 b (mk B (Lab "()")))) := by rw [h1, h2]
  exact c (h 24) (c (h 16) (c (h 8) (c byte_of_q rfl)))

theorem ask_q [Code B] (hs : s < 2 ^ 32) (hc : c < 2 ^ 32) : ⟪"Command.ask" Q1 (mk B (Ops.u32 s)) Q1 (mk B (Ops.u32 c))⟫ = mk B (bytes (askDefs s c)) := by
  refine (ask.all (mk B (Ops.u32 s)) (mk B (Ops.u32 c))).trans ?_
  have h1 := four_q (B := B) (bs := []) hc
  have h2 := four_q (B := B) (bs := four c ++ []) hs
  rw [← h1] at h2
  rw [List.append_nil] at h2
  rw [lit_q.2.2, byte_of_q]
  exact congrArg (fun x => qTup Q1 (mk B (Lab "Con")) (qTup Q1 (mk B (byte 67)) (qTup Q1 x (mk B (Lab "()"))))) h2

theorem at_q [Code B] : ∀ {r : List UInt8} {j : Nat}, r[j]? = some b → ⟪"Bytes.at" Q1 (mk B (bytes r)) Q1 (mk B (Form.nat j))⟫ = mk B (Form.some (byte b))
  | x :: r, 0, h => by
    simp only [List.length_cons, Nat.zero_lt_succ, List.getElem?_eq_getElem, List.getElem_cons_zero, Option.some.injEq] at h
    subst h; exact bytes_at.Zero (mk B (byte x)) (mk B (bytes r))
  | x :: r, j + 1, h => by
    exact (bytes_at.Succ (mk B (byte x)) (mk B (bytes r)) (mk B (Form.nat j))).trans (at_q (by simpa using h))

-- The law
-- -------

theorem four_mod : four (v % 2 ^ 32) = four v := by
  have h m k (hk : 2 ^ 32 = 2 ^ m * (256 * k)) : UInt8.ofNat (v % 2 ^ 32 / 2 ^ m) = UInt8.ofNat (v / 2 ^ m) := by
    rw [← UInt8.toNat_inj, UInt8.toNat_ofNat', UInt8.toNat_ofNat', hk, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]
  have h0 := h 0 (2 ^ 24) rfl
  rw [Nat.pow_zero, Nat.div_one, Nat.div_one] at h0
  simp only [four, h 24 1 rfl, h 16 (2 ^ 8) rfl, h 8 (2 ^ 16) rfl, h0]

theorem session_good [Code B] {start count j : Nat} (hr : Contains B reader) (hk : Book.get B l = some d) (hT : d.T = sessionT m)
    (hN : _root_.Has B N (Ref "Nat")) (hs : sentBook before = write bk)
    (hp : Pars B (replyOf before (bytes (askDefs start count)) (beginOf m N)) (bytes r)) (hj : r[12 + j]? = some 49) :
    ∃ d, bk.defs[(start + j) % 2 ^ 32]? = some d ∧ DefGood bk.defs ((start + j) % 2 ^ 32) d ∧
      Book.index (Book.of bk.defs) d.k = some ((start + j) % 2 ^ 32) := by
  have lt v : v % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have ha : mk B (askT (start % 2 ^ 32) (count % 2 ^ 32)) = mk B (bytes (askDefs start count)) := by
    refine (ask_q (lt _) (lt _)).trans ?_
    rw [askDefs, four_mod, four_mod]; rfl
  obtain ⟨v, h⟩ := session_at (ds := bk.defs) (cs := before) (s := start % 2 ^ 32) (c := count % 2 ^ 32) (j := j) hk hT hN
    (by
      have h := commands_q (B := B) (cs := before) (bs := [])
      rw [show before.foldl sentAfter [] = write bk from hs] at h
      exact (congrArg (qApp Q1 (mk B (Ref "Book.read"))) h).trans (mk_eq.2 ⟨_, (read_write hr).pars (Code.lv (B := B)).1, .refl⟩))
    (by
      have hr : mk B (replyOf before (askT (start % 2 ^ 32) (count % 2 ^ 32)) (beginOf m N)) = mk B (bytes r) :=
        (congrArg (fun x => qApp Q1 (qApp Q1 (mk B (App Q1 (Ref "Session.reply") (Form.texts before))) x) (mk B (beginOf m N))) ha).trans
          (mk_eq.2 ⟨_, hp, .refl⟩)
      have h2 := at_q (B := B) hj
      rw [← nat_add_q, ← hr] at h2
      exact h2)
  have hi : mk B (App Q1 (Ref "U32.to__nat") (App Q1 (App Q1 (Ref "U32.add") (Ops.u32 (start % 2 ^ 32))) (App Q1 (Ref "U32.from__nat") (Form.nat j)))) =
      mk B (Form.nat ((start + j) % 2 ^ 32)) := by
    have h := to_nat_q (B := B) (v := (start % 2 ^ 32 + j % 2 ^ 32) % 2 ^ 32)
    rw [← add_q, ← from_nat_q (m := j), Nat.mod_mod, ← Nat.add_mod] at h
    exact h
  have h := h.to (congrArg (qApp Q0 (mk B (App Q0 (Ref "Good") (Form.defs bk.defs)))) hi)
  obtain ⟨nm, _, hn⟩ := name_all (defsNames bk.defs)
  rw [← defsF_utf nm hn] at h
  exact good_of nm h

end Sound
