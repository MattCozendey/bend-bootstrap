import Solver.Whole.Cmds
import Solver.Whole.Join

-- Reply
-- =====
--
-- A reply that Finds of Whole.lean describes, read by Reply.read of reply.bend: when the reader reads it at all, its rows
-- have the found, with these bodies. What the reader makes of the hints stays closed here: it is some value of its type.

open Quan Term

set_option maxRecDepth 100000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Sound

open Supersolver

abbrev Head := UInt8 × UInt8 × Nat

-- Reductions
-- ----------

private def r3 (k : String) (xs : List Term) : Term := cl ("reply_3a_" ++ k) (xs.map (Q1, ·))
private def keep : List String := ["reply_3a_Reply.left", "reply_3a_Was.of", "reply_3a_Flag.read", "Num.next", "reply_3a_Table.read", "reply_3a_Reply.table",
  "reply_3a_Reply.book", "Book.read", "reply_3a_Rows.read", "reply_3a_Reply.of", "Byte.to__u32", "U32.is__zero", "reply_3a_Table.next", "reply_3a_Num.x",
  "Byte.num", "reply_3a_Taken.then", "reply_3a_Head.take", "U32.to__nat", "reply_3a_Verdict.read", "reply_3a_Taken.of", "reply_3a_Hints.read", "reply_3a_Worlds.read"]
private def but (k : String) : List String := keep.filter (· != k)
private def succs : Nat → Term → Term
  | 0, t => t
  | n + 1, t => ctor "Succ" [succs n t]
private def zeros : List Term → Term → Term := fun xs t => xs.foldr (fun x t => ctor "Con" [x, t]) t

wreds! byte_num (but "Byte.num") := [("all", cl "Byte.num" [(Q2, Var 0)])]
wreds! u32_zero ["U32.is__eq", "U32.lit0"] := [("all", cl "U32.is__zero" [(Q1, Var 0)])]
wreds! lit0 := [("o", Ref "U32.lit0")]
wreds! num_x := [("Num", r3 "Num.x" [ctor "Num" [Var 0, Var 1]])]
wreds! reply_read (but "reply_3a_Reply.read") := [("Con", r3 "Reply.read" [Var 0, ctor "Con" [Var 1, Var 2]])]
wreds! reply_left (but "reply_3a_Reply.left") := [("Num", cl "reply_3a_Reply.left" [(Q2, Var 0), (Q1, Var 1), (Q1, ctor "Num" [Var 2, Var 3])])]
wreds! reply_table (but "reply_3a_Reply.table") := [("Table", cl "reply_3a_Reply.table" [(Q2, Var 0), (Q1, Var 1), (Q1, Var 2), (Q1, ctor "reply_3a_Table" [Var 3, Var 4])])]
wreds! reply_book (but "reply_3a_Reply.book") := [("Some", cl "reply_3a_Reply.book" [(Q2, Var 0), (Q1, Var 1), (Q1, Var 2), (Q1, Var 3), (Q1, ctor "Some" [Var 4])])]
wreds! reply_of := [("Some", r3 "Reply.of" [ctor "Some" [Var 0], Var 1, ctor "Some" [Var 2]]), ("None", r3 "Reply.of" [ctor "None" [], Var 1, Var 2]),
  ("rows", r3 "Reply.of" [ctor "Some" [Var 0], Var 1, ctor "None" []])]
wreds! table_read (but "reply_3a_Table.read") := [("row", r3 "Table.read" [zeros [Var 0, Var 1, Var 2, Var 3, Var 4, Var 5] (Var 6), Var 7])]
wreds! table_next (but "reply_3a_Table.next") := each Forms.bool fun b => r3 "Table.next" [b, Var 10, Var 11, Var 12]
wreds! rows_read (but "reply_3a_Rows.read") := [("Nil", cl "reply_3a_Rows.read" [(Q2, Var 0), (Q1, ctor "Nil" []), (Q1, ctor "Nil" []), (Q1, Var 1)]),
  ("more", cl "reply_3a_Rows.read" [(Q2, Var 0), (Q1, ctor "Nil" []), (Q1, ctor "Con" [Var 1, Var 2]), (Q1, Var 3)]),
  ("Con", cl "reply_3a_Rows.read" [(Q2, Var 0), (Q1, ctor "Con" [ctor "reply_3a_Head" [Var 1, Var 2, Var 3], Var 4]), (Q1, Var 5), (Q1, Var 6)])]
wreds! taken_then (but "reply_3a_Taken.then") := [("None", r3 "Taken.then" [ctor "None" [], Var 0, Var 1]),
  ("Some", r3 "Taken.then" [ctor "Some" [ctor "reply_3a_Taken" [Var 0, Var 1]], Var 2, Var 3])]
private def def' : Term := ctor "Con" [ctor "Def" [Var 1, Var 2, Var 3, Var 4], Var 7]
wreds! take (but "reply_3a_Head.take") := [("0", r3 "Head.take" [Var 0, succs 0 (ctor "Zero" []), Var 5, Var 6, Var 7]),
  ("1", r3 "Head.take" [Var 0, succs 1 (ctor "Zero" []), Var 5, Var 6, Var 7]),
  ("2", r3 "Head.take" [Var 0, succs 2 (ctor "Zero" []), Var 5, Var 6, def']), ("2n", r3 "Head.take" [Var 0, succs 2 (ctor "Zero" []), Var 5, Var 6, ctor "Nil" []]),
  ("3n", r3 "Head.take" [Var 0, succs 3 (ctor "Zero" []), Var 5, Var 6, ctor "Nil" []]),
  ("3m", r3 "Head.take" [Var 0, succs 3 (ctor "Zero" []), Var 5, Var 6, ctor "Con" [ctor "Def" [ctor "Nil" [], Var 2, Var 3, Var 4], Var 7]]),
  ("4", r3 "Head.take" [Var 0, succs 4 (Var 1), Var 5, Var 6, Var 7])]
private def def3 (T : Term) : Term := ctor "Con" [ctor "Def" [ctor "Con" [Var 11, Var 12], T, Var 14, Var 15], Var 18]
wreds! take3 (but "reply_3a_Head.take") := each Forms.term fun t => r3 "Head.take" [Var 10, succs 3 (ctor "Zero" []), Var 16, Var 17, def3 t]
wreds! take3a (but "reply_3a_Head.take") := each Forms.term fun t => r3 "Head.take" [Var 10, succs 3 (ctor "Zero" []), Var 16, Var 17, def3 (ctor "Term.Ann" [t, Var 13])]
wreds! taken_of := [("Some", r3 "Taken.of" [Var 0, ctor "Some" [Var 1], ctor "Some" [Var 2], ctor "Some" [Var 3], Var 4]),
  ("v", r3 "Taken.of" [Var 0, ctor "None" [], Var 1, Var 2, Var 3]), ("w", r3 "Taken.of" [Var 0, ctor "Some" [Var 1], ctor "None" [], Var 2, Var 3]),
  ("h", r3 "Taken.of" [Var 0, ctor "Some" [Var 1], ctor "Some" [Var 2], ctor "None" [], Var 3])]
wreds! verdict := [("found", r3 "Verdict.read" [byte 49])]
wreds! worlds ["reply_3a_Items.put"] := [("all", r3 "Worlds.read" [Var 0]), ("Efq", r3 "Items.read.qvv_2" [ctor "Term.Efq" [], Var 0]),
  ("Min", r3 "Items.read.qvv_2" [ctor "Term.Min" [Var 0, Var 1], Var 2])]
wreds! world ["reply_3a_Items.put"] := [("Efq", r3 "Items.read.qvv_1" [ctor "Term.Efq" [], Var 0]), ("Min", r3 "Items.read.qvv_1" [ctor "Term.Min" [Var 0, Var 1], Var 2])]
wreds! items_put := [("Some", cl "reply_3a_Items.put" [(Q0, Var 0), (Q1, ctor "Some" [Var 1]), (Q1, ctor "Some" [Var 2])])]
wvals maybeV := cl "Maybe" [(Q0, Var 0), (Q0, Var 1)]

variable {B : Book} [Whole B]

-- Numbers
-- -------

theorem wops (d : Def) (h : d ∈ wholeVersion := by simp [wholeVersion]) (e : d.v = v := by rfl) : Ops.Has B d.k v := ⟨d, Whole.whole d h, e⟩

theorem shln_q (hv : v < 2 ^ 32) : ⟪"U32.shln" Q1 (mk B (Ops.u32 v)) Q1 (mk B (Form.nat m))⟫ = mk B (Ops.u32 (v * 2 ^ m % 2 ^ 32)) := by
  have := steps_q (B := B) (Ops.u32_shln_steps (m := m) (v := v)
    ⟨wops «wholeVersion.U32.shln», wops «wholeVersion.U32.shl», wops «wholeVersion.Word.shl», wops «wholeVersion.Word.shl.put»⟩) plain_u32
  rw [Ops.shlnV_eq hv] at this
  exact this

theorem u32_or_q : ⟪"U32.or" Q1 (mk B (Ops.u32 v)) Q1 (mk B (Ops.u32 w))⟫ = mk B (Ops.u32 ((v ||| w) % 2 ^ 32)) := by
  have := steps_q (B := B) (Ops.u32_or_steps (v := v) (w := w) ⟨wops «wholeVersion.U32.or», wops «wholeVersion.Word.or», wops «wholeVersion.Bool.or»⟩) plain_u32
  rw [Ops.orV_eq] at this
  exact this

theorem to_u32_q {b : UInt8} : ⟪"Byte.to__u32" Q1 (mk B (byte b))⟫ = mk B (Ops.u32 b.toNat) := by
  refine (byte_to.all (mk B (byte b))).trans ?_
  have := pad_q (B := B) (n := 8) (m := 24) (v := b.toNat)
  rw [Nat.mod_eq_of_lt b.toNat_lt] at this
  exact congrArg (fun x => qTup Q1 (mk B (Lab "U32")) (qTup Q1 x (mk B (Lab "()")))) this

theorem four_or {a b c d : Nat} (ha : a < 2 ^ 8) (hb : b < 2 ^ 8) (hc : c < 2 ^ 8) (hd : d < 2 ^ 8) :
    ((((a * 2 ^ 24 % 2 ^ 32) ||| (b * 2 ^ 16 % 2 ^ 32)) % 2 ^ 32) ||| (((c * 2 ^ 8 % 2 ^ 32) ||| d) % 2 ^ 32)) % 2 ^ 32 = a * 2 ^ 24 + b * 2 ^ 16 + c * 2 ^ 8 + d := by
  have h1 : 2 ^ 24 * a + 2 ^ 16 * b = 2 ^ 24 * a ||| 2 ^ 16 * b := Nat.two_pow_add_eq_or_of_lt (i := 24) (by omega) a
  have h2 : 2 ^ 8 * c + d = 2 ^ 8 * c ||| d := Nat.two_pow_add_eq_or_of_lt (i := 8) hd c
  have h3 : 2 ^ 16 * (2 ^ 8 * a + b) + (2 ^ 8 * c + d) = 2 ^ 16 * (2 ^ 8 * a + b) ||| (2 ^ 8 * c + d) := Nat.two_pow_add_eq_or_of_lt (i := 16) (by omega) _
  rw [show a * 2 ^ 24 % 2 ^ 32 = 2 ^ 24 * a by omega, show b * 2 ^ 16 % 2 ^ 32 = 2 ^ 16 * b by omega, show c * 2 ^ 8 % 2 ^ 32 = 2 ^ 8 * c by omega, ← h1, ← h2,
    show (2 ^ 24 * a + 2 ^ 16 * b) % 2 ^ 32 = 2 ^ 16 * (2 ^ 8 * a + b) by omega, show (2 ^ 8 * c + d) % 2 ^ 32 = 2 ^ 8 * c + d by omega, ← h3]
  omega

theorem four_nat (h : p < 2 ^ 32) :
    (((((UInt8.ofNat (p / 2 ^ 24)).toNat * 2 ^ 24 % 2 ^ 32) ||| ((UInt8.ofNat (p / 2 ^ 16)).toNat * 2 ^ 16 % 2 ^ 32)) % 2 ^ 32) |||
      ((((UInt8.ofNat (p / 2 ^ 8)).toNat * 2 ^ 8 % 2 ^ 32) ||| (UInt8.ofNat p).toNat) % 2 ^ 32)) % 2 ^ 32 = p := by
  rw [four_or (UInt8.toNat_lt _) (UInt8.toNat_lt _) (UInt8.toNat_lt _) (UInt8.toNat_lt _)]
  simp only [UInt8.toNat_ofNat']; omega

theorem num_q {rest : List UInt8} (h : p < 2 ^ 32) : ⟪"Num.next" Q1 (mk B (bytes (four p ++ rest)))⟫ = qCtor "Num" [mk B (Ops.u32 p), mk B (bytes rest)] := by
  have lt (b : UInt8) : b.toNat < 2 ^ 32 := Nat.lt_trans b.toNat_lt (by decide)
  refine (num_next.four (mk B (byte (UInt8.ofNat (p / 2 ^ 24)))) (mk B (byte (UInt8.ofNat (p / 2 ^ 16)))) (mk B (byte (UInt8.ofNat (p / 2 ^ 8))))
    (mk B (byte (UInt8.ofNat p))) (mk B (bytes rest))).trans ?_
  rw [to_u32_q, to_u32_q, to_u32_q, to_u32_q]
  have s24 := shln_q (B := B) (m := 24) (lt (UInt8.ofNat (p / 2 ^ 24)))
  have s16 := shln_q (B := B) (m := 16) (lt (UInt8.ofNat (p / 2 ^ 16)))
  have s8 := shln_q (B := B) (m := 8) (lt (UInt8.ofNat (p / 2 ^ 8)))
  have o1 := (congr (congrArg (fun x y => ⟪"U32.or" Q1 x Q1 y⟫) s24) s16).trans u32_or_q
  have o2 := (congrArg (fun x => ⟪"U32.or" Q1 x Q1 (mk B (Ops.u32 (UInt8.ofNat p).toNat))⟫) s8).trans u32_or_q
  have o := (congr (congrArg (fun x y => ⟪"U32.or" Q1 x Q1 y⟫) o1) o2).trans u32_or_q
  rw [four_nat h] at o
  exact congrArg (fun x => qCtor "Num" [x, mk B (bytes rest)]) o

theorem byte_num_q {b : UInt8} : ⟪"Byte.num" Q2 (mk B (byte b))⟫ = mk B (Form.nat b.toNat) := by
  refine (byte_num.all _).trans ?_
  rw [to_u32_q, to_nat_q, Nat.mod_eq_of_lt (Nat.lt_trans b.toNat_lt (by decide))]

theorem is_zero_q {b : UInt8} : ⟪"U32.is__zero" Q1 (⟪"Byte.to__u32" Q1 (mk B (byte b))⟫)⟫ = mk B (Form.bool (b == 0)) :=
  (u32_zero.all _).trans (letter_q (v := 0) (B := B) (c := b) (t := Ref "U32.lit0") (lit0.o (B := B)) (by omega))

-- Classes
-- -------

theorem rep (x : Qt B) : ∃ t, mk B t = x := ⟨_, mk_out x⟩

theorem qTup_inj {a b c d : Qt B} (h : qTup Q1 a b = qTup Q1 c d) : a = c ∧ b = d := by
  obtain ⟨a, rfl⟩ := rep a; obtain ⟨b, rfl⟩ := rep b; obtain ⟨c, rfl⟩ := rep c; obtain ⟨d, rfl⟩ := rep d
  obtain ⟨u, h1, h2⟩ := mk_eq.1 (show mk B (Tup Q1 a b) = mk B (Tup Q1 c d) from h)
  obtain ⟨_, _, rfl, p1, p2⟩ := pars_tup' h1
  obtain ⟨_, _, e, q1, q2⟩ := pars_tup' h2
  injection e with _ e1 e2; subst e1 e2
  exact ⟨mk_eq.2 ⟨_, p1, q1⟩, mk_eq.2 ⟨_, p2, q2⟩⟩

theorem none_some {x : Qt B} (h : qCtor "None" [] = qCtor "Some" [x]) : False := by
  have := plain_eq .lab .lab (qTup_inj h).1; injection this with h; exact absurd h (by decide)
theorem nil_con {x y : Qt B} (h : qCtor "Nil" [] = qCtor "Con" [x, y]) : False := by
  have := plain_eq .lab .lab (qTup_inj h).1; injection this with h; exact absurd h (by decide)

def conQ (xs : List (Qt B)) (t : Qt B) : Qt B := xs.foldr (fun x t => qCtor "Con" [x, t]) t

def MaybeQ (x : Qt B) : Prop := x = qCtor "None" [] ∨ ∃ a, x = qCtor "Some" [a]

theorem maybe_of {q : String} (h : _root_.Has B t (maybeT q A)) : MaybeQ (mk B t) := by
  obtain ⟨v, hv, e⟩ := val_mk h
  have hv := (maybeV.iff (l := [mk B (Lab q), mk B A])).1 hv
  simp only [maybeV.arms, arms_cons, arms_nil, fields_val, fields_end, or_false] at hv
  rcases hv with ⟨_, rfl, rfl⟩ | ⟨_, rfl, a, _, rfl, _, rfl⟩
  · exact .inl e
  · exact .inr ⟨mk B a, e⟩

-- The table
-- ---------

def numQ (B : Book) (p : Nat) : Qt B := ⟪"reply_3a_Num.x" Q1 (⟪"Num.next" Q1 (mk B (bytes (four p)))⟫)⟫
def headQ (B : Book) (x : Head) : Qt B := qCtor "reply_3a_Head" [mk B (byte x.1), mk B (byte x.2.1), numQ B x.2.2]
def tableQ (bs : List UInt8) (hs : Qt B) : Qt B := ⟪"reply_3a_Table.read" Q1 (mk B (bytes bs)) Q1 hs⟫

theorem numQ_eq (h : p < 2 ^ 32) : numQ B p = mk B (Ops.u32 p) := by
  have := num_q (B := B) (rest := []) h
  rw [List.append_nil] at this
  unfold numQ; rw [this]; exact num_x.Num _ _

theorem table_q {rest : List UInt8} : ∀ {rows : List Head}, (∀ x ∈ rows, x.1 ≠ 0) → ∀ {hs : Qt B},
    tableQ (rows.flatMap rowBytes ++ (List.replicate 6 0 ++ rest)) hs = qCtor "reply_3a_Table" [conQ (rows.reverse.map (headQ B)) hs, mk B (bytes rest)]
  | [], _, hs => by
    let z := mk B (byte 0)
    refine (table_read.row z z z z z z (mk B (bytes rest)) hs).trans ?_
    rw [is_zero_q]
    exact table_next.True _ _ _
  | x :: rows, h, hs => by
    have e : (x :: rows).flatMap rowBytes ++ (List.replicate 6 0 ++ rest) =
        x.1 :: x.2.1 :: (four x.2.2 ++ (rows.flatMap rowBytes ++ (List.replicate 6 0 ++ rest))) := by simp [rowBytes]
    refine (congrArg (tableQ · hs) e).trans ?_
    refine (table_read.row (mk B (byte x.1)) (mk B (byte x.2.1)) (mk B (byte (UInt8.ofNat (x.2.2 / 2 ^ 24)))) (mk B (byte (UInt8.ofNat (x.2.2 / 2 ^ 16))))
      (mk B (byte (UInt8.ofNat (x.2.2 / 2 ^ 8)))) (mk B (byte (UInt8.ofNat x.2.2))) (mk B (bytes (rows.flatMap rowBytes ++ (List.replicate 6 0 ++ rest)))) hs).trans ?_
    rw [is_zero_q, beq_false_of_ne (h x (.head _))]
    refine (table_next.False _ _ _).trans ?_
    rw [den_beta]
    refine (table_q (rows := rows) (fun y hy => h y (.tail _ hy)) (hs := qCtor "Con" [headQ B x, hs])).trans ?_
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, conQ, List.foldr_append, List.foldr_cons, List.foldr_nil]

-- One row
-- -------

-- how many defs the row takes
def takes' (x : Head) : Nat := if 2 ≤ x.2.1 then 1 else 0

def takenQ (r ds : Qt B) : Qt B := qCtor "Some" [qCtor "reply_3a_Taken" [r, ds]]
def rowQ (at' v ws hs : Qt B) : Qt B := qCtor "Row" [at', v, ws, hs]

theorem taken_of_q {at' v ws hs ds : Qt B} (h1 : MaybeQ v) (h2 : MaybeQ ws) (h3 : MaybeQ hs) :
    ⟪"reply_3a_Taken.of" Q1 at' Q1 v Q1 ws Q1 hs Q1 ds⟫ = qCtor "None" [] ∨
      ∃ v' ws' hs', v = qCtor "Some" [v'] ∧ ws = qCtor "Some" [ws'] ∧ ⟪"reply_3a_Taken.of" Q1 at' Q1 v Q1 ws Q1 hs Q1 ds⟫ = takenQ (rowQ at' v' ws' hs') ds := by
  rcases h1 with rfl | ⟨a, rfl⟩
  · exact .inl (taken_of.v _ _ _ _)
  rcases h2 with rfl | ⟨b, rfl⟩
  · exact .inl (taken_of.w _ _ _ _)
  rcases h3 with rfl | ⟨c, rfl⟩
  · exact .inl (taken_of.h _ _ _ _)
  · exact .inr ⟨a, b, c, rfl, rfl, taken_of.Some _ _ _ _ _⟩

variable (nm : Naming) {W : Term} (hW : Val W (mk B (Ref "reply_3a_Was")))

def takeQ (was : Qt B) (k : Nat) (at' v ds : Qt B) : Qt B := ⟪"reply_3a_Head.take" Q1 was Q1 (mk B (Form.nat k)) Q1 at' Q1 v Q1 ds⟫
def natQ (x : Qt B) : Qt B := ⟪"U32.to__nat" Q1 x⟫
def verdictQ (x : Qt B) : Qt B := ⟪"reply_3a_Verdict.read" Q1 x⟫
def worldsQ (x : Qt B) : Qt B := ⟪"reply_3a_Worlds.read" Q1 x⟫

theorem verdict_maybe (b : UInt8) : MaybeQ (verdictQ (mk B (byte b))) := maybe_of (has_app (whole_ref «wholeVersion.reply_3a_Verdict.read») (val_byte8 b).has)
theorem worlds_maybe (t : Term) : MaybeQ (worldsQ (mk B (termF nm t))) :=
  maybe_of (has_app (whole_ref «wholeVersion.reply_3a_Worlds.read») ((val_term (l := []) nm).2 ⟨t, rfl⟩).has)
include hW in
theorem hints_maybe (t : Term) : MaybeQ (⟪"reply_3a_Hints.read" Q1 (mk B W) Q1 (mk B (termF nm t))⟫) :=
  maybe_of (has_app (has_app (whole_ref «wholeVersion.reply_3a_Hints.read») hW.has) ((val_term (l := []) nm).2 ⟨t, rfl⟩).has)

-- a row of kind 1 or 2 gives its position, its verdict and its worlds
theorem take_one {at' ds : Qt B} {v : UInt8} : takeQ (mk B W) 1 at' (mk B (byte v)) ds = qCtor "None" [] ∨
    ∃ v' hs, verdictQ (mk B (byte v)) = qCtor "Some" [v'] ∧
      takeQ (mk B W) 1 at' (mk B (byte v)) ds = takenQ (rowQ (natQ at') v' (qCtor "Con" [qCtor "Nil" [], qCtor "Nil" []]) hs) ds := by
  have e : takeQ (mk B W) 1 at' (mk B (byte v)) ds = _ := take.«1» (mk B W) at' (mk B (byte v)) ds
  rcases taken_of_q (at' := natQ at') (ds := ds) (verdict_maybe (B := B) v) (.inr ⟨_, rfl⟩) (.inr ⟨_, rfl⟩) with h | ⟨v', ws, hs, h1, h2, h3⟩
  · exact .inl (e.trans h)
  · have := (qTup_inj (qTup_inj h2).2).1
    subst this
    exact .inr ⟨v', hs, h1, e.trans h3⟩

include hW in
theorem take_two {at' : Qt B} {v : UInt8} {d : Def} {ds : List Def} : takeQ (mk B W) 2 at' (mk B (byte v)) (mk B (defsF nm (d :: ds))) = qCtor "None" [] ∨
    ∃ v' ws hs, verdictQ (mk B (byte v)) = qCtor "Some" [v'] ∧ worldsQ (mk B (termF nm d.T)) = qCtor "Some" [ws] ∧
      takeQ (mk B W) 2 at' (mk B (byte v)) (mk B (defsF nm (d :: ds))) = takenQ (rowQ (natQ at') v' ws hs) (mk B (defsF nm ds)) := by
  have e : takeQ (mk B W) 2 at' (mk B (byte v)) (mk B (defsF nm (d :: ds))) = _ :=
    take.«2» (mk B W) (mk B (nameF nm d.k)) (mk B (termF nm d.T)) (mk B (termF nm d.v)) (mk B (Form.bool d.o)) at' (mk B (byte v)) (mk B (defsF nm ds))
  rcases taken_of_q (at' := natQ at') (ds := mk B (defsF nm ds)) (verdict_maybe (B := B) v) (worlds_maybe nm d.T) (hints_maybe nm hW d.v) with h | ⟨v', ws, hs, h1, h2, h3⟩
  · exact .inl (e.trans h)
  · exact .inr ⟨v', ws, hs, h1, h2, e.trans h3⟩

-- a row of any kind is not read, or it takes its defs
include hW in
theorem take_any {k v : UInt8} {at' : Qt B} : ∀ {ds : List Def}, takeQ (mk B W) k.toNat at' (mk B (byte v)) (mk B (defsF nm ds)) = qCtor "None" [] ∨
    ∃ r ds', ds.length = ds'.length + takes' (v, k, 0) ∧ ds' = ds.drop (takes' (v, k, 0)) ∧
      takeQ (mk B W) k.toNat at' (mk B (byte v)) (mk B (defsF nm ds)) = takenQ r (mk B (defsF nm ds')) := by
  intro ds
  generalize hvb : mk B (byte v) = vb
  have hk : takes' (v, k, 0) = if 2 ≤ k.toNat then 1 else 0 := by simp only [takes', UInt8.le_iff_toNat_le]; rfl
  rw [hk]
  generalize k.toNat = n
  obtain rfl | rfl | rfl | rfl | ⟨n, rfl⟩ : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ ∃ m, n = m + 4 := by
    rcases n with _ | _ | _ | _ | n <;> simp
  · -- 0
    have e : takeQ (mk B W) 0 at' vb (mk B (defsF nm ds)) = _ := take.«0» (mk B W) at' vb (mk B (defsF nm ds))
    subst hvb
    rcases taken_of_q (at' := natQ at') (ds := mk B (defsF nm ds)) (verdict_maybe (B := B) v) (.inr ⟨_, rfl⟩) (.inr ⟨_, rfl⟩) with h | ⟨_, _, _, _, _, h⟩
    · exact .inl (e.trans h)
    · exact .inr ⟨_, ds, by simp, by simp, e.trans h⟩
  · -- 1
    subst hvb
    rcases take_one (W := W) (at' := at') (v := v) (ds := mk B (defsF nm ds)) with h | ⟨_, _, _, h⟩
    · exact .inl h
    · exact .inr ⟨_, ds, by simp, by simp, h⟩
  · -- 2
    rcases ds with _ | ⟨d, ds⟩
    · exact .inl (take.«2n» (mk B W) at' vb)
    · subst hvb
      rcases take_two nm hW (at' := at') (v := v) (d := d) (ds := ds) with h | ⟨_, _, _, _, _, h⟩
      · exact .inl h
      · exact .inr ⟨_, ds, by simp, by simp, h⟩
  · -- 3
    generalize hw : mk B W = was
    rcases ds with _ | ⟨⟨j, T, v, o⟩, ds⟩
    · exact .inl (take.«3n» was at' vb)
    · cases hj : nm.to j with
      | nil =>
        refine .inl ?_
        have e : mk B (defsF nm (⟨j, T, v, o⟩ :: ds)) = qCtor "Con" [qCtor "Def" [qCtor "Nil" [], mk B (termF nm T), mk B (termF nm v), mk B (Form.bool o)], mk B (defsF nm ds)] := by
          show mk B (ctor "Con" [ctor "Def" [nameF nm j, _, _, _], _]) = _
          rw [nameF, hj]; rfl
        rw [e]; exact take.«3m» was _ _ _ at' vb _
      | cons c cs =>
        have e : mk B (defsF nm (⟨j, T, v, o⟩ :: ds)) =
            qCtor "Con" [qCtor "Def" [qCtor "Con" [mk B (byte c), mk B (bytes cs)], mk B (termF nm T), mk B (termF nm v), mk B (Form.bool o)], mk B (defsF nm ds)] := by
          show mk B (ctor "Con" [ctor "Def" [nameF nm j, _, _, _], _]) = _
          rw [nameF, hj]; rfl
        rw [e]
        cases T
        case Var i => exact .inl (take3.«Term.Var» (mk B (Form.nat i)) was (mk B (byte c)) (mk B (bytes cs)) (mk B (termF nm v)) (mk B (Form.bool o)) at' vb (mk B (defsF nm ds)))
        case Ref j => exact .inl (take3.«Term.Ref» (mk B (nameF nm j)) was (mk B (byte c)) (mk B (bytes cs)) (mk B (termF nm v)) (mk B (Form.bool o)) at' vb (mk B (defsF nm ds)))
        case Let q x f => exact .inl (take3.«Term.Let» (mk B (Form.quan q)) (mk B (termF nm x)) (mk B (termF nm f)) was (mk B (byte c)) (mk B (bytes cs)) (mk B (termF nm v)) (mk B (Form.bool o)) at' vb (mk B (defsF nm ds)))
        case Typ q => exact .inl (take3.«Term.Typ» (mk B (termF nm q)) was (mk B (byte c)) (mk B (bytes cs)) (mk B (termF nm v)) (mk B (Form.bool o)) at' vb (mk B (defsF nm ds)))
        case Min x y => exact .inl (take3.«Term.Min» (mk B (termF nm x)) (mk B (termF nm y)) was (mk B (byte c)) (mk B (bytes cs)) (mk B (termF nm v)) (mk B (Form.bool o)) at' vb (mk B (defsF nm ds)))
        case All q x y => exact .inl (take3.«Term.All» (mk B (Form.quan q)) (mk B (termF nm x)) (mk B (termF nm y)) was (mk B (byte c)) (mk B (bytes cs)) (mk B (termF nm v)) (mk B (Form.bool o)) at' vb (mk B (defsF nm ds)))
        case App q x y => exact .inl (take3.«Term.App» (mk B (Form.quan q)) (mk B (termF nm x)) (mk B (termF nm y)) was (mk B (byte c)) (mk B (bytes cs)) (mk B (termF nm v)) (mk B (Form.bool o)) at' vb (mk B (defsF nm ds)))
        case Sig q x y => exact .inl (take3.«Term.Sig» (mk B (Form.quan q)) (mk B (termF nm x)) (mk B (termF nm y)) was (mk B (byte c)) (mk B (bytes cs)) (mk B (termF nm v)) (mk B (Form.bool o)) at' vb (mk B (defsF nm ds)))
        case Tup q x y => exact .inl (take3.«Term.Tup» (mk B (Form.quan q)) (mk B (termF nm x)) (mk B (termF nm y)) was (mk B (byte c)) (mk B (bytes cs)) (mk B (termF nm v)) (mk B (Form.bool o)) at' vb (mk B (defsF nm ds)))
        case Lam q x => exact .inl (take3.«Term.Lam» (mk B (Form.quan q)) (mk B (termF nm x)) was (mk B (byte c)) (mk B (bytes cs)) (mk B (termF nm v)) (mk B (Form.bool o)) at' vb (mk B (defsF nm ds)))
        case Prj x => exact .inl (take3.«Term.Prj» (mk B (termF nm x)) was (mk B (byte c)) (mk B (bytes cs)) (mk B (termF nm v)) (mk B (Form.bool o)) at' vb (mk B (defsF nm ds)))
        case Enu ks => exact .inl (take3.«Term.Enu» (mk B (namesF nm ks)) was (mk B (byte c)) (mk B (bytes cs)) (mk B (termF nm v)) (mk B (Form.bool o)) at' vb (mk B (defsF nm ds)))
        case Lab j => exact .inl (take3.«Term.Lab» (mk B (nameF nm j)) was (mk B (byte c)) (mk B (bytes cs)) (mk B (termF nm v)) (mk B (Form.bool o)) at' vb (mk B (defsF nm ds)))
        case Mat j x y => exact .inl (take3.«Term.Mat» (mk B (nameF nm j)) (mk B (termF nm x)) (mk B (termF nm y)) was (mk B (byte c)) (mk B (bytes cs)) (mk B (termF nm v)) (mk B (Form.bool o)) at' vb (mk B (defsF nm ds)))
        case Efq => exact .inl (take3.«Term.Efq» was (mk B (byte c)) (mk B (bytes cs)) (mk B (termF nm v)) (mk B (Form.bool o)) at' vb (mk B (defsF nm ds)))
        case Eql x y z => exact .inl (take3.«Term.Eql» (mk B (termF nm x)) (mk B (termF nm y)) (mk B (termF nm z)) was (mk B (byte c)) (mk B (bytes cs)) (mk B (termF nm v)) (mk B (Form.bool o)) at' vb (mk B (defsF nm ds)))
        case Rfl => exact .inl (take3.«Term.Rfl» was (mk B (byte c)) (mk B (bytes cs)) (mk B (termF nm v)) (mk B (Form.bool o)) at' vb (mk B (defsF nm ds)))
        case Rwt x y z => exact .inl (take3.«Term.Rwt» (mk B (termF nm x)) (mk B (termF nm y)) (mk B (termF nm z)) was (mk B (byte c)) (mk B (bytes cs)) (mk B (termF nm v)) (mk B (Form.bool o)) at' vb (mk B (defsF nm ds)))
        case Ann x w0 =>
          cases x
          case Ref j => exact .inl (take3a.«Term.Ref» (mk B (nameF nm j)) was (mk B (byte c)) (mk B (bytes cs)) (mk B (termF nm w0)) (mk B (termF nm v)) (mk B (Form.bool o)) at' vb (mk B (defsF nm ds)))
          case Ann x t => exact .inl (take3a.«Term.Ann» (mk B (termF nm x)) (mk B (termF nm t)) was (mk B (byte c)) (mk B (bytes cs)) (mk B (termF nm w0)) (mk B (termF nm v)) (mk B (Form.bool o)) at' vb (mk B (defsF nm ds)))
          case Let q x f => exact .inl (take3a.«Term.Let» (mk B (Form.quan q)) (mk B (termF nm x)) (mk B (termF nm f)) was (mk B (byte c)) (mk B (bytes cs)) (mk B (termF nm w0)) (mk B (termF nm v)) (mk B (Form.bool o)) at' vb (mk B (defsF nm ds)))
          case Typ q => exact .inl (take3a.«Term.Typ» (mk B (termF nm q)) was (mk B (byte c)) (mk B (bytes cs)) (mk B (termF nm w0)) (mk B (termF nm v)) (mk B (Form.bool o)) at' vb (mk B (defsF nm ds)))
          case Min x y => exact .inl (take3a.«Term.Min» (mk B (termF nm x)) (mk B (termF nm y)) was (mk B (byte c)) (mk B (bytes cs)) (mk B (termF nm w0)) (mk B (termF nm v)) (mk B (Form.bool o)) at' vb (mk B (defsF nm ds)))
          case All q x y => exact .inl (take3a.«Term.All» (mk B (Form.quan q)) (mk B (termF nm x)) (mk B (termF nm y)) was (mk B (byte c)) (mk B (bytes cs)) (mk B (termF nm w0)) (mk B (termF nm v)) (mk B (Form.bool o)) at' vb (mk B (defsF nm ds)))
          case App q x y => exact .inl (take3a.«Term.App» (mk B (Form.quan q)) (mk B (termF nm x)) (mk B (termF nm y)) was (mk B (byte c)) (mk B (bytes cs)) (mk B (termF nm w0)) (mk B (termF nm v)) (mk B (Form.bool o)) at' vb (mk B (defsF nm ds)))
          case Sig q x y => exact .inl (take3a.«Term.Sig» (mk B (Form.quan q)) (mk B (termF nm x)) (mk B (termF nm y)) was (mk B (byte c)) (mk B (bytes cs)) (mk B (termF nm w0)) (mk B (termF nm v)) (mk B (Form.bool o)) at' vb (mk B (defsF nm ds)))
          case Tup q x y => exact .inl (take3a.«Term.Tup» (mk B (Form.quan q)) (mk B (termF nm x)) (mk B (termF nm y)) was (mk B (byte c)) (mk B (bytes cs)) (mk B (termF nm w0)) (mk B (termF nm v)) (mk B (Form.bool o)) at' vb (mk B (defsF nm ds)))
          case Lam q x => exact .inl (take3a.«Term.Lam» (mk B (Form.quan q)) (mk B (termF nm x)) was (mk B (byte c)) (mk B (bytes cs)) (mk B (termF nm w0)) (mk B (termF nm v)) (mk B (Form.bool o)) at' vb (mk B (defsF nm ds)))
          case Prj x => exact .inl (take3a.«Term.Prj» (mk B (termF nm x)) was (mk B (byte c)) (mk B (bytes cs)) (mk B (termF nm w0)) (mk B (termF nm v)) (mk B (Form.bool o)) at' vb (mk B (defsF nm ds)))
          case Enu ks => exact .inl (take3a.«Term.Enu» (mk B (namesF nm ks)) was (mk B (byte c)) (mk B (bytes cs)) (mk B (termF nm w0)) (mk B (termF nm v)) (mk B (Form.bool o)) at' vb (mk B (defsF nm ds)))
          case Lab j => exact .inl (take3a.«Term.Lab» (mk B (nameF nm j)) was (mk B (byte c)) (mk B (bytes cs)) (mk B (termF nm w0)) (mk B (termF nm v)) (mk B (Form.bool o)) at' vb (mk B (defsF nm ds)))
          case Mat j x y => exact .inl (take3a.«Term.Mat» (mk B (nameF nm j)) (mk B (termF nm x)) (mk B (termF nm y)) was (mk B (byte c)) (mk B (bytes cs)) (mk B (termF nm w0)) (mk B (termF nm v)) (mk B (Form.bool o)) at' vb (mk B (defsF nm ds)))
          case Efq => exact .inl (take3a.«Term.Efq» was (mk B (byte c)) (mk B (bytes cs)) (mk B (termF nm w0)) (mk B (termF nm v)) (mk B (Form.bool o)) at' vb (mk B (defsF nm ds)))
          case Eql x y z => exact .inl (take3a.«Term.Eql» (mk B (termF nm x)) (mk B (termF nm y)) (mk B (termF nm z)) was (mk B (byte c)) (mk B (bytes cs)) (mk B (termF nm w0)) (mk B (termF nm v)) (mk B (Form.bool o)) at' vb (mk B (defsF nm ds)))
          case Rfl => exact .inl (take3a.«Term.Rfl» was (mk B (byte c)) (mk B (bytes cs)) (mk B (termF nm w0)) (mk B (termF nm v)) (mk B (Form.bool o)) at' vb (mk B (defsF nm ds)))
          case Rwt x y z => exact .inl (take3a.«Term.Rwt» (mk B (termF nm x)) (mk B (termF nm y)) (mk B (termF nm z)) was (mk B (byte c)) (mk B (bytes cs)) (mk B (termF nm w0)) (mk B (termF nm v)) (mk B (Form.bool o)) at' vb (mk B (defsF nm ds)))
          case Var i =>
            have e : takeQ was 3 at' vb _ = _ := take3a.«Term.Var» (mk B (Form.nat i)) was (mk B (byte c)) (mk B (bytes cs)) (mk B (termF nm w0)) (mk B (termF nm v)) (mk B (Form.bool o)) at' vb (mk B (defsF nm ds))
            subst hw
            rcases taken_of_q (at' := mk B (Form.nat i)) (ds := mk B (defsF nm ds)) (verdict_maybe (B := B) c) (worlds_maybe nm w0) (hints_maybe nm hW v) with h | ⟨_, _, _, _, _, h⟩
            · exact .inl (e.trans h)
            · exact .inr ⟨_, ds, by simp, by simp, e.trans h⟩
  · exact .inl (take.«4» (mk B W) (mk B (Form.nat n)) at' vb (mk B (defsF nm ds)))

-- The rows
-- --------

def rowsQ (was hs ds acc : Qt B) : Qt B := ⟪"reply_3a_Rows.read" Q2 was Q1 hs Q1 ds Q1 acc⟫

theorem rows_con {was ds acc hs : Qt B} {x : Head} (h : takeQ was x.2.1.toNat (numQ B x.2.2) (mk B (byte x.1)) ds = y) :
    rowsQ was (qCtor "Con" [headQ B x, hs]) ds acc = ⟪"reply_3a_Taken.then" Q1 y Q1 acc Q1 (den [was, mk B (byte x.1), mk B (byte x.2.1), numQ B x.2.2, hs, ds, acc]
      (Lam Q1 (Lam Q1 (cl "reply_3a_Rows.read" [(Q2, Var 2), (Q1, Var 6), (Q1, Var 1), (Q1, Var 0)]))))⟫ := by
  subst h
  refine (rows_read.Con was (mk B (byte x.1)) (mk B (byte x.2.1)) (numQ B x.2.2) hs ds acc).trans ?_
  rw [byte_num_q]; rfl

theorem rows_none {was ds acc hs : Qt B} {x : Head} (h : takeQ was x.2.1.toNat (numQ B x.2.2) (mk B (byte x.1)) ds = qCtor "None" []) :
    rowsQ was (qCtor "Con" [headQ B x, hs]) ds acc = qCtor "None" [] := (rows_con h).trans (taken_then.None _ _)

theorem rows_some {was ds acc hs r ds' : Qt B} {x : Head} (h : takeQ was x.2.1.toNat (numQ B x.2.2) (mk B (byte x.1)) ds = takenQ r ds') :
    rowsQ was (qCtor "Con" [headQ B x, hs]) ds acc = rowsQ was hs ds' (qCtor "Con" [r, acc]) := by
  refine (rows_con h).trans ((taken_then.Some r ds' acc _).trans ?_)
  rw [den_beta, den_beta]; rfl

include hW in
-- the reader passes the rows xs, and takes their defs, or it reads nothing
theorem rows_pass {hs : Qt B} : ∀ {xs : List Head} {ds : List Def} {acc : Qt B},
    rowsQ (mk B W) (conQ (xs.map (headQ B)) hs) (mk B (defsF nm ds)) acc = qCtor "None" [] ∨
      ∃ rs, ds.length = (ds.drop (xs.map takes').sum).length + (xs.map takes').sum ∧
        rowsQ (mk B W) (conQ (xs.map (headQ B)) hs) (mk B (defsF nm ds)) acc = rowsQ (mk B W) hs (mk B (defsF nm (ds.drop (xs.map takes').sum))) (conQ rs acc)
  | [], ds, acc => .inr ⟨[], by simp, by simp [conQ]⟩
  | x :: xs, ds, acc => by
    rcases take_any nm hW (k := x.2.1) (v := x.1) (at' := numQ B x.2.2) (ds := ds) with h | ⟨r, ds', h1, h2, h⟩
    · exact .inl (rows_none h)
    · have e := rows_some (acc := acc) (hs := conQ (xs.map (headQ B)) hs) h
      have hx : takes' (x.1, x.2.1, 0) = takes' x := rfl
      rw [hx] at h1 h2
      rcases rows_pass (xs := xs) (ds := ds') (acc := qCtor "Con" [r, acc]) with h | ⟨rs, h3, h⟩
      · exact .inl (e.trans h)
      · have hd : ds'.drop (xs.map takes').sum = ds.drop ((x :: xs).map takes').sum := by rw [h2, List.drop_drop, List.map_cons, List.sum_cons]
        rw [hd] at h h3
        refine .inr ⟨rs ++ [r], ?_, (e.trans h).trans ?_⟩
        · rw [List.map_cons, List.sum_cons] at h3 ⊢; omega
        · simp [conQ]

include hW in
-- at the end, all the defs are taken
theorem rows_all {xs : List Head} {ds : List Def} {acc : Qt B} : rowsQ (mk B W) (conQ (xs.map (headQ B)) (qCtor "Nil" [])) (mk B (defsF nm ds)) acc = qCtor "None" [] ∨
    ∃ rs, ds.length = (xs.map takes').sum ∧
      rowsQ (mk B W) (conQ (xs.map (headQ B)) (qCtor "Nil" [])) (mk B (defsF nm ds)) acc = qCtor "Some" [conQ rs acc] := by
  rcases rows_pass nm hW (hs := qCtor "Nil" []) (xs := xs) (ds := ds) (acc := acc) with h | ⟨rs, h1, h⟩
  · exact .inl h
  · cases hd : ds.drop (xs.map takes').sum with
    | nil => rw [hd] at h h1; exact .inr ⟨rs, by simpa using h1, h.trans (rows_read.Nil (mk B W) _)⟩
    | cons d ds' => rw [hd] at h; exact .inl (h.trans (rows_read.more (mk B W) (mk B (defF nm d)) (mk B (defsF nm ds')) _))

-- Worlds
-- ------

theorem den_ann {l : List (Qt B)} {t T : Term} : den l (Ann t T) = den l t := by
  rw [den_eq, den_eq]; exact mk_eq.2 ⟨_, .step (.unann par_refl) .refl, .refl⟩

theorem world_items : ∀ {xs : List Term} {t : Term} {ys : List Term},
    ⟪"reply_3a_Items.read.qvv_1" Q1 (mk B (termF nm (xs.foldl Min t))) Q1 (qCtor "Some" [mk B (termsF nm ys)])⟫ =
      ⟪"reply_3a_Items.read.qvv_1" Q1 (mk B (termF nm t)) Q1 (qCtor "Some" [mk B (termsF nm (xs ++ ys))])⟫
  | [], _, _ => rfl
  | x :: xs, t, ys => by
    rw [List.foldl_cons, world_items]
    refine (world.Min (mk B (termF nm t)) (mk B (termF nm x)) (qCtor "Some" [mk B (termsF nm (xs ++ ys))])).trans ?_
    refine congrArg (fun y => ⟪"reply_3a_Items.read.qvv_1" Q1 (mk B (termF nm t)) Q1 y⟫) ?_
    refine (congrArg (fun f => ⟪"reply_3a_Items.put" Q0 _ Q1 (qApp Q1 f (mk B (termF nm x))) Q1 (qCtor "Some" [mk B (termsF nm (xs ++ ys))])⟫) den_ann).trans ?_
    rw [den_beta]
    exact items_put.Some _ (mk B (termF nm x)) (mk B (termsF nm (xs ++ ys)))

theorem world_q {w : List Term} : ⟪"reply_3a_Items.read.qvv_1" Q1 (mk B (termF nm (listTerm w))) Q1 (qCtor "Some" [qCtor "Nil" []])⟫ = qCtor "Some" [mk B (termsF nm w)] := by
  refine (world_items nm (xs := w) (t := Efq) (ys := [])).trans ?_
  rw [List.append_nil]; exact world.Efq _

def worldsF (ws : List (List Term)) : Term := list (ws.map (termsF nm))

theorem worlds_items : ∀ {xs : List (List Term)} {t : Term} {ys : List (List Term)},
    ⟪"reply_3a_Items.read.qvv_2" Q1 (mk B (termF nm ((xs.map listTerm).foldl Min t))) Q1 (qCtor "Some" [mk B (worldsF nm ys)])⟫ =
      ⟪"reply_3a_Items.read.qvv_2" Q1 (mk B (termF nm t)) Q1 (qCtor "Some" [mk B (worldsF nm (xs ++ ys))])⟫
  | [], _, _ => rfl
  | x :: xs, t, ys => by
    rw [List.map_cons, List.foldl_cons, worlds_items]
    refine (worlds.Min (mk B (termF nm t)) (mk B (termF nm (listTerm x))) (qCtor "Some" [mk B (worldsF nm (xs ++ ys))])).trans ?_
    refine congrArg (fun y => ⟪"reply_3a_Items.read.qvv_2" Q1 (mk B (termF nm t)) Q1 y⟫) ?_
    refine (congrArg (fun y => ⟪"reply_3a_Items.put" Q0 _ Q1 y Q1 (qCtor "Some" [mk B (worldsF nm (xs ++ ys))])⟫) (world_q nm (w := x))).trans ?_
    exact items_put.Some _ (mk B (termsF nm x)) (mk B (worldsF nm (xs ++ ys)))

theorem worlds_q {ws : List (List Term)} : worldsQ (mk B (termF nm (listTerm (ws.map listTerm)))) = qCtor "Some" [mk B (worldsF nm ws)] := by
  refine (worlds.all _).trans ((worlds_items nm (xs := ws) (t := Efq) (ys := [])).trans ?_)
  rw [List.append_nil]; exact worlds.Efq _

theorem worlds_mem : ∀ {us : List (List Term)} {w : List Term} {bs : List (List Term)},
    mk B (worldsF nm (us ++ w :: bs)) = conQ (us.map fun w => mk B (termsF nm w)) (qCtor "Con" [mk B (termsF nm w), mk B (worldsF nm bs)])
  | [], _, _ => rfl
  | u :: _, _, _ => congrArg (fun x => qCtor "Con" [mk B (termsF nm u), x]) worlds_mem

-- The reply
-- ---------

def readReplyQ (i : Qt B) (r : List UInt8) : Qt B := ⟪"reply_3a_Reply.read" Q1 i Q1 (mk B (bytes r))⟫

-- the row that has the found
def FoundRow (p : Nat) (bodies : List Term) (r : Qt B) : Prop :=
  ∃ xs ys hs, r = rowQ (mk B (Form.nat p)) (qCtor "Verdict.Found" []) (conQ xs (qCtor "Con" [mk B (termsF nm bodies), ys])) hs

theorem sum_takes (xs : List Head) : (xs.map takes').sum = (xs.filter fun x => 2 ≤ x.2.1).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, ih, List.filter_cons, takes']
    by_cases h : 2 ≤ x.2.1 <;> simp [h, Nat.add_comm]

include hW in
theorem rows_found {before after : List Head} {ds : List Def} {p : Nat} {kind : UInt8} {bodies : List Term} (hp : p < 2 ^ 32)
    (hk : kind = 1 ∧ bodies = [] ∨ kind = 2 ∧ ∃ (d : Def) (ws : List (List Term)), ds.reverse[(before.filter fun x => 2 ≤ x.2.1).length]? = some d ∧
      d.T = listTerm (ws.map listTerm) ∧ bodies ∈ ws) :
    let read := rowsQ (mk B W) (conQ ((before ++ (49, kind, p) :: after).reverse.map (headQ B)) (qCtor "Nil" [])) (mk B (defsF nm ds)) (qCtor "Nil" [])
    read = qCtor "None" [] ∨ ∃ xs r ys, FoundRow nm p bodies r ∧ read = qCtor "Some" [conQ xs (qCtor "Con" [r, ys])] := by
  intro read
  have e : read = rowsQ (mk B W) (conQ (after.reverse.map (headQ B)) (qCtor "Con" [headQ B (49, kind, p), conQ (before.reverse.map (headQ B)) (qCtor "Nil" [])]))
      (mk B (defsF nm ds)) (qCtor "Nil" []) := by simp [read, conQ]
  have hv : verdictQ (mk B (byte 49)) = qCtor "Some" [qCtor "Verdict.Found" []] := verdict.found
  have hn : natQ (numQ B p) = mk B (Form.nat p) := by rw [numQ_eq hp]; unfold natQ; rw [to_nat_q, Nat.mod_eq_of_lt hp]
  rcases rows_pass nm hW (hs := qCtor "Con" [headQ B (49, kind, p), conQ (before.reverse.map (headQ B)) (qCtor "Nil" [])]) (xs := after.reverse) (ds := ds) (acc := qCtor "Nil" [])
    with h | ⟨rs, h1, h⟩
  · exact .inl (e.trans h)
  replace e := e.trans h
  generalize hd : ds.drop (after.reverse.map takes').sum = ds2 at h1 e
  have sum1 : (after.reverse.map takes').sum = (after.map takes').sum := by rw [List.map_reverse, List.sum_reverse]
  have sum2 : (before.reverse.map takes').sum = (before.map takes').sum := by rw [List.map_reverse, List.sum_reverse]
  rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, d, ws, hg, hT, hb⟩
  · rcases take_one (W := W) (at' := numQ B p) (v := 49) (ds := mk B (defsF nm ds2)) with h | ⟨v', hs, h2, h⟩
    · exact .inl (e.trans (rows_none (x := (49, 1, p)) h))
    · rw [hv] at h2
      have := (qTup_inj (qTup_inj h2).2).1; subst this
      replace e := e.trans (rows_some (x := (49, 1, p)) h)
      rcases rows_all nm hW (xs := before.reverse) (ds := ds2) (acc := qCtor "Con" [_, conQ rs (qCtor "Nil" [])]) with h | ⟨xs, _, h⟩
      · exact .inl (e.trans h)
      · exact .inr ⟨xs, _, _, ⟨[], qCtor "Nil" [], hs, by rw [hn]; rfl⟩, e.trans h⟩
  · match ds2 with
    | [] => exact .inl (e.trans (rows_none (x := (49, 2, p)) (take.«2n» (mk B W) _ _)))
    | d2 :: ds3 =>
      rcases take_two nm hW (at' := numQ B p) (v := 49) (d := d2) (ds := ds3) with h | ⟨v', ws', hs, h2, h3, h⟩
      · exact .inl (e.trans (rows_none (x := (49, 2, p)) h))
      · rw [hv] at h2
        have := (qTup_inj (qTup_inj h2).2).1; subst this
        replace e := e.trans (rows_some (x := (49, 2, p)) h)
        rcases rows_all nm hW (xs := before.reverse) (ds := ds3) (acc := qCtor "Con" [_, conQ rs (qCtor "Nil" [])]) with h | ⟨xs, hl, h⟩
        · exact .inl (e.trans h)
        · have : d2 = d := by
            rw [← sum_takes, ← sum2, ← hl] at hg
            have hle : ds.length = ds3.length + 1 + (after.reverse.map takes').sum := by simpa using h1
            have hlt : ds3.length < ds.length := by omega
            rw [List.getElem?_reverse hlt] at hg
            have h0 : (ds.drop (after.reverse.map takes').sum)[0]? = some d2 := by rw [hd]; rfl
            rw [List.getElem?_drop] at h0
            rw [show ds.length - 1 - ds3.length = (after.reverse.map takes').sum + 0 by omega, h0] at hg
            exact Option.some.inj hg
          subst this
          rw [hT, worlds_q] at h3
          have := (qTup_inj (qTup_inj h3).2).1; subst this
          obtain ⟨us, bs, rfl⟩ := List.append_of_mem hb
          refine .inr ⟨xs, _, _, ⟨us.map fun w => mk B (termsF nm w), mk B (worldsF nm bs), hs, ?_⟩, e.trans h⟩
          rw [hn]
          congr 1
          exact worlds_mem nm

-- a reply that has the found is not read, or its rows have the found row
theorem reply_found (hr : Contains B reader) {i : Term} (hi : Val i (mk B (Ref "Instance"))) {r : List UInt8} {p : Nat} {bodies : List Term} (h : Finds r p bodies) :
    ∃ nm : Naming, (∀ t ∈ bodies, termF nm t = Form.term t) ∧ (readReplyQ (mk B i) r = qCtor "None" [] ∨
      ∃ xs f ys left done, FoundRow nm p bodies f ∧ readReplyQ (mk B i) r = qCtor "Some" [qCtor "Reply" [conQ xs (qCtor "Con" [f, ys]), left, done]]) := by
  obtain ⟨done, left, before, kind, after, ds, hp, h0, rfl, hk⟩ := h
  obtain ⟨nm, _, hn⟩ := name_all (defsNames ds ++ bodies.flatMap names)
  refine ⟨nm, fun t ht => termF_utf nm fun k hk => hn k (List.mem_append_right _ (List.mem_flatMap.2 ⟨t, ht, hk⟩)), ?_⟩
  have hds : defsF nm ds = Form.defs ds := defsF_utf nm fun k hk => hn k (List.mem_append_left _ hk)
  obtain ⟨W, hW, eW⟩ := val_mk (has_app (whole_ref «wholeVersion.reply_3a_Was.of») hi.has)
  let rows := before ++ (49, kind, p) :: after
  let tail := rows.flatMap rowBytes ++ (List.replicate 6 0 ++ write (Book.of ds))
  have e0 : done :: (four left ++ rows.flatMap rowBytes ++ List.replicate 6 0 ++ write (Book.of ds)) = done :: (four left ++ tail) := by simp [tail]
  obtain ⟨x, hx⟩ := num_some (B := B) (v := left) (rest := tail)
  obtain hd : MaybeQ (⟪"reply_3a_Flag.read" Q2 (⟪"Byte.to__u32" Q1 (mk B (byte done))⟫)⟫) := by
    refine maybe_of (q := "Q2") (A := Ref "Bool") (t := App Q2 (Ref "reply_3a_Flag.read") (App Q1 (Ref "Byte.to__u32") (byte done))) ?_
    exact has_app (whole_ref «wholeVersion.reply_3a_Flag.read») (has_app (whole_ref «wholeVersion.Byte.to__u32») (val_byte8 done).has)
  have ht : tableQ tail (qCtor "Nil" []) = _ := table_q (B := B) (rest := write (Book.of ds)) (rows := rows)
    (by intro x hx; rcases List.mem_append.1 hx with hx | hx
        · exact h0 x (List.mem_append_left _ hx)
        · rcases List.mem_cons.1 hx with rfl | hx
          · show (49 : UInt8) ≠ 0; decide
          · exact h0 x (List.mem_append_right _ hx)) (hs := qCtor "Nil" [])
  have e : readReplyQ (mk B i) (done :: (four left ++ tail)) = ⟪"reply_3a_Reply.of" Q1 (⟪"reply_3a_Flag.read" Q2 (⟪"Byte.to__u32" Q1 (mk B (byte done))⟫)⟫) Q1 x Q1
      (rowsQ (mk B W) (conQ (rows.reverse.map (headQ B)) (qCtor "Nil" [])) (mk B (defsF nm ds)) (qCtor "Nil" []))⟫ := by
    refine (reply_read.Con (mk B i) (mk B (byte done)) (mk B (bytes (four left ++ tail)))).trans ?_
    rw [hx]
    refine (reply_left.Num _ _ x (mk B (bytes tail))).trans ?_
    refine (congrArg (fun y => ⟪"reply_3a_Reply.table" Q2 _ Q1 _ Q1 x Q1 y⟫) ht).trans ?_
    refine (reply_table.Table _ _ x _ _).trans ?_
    rw [book_read hr]
    refine (reply_book.Some _ _ x _ (mk B (Form.defs ds))).trans ?_
    rw [← hds, show ⟪"reply_3a_Was.of" Q1 (mk B i)⟫ = mk B W from eW]; rfl
  rw [e0, e]
  rcases hd with hd | ⟨dn, hd⟩ <;> rw [hd]
  · exact .inl (reply_of.None _ _)
  rcases rows_found nm hW (before := before) (after := after) (ds := ds) hp hk with h | ⟨xs, f, ys, hf, h⟩
  · rw [h]; exact .inl (reply_of.rows _ _)
  · rw [h]; exact .inr ⟨xs, f, ys, _, _, hf, reply_of.Some _ _ _⟩

end Sound
