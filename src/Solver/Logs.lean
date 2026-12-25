import Solver.Sessions

-- Logs
-- ====
--
-- found_sessions for a host that writes down what it did: a log for each session of the solver. A log says where
-- each piece of the book is in the file of its bytes, not the piece, so it is small. A run of holds, Log.sentAll and
-- Logs.foundAll says that the logs judge the whole book (found_logs).

open Quan Term

namespace Supersolver

-- one session: the numbers of its one I, then the place in the file and the count of bytes of each B, and then the start,
-- the count and the whole reply of each C
structure Log where
  rows : List Nat
  chunks : List (Nat × Nat)
  asks : List (Nat × Nat × List UInt8)

-- what the host sent, when bs are the bytes of the file
def Log.requests (bs : List UInt8) (l : Log) : List (List UInt8) :=
  (73 :: l.rows.flatMap four) :: l.chunks.map (fun c => 66 :: (bs.drop c.1).take c.2) ++ l.asks.map fun a => askDefs a.1 a.2.1

-- the log is true: a session of the module w gave its replies to C for these requests
def Log.Served (B : Book) (w : List UInt8) (bs : List UInt8) (l : Log) : Prop :=
  ∃ rs, Serves B w (l.requests bs) rs ∧ rs.drop (1 + l.chunks.length) = l.asks.map (·.2.2)

-- the pieces go from the place i to the end, size, with no gap and nothing twice
def sentFrom (size : Nat) : (i : Nat) → List (Nat × Nat) → Bool
  | i, [] => i == size
  | i, c :: cs => c.1 == i && sentFrom size (i + c.2) cs

def Log.sentAll (size : Nat) (l : Log) : Bool := sentFrom size 0 l.chunks

-- m, with a mark at each place from i on where the bytes have a 1
def mark (m : Array Bool) (i : Nat) : List UInt8 → Array Bool
  | [] => m
  | b :: bs => mark (if b == 49 then m.setIfInBounds i true else m) (i + 1) bs

-- the logs have a 1 for each of the first n defs
def Logs.foundAll (n : Nat) (logs : List Log) : Bool :=
  let ask (m : Array Bool) (a : Nat × Nat × List UInt8) := mark m a.1 ((a.2.2.drop 12).take a.2.1)
  n ≤ 2 ^ 32 && (logs.foldl (fun m l => l.asks.foldl ask m) (Array.replicate n false)).all id

-- what the book B of src/main.bend lacks to say that the program S is a solver that is right, and whether that is nothing
def lacking (B S : Book) : List String := Trusted.missing B ++ missingSession B (prune S)
def holds (B S : Book) : Bool := (lacking B S).isEmpty

-- What they say
-- -------------

theorem mark_all {P : Nat → Prop} {bs : List UInt8} : ∀ {m : Array Bool} {i : Nat}, (∀ j, m[j]? = some true → P j) →
    (∀ j, bs[j]? = some 49 → i + j < m.size → P (i + j)) → (∀ j, (mark m i bs)[j]? = some true → P j) ∧ (mark m i bs).size = m.size := by
  induction bs with
  | nil => exact fun h _ => ⟨h, rfl⟩
  | cons b bs ih =>
    intro m i h1 h2
    have s : (if b == 49 then m.setIfInBounds i true else m).size = m.size := by split <;> simp
    have r := ih (m := if b == 49 then m.setIfInBounds i true else m) (i := i + 1) (fun j hj => ?_) (fun j hj hs => ?_)
    · exact ⟨r.1, r.2.trans s⟩
    · split at hj
      · rename_i e
        rw [Array.getElem?_setIfInBounds] at hj
        split at hj
        · rename_i e'; subst e'
          split at hj
          · rename_i l; exact h2 0 (by simpa using e) l
          · cases hj
        · exact h1 j hj
      · exact h1 j hj
    · rw [s] at hs
      have := h2 (j + 1) (by simpa using hj) (by omega)
      rwa [show i + (j + 1) = i + 1 + j by omega] at this

theorem foldl_all {α : Type} {Q : Array Bool → Prop} {f : Array Bool → α → Array Bool} {xs : List α}
    (h : ∀ m, ∀ x ∈ xs, Q m → Q (f m x)) (h0 : Q m) : Q (xs.foldl f m) := by
  induction xs generalizing m with
  | nil => exact h0
  | cons x xs ih => exact ih (fun m y hy => h m y (.tail _ hy)) (h m x (.head _) h0)

theorem found_all (h : Logs.foundAll n logs = true) (hi : i < n) :
    ∃ l ∈ logs, ∃ a ∈ l.asks, ∃ j, a.2.2[12 + j]? = some 49 ∧ i = (a.1 + j) % 2 ^ 32 := by
  simp only [Logs.foundAll, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hn, h⟩ := h
  let P i := ∃ l ∈ logs, ∃ a ∈ l.asks, ∃ j, a.2.2[12 + j]? = some 49 ∧ i = (a.1 + j) % 2 ^ 32
  let Q (m : Array Bool) := (∀ j, m[j]? = some true → P j) ∧ m.size = n
  have q := foldl_all (Q := Q)
    (f := fun m l => l.asks.foldl (fun m a => mark m a.1 ((a.2.2.drop 12).take a.2.1)) m) (m := Array.replicate n false) (xs := logs)
    (fun m l hl hm => foldl_all (Q := Q) (fun m a ha hm => ?_) hm)
    ⟨fun j hj => by simp [Array.getElem?_replicate] at hj, by simp⟩
  · rw [Array.all_eq_true] at h
    have hi' := hi
    rw [← q.2] at hi'
    exact q.1 i (by rw [Array.getElem?_eq_getElem hi']; simpa using h i hi')
  · have r := mark_all (bs := (a.2.2.drop 12).take a.2.1) (i := a.1) hm.1 fun j hj hs => ⟨l, hl, a, ha, j, ?_, ?_⟩
    · exact ⟨r.1, r.2.trans hm.2⟩
    · rw [List.getElem?_take] at hj
      split at hj
      · rwa [List.getElem?_drop] at hj
      · cases hj
    · rw [hm.2] at hs; rw [Nat.mod_eq_of_lt (by omega)]

theorem sent_from {bs : List UInt8} : ∀ {cs : List (Nat × Nat)} {i : Nat}, sentFrom bs.length i cs = true →
    (cs.map fun c => 66 :: (bs.drop c.1).take c.2).foldl sentAfter (bs.take i) = bs
  | [], i, h => by
    simp only [sentFrom, beq_iff_eq] at h
    simp [h]
  | c :: cs, i, h => by
    simp only [sentFrom, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    simp only [List.map_cons, List.foldl_cons, sentAfter]
    rw [← List.take_add]
    exact sent_from h

theorem sent_asks {cs : List (Nat × Nat × List UInt8)} {bs : List UInt8} : (cs.map fun a => askDefs a.1 a.2.1).foldl sentAfter bs = bs := by
  induction cs with
  | nil => rfl
  | cons a cs ih => exact ih

-- the reply to each C of a true log, whose pieces are the whole book, is an answer about the book
theorem Log.answered {l : Log} (h : l.Served B w (write bk)) (hs : l.sentAll (write bk).length = true) (ha : a ∈ l.asks)
    (h1 : a.2.2[12 + j]? = some 49) (hi : i = (a.1 + j) % 2 ^ 32) : Answered B w bk i := by
  obtain ⟨rs, hr, hd⟩ := h
  obtain ⟨xs, ys, e⟩ := List.append_of_mem ha
  let first := (73 :: l.rows.flatMap four) :: l.chunks.map fun c => 66 :: ((write bk).drop c.1).take c.2
  refine ⟨first ++ xs.map (fun a => askDefs a.1 a.2.1), ys.map (fun a => askDefs a.1 a.2.1), a.1, a.2.1, rs, a.2.2, j, ?_, ?_, ?_, h1, hi⟩
  · simpa [Log.requests, e, first] using hr
  · simp only [sentBook, List.foldl_append, sent_asks, first, List.foldl_cons, sentAfter]
    simpa using sent_from (i := 0) hs
  · have := congrArg (·[xs.length]?) hd
    simp only [List.getElem?_drop, e, List.map_append, List.map_cons] at this
    rw [List.getElem?_append_right (by simp)] at this
    simp only [List.length_map, Nat.sub_self, List.getElem?_cons_zero] at this
    rw [← this]
    congr 1
    simp only [first, List.length_append, List.length_cons, List.length_map]
    omega

-- the solver judged the whole book bk: a run of three functions on the logs of the host says it, for a solver S that is
-- the one of the sound book B. B is a book that was accepted before, and not bk: with B = bk this says nothing. Nothing
-- here tests that w is the binary that B's compiler writes for S (Compiled B S w)
theorem found_logs {logs : List Log} (hc : Book.Sound B) (hB : holds B S = true) (hw : Compiled B S w)
    (h : ∀ l ∈ logs, l.Served B w (write bk)) (hs : logs.all (Log.sentAll (write bk).length) = true)
    (hf : Logs.foundAll bk.defs.length logs = true) :
    (bk.defs.map (·.k)).Nodup ∧ Book.WellTyped bk ∧ Book.Live bk := by
  simp only [holds, lacking, List.isEmpty_iff, List.append_eq_nil_iff] at hB
  refine found_sessions B S w hc hB.1 hB.2 hw bk fun i hi => ?_
  obtain ⟨l, hl, a, ha, j, h1, e⟩ := found_all hf hi
  exact Log.answered (h l hl) (List.all_eq_true.1 hs l hl) ha h1 e

end Supersolver
