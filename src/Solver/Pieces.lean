import Shared.DataForm

-- Pieces
-- ======
--
-- The bytes of a book (write, src/Shared/DataForm.lean) in one piece for each def, for the compiler of an accepted
-- book (scripts/Accept.lean); Compact.lean writes the compact ones for the solver with the same functions. Our own book
-- has 278 MB: as the list that write gives, it needs more memory than a machine has, and one thread. A task makes each
-- piece, and pieces_write says that the pieces, one after the other, are what write gives.

open Quan Term

namespace Pieces

def tok (bs : ByteArray) (tag : UInt8) (arg : UInt8 := 0) : ByteArray := (bs.push tag).push arg

def name (bs : ByteArray) (k : String) : ByteArray :=
  k.toUTF8.toList.reverse.foldl (fun bs b => tok bs 6 b) (tok bs 5)

def nat (bs : ByteArray) : Nat → ByteArray
  | 0 => tok bs 3
  | n + 1 => tok (nat bs n) 4

def quan (bs : ByteArray) : Quan → ByteArray
  | Q0 => tok bs 0
  | Q1 => tok bs 1
  | Q2 => tok bs 2

def names (bs : ByteArray) (ks : List String) : ByteArray :=
  ks.reverse.foldl (fun bs k => tok (name bs k) 8) (tok bs 7)

def term (bs : ByteArray) : Term → ByteArray
  | Var i => tok (nat bs i) 14
  | Ref k => tok (name bs k) 15
  | Ann x T => tok (term (term bs x) T) 16
  | Let q v f => tok (term (term (quan bs q) v) f) 17
  | Typ q => tok (term bs q) 18
  | Term.Min a b => tok (term (term bs a) b) 19
  | All q A B => tok (term (term (quan bs q) A) B) 20
  | Lam q f => tok (term (quan bs q) f) 21
  | App q f x => tok (term (term (quan bs q) f) x) 22
  | Sig q A B => tok (term (term (quan bs q) A) B) 23
  | Tup q a b => tok (term (term (quan bs q) a) b) 24
  | Prj h => tok (term bs h) 25
  | Enu ks => tok (names bs ks) 26
  | Lab k => tok (name bs k) 27
  | Mat k h m => tok (term (term (name bs k) h) m) 28
  | Efq => tok bs 29
  | Eql a b T => tok (term (term (term bs a) b) T) 30
  | Rfl => tok bs 31
  | Rwt e P f => tok (term (term (term bs e) P) f) 32

-- a def, with the token that puts it into the list of the book
def defn (d : Def) : ByteArray :=
  tok (tok (tok (term (term (name .empty d.k) d.T) d.v) (if d.o then 10 else 9)) 13) 12

end Pieces

-- the last def comes first, as in write
def pieces (bk : Book) : List (Task ByteArray) :=
  Task.spawn (fun _ => Pieces.tok .empty 11) :: bk.defs.reverse.map fun d => Task.spawn fun _ => Pieces.defn d

-- whether two pieces are the same (same_eq). sameTo: up to the place n
def Pieces.sameTo (a b : ByteArray) : (n : Nat) → n ≤ a.size → n ≤ b.size → Bool
  | 0, _, _ => true
  | n + 1, ha, hb => a[n] == b[n] && sameTo a b n (by omega) (by omega)

def Pieces.same (a b : ByteArray) : Bool :=
  if h : a.size = b.size then sameTo a b a.size (Nat.le_refl _) (Nat.le_of_eq h) else false

-- Facts
-- -----

namespace Pieces

theorem sameTo_eq {a b : ByteArray} : ∀ {n ha hb}, sameTo a b n ha hb = true → ∀ i (h : i < n), a[i] = b[i]
  | n + 1, _, _, h, i, hi => by
    simp only [sameTo, Bool.and_eq_true, beq_iff_eq] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact sameTo_eq h.2 i hi
    · exact h.1

theorem same_eq (h : same a b = true) : a = b := by
  unfold same at h
  split at h
  · rename_i hs
    exact ByteArray.ext_getElem hs fun i hi _ => sameTo_eq h i hi
  · cases h

theorem tok_eq : (tok bs t a).data.toList = bs.data.toList ++ [t, a] := by
  simp [tok, ByteArray.push]

theorem name_go {l : List UInt8} {bs : ByteArray} : (l.foldl (fun bs b => tok bs 6 b) bs).data.toList = bs.data.toList ++ l.flatMap (Write.tok 6 ·) := by
  induction l generalizing bs with
  | nil => simp
  | cons b l ih => rw [List.foldl_cons, ih, tok_eq]; simp [Write.tok]

theorem name_eq : (name bs k).data.toList = bs.data.toList ++ Write.name k := by
  rw [name, name_go, tok_eq]; simp [Write.name, Write.tok]

theorem nat_eq : (nat bs n).data.toList = bs.data.toList ++ Write.nat n := by
  induction n with
  | zero => simp [nat, tok_eq, Write.nat, Write.tok]
  | succ n ih => simp [nat, tok_eq, Write.nat, Write.tok, ih]

theorem quan_eq : (quan bs q).data.toList = bs.data.toList ++ Write.quan q := by
  cases q <;> simp [quan, tok_eq, Write.quan, Write.tok]

theorem names_go {l : List String} {bs : ByteArray} : (l.foldl (fun bs k => tok (name bs k) 8) bs).data.toList =
    bs.data.toList ++ l.flatMap (fun k => Write.name k ++ Write.tok 8) := by
  induction l generalizing bs with
  | nil => simp
  | cons k l ih => rw [List.foldl_cons, ih, tok_eq, name_eq]; simp [Write.tok]

theorem names_eq : (names bs ks).data.toList = bs.data.toList ++ Write.names ks := by
  rw [names, names_go, tok_eq]; simp [Write.names, Write.tok]

theorem term_eq (t : Term) : ∀ bs, (term bs t).data.toList = bs.data.toList ++ Write.term t := by
  induction t <;> intro bs <;>
    simp [term, tok_eq, nat_eq, name_eq, quan_eq, names_eq, Write.term, Write.tok, *]

theorem empty_eq : (ByteArray.empty).data.toList = [] := rfl

theorem defn_eq : (defn d).data.toList = Write.defn d ++ Write.tok 12 := by
  cases h : d.o <;> simp [defn, tok_eq, name_eq, term_eq, Write.defn, Write.bool, Write.tok, h]

end Pieces

theorem pieces_write : (pieces bk).flatMap (·.get.data.toList) = write bk := by
  simp only [pieces, List.flatMap_cons, List.flatMap_map, Task.spawn, Pieces.tok_eq, Pieces.empty_eq, Pieces.defn_eq, write]
  simp [Write.tok]
