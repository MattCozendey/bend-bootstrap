import Book.Write
import Solver.Laws
import Solver.Pieces
import Std.Data.HashMap

-- Compact
-- =======
--
-- The compact bytes of a book, which the solver's program reads (src/Solver/Program/compact.bend, Unpack.of). They are the
-- bytes that write gives, but a part of them that came before can be named by its number:
--
--   253          a part begins
--   254          the part that began last ends, and gets the next number, from 0 on
--   255 a b c d  the bytes of the part with this number, the highest byte first
--   tag b        a token, with any other tag
--
-- unpack gives the bytes of the book. It refuses a part that the reader's model (src/Book/Model.lean) does not read as one
-- item from an empty stack, a part after the first 2^23, a number of no part that has ended, a 254 with no part, and, at
-- the end, a part that has not ended or an entry that is cut. pack is the host's writer of them, and unpack_pack says that
-- unpack gives back what write gives.

open Quan Term

namespace Supersolver.Compact

-- Unpack
-- ------

-- what the next bytes are: an entry, the byte of a token, or the bytes of a number so far
inductive Mode where
  | idle
  | tag (t : UInt8)
  | ref (bs : List UInt8)

-- out: the bytes of the book so far. parts: those of each part that ended, and opens: those of each part that began and
-- has not ended, the last one first
structure St where
  out : List UInt8
  parts : List (List UInt8)
  opens : List (List UInt8)
  mode : Mode

def ROOM : Nat := 2 ^ 23

-- the bytes make one item, read from an empty stack
def one (p : List UInt8) : Bool :=
  match Read.run p [] with
  | some [_] => true
  | _ => false

def number (a b c d : UInt8) : Nat := a.toNat * 2 ^ 24 + b.toNat * 2 ^ 16 + c.toNat * 2 ^ 8 + d.toNat

-- the part i: the one with i parts before it
def part (i : Nat) : List (List UInt8) → Option (List UInt8)
  | [] => none
  | p :: rest => if i = rest.length then some p else part i rest

-- the bytes t come to the book and to each open part
def St.put (u : St) (t : List UInt8) : St := ⟨u.out ++ t, u.parts, u.opens.map (· ++ t), .idle⟩

def St.next (u : St) (x : UInt8) : Option St :=
  match u.mode with
  | .idle =>
    if x = 253 then some ⟨u.out, u.parts, [] :: u.opens, .idle⟩
    else if x = 254 then
      match u.opens with
      | p :: rest => if one p ∧ u.parts.length < ROOM then some ⟨u.out, p :: u.parts, rest, .idle⟩ else none
      | [] => none
    else if x = 255 then some ⟨u.out, u.parts, u.opens, .ref []⟩
    else some ⟨u.out, u.parts, u.opens, .tag x⟩
  | .tag t => some (u.put [t, x])
  | .ref [a, b, c] => (part (number a b c x) u.parts).map u.put
  | .ref bs => some ⟨u.out, u.parts, u.opens, .ref (bs ++ [x])⟩

def start : St := ⟨[], [], [], .idle⟩

-- the bytes of the book that the compact bytes c give
def unpack (c : List UInt8) : Option (List UInt8) :=
  match c.foldlM St.next start with
  | some ⟨out, _, [], .idle⟩ => some out
  | _ => none

-- Pack
-- ----
--
-- Each name of at least MIN_NAME bytes, and each term of at least MIN_TERM tokens, is a part where it first comes; where
-- it comes again, the number of its part. At most ROOM parts begin. src/Solver/scripts/compact.ts writes the same bytes.

def MIN_NAME : Nat := 2
def MIN_TERM : Nat := 6

-- for each term, in the order in which pack meets them: a hash, the count of its tokens and the count of its terms. Only the
-- count of tokens changes the bytes; pack is right whatever these are (unpack_pack)
structure Info where
  hashes : Array UInt64
  sizes : Array Nat
  nodes : Array Nat

-- terms: the terms of the parts, with their numbers, by hash. begun, ended: how many parts began and ended. place: that of
-- the next term in Info
structure Packer where
  out : ByteArray
  terms : Std.HashMap UInt64 (List (Term × Nat))
  names : Std.HashMap String Nat
  begun : Nat
  ended : Nat
  place : Nat

namespace Packer

-- Each one takes the packer apart, so that its bytes and tables have one owner and change in place

def tok : Packer → Nat → Packer
  | ⟨out, terms, names, b, e, p⟩, t => ⟨Pieces.tok out t.toUInt8, terms, names, b, e, p⟩
def nat : Packer → Nat → Packer
  | ⟨out, terms, names, b, e, p⟩, n => ⟨Pieces.nat out n, terms, names, b, e, p⟩
def quan : Packer → Quan → Packer
  | ⟨out, terms, names, b, e, p⟩, q => ⟨Pieces.quan out q, terms, names, b, e, p⟩
def bool (s : Packer) (b : Bool) : Packer := s.tok (if b then 10 else 9)
def plainName : Packer → String → Packer
  | ⟨out, terms, names, b, e, p⟩, k => ⟨Pieces.name out k, terms, names, b, e, p⟩
def ref : Packer → Nat → Packer
  | ⟨out, terms, names, b, e, p⟩, k => ⟨(four k).foldl ByteArray.push (out.push 255), terms, names, b, e, p⟩
def begin : Packer → Packer
  | ⟨out, terms, names, b, e, p⟩ => ⟨out.push 253, terms, names, b + 1, e, p⟩
def finish : Packer → Packer
  | ⟨out, terms, names, b, e, p⟩ => ⟨out.push 254, terms, names, b, e + 1, p⟩
def setPlace : Packer → Nat → Packer
  | ⟨out, terms, names, b, e, _⟩, p => ⟨out, terms, names, b, e, p⟩
def addName : Packer → String → Nat → Packer
  | ⟨out, terms, names, b, e, p⟩, k, i => ⟨out, terms, names.insert k i, b, e, p⟩
def addTerm : Packer → UInt64 → Term → Nat → Packer
  | ⟨out, terms, names, b, e, p⟩, h, t, i => ⟨out, terms.insert h ((t, i) :: terms.getD h []), names, b, e, p⟩

def name (s : Packer) (k : String) : Packer :=
  if k.utf8ByteSize < MIN_NAME then s.plainName k
  else match s.names[k]? with
    | some i => s.ref i
    | none =>
      if s.begun < ROOM then ((s.begin.plainName k).finish).addName k s.ended
      else s.plainName k

def nameList (s : Packer) (ks : List String) : Packer := ks.reverse.foldl (fun s k => (s.name k).tok 8) (s.tok 7)

-- body: the bytes of t, from its parts on
def wrap (info : Info) (s : Packer) (t : Term) (body : Packer → Packer) : Packer :=
  let i := s.place
  let s := s.setPlace (i + 1)
  let h := info.hashes[i]?.getD 0
  if MIN_TERM ≤ info.sizes[i]?.getD 0 then
    match (s.terms.getD h []).find? (·.1 == t) with
    | some (_, k) => (s.ref k).setPlace (i + info.nodes[i]?.getD 1)
    | none =>
      if s.begun < ROOM then
        let s1 := body s.begin
        s1.finish.addTerm h t s1.ended
      else body s
  else body s

def term (info : Info) (s : Packer) : Term → Packer
  | Var i => wrap info s (Var i) fun s => (s.nat i).tok 14
  | Ref k => wrap info s (Ref k) fun s => (s.name k).tok 15
  | Ann x T => wrap info s (Ann x T) fun s => (term info (term info s x) T).tok 16
  | Let q v f => wrap info s (Let q v f) fun s => (term info (term info (s.quan q) v) f).tok 17
  | Typ q => wrap info s (Typ q) fun s => (term info s q).tok 18
  | Term.Min a b => wrap info s (Term.Min a b) fun s => (term info (term info s a) b).tok 19
  | All q A B => wrap info s (All q A B) fun s => (term info (term info (s.quan q) A) B).tok 20
  | Lam q f => wrap info s (Lam q f) fun s => (term info (s.quan q) f).tok 21
  | App q f x => wrap info s (App q f x) fun s => (term info (term info (s.quan q) f) x).tok 22
  | Sig q A B => wrap info s (Sig q A B) fun s => (term info (term info (s.quan q) A) B).tok 23
  | Tup q a b => wrap info s (Tup q a b) fun s => (term info (term info (s.quan q) a) b).tok 24
  | Prj h => wrap info s (Prj h) fun s => (term info s h).tok 25
  | Enu ks => wrap info s (Enu ks) fun s => (s.nameList ks).tok 26
  | Lab k => wrap info s (Lab k) fun s => (s.name k).tok 27
  | Mat k h m => wrap info s (Mat k h m) fun s => (term info (term info (s.name k) h) m).tok 28
  | Efq => wrap info s Efq fun s => s.tok 29
  | Eql a b T => wrap info s (Eql a b T) fun s => (term info (term info (term info s a) b) T).tok 30
  | Rfl => wrap info s Rfl fun s => s.tok 31
  | Rwt e P f => wrap info s (Rwt e P f) fun s => (term info (term info (term info s e) P) f).tok 32

-- a def, with the token that puts it into the list of the book
def defn (info : Info) (s : Packer) (d : Def) : Packer :=
  ((((term info (term info (s.name d.k) d.T) d.v).bool d.o).tok 13).tok 12)

end Packer

def qh : Quan → UInt64
  | Q0 => 0
  | Q1 => 1
  | Q2 => 2

-- the terms of a def in the order in which pack meets them. Each one gets its place first and its numbers after its parts
partial def Info.term (info : Info) : Term → Info × UInt64 × Nat × Nat
  | t =>
    let ⟨hs, ss, ns⟩ := info
    let i := hs.size
    let info : Info := ⟨hs.push 0, ss.push 0, ns.push 0⟩
    let leaf (info : Info) (tag : Nat) (h : UInt64) (size : Nat) : Info × UInt64 × Nat × Nat :=
      let h := mixHash (hash tag) h
      let ⟨hs, ss, ns⟩ := info
      (⟨hs.set! i h, ss.set! i size, ns.set! i 1⟩, h, size, 1)
    let node (info : Info) (tag : Nat) (h0 : UInt64) (size0 : Nat) (ts : List Term) : Info × UInt64 × Nat × Nat :=
      let (info, h, size, nodes) := ts.foldl (fun (info, h, size, nodes) t =>
        let (info, h', size', nodes') := info.term t
        (info, mixHash h h', size + size', nodes + nodes')) (info, mixHash (hash tag) h0, size0 + 1, 1)
      let ⟨hs, ss, ns⟩ := info
      (⟨hs.set! i h, ss.set! i size, ns.set! i nodes⟩, h, size, nodes)
    let nameSize (k : String) := k.utf8ByteSize + 1
    match t with
    | Var n => leaf info 14 (hash n) (n + 2)
    | Ref k => leaf info 15 (hash k) (nameSize k + 1)
    | Ann x T => node info 16 0 0 [x, T]
    | Let q v f => node info 17 (qh q) 1 [v, f]
    | Typ q => node info 18 0 0 [q]
    | Term.Min a b => node info 19 0 0 [a, b]
    | All q A B => node info 20 (qh q) 1 [A, B]
    | Lam q f => node info 21 (qh q) 1 [f]
    | App q f x => node info 22 (qh q) 1 [f, x]
    | Sig q A B => node info 23 (qh q) 1 [A, B]
    | Tup q a b => node info 24 (qh q) 1 [a, b]
    | Prj h => node info 25 0 0 [h]
    | Enu ks => leaf info 26 (hash ks) (ks.foldl (fun n k => n + nameSize k + 1) 1 + 1)
    | Lab k => leaf info 27 (hash k) (nameSize k + 1)
    | Mat k h m => node info 28 (hash k) (nameSize k) [h, m]
    | Efq => leaf info 29 0 1
    | Eql a b T => node info 30 0 0 [a, b, T]
    | Rfl => leaf info 31 0 1
    | Rwt e P f => node info 32 0 0 [e, P, f]

def Info.of (bk : Book) : Info :=
  bk.defs.reverse.foldl (fun info d => ((info.term d.T).1.term d.v).1) ⟨#[], #[], #[]⟩

def Packer.start : Packer := ⟨Pieces.tok .empty 11, {}, {}, 0, 0, 0⟩

-- the compact bytes of the book, with these numbers of its terms
def packWith (info : Info) (bk : Book) : ByteArray := (bk.defs.reverse.foldl (Packer.defn info) Packer.start).out

def pack (bk : Book) : ByteArray := packWith (Info.of bk) bk

-- Facts
-- -----

-- tokens whose tags are no entry of their own
def Plain (bs : List UInt8) : Prop := ∃ ps : List (UInt8 × UInt8), (∀ p ∈ ps, p.1.toNat < 253) ∧ bs = ps.flatMap fun p => [p.1, p.2]

theorem plain_nil : Plain [] := ⟨[], by simp, rfl⟩

theorem plain_app (ha : Plain a) (hb : Plain b) : Plain (a ++ b) := by
  obtain ⟨ps, hp, rfl⟩ := ha
  obtain ⟨qs, hq, rfl⟩ := hb
  exact ⟨ps ++ qs, fun p h => (List.mem_append.1 h).elim (hp p) (hq p), by simp⟩

theorem plain_tok (h : t < 253) : Plain (Write.tok t a) :=
  ⟨[(t.toUInt8, a)], by simp [Nat.toUInt8]; omega, by simp [Write.tok]⟩

theorem plain_flatMap {l : List α} {f : α → List UInt8} (h : ∀ x ∈ l, Plain (f x)) : Plain (l.flatMap f) := by
  induction l with
  | nil => exact plain_nil
  | cons x l ih => rw [List.flatMap_cons]; exact plain_app (h x (.head _)) (ih fun y hy => h y (.tail _ hy))

theorem plain_nat : Plain (Write.nat n) := by
  induction n with
  | zero => exact plain_tok (by omega)
  | succ n ih => exact plain_app ih (plain_tok (by omega))

theorem plain_quan : Plain (Write.quan q) := by cases q <;> exact plain_tok (by omega)

theorem plain_name : Plain (Write.name k) := plain_app (plain_tok (by omega)) (plain_flatMap fun _ _ => plain_tok (by omega))

theorem plain_fold' : ∀ (ps : List (UInt8 × UInt8)) (u : St), (∀ p ∈ ps, p.1.toNat < 253) → u.mode = .idle →
    (ps.flatMap fun p => [p.1, p.2]).foldlM St.next u = some (u.put (ps.flatMap fun p => [p.1, p.2]))
  | [], ⟨out, parts, opens, mode⟩, _, hu => by simp only at hu; subst hu; simp [St.put]
  | (t, a) :: ps, ⟨out, parts, opens, mode⟩, hp, hu => by
    have ht : t.toNat < 253 := hp _ (.head _)
    have h1 : t ≠ 253 := fun e => by subst e; simp at ht
    have h2 : t ≠ 254 := fun e => by subst e; simp at ht
    have h3 : t ≠ 255 := fun e => by subst e; simp at ht
    simp only at hu
    subst hu
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.foldlM_cons, St.next, h1, h2, h3, ite_false,
      Option.bind_eq_bind, Option.bind_some, St.put]
    rw [plain_fold' ps _ (fun p h => hp p (.tail _ h)) rfl]
    simp [St.put, List.append_assoc, Function.comp_def]

-- plain tokens come to the book and to each open part
theorem plain_fold (h : Plain bs) (hu : u.mode = .idle) : bs.foldlM St.next u = some (u.put bs) := by
  obtain ⟨ps, hp, rfl⟩ := h
  exact plain_fold' ps u hp hu

-- the packer s has written the bytes that took unpack to u. Each part that it knows is there
structure Inv (s : Packer) (u : St) : Prop where
  idle : u.mode = .idle
  count : u.parts.length = s.ended
  opens : s.ended + u.opens.length = s.begun
  room : s.begun ≤ ROOM
  terms : ∀ h t k, (t, k) ∈ s.terms.getD h [] → k < s.ended ∧ part k u.parts = some (Write.term t)
  names : ∀ k i, s.names[k]? = some i → i < s.ended ∧ part i u.parts = some (Write.name k)

-- from s to s', the packer writes bytes that give the bytes text, to the book and to each open part
def Emits (s s' : Packer) (text : List UInt8) : Prop :=
  ∃ e, s'.out.data.toList = s.out.data.toList ++ e ∧ ∀ u, Inv s u → ∃ u', e.foldlM St.next u = some u' ∧
    u'.out = u.out ++ text ∧ u'.opens = u.opens.map (· ++ text) ∧ Inv s' u'

theorem emits_trans (h1 : Emits s s1 a) (h2 : Emits s1 s2 b) : Emits s s2 (a ++ b) := by
  obtain ⟨e1, o1, f1⟩ := h1
  obtain ⟨e2, o2, f2⟩ := h2
  refine ⟨e1 ++ e2, by rw [o2, o1, List.append_assoc], fun u hu => ?_⟩
  obtain ⟨u1, g1, out1, op1, i1⟩ := f1 u hu
  obtain ⟨u2, g2, out2, op2, i2⟩ := f2 u1 i1
  refine ⟨u2, by rw [List.foldlM_append, g1]; exact g2, by rw [out2, out1, List.append_assoc], ?_, i2⟩
  rw [op2, op1, List.map_map]
  congr 1; funext x; simp [List.append_assoc]

theorem inv_put (h : Inv s u) (e : s'.terms = s.terms) (n : s'.names = s.names) (b : s'.begun = s.begun) (d : s'.ended = s.ended) :
    Inv s' (u.put t) where
  idle := rfl
  count := by rw [d]; exact h.count
  opens := by rw [d, b]; simpa [St.put] using h.opens
  room := by rw [b]; exact h.room
  terms := by rw [e, d]; exact h.terms
  names := by rw [n, d]; exact h.names

-- plain bytes, and the packer only wrote them
theorem emits_plain (hp : Plain bs) (o : s'.out.data.toList = s.out.data.toList ++ bs) (e : s'.terms = s.terms) (n : s'.names = s.names)
    (b : s'.begun = s.begun) (d : s'.ended = s.ended) : Emits s s' bs :=
  ⟨bs, o, fun u hu => ⟨u.put bs, plain_fold hp hu.idle, rfl, rfl, inv_put hu e n b d⟩⟩

theorem emits_tok (h : t < 253) : Emits s (s.tok t) (Write.tok t) :=
  emits_plain (plain_tok h) (by simp [Packer.tok, Pieces.tok_eq, Write.tok]) rfl rfl rfl rfl

theorem emits_nat : Emits s (s.nat n) (Write.nat n) := emits_plain plain_nat Pieces.nat_eq rfl rfl rfl rfl
theorem emits_quan : Emits s (s.quan q) (Write.quan q) := emits_plain plain_quan Pieces.quan_eq rfl rfl rfl rfl
theorem emits_plainName : Emits s (s.plainName k) (Write.name k) := emits_plain plain_name Pieces.name_eq rfl rfl rfl rfl

theorem emits_bool : Emits s (s.bool o) (Write.bool o) := by
  cases o
  · exact emits_tok (t := 9) (by omega)
  · exact emits_tok (t := 10) (by omega)

theorem number_four (h : k < 2 ^ 32) : number (UInt8.ofNat (k / 2 ^ 24)) (UInt8.ofNat (k / 2 ^ 16)) (UInt8.ofNat (k / 2 ^ 8)) (UInt8.ofNat k) = k := by
  simp only [number, UInt8.toNat_ofNat']
  omega

theorem push_foldl {l : List UInt8} {b : ByteArray} : (l.foldl ByteArray.push b).data.toList = b.data.toList ++ l := by
  induction l generalizing b with
  | nil => simp
  | cons x l ih => rw [List.foldl_cons, ih]; simp [ByteArray.push]

-- the number of a part that is there
theorem emits_ref (hk : ∀ u, Inv s u → k < s.ended ∧ part k u.parts = some text) : Emits s (s.ref k) text := by
  refine ⟨255 :: four k, by simp [Packer.ref, push_foldl, ByteArray.push], fun u hu => ?_⟩
  obtain ⟨lt, hp⟩ := hk u hu
  have k32 : k < 2 ^ 32 := by have := hu.opens; have := hu.room; simp [ROOM] at *; omega
  obtain ⟨out, parts, opens, mode⟩ := u
  have hm := hu.idle
  simp only at hm
  subst hm
  refine ⟨St.put ⟨out, parts, opens, .idle⟩ text, ?_, rfl, rfl, ?_⟩
  rotate_left
  · exact inv_put hu rfl rfl rfl rfl
  simp only [four, List.foldlM_cons, List.foldlM_nil, St.next, Option.bind_eq_bind, Option.bind_some, ite_false,
    show (255 : UInt8) ≠ 253 by decide, show (255 : UInt8) ≠ 254 by decide, ite_true, List.nil_append, List.cons_append]
  rw [number_four k32]
  simp only at hp
  simp [hp]
  rfl

-- a part ends with one item: it comes to the parts, at the number ended
theorem emits_part (hr : s.begun < ROOM) (ho : one text = true) (hb : Emits s.begin s1 text) :
    ∃ e, s1.finish.out.data.toList = s.out.data.toList ++ e ∧ ∀ u, Inv s u → ∃ u', e.foldlM St.next u = some u' ∧
      u'.out = u.out ++ text ∧ u'.opens = u.opens.map (· ++ text) ∧ Inv s1.finish u' ∧ part s1.ended u'.parts = some text ∧
      ∀ k (r : List UInt8), k < s1.ended → part k u'.parts = some r → part k u'.parts.tail = some r := by
  obtain ⟨e, o, f⟩ := hb
  refine ⟨253 :: (e ++ [254]), ?_, fun u hu => ?_⟩
  · simp only [Packer.finish, Packer.begin, ByteArray.push] at o ⊢; simp [o]
  obtain ⟨out, parts, opens, mode⟩ := u
  have hm := hu.idle
  simp only at hm
  subst hm
  have ob : s.begin.ended + ([] :: opens).length = s.begin.begun := by
    have h := hu.opens
    simp only at h
    simp only [Packer.begin, List.length_cons]
    omega
  have rb : s.begin.begun ≤ ROOM := by simp only [Packer.begin]; omega
  have hb : Inv s.begin ⟨out, parts, [] :: opens, .idle⟩ := ⟨rfl, hu.count, ob, rb, hu.terms, hu.names⟩
  obtain ⟨⟨out1, parts1, opens1, mode1⟩, g1, out1e, op1, i1⟩ := f _ hb
  simp only at out1e op1
  have hm1 := i1.idle
  simp only at hm1
  subst hm1
  simp only [List.map_cons, List.nil_append] at op1
  subst op1
  have hlen : parts1.length < ROOM := by
    have := i1.opens; have := i1.room; have := i1.count; simp at *; omega
  refine ⟨⟨out1, text :: parts1, opens.map (· ++ text), .idle⟩, ?_, out1e, rfl, ?_, ?_, ?_⟩
  · simp only [List.foldlM_cons, St.next, ite_true, Option.bind_eq_bind, Option.bind_some, List.foldlM_append, g1,
      List.foldlM_nil, show (254 : UInt8) ≠ 253 by decide, ite_false, ho, hlen, and_self]
    rfl
  · have c2 : (text :: parts1).length = s1.finish.ended := by simp [Packer.finish, i1.count]
    have o2 : s1.finish.ended + (opens.map (· ++ text)).length = s1.finish.begun := by
      have h := i1.opens
      simp only [List.length_map, List.length_cons] at h
      simp only [Packer.finish, List.length_map]
      omega
    refine ⟨rfl, c2, o2, i1.room, ?_, ?_⟩
    · intro h t k m
      obtain ⟨lt, hp⟩ := i1.terms h t k m
      exact ⟨by simp [Packer.finish]; omega, by simp [part, show k ≠ parts1.length by rw [i1.count]; omega, hp]⟩
    · intro k i m
      obtain ⟨lt, hp⟩ := i1.names k i m
      exact ⟨by simp [Packer.finish]; omega, by simp [part, show i ≠ parts1.length by rw [i1.count]; omega, hp]⟩
  · have := i1.count
    show part s1.ended (text :: parts1) = some text
    simp only [part]
    simp [this]
  · intro k r lt hp
    simpa [part, show k ≠ parts1.length by rw [i1.count]; omega] using hp

theorem one_term : one (Write.term t) = true := by
  have := run_term (t := t) (ys := []) (s := [])
  simp only [List.append_nil] at this
  simp [one, this, Read.run]

theorem one_name : one (Write.name k) = true := by
  have := run_name (k := k) (ys := []) (s := [])
  simp only [List.append_nil] at this
  simp [one, this, Read.run]

theorem addName_ended (s : Packer) : (s.addName k i).ended = s.ended := by cases s; rfl
theorem addTerm_ended (s : Packer) : (s.addTerm h t i).ended = s.ended := by cases s; rfl
theorem finish_ended (s : Packer) : s.finish.ended = s.ended + 1 := by cases s; rfl
theorem begin_ended (s : Packer) : s.begin.ended = s.ended := by cases s; rfl
theorem plainName_ended (s : Packer) : (s.plainName k).ended = s.ended := by cases s; rfl
theorem addName_names (s : Packer) : (s.addName k i).names = s.names.insert k i := by cases s; rfl
theorem addTerm_terms (s : Packer) : (s.addTerm h t i).terms = s.terms.insert h ((t, i) :: s.terms.getD h []) := by cases s; rfl

theorem emits_name : Emits s (s.name k) (Write.name k) := by
  unfold Packer.name
  split
  · exact emits_plainName
  · split
    · rename_i i hi
      exact emits_ref fun u hu => hu.names k i hi
    · rename_i hn
      split
      · rename_i hr
        obtain ⟨e, o, f⟩ := emits_part (s1 := s.begin.plainName k) hr one_name emits_plainName
        refine ⟨e, o, fun u hu => ?_⟩
        obtain ⟨u', g, out', op', i', hp, keep⟩ := f u hu
        refine ⟨u', g, out', op', { i' with names := fun k' i m => ?_ }⟩
        simp only [addName_names, Std.HashMap.getElem?_insert] at m
        split at m
        · rename_i ek
          simp only [beq_iff_eq] at ek
          subst ek
          cases m
          exact ⟨by simp [addName_ended, finish_ended, plainName_ended, begin_ended], hp⟩
        · exact i'.names k' i m
      · exact emits_plainName

theorem emits_names : ∀ (l : List String) (s : Packer), Emits s (l.foldl (fun s k => (s.name k).tok 8) s) (l.flatMap (Write.name · ++ Write.tok 8))
  | [], s => ⟨[], by simp, fun u hu => ⟨u, rfl, by simp, by simp, hu⟩⟩
  | k :: l, s => by
    rw [List.foldl_cons, List.flatMap_cons]
    exact emits_trans (emits_trans emits_name (emits_tok (by omega))) (emits_names l _)

theorem emits_nameList : Emits s (s.nameList ks) (Write.names ks) :=
  emits_trans (emits_tok (by omega)) (emits_names ks.reverse _)

-- the place in Info is no part of what is written
theorem inv_place (h : Inv s u) : Inv { s with place := p } u := ⟨h.idle, h.count, h.opens, h.room, h.terms, h.names⟩
theorem inv_unplace (h : Inv { s with place := p } u) : Inv s u := ⟨h.idle, h.count, h.opens, h.room, h.terms, h.names⟩

theorem emits_from (h : Emits { s with place := p } s' text) : Emits s s' text := by
  obtain ⟨e, o, f⟩ := h
  exact ⟨e, o, fun u hu => f u (inv_place hu)⟩

theorem emits_place (h : Emits s s' text) : Emits s { s' with place := p } text := by
  obtain ⟨e, o, f⟩ := h
  exact ⟨e, o, fun u hu => by obtain ⟨u', g, a, b, c⟩ := f u hu; exact ⟨u', g, a, b, c.idle, c.count, c.opens, c.room, c.terms, c.names⟩⟩

theorem emits_wrap (hb : ∀ s0, Emits s0 (body s0) (Write.term t)) : Emits s (Packer.wrap info s t body) (Write.term t) := by
  unfold Packer.wrap
  dsimp only
  split
  · split
    · rename_i t' k hf
      have heq : t' = t := by simpa using List.find?_some hf
      subst heq
      have hm := List.mem_of_find?_eq_some hf
      exact emits_place (emits_from (emits_ref (s := { s with place := s.place + 1 }) fun u hu => hu.terms _ t' k hm))
    · split
      · rename_i hr
        obtain ⟨e, o, f⟩ := emits_part (s := { s with place := s.place + 1 }) hr one_term (hb _)
        refine ⟨e, o, fun u hu => ?_⟩
        obtain ⟨u', g, out', op', i', hp, keep⟩ := f u (inv_place hu)
        refine ⟨u', g, out', op', { i' with terms := fun h t2 k m => ?_ }⟩
        simp only [addTerm_terms, Std.HashMap.getD_insert] at m
        split at m
        · rename_i ek
          have e3 := beq_iff_eq.1 ek
          subst e3
          rcases List.mem_cons.1 m with e2 | m
          · cases e2
            exact ⟨by simp [addTerm_ended, finish_ended], hp⟩
          · exact i'.terms _ t2 k m
        · exact i'.terms h t2 k m
      · exact emits_from (hb _)
  · exact emits_from (hb _)

theorem emits_term (info : Info) : ∀ (t : Term) (s : Packer), Emits s (Packer.term info s t) (Write.term t) := by
  intro t
  induction t with
  | Var i =>
    intro s
    refine emits_wrap fun s0 => ?_
    exact emits_trans emits_nat (emits_tok (by omega))
  | Ref k =>
    intro s
    refine emits_wrap fun s0 => ?_
    exact emits_trans emits_name (emits_tok (by omega))
  | Ann x T ihx ihT =>
    intro s
    refine emits_wrap fun s0 => ?_
    simpa [Write.term, List.append_assoc] using emits_trans (ihx s0) (emits_trans (ihT _) (emits_tok (by omega)))
  | Let q v f ihv ihf =>
    intro s
    refine emits_wrap fun s0 => ?_
    simpa [Write.term, List.append_assoc] using emits_trans emits_quan (emits_trans (ihv _) (emits_trans (ihf _) (emits_tok (by omega))))
  | Typ q ih =>
    intro s
    refine emits_wrap fun s0 => ?_
    simpa [Write.term] using emits_trans (ih s0) (emits_tok (by omega))
  | Min a b iha ihb =>
    intro s
    refine emits_wrap fun s0 => ?_
    simpa [Write.term, List.append_assoc] using emits_trans (iha s0) (emits_trans (ihb _) (emits_tok (by omega)))
  | All q A B ihA ihB =>
    intro s
    refine emits_wrap fun s0 => ?_
    simpa [Write.term, List.append_assoc] using emits_trans emits_quan (emits_trans (ihA _) (emits_trans (ihB _) (emits_tok (by omega))))
  | Lam q f ih =>
    intro s
    refine emits_wrap fun s0 => ?_
    simpa [Write.term, List.append_assoc] using emits_trans emits_quan (emits_trans (ih _) (emits_tok (by omega)))
  | App q f x ihf ihx =>
    intro s
    refine emits_wrap fun s0 => ?_
    simpa [Write.term, List.append_assoc] using emits_trans emits_quan (emits_trans (ihf _) (emits_trans (ihx _) (emits_tok (by omega))))
  | Sig q A B ihA ihB =>
    intro s
    refine emits_wrap fun s0 => ?_
    simpa [Write.term, List.append_assoc] using emits_trans emits_quan (emits_trans (ihA _) (emits_trans (ihB _) (emits_tok (by omega))))
  | Tup q a b iha ihb =>
    intro s
    refine emits_wrap fun s0 => ?_
    simpa [Write.term, List.append_assoc] using emits_trans emits_quan (emits_trans (iha _) (emits_trans (ihb _) (emits_tok (by omega))))
  | Prj h ih =>
    intro s
    refine emits_wrap fun s0 => ?_
    simpa [Write.term] using emits_trans (ih s0) (emits_tok (by omega))
  | Enu ks =>
    intro s
    refine emits_wrap fun s0 => ?_
    simpa [Write.term] using emits_trans emits_nameList (emits_tok (by omega))
  | Lab k =>
    intro s
    refine emits_wrap fun s0 => ?_
    simpa [Write.term] using emits_trans emits_name (emits_tok (by omega))
  | Mat k h m ihh ihm =>
    intro s
    refine emits_wrap fun s0 => ?_
    simpa [Write.term, List.append_assoc] using emits_trans emits_name (emits_trans (ihh _) (emits_trans (ihm _) (emits_tok (by omega))))
  | Efq =>
    intro s
    refine emits_wrap fun s0 => ?_
    exact emits_tok (by omega)
  | Eql a b T iha ihb ihT =>
    intro s
    refine emits_wrap fun s0 => ?_
    simpa [Write.term, List.append_assoc] using emits_trans (iha s0) (emits_trans (ihb _) (emits_trans (ihT _) (emits_tok (by omega))))
  | Rfl =>
    intro s
    refine emits_wrap fun s0 => ?_
    exact emits_tok (by omega)
  | Rwt e P f ihe ihP ihf =>
    intro s
    refine emits_wrap fun s0 => ?_
    simpa [Write.term, List.append_assoc] using emits_trans (ihe s0) (emits_trans (ihP _) (emits_trans (ihf _) (emits_tok (by omega))))

theorem emits_defn : Emits s (Packer.defn info s d) (Write.defn d ++ Write.tok 12) := by
  simpa [Packer.defn, Write.defn, List.append_assoc] using
    emits_trans emits_name (emits_trans (emits_term info _ _) (emits_trans (emits_term info _ _) (emits_trans emits_bool (emits_trans (emits_tok (by omega)) (emits_tok (by omega))))))

theorem emits_defs : ∀ (l : List Def) (s : Packer), Emits s (l.foldl (Packer.defn info) s) (l.flatMap (Write.defn · ++ Write.tok 12))
  | [], s => ⟨[], by simp, fun u hu => ⟨u, rfl, by simp, by simp, hu⟩⟩
  | d :: l, s => by
    rw [List.foldl_cons, List.flatMap_cons]
    exact emits_trans emits_defn (emits_defs l _)

-- unpack gives back the bytes that write gives, whatever the numbers of the terms are
theorem unpack_packWith : unpack (packWith info bk).data.toList = some (write bk) := by
  let s0 : Packer := ⟨.empty, {}, {}, 0, 0, 0⟩
  have hs : Packer.start = s0.tok 11 := rfl
  obtain ⟨e, o, f⟩ := emits_trans (emits_tok (s := s0) (t := 11) (by omega)) (emits_defs (info := info) bk.defs.reverse (s0.tok 11))
  have h0 : Inv s0 start := ⟨rfl, rfl, rfl, Nat.zero_le _, by simp [s0], by simp [s0]⟩
  obtain ⟨⟨out, parts, opens, mode⟩, g, out', op', i'⟩ := f start h0
  have hm := i'.idle
  simp only at hm out' op'
  subst hm
  simp only [start, List.nil_append, List.map_nil] at out' op'
  subst out' op'
  rw [packWith, hs, o]
  change unpack ([] ++ e) = some (write bk)
  simp only [List.nil_append, unpack, g, write]

theorem unpack_pack : unpack (pack bk).data.toList = some (write bk) := unpack_packWith

end Supersolver.Compact
