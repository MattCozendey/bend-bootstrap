import Solver.Laws
import Solver.Compact
import Shared.DataForm

-- Whole
-- =====
--
-- The law of the solver's program in Lean, as a statement: any number of its sessions, each sent the same book, found each
-- def of it, so the book is right. The bytes of a command are those of protocol.bend, the bytes of a reply those of reply.bend.

open Quan Term

namespace Supersolver

-- Commands
-- --------

def beginBook : List UInt8 := [73]
def moreBook (bs : List UInt8) : List UInt8 := 66 :: bs

-- the book is whole, and these are the names of its holes
def openBook (fuel : Nat) (holes : List String) : List UInt8 :=
  79 :: (four fuel ++ write (Book.of [⟨"", Enu holes, Efq, false⟩]))

-- the names of a claim and of a tag are one byte
def byteName (n : Nat) : String := String.singleton (Char.ofNat n)

-- one question: each of these defs is proven, and nothing else is asked
def askNames (ks : List String) : List Def :=
  ⟨"", Enu [byteName 0], Efq, false⟩ :: ks.map fun k => ⟨k, Enu [byteName 0, byteName 1], Efq, false⟩

def askBatch (batch : List (List String)) : List UInt8 := 81 :: 0 :: write (Book.of (batch.flatMap askNames))

def askPage (fuel answers witnesses cores keys : Nat) : List UInt8 :=
  80 :: (four fuel ++ four answers ++ four witnesses ++ four cores ++ four keys)

-- Edits
-- -----
--
-- What an edit makes of the defs and of the names of the holes, as Sl.Instance.change (src/Solver/Core/solver_laws.bend) does

-- d in the place of the first def of its name, or as a new last def
def swapDef (d : Def) : List Def → List Def
  | [] => [d]
  | old :: ds => if old.k = d.k then d :: ds else old :: swapDef d ds

-- the same, but when two or more defs have the name of d, d is one more def at the end: such a name is never found
def putDef (d : Def) (ds : List Def) : List Def := if 1 < ds.countP (·.k == d.k) then ds ++ [d] else swapDef d ds

-- d right before the first def of the name k, or as a new last def
def beforeDef (d : Def) (k : String) : List Def → List Def
  | [] => [d]
  | old :: ds => if old.k = k then d :: old :: ds else old :: beforeDef d k ds

inductive Edit
  -- the def takes the place of the one of its name, or it comes at the end. It is a hole or not
  | put (d : Def) (hole : Bool)
  -- the new def comes before the def k. When the book has a def of its name, this is put
  | before (d : Def) (k : String) (hole : Bool)
  | drop (k : String)

def Edit.defs (ds : List Def) : Edit → List Def
  | put d _ => putDef d ds
  | before d k _ => if ds.countP (·.k == d.k) = 0 then beforeDef d k ds else putDef d ds
  | drop k => ds.filter (·.k ≠ k)

-- a new hole is the last one, also when it was a hole before
def Edit.holes (ks : List String) : Edit → List String
  | put d hole | before d _ hole => ks.filter (· ≠ d.k) ++ if hole then [d.k] else []
  | drop k => ks.filter (· ≠ k)

def Edit.bytes : Edit → List UInt8
  | put d hole => 69 :: write (Book.of [⟨"", Enu [], Efq, hole⟩, d])
  | before d k hole => 69 :: write (Book.of [⟨"", Enu [k], Efq, hole⟩, d])
  | drop k => 69 :: write (Book.of [⟨"", Enu [k], Efq, false⟩])

-- a command after the book is whole: an edit, or any other one (questions and pages too), which leaves the book as it is.
-- Only the letters I, 73, and E, 69, can change the book
inductive Act
  | edit (e : Edit)
  | other (c : List UInt8) (h : c.head? ≠ some 73 ∧ c.head? ≠ some 69)

def Act.bytes : Act → List UInt8
  | edit e => e.bytes
  | other c _ => c

-- the defs and the names of the holes after the act
def Act.on (x : List Def × List String) : Act → List Def × List String
  | edit e => (e.defs x.1, e.holes x.2)
  | other _ _ => x

-- Replies
-- -------

-- a list in a reply: the items before, then the last item
def listTerm (xs : List Term) : Term := xs.foldl Min Efq

-- a row of six bytes, with its verdict, its kind and its position
def rowBytes (r : UInt8 × UInt8 × Nat) : List UInt8 := r.1 :: r.2.1 :: four r.2.2

-- the reply has a found for the question p, and these are the bodies for the holes in one of its worlds. Kind 1 has no
-- bodies. Kind 2 has its worlds in the type of its def of the book, which has one def for each row of kind 2 or 3, the last row first
def Finds (r : List UInt8) (p : Nat) (bodies : List Term) : Prop :=
  ∃ done left before kind after ds, p < 2 ^ 32 ∧ (∀ x ∈ before ++ after, x.1 ≠ 0) ∧
    r = done :: (four left ++ (before ++ (49, kind, p) :: after).flatMap rowBytes ++ List.replicate 6 0 ++ write (Book.of ds)) ∧
    (kind = 1 ∧ bodies = [] ∨
      kind = 2 ∧ ∃ (d : Def) (ws : List (List Term)), ds.reverse[(before.filter fun x => 2 ≤ x.2.1).length]? = some d ∧ d.T = listTerm (ws.map listTerm) ∧ bodies ∈ ws)

-- The law
-- -------

-- In some session of the module w, the host sent the compact bytes of a book (Compact.unpack gives the bytes that write
-- gives for it, src/Solver/Compact.lean), in any pieces, with its holes, and then any acts. The
-- edits among them made of it the book bk, with these holes. Then the host asked for the questions of a batch, and one of its
-- pages has a found, with these bodies, for a question that asks for the def k. Any commands can stand before the book, and
-- after the page. With no acts, bk and holes are what was sent
def FoundIn (B : Book) (w : List UInt8) (bk : Book) (holes : List String) (bodies : List Term) (k : String) : Prop :=
  ∃ (first pieces : List (List UInt8)) (fuel : Nat) (sent : Book) (sentHoles : List String) (acts : List Act) (batch : List (List String))
      (pages : List (List UInt8)) (page : List UInt8) (after rs : List (List UInt8)) (r : List UInt8) (p : Nat) (names : List String),
    let before := first ++ beginBook :: pieces.map moreBook ++ openBook fuel sentHoles :: acts.map Act.bytes ++ askBatch batch :: pages
    Serves B w (before ++ page :: after) rs ∧ (∀ c ∈ page :: pages, ∃ f a n m l, c = askPage f a n m l) ∧
      Compact.unpack pieces.flatten = some (write sent) ∧ acts.foldl Act.on (sent.defs, sentHoles) = (bk.defs, holes) ∧
      rs[before.length]? = some r ∧ Finds r p bodies ∧ batch[p]? = some names ∧ k ∈ names

-- The whole book. When each def of it is found, from any sessions, all with the same bodies for the holes, then the book with
-- these bodies has no name twice, and is well typed and live. With no holes it is bk itself (fill_nil)
def found_whole_statement (missing : Book → Book → List String) : Prop :=
  ∀ (B S : Book) (w : List UInt8), Book.Sound B → Trusted.missing B = [] → missing B (prune S) = [] → Compiled B S w →
    ∀ (bk : Book) (holes : List String) (bodies : List Term), (∀ d ∈ bk.defs, FoundIn B w bk holes bodies d.k) →
      ((fill bk holes bodies).defs.map (·.k)).Nodup ∧ Book.WellTyped (fill bk holes bodies) ∧ Book.Live (fill bk holes bodies)

end Supersolver
