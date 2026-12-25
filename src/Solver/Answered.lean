import Solver.Laws

-- Answered
-- ========
--
-- The law of the solver's program with commands (src/Solver/Core/serve.bend), as a statement: Sessions.lean proves it.
-- A question to the program of one question (found_book) must hold the whole book, and that is too much memory for
-- a book as large as main.bend's. This program takes the book in pieces, and any number of its sessions can share the defs.

open Quan Term

namespace Supersolver

-- a number as four bytes, the highest first; and the command C: check count defs from the index start on
def four (n : Nat) : List UInt8 := [UInt8.ofNat (n / 2 ^ 24), UInt8.ofNat (n / 2 ^ 16), UInt8.ofNat (n / 2 ^ 8), UInt8.ofNat n]
def askDefs (start count : Nat) : List UInt8 := 67 :: (four start ++ four count)

-- the bytes of the book after the request q: I begins a new book, B gives more of it, no other request changes it
def sentAfter (bs : List UInt8) : List UInt8 → List UInt8
  | 73 :: _ => []
  | 66 :: more => bs ++ more
  | _ => bs

def sentBook (qs : List (List UInt8)) : List UInt8 := qs.foldl sentAfter []

-- in some session of the module w, the host sent the bytes of bk, in any pieces, and then asked for some defs, and the
-- reply has the letter 1 for the def with the index i: three numbers come first in it. Any other requests can stand
-- before and after
def Answered (B : Book) (w : List UInt8) (bk : Book) (i : Nat) : Prop :=
  ∃ before after start count rs r j, Serves B w (before ++ askDefs start count :: after) rs ∧
    sentBook before = write bk ∧ rs[before.length]? = some r ∧ r[12 + j]? = some 49 ∧ i = (start + j) % 2 ^ 32

-- Law 3, the whole book from many sessions. When each def has such an answer, from any sessions, then the book has no
-- name twice, and is well typed and live
def found_sessions_statement (missing : Book → Book → List String) : Prop :=
  ∀ (B S : Book) (w : List UInt8), Book.Sound B → Trusted.missing B = [] → missing B (prune S) = [] → Compiled B S w →
    ∀ bk : Book, (∀ i < bk.defs.length, Answered B w bk i) →
      (bk.defs.map (·.k)).Nodup ∧ Book.WellTyped bk ∧ Book.Live bk

end Supersolver
