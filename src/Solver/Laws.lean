import Book.Prune
import Joining

-- Laws
-- ====
--
-- What the Lean laws of the solver speak of, and the laws of what its two types say: a proof of Proven or of Counter
-- (src/Solver/spec.bend) is right in the kernel's theory. Each one is a Prop with the name of its theorem and
-- `_statement`, so no axiom and no sorry stands for a proof. Proved.lean proves proven_is_well_typed;
-- counter_has_no_proof has no proof. The law of the solver's program is in Whole.lean.
--
-- B is a book that holds the Lean version of the defs that Proven and Counter of
-- src/Solver/spec.bend need, under the names of one book (src/Shared/Code.lean). No Generated/ has
-- that version yet, so a statement takes it as solverVersion. src/Shared/scripts/Defs.lean writes it:
--
--   bend src/Solver/spec.bend -o <spec.bendtt>
--   BOOK=<spec.bendtt> NAME=solverVersion SOURCE=src/Solver/spec.bend OUTPUT=<file.lean> \
--     ROOTS=Proven,Counter STRIP=<the prefix of each file that spec.bend imports> \
--     lake lean src/Shared/scripts/Defs.lean
--
-- A book that the solver takes as data is a Lean list of defs ds, a name is a String k and a
-- statement is a Term T: the data is their form (src/Shared/DataForm.lean).

open Quan Term

namespace Solver

-- Proven<ds, k>
def provenOf (ds : List Def) (k : String) : Term :=
  App Q0 (App Q0 (Ref "Proven") (Form.defs ds)) (Form.name k)

-- Counter<ds, T>
def counterOf (ds : List Def) (T : Term) : Term :=
  App Q0 (App Q0 (Ref "Counter") (Form.defs ds)) (Form.term T)

-- the book that Defs.keep(ds, ks) is the data of: the defs of ds whose names are in ks, in their order
def keep (ds : List Def) (ks : List String) : Book := Book.keep (ks.contains ·) (Book.of ds)

end Solver

open Solver

-- the def k of the book is well typed and live, as Book.WellTyped and Book.Live ask of each def: the first def of its
-- name is at the index i, its type is a type, its closed body has it, and its case tree passed the live check at i
def DefRight (bk : Book) (k : String) : Prop :=
  ∃ i d, Book.index bk k = some i ∧ Book.get bk k = some d ∧
    Typed bk [] d.T T1 ∧ Typed bk [] d.v d.T ∧ Term.Closed d.v ∧ Term.tree ⟨bk, i, [], [], []⟩ [] d.v = true

-- a proven def is well typed and live in Lean's theory, in the book ds itself. The defs that it names may not be
def proven_is_well_typed_statement (solverVersion : List Def) : Prop :=
  ∀ (B : Book) (p : Term) (ds : List Def) (k : String),
    Book.WellTyped B ∧ Book.Live B → Contains B solverVersion → Has B p (provenOf ds k) → DefRight (Book.of ds) k

-- a counterexample means that no proof exists, in Lean's theory: no well typed, live book that has
-- the kept defs has a proof of T
def counter_has_no_proof_statement (solverVersion : List Def) : Prop :=
  ∀ (B : Book) (p : Term) (ds : List Def) (T : Term),
    Book.WellTyped B ∧ Book.Live B → Contains B solverVersion → Has B p (counterOf ds T) →
    ∃ ks, ∀ C, Book.WellTyped C → Book.Live C →
      (∀ k d, Book.get (keep ds ks) k = some d → Book.get C k = some d) →
      ¬ ∃ q, Has C q T

-- What the law of the program speaks of
-- -------------------------------------

namespace Supersolver

-- the defs, where each open one has the body that the answer gives it, in the order of the names
def fillDef (holes : List String) (bodies : List Term) (d : Def) : Def :=
  match (holes.zip bodies).lookup d.k with
  | some v => { d with v := v }
  | none => d

def fill (bk : Book) (holes : List String) (bodies : List Term) : Book :=
  Book.of (bk.defs.map (fillDef holes bodies))

-- the book with only the defs whose names are in ks, in their order
def part (bk : Book) (ks : List String) : Book := bk.keep (ks.contains ·)

-- w is the module that our proven compiler writes for the solver's book S
def Compiled (B S : Book) (w : List UInt8) : Prop :=
  ∃ fuel wc k f e, interp B fuel (write (prune B)) = some (wc, k) ∧
    Runs B (wasmRun f wc (write (prune S)) e) (resultOf w)

-- a number as four bytes, the highest first
def four (n : Nat) : List UInt8 := [UInt8.ofNat (n / 2 ^ 24), UInt8.ofNat (n / 2 ^ 16), UInt8.ofNat (n / 2 ^ 8), UInt8.ofNat n]

-- nothing to fill leaves the book as it is
theorem fill_nil : fill bk [] bodies = bk := by
  obtain ⟨ds, lib, rfl⟩ := bk
  have e : ds.map (fillDef [] bodies) = ds := (List.map_congr_left fun _ _ => rfl).trans (List.map_id' ds)
  simp only [fill, Book.of, e]

end Supersolver
