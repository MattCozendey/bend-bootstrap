import Book.Prune
import Joining.Proved

-- Laws
-- ====
--
-- The two Lean laws of the supersolver, as statements: their proofs are not written. Each one is a
-- Prop with the name of its theorem and `_statement`, so no axiom and no sorry stands for a proof.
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
-- A book that the supersolver takes as data is a Lean list of defs ds, a name is a String k and a
-- statement is a Term T: the data is their form (src/Shared/DataForm.lean).
--
-- This file is no module of the library, which src/Bootstrap.lean's guard would ask for:
--
--   lake env lean src/Solver/scripts/Laws.lean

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

-- a proven def is well typed and live in Lean's theory: some of the defs of ds, the def k among
-- them, are a book that the kernel's own definitions accept
def proven_is_well_typed_statement (solverVersion : List Def) : Prop :=
  ∀ (B : Book) (p : Term) (ds : List Def) (k : String),
    Book.WellTyped B ∧ Book.Live B → Contains B solverVersion → Has B p (provenOf ds k) →
    ∃ ks d, Book.get (keep ds ks) k = some d ∧
      Book.WellTyped (keep ds ks) ∧ Book.Live (keep ds ks)

-- a counterexample means that no proof exists, in Lean's theory: no well typed, live book that has
-- the kept defs has a proof of T
def counter_has_no_proof_statement (solverVersion : List Def) : Prop :=
  ∀ (B : Book) (p : Term) (ds : List Def) (T : Term),
    Book.WellTyped B ∧ Book.Live B → Contains B solverVersion → Has B p (counterOf ds T) →
    ∃ ks, ∀ C, Book.WellTyped C → Book.Live C →
      (∀ k d, Book.get (keep ds ks) k = some d → Book.get C k = some d) →
      ¬ ∃ q, Has C q T
