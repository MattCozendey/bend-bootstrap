import Book.Prune
import Joining

-- Laws
-- ====
--
-- The Lean laws of the supersolver, as statements. Each one is a Prop with the name of its theorem
-- and `_statement`, so no axiom and no sorry stands for a proof. Proved.lean proves
-- proven_is_well_typed, Verdict.lean proves found_def and found_book, for the protocol that
-- Protocol.lean proposes; counter_has_no_proof has no proof.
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

-- The laws of the compiled solver: found_def and found_book are the ones to freeze (TODO.md 1.6)
-- -------------------------------------------------------------------------------------------

namespace Supersolver

-- The question: the book, the names of its open defs (holes), and the names that must be proven;
-- no name of the last list means the whole book. The answer: found, with a body for each open def
structure Protocol where
  ask : Book → (holes : List String) → (goals : List String) → List UInt8
  found : (bodies : List Term) → List UInt8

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

-- Law 1, a def. When the compiled solver answers "found" for the names goals, then for each of
-- them some defs of the filled book, that def among them, are well typed and live
def found_def_statement (p : Protocol) (missing : Book → Book → List String) : Prop :=
  ∀ (B S : Book) (w : List UInt8), Book.check B = .ok () → Trusted.missing B = [] → missing B (prune S) = [] →
    Compiled B S w →
    ∀ (bk : Book) (holes goals : List String) (bodies : List Term) (f : Nat) (e : Engine),
      Runs B (wasmRun f w (p.ask bk holes goals) e) (resultOf (p.found bodies)) →
      ∀ g ∈ goals, ∃ ks d, Book.get (part (fill bk holes bodies) ks) g = some d ∧
        Book.WellTyped (part (fill bk holes bodies) ks) ∧ Book.Live (part (fill bk holes bodies) ks)

-- Law 2, the whole book. When it answers "found" for the whole book, then the filled book has no
-- name twice, and is well typed and live
def found_book_statement (p : Protocol) (missing : Book → Book → List String) : Prop :=
  ∀ (B S : Book) (w : List UInt8), Book.check B = .ok () → Trusted.missing B = [] → missing B (prune S) = [] →
    Compiled B S w →
    ∀ (bk : Book) (holes : List String) (bodies : List Term) (f : Nat) (e : Engine),
      Runs B (wasmRun f w (p.ask bk holes []) e) (resultOf (p.found bodies)) →
      ((fill bk holes bodies).defs.map (·.k)).Nodup ∧
        Book.WellTyped (fill bk holes bodies) ∧ Book.Live (fill bk holes bodies)

-- The same two from less: B need not be a book that the kernel checked, but one that is Sound
-- (src/Joining/Join.lean), as each book is that a proven solver found (Chain.lean)
def found_def_sound_statement (p : Protocol) (missing : Book → Book → List String) : Prop :=
  ∀ (B S : Book) (w : List UInt8), Book.Sound B → Trusted.missing B = [] → missing B (prune S) = [] →
    Compiled B S w →
    ∀ (bk : Book) (holes goals : List String) (bodies : List Term) (f : Nat) (e : Engine),
      Runs B (wasmRun f w (p.ask bk holes goals) e) (resultOf (p.found bodies)) →
      ∀ g ∈ goals, ∃ ks d, Book.get (part (fill bk holes bodies) ks) g = some d ∧
        Book.WellTyped (part (fill bk holes bodies) ks) ∧ Book.Live (part (fill bk holes bodies) ks)

def found_book_sound_statement (p : Protocol) (missing : Book → Book → List String) : Prop :=
  ∀ (B S : Book) (w : List UInt8), Book.Sound B → Trusted.missing B = [] → missing B (prune S) = [] →
    Compiled B S w →
    ∀ (bk : Book) (holes : List String) (bodies : List Term) (f : Nat) (e : Engine),
      Runs B (wasmRun f w (p.ask bk holes []) e) (resultOf (p.found bodies)) →
      ((fill bk holes bodies).defs.map (·.k)).Nodup ∧
        Book.WellTyped (fill bk holes bodies) ∧ Book.Live (fill bk holes bodies)

end Supersolver
