import Solver.Whole.Program

-- Chain
-- =====
--
-- The kernel checks the first book, and no later one. A book B holds a compiler and a solver, with the proofs
-- of their laws. The binary of B's compiler makes a binary of B's solver, that solver judges the next book C,
-- and C's compiler and solver are then as good as B's were: C makes the binaries for the book after it.
--
-- What is still trusted at each step, for no theorem here gives it:
-- - Lean, and that the book that Lean reads from the .bendtt file of C is the book that the solver was asked
-- - that C holds the same laws as B did, about its own compiler and solver: Trusted.missing C = [] and
--   missingWhole C S = [] (scripts/Trusted.lean and scripts/MissingWhole.lean). Lean compares names, types and the defs
--   that say what a law means. It checks no proof; that these proofs are right is what the solver judged
-- - the engine, and the host that writes down its replies: that a real run of a binary is a run of the model of WASM,
--   as Runs B (wasmRun ...) and Serves B say it

open Quan Term

namespace Supersolver

-- wc is the binary of B's compiler. A solver of B, made by wc, judged that the book C is right: S is the book of its
-- program (Program/main.bend), and any number of sessions of the program, each sent the whole of C in pieces, found each
-- def of C by its name
inductive Judged (B : Book) (wc : List UInt8) (C : Book) : Prop
  | sessions : missingWhole B (prune S) = [] →
      Runs B (wasmRun f wc (write (prune S)) e) (resultOf w) →
      (∀ d ∈ C.defs, FoundIn B w C [] [] d.k) → Judged B wc C

-- wc is the binary of the compiler of B, which is the first book or comes after it
inductive Chain : Book → List UInt8 → Prop
  -- the kernel checks the first book, and the interpreter runs its compiler on it (README 2.5)
  | first : Book.check B = .ok () → Trusted.missing B = [] →
      interp B fuel (write (prune B)) = some (wc, k) → Chain B wc
  -- a solver of B judged C, wc writes w for C, and w writes wc' for C
  | next : Chain B wc → Judged B wc C → Trusted.missing C = [] →
      Runs B (wasmRun f wc (write (prune C)) e) (resultOf w) →
      Runs B (wasmRun f' w (write (prune C)) e') (resultOf wc') → Chain C wc'

theorem Judged.sound (hc : Book.Sound B) (hB : Trusted.missing B = [])
    (hs : interp B fuel (write (prune B)) = some (wc, k)) : Judged B wc C → Book.Sound C
  | .sessions hm hw ha => by
    have h := (found_whole _ _ _ hc hB hm ⟨_, _, _, _, _, hs, hw⟩ _ [] [] ha).2
    rwa [fill_nil] at h

-- each book of the chain is right, whatever its length: its defs are well typed, closed and live, as the kernel's
-- check would give; its binary is the one that the interpreter writes when it runs the book's compiler on the book;
-- and so each book that a solver of it judges right is right too
theorem chain (h : Chain B wc) : Book.Sound B ∧ (∃ n, interp B n (write (prune B)) = some (wc, n)) ∧
    ∀ C, Judged B wc C → Book.Sound C := by
  have key : Trusted.missing B = [] ∧ Book.Sound B ∧ ∃ n, interp B n (write (prune B)) = some (wc, n) := by
    induction h with
    | first hc hB hs => exact ⟨hB, .of_check hc, _, interp_iff.2 ⟨(interp_iff.1 hs).1, Nat.le_refl _⟩⟩
    | next _ j hC hw hn ih =>
      obtain ⟨hB, hc, _, hs⟩ := ih
      exact ⟨hC, j.sound hc hB hs, hc.next_binary hB hs hw hn⟩
  obtain ⟨hB, hc, n, hs⟩ := key
  exact ⟨hc, ⟨n, hs⟩, fun _ j => j.sound hc hB hs⟩

end Supersolver
