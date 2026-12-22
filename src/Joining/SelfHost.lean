import Joining.Compiler
import Book.Prune

-- SelfHost
-- ========
--
-- README 2.5: the binary wc that the interpreter writes when it runs our
-- compiler (the main of main.bend's book B) on the bytes of B's pruned book
-- gives, for each book bk, what our compiler gives for bk: what the
-- interpreter writes when it runs B on bk's bytes. So the theorems of
-- Compiler.lean hold for every module that wc writes.

open Quan Term

variable {B bk : Book} {wc w : List UInt8} {fuel fuel' k f n : Nat} {m : UInt64} {e : Engine} {i : List UInt8}

-- a module that wc writes for bk is the one that our compiler writes for bk
theorem self_host (hc : Book.check B = .ok ()) (hB : Trusted.missing B = [])
    (hs : interp B fuel (write (prune B)) = some (wc, k))
    (hb : Runs B (wasmRun f wc (write bk) e) (resultOf w)) :
    ∃ n, interp B n (write bk) = some (w, n) := by
  obtain ⟨n, g⟩ := no_wrong_result hc (.of_missing hB) hs hb
  exact ⟨n, interp_iff.2 ⟨prune_gives.1 g, Nat.le_refl n⟩⟩

-- when our compiler writes w for bk, wc writes it, runs out of memory or of
-- call stack, or the engine refuses wc, in one fuel for all of the engine's
-- other choices
theorem self_host_complete (hc : Book.check B = .ok ()) (hB : Trusted.missing B = [])
    (hs : interp B fuel (write (prune B)) = some (wc, k))
    (hw : interp B fuel' (write bk) = some (w, n)) :
    ∃ f, ∀ gs a cs x, ∃ r ∈ [resultOf w, outOfMemory, outOfStack, refused],
      Runs B (wasmRun f wc (write bk) ⟨m, gs, a, cs, x⟩) r :=
  no_other_failure hc (.of_missing hB) hs (prune_gives.2 (interp_iff.1 hw).1)

-- with the memory of README 3.1, on an engine that holds frames
-- frames at each call, wc writes it
theorem self_host_memory (hc : Book.check B = .ok ()) (hB : Trusted.missing B = [])
    (hs : interp B fuel (write (prune B)) = some (wc, k))
    (hw : interp B fuel' (write bk) = some (w, n))
    (hm : need (prune B) (write bk) n ≤ memory m) :
    ∃ f, ∀ cs, (∀ c ∈ cs, frames ≤ c) → ∀ x, Runs B (wasmRun f wc (write bk) ⟨m, [], true, cs, x⟩) (resultOf w) :=
  enough_memory hc (.of_missing hB) hs (prune_gives.2 (interp_iff.1 hw).1) hm

-- wc is never outside the subset
theorem self_host_in_subset (hc : Book.check B = .ok ()) (hB : Trusted.missing B = [])
    (hs : interp B fuel (write (prune B)) = some (wc, k)) :
    ¬ Runs B (wasmRun f wc i e) unsupported :=
  in_subset hc (.of_missing hB) hs

-- README 2.5, end to end: the binary wc that the interpreter writes when it runs
-- main.bend's book B on B's own pruned book writes, for each book bk's pruned
-- book, a module w whose runs follow the laws for bk itself
theorem trusted_binary (hc : Book.check B = .ok ()) (hB : Trusted.missing B = [])
    (hs : interp B fuel (write (prune B)) = some (wc, k))
    (hw : Runs B (wasmRun f wc (write (prune bk)) e) (resultOf w)) :
    (∀ f' e' o, Runs B (wasmRun f' w i e') (resultOf o) → ∃ n, Gives bk i o n) ∧
    (∀ o n m', Gives bk i o n → ∃ f', ∀ gs a cs x, ∃ r ∈ [resultOf o, outOfMemory, outOfStack, refused],
      Runs B (wasmRun f' w i ⟨m', gs, a, cs, x⟩) r) ∧
    (∀ o n m', Gives bk i o n → need (prune bk) i n ≤ memory m' →
      ∃ f', ∀ cs, (∀ c ∈ cs, frames ≤ c) → ∀ x, Runs B (wasmRun f' w i ⟨m', [], true, cs, x⟩) (resultOf o)) ∧
    (∀ f' e', ¬ Runs B (wasmRun f' w i e') unsupported) := by
  obtain ⟨n, hn⟩ := self_host hc hB hs hw
  have hB := Trusted.of_missing hB
  refine ⟨fun f' e' o r => ?_, fun o n' m' g => no_other_failure hc hB hn (prune_gives.2 g),
    fun o n' m' g hm => enough_memory hc hB hn (prune_gives.2 g) hm, fun f' e' => in_subset hc hB hn⟩
  obtain ⟨n', g⟩ := no_wrong_result hc hB hn r
  exact ⟨n', prune_gives.1 g⟩

-- one binary makes the next, with no run of the interpreter: wc is the binary of a book B
-- that holds a compiler and its laws, C the book of the next compiler. wc writes w for C's
-- pruned book, and w writes c for the same bytes. Then c is what the interpreter writes when it
-- runs C on them, which is what trusted_binary asks of C's binary
theorem next_binary {C : Book} {c : List UInt8} {e' : Engine} (hc : Book.check B = .ok ()) (hB : Trusted.missing B = [])
    (hs : interp B fuel (write (prune B)) = some (wc, k))
    (hw : Runs B (wasmRun f wc (write (prune C)) e) (resultOf w))
    (hn : Runs B (wasmRun f' w (write (prune C)) e') (resultOf c)) :
    ∃ n, interp C n (write (prune C)) = some (c, n) := by
  obtain ⟨n, g⟩ := (trusted_binary hc hB hs hw).1 f' e' c hn
  exact ⟨n, interp_iff.2 ⟨g, Nat.le_refl n⟩⟩
