import Joining.Turns

-- Compiler
-- ========
--
-- README 2.5: when the interpreter (Interpreter/Program.lean) runs our own
-- compiler, the main of main.bend, on the bytes that the Lean writer
-- writes for a book bk, the bytes w that it gives are right for bk, in each
-- book B that --verdict accepts for main.bend (Book.check B = .ok ()) and
-- that holds main.bend's defs (Trusted B): written_is_right, which speaks of
-- sessions. A single run is a session with no answers, so the Bend version of
-- WASM, run on w on any engine (Wasm.Engine), gives only what bk gives (no
-- wrong result), and when bk gives something, it gives it, runs out of memory
-- or of call stack, or the engine refuses w, in one fuel for all of the
-- engine's other choices (no other failure), and with the memory of 3.1, on an
-- engine that grants each grow, accepts w and holds frames frames at each
-- call, it gives it (enough memory); and w is never outside the subset (in
-- subset).

open Quan Term

-- a run of the module w, with no answers, and its result o
def wasmRun (f : Nat) (w i : List UInt8) (e : Engine) : Term := sessionRun f w i [] e
def resultOf (o : List UInt8) : Term := outcomeOf (.halt [] o)

-- the module that our compiler writes for any bytes p is right
sound theorem written_is_right (hc : Book.check B = .ok ()) (hB : Trusted B)
    (hw : interp B fuel p = some (w, k)) : ModuleRight B w p :=
  have ⟨_, h⟩ := hc.compiles_build hB hw
  hc.wasm_is_right hB h

-- no wrong result: a result that the Bend version of WASM gives for the module
-- that our compiler writes is one that the book gives
sound theorem no_wrong_result (hc : Book.check B = .ok ()) (hB : Trusted B)
    (hw : interp B fuel (write bk) = some (w, k))
    (hr : Runs B (wasmRun f w i e) (resultOf o)) :
    ∃ n, Gives bk i o n := by
  obtain ⟨ns, t⟩ := (hc.written_is_right hB hw).1 f i [] e _ hr
  obtain ⟨n, _, _, g⟩ := Turns.trace_halt.1 (trace_in hB hc.2.1 hB.base hB.sessions t)
  exact ⟨n, g⟩

-- no other failure: when the book gives a result, the Bend version of WASM, run
-- on the module that our compiler writes on an engine of m pages, gives it,
-- runs out of memory or of call stack, or the engine refuses the module, in
-- one fuel f for all of the engine's other choices: its answers gs to grows,
-- whether it accepts the module (a), its answers cs to calls, and its bits x
sound theorem no_other_failure (hc : Book.check B = .ok ()) (hB : Trusted B)
    (hw : interp B fuel (write bk) = some (w, k)) (hg : Gives bk i o n) :
    ∃ f, ∀ gs a cs x, ∃ r ∈ [resultOf o, outOfMemory, outOfStack, refused],
      Runs B (wasmRun f w i ⟨m, gs, a, cs, x⟩) r :=
  (hc.written_is_right hB hw).2.1 i [] [n] _ m (in_trace hc hB (Turns.trace_halt.2 ⟨n, [], rfl, hg⟩))

-- in subset: the Bend version of WASM, run on the module that our compiler
-- writes, is never unsupported
sound theorem in_subset (hc : Book.check B = .ok ()) (hB : Trusted B)
    (hw : interp B fuel (write bk) = some (w, k)) :
    ¬ Runs B (wasmRun f w i e) unsupported :=
  (hc.written_is_right hB hw).2.2.2 f i [] e

-- enough memory: with the memory that F of README 3.1 asks, on an engine
-- that grants each grow within its pages, accepts the module, and holds
-- frames frames at each call, the Bend version of WASM, run on the module
-- that our compiler writes, gives the result that the book gives, in one
-- fuel f for all such answers cs to calls and all bits x
sound theorem enough_memory (hc : Book.check B = .ok ()) (hB : Trusted B)
    (hw : interp B fuel (write bk) = some (w, k)) (hg : Gives bk i o n)
    (hm : need bk i n ≤ memory m) :
    ∃ f, ∀ cs, (∀ c ∈ cs, frames ≤ c) → ∀ x, Runs B (wasmRun f w i ⟨m, [], true, cs, x⟩) (resultOf o) :=
  (hc.written_is_right hB hw).2.2.1 i [] [n] _ m (in_trace hc hB (Turns.trace_halt.2 ⟨n, [], rfl, hg⟩)) (fits_one hc hB hm)
