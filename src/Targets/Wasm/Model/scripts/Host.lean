import Interpreter.Run
import Shared.DataForm
import Shared.Script

-- Host
-- ====
--
-- A test of kind a (bend2 skill): the model's Host section (Wasm.run_session of
-- src/Targets/Wasm/Model/impl.bend), run by the Lean interpreter, against a real host
-- (src/Compiler/tests/host.ts in bun's engine). src/Targets/Wasm/Model/tests/agree.ts runs
-- both on the same modules and inputs, and compares them.
--
--   bend src/Targets/Wasm/Model/impl.bend -o <file.bendtt>
--   BOOK=<file.bendtt> JOBS=<file> lake lean src/Targets/Wasm/Model/scripts/Host.lean
--
-- A job is a line of three files, separated by tabs: a module, an input and
-- an output. It may also give
-- the engine (Wasm.Engine): two more fields, its pages, and its answers to
-- grows, one character each ('0' refuses a grow, '1' grants it); and then two
-- more, whether it accepts the module ('0' or '1'), and its answers to calls,
-- numbers separated by commas. Else it is 2^16 pages, an engine that accepts
-- the module, and no answers. The engine makes no choice (bits): the modules
-- leave the spec none. Then the job writes to the output the outcome of
-- Wasm.run_session on the module and the input, with 2^22 steps and no answers,
-- on that engine: its name (Outcome, src/Targets/shared/outcome.bend), and when it halts,
-- result and a second line of its bytes in hex.

open Quan Term

-- the name of an outcome and, for a result, its bytes
def outcome : Term → String × Option (List UInt8)
  | Tup Q1 (Lab _) (Tup Q1 _ (Tup Q1 bs (Lab "()"))) => ("result", unbytes bs)
  | Tup Q1 (Lab k) (Tup Q1 _ (Lab "()")) => (outcomeName k, none)
  | Tup Q1 (Lab k) (Lab "()") => (outcomeName k, none)
  | _ => ("stuck", none)
where
  outcomeName (k : String) : String :=
    (Script.unprefixName ["Targets_2f_shared_2f_outcome_3a_Outcome."] k).replace "__" "_"

def hex (bs : List UInt8) : String :=
  String.join (bs.map fun b => String.ofList ((Nat.toDigits 16 (b.toNat + 256)).drop 1))

-- 2^22, enough for the compiled programs of agree.ts, as Nat.double applied 22
-- times, which the run unfolds as it needs
def fuel : Term := (List.range 22).foldl (fun t _ => App Q1 (Ref "Nat.double") t) (Form.nat 1)

-- the engine of m pages, the answers gs to grows, its acceptance a of the
-- module, the answers cs to calls, and no choices
def engine (m : Nat) (gs : String) (a : Bool) (cs : List Nat) : Term :=
  let bool (b : Bool) := ctor (if b then "True" else "False") []
  ctor "Wasm.Engine"
    [bits 64 m, list (gs.toList.map fun c => bool (c == '1')), bool a, list (cs.map Form.nat), list []]

def main' : IO Unit := do
  let B ← Script.book
  let some jobs ← Script.jobs | throw (IO.userError "JOBS is not set")
  for job in jobs do
    let calls (cs : String) := ((cs.splitOn ",").filter (· ≠ "")).map String.toNat!
    let (module, input, out, pages, grows, accepts, cs) ← match job with
      | [module, input, out] => pure (module, input, out, 65536, "", true, [])
      | [module, input, out, pages, grows] => pure (module, input, out, pages.toNat!, grows, true, [])
      | [module, input, out, pages, grows, a, cs] =>
        pure (module, input, out, pages.toNat!, grows, a == "1", calls cs)
      | _ => throw (IO.userError s!"bad job {job}")
    let w := (← IO.FS.readBinFile module).toList
    let i := (← IO.FS.readBinFile input).toList
    let run := spine (Ref "Wasm.run__session")
      [(Q2, fuel), (Q1, bytes w), (Q1, bytes i), (Q1, list []), (Q1, engine pages grows accepts cs)]
    let (v, _) := steps B 40000000000 run 0
    let (name, bs) := outcome v
    IO.FS.writeFile out (name ++ "\n" ++ (bs.map hex).getD "" ++ "\n")

#eval main'
