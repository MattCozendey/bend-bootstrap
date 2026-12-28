# compiler: the laws of README 2.5
# =================================
#
# They hold for every program, not only for the ones that the kernel accepts
# (README 2.5), and all but enough_memory on every engine (Wasm.Engine:
# what an engine decides that the spec leaves open). Wasm.run is the Bend
# version of WASM's meaning (3.1), Program.gives what a program gives by
# the Bend version of Eval (2.2 and 1.3), Program.need the memory F
# that 3.1 grants it, and Program.frames the frames that its
# call stack may hold.

import Base
import ../../Wasm/impl.bend as Wa
import ../../Program/impl.bend as Pg
import ../../Session/spec.bend as Sp
import ./impl.bend as C
import ./Build/impl.bend as Bui

# LAW (README 2.5), no wrong result: a result that the compiled program
# gives is the one that Eval gives
law no_wrong_result:
  for +f: Nat
  for +p: List<&2, Word(8n)>
  for +i: List<&2, Word(8n)>
  for +eng: Wa.Wasm.Engine
  for +o: List<&2, Word(8n)>
  for e: {Wa.Wasm.run(f, C.Compiler.compile(p), i, eng) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}
  exs n: Nat
  {Pg.Program.gives(p, i, n) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}

# LAW (README 2.5), no other failure: when Eval gives a result, the compiled
# program gives it, runs out of memory or of call stack, or the engine
# refuses its module, on an engine of m pages, in one fuel f for all the
# engine's other choices: its answers gs to grows, whether it accepts the
# module (a), its answers cs to calls, and its bits x; so on each engine,
# also one whose answers never end (Wasm.Engine)
law no_other_failure:
  for +p: List<&2, Word(8n)>
  for +i: List<&2, Word(8n)>
  for +n: Nat
  for +o: List<&2, Word(8n)>
  for +m: Word(64n)
  for e: {Pg.Program.gives(p, i, n) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}
  exs f: Nat
  for +gs: List<&2, Bool>
  for +a: Bool
  for +cs: List<&2, Nat>
  for +x: List<&2, Bool>
  {Wa.Wasm.run(f, C.Compiler.compile(p), i, Wa.Wasm.Engine{m, gs, a, cs, x}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome} |
    {Wa.Wasm.run(f, C.Compiler.compile(p), i, Wa.Wasm.Engine{m, gs, a, cs, x}) == Wa.Wasm.Outcome.out_of_memory{} : Wa.Wasm.Outcome} |
    {Wa.Wasm.run(f, C.Compiler.compile(p), i, Wa.Wasm.Engine{m, gs, a, cs, x}) == Wa.Wasm.Outcome.out_of_stack{} : Wa.Wasm.Outcome} |
    {Wa.Wasm.run(f, C.Compiler.compile(p), i, Wa.Wasm.Engine{m, gs, a, cs, x}) == Wa.Wasm.Outcome.refused{} : Wa.Wasm.Outcome}

# LAW (README 2.5), enough memory: with the memory that
# Program.need asks, on an engine that grants each grow within m pages,
# accepts the module, and holds Program.frames frames at each call
# (Wasm.holds), the compiled program gives the result that Eval gives, in
# one fuel f for all such answers cs to calls and bits x
law enough_memory:
  for +p: List<&2, Word(8n)>
  for +i: List<&2, Word(8n)>
  for +n: Nat
  for +o: List<&2, Word(8n)>
  for +m: Word(64n)
  for e: {Pg.Program.gives(p, i, n) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}
  for big: {Nat.is_le(Pg.Program.need(p, i, n), Pg.Program.memory(m)) == True{} : Bool}
  exs f: Nat
  for +cs: List<&2, Nat>
  for deep: {Wa.Wasm.holds(cs, Pg.Program.frames()) == True{} : Bool}
  for +x: List<&2, Bool>
  {Wa.Wasm.run(f, C.Compiler.compile(p), i, Wa.Wasm.Engine{m, [], True{}, cs, x}) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}

# LAW (README 2.5), in the subset: the compiled program, on every
# input and engine, is never outside the part of WASM that Wasm.run covers
# (1.6), which is all that its trust covers
law in_subset:
  for +f: Nat
  for +p: List<&2, Word(8n)>
  for +i: List<&2, Word(8n)>
  for +eng: Wa.Wasm.Engine
  {Wa.Wasm.run(f, C.Compiler.compile(p), i, eng) != Wa.Wasm.Outcome.unsupported{} : Wa.Wasm.Outcome}

# Sessions
# --------
#
# The same laws for a program that runs for many turns (src/Session/spec.bend says what
# each one is), for each amount of optimization n, so also for Compiler.fuel()

law no_wrong_trace:
  for +n: Nat
  Sp.Session.NoWrongTrace(p => Bui.Bytes.build(n, p))

law no_other_failure_in_sessions:
  for +n: Nat
  Sp.Session.NoOtherFailure(p => Bui.Bytes.build(n, p))

law enough_memory_in_sessions:
  for +n: Nat
  Sp.Session.EnoughMemory(p => Bui.Bytes.build(n, p))

law in_subset_in_sessions:
  for +n: Nat
  Sp.Session.InSubset(p => Bui.Bytes.build(n, p))
