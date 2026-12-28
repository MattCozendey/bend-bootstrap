# session: the session form of README 2.5
# =======================================
#
# Defines the four approved session laws for any Wasm session compiler
# (compile: book bytes -> Wasm module bytes), generalizing Compiler/Wasm/spec.bend
# from single-turn batch runs to multi-turn Halt/Do interaction traces.

import Base
import ../Wasm/impl.bend as Wa
import ../Program/impl.bend as Pg
import ./impl.bend as Sn

def Session.outcome_of(tr: Sn.Session.Trace) -> Wa.Wasm.SessionOutcome:
  match tr:
    case Sn.Session.Trace.halt{reqs, out}:
      Wa.Wasm.SessionOutcome.halt{reqs, out}
    case Sn.Session.Trace.yield{reqs}:
      Wa.Wasm.SessionOutcome.yield{reqs}

# LAW (README 2.5, session form), no wrong trace: any Halt or Yield trace
# produced by the compiled session matches Session.gives for some per-turn
# step counts ns
def Session.NoWrongTrace(compile: List<&2, Word(8n)> -> List<&2, Word(8n)>) -> Type:
  @+f: Nat ->
  @+p: List<&2, Word(8n)> ->
  @+i: List<&2, Word(8n)> ->
  @+rs: List<&2, List<&2, Word(8n)>> ->
  @+eng: Wa.Wasm.Engine ->
  @+tr: Sn.Session.Trace ->
  {Wa.Wasm.run_session(f, compile(p), i, rs, eng) == Session.outcome_of(tr) : Wa.Wasm.SessionOutcome} ->
  Sigma<List<&2, Nat>, ns => {Sn.Session.gives(p, i, rs, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>}>

# LAW (README 2.5, session form), no other failure: when Session.gives yields
# trace tr, the compiled session yields tr, runs out of memory or stack, or is
# refused by the engine
def Session.NoOtherFailure(compile: List<&2, Word(8n)> -> List<&2, Word(8n)>) -> Type:
  @+p: List<&2, Word(8n)> ->
  @+i: List<&2, Word(8n)> ->
  @+rs: List<&2, List<&2, Word(8n)>> ->
  @+ns: List<&2, Nat> ->
  @+tr: Sn.Session.Trace ->
  @+m: Word(64n) ->
  {Sn.Session.gives(p, i, rs, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>} ->
  Sigma<Nat, f =>
    @+gs: List<&2, Bool> ->
    @+a: Bool ->
    @+cs: List<&2, Nat> ->
    @+x: List<&2, Bool> ->
    Either<{Wa.Wasm.run_session(f, compile(p), i, rs, Wa.Wasm.Engine{m, gs, a, cs, x}) == Session.outcome_of(tr) : Wa.Wasm.SessionOutcome},
      Either<{Wa.Wasm.run_session(f, compile(p), i, rs, Wa.Wasm.Engine{m, gs, a, cs, x}) == Wa.Wasm.SessionOutcome.out_of_memory{} : Wa.Wasm.SessionOutcome},
        Either<{Wa.Wasm.run_session(f, compile(p), i, rs, Wa.Wasm.Engine{m, gs, a, cs, x}) == Wa.Wasm.SessionOutcome.out_of_stack{} : Wa.Wasm.SessionOutcome},
          {Wa.Wasm.run_session(f, compile(p), i, rs, Wa.Wasm.Engine{m, gs, a, cs, x}) == Wa.Wasm.SessionOutcome.refused{} : Wa.Wasm.SessionOutcome}>>>>

# LAW (README 2.5, session form), enough memory: with Session.need memory and
# Program.frames call stack on an accepting engine, the compiled session yields
# trace tr
def Session.EnoughMemory(compile: List<&2, Word(8n)> -> List<&2, Word(8n)>) -> Type:
  @+p: List<&2, Word(8n)> ->
  @+i: List<&2, Word(8n)> ->
  @+rs: List<&2, List<&2, Word(8n)>> ->
  @+ns: List<&2, Nat> ->
  @+tr: Sn.Session.Trace ->
  @+m: Word(64n) ->
  {Sn.Session.gives(p, i, rs, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>} ->
  {Nat.is_le(Sn.Session.need(p, i, rs, ns), Pg.Program.memory(m)) == True{} : Bool} ->
  Sigma<Nat, f =>
    @+cs: List<&2, Nat> ->
    {Wa.Wasm.holds(cs, Pg.Program.frames()) == True{} : Bool} ->
    @+x: List<&2, Bool> ->
    {Wa.Wasm.run_session(f, compile(p), i, rs, Wa.Wasm.Engine{m, [], True{}, cs, x}) == Session.outcome_of(tr) : Wa.Wasm.SessionOutcome}>

# LAW (README 2.5, session form), in the subset: never rejected as unsupported
def Session.InSubset(compile: List<&2, Word(8n)> -> List<&2, Word(8n)>) -> Type:
  @+f: Nat ->
  @+p: List<&2, Word(8n)> ->
  @+i: List<&2, Word(8n)> ->
  @+rs: List<&2, List<&2, Word(8n)>> ->
  @+eng: Wa.Wasm.Engine ->
  {Wa.Wasm.run_session(f, compile(p), i, rs, eng) != Wa.Wasm.SessionOutcome.unsupported{} : Wa.Wasm.SessionOutcome}
