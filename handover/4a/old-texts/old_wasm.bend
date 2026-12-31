import Base
import ../../../src/Program/impl.bend as Pg
import ../../../src/Session/impl.bend as Sn
import ../../../src/Targets/shared/outcome.bend as Oc
import ../../../src/Targets/Wasm/Model/impl.bend as Wa
import ../../../src/Targets/Wasm/Build/impl.bend as Bui
import ./old.bend as O

def Session.outcome_of(tr: Sn.Session.Trace) -> Oc.Outcome:
  match tr:
    case Sn.Session.Trace.halt{reqs, out}:
      Oc.Outcome.halt{reqs, out}
    case Sn.Session.Trace.yield{reqs}:
      Oc.Outcome.yield{reqs}

# Per-module session laws (README 2.5, session form), shared with Session.*
# -------------------------------------------------------------------------

def Module.NoWrongTrace.at(f: Nat, w: List<&2, Word(8n)>, p: List<&2, Word(8n)>) -> Type:
  @+i: List<&2, Word(8n)> ->
  @+rs: List<&2, List<&2, Word(8n)>> ->
  @+eng: Wa.Wasm.Engine ->
  @+tr: Sn.Session.Trace ->
  {Wa.Wasm.run_session(f, w, i, rs, eng) == Session.outcome_of(tr) : Oc.Outcome} ->
  Sigma<List<&2, Nat>, ns => {Sn.Session.gives(p, i, rs, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>}>

def Module.NoWrongTrace(w: List<&2, Word(8n)>, p: List<&2, Word(8n)>) -> Type:
  @+f: Nat -> Module.NoWrongTrace.at(f, w, p)

def Module.NoOtherFailure(w: List<&2, Word(8n)>, p: List<&2, Word(8n)>) -> Type:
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
    Either<{Wa.Wasm.run_session(f, w, i, rs, Wa.Wasm.Engine{m, gs, a, cs, x}) == Session.outcome_of(tr) : Oc.Outcome},
      Either<{Wa.Wasm.run_session(f, w, i, rs, Wa.Wasm.Engine{m, gs, a, cs, x}) == Oc.Outcome.out_of_memory{} : Oc.Outcome},
        Either<{Wa.Wasm.run_session(f, w, i, rs, Wa.Wasm.Engine{m, gs, a, cs, x}) == Oc.Outcome.out_of_stack{} : Oc.Outcome},
          {Wa.Wasm.run_session(f, w, i, rs, Wa.Wasm.Engine{m, gs, a, cs, x}) == Oc.Outcome.refused{} : Oc.Outcome}>>>>

def Module.EnoughMemory(w: List<&2, Word(8n)>, p: List<&2, Word(8n)>) -> Type:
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
    {Wa.Wasm.run_session(f, w, i, rs, Wa.Wasm.Engine{m, [], True{}, cs, x}) == Session.outcome_of(tr) : Oc.Outcome}>

def Module.InSubset.at(f: Nat, w: List<&2, Word(8n)>) -> Type:
  @+i: List<&2, Word(8n)> ->
  @+rs: List<&2, List<&2, Word(8n)>> ->
  @+eng: Wa.Wasm.Engine ->
  {Wa.Wasm.run_session(f, w, i, rs, eng) != Oc.Outcome.unsupported{} : Oc.Outcome}

def Module.InSubset(w: List<&2, Word(8n)>) -> Type:
  @+f: Nat -> Module.InSubset.at(f, w)

# a single module w satisfies all four session laws (README 2.5) for the book bytes p
def Module.Right(w: List<&2, Word(8n)>, p: List<&2, Word(8n)>) -> Type:
  Module.NoWrongTrace(w, p) & Module.NoOtherFailure(w, p) & Module.EnoughMemory(w, p) & Module.InSubset(w)

# LAW (README 2.5, session form), no wrong trace: any Halt or Yield trace
# produced by the compiled session matches Session.gives for some per-turn
# step counts ns
def Session.NoWrongTrace(compile: List<&2, Word(8n)> -> List<&2, Word(8n)>) -> Type:
  @+f: Nat -> @+p: List<&2, Word(8n)> -> Module.NoWrongTrace.at(f, compile(p), p)

# LAW (README 2.5, session form), no other failure: when Session.gives yields
# trace tr, the compiled session yields tr, runs out of memory or stack, or is
# refused by the engine
def Session.NoOtherFailure(compile: List<&2, Word(8n)> -> List<&2, Word(8n)>) -> Type:
  @+p: List<&2, Word(8n)> -> Module.NoOtherFailure(compile(p), p)

# LAW (README 2.5, session form), enough memory: with Session.need memory and
# Program.frames call stack on an accepting engine, the compiled session yields
# trace tr
def Session.EnoughMemory(compile: List<&2, Word(8n)> -> List<&2, Word(8n)>) -> Type:
  @+p: List<&2, Word(8n)> -> Module.EnoughMemory(compile(p), p)

# LAW (README 2.5, session form), in the subset: never rejected as unsupported
def Session.InSubset(compile: List<&2, Word(8n)> -> List<&2, Word(8n)>) -> Type:
  @+f: Nat -> @+p: List<&2, Word(8n)> -> Module.InSubset.at(f, compile(p))

law no_wrong_result:
  for +f: Nat
  for +p: List<&2, Word(8n)>
  for +i: List<&2, Word(8n)>
  for +eng: Wa.Wasm.Engine
  for +o: List<&2, Word(8n)>
  for e: {O.Wasm.run(f, O.Compiler.compile(p), i, eng) == O.Wasm.Outcome.result{o} : O.Wasm.Outcome}
  exs n: Nat
  {O.Program.gives(p, i, n) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}

law no_other_failure:
  for +p: List<&2, Word(8n)>
  for +i: List<&2, Word(8n)>
  for +n: Nat
  for +o: List<&2, Word(8n)>
  for +m: Word(64n)
  for e: {O.Program.gives(p, i, n) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}
  exs f: Nat
  for +gs: List<&2, Bool>
  for +a: Bool
  for +cs: List<&2, Nat>
  for +x: List<&2, Bool>
  {O.Wasm.run(f, O.Compiler.compile(p), i, Wa.Wasm.Engine{m, gs, a, cs, x}) == O.Wasm.Outcome.result{o} : O.Wasm.Outcome} |
    {O.Wasm.run(f, O.Compiler.compile(p), i, Wa.Wasm.Engine{m, gs, a, cs, x}) == O.Wasm.Outcome.out_of_memory{} : O.Wasm.Outcome} |
    {O.Wasm.run(f, O.Compiler.compile(p), i, Wa.Wasm.Engine{m, gs, a, cs, x}) == O.Wasm.Outcome.out_of_stack{} : O.Wasm.Outcome} |
    {O.Wasm.run(f, O.Compiler.compile(p), i, Wa.Wasm.Engine{m, gs, a, cs, x}) == O.Wasm.Outcome.refused{} : O.Wasm.Outcome}

law enough_memory:
  for +p: List<&2, Word(8n)>
  for +i: List<&2, Word(8n)>
  for +n: Nat
  for +o: List<&2, Word(8n)>
  for +m: Word(64n)
  for e: {O.Program.gives(p, i, n) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}
  for big: {Nat.is_le(O.Program.need(p, i, n), Pg.Program.memory(m)) == True{} : Bool}
  exs f: Nat
  for +cs: List<&2, Nat>
  for deep: {Wa.Wasm.holds(cs, Pg.Program.frames()) == True{} : Bool}
  for +x: List<&2, Bool>
  {O.Wasm.run(f, O.Compiler.compile(p), i, Wa.Wasm.Engine{m, [], True{}, cs, x}) == O.Wasm.Outcome.result{o} : O.Wasm.Outcome}

law in_subset:
  for +f: Nat
  for +p: List<&2, Word(8n)>
  for +i: List<&2, Word(8n)>
  for +eng: Wa.Wasm.Engine
  {O.Wasm.run(f, O.Compiler.compile(p), i, eng) != O.Wasm.Outcome.unsupported{} : O.Wasm.Outcome}

law no_wrong_trace:
  for +n: Nat
  Session.NoWrongTrace(p => Bui.Bytes.build(n, p))

law no_other_failure_in_sessions:
  for +n: Nat
  Session.NoOtherFailure(p => Bui.Bytes.build(n, p))

law enough_memory_in_sessions:
  for +n: Nat
  Session.EnoughMemory(p => Bui.Bytes.build(n, p))

law in_subset_in_sessions:
  for +n: Nat
  Session.InSubset(p => Bui.Bytes.build(n, p))

