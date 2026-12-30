# link: a module does what its program does
# ========================================
#
# Native says what a program of the low language does (Nt.Program.run). These laws
# say that its module does the same on each engine, but for what an engine may refuse.
# They hold for any functions that make a valid program (Nt.Program.is_valid).

import Base
import ../tuning.bend as Tune
import ../../shared/outcome.bend as Oc
import ../Model/impl.bend as Wa
import ../../../Program/impl.bend as Pg
import ../../../Compiler/Native/impl.bend as Nt
import ../Object/impl.bend as Ob
import ./impl.bend as Lk
import ./numbers.bend as Nu
import ../../../Compiler/Runtime/program.bend as Rup
import ../../shared/parts.bend as Pt

# Sources
# -------

# the homes ps with their objects
def Parts.objs(ps: List<&2, Nt.Part>) -> List<&2, Nu.Part>:
  match ps:
    case Nil{}:
      Nil{}
    case Con{Nt.Part{h, fs}, rest}:
      Con{Pt.Part{h, Ob.Obj.of(fs)}, Parts.objs(rest)}

# the program that the linker makes of c
def Source.linked(c: Rup.Source) -> Lk.Linked:
  match c:
    case Rup.Source{rs, ss, ps}:
      Nu.Parts.linked(Lk.Runtime.with(Ob.Obj.of(rs), ss), Parts.objs(ps))

def Source.module(c: Rup.Source) -> Maybe<&2, List<&2, Word(8n)>>:
  Lk.Linked.module(Source.linked(c))

# whether e says how the module ends
def End.is_known(e: Nt.End) -> Bool:
  match e:
    case Nt.End.wrong{}:
      False{}
    case Nt.End.more{}:
      False{}
    case _:
      True{}

# a session that ends with e
def End.session(e: Nt.End) -> Oc.Outcome:
  match e:
    case Nt.End.halt{reqs, out}:
      Oc.Outcome.halt{reqs, out}
    case Nt.End.yield{reqs}:
      Oc.Outcome.yield{reqs}
    case Nt.End.memory{}:
      Oc.Outcome.out_of_memory{}
    case Nt.End.none{}:
      Oc.Outcome.no_result{}
    case Nt.End.trap{}:
      Oc.Outcome.trap{}
    case _:
      Oc.Outcome.not_done{}

# Laws
# ----

# LAW, no other end: with the fuel f, a session ends as its program does with the same
# fuel, or does not end, or the engine refuses the module or a call; when no code of
# the compiler does what the program does, nothing is said
law a_session_ends_only_as_its_program_does:
  for +c: Rup.Source
  for +ds: List<&2, Nat>
  for +w: List<&2, Word(8n)>
  for valid: {Nt.Program.is_valid(Rup.Source.program(~Tune.layout(), c), ds) == True{} : Bool}
  for made: {Source.module(c) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}
  for +f: Nat
  for +i: List<&2, Word(8n)>
  for +as: List<&2, List<&2, Word(8n)>>
  for +m: Word(64n)
  for +gs: List<&2, Bool>
  for +a: Bool
  for +cs: List<&2, Nat>
  for +x: List<&2, Bool>
  {Rup.Source.run(~Tune.layout(), f, c, i, as, m, gs) == Nt.End.wrong{} : Nt.End} |
    {Wa.Wasm.run_session(f, w, i, as, Wa.Wasm.Engine{m, gs, a, cs, x}) == End.session(Rup.Source.run(~Tune.layout(), f, c, i, as, m, gs)) : Oc.Outcome} |
    {Wa.Wasm.run_session(f, w, i, as, Wa.Wasm.Engine{m, gs, a, cs, x}) == Oc.Outcome.not_done{} : Oc.Outcome} |
    {Wa.Wasm.run_session(f, w, i, as, Wa.Wasm.Engine{m, gs, a, cs, x}) == Oc.Outcome.out_of_stack{} : Oc.Outcome} |
    {Wa.Wasm.run_session(f, w, i, as, Wa.Wasm.Engine{m, gs, a, cs, x}) == Oc.Outcome.refused{} : Oc.Outcome}

# LAW, an end: a session ends when its program does within n, and in the same way, in
# one fuel f for all inputs and engines; or the engine does not accept the module; or
# it does not hold Program.frames frames, and refuses a call
law a_session_ends_when_its_program_does:
  for +c: Rup.Source
  for +ds: List<&2, Nat>
  for +w: List<&2, Word(8n)>
  for valid: {Nt.Program.is_valid(Rup.Source.program(~Tune.layout(), c), ds) == True{} : Bool}
  for made: {Source.module(c) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}
  for +n: Nat
  for +as: List<&2, List<&2, Word(8n)>>
  exs f: Nat
  for +i: List<&2, Word(8n)>
  for +m: Word(64n)
  for +gs: List<&2, Bool>
  for +a: Bool
  for +cs: List<&2, Nat>
  for +x: List<&2, Bool>
  for known: {End.is_known(Rup.Source.run(~Tune.layout(), n, c, i, as, m, gs)) == True{} : Bool}
  {Wa.Wasm.run_session(f, w, i, as, Wa.Wasm.Engine{m, gs, a, cs, x}) == End.session(Rup.Source.run(~Tune.layout(), n, c, i, as, m, gs)) : Oc.Outcome} |
    ({a == False{} : Bool} &
      {Wa.Wasm.run_session(f, w, i, as, Wa.Wasm.Engine{m, gs, a, cs, x}) == Oc.Outcome.refused{} : Oc.Outcome}) |
    ({Wa.Wasm.holds(cs, Pg.Program.frames()) == False{} : Bool} &
      {Wa.Wasm.run_session(f, w, i, as, Wa.Wasm.Engine{m, gs, a, cs, x}) == Oc.Outcome.out_of_stack{} : Oc.Outcome})

# LAW, in the subset: a session is never outside of the part of Wasm that the model
# covers
law a_session_is_in_the_subset:
  for +c: Rup.Source
  for +ds: List<&2, Nat>
  for +w: List<&2, Word(8n)>
  for valid: {Nt.Program.is_valid(Rup.Source.program(~Tune.layout(), c), ds) == True{} : Bool}
  for made: {Source.module(c) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}
  for +f: Nat
  for +i: List<&2, Word(8n)>
  for +as: List<&2, List<&2, Word(8n)>>
  for +eng: Wa.Wasm.Engine
  {Wa.Wasm.run_session(f, w, i, as, eng) != Oc.Outcome.unsupported{} : Oc.Outcome}
