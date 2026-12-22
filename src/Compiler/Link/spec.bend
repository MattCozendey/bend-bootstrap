# link: a module does what its program does
# ========================================
#
# Native says what a program of the low language does (Nt.Program.run). These laws
# say that its module does the same on each engine, but for what an engine may refuse.
# They hold for any functions that make a valid program (Nt.Program.is_valid).

import Base
import ../../Wasm/impl.bend as Wa
import ../../Program/impl.bend as Pg
import ../Native/impl.bend as Nt
import ../Runtime/impl.bend as Rt
import ../Object/impl.bend as Ob
import ./impl.bend as Lk
import ./numbers.bend as Nu

# Sources
# -------

# the functions of a module: those of the runtime, those that start the program, and
# the others by their homes
type Source is Data:
  Source{rs: List<&2, Nt.Fun>, ss: List<&2, Nt.Fun>, ps: List<&2, Nt.Part>}

# the registers at the start: hp, lim, from, to, top, full, end and next
def Start.regs() -> List<&2, Nt.Wd>:
  [Nt.Wd.adr{Rt.Nursery.start()}, Nt.Wd.adr{Rt.Nursery.lim()}, Nt.Wd.adr{0n}, Nt.Wd.adr{0n}, Nt.Wd.adr{Rt.Old.start()},
    Nt.Wd.adr{Nat.add(Rt.Old.slack(), Rt.Old.start())}, Nt.Wd.adr{Nat.mul(Rt.Start.pages(), Nt.Page.words())}, Nt.Wd.nil{}]

def Source.program(c: Source) -> Nt.Program:
  match c:
    case Source{rs, ss, ps}:
      Nt.Program{Con{Nt.Part{Nt.Home.rt{}, List.append(&2, Nt.Fun, rs, ss)}, ps}, Rt.Rt.alloc(), Rt.Rt.run(), Start.regs(), Rt.Start.pages()}

# the homes ps with their objects
def Parts.objs(ps: List<&2, Nt.Part>) -> List<&2, Nu.Part>:
  match ps:
    case Nil{}:
      Nil{}
    case Con{Nt.Part{h, fs}, rest}:
      Con{Nu.Part{h, Ob.Obj.of(fs)}, Parts.objs(rest)}

# the program that the linker makes of c
def Source.linked(c: Source) -> Lk.Linked:
  match c:
    case Source{rs, ss, ps}:
      Nu.Parts.linked(Lk.Runtime.with(Ob.Obj.of(rs), ss), Parts.objs(ps))

def Source.module(c: Source) -> Maybe<&2, List<&2, Word(8n)>>:
  Lk.Linked.module(Source.linked(c))

# Ends
# ----

# what the program does with the input i and the answers as, on an engine that gives a
# memory at most m pages (2^16 with addresses of 32 bits) and answers its grows with gs
def Source.run(n: Nat, c: Source, i: List<&2, Word(8n)>, as: List<&2, List<&2, Word(8n)>>, m: Word(64n), gs: List<&2, Bool>) -> Nt.End:
  Nt.Program.run(n, Source.program(c), i, as, Nat.min(Word.to_nat(64n, m), 65536n), gs)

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
def End.session(e: Nt.End) -> Wa.Wasm.SessionOutcome:
  match e:
    case Nt.End.halt{reqs, out}:
      Wa.Wasm.SessionOutcome.halt{reqs, out}
    case Nt.End.yield{reqs}:
      Wa.Wasm.SessionOutcome.yield{reqs}
    case Nt.End.memory{}:
      Wa.Wasm.SessionOutcome.out_of_memory{}
    case Nt.End.none{}:
      Wa.Wasm.SessionOutcome.no_result{}
    case Nt.End.trap{}:
      Wa.Wasm.SessionOutcome.trap{}
    case _:
      Wa.Wasm.SessionOutcome.not_done{}

# a run that ends with e. It has no answers, and a request is no result
def End.run(e: Nt.End) -> Wa.Wasm.Outcome:
  match e:
    case Nt.End.halt{_, out}:
      Wa.Wasm.Outcome.result{out}
    case Nt.End.yield{_}:
      Wa.Wasm.Outcome.trap{}
    case Nt.End.memory{}:
      Wa.Wasm.Outcome.out_of_memory{}
    case Nt.End.none{}:
      Wa.Wasm.Outcome.no_result{}
    case Nt.End.trap{}:
      Wa.Wasm.Outcome.trap{}
    case _:
      Wa.Wasm.Outcome.not_done{}

# Laws
# ----

# LAW, no other end: with the fuel f, a session ends as its program does with the same
# fuel, or does not end, or the engine refuses the module or a call; when no code of
# the compiler does what the program does, nothing is said
law a_session_ends_only_as_its_program_does:
  for +c: Source
  for +ds: List<&2, Nat>
  for +w: List<&2, Word(8n)>
  for valid: {Nt.Program.is_valid(Source.program(c), ds) == True{} : Bool}
  for made: {Source.module(c) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}
  for +f: Nat
  for +i: List<&2, Word(8n)>
  for +as: List<&2, List<&2, Word(8n)>>
  for +m: Word(64n)
  for +gs: List<&2, Bool>
  for +a: Bool
  for +cs: List<&2, Nat>
  for +x: List<&2, Bool>
  {Source.run(f, c, i, as, m, gs) == Nt.End.wrong{} : Nt.End} |
    {Wa.Wasm.run_session(f, w, i, as, Wa.Wasm.Engine{m, gs, a, cs, x}) == End.session(Source.run(f, c, i, as, m, gs)) : Wa.Wasm.SessionOutcome} |
    {Wa.Wasm.run_session(f, w, i, as, Wa.Wasm.Engine{m, gs, a, cs, x}) == Wa.Wasm.SessionOutcome.not_done{} : Wa.Wasm.SessionOutcome} |
    {Wa.Wasm.run_session(f, w, i, as, Wa.Wasm.Engine{m, gs, a, cs, x}) == Wa.Wasm.SessionOutcome.out_of_stack{} : Wa.Wasm.SessionOutcome} |
    {Wa.Wasm.run_session(f, w, i, as, Wa.Wasm.Engine{m, gs, a, cs, x}) == Wa.Wasm.SessionOutcome.refused{} : Wa.Wasm.SessionOutcome}

# LAW, an end: a session ends when its program does within n, and in the same way, in
# one fuel f for all inputs and engines; or the engine does not accept the module; or
# it does not hold Program.frames frames, and refuses a call
law a_session_ends_when_its_program_does:
  for +c: Source
  for +ds: List<&2, Nat>
  for +w: List<&2, Word(8n)>
  for valid: {Nt.Program.is_valid(Source.program(c), ds) == True{} : Bool}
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
  for known: {End.is_known(Source.run(n, c, i, as, m, gs)) == True{} : Bool}
  {Wa.Wasm.run_session(f, w, i, as, Wa.Wasm.Engine{m, gs, a, cs, x}) == End.session(Source.run(n, c, i, as, m, gs)) : Wa.Wasm.SessionOutcome} |
    ({a == False{} : Bool} &
      {Wa.Wasm.run_session(f, w, i, as, Wa.Wasm.Engine{m, gs, a, cs, x}) == Wa.Wasm.SessionOutcome.refused{} : Wa.Wasm.SessionOutcome}) |
    ({Wa.Wasm.holds(cs, Pg.Program.frames()) == False{} : Bool} &
      {Wa.Wasm.run_session(f, w, i, as, Wa.Wasm.Engine{m, gs, a, cs, x}) == Wa.Wasm.SessionOutcome.out_of_stack{} : Wa.Wasm.SessionOutcome})

# LAW, in the subset: a session is never outside of the part of Wasm that the model
# covers
law a_session_is_in_the_subset:
  for +c: Source
  for +ds: List<&2, Nat>
  for +w: List<&2, Word(8n)>
  for valid: {Nt.Program.is_valid(Source.program(c), ds) == True{} : Bool}
  for made: {Source.module(c) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}
  for +f: Nat
  for +i: List<&2, Word(8n)>
  for +as: List<&2, List<&2, Word(8n)>>
  for +eng: Wa.Wasm.Engine
  {Wa.Wasm.run_session(f, w, i, as, eng) != Wa.Wasm.SessionOutcome.unsupported{} : Wa.Wasm.SessionOutcome}

# LAWS, the same for a run, which has no answers
law a_run_ends_only_as_its_program_does:
  for +c: Source
  for +ds: List<&2, Nat>
  for +w: List<&2, Word(8n)>
  for valid: {Nt.Program.is_valid(Source.program(c), ds) == True{} : Bool}
  for made: {Source.module(c) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}
  for +f: Nat
  for +i: List<&2, Word(8n)>
  for +m: Word(64n)
  for +gs: List<&2, Bool>
  for +a: Bool
  for +cs: List<&2, Nat>
  for +x: List<&2, Bool>
  {Source.run(f, c, i, Nil{}, m, gs) == Nt.End.wrong{} : Nt.End} |
    {Wa.Wasm.run(f, w, i, Wa.Wasm.Engine{m, gs, a, cs, x}) == End.run(Source.run(f, c, i, Nil{}, m, gs)) : Wa.Wasm.Outcome} |
    {Wa.Wasm.run(f, w, i, Wa.Wasm.Engine{m, gs, a, cs, x}) == Wa.Wasm.Outcome.not_done{} : Wa.Wasm.Outcome} |
    {Wa.Wasm.run(f, w, i, Wa.Wasm.Engine{m, gs, a, cs, x}) == Wa.Wasm.Outcome.out_of_stack{} : Wa.Wasm.Outcome} |
    {Wa.Wasm.run(f, w, i, Wa.Wasm.Engine{m, gs, a, cs, x}) == Wa.Wasm.Outcome.refused{} : Wa.Wasm.Outcome}

law a_run_ends_when_its_program_does:
  for +c: Source
  for +ds: List<&2, Nat>
  for +w: List<&2, Word(8n)>
  for valid: {Nt.Program.is_valid(Source.program(c), ds) == True{} : Bool}
  for made: {Source.module(c) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}
  for +n: Nat
  exs f: Nat
  for +i: List<&2, Word(8n)>
  for +m: Word(64n)
  for +gs: List<&2, Bool>
  for +a: Bool
  for +cs: List<&2, Nat>
  for +x: List<&2, Bool>
  for known: {End.is_known(Source.run(n, c, i, Nil{}, m, gs)) == True{} : Bool}
  {Wa.Wasm.run(f, w, i, Wa.Wasm.Engine{m, gs, a, cs, x}) == End.run(Source.run(n, c, i, Nil{}, m, gs)) : Wa.Wasm.Outcome} |
    ({a == False{} : Bool} & {Wa.Wasm.run(f, w, i, Wa.Wasm.Engine{m, gs, a, cs, x}) == Wa.Wasm.Outcome.refused{} : Wa.Wasm.Outcome}) |
    ({Wa.Wasm.holds(cs, Pg.Program.frames()) == False{} : Bool} &
      {Wa.Wasm.run(f, w, i, Wa.Wasm.Engine{m, gs, a, cs, x}) == Wa.Wasm.Outcome.out_of_stack{} : Wa.Wasm.Outcome})

law a_run_is_in_the_subset:
  for +c: Source
  for +ds: List<&2, Nat>
  for +w: List<&2, Word(8n)>
  for valid: {Nt.Program.is_valid(Source.program(c), ds) == True{} : Bool}
  for made: {Source.module(c) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}
  for +f: Nat
  for +i: List<&2, Word(8n)>
  for +eng: Wa.Wasm.Engine
  {Wa.Wasm.run(f, w, i, eng) != Wa.Wasm.Outcome.unsupported{} : Wa.Wasm.Outcome}
