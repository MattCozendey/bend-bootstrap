# link: a SPIR-V program does what its Native program does
# ========================================================
#
# Native says what a program of the low language does (Nt.Program.run). These laws
# say that its SPIR-V program does the same on each driver, up to driver refusal and
# out of memory. They hold for any functions that make a valid program (Nt.Program.is_valid).

import Base
import ../tuning.bend as Tune
import ../../shared/outcome.bend as Oc
import ../../../Shared/shared.bend as Sd
import ../Model/impl.bend as Sv
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Runtime/program.bend as Rup
import ../Machine/impl.bend as Ma
import ../Code/impl.bend as Cd
import ./impl.bend as Lk

# Sources
# -------

def Funs.bodies(fs: List<&2, Nt.Fun>, r: List<&2, Cd.Body>) -> List<&2, Cd.Body>:
  match fs:
    case Nil{}:
      r
    case Con{f, rest}:
      Con{Cd.Fun.body(f), Funs.bodies(rest, r)}

def Parts.bodies(ps: List<&2, Nt.Part>, r: List<&2, Cd.Body>) -> List<&2, Cd.Body>:
  match ps:
    case Nil{}:
      r
    case Con{Nt.Part{_, fs}, rest}:
      Funs.bodies(fs, Parts.bodies(rest, r))

def Source.bodies(c: Rup.Source) -> List<&2, Cd.Body>:
  match c:
    case Rup.Source{rs, ss, ps}:
      Parts.bodies(ps, Funs.bodies(rs, Funs.bodies(ss, Nil{})))

def U32.bytes(x: U32, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match x:
    case U32{+w}:
      +l = Sd.Word.low(16n, 16n, w)
      +h = Sd.Word.high(16n, 16n, w)
      Con{Sd.Word.low(8n, 8n, l), Con{Sd.Word.high(8n, 8n, l), Con{Sd.Word.low(8n, 8n, h), Con{Sd.Word.high(8n, 8n, h), r}}}}

def Words.bytes(ws: List<&2, U32>, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match ws:
    case Nil{}:
      r
    case Con{x, rest}:
      U32.bytes(x, Words.bytes(rest, r))

def Code.bytes(+ms: List<&2, U32>, code: List<&2, U32>) -> List<&2, Word(8n)>:
  match code:
    case Nil{}:
      U32.bytes(1, U32.bytes(U32.from_nat(List.length(&2, U32, ms)), Words.bytes(ms, Nil{})))
    case Con{x, rest}:
      U32.bytes(1, U32.bytes(U32.from_nat(List.length(&2, U32, ms)), Words.bytes(ms, U32.bytes(x, Words.bytes(rest, Nil{})))))

def Code.bytes.box(b: Lk.Box, code: List<&2, U32>) -> List<&2, Word(8n)>:
  match code:
    case Nil{}:
      Code.bytes(Lk.Box.words(b), Nil{})
    case Con{x, rest}:
      Code.bytes(Lk.Box.words(b), Con{x, rest})

def Bodies.bytes.of(+b: Lk.Box, bs: List<&2, Cd.Body>, most: U32) -> Maybe<&2, List<&2, Word(8n)>>:
  Maybe.map(&2, List<&2, U32>, List<&2, Word(8n)>, ws => Code.bytes.box(b, ws), Lk.Program.code.box(b, bs, most))

def Bodies.bytes(bs: List<&2, Cd.Body>, most: U32) -> Maybe<&2, List<&2, Word(8n)>>:
  Bodies.bytes.of(Lk.Box{}, bs, most)

def Source.bytes(c: Rup.Source, most: U32) -> Maybe<&2, List<&2, Word(8n)>>:
  Bodies.bytes(Source.bodies(c), most)

# the most pages a SPIR-V buffer may have for a driver of m pages
def Pages(m: Word(64n)) -> Nat:
  Nat.min(Word.to_nat(64n, m), 65535n)

# whether e says how the program ends
def End.is_known(e: Nt.End) -> Bool:
  match e:
    case Nt.End.wrong{}:
      False{}
    case Nt.End.more{}:
      False{}
    case _:
      True{}

# the SPIR-V outcome that corresponds to e
def End.outcome(e: Nt.End) -> Oc.Outcome:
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
      Oc.Outcome.no_result{}
    case _:
      Oc.Outcome.not_done{}

# Laws
# ----

# LAW, no other end: with fuel f, a SPIR-V run ends as its Native program does for some
# fuel f0 and grow answers oks, or does not finish, runs out of memory, or is refused
law a_run_ends_only_as_its_program_does:
  for +c: Rup.Source
  for +ds: List<&2, Nat>
  for +most: U32
  for +w: List<&2, Word(8n)>
  for valid: {Nt.Program.is_valid(Rup.Source.program(~Tune.layout(), c), ds) == True{} : Bool}
  for made: {Source.bytes(c, most) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}
  for +f: Nat
  for +i: List<&2, Word(8n)>
  for +rs: List<&2, List<&2, Word(8n)>>
  for +m: Word(64n)
  for +grows: List<&2, Maybe<&2, Nat>>
  for +ok: Bool
  for +rounds: List<&2, Sv.Spirv.Round>
  for +k: Word(16n)
  for +order: List<&2, Nat>
  exs f0: Nat
  exs oks: List<&2, Bool>
  {Nt.Program.run(f0, Rup.Source.program(~Tune.layout(), c), i, rs, Pages(m), oks) == Nt.End.wrong{} : Nt.End} |
    {Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, ok, rounds, k, order}) == End.outcome(Nt.Program.run(f0, Rup.Source.program(~Tune.layout(), c), i, rs, Pages(m), oks)) : Oc.Outcome} |
    {Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, ok, rounds, k, order}) == Oc.Outcome.not_done{} : Oc.Outcome} |
    {Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, ok, rounds, k, order}) == Oc.Outcome.out_of_memory{} : Oc.Outcome} |
    {Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, ok, rounds, k, order}) == Oc.Outcome.refused{} : Oc.Outcome}

# LAW, an end: when the Native program ends within n for every grow sequence oks, the SPIR-V
# program ends within one fuel f for all drivers of m pages and k groups by default, in the same way,
# out of memory, or refused
law a_run_ends_when_its_program_does:
  for +c: Rup.Source
  for +ds: List<&2, Nat>
  for +most: U32
  for +w: List<&2, Word(8n)>
  for valid: {Nt.Program.is_valid(Rup.Source.program(~Tune.layout(), c), ds) == True{} : Bool}
  for made: {Source.bytes(c, most) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}
  for +n: Nat
  for +i: List<&2, Word(8n)>
  for +rs: List<&2, List<&2, Word(8n)>>
  for +m: Word(64n)
  for +k: Word(16n)
  exs f: Nat
  for +grows: List<&2, Maybe<&2, Nat>>
  for +ok: Bool
  for +rounds: List<&2, Sv.Spirv.Round>
  for +order: List<&2, Nat>
  exs oks: List<&2, Bool>
  for known: {End.is_known(Nt.Program.run(n, Rup.Source.program(~Tune.layout(), c), i, rs, Pages(m), oks)) == True{} : Bool}
  {Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, ok, rounds, k, order}) == End.outcome(Nt.Program.run(n, Rup.Source.program(~Tune.layout(), c), i, rs, Pages(m), oks)) : Oc.Outcome} |
    {Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, ok, rounds, k, order}) == Oc.Outcome.out_of_memory{} : Oc.Outcome} |
    {Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, ok, rounds, k, order}) == Oc.Outcome.refused{} : Oc.Outcome}

# LAW, enough memory: when frames fit in Pages(m) and the driver is open (accepts modules
# and grants every grow within m pages), the SPIR-V program gives what Native gives with Nil{}
law a_run_ends_with_enough_memory:
  for +c: Rup.Source
  for +ds: List<&2, Nat>
  for +most: U32
  for +w: List<&2, Word(8n)>
  for valid: {Nt.Program.is_valid(Rup.Source.program(~Tune.layout(), c), ds) == True{} : Bool}
  for made: {Source.bytes(c, most) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}
  for +n: Nat
  for +i: List<&2, Word(8n)>
  for +rs: List<&2, List<&2, Word(8n)>>
  for +m: Word(64n)
  for +k: Word(16n)
  for frames_fit: {Nat.is_le(U32.to_nat(Lk.Frames.pages(U32.from_nat(Lk.Bodies.top(Source.bodies(c), 8n)))), Pages(m)) == True{} : Bool}
  for known: {End.is_known(Nt.Program.run(n, Rup.Source.program(~Tune.layout(), c), i, rs, Pages(m), Nil{})) == True{} : Bool}
  exs f: Nat
  for +grows: List<&2, Maybe<&2, Nat>>
  for +rounds: List<&2, Sv.Spirv.Round>
  for +order: List<&2, Nat>
  for grants: {Sv.Spirv.grants(grows) == True{} : Bool}
  {Sv.Spirv.run(f, w, i, rs, Sv.Spirv.Driver{m, grows, True{}, rounds, k, order}) == End.outcome(Nt.Program.run(n, Rup.Source.program(~Tune.layout(), c), i, rs, Pages(m), Nil{})) : Oc.Outcome}

# LAW, in the subset: a run of a valid compiled SPIR-V program that is never wrong is never unsupported
law a_run_is_in_the_subset:
  for +c: Rup.Source
  for +ds: List<&2, Nat>
  for +most: U32
  for +w: List<&2, Word(8n)>
  for valid: {Nt.Program.is_valid(Rup.Source.program(~Tune.layout(), c), ds) == True{} : Bool}
  for made: {Source.bytes(c, most) == Some{w} : Maybe<&2, List<&2, Word(8n)>>}
  for +f: Nat
  for +i: List<&2, Word(8n)>
  for +rs: List<&2, List<&2, Word(8n)>>
  for +d: Sv.Spirv.Driver
  for safe: @+f0: Nat -> @+oks: List<&2, Bool> ->
    {Nt.Program.run(f0, Rup.Source.program(~Tune.layout(), c), i, rs, Pages(Sv.Spirv.Driver.pages(d)), oks) != Nt.End.wrong{} : Nt.End}
  {Sv.Spirv.run(f, w, i, rs, d) != Oc.Outcome.unsupported{} : Oc.Outcome}
