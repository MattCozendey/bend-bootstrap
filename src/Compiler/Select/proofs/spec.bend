# selection: the functions of the low language do what the blocks do
# ==================================================================
#
# A program in Flow (Flow/spec.bend: Prog) and the program in the low language that Select
# and Runtime make of it (Prog.source) are run turn by turn, on an input and on the
# answers that the host has for the program's requests. A batch program is the case of no
# answers. The run in the low language is Nt.Program.run: on an engine that gives a
# memory at most max pages and has the answers oks to its grows.

import Base
import ./layout.bend as Lm
import ../../shared.bend as Cfg
import ../../Native/impl.bend as Nt
import ../../Flow/spec.bend as Fs
import ../impl.bend as Sl
import ../../Runtime/impl.bend as Rt
import ../../Runtime/program.bend as Rup

# Programs
# --------

def Parts.native(~limits: Cfg.Limits, ps: List<&2, Fs.Part>) -> List<&2, Nt.Part>:
  match ps:
    case Nil{}:
      Nil{}
    case Con{Fs.Part{h, bs}, rest}:
      Con{Nt.Part{h, Sl.Home.funs(~limits, bs)}, Parts.native(~limits, rest)}

# the functions that Select and Runtime make of p, as the linker takes them
def Prog.source(~memory: Rt.Layout, ~limits: Cfg.Limits, p: Fs.Prog) -> Rup.Source:
  match p:
    case Fs.Prog{st, ps}:
      Rup.Source{Rt.Runtime.funs(~memory), Sl.Home.funs(~limits, st), Parts.native(~limits, ps)}

# Ends
# ----

# e says what the program does: it gives a result, waits for an answer, or has no
# result
def End.is_said(e: Nt.End) -> Bool:
  match e:
    case Nt.End.halt{_, _}:
      True{}
    case Nt.End.yield{_}:
      True{}
    case Nt.End.none{}:
      True{}
    case Nt.End.trap{}:
      True{}
    case _:
      False{}

# what it says: a trap is a run with no result
def End.said(e: Nt.End) -> Nt.End:
  match e:
    case Nt.End.trap{}:
      Nt.End.none{}
    case e0:
      e0

# at most how many pages an engine gives a memory with addresses of 32 bits
def Pages.fit(max: Nat) -> Data:
  {Nat.is_le(max, 65536n) == True{} : Bool}

# Memory
# ------

# the words of memory for a run that holds at most w words where a block ends, and whose
# blocks ask for at most m words. The collector needs three times what it finds, and two
# times what a block asks for (gc_spec.bend); the rest, k, is the same for all programs
def Need.words(w: Nat, m: Nat, k: Nat) -> Nat:
  Nat.add(Nat.mul(3n, w), Nat.add(Nat.mul(2n, m), k))

# Laws
# ----

# LAW, no wrong end: what the run in the low language says, the run in Flow says too
law a_run_says_what_flow_says:
  for ~memory: Unit -> Lm.Memory
  for ~limits: Cfg.Limits
  for +p: Fs.Prog
  for ok: {Fs.Prog.is_ok(p) == True{} : Bool}
  for +i: List<&2, Word(8n)>
  for +rs: List<&2, List<&2, Word(8n)>>
  for safe: Fs.Safe(p, i, rs)
  for +n: Nat
  for +max: Nat
  for few: Pages.fit(max)
  for +oks: List<&2, Bool>
  for said: {End.is_said(Nt.Program.run(n, Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), Prog.source(~Lm.Memory.layout(memory(Unit{})), ~limits, p)), i, rs, max, oks)) == True{} : Bool}
  exs m: Nat
  {Fs.Flow.run(m, p, i, rs) == End.said(Nt.Program.run(n, Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), Prog.source(~Lm.Memory.layout(memory(Unit{})), ~limits, p)), i, rs, max, oks)) : Nt.End}

# LAW, no other end: what the run in Flow says, the run in the low language says too,
# after one number of steps n for all engines, or it ends for want of memory
law flow_says_what_a_run_says:
  for ~memory: Unit -> Lm.Memory
  for ~limits: Cfg.Limits
  for +p: Fs.Prog
  for ok: {Fs.Prog.is_ok(p) == True{} : Bool}
  for +i: List<&2, Word(8n)>
  for +rs: List<&2, List<&2, Word(8n)>>
  for +m: Nat
  for said: {End.is_said(Fs.Flow.run(m, p, i, rs)) == True{} : Bool}
  exs n: Nat
  for +max: Nat
  for few: Pages.fit(max)
  for +oks: List<&2, Bool>
  {End.said(Nt.Program.run(n, Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), Prog.source(~Lm.Memory.layout(memory(Unit{})), ~limits, p)), i, rs, max, oks)) == Fs.Flow.run(m, p, i, rs) : Nt.End} |
    {Nt.Program.run(n, Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), Prog.source(~Lm.Memory.layout(memory(Unit{})), ~limits, p)), i, rs, max, oks) == Nt.End.memory{} : Nt.End}

# LAW, enough memory: when the run in Flow says something within m steps for each turn,
# the run in the low language never ends for want of memory on an engine that grants
# each grow and has the memory for the most words that Flow's run holds. A block that Select
# joins with others may ask for 262144 words (Sl.Join.room)
law a_run_has_enough_memory:
  for ~memory: Unit -> Lm.Memory
  for ~limits: Cfg.Limits
  for +p: Fs.Prog
  for ok: {Fs.Prog.is_ok(p) == True{} : Bool}
  for +i: List<&2, Word(8n)>
  for +rs: List<&2, List<&2, Word(8n)>>
  for +m: Nat
  for said: {End.is_said(Fs.Flow.run(m, p, i, rs)) == True{} : Bool}
  for +max: Nat
  for few: Pages.fit(max)
  for big: {Nat.is_le(Need.words(Fs.Flow.words(m, p, i, rs), Nat.max(Fs.Prog.room(p, i, rs), U32.to_nat(262144)), U32.to_nat(1051000)), Nat.mul(max, Nt.Page.words())) == True{} : Bool}
  for +n: Nat
  {Nt.Program.run(n, Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), Prog.source(~Lm.Memory.layout(memory(Unit{})), ~limits, p)), i, rs, max, Nil{}) != Nt.End.memory{} : Nt.End}

# LAW: the run in the low language never does what no code of the compiler does
law a_run_is_never_wrong:
  for ~memory: Unit -> Lm.Memory
  for ~limits: Cfg.Limits
  for +p: Fs.Prog
  for ok: {Fs.Prog.is_ok(p) == True{} : Bool}
  for +i: List<&2, Word(8n)>
  for +rs: List<&2, List<&2, Word(8n)>>
  for safe: Fs.Safe(p, i, rs)
  for +n: Nat
  for +max: Nat
  for few: Pages.fit(max)
  for +oks: List<&2, Bool>
  {Nt.Program.run(n, Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), Prog.source(~Lm.Memory.layout(memory(Unit{})), ~limits, p)), i, rs, max, oks) != Nt.End.wrong{} : Nt.End}

# LAW: the program is valid, also in the code that never runs. ds: how many calls each
# function of the runtime may be in
law a_program_is_valid:
  for ~memory: Unit -> Lm.Memory
  for ~limits: Cfg.Limits
  for +p: Fs.Prog
  for ok: {Fs.Prog.is_ok(p) == True{} : Bool}
  exs ds: List<&2, Nat>
  {Nt.Program.is_valid(Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), Prog.source(~Lm.Memory.layout(memory(Unit{})), ~limits, p)), ds) == True{} : Bool}

# Programs that end at once
# -------------------------
#
# Bytes that are no book, and a book that is too large, have a program that takes its input
# and ends with a status (Build: Status.module).

def Status.word(none: Bool) -> Nt.Wd:
  match none:
    case True{}:
      Nt.Status.none()
    case False{}:
      Nt.Status.memory()

# how it ends
def Status.end(none: Bool) -> Nt.End:
  match none:
    case True{}:
      Nt.End.none{}
    case False{}:
      Nt.End.memory{}

def Status.source(~memory: Rt.Layout, none: Bool) -> Rup.Source:
  Rup.Source{Rt.Runtime.funs(~memory), [Nt.Fun{Nt.Fn.rt{Rt.Rt.start()}, 2n, Nt.Ins.ret{Nt.Exp.imm{Status.word(none)}}}], Nil{}}

# LAW: it ends in no other way, but for want of memory for the input
law a_status_ends_only_so:
  for ~memory: Unit -> Lm.Memory
  for +none: Bool
  for +i: List<&2, Word(8n)>
  for +rs: List<&2, List<&2, Word(8n)>>
  for +n: Nat
  for +max: Nat
  for few: Pages.fit(max)
  for +oks: List<&2, Bool>
  {Nt.Program.run(n, Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), Status.source(~Lm.Memory.layout(memory(Unit{})), none)), i, rs, max, oks) == Status.end(none) : Nt.End} |
    {Nt.Program.run(n, Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), Status.source(~Lm.Memory.layout(memory(Unit{})), none)), i, rs, max, oks) == Nt.End.memory{} : Nt.End} |
    {Nt.Program.run(n, Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), Status.source(~Lm.Memory.layout(memory(Unit{})), none)), i, rs, max, oks) == Nt.End.more{} : Nt.End}

# LAW: it ends, after one number of steps n for all engines
law a_status_ends:
  for ~memory: Unit -> Lm.Memory
  for +none: Bool
  for +i: List<&2, Word(8n)>
  for +rs: List<&2, List<&2, Word(8n)>>
  exs n: Nat
  for +max: Nat
  for few: Pages.fit(max)
  for +oks: List<&2, Bool>
  {Nt.Program.run(n, Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), Status.source(~Lm.Memory.layout(memory(Unit{})), none)), i, rs, max, oks) == Status.end(none) : Nt.End} |
    {Nt.Program.run(n, Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), Status.source(~Lm.Memory.layout(memory(Unit{})), none)), i, rs, max, oks) == Nt.End.memory{} : Nt.End}

# LAW: it is valid
law a_status_is_valid:
  for ~memory: Unit -> Lm.Memory
  for +none: Bool
  exs ds: List<&2, Nat>
  {Nt.Program.is_valid(Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), Status.source(~Lm.Memory.layout(memory(Unit{})), none)), ds) == True{} : Bool}
