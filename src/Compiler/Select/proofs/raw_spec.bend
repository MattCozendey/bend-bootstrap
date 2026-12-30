# selection: the functions of blocks that are not joined first
# ============================================================
#
# The laws of spec.bend, for the functions that Select makes of the blocks as they are
# (Sl.Blocks.sel). Joining (Sl.Home.blocks) is a matter of Flow alone, so the laws of spec.bend
# follow from these and from what joining keeps.

import Base
import ./layout.bend as Lm
import ../../Native/impl.bend as Nt
import ../../Flow/spec.bend as Fs
import ../impl.bend as Sl
import ../../Runtime/impl.bend as Rt
import ./spec.bend as Ss
import ../../Runtime/program.bend as Rup

# Programs
# --------

def Parts.sel(ps: List<&2, Fs.Part>) -> List<&2, Nt.Part>:
  match ps:
    case Nil{}:
      Nil{}
    case Con{Fs.Part{h, bs}, rest}:
      Con{Nt.Part{h, Sl.Blocks.sel(bs)}, Parts.sel(rest)}

def Prog.sel(~memory: Rt.Layout, p: Fs.Prog) -> Rup.Source:
  match p:
    case Fs.Prog{st, ps}:
      Rup.Source{Rt.Runtime.funs(~memory), Sl.Blocks.sel(st), Parts.sel(ps)}

# Laws
# ----

# LAW, no wrong end: what the run in the low language says, the run in Flow says too
law a_run_says_what_flow_says:
  for ~memory: Unit -> Lm.Memory
  for +p: Fs.Prog
  for ok: {Fs.Prog.is_ok(p) == True{} : Bool}
  for +i: List<&2, Word(8n)>
  for +rs: List<&2, List<&2, Word(8n)>>
  for safe: Fs.Safe(p, i, rs)
  for +n: Nat
  for +max: Nat
  for few: Ss.Pages.fit(max)
  for +oks: List<&2, Bool>
  for said: {Ss.End.is_said(Nt.Program.run(n, Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), Prog.sel(~Lm.Memory.layout(memory(Unit{})), p)), i, rs, max, oks)) == True{} : Bool}
  exs m: Nat
  {Fs.Flow.run(m, p, i, rs) == Ss.End.said(Nt.Program.run(n, Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), Prog.sel(~Lm.Memory.layout(memory(Unit{})), p)), i, rs, max, oks)) : Nt.End}

# LAW, no other end: what the run in Flow says, the run in the low language says too,
# after one number of steps n for all engines, or it ends for want of memory
law flow_says_what_a_run_says:
  for ~memory: Unit -> Lm.Memory
  for +p: Fs.Prog
  for ok: {Fs.Prog.is_ok(p) == True{} : Bool}
  for +i: List<&2, Word(8n)>
  for +rs: List<&2, List<&2, Word(8n)>>
  for +m: Nat
  for said: {Ss.End.is_said(Fs.Flow.run(m, p, i, rs)) == True{} : Bool}
  exs n: Nat
  for +max: Nat
  for few: Ss.Pages.fit(max)
  for +oks: List<&2, Bool>
  {Ss.End.said(Nt.Program.run(n, Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), Prog.sel(~Lm.Memory.layout(memory(Unit{})), p)), i, rs, max, oks)) == Fs.Flow.run(m, p, i, rs) : Nt.End} |
    {Nt.Program.run(n, Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), Prog.sel(~Lm.Memory.layout(memory(Unit{})), p)), i, rs, max, oks) == Nt.End.memory{} : Nt.End}

# LAW, enough memory: when the run in Flow says something within m steps for each turn,
# the run in the low language never ends for want of memory on an engine that grants
# each grow and has the memory for the most words that Flow's run holds
law a_run_has_enough_memory:
  for ~memory: Unit -> Lm.Memory
  for +p: Fs.Prog
  for ok: {Fs.Prog.is_ok(p) == True{} : Bool}
  for +i: List<&2, Word(8n)>
  for +rs: List<&2, List<&2, Word(8n)>>
  for +m: Nat
  for said: {Ss.End.is_said(Fs.Flow.run(m, p, i, rs)) == True{} : Bool}
  for +max: Nat
  for few: Ss.Pages.fit(max)
  for big: {Nat.is_le(Ss.Need.words(Fs.Flow.words(m, p, i, rs), Fs.Prog.room(p, i, rs), U32.to_nat(1051000)), Nat.mul(max, Nt.Page.words())) == True{} : Bool}
  for +n: Nat
  {Nt.Program.run(n, Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), Prog.sel(~Lm.Memory.layout(memory(Unit{})), p)), i, rs, max, Nil{}) != Nt.End.memory{} : Nt.End}

# LAW: the run in the low language never does what no code of the compiler does
law a_run_is_never_wrong:
  for ~memory: Unit -> Lm.Memory
  for +p: Fs.Prog
  for ok: {Fs.Prog.is_ok(p) == True{} : Bool}
  for +i: List<&2, Word(8n)>
  for +rs: List<&2, List<&2, Word(8n)>>
  for safe: Fs.Safe(p, i, rs)
  for +n: Nat
  for +max: Nat
  for few: Ss.Pages.fit(max)
  for +oks: List<&2, Bool>
  {Nt.Program.run(n, Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), Prog.sel(~Lm.Memory.layout(memory(Unit{})), p)), i, rs, max, oks) != Nt.End.wrong{} : Nt.End}

# LAW: the program is valid, also in the code that never runs. ds: how many calls each
# function of the runtime may be in
law a_program_is_valid:
  for ~memory: Unit -> Lm.Memory
  for +p: Fs.Prog
  for ok: {Fs.Prog.is_ok(p) == True{} : Bool}
  exs ds: List<&2, Nat>
  {Nt.Program.is_valid(Rup.Source.program(~Lm.Memory.layout(memory(Unit{})), Prog.sel(~Lm.Memory.layout(memory(Unit{})), p)), ds) == True{} : Bool}
