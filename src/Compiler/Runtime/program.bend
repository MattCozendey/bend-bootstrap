# The program that a compile makes of the functions of the runtime and of the defs
# ================================================================================

import Base
import ../Native/impl.bend as Nt
import ./impl.bend as Rt

# the functions of a module: those of the runtime, those that start the program, and
# the others by their homes
type Source is Data:
  Source{rs: List<&2, Nt.Fun>, ss: List<&2, Nt.Fun>, ps: List<&2, Nt.Part>}

# the registers at the start: hp, lim, from, to, top, full, end and next
def Start.regs(~memory: Rt.Layout) -> List<&2, Nt.Wd>:
  [Nt.Wd.adr{Rt.Nursery.start(~memory)}, Nt.Wd.adr{Rt.Nursery.lim(~memory)}, Nt.Wd.adr{Rt.Old.start(~memory)}, Nt.Wd.adr{Nat.add(Rt.Old.slack(~memory), Rt.Old.start(~memory))}, Nt.Wd.adr{Rt.Old.start(~memory)},
    Nt.Wd.adr{Nat.add(Rt.Old.slack(~memory), Rt.Old.start(~memory))}, Nt.Wd.adr{Nat.mul(Rt.Start.pages(~memory), Nt.Page.words())}, Nt.Wd.nil{}]

def Source.program(~memory: Rt.Layout, c: Source) -> Nt.Program:
  match c:
    case Source{rs, ss, ps}:
      Nt.Program{Con{Nt.Part{Nt.Home.rt{}, List.append(&2, Nt.Fun, rs, ss)}, ps}, Rt.Rt.alloc(), Rt.Rt.run(), Start.regs(~memory), Rt.Start.pages(~memory)}

# Ends
# ----

# what the program does with the input i and the answers as, on an engine that gives a
# memory at most m pages (2^16 with addresses of 32 bits) and answers its grows with gs
def Source.run(~memory: Rt.Layout, n: Nat, c: Source, i: List<&2, Word(8n)>, as: List<&2, List<&2, Word(8n)>>, m: Word(64n), gs: List<&2, Bool>) -> Nt.End:
  Nt.Program.run(n, Source.program(~memory, c), i, as, Nat.min(Word.to_nat(64n, m), 65536n), gs)
