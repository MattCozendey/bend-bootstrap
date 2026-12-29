# Spirv: the laws of README 2.5 for the target of README 3.2
# ==========================================================
#
# For every book bytes p, a program that the kernel accepts or not, each amount of
# optimization n, each input i and responses rs. A program that asks for nothing is a session
# that ends in its first turn, so these laws are also about it.

import Base
import ../../Program/impl.bend as Pg
import ../../Spirv/impl.bend as Sv
import ../../Session/impl.bend as Sn
import ./Build/impl.bend as C

# the memory that a SPIR-V run needs for the book p: Session.need plus 960 more bytes per node of p
# (1024 bytes per node in all for the fixed-width shader bytecode and frame buffers)
def Spirv.need(+p: List<&2, Word(8n)>, i: List<&2, Word(8n)>, rs: List<&2, List<&2, Word(8n)>>, ns: List<&2, Nat>) -> Nat:
  Nat.add(Sn.Session.need(p, i, rs, ns), Nat.mul(960n, Pg.Program.size(p)))

# the end of a run that shows the trace tr
def Outcome.of(tr: Sn.Session.Trace) -> Sv.Spirv.Outcome:
  match tr:
    case Sn.Session.Trace.halt{reqs, out}:
      Sv.Spirv.Outcome.halt{reqs, out}
    case Sn.Session.Trace.yield{reqs}:
      Sv.Spirv.Outcome.yield{reqs}

# LAW, no wrong result: what the compiled program gives is what Eval gives
law no_wrong_trace:
  for +n: Nat
  for +f: Nat
  for +p: List<&2, Word(8n)>
  for +i: List<&2, Word(8n)>
  for +rs: List<&2, List<&2, Word(8n)>>
  for +d: Sv.Spirv.Driver
  for +tr: Sn.Session.Trace
  for e: {Sv.Spirv.run(f, C.Bytes.build(n, p), i, rs, d) == Outcome.of(tr) : Sv.Spirv.Outcome}
  exs ns: List<&2, Nat>
  {Sn.Session.gives(p, i, rs, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>}

# LAW, no other failure: when Eval gives a result, the compiled program gives it, runs out of
# memory, or the driver refuses its modules; in one fuel f for all drivers of m pages
# and k groups
law no_other_failure:
  for +n: Nat
  for +p: List<&2, Word(8n)>
  for +i: List<&2, Word(8n)>
  for +rs: List<&2, List<&2, Word(8n)>>
  for +ns: List<&2, Nat>
  for +tr: Sn.Session.Trace
  for +m: Word(64n)
  for +k: Word(16n)
  for e: {Sn.Session.gives(p, i, rs, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>}
  exs f: Nat
  for +d: Sv.Spirv.Driver
  for of: {Sv.Spirv.Driver.pages(d) == m : Word(64n)}
  for ok: {Sv.Spirv.Driver.groups(d) == k : Word(16n)}
  {Sv.Spirv.run(f, C.Bytes.build(n, p), i, rs, d) == Outcome.of(tr) : Sv.Spirv.Outcome} |
    {Sv.Spirv.run(f, C.Bytes.build(n, p), i, rs, d) == Sv.Spirv.Outcome.out_of_memory{} : Sv.Spirv.Outcome} |
    {Sv.Spirv.run(f, C.Bytes.build(n, p), i, rs, d) == Sv.Spirv.Outcome.refused{} : Sv.Spirv.Outcome}

# LAW, enough memory: on a driver that accepts the modules and grants each request for pages
# within the memory that Spirv.need asks for, the compiled program gives what Eval gives. More
# lanes need no more memory
law enough_memory:
  for +n: Nat
  for +p: List<&2, Word(8n)>
  for +i: List<&2, Word(8n)>
  for +rs: List<&2, List<&2, Word(8n)>>
  for +ns: List<&2, Nat>
  for +tr: Sn.Session.Trace
  for +m: Word(64n)
  for +k: Word(16n)
  for e: {Sn.Session.gives(p, i, rs, ns) == Some{tr} : Maybe<&2, Sn.Session.Trace>}
  for big: {Nat.is_le(Spirv.need(p, i, rs, ns), Sv.Spirv.memory(m)) == True{} : Bool}
  exs f: Nat
  for +d: Sv.Spirv.Driver
  for of: {Sv.Spirv.Driver.pages(d) == m : Word(64n)}
  for ok: {Sv.Spirv.Driver.groups(d) == k : Word(16n)}
  for open: {Sv.Spirv.Driver.is_open(d) == True{} : Bool}
  {Sv.Spirv.run(f, C.Bytes.build(n, p), i, rs, d) == Outcome.of(tr) : Sv.Spirv.Outcome}

# LAW, in the subset: the compiled program never comes to what the model does not cover, to
# what the specs leave undefined, or to a dispatch that takes too long
law in_subset:
  for +n: Nat
  for +f: Nat
  for +p: List<&2, Word(8n)>
  for +i: List<&2, Word(8n)>
  for +rs: List<&2, List<&2, Word(8n)>>
  for +d: Sv.Spirv.Driver
  {Sv.Spirv.run(f, C.Bytes.build(n, p), i, rs, d) != Sv.Spirv.Outcome.unsupported{} : Sv.Spirv.Outcome}
