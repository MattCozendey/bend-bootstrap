# selection: the functions of the low language do what the blocks do
# ==================================================================
#
# A program in Flow (flow.bend: Prog) and the program that Select and Runtime make of
# it (Prog.native) are run turn by turn, on an input and on the answers that the host
# has for the program's requests. A batch program is the case of no answers. The run
# in the low language is Nt.Program.run: on an engine that gives a memory at most max
# pages and has the answers oks to its grows.

import Base
import ../../Native/impl.bend as Nt
import ../../Runtime/proofs/gc_spec.bend as Gc
import ./flow.bend as S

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

# no run of p on this input and these answers takes a value for what it is not
# (S.Run.step), whatever its number of steps
def Safe(p: S.Prog, i: List<&2, Word(8n)>, rs: List<&2, List<&2, Word(8n)>>) -> Type:
  @+n: Nat -> {S.Flow.run(n, p, i, rs) != Nt.End.wrong{} : Nt.End}

# at most how many pages an engine gives a memory with addresses of 32 bits
def Pages.fit(max: Nat) -> Data:
  {Nat.is_le(max, 65536n) == True{} : Bool}

# Memory
# ------

# the words of memory that a run needs which holds at most w words where a block ends,
# and whose blocks ask for at most m words of room. A collection finds some words more:
# the bottom frame, and the pairs of a constructor that Rt.eval has taken apart. And the
# functions of the runtime ask for some words too
def Need.words(w: Nat, m: Nat) -> Nat:
  Gc.Need.words(Nat.add(64n, w), Nat.add(64n, m))

# Laws
# ----

# LAW, no wrong end: what the run in the low language says, the run in Flow says too
law a_run_says_what_flow_says:
  for +p: S.Prog
  for ok: {S.Prog.is_ok(p) == True{} : Bool}
  for +i: List<&2, Word(8n)>
  for +rs: List<&2, List<&2, Word(8n)>>
  for safe: Safe(p, i, rs)
  for +n: Nat
  for +max: Nat
  for few: Pages.fit(max)
  for +oks: List<&2, Bool>
  for said: {End.is_said(Nt.Program.run(n, S.Prog.native(p), i, rs, max, oks)) == True{} : Bool}
  exs m: Nat
  {S.Flow.run(m, p, i, rs) == End.said(Nt.Program.run(n, S.Prog.native(p), i, rs, max, oks)) : Nt.End}

# LAW, no other end: what the run in Flow says, the run in the low language says too,
# after one number of steps n for all engines, or it ends for want of memory
law flow_says_what_a_run_says:
  for +p: S.Prog
  for ok: {S.Prog.is_ok(p) == True{} : Bool}
  for +i: List<&2, Word(8n)>
  for +rs: List<&2, List<&2, Word(8n)>>
  for +m: Nat
  for said: {End.is_said(S.Flow.run(m, p, i, rs)) == True{} : Bool}
  exs n: Nat
  for +max: Nat
  for few: Pages.fit(max)
  for +oks: List<&2, Bool>
  {End.said(Nt.Program.run(n, S.Prog.native(p), i, rs, max, oks)) == S.Flow.run(m, p, i, rs) : Nt.End} |
    {Nt.Program.run(n, S.Prog.native(p), i, rs, max, oks) == Nt.End.memory{} : Nt.End}

# LAW, enough memory: when the run in Flow says something within m steps for each turn,
# the run in the low language never ends for want of memory on an engine that grants
# each grow and has the memory for the most words that Flow's run holds
law a_run_has_enough_memory:
  for +p: S.Prog
  for ok: {S.Prog.is_ok(p) == True{} : Bool}
  for +i: List<&2, Word(8n)>
  for +rs: List<&2, List<&2, Word(8n)>>
  for +m: Nat
  for said: {End.is_said(S.Flow.run(m, p, i, rs)) == True{} : Bool}
  for +max: Nat
  for few: Pages.fit(max)
  for big: {Nat.is_le(Need.words(S.Flow.words(m, p, i, rs), S.Prog.room(p, i, rs)), Nat.mul(max, Nt.Page.words())) == True{} : Bool}
  for +n: Nat
  {Nt.Program.run(n, S.Prog.native(p), i, rs, max, Nil{}) != Nt.End.memory{} : Nt.End}

# LAW: the run in the low language never does what no code of the compiler does
law a_run_is_never_wrong:
  for +p: S.Prog
  for ok: {S.Prog.is_ok(p) == True{} : Bool}
  for +i: List<&2, Word(8n)>
  for +rs: List<&2, List<&2, Word(8n)>>
  for safe: Safe(p, i, rs)
  for +n: Nat
  for +max: Nat
  for few: Pages.fit(max)
  for +oks: List<&2, Bool>
  {Nt.Program.run(n, S.Prog.native(p), i, rs, max, oks) != Nt.End.wrong{} : Nt.End}

# LAW: the program is valid, also in the code that never runs. ds: how many calls each
# function of the runtime may be in
law a_program_is_valid:
  for +p: S.Prog
  for ok: {S.Prog.is_ok(p) == True{} : Bool}
  exs ds: List<&2, Nat>
  {Nt.Program.is_valid(S.Prog.native(p), ds) == True{} : Bool}
