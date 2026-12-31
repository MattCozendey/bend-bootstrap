# Enough memory, for the state of the lanes
# =========================================
#
# TEXT of E1 of handover/lanes-memory.txt, for the clause of the first lane in lanes_now.bend. q has the limit of the turn: Lim.none says nothing, and Lim.most is for a driver that is open and has
# the memory of Spirv.need. Without a checkpoint the first lane has this limit. With one it has none: the checkpoint has it (Here.tight in Check.at), and a refusal goes back to it.
# first.back, first.none, first.free: what a step of the lane needs of it. ../../../../Compiler/Runtime/proofs/lane_limits.bend has the lemmas on the registers.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/lane_limits.bend as Ll
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss

# the registers r of the first lane have the limit of q
def Free(q: Ss.Fix, +r: Gc.Regs) -> Data:
  match q:
    case Ss.Fix{+y, +lq, +max, _, _}:
      Hp.Ex(List<&2, Bool>, oks => Ll.Limited(y, lq, max, oks, r))

# E1. ck: the call of the checkpoint, when there is one
def First(+q: Ss.Fix, ck: Maybe<&2, Ss.Call>, +r: Gc.Regs) -> Data:
  match ck:
    case None{}:
      Free(q, r)
    case Some{_}:
      Unit

def Here.regs(h: Ss.Here) -> Gc.Regs:
  match h:
    case Ss.Here{_, r, _, _, _}:
      r

# a program that is alone in its memory, as the checkpoint is, has the limit
def here.free(q: Ss.Fix, h: Ss.Here, t: Ss.Here.tight(q, h)) -> Hp.Ex(Gc.Regs, r => Free(q, r)):
  match q h t:
    case Ss.Fix{+y, +lq, +max, _, _} Ss.Here{+m, +r, +g, +new, +old} Tuple{Tuple{Tuple{_, Tuple{+f, +e}}, _}, _}:
      (r, (Hp.Eng.oks(g), (%e : Ll.Limited(y, lq, _, Hp.Eng.oks(g), r); Ll.limited(y, lq, Nil{}, r, g, f))))

# LAW: after the way back there is no checkpoint, and the first lane has the limit: the registers are those of h but for the end of the memory, which has grown
def first.back(q: Ss.Fix, h: Ss.Here, +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +end2: Nat, +next2: Nt.Wd, +le: Gc.Le(end, end2),
  +er: {Here.regs(h) == Gc.Regs{hp, lim, from, to, top, full, end, next} : Gc.Regs}, t: Ss.Here.tight(q, h)) -> First(q, None{}, Gc.Regs{hp, lim, from, to, top, full, end2, next2}):
  match q h er t:
    case Ss.Fix{+y, +lq, +max, _, _} Ss.Here{+m, +r, +g, +new, +old} er Tuple{Tuple{Tuple{_, Tuple{+f, +e}}, _}, _}:
      (Hp.Eng.oks(g), Ll.back(y, lq, max, Hp.Eng.oks(g), hp, lim, from, to, top, full, end, next, end2, next2, le,
        (%er : Ll.Limited(y, lq, max, Hp.Eng.oks(g), _); %e : Ll.Limited(y, lq, _, Hp.Eng.oks(g), r); Ll.limited(y, lq, Nil{}, r, g, f))))

# without a limit there is nothing to say
def first.none(+q: Ss.Fix, ck: Maybe<&2, Ss.Call>, +r: Gc.Regs, h: Free(q, r)) -> First(q, ck, r):
  match ck:
    case None{}:
      h
    case Some{_}:
      Unit{}
