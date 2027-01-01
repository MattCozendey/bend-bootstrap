# The number of the turns of a way
# ================================
#
# LAW Bound.law of ./lanes_hops_law.bend: an act of the lane that counts is a step of the model, and the two numbers of steps are one.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Native/proofs/passes.bend as P
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../../Link/proofs/ins.bend as I
import ../../Link/proofs/ins_walk.bend as Wk
import ../../Link/proofs/ruled_ins.bend as Iq
import ../../Link/proofs/ruled_ins_turns.bend as Itq
import ../../Link/proofs/ruled_ins_walk.bend as Wr
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/more.bend as Mo
import ../../Model/shared/memory.bend as Mm
import ./lanes_follow.bend as F
import ./lanes_hops.bend as Ho
import ./lanes_hops_law.bend as Hl
import ./lanes_mark_bound.bend as Bd
import ./lanes_state.bend as S
import ./lanes_track.bend as Tr
import ./lanes_ways.bend as Wy

def turns(ss: F.Sides()) -> Gc.Le(Wy.Turns(F.Lane.acts(ss)), F.Model.steps(ss)):
  match ss:
    case Nil{}:
      {==}
    case Con{F.Side.turn{}, +rest}:
      K.le.both(Wy.Turns(F.Lane.acts(rest)), F.Model.steps(rest), turns(rest))
    case Con{F.Side.bulk{_, _}, +rest}:
      K.le.both(Wy.Turns(F.Lane.acts(rest)), F.Model.steps(rest), turns(rest))
    case Con{F.Side.front{_, _}, +rest}:
      K.le.both(Wy.Turns(F.Lane.acts(rest)), F.Model.steps(rest), turns(rest))
    case Con{F.Side.end{}, +rest}:
      K.le.succ(Wy.Turns(F.Lane.acts(rest)), F.Model.steps(rest), turns(rest))
    case Con{F.Side.ask{_, _}, +rest}:
      K.le.succ(Wy.Turns(F.Lane.acts(rest)), F.Model.steps(rest), turns(rest))
    case Con{F.Side.rest{_}, +rest}:
      turns(rest)

def most(+nf: Nat, +fs: P.Fs()) -> {Itq.Most(nf, Wr.Hop.most(fs, nf), fs) == Wy.Most.of(Wy.Marked.most(fs), nf, fs) : Nat}:
  {==}

def by(+nf: Nat, +ev: I.Env, +n: Nat, +ss: F.Sides(), +bs: Tr.Acts(), +e1: {F.Lane.acts(ss) == bs : Tr.Acts()}, +e2: {F.Model.steps(ss) == n : Nat}, h: Gc.Le(n, Itq.Most(nf, Wr.Hop.most(I.Env.fs(ev), nf), I.Env.fs(ev)))) -> Gc.Le(Wy.Turns(bs), Wy.Most(nf, ev)):
  %e1 : Gc.Le(Wy.Turns(_), Wy.Most(nf, ev))
  %most(nf, I.Env.fs(ev)) : Gc.Le(Wy.Turns(F.Lane.acts(ss)), _)
  K.le.trans(Wy.Turns(F.Lane.acts(ss)), n, Itq.Most(nf, Wr.Hop.most(I.Env.fs(ev), nf), I.Env.fs(ev)), (%e2 : Gc.Le(Wy.Turns(F.Lane.acts(ss)), _); turns(ss)), h)

def joined(+ev: I.Env, +q: Ck.Rule, +ak: Mo.Asks, +a: Wk.Aim, +x: Ho.Spot, +b: Nt.Ins, +n: Nat, +nf: Nat, +bs: Tr.Acts(), +c: Md.Cfg, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, j: Hl.Joined(ev, q, ak, a, x, b, n, bs, c, d, v, d2, w), h: Gc.Le(n, Itq.Most(nf, Wr.Hop.most(I.Env.fs(ev), nf), I.Env.fs(ev)))) -> Gc.Le(Wy.Turns(bs), Wy.Most(nf, ev)):
  (+ss, (_, ((+e1, +e2), _))) = j
  by(nf, ev, n, ss, bs, e1, e2, h)

# LAW
def bound() -> Hl.Bound.law():
  +ev => +q => +ak => +a => +x => +b => +n => +nf => +bs => +c => +d => +v => +d2 => +w => j => h => joined(ev, q, ak, a, x, b, n, nf, bs, c, d, v, d2, w, j, h)
