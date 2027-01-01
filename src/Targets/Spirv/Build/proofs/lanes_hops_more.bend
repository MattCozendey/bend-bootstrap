# What each turn of a hop does beyond its rule
# ============================================
#
# For Ways.hops.law of ./lanes_hops.bend. Turn.more and Turn.stays of ../../Machine/proofs/host/more.bend speak of one turn. Follows.more says them of the steps of the model along the run of Native: it is `follows` of ../../Link/proofs/ruled_ins_turns.bend, whose path says at each step also More.at. Without a proof yet: the law takes it as
# a premise.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Native/proofs/tagged_hop.bend as Tg
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/host/kept.bend as Kt
import ../../Machine/proofs/host/mark.bend as Mk
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/more.bend as Mo
import ../../Machine/proofs/host/sure.bend as Su
import ../../Link/proofs/cells.bend as Ce
import ../../Link/proofs/contracts.bend as Ic
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/ins.bend as I
import ../../Link/proofs/ins_hop.bend as H
import ../../Link/proofs/ins_walk.bend as Wk
import ../../Link/proofs/ruled_ins.bend as Iq
import ../../Link/proofs/ruled_ins_hop.bend as Hq
import ../../Link/proofs/ruled_ins_step.bend as Isq
import ../../Link/proofs/ruled_ins_turns.bend as Itq
import ../../Link/proofs/ruled_ins_walk.bend as Wkq
import ./lanes_ways.bend as Wy

# The steps
# ---------

# what the turn from us and m does. inside: it is no jump of Native
def Turn.more(inside: Bool, +ak: Mo.Asks, +us: List<&2, U32>, +m: Mm.Buffers) -> Data:
  match inside:
    case True{}:
      Gc.And({Mo.Turn.more(ak, us, m) == True{} : Bool}, {Mo.Turn.stays(ak, us, m) == True{} : Bool})
    case False{}:
      {Mo.Turn.more(ak, us, m) == True{} : Bool}

# the step from c is one of the operation with a mark, or the end of a dispatch, or such a turn
def More.at(+inside: Bool, +ak: Mo.Asks, +c: Md.Cfg, +most: U32) -> Data:
  match c:
    case Md.Cfg.on{+us, +m, +b, +r}:
      Gc.Alt({Mk.Cfg.mark(Md.Cfg.on{us, m, b, r}) == True{} : Bool}, Gc.Alt({Me.At(U32, us, Ma.Run(), 0) == Some{0} : Maybe<&2, U32>}, Turn.more(inside, ak, Su.Full(Su.Short(us, most), us), Su.Turn.sees(Su.Full(Su.Short(us, most), us), m, r, most))))
    case _:
      Unit

# The path
# --------

# Path of ruled_ins_turns.bend with More.at
def Path(n: Nat, +ak: Mo.Asks, +nr: Ck.Rule, +a: Wk.Aim, +ev: I.Env, +nf: Nat, +f0: Nt.Fn, +b: Nt.Ins, +us: List<&2, Nt.Wd>, +st: I.St, +oks: List<&2, Bool>, +c: Md.Cfg) -> Data:
  match n:
    case 0n:
      Itq.End(nr, a, ev, nf, f0, b, us, st, oks, c)
    case 1n+m:
      Either<&2, &2, K.P2(K.P2({Kt.Step.kept(Iq.Host(nr), c, I.Env.most(ev)) == True{} : Bool}, More.at(True{}, ak, c, I.Env.most(ev))), Path(m, ak, nr, a, ev, nf, f0, b, us, st, oks, Mk.Step(c, I.Env.most(ev)))),
        Sigma<&2, &2, Nat, p => Sigma<&2, &2, Isq.How, how => Sigma<&2, &2, Nt.Fn, g => Sigma<&2, &2, List<&2, Nt.Wd>, vs => Sigma<&2, &2, I.St, t => Sigma<&2, &2, List<&2, Bool>, oks2 => Sigma<&2, &2, Nt.Ins, b2 =>
          K.P2(K.P2(Itq.Jumps(nr, ev, nf, f0, b, us, st, oks, c, p, how, g, vs, t, oks2, b2), More.at(False{}, ak, c, I.Env.most(ev))), Path(m, ak, nr, a, ev, p, g, b2, vs, t, oks2, Mk.Step(c, I.Env.most(ev))))>>>>>>>>

def Runs(+k: Nat, +ak: Mo.Asks, +nr: Ck.Rule, +a: Wk.Aim, +ev: I.Env, +nf: Nat, +f0: Nt.Fn, +b: Nt.Ins, +us: List<&2, Nt.Wd>, +st: I.St, +oks: List<&2, Bool>, +c: Md.Cfg) -> Data:
  Sigma<&2, &2, Nat, n => K.P2(Li.Le(n, k), Path(n, ak, nr, a, ev, nf, f0, b, us, st, oks, c))>

# OPEN, a premise of Ways.hops.law: the steps of `follows` do what ak asks
def Follows.more(+ak: Mo.Asks, +nr: Ck.Rule, +ev: I.Env) -> Type:
  @+nf: Nat -> @+f: Nt.Fn -> @+us: List<&2, Nt.Wd> -> @+b: Nt.Ins -> @+st: I.St -> @+mc: I.Mch -> Wkq.Fit(nr, ev, I.Mch.m(mc)) -> {Wkq.Code(nr, f, us, I.Env.fs(ev)) == Some{b} : Maybe<&2, Nt.Ins>} -> H.Comes(f, us, ev, H.Low(), st, I.Mch.m(mc), I.Mch.gs(mc), I.Mch.cfg(mc)) ->
    Sigma<&2, &1, List<&2, Bool>, oks => Ce.P2T(Ic.OpenAllTrue(Md.Says(I.Env.most(ev)), I.Mch.gs(mc), oks), @+a: Wk.Aim -> Wkq.To(nr, a, Tg.Plain(Hq.TagRun(nr, nf, b, us, st, ev, oks)), I.Env.fs(ev)) ->
      Runs(Itq.Most(nf, Wkq.Hop.most(I.Env.fs(ev), nf), I.Env.fs(ev)), ak, nr, a, ev, nf, f, b, us, st, oks, I.Mch.cfg(mc)))>

# the same with other inputs and requests
def Env.streams(+ev: I.Env, +xs: Md.Bytes(), +qs: Md.Bytes()) -> I.Env:
  I.Env{I.Env.c(ev), I.Env.ds(ev), I.Env.top(ev), I.Env.ps(ev), I.Env.ls(ev), xs, qs, I.Env.most(ev), I.Env.ms(ev)}

def Follows.any(+ak: Mo.Asks, +nr: Ck.Rule, +ev: I.Env) -> Type:
  @+xs: Md.Bytes() -> @+qs: Md.Bytes() -> Follows.more(ak, nr, Env.streams(ev, xs, qs))

# LAW, open: each lane asks for something of its turns, and the steps do it
def Follows.law() -> Type:
  @+ev: I.Env -> @+q: Ck.Rule -> {Md.Has.host(I.Env.most(ev)) == Lr.Nums.has_host(I.Env.n(ev)) : Bool} -> Wy.Marked(q) -> Iq.Runs(I.Env.fs(ev)) -> Sigma<&2, &1, Mo.Asks, ak => Follows.any(ak, q, ev)>
