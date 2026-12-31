# A run of Native along a schedule
# ================================
#
# Ways.law of ./lanes_ways.bend (open) speaks of a run up to the next function that keeps a rule. FACT way: with the rule that allows everything it speaks of the run of Native itself, as `way` of ../../Link/proofs/lane_ways.bend does for
# known answers of the host. The law is a premise here.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/passes.bend as P
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Native/proofs/checked_hop.bend as Hc
import ../../../../Compiler/Native/proofs/checked_all_run.bend as Al
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/host/model.bend as Md
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/ins.bend as I
import ../../Link/proofs/ins_walk.bend as Wk
import ../../Link/proofs/ruled_ins_walk.bend as Wr
import ../../Link/proofs/ruled_ins_hop.bend as Hr
import ../../Link/proofs/lane_ways.bend as Wa
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_track.bend as Tr
import ./lanes_says.bend as Sy
import ./lanes_ways.bend as Wy

# along the schedule as, from z and v
def Reaches(+a: Wk.Aim, +ev: I.Env, +z: S.Cpu, +v: Mm.Buffers, +as: Tr.Acts()) -> Data:
  Wy.Reaches(a, ev, Al.All(), Nil{}, Nat.double(I.Env.top(ev)), z, v, as)

def last(+n: Nat, +c: Nt.Ins, +us: List<&2, Nt.Wd>, +s: Nt.State, +fs: P.Fs(), +r: Nt.Res, h: {Nt.Ins.run(n, c, us, s, fs) == r : Nt.Res}) -> {Hc.Last(Al.All(), Hc.run(Al.All(), n, c, us, s, fs), fs) == r : Nt.Res}:
  Equal.trans(Nt.Res, Hc.Last(Al.All(), Hc.run(Al.All(), n, c, us, s, fs), fs), Ck.Ins.run(Al.All(), n, c, us, s, fs), r, Equal.sym(Nt.Res, Ck.Ins.run(Al.All(), n, c, us, s, fs), Hc.Last(Al.All(), Hc.run(Al.All(), n, c, us, s, fs), fs), Hc.last(Al.All(), n, c, us, s, fs)),
    Equal.trans(Nt.Res, Ck.Ins.run(Al.All(), n, c, us, s, fs), Nt.Ins.run(n, c, us, s, fs), r, Al.run(n, c, us, s, fs), h))

def ruled(a: Wk.Aim, +n: Nat, +c: Nt.Ins, +us: List<&2, Nt.Wd>, +s: Nt.State, +fs: P.Fs(), h: Wa.Natural(a, n, c, us, s, fs)) -> Wr.To(Al.All(), a, Hc.run(Al.All(), n, c, us, s, fs), fs):
  match a:
    case Wk.Aim.stop{+g}:
      Hc.comes(Al.All(), n, c, us, s, fs, g, Al.passes(n, c, us, s, fs, g, h))
    case Wk.Aim.last{+w, +t}:
      last(n, c, us, s, fs, Nt.Res.ret{w, t}, h)
    case Wk.Aim.trap{}:
      last(n, c, us, s, fs, Nt.Res.trap{}, h)

# the lane made the steps as since the start of f
def Made(+ev: I.Env, +st: I.St, +f: Nt.Fn, +us: List<&2, Nt.Wd>, +c: Nt.Ins, +z: S.Cpu, +v: Mm.Buffers, +as: Tr.Acts()) -> Data:
  Gc.And(Gc.And({I.Env.xs(ev) == Nil{} : Md.Bytes()}, Gc.And({Md.Has.host(I.Env.most(ev)) == Lr.Nums.has_host(I.Env.n(ev)) : Bool}, {True{} == Lr.Nums.has_host(I.Env.n(ev)) : Bool})), Gc.And({Wk.Code(f, us, I.Env.fs(ev)) == Some{c} : Maybe<&2, Nt.Ins>},
    Gc.And(Wy.Begins(ev, st, f, us, z, v), Gc.And(Hp.Ex(S.Cpu, zh => Hp.Ex(Mm.Buffers, vh => Hp.Ex(N.Halfs(), hh => Tr.Track(as, Nat.double(I.Env.top(ev)), z, v, zh, vh, hh)))), Sy.Hosted(as, False{}, 0n, Nat.double(I.Env.top(ev)), z, v)))))

def way.of(+n: Nat, +ev: I.Env, +st: I.St, +us: List<&2, Nt.Wd>, +c: Nt.Ins, +z: S.Cpu, +v: Mm.Buffers, +as: Tr.Acts(), h: Sigma<&2, &1, List<&2, Bool>, oks => @+a: Wk.Aim -> Wr.To(Al.All(), a, Hr.HopRun(Al.All(), n, c, us, st, ev, oks), I.Env.fs(ev)) -> Reaches(a, ev, z, v, as)>) ->
  Sigma<&2, &1, List<&2, Bool>, oks => @+a: Wk.Aim -> Wa.Natural(a, n, c, us, I.St.nt(st, ev, oks), I.Env.fs(ev)) -> Reaches(a, ev, z, v, as)>:
  (+oks, go) = h
  (oks, +a => t => go(a)(ruled(a, n, c, us, I.St.nt(st, ev, oks), I.Env.fs(ev), t)))

# FACT way
def way(all: Wy.Ways.law(), +n: Nat, +ev: I.Env, +st: I.St, +f: Nt.Fn, +us: List<&2, Nt.Wd>, +c: Nt.Ins, +z: S.Cpu, +v: Mm.Buffers, +as: Tr.Acts(), m: Made(ev, st, f, us, c, z, v, as)) ->
  Sigma<&2, &1, List<&2, Bool>, oks => @+a: Wk.Aim -> Wa.Natural(a, n, c, us, I.St.nt(st, ev, oks), I.Env.fs(ev)) -> Reaches(a, ev, z, v, as)>:
  ((+hx, (+hm, +ho)), (+e, (+b, ((+zh, (+vh, (+hh, +t))), +hs)))) = m
  way.of(n, ev, st, us, c, z, v, as, all(0n)(ev)(st)(f)(us)(c)(z)(v)(n)(Al.All())(Nil{})(as)(zh)(vh)(hh)(hx)(hm)(ho)(e)(b)(t)(hs)({==}))
