# A run of Native along a schedule
# ================================
#
# Ways.law of ./lanes_ways.bend (open) speaks of a run up to the next function that keeps a rule. FACT way: when the run of Native itself keeps a rule with marks (Kept), it speaks of that run, as `way` of ../../Link/proofs/lane_ways.bend does for
# known answers of the host. The law is a premise here.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/host/model.bend as Md
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/ins.bend as I
import ../../Link/proofs/ins_walk.bend as Wk
import ../../Link/proofs/ruled_ins_walk.bend as Wr
import ../../Link/proofs/ruled_ins.bend as Iq
import ../../Link/proofs/ruled_ins_hop.bend as Hr
import ../../Link/proofs/lane_ways.bend as Wa
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_track.bend as Tr
import ./lanes_says.bend as Sy
import ./lanes_ways.bend as Wy

# along the schedule as, from z and v
def Reaches(+a: Wk.Aim, +ev: I.Env, +z: S.Cpu, +v: Mm.Buffers, +as: Tr.Acts()) -> Data:
  Hp.Ex(Bool, group => Hp.Ex(Ck.Rule, q => Hp.Ex(Nat, n => Hp.Ex(S.Cpu, zh => Hp.Ex(Mm.Buffers, vh => Wy.Reaches(Wy.Want.none(), group, a, ev, q, Nil{}, Nat.double(I.Env.top(ev)), n, z, v, as, zh, vh))))))

# The run of Native from f on keeps the rule q: where it goes, there the run that keeps the rule goes too, for any answers of the engine
def Kept(+q: Ck.Rule, +n: Nat, +ev: I.Env, +st: I.St, +us: List<&2, Nt.Wd>, +c: Nt.Ins) -> Type:
  @+oks: List<&2, Bool> -> @+a: Wk.Aim -> Wa.Natural(a, n, c, us, I.St.nt(st, ev, oks), I.Env.fs(ev)) -> Wr.To(q, a, Hr.HopRun(q, n, c, us, st, ev, oks), I.Env.fs(ev))

# the lane made the steps as since the start of f
def Made.lane(+ev: I.Env, +st: I.St, +f: Nt.Fn, +us: List<&2, Nt.Wd>, +c: Nt.Ins, +z: S.Cpu, +v: Mm.Buffers, +as: Tr.Acts()) -> Data:
  Gc.And(Gc.And(Gc.And({I.Env.xs(ev) == Nil{} : Md.Bytes()}, Iq.Runs(I.Env.fs(ev))), Gc.And(Gc.And({Md.Plain(I.Env.most(ev)) == False{} : Bool}, {Md.Has.host(I.Env.most(ev)) == Lr.Nums.has_host(I.Env.n(ev)) : Bool}), {True{} == Lr.Nums.has_host(I.Env.n(ev)) : Bool})), Gc.And({Wk.Code(f, us, I.Env.fs(ev)) == Some{c} : Maybe<&2, Nt.Ins>},
    Gc.And(Wy.Begins(ev, st, f, us, z, v), Gc.And(Hp.Ex(S.Cpu, zh => Hp.Ex(Mm.Buffers, vh => Hp.Ex(N.Halfs(), hh => Tr.Track(as, Nat.double(I.Env.top(ev)), z, v, zh, vh, hh)))), Sy.Hosted(as, False{}, 0n, Nat.double(I.Env.top(ev)), z, v)))))

# and its run keeps a rule with marks
def Made(+n: Nat, +ev: I.Env, +st: I.St, +f: Nt.Fn, +us: List<&2, Nt.Wd>, +c: Nt.Ins, +z: S.Cpu, +v: Mm.Buffers, +as: Tr.Acts()) -> Type:
  Made.lane(ev, st, f, us, c, z, v, as) & Sigma<&2, &1, Ck.Rule, q => Wy.Marked(q) & Kept(q, n, ev, st, us, c)>

def reaches(+w: Wy.Want, +group: Bool, +a: Wk.Aim, +ev: I.Env, +q: Ck.Rule, +n: Nat, +z: S.Cpu, +v: Mm.Buffers, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +e: {w == Wy.Want.none() : Wy.Want}, h: Wy.Reaches(w, group, a, ev, q, Nil{}, Nat.double(I.Env.top(ev)), n, z, v, as, zh, vh)) -> Reaches(a, ev, z, v, as):
  (group, (q, (n, (zh, (vh, (%e : Wy.Reaches(_, group, a, ev, q, Nil{}, Nat.double(I.Env.top(ev)), n, z, v, as, zh, vh); h))))))

def way.of(+n: Nat, +ev: I.Env, +st: I.St, +f: Nt.Fn, +us: List<&2, Nt.Wd>, +c: Nt.Ins, +z: S.Cpu, +v: Mm.Buffers, +as: Tr.Acts(), +q: Ck.Rule, +zh: S.Cpu, +vh: Mm.Buffers, kept: Kept(q, n, ev, st, us, c), h: Sigma<&2, &1, List<&2, Bool>, oks => Wy.Fair.all(0n, ev, st, us, c, z, v, n, q, as, oks) & Wy.Aims.all(0n, False{}, ev, st, f, us, c, z, v, n, q, Nil{}, as, zh, vh, oks)>) ->
  Sigma<&2, &1, List<&2, Bool>, oks => @+a: Wk.Aim -> Wa.Natural(a, n, c, us, I.St.nt(st, ev, oks), I.Env.fs(ev)) -> Reaches(a, ev, z, v, as)>:
  (+oks, (_, go)) = h
  (oks, +a => t => reaches(Wy.Want.none(), False{}, a, ev, q, n, z, v, as, zh, vh, {==}, go(a)(Wy.Want.none())((Unit{}, Unit{}))(kept(oks)(a)(t))))

# FACT way
def way(all: Wy.Ways.law(), +n: Nat, +ev: I.Env, +st: I.St, +f: Nt.Fn, +us: List<&2, Nt.Wd>, +c: Nt.Ins, +z: S.Cpu, +v: Mm.Buffers, +as: Tr.Acts(), m: Made(n, ev, st, f, us, c, z, v, as)) ->
  Sigma<&2, &1, List<&2, Bool>, oks => @+a: Wk.Aim -> Wa.Natural(a, n, c, us, I.St.nt(st, ev, oks), I.Env.fs(ev)) -> Reaches(a, ev, z, v, as)>:
  ((((+hx, +hr), ((+hp, +hm), +ho)), (+e, (+b, ((+zh, (+vh, (+hh, +t))), +hs)))), (+q, (+mk, kept))) = m
  way.of(n, ev, st, f, us, c, z, v, as, q, zh, vh, kept, all(0n)(False{})(ev)(st)(f)(us)(c)(z)(v)(n)(q)(Nil{})(as)(zh)(vh)(hh)(hx)(hp)(hm)(ho)(mk)(hr)(e)(b)(t)(hs)({==}))
