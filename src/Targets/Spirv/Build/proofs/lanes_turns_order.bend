# The forks of a way, in their order
# ==================================
#
# For Turns.law of ./lanes_turns.bend. The state asks (Forks.at of ./lanes_block.bend) that the forks that the lane pushed on its way to the next call are frames of this call, EACH ABOVE THE ONE BEFORE. Forked of ./lanes_hops.bend says only that each is at an address of the
# rule: no order, and not that none comes twice. A rule is the same for all turns, so runs with other rules say no more. Native has the list in order: the run of ../../../../Compiler/Native/proofs/logged.bend gives the address of each frame that a function makes, from the first one on.
#
#   Ways.order.law   LAW, open: Ways.hops.law of ./lanes_hops.bend, and for each list as that Native makes on the way to a stop (Framed) the forks hs are a part of as, in the same order (Pushed). It asks the same
#
# A way to prove it: only Ins.cell with Cell.frame pushes a fork, in one turn. The steps of a hop are steps with no fork (the rule with forks Some{Nil}), then the one turn that makes the frame a (Some{[a]}), then again some with no fork. A callee makes no frame (Helpers of logged.bend).

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Native/proofs/passes.bend as P
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/more.bend as Mo
import ../../Link/proofs/asked.bend as Ad
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/ins.bend as I
import ../../Link/proofs/ins_walk.bend as Wk
import ../../Link/proofs/ruled_ins.bend as Iq
import ../../Link/proofs/ruled_ins_hop.bend as Hr
import ../../Link/proofs/ruled_ins_walk.bend as Wr
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_block.bend as Bl
import ./lanes_track.bend as Tr
import ./lanes_says.bend as Sy
import ./lanes_ways.bend as Wy
import ./lanes_hops_flat.bend as Fa
import ./lanes_hops_more.bend as Hm
import ./lanes_hops.bend as Hs
import ./lanes_framed.bend as Fd

# The law
# -------

# as Reaches of ./lanes_hops.bend, for the same way
def Reaches(+l: Nat, +as0: Maybe<&2, List<&2, Nat>>, +w: Wy.Want, +group: Bool, +a: Wk.Aim, +ev: I.Env, +q: Ck.Rule, +ak: Mo.Asks, +ps: Bl.Spots(), +two: Nat, +x: Hs.Spot, +nf: Nat, +z: S.Cpu, +v: Mm.Buffers, +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers) -> Data:
  Hp.Ex(Tr.Acts(), bs => Hp.Ex(S.Cpu, z2 => Hp.Ex(Mm.Buffers, u => Hp.Ex(N.Halfs(), hs => Gc.And(Gc.And(Sy.Along(as, bs), Gc.And(Gc.Le(Wy.Turns(bs), Wy.Most(nf, ev)), Wy.Cells(List.length(&2, Tr.Act, as), bs, group, two, zh, vh))), Gc.And(Wy.Far(a, bs), Gc.And(Tr.Track(bs, two, z, v, z2, u, hs),
    Gc.And(Gc.And(Wy.Meets(a, ev, two, z2, u), Gc.And(Hs.Hops(bs, a, q, ak, ev, two, x, z, v), Gc.And(Hs.Forked(Iq.Forks(q), hs), Fd.Ordered(as0, I.Env.n(ev), hs)))), Gc.And(Gc.And(Sy.Says(bs, List.length(&2, Tr.Act, as), False{}, q, ps, two, z, v), Fa.Flat(l, a, Hs.Spot.st(x), bs, two, z, v)), Wy.Want.gets(w, a, ev, two, z, v, bs))))))))))

def Aims.all(+l: Nat, +group: Bool, +ev: I.Env, +st: I.St, +f: Nt.Fn, +us: Bl.Words(), +c: Nt.Ins, +z: S.Cpu, +v: Mm.Buffers, +nf: Nat, +q: Ck.Rule, +ak: Mo.Asks, +ps: Bl.Spots(), +as: Tr.Acts(), +zh: S.Cpu, +vh: Mm.Buffers, +oks: List<&2, Bool>) -> Type:
  @+a: Wk.Aim -> @+w: Wy.Want -> @+as0: Maybe<&2, List<&2, Nat>> -> Fd.Asked(as0, a, P.Stop{nf, f, us, I.St.nt(st, ev, oks)}, I.Env.fs(ev)) -> Wy.Want.given(w, a, l, ev, f, us, nf, I.St.nt(st, ev, oks), as) -> Wr.To(q, a, Hr.HopRun(q, nf, c, us, st, ev, oks), I.Env.fs(ev)) -> Ad.Asked(ak, q, Ad.Aim.left(a), nf, c, us, I.St.nt(st, ev, oks), I.Env.fs(ev)) -> Reaches(l, as0, w, group, a, ev, q, ak, ps, Nat.double(I.Env.top(ev)), Hs.Spot{nf, f, us, st, oks}, nf, z, v, as, zh, vh)

# LAW, open
def Ways.order.law() -> Type:
  @+l: Nat -> @+group: Bool -> @+ev: I.Env -> @+st: I.St -> @+f: Nt.Fn -> @+us: Bl.Words() -> @+c: Nt.Ins -> @+z: S.Cpu -> @+v: Mm.Buffers -> @+nf: Nat -> @+q: Ck.Rule -> @+ak: Mo.Asks -> @+ps: Bl.Spots() -> @+as: Tr.Acts() -> @+zh: S.Cpu -> @+vh: Mm.Buffers -> @+hh: N.Halfs() ->
    {I.Env.xs(ev) == Nil{} : Md.Bytes()} -> {Md.Plain(I.Env.most(ev)) == False{} : Bool} -> {Md.Has.host(I.Env.most(ev)) == Lr.Nums.has_host(I.Env.n(ev)) : Bool} -> {Sy.Is.first(l) == Lr.Nums.has_host(I.Env.n(ev)) : Bool} -> Wy.Marked(q) -> Iq.Runs(I.Env.fs(ev)) -> {Wk.Code(f, us, I.Env.fs(ev)) == Some{c} : Maybe<&2, Nt.Ins>} ->
      Wy.Begins(ev, st, f, us, z, v) -> Tr.Track(as, Nat.double(I.Env.top(ev)), z, v, zh, vh, hh) -> Sy.Hosted(as, False{}, l, Nat.double(I.Env.top(ev)), z, v) -> {Sy.Shut(ps, q) == True{} : Bool} -> Hm.Follows.any(ak, q, ev) -> {Hs.Alone(ak, Md.Has.host(I.Env.most(ev))) == True{} : Bool} ->
        Sigma<&2, &1, List<&2, Bool>, oks => Wy.Fair.all(l, ev, st, us, c, z, v, nf, q, as, oks) & Aims.all(l, group, ev, st, f, us, c, z, v, nf, q, ak, ps, as, zh, vh, oks)>
