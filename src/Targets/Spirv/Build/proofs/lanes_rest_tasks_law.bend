# The tasks of the other lanes: the law
# =====================================
#
# LAW tasks: Tasks.law of ./lanes_rest_tasks.bend, but for one case: the first lane is on its way back to the checkpoint while there are many lanes. There the state lacks a clause (see Tasks.law), so Way of ./lanes_rest_task.bend stands
# in place of Back.fine.

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ./lanes_state.bend as S
import ./lanes_holds.bend as H
import ./lanes_now.bend as N
import ./lanes_boots_act.bend as Ba
import ./lanes_rest.bend as Re
import ./lanes_rest_task.bend as Ta
import ./lanes_rest_waits.bend as Wa
import ./lanes_rest_walk.bend as Wk

def Law() -> Type:
  @+g: N.Prog -> @+q: Ss.Fix -> @+s: Fl.Step -> @+r: U32 -> @+e: U32 -> @+wd: Nat -> @+l: Nat -> @+rs: Re.Recs() -> @+ls: List<&2, U32> -> @+gone: Re.Spots() -> @+cs: S.Cells -> @+cs2: S.Cells -> @+u: Mm.Buffers -> @+w: Mm.Buffers -> @+st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w) ->
    @+us: Re.Tasks() -> @+o: Nat -> @+said: Re.Nats() -> Gc.Le(1n+l, o) -> Gc.Le(wd, 64n) -> S.Yes(U32.is_lt(r, 2)) -> Ta.Way(l, g, rs, gone, N.Cells.lanes(cs)) -> N.Cells.real(N.Prog.layout(g), u, cs) ->
      Re.Recs.harmless(rs, List.append(&2, Nat, S.Tasks.owns(Re.Tasks.but(us, l)), S.Tasks.wants(Re.Tasks.but(us, l))), u) ->
        N.Tasks.now(Re.Tasks.but(us, l), N.Turn{g, q, s, r, e, wd}, o, said, cs, u) -> N.Tasks.now(Re.Tasks.but(us, l), N.Turn{g, q, s, r, e, wd}, o, said, cs2, w)

def fits(+us: Re.Tasks(), +l: Nat, h: Gc.And(Ta.In(S.Tasks.owns(Re.Tasks.but(us, l)), List.append(&2, Nat, S.Tasks.owns(Re.Tasks.but(us, l)), S.Tasks.wants(Re.Tasks.but(us, l)))), Ta.In(S.Tasks.wants(Re.Tasks.but(us, l)), List.append(&2, Nat, S.Tasks.owns(Re.Tasks.but(us, l)), S.Tasks.wants(Re.Tasks.but(us, l)))))) ->
  Wk.Fits(Re.Tasks.but(us, l), l, List.append(&2, Nat, S.Tasks.owns(Re.Tasks.but(us, l)), S.Tasks.wants(Re.Tasks.but(us, l)))):
  match h:
    case Tuple{a, b}:
      Wk.but(us, l, List.append(&2, Nat, S.Tasks.owns(Re.Tasks.but(us, l)), S.Tasks.wants(Re.Tasks.but(us, l))), a, b)

def of(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), cs: S.Cells, cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w), +us: Re.Tasks(), +o: Nat, +said: Re.Nats(), +hw: Gc.Le(wd, 64n), +bk: Wa.Bank(r),
  +way: Ta.Way(l, g, rs, gone, N.Cells.lanes(cs)), +re: N.Cells.real(N.Prog.layout(g), u, cs), +hs: Re.Recs.harmless(rs, List.append(&2, Nat, S.Tasks.owns(Re.Tasks.but(us, l)), S.Tasks.wants(Re.Tasks.but(us, l))), u), a: N.Tasks.now(Re.Tasks.but(us, l), N.Turn{g, q, s, r, e, wd}, o, said, cs, u)) ->
  N.Tasks.now(Re.Tasks.but(us, l), N.Turn{g, q, s, r, e, wd}, o, said, cs2, w):
  match cs cs2 st way re a:
    case S.Cells{+m, +shown, +ns, +ss} S.Cells{+k, +shown2, +ns2, +ss2} +st +way +re a:
      +ts = Re.Tasks.but(us, l)
      +ids = List.append(&2, Nat, S.Tasks.owns(ts), S.Tasks.wants(ts))
      Wk.walk(ts, g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, ids, hs, q, s, r, e, wd, o, said, hw, bk, way, Wk.setting(g, l, rs, ls, gone, m, shown, ns, ss, k, shown2, ns2, ss2, u, w, st, re), fits(us, l, Wk.in.left(S.Tasks.owns(ts), S.Tasks.wants(ts), ids, Wk.in.all(ids))), a)

# LAW
def tasks() -> Law():
  +g => +q => +s => +r => +e => +wd => +l => +rs => +ls => +gone => +cs => +cs2 => +u => +w => +st => +us => +o => +said => ho => +hw => hr => +way => +re => +hs => a =>
    of(g, q, s, r, e, wd, l, rs, ls, gone, cs, cs2, u, w, st, us, o, said, hw, Ba.bit(r, b => Wa.Bank(b), hr, Inl{{==}}, Inr{{==}}), way, re, hs, a)
