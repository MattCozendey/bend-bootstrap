# tree_spec.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen.py

import Base
import ./sim_spec.bend as Ss9Q0
import ./fine.bend as HvQ0
import ./own_tree_spec.bend as Own9Q0
import ../../../../shared/roles/proofs/closed.bend as Cl
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../shared/roles/proofs/any/fine.bend as Hv
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/tree_spec.bend as Own9
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../../../../../Compiler/Select/proofs/own/tree_spec.bend as Own9Q

def size(+own9: Ow.Own, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +w: Nt.Wd, +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), w), +n: Nat) -> Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, Ss9Q0.Helper.run(own9, gs, x, n, Sl.Rt.tree.size(), [w, Own9.Wu(1)], h)), {Ss9Q0.Helper.run(own9, gs, x, n, Sl.Rt.tree.size(), [w, Own9.Wu(1)], h) == Nt.Res.ret{Own9.Size.wd(Fl.Val.size(v)), SsQ.Here.state(own9, h)} : Nt.Res}):
  %HvQ0.helper(own9, gs, ag, x, n, Sl.Rt.tree.size(), [w, Own9.Wu(1)], h, {==}) : Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, _), {_ == Nt.Res.ret{Own9.Size.wd(Fl.Val.size(v)), SsQ.Here.state(own9, h)} : Nt.Res})
  Own9Q0.size(own9, x, fine, h, live, v, term, good, w, holds, n)

def look(+own9: Ow.Own, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +room: Ss.Here.room(h, Sl.Row.most()), +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +a: U32, +b: U32, +w: Nt.Wd, +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), w), +n: Nat) -> Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, Ss9Q0.Helper.run(own9, gs, x, n, Sl.Rt.tree.at(), [w, Own9.Wu(a), Own9.Wu(b)], h)), Own9Q.Finds(own9, x, Sl.Row.most(), h, Fl.Val.look(v, U32.to_nat(a), U32.to_nat(b)), Ss9Q0.Helper.run(own9, gs, x, n, Sl.Rt.tree.at(), [w, Own9.Wu(a), Own9.Wu(b)], h))):
  %HvQ0.helper(own9, gs, ag, x, n, Sl.Rt.tree.at(), [w, Own9.Wu(a), Own9.Wu(b)], h, {==}) : Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, _), Own9Q.Finds(own9, x, Sl.Row.most(), h, Fl.Val.look(v, U32.to_nat(a), U32.to_nat(b)), _))
  Own9Q0.look(own9, x, fine, h, live, room, v, term, good, a, b, w, holds, n)

def write(+own9: Ow.Own, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +room: Ss.Here.room(h, Fl.Put.room()), +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +a: U32, +b: U32, +y: Fl.Val, +termy: Ss.T(Fl.Val.is_term(y)), +goody: Ss.T(Re.Val.is_good(y, Re.Place.value{})), +w: Nt.Wd, +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), w), +u: Nt.Wd, +holdsy: SsQ.Here.holds(own9, h, Re.Tree.of(y), u), +n: Nat) -> Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, Ss9Q0.Helper.run(own9, gs, x, n, Sl.Rt.tree.put(), [w, Own9.Wu(a), u, Own9.Wu(b)], h)), Own9Q.Finds(own9, x, Fl.Put.room(), h, Fl.Val.write(v, U32.to_nat(a), U32.to_nat(b), y), Ss9Q0.Helper.run(own9, gs, x, n, Sl.Rt.tree.put(), [w, Own9.Wu(a), u, Own9.Wu(b)], h))):
  %HvQ0.helper(own9, gs, ag, x, n, Sl.Rt.tree.put(), [w, Own9.Wu(a), u, Own9.Wu(b)], h, {==}) : Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, _), Own9Q.Finds(own9, x, Fl.Put.room(), h, Fl.Val.write(v, U32.to_nat(a), U32.to_nat(b), y), _))
  Own9Q0.write(own9, x, fine, h, live, room, v, term, good, a, b, y, termy, goody, w, holds, u, holdsy, n)

def near(+own9: Ow.Own, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +room: Ss.Here.room(h, Sl.Row.most()), +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +b: U32, +w: Nt.Wd, +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), w), +n: Nat) -> Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, Ss9Q0.Helper.run(own9, gs, x, n, Sl.Rt.near.at(), [w, Own9.Wu(b)], h)), Own9Q.Finds(own9, x, Sl.Row.most(), h, Fl.Val.wrap(Fl.Val.size(v), v, b, n0 => i0 => Fl.Val.look(v, n0, i0)), Ss9Q0.Helper.run(own9, gs, x, n, Sl.Rt.near.at(), [w, Own9.Wu(b)], h))):
  %HvQ0.helper(own9, gs, ag, x, n, Sl.Rt.near.at(), [w, Own9.Wu(b)], h, {==}) : Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, _), Own9Q.Finds(own9, x, Sl.Row.most(), h, Fl.Val.wrap(Fl.Val.size(v), v, b, n0 => i0 => Fl.Val.look(v, n0, i0)), _))
  Own9Q0.near(own9, x, fine, h, live, room, v, term, good, b, w, holds, n)

def near_none(+own9: Ow.Own, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +no: {Fl.Val.size(v) == None{} : Maybe<&2, Fl.Val>}, +w: Nt.Wd, +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), w), +z: Nt.Wd, +n: Nat) -> Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, Ss9Q0.Helper.run(own9, gs, x, n, Sl.Rt.near.at(), [w, z], h)), Own9Q.Finds(own9, x, Sl.Row.most(), h, None{}, Ss9Q0.Helper.run(own9, gs, x, n, Sl.Rt.near.at(), [w, z], h))):
  %HvQ0.helper(own9, gs, ag, x, n, Sl.Rt.near.at(), [w, z], h, {==}) : Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, _), Own9Q.Finds(own9, x, Sl.Row.most(), h, None{}, _))
  Own9Q0.near_none(own9, x, fine, h, live, v, term, good, no, w, holds, z, n)

def near_put_none(+own9: Ow.Own, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +no: {Fl.Val.size(v) == None{} : Maybe<&2, Fl.Val>}, +w: Nt.Wd, +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), w), +z: Nt.Wd, +u: Nt.Wd, +n: Nat) -> Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, Ss9Q0.Helper.run(own9, gs, x, n, Sl.Rt.near.put(), [w, z, u], h)), Own9Q.Finds(own9, x, Fl.Put.room(), h, None{}, Ss9Q0.Helper.run(own9, gs, x, n, Sl.Rt.near.put(), [w, z, u], h))):
  %HvQ0.helper(own9, gs, ag, x, n, Sl.Rt.near.put(), [w, z, u], h, {==}) : Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, _), Own9Q.Finds(own9, x, Fl.Put.room(), h, None{}, _))
  Own9Q0.near_put_none(own9, x, fine, h, live, v, term, good, no, w, holds, z, u, n)

def near_put(+own9: Ow.Own, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +room: Ss.Here.room(h, Fl.Put.room()), +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +b: U32, +y: Fl.Val, +termy: Ss.T(Fl.Val.is_term(y) || Own9.Near.skips(v, b)), +goody: Ss.T(Re.Val.is_good(y, Re.Place.value{})), +w: Nt.Wd, +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), w), +u: Nt.Wd, +holdsy: SsQ.Here.holds(own9, h, Re.Tree.of(y), u), +n: Nat) -> Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, Ss9Q0.Helper.run(own9, gs, x, n, Sl.Rt.near.put(), [w, Own9.Wu(b), u], h)), Own9Q.Finds(own9, x, Fl.Put.room(), h, Fl.Val.wrap(Fl.Val.size(v), v, b, n0 => i0 => Fl.Val.write(v, n0, i0, y)), Ss9Q0.Helper.run(own9, gs, x, n, Sl.Rt.near.put(), [w, Own9.Wu(b), u], h))):
  %HvQ0.helper(own9, gs, ag, x, n, Sl.Rt.near.put(), [w, Own9.Wu(b), u], h, {==}) : Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, _), Own9Q.Finds(own9, x, Fl.Put.room(), h, Fl.Val.wrap(Fl.Val.size(v), v, b, n0 => i0 => Fl.Val.write(v, n0, i0, y)), _))
  Own9Q0.near_put(own9, x, fine, h, live, room, v, term, good, b, y, termy, goody, w, holds, u, holdsy, n)
