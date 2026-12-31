# tree_spec.bend, for a heap that is Alive (Compiler/Runtime/proofs/gc_alive.bend). Made by handover/inside/alive.py

import Base
import ../../../../../Compiler/Select/proofs/alive/sim_spec.bend as SsQ
import ../../../../../Compiler/Select/proofs/alive/tree_spec.bend as Own9Q
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../shared/roles/proofs/closed.bend as Cl
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../shared/roles/proofs/any/sim_spec.bend as Ss9
import ../../../../../Compiler/Select/proofs/tree_spec.bend as Own9
import ../../../../shared/roles/proofs/any/fine.bend as Hv
import ./sim_spec.bend as Ss9Q

def size(+gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +live: SsQ.Here.live(x, h), +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +w: Nt.Wd, +holds: Ss.Here.holds(h, Re.Tree.of(v), w), +n: Nat) -> Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, Ss9.Helper.run(gs, x, n, Sl.Rt.tree.size(), [w, Own9.Wu(1)], h)), {Ss9.Helper.run(gs, x, n, Sl.Rt.tree.size(), [w, Own9.Wu(1)], h) == Nt.Res.ret{Own9.Size.wd(Fl.Val.size(v)), Ss.Here.state(h)} : Nt.Res}):
  %Hv.helper(gs, ag, x, n, Sl.Rt.tree.size(), [w, Own9.Wu(1)], h, {==}) : Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, _), {_ == Nt.Res.ret{Own9.Size.wd(Fl.Val.size(v)), Ss.Here.state(h)} : Nt.Res})
  Own9Q.size(x, fine, h, live, v, term, good, w, holds, n)

def look(+gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +live: SsQ.Here.live(x, h), +room: Ss.Here.room(h, Sl.Row.most()), +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +a: U32, +b: U32, +w: Nt.Wd, +holds: Ss.Here.holds(h, Re.Tree.of(v), w), +n: Nat) -> Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, Ss9.Helper.run(gs, x, n, Sl.Rt.tree.at(), [w, Own9.Wu(a), Own9.Wu(b)], h)), Own9Q.Finds(x, Sl.Row.most(), h, Fl.Val.look(v, U32.to_nat(a), U32.to_nat(b)), Ss9.Helper.run(gs, x, n, Sl.Rt.tree.at(), [w, Own9.Wu(a), Own9.Wu(b)], h))):
  %Hv.helper(gs, ag, x, n, Sl.Rt.tree.at(), [w, Own9.Wu(a), Own9.Wu(b)], h, {==}) : Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, _), Own9Q.Finds(x, Sl.Row.most(), h, Fl.Val.look(v, U32.to_nat(a), U32.to_nat(b)), _))
  Own9Q.look(x, fine, h, live, room, v, term, good, a, b, w, holds, n)

def write(+gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +live: SsQ.Here.live(x, h), +room: Ss.Here.room(h, Fl.Put.room()), +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +a: U32, +b: U32, +y: Fl.Val, +termy: Ss.T(Fl.Val.is_term(y)), +goody: Ss.T(Re.Val.is_good(y, Re.Place.value{})), +w: Nt.Wd, +holds: Ss.Here.holds(h, Re.Tree.of(v), w), +u: Nt.Wd, +holdsy: Ss.Here.holds(h, Re.Tree.of(y), u), +n: Nat) -> Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, Ss9.Helper.run(gs, x, n, Sl.Rt.tree.put(), [w, Own9.Wu(a), u, Own9.Wu(b)], h)), Own9Q.Finds(x, Fl.Put.room(), h, Fl.Val.write(v, U32.to_nat(a), U32.to_nat(b), y), Ss9.Helper.run(gs, x, n, Sl.Rt.tree.put(), [w, Own9.Wu(a), u, Own9.Wu(b)], h))):
  %Hv.helper(gs, ag, x, n, Sl.Rt.tree.put(), [w, Own9.Wu(a), u, Own9.Wu(b)], h, {==}) : Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, _), Own9Q.Finds(x, Fl.Put.room(), h, Fl.Val.write(v, U32.to_nat(a), U32.to_nat(b), y), _))
  Own9Q.write(x, fine, h, live, room, v, term, good, a, b, y, termy, goody, w, holds, u, holdsy, n)

def near(+gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +live: SsQ.Here.live(x, h), +room: Ss.Here.room(h, Sl.Row.most()), +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +b: U32, +w: Nt.Wd, +holds: Ss.Here.holds(h, Re.Tree.of(v), w), +n: Nat) -> Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, Ss9.Helper.run(gs, x, n, Sl.Rt.near.at(), [w, Own9.Wu(b)], h)), Own9Q.Finds(x, Sl.Row.most(), h, Fl.Val.wrap(Fl.Val.size(v), v, b, n0 => i0 => Fl.Val.look(v, n0, i0)), Ss9.Helper.run(gs, x, n, Sl.Rt.near.at(), [w, Own9.Wu(b)], h))):
  %Hv.helper(gs, ag, x, n, Sl.Rt.near.at(), [w, Own9.Wu(b)], h, {==}) : Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, _), Own9Q.Finds(x, Sl.Row.most(), h, Fl.Val.wrap(Fl.Val.size(v), v, b, n0 => i0 => Fl.Val.look(v, n0, i0)), _))
  Own9Q.near(x, fine, h, live, room, v, term, good, b, w, holds, n)

def near_none(+gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +live: SsQ.Here.live(x, h), +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +no: {Fl.Val.size(v) == None{} : Maybe<&2, Fl.Val>}, +w: Nt.Wd, +holds: Ss.Here.holds(h, Re.Tree.of(v), w), +z: Nt.Wd, +n: Nat) -> Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, Ss9.Helper.run(gs, x, n, Sl.Rt.near.at(), [w, z], h)), Own9Q.Finds(x, Sl.Row.most(), h, None{}, Ss9.Helper.run(gs, x, n, Sl.Rt.near.at(), [w, z], h))):
  %Hv.helper(gs, ag, x, n, Sl.Rt.near.at(), [w, z], h, {==}) : Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, _), Own9Q.Finds(x, Sl.Row.most(), h, None{}, _))
  Own9Q.near_none(x, fine, h, live, v, term, good, no, w, holds, z, n)

def near_put_none(+gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +live: SsQ.Here.live(x, h), +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +no: {Fl.Val.size(v) == None{} : Maybe<&2, Fl.Val>}, +w: Nt.Wd, +holds: Ss.Here.holds(h, Re.Tree.of(v), w), +z: Nt.Wd, +u: Nt.Wd, +n: Nat) -> Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, Ss9.Helper.run(gs, x, n, Sl.Rt.near.put(), [w, z, u], h)), Own9Q.Finds(x, Fl.Put.room(), h, None{}, Ss9.Helper.run(gs, x, n, Sl.Rt.near.put(), [w, z, u], h))):
  %Hv.helper(gs, ag, x, n, Sl.Rt.near.put(), [w, z, u], h, {==}) : Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, _), Own9Q.Finds(x, Fl.Put.room(), h, None{}, _))
  Own9Q.near_put_none(x, fine, h, live, v, term, good, no, w, holds, z, u, n)

def near_put(+gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +live: SsQ.Here.live(x, h), +room: Ss.Here.room(h, Fl.Put.room()), +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +b: U32, +y: Fl.Val, +termy: Ss.T(Fl.Val.is_term(y) || Own9.Near.skips(v, b)), +goody: Ss.T(Re.Val.is_good(y, Re.Place.value{})), +w: Nt.Wd, +holds: Ss.Here.holds(h, Re.Tree.of(v), w), +u: Nt.Wd, +holdsy: Ss.Here.holds(h, Re.Tree.of(y), u), +n: Nat) -> Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, Ss9.Helper.run(gs, x, n, Sl.Rt.near.put(), [w, Own9.Wu(b), u], h)), Own9Q.Finds(x, Fl.Put.room(), h, Fl.Val.wrap(Fl.Val.size(v), v, b, n0 => i0 => Fl.Val.write(v, n0, i0, y)), Ss9.Helper.run(gs, x, n, Sl.Rt.near.put(), [w, Own9.Wu(b), u], h))):
  %Hv.helper(gs, ag, x, n, Sl.Rt.near.put(), [w, Own9.Wu(b), u], h, {==}) : Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, _), Own9Q.Finds(x, Fl.Put.room(), h, Fl.Val.wrap(Fl.Val.size(v), v, b, n0 => i0 => Fl.Val.write(v, n0, i0, y)), _))
  Own9Q.near_put(x, fine, h, live, room, v, term, good, b, y, termy, goody, w, holds, u, holdsy, n)
