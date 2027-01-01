# tree_spec.bend, for an engine that may refuse. Made by handover/inside/told_alone.py

import Base
import ./told_own_sim_spec.bend as SsQTz
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Select/proofs/tree_spec.bend as Me9
import ../../../../../Compiler/Select/impl.bend as Sl

def Lost(+own9: Ow.Own, +x: Ss.Fix, +a: Nat, +h: Ss.Here, +r: Nt.Res) -> Data:
  Hp.Ex(Ss.Here, k => Gc.And({r == Nt.Res.ret{Nt.Wd.none{}, SsQ.Here.state(own9, k)} : Nt.Res}, Gc.And(SsQTz.Here.live(own9, x, k), SsQ.Here.after(own9, a, h, k))))

def Finds(+own9: Ow.Own, +x: Ss.Fix, +a: Nat, +h: Ss.Here, v: Maybe<&2, Fl.Val>, +r: Nt.Res) -> Data:
  match v:
    case Some{+v0}:
      Gc.And(Gc.And(Ss.T(Fl.Val.is_term(v0)), Ss.T(Re.Val.is_good(v0, Re.Place.value{}))), SsQTz.Gives(own9, x, a, h, Re.Tree.of(v0), r))
    case None{}:
      Lost(own9, x, a, h, r)

law size:
  for +own9: Ow.Own
  for +x: Ss.Fix
  for +fine: SsQ.Fix.fine(own9, x)
  for +h: Ss.Here
  for +live: SsQTz.Here.live(own9, x, h)
  for +v: Fl.Val
  for +term: Ss.T(Fl.Val.is_term(v))
  for +good: Ss.T(Re.Val.is_good(v, Re.Place.value{}))
  for +w: Nt.Wd
  for +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), w)
  for +n: Nat
  Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, SsQ.Helper.run(own9, x, n, Sl.Rt.tree.size(), [w, Me9.Wu(1)], h)),
    {SsQ.Helper.run(own9, x, n, Sl.Rt.tree.size(), [w, Me9.Wu(1)], h) == Nt.Res.ret{Me9.Size.wd(Fl.Val.size(v)), SsQ.Here.state(own9, h)} : Nt.Res})

law look:
  for +own9: Ow.Own
  for +x: Ss.Fix
  for +fine: SsQ.Fix.fine(own9, x)
  for +h: Ss.Here
  for +live: SsQTz.Here.live(own9, x, h)
  for +room: Ss.Here.room(h, Sl.Row.most())
  for +v: Fl.Val
  for +term: Ss.T(Fl.Val.is_term(v))
  for +good: Ss.T(Re.Val.is_good(v, Re.Place.value{}))
  for +a: U32
  for +b: U32
  for +w: Nt.Wd
  for +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), w)
  for +n: Nat
  Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, SsQ.Helper.run(own9, x, n, Sl.Rt.tree.at(), [w, Me9.Wu(a), Me9.Wu(b)], h)),
    Finds(own9, x, Sl.Row.most(), h, Fl.Val.look(v, U32.to_nat(a), U32.to_nat(b)), SsQ.Helper.run(own9, x, n, Sl.Rt.tree.at(), [w, Me9.Wu(a), Me9.Wu(b)], h)))

law write:
  for +own9: Ow.Own
  for +x: Ss.Fix
  for +fine: SsQ.Fix.fine(own9, x)
  for +h: Ss.Here
  for +live: SsQTz.Here.live(own9, x, h)
  for +room: Ss.Here.room(h, Fl.Put.room())
  for +v: Fl.Val
  for +term: Ss.T(Fl.Val.is_term(v))
  for +good: Ss.T(Re.Val.is_good(v, Re.Place.value{}))
  for +a: U32
  for +b: U32
  for +y: Fl.Val
  for +termy: Ss.T(Fl.Val.is_term(y))
  for +goody: Ss.T(Re.Val.is_good(y, Re.Place.value{}))
  for +w: Nt.Wd
  for +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), w)
  for +u: Nt.Wd
  for +holdsy: SsQ.Here.holds(own9, h, Re.Tree.of(y), u)
  for +n: Nat
  Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, SsQ.Helper.run(own9, x, n, Sl.Rt.tree.put(), [w, Me9.Wu(a), u, Me9.Wu(b)], h)),
    Finds(own9, x, Fl.Put.room(), h, Fl.Val.write(v, U32.to_nat(a), U32.to_nat(b), y), SsQ.Helper.run(own9, x, n, Sl.Rt.tree.put(), [w, Me9.Wu(a), u, Me9.Wu(b)], h)))

law near:
  for +own9: Ow.Own
  for +x: Ss.Fix
  for +fine: SsQ.Fix.fine(own9, x)
  for +h: Ss.Here
  for +live: SsQTz.Here.live(own9, x, h)
  for +room: Ss.Here.room(h, Sl.Row.most())
  for +v: Fl.Val
  for +term: Ss.T(Fl.Val.is_term(v))
  for +good: Ss.T(Re.Val.is_good(v, Re.Place.value{}))
  for +b: U32
  for +w: Nt.Wd
  for +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), w)
  for +n: Nat
  Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, SsQ.Helper.run(own9, x, n, Sl.Rt.near.at(), [w, Me9.Wu(b)], h)),
    Finds(own9, x, Sl.Row.most(), h, Fl.Val.wrap(Fl.Val.size(v), v, b, n0 => i0 => Fl.Val.look(v, n0, i0)), SsQ.Helper.run(own9, x, n, Sl.Rt.near.at(), [w, Me9.Wu(b)], h)))

law near_none:
  for +own9: Ow.Own
  for +x: Ss.Fix
  for +fine: SsQ.Fix.fine(own9, x)
  for +h: Ss.Here
  for +live: SsQTz.Here.live(own9, x, h)
  for +v: Fl.Val
  for +term: Ss.T(Fl.Val.is_term(v))
  for +good: Ss.T(Re.Val.is_good(v, Re.Place.value{}))
  for +no: {Fl.Val.size(v) == None{} : Maybe<&2, Fl.Val>}
  for +w: Nt.Wd
  for +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), w)
  for +z: Nt.Wd
  for +n: Nat
  Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, SsQ.Helper.run(own9, x, n, Sl.Rt.near.at(), [w, z], h)),
    Finds(own9, x, Sl.Row.most(), h, None{}, SsQ.Helper.run(own9, x, n, Sl.Rt.near.at(), [w, z], h)))

law near_put_none:
  for +own9: Ow.Own
  for +x: Ss.Fix
  for +fine: SsQ.Fix.fine(own9, x)
  for +h: Ss.Here
  for +live: SsQTz.Here.live(own9, x, h)
  for +v: Fl.Val
  for +term: Ss.T(Fl.Val.is_term(v))
  for +good: Ss.T(Re.Val.is_good(v, Re.Place.value{}))
  for +no: {Fl.Val.size(v) == None{} : Maybe<&2, Fl.Val>}
  for +w: Nt.Wd
  for +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), w)
  for +z: Nt.Wd
  for +u: Nt.Wd
  for +n: Nat
  Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, SsQ.Helper.run(own9, x, n, Sl.Rt.near.put(), [w, z, u], h)),
    Finds(own9, x, Fl.Put.room(), h, None{}, SsQ.Helper.run(own9, x, n, Sl.Rt.near.put(), [w, z, u], h)))

law near_put:
  for +own9: Ow.Own
  for +x: Ss.Fix
  for +fine: SsQ.Fix.fine(own9, x)
  for +h: Ss.Here
  for +live: SsQTz.Here.live(own9, x, h)
  for +room: Ss.Here.room(h, Fl.Put.room())
  for +v: Fl.Val
  for +term: Ss.T(Fl.Val.is_term(v))
  for +good: Ss.T(Re.Val.is_good(v, Re.Place.value{}))
  for +b: U32
  for +y: Fl.Val
  for +termy: Ss.T(Fl.Val.is_term(y) || Me9.Near.skips(v, b))
  for +goody: Ss.T(Re.Val.is_good(y, Re.Place.value{}))
  for +w: Nt.Wd
  for +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), w)
  for +u: Nt.Wd
  for +holdsy: SsQ.Here.holds(own9, h, Re.Tree.of(y), u)
  for +n: Nat
  Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, SsQ.Helper.run(own9, x, n, Sl.Rt.near.put(), [w, Me9.Wu(b), u], h)),
    Finds(own9, x, Fl.Put.room(), h, Fl.Val.wrap(Fl.Val.size(v), v, b, n0 => i0 => Fl.Val.write(v, n0, i0, y)), SsQ.Helper.run(own9, x, n, Sl.Rt.near.put(), [w, Me9.Wu(b), u], h)))
