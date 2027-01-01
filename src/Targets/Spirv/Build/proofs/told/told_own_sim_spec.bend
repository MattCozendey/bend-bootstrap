# sim_spec.bend, for an engine that may refuse. Made by handover/inside/told_alone.py

import Base
import ./told_own_heap.bend as OwTz
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Me9
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as MeTz
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Select/impl.bend as Sl

def Here.live(+own9: Ow.Own, x: Me9.Fix, h: Me9.Here) -> Data:
  match x h:
    case Me9.Fix{+y, +q, +max, _, _} Me9.Here{+m, +r, +g, +new, +old}:
      Gc.And(OwTz.Live(own9, y, q, max, r, g, new, old), Ow.Flats(own9, m, max))

def Here.tight(+own9: Ow.Own, x: Me9.Fix, +h: Me9.Here) -> Data:
  Gc.And(Here.live(own9, x, h), Me9.Here.room(h, 0n))

def Gives(+own9: Ow.Own, +x: Me9.Fix, +a: Nat, +h: Me9.Here, +z: Gc.Tree, +r: Nt.Res) -> Data:
  Hp.Ex(Nt.Wd, w => Hp.Ex(Me9.Here, k => Gc.And({r == Nt.Res.ret{w, MeTz.Here.state(own9, k)} : Nt.Res}, Gc.And(Here.live(own9, x, k), Gc.And(MeTz.Here.after(own9, a, h, k), MeTz.Here.holds(own9, k, z, w))))))

def Gives.maybe(+own9: Ow.Own, +x: Me9.Fix, +a: Nat, +h: Me9.Here, v: Maybe<&2, Fl.Val>, +r: Nt.Res) -> Data:
  match v:
    case Some{v0}:
      Gives(own9, x, a, h, Re.Tree.of(v0), r)
    case None{}:
      Me9.Fails(r)

law head:
  for +own9: Ow.Own
  for +x: Me9.Fix
  for +fine: MeTz.Fix.fine(own9, x)
  for +h: Me9.Here
  for +live: Here.live(own9, x, h)
  for +a: Fl.Val
  for +b: Fl.Val
  for +term: Me9.T(Fl.Val.is_term(a))
  for +w: Nt.Wd
  for +holds: MeTz.Here.holds(own9, h, Re.Tree.of(Fl.Val.con{a, b}), w)
  for +n: Nat
  exs v: Nt.Wd
  Gc.And({MeTz.Helper.run(own9, x, n, Sl.Rt.head(), [w], h) == Nt.Res.ret{v, MeTz.Here.state(own9, h)} : Nt.Res}, MeTz.Here.holds(own9, h, Re.Tree.of(a), v))

law tail:
  for +own9: Ow.Own
  for +x: Me9.Fix
  for +fine: MeTz.Fix.fine(own9, x)
  for +h: Me9.Here
  for +live: Here.live(own9, x, h)
  for +a: Fl.Val
  for +b: Fl.Val
  for +term: Me9.T(Fl.Val.is_term(a))
  for +w: Nt.Wd
  for +holds: MeTz.Here.holds(own9, h, Re.Tree.of(Fl.Val.con{a, b}), w)
  for +n: Nat
  exs v: Nt.Wd
  Gc.And({MeTz.Helper.run(own9, x, n, Sl.Rt.tail(), [w], h) == Nt.Res.ret{v, MeTz.Here.state(own9, h)} : Nt.Res}, MeTz.Here.holds(own9, h, Re.Tree.of(b), v))

law cons:
  for +own9: Ow.Own
  for +x: Me9.Fix
  for +fine: MeTz.Fix.fine(own9, x)
  for +h: Me9.Here
  for +live: Here.live(own9, x, h)
  for +room: Me9.Here.room(h, 2n)
  for +a: Fl.Val
  for +b: Fl.Val
  for +good: Me9.T(Re.Val.is_good(Fl.Val.con{a, b}, Re.Place.value{}))
  for +v: Nt.Wd
  for +w: Nt.Wd
  for +one: MeTz.Here.holds(own9, h, Re.Tree.of(a), v)
  for +two: MeTz.Here.holds(own9, h, Re.Tree.of(b), w)
  for +n: Nat
  Gives(own9, x, 2n, h, Re.Tree.of(Fl.Val.con{a, b}), MeTz.Helper.run(own9, x, n, Sl.Rt.cons(), [v, w], h))

law box:
  for +own9: Ow.Own
  for +x: Me9.Fix
  for +fine: MeTz.Fix.fine(own9, x)
  for +h: Me9.Here
  for +live: Here.live(own9, x, h)
  for +k: List<&2, Word(8n)>
  for +vs: Fl.Val
  for +boxed: Me9.T(Me9.Box.is(Nt.Special.of(k)))
  for +all: {Fl.Val.length(vs) == Me9.Box.takes(Nt.Special.of(k)) : Nat}
  for +room: Me9.Here.room(h, Fl.Val.length(vs))
  for +good: Me9.T(Re.Val.is_good(vs, Re.Place.fields{}))
  for +ws: List<&2, Nt.Wd>
  for +holds: MeTz.Here.all(own9, h, Re.Val.tree(vs, True{}), ws)
  for +n: Nat
  Gives(own9, x, Fl.Val.length(vs), h, Re.Tree.of(Fl.Val.ctor{k, vs}), MeTz.Helper.run(own9, x, n, Sl.Rt.box(Nt.Special.of(k)), ws, h))

law min:
  for +own9: Ow.Own
  for +x: Me9.Fix
  for +fine: MeTz.Fix.fine(own9, x)
  for +h: Me9.Here
  for +live: Here.live(own9, x, h)
  for +a: Fl.Val
  for +b: Fl.Val
  for +one: Me9.T(Fl.Val.is_term(a))
  for +two: Me9.T(Fl.Val.is_term(b))
  for +v: Nt.Wd
  for +w: Nt.Wd
  for +ha: MeTz.Here.holds(own9, h, Re.Tree.of(a), v)
  for +hb: MeTz.Here.holds(own9, h, Re.Tree.of(b), w)
  for +n: Nat
  Gives.maybe(own9, x, 0n, h, Me9.Min.val(Fl.Step.min(a, b, Nil{}, Nil{})), MeTz.Helper.run(own9, x, n, Sl.Rt.min(), [v, w], h))

law split:
  for +own9: Ow.Own
  for +x: Me9.Fix
  for +fine: MeTz.Fix.fine(own9, x)
  for +h: Me9.Here
  for +live: Here.live(own9, x, h)
  for +room: Me9.Here.room(h, Fl.Split.room())
  for +v: Fl.Val
  for +term: Me9.T(Fl.Val.is_term(v))
  for +good: Me9.T(Re.Val.is_good(v, Re.Place.value{}))
  for +other: {Me9.Is.pair(v) == False{} : Bool}
  for +w: Nt.Wd
  for +holds: MeTz.Here.holds(own9, h, Re.Tree.of(v), w)
  for +n: Nat
  Gc.Alt(Me9.Ends.more(Me9.Helper.steps(x), n, MeTz.Helper.run(own9, x, n, Sl.Rt.split(), [w], h)), Gives.maybe(own9, x, Fl.Split.room(), h, Me9.Two.val(Fl.Val.two(v)), MeTz.Helper.run(own9, x, n, Sl.Rt.split(), [w], h)))

law norm:
  for +own9: Ow.Own
  for +x: Me9.Fix
  for +fine: MeTz.Fix.fine(own9, x)
  for +h: Me9.Here
  for +live: Here.live(own9, x, h)
  for +room: Me9.Here.room(h, Fl.Norm.room())
  for +v: Fl.Val
  for +term: Me9.T(Fl.Val.is_term(v))
  for +good: Me9.T(Re.Val.is_good(v, Re.Place.value{}))
  for +other: {Maybe.is_some(&2, Fl.View, Fl.Val.view(v)) == False{} : Bool}
  for +w: Nt.Wd
  for +holds: MeTz.Here.holds(own9, h, Re.Tree.of(v), w)
  for +n: Nat
  Gc.Alt(Me9.Ends.more(Me9.Helper.steps(x), n, MeTz.Helper.run(own9, x, n, Sl.Rt.norm(), [w], h)), Gives.maybe(own9, x, Fl.Norm.room(), h, Fl.Val.norm(v), MeTz.Helper.run(own9, x, n, Sl.Rt.norm(), [w], h)))
