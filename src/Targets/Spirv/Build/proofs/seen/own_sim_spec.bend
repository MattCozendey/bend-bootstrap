# sim_spec.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen.py

import Base
import ./plain_gc_spec.bend as Gc0
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as Me0
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Me9
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Select/impl.bend as Sl

def Helper.run(+own9: Ow.Own, x: Me9.Fix, +n: Nat, u: Nat, +ws: List<&2, Nt.Wd>, h: Me9.Here) -> Nt.Res:
  Gc0.Fn.run(own9, n, Nt.Fn.rt{u}, ws, Me0.Here.state(own9, h), Me9.Fix.fs(x))

law head:
  for +own9: Ow.Own
  for +x: Me9.Fix
  for +fine: Me0.Fix.fine(own9, x)
  for +h: Me9.Here
  for +live: Me0.Here.live(own9, x, h)
  for +a: Fl.Val
  for +b: Fl.Val
  for +term: Me9.T(Fl.Val.is_term(a))
  for +w: Nt.Wd
  for +holds: Me0.Here.holds(own9, h, Re.Tree.of(Fl.Val.con{a, b}), w)
  for +n: Nat
  exs v: Nt.Wd
  Gc.And({Helper.run(own9, x, n, Sl.Rt.head(), [w], h) == Nt.Res.ret{v, Me0.Here.state(own9, h)} : Nt.Res}, Me0.Here.holds(own9, h, Re.Tree.of(a), v))

law tail:
  for +own9: Ow.Own
  for +x: Me9.Fix
  for +fine: Me0.Fix.fine(own9, x)
  for +h: Me9.Here
  for +live: Me0.Here.live(own9, x, h)
  for +a: Fl.Val
  for +b: Fl.Val
  for +term: Me9.T(Fl.Val.is_term(a))
  for +w: Nt.Wd
  for +holds: Me0.Here.holds(own9, h, Re.Tree.of(Fl.Val.con{a, b}), w)
  for +n: Nat
  exs v: Nt.Wd
  Gc.And({Helper.run(own9, x, n, Sl.Rt.tail(), [w], h) == Nt.Res.ret{v, Me0.Here.state(own9, h)} : Nt.Res}, Me0.Here.holds(own9, h, Re.Tree.of(b), v))

law cons:
  for +own9: Ow.Own
  for +x: Me9.Fix
  for +fine: Me0.Fix.fine(own9, x)
  for +h: Me9.Here
  for +live: Me0.Here.live(own9, x, h)
  for +room: Me9.Here.room(h, 2n)
  for +a: Fl.Val
  for +b: Fl.Val
  for +good: Me9.T(Re.Val.is_good(Fl.Val.con{a, b}, Re.Place.value{}))
  for +v: Nt.Wd
  for +w: Nt.Wd
  for +one: Me0.Here.holds(own9, h, Re.Tree.of(a), v)
  for +two: Me0.Here.holds(own9, h, Re.Tree.of(b), w)
  for +n: Nat
  Me0.Gives(own9, x, 2n, h, Re.Tree.of(Fl.Val.con{a, b}), Helper.run(own9, x, n, Sl.Rt.cons(), [v, w], h))

law box:
  for +own9: Ow.Own
  for +x: Me9.Fix
  for +fine: Me0.Fix.fine(own9, x)
  for +h: Me9.Here
  for +live: Me0.Here.live(own9, x, h)
  for +k: List<&2, Word(8n)>
  for +vs: Fl.Val
  for +boxed: Me9.T(Me9.Box.is(Nt.Special.of(k)))
  for +all: {Fl.Val.length(vs) == Me9.Box.takes(Nt.Special.of(k)) : Nat}
  for +room: Me9.Here.room(h, Fl.Val.length(vs))
  for +good: Me9.T(Re.Val.is_good(vs, Re.Place.fields{}))
  for +ws: List<&2, Nt.Wd>
  for +holds: Me0.Here.all(own9, h, Re.Val.tree(vs, True{}), ws)
  for +n: Nat
  Me0.Gives(own9, x, Fl.Val.length(vs), h, Re.Tree.of(Fl.Val.ctor{k, vs}), Helper.run(own9, x, n, Sl.Rt.box(Nt.Special.of(k)), ws, h))

law min:
  for +own9: Ow.Own
  for +x: Me9.Fix
  for +fine: Me0.Fix.fine(own9, x)
  for +h: Me9.Here
  for +live: Me0.Here.live(own9, x, h)
  for +a: Fl.Val
  for +b: Fl.Val
  for +one: Me9.T(Fl.Val.is_term(a))
  for +two: Me9.T(Fl.Val.is_term(b))
  for +v: Nt.Wd
  for +w: Nt.Wd
  for +ha: Me0.Here.holds(own9, h, Re.Tree.of(a), v)
  for +hb: Me0.Here.holds(own9, h, Re.Tree.of(b), w)
  for +n: Nat
  Me0.Gives.maybe(own9, x, 0n, h, Me9.Min.val(Fl.Step.min(a, b, Nil{}, Nil{})), Helper.run(own9, x, n, Sl.Rt.min(), [v, w], h))

law split:
  for +own9: Ow.Own
  for +x: Me9.Fix
  for +fine: Me0.Fix.fine(own9, x)
  for +h: Me9.Here
  for +live: Me0.Here.live(own9, x, h)
  for +room: Me9.Here.room(h, Fl.Split.room())
  for +v: Fl.Val
  for +term: Me9.T(Fl.Val.is_term(v))
  for +good: Me9.T(Re.Val.is_good(v, Re.Place.value{}))
  for +other: {Me9.Is.pair(v) == False{} : Bool}
  for +w: Nt.Wd
  for +holds: Me0.Here.holds(own9, h, Re.Tree.of(v), w)
  for +n: Nat
  Gc.Alt(Me9.Ends.more(Me9.Helper.steps(x), n, Helper.run(own9, x, n, Sl.Rt.split(), [w], h)), Me0.Gives.maybe(own9, x, Fl.Split.room(), h, Me9.Two.val(Fl.Val.two(v)), Helper.run(own9, x, n, Sl.Rt.split(), [w], h)))

law norm:
  for +own9: Ow.Own
  for +x: Me9.Fix
  for +fine: Me0.Fix.fine(own9, x)
  for +h: Me9.Here
  for +live: Me0.Here.live(own9, x, h)
  for +room: Me9.Here.room(h, Fl.Norm.room())
  for +v: Fl.Val
  for +term: Me9.T(Fl.Val.is_term(v))
  for +good: Me9.T(Re.Val.is_good(v, Re.Place.value{}))
  for +other: {Maybe.is_some(&2, Fl.View, Fl.Val.view(v)) == False{} : Bool}
  for +w: Nt.Wd
  for +holds: Me0.Here.holds(own9, h, Re.Tree.of(v), w)
  for +n: Nat
  Gc.Alt(Me9.Ends.more(Me9.Helper.steps(x), n, Helper.run(own9, x, n, Sl.Rt.norm(), [w], h)), Me0.Gives.maybe(own9, x, Fl.Norm.room(), h, Fl.Val.norm(v), Helper.run(own9, x, n, Sl.Rt.norm(), [w], h)))
