# sim_spec.bend, for a heap that is Alive (Compiler/Runtime/proofs/gc_alive.bend). Made by handover/inside/alive.py

import Base
import ../sim_spec.bend as Me9
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../../../Flow/impl.bend as Fl
import ../../../Flow/spec.bend as Fs
import ../find.bend as F
import ../../../Runtime/proofs/gc_alive.bend as Al
import ../../../Runtime/proofs/arr_hold.bend as Ah
import ../../../Native/impl.bend as Nt
import ../../../Runtime/proofs/gc_heap.bend as Hp
import ../rel.bend as Re
import ../../impl.bend as Sl

def Fix.fine(x: Me9.Fix) -> Data:
  match x:
    case Me9.Fix{+y, _, _, +st, +ps}:
      Gc.And(Al.Fine(y), Gc.And(F.Named(st, ps), Me9.T(Fs.Blocks.are_ok(List.append(&2, Fl.Block, st, Fs.Parts.blocks(ps)), Fs.Prog.blocks(Fs.Prog{st, ps})))))

def Here.live(x: Me9.Fix, h: Me9.Here) -> Data:
  match x h:
    case Me9.Fix{+y, +q, +max, _, _} Me9.Here{+m, +r, +g, +new, +old}:
      Gc.And(Al.Alive(y, q, max, r, g, new, old), Ah.Flats(m, max))

def Here.tight(x: Me9.Fix, +h: Me9.Here) -> Data:
  Gc.And(Here.live(x, h), Me9.Here.room(h, 0n))

def Gives(+x: Me9.Fix, +a: Nat, +h: Me9.Here, +z: Gc.Tree, +r: Nt.Res) -> Data:
  Hp.Ex(Nt.Wd, w => Hp.Ex(Me9.Here, k => Gc.And({r == Nt.Res.ret{w, Me9.Here.state(k)} : Nt.Res}, Gc.And(Here.live(x, k), Gc.And(Me9.Here.after(a, h, k), Me9.Here.holds(k, z, w))))))

def Gives.maybe(+x: Me9.Fix, +a: Nat, +h: Me9.Here, v: Maybe<&2, Fl.Val>, +r: Nt.Res) -> Data:
  match v:
    case Some{v0}:
      Gives(x, a, h, Re.Tree.of(v0), r)
    case None{}:
      Me9.Fails(r)

law head:
  for +x: Me9.Fix
  for +fine: Fix.fine(x)
  for +h: Me9.Here
  for +live: Here.live(x, h)
  for +a: Fl.Val
  for +b: Fl.Val
  for +term: Me9.T(Fl.Val.is_term(a))
  for +w: Nt.Wd
  for +holds: Me9.Here.holds(h, Re.Tree.of(Fl.Val.con{a, b}), w)
  for +n: Nat
  exs v: Nt.Wd
  Gc.And({Me9.Helper.run(x, n, Sl.Rt.head(), [w], h) == Nt.Res.ret{v, Me9.Here.state(h)} : Nt.Res}, Me9.Here.holds(h, Re.Tree.of(a), v))

law tail:
  for +x: Me9.Fix
  for +fine: Fix.fine(x)
  for +h: Me9.Here
  for +live: Here.live(x, h)
  for +a: Fl.Val
  for +b: Fl.Val
  for +term: Me9.T(Fl.Val.is_term(a))
  for +w: Nt.Wd
  for +holds: Me9.Here.holds(h, Re.Tree.of(Fl.Val.con{a, b}), w)
  for +n: Nat
  exs v: Nt.Wd
  Gc.And({Me9.Helper.run(x, n, Sl.Rt.tail(), [w], h) == Nt.Res.ret{v, Me9.Here.state(h)} : Nt.Res}, Me9.Here.holds(h, Re.Tree.of(b), v))

law cons:
  for +x: Me9.Fix
  for +fine: Fix.fine(x)
  for +h: Me9.Here
  for +live: Here.live(x, h)
  for +room: Me9.Here.room(h, 2n)
  for +a: Fl.Val
  for +b: Fl.Val
  for +good: Me9.T(Re.Val.is_good(Fl.Val.con{a, b}, Re.Place.value{}))
  for +v: Nt.Wd
  for +w: Nt.Wd
  for +one: Me9.Here.holds(h, Re.Tree.of(a), v)
  for +two: Me9.Here.holds(h, Re.Tree.of(b), w)
  for +n: Nat
  Gives(x, 2n, h, Re.Tree.of(Fl.Val.con{a, b}), Me9.Helper.run(x, n, Sl.Rt.cons(), [v, w], h))

law box:
  for +x: Me9.Fix
  for +fine: Fix.fine(x)
  for +h: Me9.Here
  for +live: Here.live(x, h)
  for +k: List<&2, Word(8n)>
  for +vs: Fl.Val
  for +boxed: Me9.T(Me9.Box.is(Nt.Special.of(k)))
  for +all: {Fl.Val.length(vs) == Me9.Box.takes(Nt.Special.of(k)) : Nat}
  for +room: Me9.Here.room(h, Fl.Val.length(vs))
  for +good: Me9.T(Re.Val.is_good(vs, Re.Place.fields{}))
  for +ws: List<&2, Nt.Wd>
  for +holds: Me9.Here.all(h, Re.Val.tree(vs, True{}), ws)
  for +n: Nat
  Gives(x, Fl.Val.length(vs), h, Re.Tree.of(Fl.Val.ctor{k, vs}), Me9.Helper.run(x, n, Sl.Rt.box(Nt.Special.of(k)), ws, h))

law min:
  for +x: Me9.Fix
  for +fine: Fix.fine(x)
  for +h: Me9.Here
  for +live: Here.live(x, h)
  for +a: Fl.Val
  for +b: Fl.Val
  for +one: Me9.T(Fl.Val.is_term(a))
  for +two: Me9.T(Fl.Val.is_term(b))
  for +v: Nt.Wd
  for +w: Nt.Wd
  for +ha: Me9.Here.holds(h, Re.Tree.of(a), v)
  for +hb: Me9.Here.holds(h, Re.Tree.of(b), w)
  for +n: Nat
  Gives.maybe(x, 0n, h, Me9.Min.val(Fl.Step.min(a, b, Nil{}, Nil{})), Me9.Helper.run(x, n, Sl.Rt.min(), [v, w], h))

law split:
  for +x: Me9.Fix
  for +fine: Fix.fine(x)
  for +h: Me9.Here
  for +live: Here.live(x, h)
  for +room: Me9.Here.room(h, Fl.Split.room())
  for +v: Fl.Val
  for +term: Me9.T(Fl.Val.is_term(v))
  for +good: Me9.T(Re.Val.is_good(v, Re.Place.value{}))
  for +other: {Me9.Is.pair(v) == False{} : Bool}
  for +w: Nt.Wd
  for +holds: Me9.Here.holds(h, Re.Tree.of(v), w)
  for +n: Nat
  Gc.Alt(Me9.Ends.more(Me9.Helper.steps(x), n, Me9.Helper.run(x, n, Sl.Rt.split(), [w], h)), Gives.maybe(x, Fl.Split.room(), h, Me9.Two.val(Fl.Val.two(v)), Me9.Helper.run(x, n, Sl.Rt.split(), [w], h)))

law norm:
  for +x: Me9.Fix
  for +fine: Fix.fine(x)
  for +h: Me9.Here
  for +live: Here.live(x, h)
  for +room: Me9.Here.room(h, Fl.Norm.room())
  for +v: Fl.Val
  for +term: Me9.T(Fl.Val.is_term(v))
  for +good: Me9.T(Re.Val.is_good(v, Re.Place.value{}))
  for +other: {Maybe.is_some(&2, Fl.View, Fl.Val.view(v)) == False{} : Bool}
  for +w: Nt.Wd
  for +holds: Me9.Here.holds(h, Re.Tree.of(v), w)
  for +n: Nat
  Gc.Alt(Me9.Ends.more(Me9.Helper.steps(x), n, Me9.Helper.run(x, n, Sl.Rt.norm(), [w], h)), Gives.maybe(x, Fl.Norm.room(), h, Fl.Val.norm(v), Me9.Helper.run(x, n, Sl.Rt.norm(), [w], h)))
