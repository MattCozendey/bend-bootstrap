# sim_spec.bend, for an engine that may refuse. Made by handover/inside/told_alone.py

import Base
import ./told_own_sim_spec.bend as Own9QTz
import ../lane/sim_spec.bend as MeTz
import ../../../../shared/roles/proofs/closed.bend as Cl
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../shared/roles/proofs/any/fine.bend as Hv
import ../lane/fine.bend as HvQ
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Own9
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as Own9Q
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../shared/roles/proofs/any/sim_spec.bend as Me9

def head(+own9: Ow.Own, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Own9.Fix, +fine: Own9Q.Fix.fine(own9, x), +h: Own9.Here, +live: Own9QTz.Here.live(own9, x, h), +a: Fl.Val, +b: Fl.Val, +term: Own9.T(Fl.Val.is_term(a)), +w: Nt.Wd, +holds: Own9Q.Here.holds(own9, h, Re.Tree.of(Fl.Val.con{a, b}), w), +n: Nat) -> Sigma<Nt.Wd, v => Gc.And({MeTz.Helper.run(own9, gs, x, n, Sl.Rt.head(), [w], h) == Nt.Res.ret{v, Own9Q.Here.state(own9, h)} : Nt.Res}, Own9Q.Here.holds(own9, h, Re.Tree.of(a), v))>:
  %HvQ.helper(own9, gs, ag, x, n, Sl.Rt.head(), [w], h, {==}) : Sigma<Nt.Wd, v => Gc.And({_ == Nt.Res.ret{v, Own9Q.Here.state(own9, h)} : Nt.Res}, Own9Q.Here.holds(own9, h, Re.Tree.of(a), v))>
  Own9QTz.head(own9, x, fine, h, live, a, b, term, w, holds, n)

def tail(+own9: Ow.Own, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Own9.Fix, +fine: Own9Q.Fix.fine(own9, x), +h: Own9.Here, +live: Own9QTz.Here.live(own9, x, h), +a: Fl.Val, +b: Fl.Val, +term: Own9.T(Fl.Val.is_term(a)), +w: Nt.Wd, +holds: Own9Q.Here.holds(own9, h, Re.Tree.of(Fl.Val.con{a, b}), w), +n: Nat) -> Sigma<Nt.Wd, v => Gc.And({MeTz.Helper.run(own9, gs, x, n, Sl.Rt.tail(), [w], h) == Nt.Res.ret{v, Own9Q.Here.state(own9, h)} : Nt.Res}, Own9Q.Here.holds(own9, h, Re.Tree.of(b), v))>:
  %HvQ.helper(own9, gs, ag, x, n, Sl.Rt.tail(), [w], h, {==}) : Sigma<Nt.Wd, v => Gc.And({_ == Nt.Res.ret{v, Own9Q.Here.state(own9, h)} : Nt.Res}, Own9Q.Here.holds(own9, h, Re.Tree.of(b), v))>
  Own9QTz.tail(own9, x, fine, h, live, a, b, term, w, holds, n)

def cons(+own9: Ow.Own, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Own9.Fix, +fine: Own9Q.Fix.fine(own9, x), +h: Own9.Here, +live: Own9QTz.Here.live(own9, x, h), +room: Own9.Here.room(h, 2n), +a: Fl.Val, +b: Fl.Val, +good: Own9.T(Re.Val.is_good(Fl.Val.con{a, b}, Re.Place.value{})), +v: Nt.Wd, +w: Nt.Wd, +one: Own9Q.Here.holds(own9, h, Re.Tree.of(a), v), +two: Own9Q.Here.holds(own9, h, Re.Tree.of(b), w), +n: Nat) -> Own9QTz.Gives(own9, x, 2n, h, Re.Tree.of(Fl.Val.con{a, b}), MeTz.Helper.run(own9, gs, x, n, Sl.Rt.cons(), [v, w], h)):
  %HvQ.helper(own9, gs, ag, x, n, Sl.Rt.cons(), [v, w], h, {==}) : Own9QTz.Gives(own9, x, 2n, h, Re.Tree.of(Fl.Val.con{a, b}), _)
  Own9QTz.cons(own9, x, fine, h, live, room, a, b, good, v, w, one, two, n)

def box(+own9: Ow.Own, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Own9.Fix, +fine: Own9Q.Fix.fine(own9, x), +h: Own9.Here, +live: Own9QTz.Here.live(own9, x, h), +k: List<&2, Word(8n)>, +vs: Fl.Val, +boxed: Own9.T(Own9.Box.is(Nt.Special.of(k))), +all: {Fl.Val.length(vs) == Own9.Box.takes(Nt.Special.of(k)) : Nat}, +room: Own9.Here.room(h, Fl.Val.length(vs)), +good: Own9.T(Re.Val.is_good(vs, Re.Place.fields{})), +ws: List<&2, Nt.Wd>, +holds: Own9Q.Here.all(own9, h, Re.Val.tree(vs, True{}), ws), +n: Nat) -> Own9QTz.Gives(own9, x, Fl.Val.length(vs), h, Re.Tree.of(Fl.Val.ctor{k, vs}), MeTz.Helper.run(own9, gs, x, n, Sl.Rt.box(Nt.Special.of(k)), ws, h)):
  %HvQ.helper(own9, gs, ag, x, n, Sl.Rt.box(Nt.Special.of(k)), ws, h, Hv.runs.in(Sl.Rt.box(Nt.Special.of(k)), Me9.box.in(Nt.Special.of(k), boxed))) : Own9QTz.Gives(own9, x, Fl.Val.length(vs), h, Re.Tree.of(Fl.Val.ctor{k, vs}), _)
  Own9QTz.box(own9, x, fine, h, live, k, vs, boxed, all, room, good, ws, holds, n)

def min(+own9: Ow.Own, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Own9.Fix, +fine: Own9Q.Fix.fine(own9, x), +h: Own9.Here, +live: Own9QTz.Here.live(own9, x, h), +a: Fl.Val, +b: Fl.Val, +one: Own9.T(Fl.Val.is_term(a)), +two: Own9.T(Fl.Val.is_term(b)), +v: Nt.Wd, +w: Nt.Wd, +ha: Own9Q.Here.holds(own9, h, Re.Tree.of(a), v), +hb: Own9Q.Here.holds(own9, h, Re.Tree.of(b), w), +n: Nat) -> Own9QTz.Gives.maybe(own9, x, 0n, h, Own9.Min.val(Fl.Step.min(a, b, Nil{}, Nil{})), MeTz.Helper.run(own9, gs, x, n, Sl.Rt.min(), [v, w], h)):
  %HvQ.helper(own9, gs, ag, x, n, Sl.Rt.min(), [v, w], h, {==}) : Own9QTz.Gives.maybe(own9, x, 0n, h, Own9.Min.val(Fl.Step.min(a, b, Nil{}, Nil{})), _)
  Own9QTz.min(own9, x, fine, h, live, a, b, one, two, v, w, ha, hb, n)

def split(+own9: Ow.Own, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Own9.Fix, +fine: Own9Q.Fix.fine(own9, x), +h: Own9.Here, +live: Own9QTz.Here.live(own9, x, h), +room: Own9.Here.room(h, Fl.Split.room()), +v: Fl.Val, +term: Own9.T(Fl.Val.is_term(v)), +good: Own9.T(Re.Val.is_good(v, Re.Place.value{})), +other: {Own9.Is.pair(v) == False{} : Bool}, +w: Nt.Wd, +holds: Own9Q.Here.holds(own9, h, Re.Tree.of(v), w), +n: Nat) -> Gc.Alt(Own9.Ends.more(Own9.Helper.steps(x), n, MeTz.Helper.run(own9, gs, x, n, Sl.Rt.split(), [w], h)), Own9QTz.Gives.maybe(own9, x, Fl.Split.room(), h, Own9.Two.val(Fl.Val.two(v)), MeTz.Helper.run(own9, gs, x, n, Sl.Rt.split(), [w], h))):
  %HvQ.helper(own9, gs, ag, x, n, Sl.Rt.split(), [w], h, {==}) : Gc.Alt(Own9.Ends.more(Own9.Helper.steps(x), n, _), Own9QTz.Gives.maybe(own9, x, Fl.Split.room(), h, Own9.Two.val(Fl.Val.two(v)), _))
  Own9QTz.split(own9, x, fine, h, live, room, v, term, good, other, w, holds, n)

def norm(+own9: Ow.Own, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Own9.Fix, +fine: Own9Q.Fix.fine(own9, x), +h: Own9.Here, +live: Own9QTz.Here.live(own9, x, h), +room: Own9.Here.room(h, Fl.Norm.room()), +v: Fl.Val, +term: Own9.T(Fl.Val.is_term(v)), +good: Own9.T(Re.Val.is_good(v, Re.Place.value{})), +other: {Maybe.is_some(&2, Fl.View, Fl.Val.view(v)) == False{} : Bool}, +w: Nt.Wd, +holds: Own9Q.Here.holds(own9, h, Re.Tree.of(v), w), +n: Nat) -> Gc.Alt(Own9.Ends.more(Own9.Helper.steps(x), n, MeTz.Helper.run(own9, gs, x, n, Sl.Rt.norm(), [w], h)), Own9QTz.Gives.maybe(own9, x, Fl.Norm.room(), h, Fl.Val.norm(v), MeTz.Helper.run(own9, gs, x, n, Sl.Rt.norm(), [w], h))):
  %HvQ.helper(own9, gs, ag, x, n, Sl.Rt.norm(), [w], h, {==}) : Gc.Alt(Own9.Ends.more(Own9.Helper.steps(x), n, _), Own9QTz.Gives.maybe(own9, x, Fl.Norm.room(), h, Fl.Val.norm(v), _))
  Own9QTz.norm(own9, x, fine, h, live, room, v, term, good, other, w, holds, n)
