# sim_spec.bend of Compiler/Select/proofs, for each list gs of functions that has those of fine.bend. Made by a script

import Base
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Own9
import ../../../../../Compiler/Select/proofs/rt_list.bend as Pl
import ../../../../../Compiler/Select/proofs/rt_box.bend as Pb
import ../../../../../Compiler/Select/proofs/rt_min.bend as Pm
import ../../../../../Shared/proofs/kit.bend as K
import ./since.bend as Nw
import ../closed.bend as Cl
import ./fine.bend as Hv

def Is.call(+gs: Cl.Funs(), +h0: Own9.Here, +x: Own9.Fix, +c: Own9.Call, +p: Nat, r: Nt.Res) -> Data:
  Hp.Ex(Own9.Go, o => Hp.Ex(List<&2, Nt.Wd>, ws => Hp.Ex(Own9.Here, h => Gc.And({r == Own9.Go.run(p, o, ws, Own9.Here.state(h), gs) : Nt.Res},
    Gc.And(Gc.And({Own9.Go.fn(o) == Some{Own9.Call.fn(c)} : Maybe<&2, Nt.Fn>}, Own9.T(Own9.Go.suits(o, c))), Gc.And(Own9.Here.tight(x, h), Gc.And(Own9.Here.all(h, Own9.Call.trees(c), ws), Gc.And(Own9.T(Own9.Call.is_good(c)), Nw.Since(x, h0, h)))))))))

def Ends.call(+gs: Cl.Funs(), +h0: Own9.Here, +x: Own9.Fix, +k: Nat, +n: Nat, +t: Fl.Step, +r: Nt.Res) -> Data:
  Hp.Ex(Nat, i => Hp.Ex(Fl.State, s => Hp.Ex(Own9.Call, c => Hp.Ex(Nat, p => Gc.And(Own9.Path(i, Own9.Fix.bs(x), t, s),
    Gc.And({Fl.State.step(Own9.Fix.bs(x), s) == Own9.Call.step(Own9.Fix.bs(x), c) : Fl.Step}, Gc.And({Own9.Tail.call(s) == Some{c} : Maybe<&2, Own9.Call>},
      Gc.And(Gc.And(Gc.Lt(p, n), Gc.Le(n, Nat.add(k, p))), Is.call(gs, h0, x, c, p, r)))))))))

def Ends(+gs: Cl.Funs(), +h0: Own9.Here, +x: Own9.Fix, +b: Nat, +k: Nat, +n: Nat, +t: Fl.Step, +r: Nt.Res) -> Data:
  Gc.Alt(Own9.Ends.wrong(x, t), Gc.Alt(Own9.Ends.stuck(x, t, r), Gc.Alt(Own9.Ends.more(b, n, r), Gc.Alt(Own9.Ends.memory(x, t, r), Ends.call(gs, h0, x, k, n, t, r)))))

def Helper.run(+gs: Cl.Funs(), x: Own9.Fix, +n: Nat, u: Nat, +ws: List<&2, Nt.Wd>, h: Own9.Here) -> Nt.Res:
  Gc.Fn.run(n, Nt.Fn.rt{u}, ws, Own9.Here.state(h), gs)

def head(+gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Own9.Fix, +fine: Own9.Fix.fine(x), +h: Own9.Here, +live: Own9.Here.live(x, h), +a: Fl.Val, +b: Fl.Val, +term: Own9.T(Fl.Val.is_term(a)), +w: Nt.Wd, +holds: Own9.Here.holds(h, Re.Tree.of(Fl.Val.con{a, b}), w), +n: Nat) -> Sigma<Nt.Wd, v => Gc.And({Helper.run(gs, x, n, Sl.Rt.head(), [w], h) == Nt.Res.ret{v, Own9.Here.state(h)} : Nt.Res}, Own9.Here.holds(h, Re.Tree.of(a), v))>:
  %Hv.helper(gs, ag, x, n, Sl.Rt.head(), [w], h, {==}) : Sigma<Nt.Wd, v => Gc.And({_ == Nt.Res.ret{v, Own9.Here.state(h)} : Nt.Res}, Own9.Here.holds(h, Re.Tree.of(a), v))>
  Own9.head(x, fine, h, live, a, b, term, w, holds, n)

def tail(+gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Own9.Fix, +fine: Own9.Fix.fine(x), +h: Own9.Here, +live: Own9.Here.live(x, h), +a: Fl.Val, +b: Fl.Val, +term: Own9.T(Fl.Val.is_term(a)), +w: Nt.Wd, +holds: Own9.Here.holds(h, Re.Tree.of(Fl.Val.con{a, b}), w), +n: Nat) -> Sigma<Nt.Wd, v => Gc.And({Helper.run(gs, x, n, Sl.Rt.tail(), [w], h) == Nt.Res.ret{v, Own9.Here.state(h)} : Nt.Res}, Own9.Here.holds(h, Re.Tree.of(b), v))>:
  %Hv.helper(gs, ag, x, n, Sl.Rt.tail(), [w], h, {==}) : Sigma<Nt.Wd, v => Gc.And({_ == Nt.Res.ret{v, Own9.Here.state(h)} : Nt.Res}, Own9.Here.holds(h, Re.Tree.of(b), v))>
  Own9.tail(x, fine, h, live, a, b, term, w, holds, n)

def cons(+gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Own9.Fix, +fine: Own9.Fix.fine(x), +h: Own9.Here, +live: Own9.Here.live(x, h), +room: Own9.Here.room(h, 2n), +a: Fl.Val, +b: Fl.Val, +good: Own9.T(Re.Val.is_good(Fl.Val.con{a, b}, Re.Place.value{})), +v: Nt.Wd, +w: Nt.Wd, +one: Own9.Here.holds(h, Re.Tree.of(a), v), +two: Own9.Here.holds(h, Re.Tree.of(b), w), +n: Nat) -> Own9.Gives(x, 2n, h, Re.Tree.of(Fl.Val.con{a, b}), Helper.run(gs, x, n, Sl.Rt.cons(), [v, w], h)):
  %Hv.helper(gs, ag, x, n, Sl.Rt.cons(), [v, w], h, {==}) : Own9.Gives(x, 2n, h, Re.Tree.of(Fl.Val.con{a, b}), _)
  Own9.cons(x, fine, h, live, room, a, b, good, v, w, one, two, n)

def box.in(s: Nt.Special, h: Own9.T(Own9.Box.is(s))) -> Cl.T(Cl.has(Hv.Runs(), Sl.Rt.box(s))):
  match s:
    case Nt.Special.zero{}:
      K.ff(Cl.T(Cl.has(Hv.Runs(), Sl.Rt.box(Nt.Special.zero{}))), h)
    case Nt.Special.succ{}:
      {==}
    case Nt.Special.wnil{}:
      K.ff(Cl.T(Cl.has(Hv.Runs(), Sl.Rt.box(Nt.Special.wnil{}))), h)
    case Nt.Special.wcon{}:
      {==}
    case Nt.Special.u32{}:
      {==}
    case Nt.Special.none{}:
      K.ff(Cl.T(Cl.has(Hv.Runs(), Sl.Rt.box(Nt.Special.none{}))), h)

def box(+gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Own9.Fix, +fine: Own9.Fix.fine(x), +h: Own9.Here, +live: Own9.Here.live(x, h), +k: List<&2, Word(8n)>, +vs: Fl.Val, +boxed: Own9.T(Own9.Box.is(Nt.Special.of(k))), +all: {Fl.Val.length(vs) == Own9.Box.takes(Nt.Special.of(k)) : Nat}, +room: Own9.Here.room(h, Fl.Val.length(vs)), +good: Own9.T(Re.Val.is_good(vs, Re.Place.fields{})), +ws: List<&2, Nt.Wd>, +holds: Own9.Here.all(h, Re.Val.tree(vs, True{}), ws), +n: Nat) -> Own9.Gives(x, Fl.Val.length(vs), h, Re.Tree.of(Fl.Val.ctor{k, vs}), Helper.run(gs, x, n, Sl.Rt.box(Nt.Special.of(k)), ws, h)):
  %Hv.helper(gs, ag, x, n, Sl.Rt.box(Nt.Special.of(k)), ws, h, Hv.runs.in(Sl.Rt.box(Nt.Special.of(k)), box.in(Nt.Special.of(k), boxed))) : Own9.Gives(x, Fl.Val.length(vs), h, Re.Tree.of(Fl.Val.ctor{k, vs}), _)
  Own9.box(x, fine, h, live, k, vs, boxed, all, room, good, ws, holds, n)

def min(+gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Own9.Fix, +fine: Own9.Fix.fine(x), +h: Own9.Here, +live: Own9.Here.live(x, h), +a: Fl.Val, +b: Fl.Val, +one: Own9.T(Fl.Val.is_term(a)), +two: Own9.T(Fl.Val.is_term(b)), +v: Nt.Wd, +w: Nt.Wd, +ha: Own9.Here.holds(h, Re.Tree.of(a), v), +hb: Own9.Here.holds(h, Re.Tree.of(b), w), +n: Nat) -> Own9.Gives.maybe(x, 0n, h, Own9.Min.val(Fl.Step.min(a, b, Nil{}, Nil{})), Helper.run(gs, x, n, Sl.Rt.min(), [v, w], h)):
  %Hv.helper(gs, ag, x, n, Sl.Rt.min(), [v, w], h, {==}) : Own9.Gives.maybe(x, 0n, h, Own9.Min.val(Fl.Step.min(a, b, Nil{}, Nil{})), _)
  Own9.min(x, fine, h, live, a, b, one, two, v, w, ha, hb, n)

def split(+gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Own9.Fix, +fine: Own9.Fix.fine(x), +h: Own9.Here, +live: Own9.Here.live(x, h), +room: Own9.Here.room(h, Fl.Split.room()), +v: Fl.Val, +term: Own9.T(Fl.Val.is_term(v)), +good: Own9.T(Re.Val.is_good(v, Re.Place.value{})), +other: {Own9.Is.pair(v) == False{} : Bool}, +w: Nt.Wd, +holds: Own9.Here.holds(h, Re.Tree.of(v), w), +n: Nat) -> Gc.Alt(Own9.Ends.more(Own9.Helper.steps(x), n, Helper.run(gs, x, n, Sl.Rt.split(), [w], h)), Own9.Gives.maybe(x, Fl.Split.room(), h, Own9.Two.val(Fl.Val.two(v)), Helper.run(gs, x, n, Sl.Rt.split(), [w], h))):
  %Hv.helper(gs, ag, x, n, Sl.Rt.split(), [w], h, {==}) : Gc.Alt(Own9.Ends.more(Own9.Helper.steps(x), n, _), Own9.Gives.maybe(x, Fl.Split.room(), h, Own9.Two.val(Fl.Val.two(v)), _))
  Own9.split(x, fine, h, live, room, v, term, good, other, w, holds, n)

def norm(+gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Own9.Fix, +fine: Own9.Fix.fine(x), +h: Own9.Here, +live: Own9.Here.live(x, h), +room: Own9.Here.room(h, Fl.Norm.room()), +v: Fl.Val, +term: Own9.T(Fl.Val.is_term(v)), +good: Own9.T(Re.Val.is_good(v, Re.Place.value{})), +other: {Maybe.is_some(&2, Fl.View, Fl.Val.view(v)) == False{} : Bool}, +w: Nt.Wd, +holds: Own9.Here.holds(h, Re.Tree.of(v), w), +n: Nat) -> Gc.Alt(Own9.Ends.more(Own9.Helper.steps(x), n, Helper.run(gs, x, n, Sl.Rt.norm(), [w], h)), Own9.Gives.maybe(x, Fl.Norm.room(), h, Fl.Val.norm(v), Helper.run(gs, x, n, Sl.Rt.norm(), [w], h))):
  %Hv.helper(gs, ag, x, n, Sl.Rt.norm(), [w], h, {==}) : Gc.Alt(Own9.Ends.more(Own9.Helper.steps(x), n, _), Own9.Gives.maybe(x, Fl.Norm.room(), h, Fl.Val.norm(v), _))
  Own9.norm(x, fine, h, live, room, v, term, good, other, w, holds, n)
