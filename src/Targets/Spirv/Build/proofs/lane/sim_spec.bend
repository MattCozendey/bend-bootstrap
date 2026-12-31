# sim_spec.bend, for the heap of a program and for that of a lane (Compiler/Runtime/proofs/own_heap.bend). Made by handover/inside/own.py

import Base
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as Own9Q
import ./since.bend as NwQ
import ../../../../shared/roles/proofs/closed.bend as Cl
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Own9
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Flow/impl.bend as Fl
import ./fine.bend as HvQ
import ../../../../shared/roles/proofs/any/fine.bend as Hv
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../shared/roles/proofs/any/sim_spec.bend as Me9
import ../../../../../Compiler/Native/proofs/leg.bend as Leg
import ../../../../../Compiler/Select/proofs/own/frames_good.bend as SgQ

# as Ends.stuck and Ends.memory of Select/proofs/sim_spec.bend, where r is the run up to its first jump
def Ends.stuck(+gs: Cl.Funs(), x: Own9.Fix, t: Fl.Step, r: Nt.Res) -> Data:
  Gc.And(Hp.Ex(Nat, i => {Fl.State.run(i, Own9.Fix.bs(x), t) == Fl.Step.stuck{} : Fl.Step}),
    Gc.Alt(Hp.Ex(Nt.State, s => {r == Leg.done(Nt.Status.none(), s) : Nt.Res}), {r == Nt.Res.trap{} : Nt.Res}))

def Ends.memory(+gs: Cl.Funs(), x: Own9.Fix, t: Fl.Step, r: Nt.Res) -> Data:
  Gc.And(Hp.Ex(Nt.State, s => {Leg.Last(r, gs) == Nt.Res.ret{Nt.Status.memory(), s} : Nt.Res}),
    Gc.Alt({Hp.Lim.is_none(Own9.Fix.q(x)) == True{} : Bool},
      Hp.Ex(Nat, i => Hp.Ex(Fl.State, u => Gc.And({Fl.State.run(i, Own9.Fix.bs(x), t) == Fl.Step.next{u} : Fl.Step}, Own9.Is.large(u))))))

# the end with no memory, from a run that gives what the code c gives
def memory.of(+gs: Cl.Funs(), +x: Own9.Fix, +t: Fl.Step, +r: Nt.Res, +n: Nat, +c: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +e: {r == Leg.run(n, c, ls, s, gs) : Nt.Res}, ex: Hp.Ex(Nt.State, u => {Nt.Ins.run(n, c, ls, s, gs) == Nt.Res.ret{Nt.Status.memory(), u} : Nt.Res}),
  why: Gc.Alt({Hp.Lim.is_none(Own9.Fix.q(x)) == True{} : Bool}, Hp.Ex(Nat, i => Hp.Ex(Fl.State, u => Gc.And({Fl.State.run(i, Own9.Fix.bs(x), t) == Fl.Step.next{u} : Fl.Step}, Own9.Is.large(u)))))) -> Ends.memory(gs, x, t, r):
  match ex:
    case Tuple{+s2, em}:
      ((s2, (%Equal.sym(Nt.Res, r, Leg.run(n, c, ls, s, gs), e) : {Leg.Last(_, gs) == Nt.Res.ret{Nt.Status.memory(), s2} : Nt.Res};
        Equal.trans(Nt.Res, Leg.Last(Leg.run(n, c, ls, s, gs), gs), Nt.Ins.run(n, c, ls, s, gs), Nt.Res.ret{Nt.Status.memory(), s2}, Equal.sym(Nt.Res, Nt.Ins.run(n, c, ls, s, gs), Leg.Last(Leg.run(n, c, ls, s, gs), gs), Leg.last(n, c, ls, s, gs)), em))), why)

# the jump that makes a call
def Go.leg(+p: Nat, o: Own9.Go, ws: List<&2, Nt.Wd>, s: Nt.State) -> Nt.Res:
  match o:
    case Own9.Go.jump{f}:
      Leg.jump(p, f, ws, s)
    case Own9.Go.goto{w}:
      Leg.goto(p, w, ws, s)

def Is.call(+own9: Ow.Own, +gs: Cl.Funs(), +h0: Own9.Here, +x: Own9.Fix, +c: Own9.Call, +p: Nat, r: Nt.Res) -> Data:
  Hp.Ex(Own9.Go, o => Hp.Ex(List<&2, Nt.Wd>, ws => Hp.Ex(Own9.Here, h => Gc.And({r == Go.leg(p, o, ws, Own9Q.Here.state(own9, h)) : Nt.Res},
    Gc.And(Gc.And({Own9.Go.fn(o) == Some{Own9.Call.fn(c)} : Maybe<&2, Nt.Fn>}, Own9.T(Own9.Go.suits(o, c))), Gc.And(Own9Q.Here.tight(own9, x, h), Gc.And(Own9Q.Here.all(own9, h, Own9.Call.trees(c), ws), Gc.And(Own9.T(SgQ.Call.good(own9, c)), NwQ.Since(own9, x, h0, h)))))))))

def Ends.call(+own9: Ow.Own, +gs: Cl.Funs(), +h0: Own9.Here, +x: Own9.Fix, +k: Nat, +n: Nat, +t: Fl.Step, +r: Nt.Res) -> Data:
  Hp.Ex(Nat, i => Hp.Ex(Fl.State, s => Hp.Ex(Own9.Call, c => Hp.Ex(Nat, p => Gc.And(Own9.Path(i, Own9.Fix.bs(x), t, s),
    Gc.And({Fl.State.step(Own9.Fix.bs(x), s) == Own9.Call.step(Own9.Fix.bs(x), c) : Fl.Step}, Gc.And({Own9.Tail.call(s) == Some{c} : Maybe<&2, Own9.Call>},
      Gc.And(Gc.And(Gc.Lt(p, n), Gc.Le(n, Nat.add(k, p))), Is.call(own9, gs, h0, x, c, p, r)))))))))

def Ends(+own9: Ow.Own, +gs: Cl.Funs(), +h0: Own9.Here, +x: Own9.Fix, +b: Nat, +k: Nat, +n: Nat, +t: Fl.Step, +r: Nt.Res) -> Data:
  Gc.Alt(Own9.Ends.wrong(x, t), Gc.Alt(Ends.stuck(gs, x, t, r), Gc.Alt(Own9.Ends.more(b, n, r), Gc.Alt(Ends.memory(gs, x, t, r), Ends.call(own9, gs, h0, x, k, n, t, r)))))

def Helper.run(+own9: Ow.Own, +gs: Cl.Funs(), x: Own9.Fix, +n: Nat, u: Nat, +ws: List<&2, Nt.Wd>, h: Own9.Here) -> Nt.Res:
  Gc.Fn.run(n, Nt.Fn.rt{u}, ws, Own9Q.Here.state(own9, h), gs)

def head(+own9: Ow.Own, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Own9.Fix, +fine: Own9Q.Fix.fine(own9, x), +h: Own9.Here, +live: Own9Q.Here.live(own9, x, h), +a: Fl.Val, +b: Fl.Val, +term: Own9.T(Fl.Val.is_term(a)), +w: Nt.Wd, +holds: Own9Q.Here.holds(own9, h, Re.Tree.of(Fl.Val.con{a, b}), w), +n: Nat) -> Sigma<Nt.Wd, v => Gc.And({Helper.run(own9, gs, x, n, Sl.Rt.head(), [w], h) == Nt.Res.ret{v, Own9Q.Here.state(own9, h)} : Nt.Res}, Own9Q.Here.holds(own9, h, Re.Tree.of(a), v))>:
  %HvQ.helper(own9, gs, ag, x, n, Sl.Rt.head(), [w], h, {==}) : Sigma<Nt.Wd, v => Gc.And({_ == Nt.Res.ret{v, Own9Q.Here.state(own9, h)} : Nt.Res}, Own9Q.Here.holds(own9, h, Re.Tree.of(a), v))>
  Own9Q.head(own9, x, fine, h, live, a, b, term, w, holds, n)

def tail(+own9: Ow.Own, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Own9.Fix, +fine: Own9Q.Fix.fine(own9, x), +h: Own9.Here, +live: Own9Q.Here.live(own9, x, h), +a: Fl.Val, +b: Fl.Val, +term: Own9.T(Fl.Val.is_term(a)), +w: Nt.Wd, +holds: Own9Q.Here.holds(own9, h, Re.Tree.of(Fl.Val.con{a, b}), w), +n: Nat) -> Sigma<Nt.Wd, v => Gc.And({Helper.run(own9, gs, x, n, Sl.Rt.tail(), [w], h) == Nt.Res.ret{v, Own9Q.Here.state(own9, h)} : Nt.Res}, Own9Q.Here.holds(own9, h, Re.Tree.of(b), v))>:
  %HvQ.helper(own9, gs, ag, x, n, Sl.Rt.tail(), [w], h, {==}) : Sigma<Nt.Wd, v => Gc.And({_ == Nt.Res.ret{v, Own9Q.Here.state(own9, h)} : Nt.Res}, Own9Q.Here.holds(own9, h, Re.Tree.of(b), v))>
  Own9Q.tail(own9, x, fine, h, live, a, b, term, w, holds, n)

def cons(+own9: Ow.Own, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Own9.Fix, +fine: Own9Q.Fix.fine(own9, x), +h: Own9.Here, +live: Own9Q.Here.live(own9, x, h), +room: Own9.Here.room(h, 2n), +a: Fl.Val, +b: Fl.Val, +good: Own9.T(Re.Val.is_good(Fl.Val.con{a, b}, Re.Place.value{})), +v: Nt.Wd, +w: Nt.Wd, +one: Own9Q.Here.holds(own9, h, Re.Tree.of(a), v), +two: Own9Q.Here.holds(own9, h, Re.Tree.of(b), w), +n: Nat) -> Own9Q.Gives(own9, x, 2n, h, Re.Tree.of(Fl.Val.con{a, b}), Helper.run(own9, gs, x, n, Sl.Rt.cons(), [v, w], h)):
  %HvQ.helper(own9, gs, ag, x, n, Sl.Rt.cons(), [v, w], h, {==}) : Own9Q.Gives(own9, x, 2n, h, Re.Tree.of(Fl.Val.con{a, b}), _)
  Own9Q.cons(own9, x, fine, h, live, room, a, b, good, v, w, one, two, n)

def box(+own9: Ow.Own, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Own9.Fix, +fine: Own9Q.Fix.fine(own9, x), +h: Own9.Here, +live: Own9Q.Here.live(own9, x, h), +k: List<&2, Word(8n)>, +vs: Fl.Val, +boxed: Own9.T(Own9.Box.is(Nt.Special.of(k))), +all: {Fl.Val.length(vs) == Own9.Box.takes(Nt.Special.of(k)) : Nat}, +room: Own9.Here.room(h, Fl.Val.length(vs)), +good: Own9.T(Re.Val.is_good(vs, Re.Place.fields{})), +ws: List<&2, Nt.Wd>, +holds: Own9Q.Here.all(own9, h, Re.Val.tree(vs, True{}), ws), +n: Nat) -> Own9Q.Gives(own9, x, Fl.Val.length(vs), h, Re.Tree.of(Fl.Val.ctor{k, vs}), Helper.run(own9, gs, x, n, Sl.Rt.box(Nt.Special.of(k)), ws, h)):
  %HvQ.helper(own9, gs, ag, x, n, Sl.Rt.box(Nt.Special.of(k)), ws, h, Hv.runs.in(Sl.Rt.box(Nt.Special.of(k)), Me9.box.in(Nt.Special.of(k), boxed))) : Own9Q.Gives(own9, x, Fl.Val.length(vs), h, Re.Tree.of(Fl.Val.ctor{k, vs}), _)
  Own9Q.box(own9, x, fine, h, live, k, vs, boxed, all, room, good, ws, holds, n)

def min(+own9: Ow.Own, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Own9.Fix, +fine: Own9Q.Fix.fine(own9, x), +h: Own9.Here, +live: Own9Q.Here.live(own9, x, h), +a: Fl.Val, +b: Fl.Val, +one: Own9.T(Fl.Val.is_term(a)), +two: Own9.T(Fl.Val.is_term(b)), +v: Nt.Wd, +w: Nt.Wd, +ha: Own9Q.Here.holds(own9, h, Re.Tree.of(a), v), +hb: Own9Q.Here.holds(own9, h, Re.Tree.of(b), w), +n: Nat) -> Own9Q.Gives.maybe(own9, x, 0n, h, Own9.Min.val(Fl.Step.min(a, b, Nil{}, Nil{})), Helper.run(own9, gs, x, n, Sl.Rt.min(), [v, w], h)):
  %HvQ.helper(own9, gs, ag, x, n, Sl.Rt.min(), [v, w], h, {==}) : Own9Q.Gives.maybe(own9, x, 0n, h, Own9.Min.val(Fl.Step.min(a, b, Nil{}, Nil{})), _)
  Own9Q.min(own9, x, fine, h, live, a, b, one, two, v, w, ha, hb, n)

def split(+own9: Ow.Own, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Own9.Fix, +fine: Own9Q.Fix.fine(own9, x), +h: Own9.Here, +live: Own9Q.Here.live(own9, x, h), +room: Own9.Here.room(h, Fl.Split.room()), +v: Fl.Val, +term: Own9.T(Fl.Val.is_term(v)), +good: Own9.T(Re.Val.is_good(v, Re.Place.value{})), +other: {Own9.Is.pair(v) == False{} : Bool}, +w: Nt.Wd, +holds: Own9Q.Here.holds(own9, h, Re.Tree.of(v), w), +n: Nat) -> Gc.Alt(Own9.Ends.more(Own9.Helper.steps(x), n, Helper.run(own9, gs, x, n, Sl.Rt.split(), [w], h)), Own9Q.Gives.maybe(own9, x, Fl.Split.room(), h, Own9.Two.val(Fl.Val.two(v)), Helper.run(own9, gs, x, n, Sl.Rt.split(), [w], h))):
  %HvQ.helper(own9, gs, ag, x, n, Sl.Rt.split(), [w], h, {==}) : Gc.Alt(Own9.Ends.more(Own9.Helper.steps(x), n, _), Own9Q.Gives.maybe(own9, x, Fl.Split.room(), h, Own9.Two.val(Fl.Val.two(v)), _))
  Own9Q.split(own9, x, fine, h, live, room, v, term, good, other, w, holds, n)

def norm(+own9: Ow.Own, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Own9.Fix, +fine: Own9Q.Fix.fine(own9, x), +h: Own9.Here, +live: Own9Q.Here.live(own9, x, h), +room: Own9.Here.room(h, Fl.Norm.room()), +v: Fl.Val, +term: Own9.T(Fl.Val.is_term(v)), +good: Own9.T(Re.Val.is_good(v, Re.Place.value{})), +other: {Maybe.is_some(&2, Fl.View, Fl.Val.view(v)) == False{} : Bool}, +w: Nt.Wd, +holds: Own9Q.Here.holds(own9, h, Re.Tree.of(v), w), +n: Nat) -> Gc.Alt(Own9.Ends.more(Own9.Helper.steps(x), n, Helper.run(own9, gs, x, n, Sl.Rt.norm(), [w], h)), Own9Q.Gives.maybe(own9, x, Fl.Norm.room(), h, Fl.Val.norm(v), Helper.run(own9, gs, x, n, Sl.Rt.norm(), [w], h))):
  %HvQ.helper(own9, gs, ag, x, n, Sl.Rt.norm(), [w], h, {==}) : Gc.Alt(Own9.Ends.more(Own9.Helper.steps(x), n, _), Own9Q.Gives.maybe(own9, x, Fl.Norm.room(), h, Fl.Val.norm(v), _))
  Own9Q.norm(own9, x, fine, h, live, room, v, term, good, other, w, holds, n)
