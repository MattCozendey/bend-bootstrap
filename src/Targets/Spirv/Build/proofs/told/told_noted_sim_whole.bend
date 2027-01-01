# sim_whole.bend, for an engine that may refuse. Made by handover/inside/told_alone.py

import Base
import ./told_noted_own_sim_pt.bend as SpQ0Tz
import ./told_own_sim_spec.bend as SsQTz
import ./told_noted_sim_end.bend as Sn9Q0Tz
import ./told_noted_sim_spec.bend as Ss9Q0Tz
import ./told_noted_sim_test.bend as St9Q0Tz
import ../../../../shared/roles/proofs/closed.bend as Cl
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Native/proofs/logged.bend as Lg
import ../noted/proofs_leg_run.bend as Lr0
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/sim_whole.bend as Own9
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Select/proofs/own/sim_heap.bend as ShQ
import ../../../../../Compiler/Select/proofs/sim_end.bend as Sn
import ../../../../../Compiler/Select/proofs/sim_pt.bend as Sp
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../lane_tops.bend as Tp
import ../../../../../Book/impl.bend as Bk
import ../../../../../Compiler/Select/proofs/own/sim_whole.bend as Own9Q
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Select/proofs/sim_val.bend as Sv
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Select/proofs/own/sim_test.bend as StQ
import ./told_noted_sim_atoms.bend as Sa9Q0Tz
import ./told_noted_own_sim_atoms.bend as SaQ0Tz
import ./told_own_sim_heap.bend as ShQTz
import ./told_noted_own_sim_whole.bend as Own9Q0Tz
import ../../../../../Compiler/Select/proofs/own/sim_call.bend as ScQ
import ../../../../../Compiler/Select/proofs/own/sim_op.bend as SoQ
import ../../../../../Compiler/Select/proofs/own/sim_pt.bend as SpQ
import ./told_noted_own_sim_pair.bend as SqQ0Tz
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Select/proofs/sim_atoms.bend as Sa
import ../../../../../Compiler/Select/proofs/own/sim_atoms.bend as SaQ
import ../../../../../Compiler/Select/proofs/sim_op.bend as So
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Select/proofs/rt_fields.bend as Rf
import ./told_noted_own_sim_end.bend as SnQ0Tz
import ./told_noted_sim_op.bend as So9Q0Tz
import ../noted/sim_end.bend as Sn9Q0

def whole.end(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +x: Ss.Fix, +n: Nat, +y: Nt.Exp, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(2n, room)),
  +v: Fl.Val, +wc: Nt.Wd, +i: Ss.Here, +live: SsQTz.Here.live(own9, x, i), +after: SsQ.Here.after(own9, 2n, Sp.Pt.h(pt), i), +w: Nt.Wd,
  g: {Nt.State.exp(SsQ.Here.state(own9, i), Own9.Last(y, Sp.Pt.n(pt)), Nt.Wds.snoc(Sp.Pt.ls(pt), wc)) == Some{w} : Maybe<&2, Nt.Wd>},
  +holds: SsQ.Here.holds(own9, i, Re.Tree.of(v), w), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) ->
  Ss9Q0Tz.Ends(own9, top9, gs, i, x, Sn.Code.steps(x), 1n, n, Sn.Pt.next(pt, d, v), Lg.run(n, Nt.Ins.let{Own9.Last(y, Sp.Pt.n(pt)), Own9.Rest(d, pt)}, Nt.Wds.snoc(Sp.Pt.ls(pt), wc), SsQ.Here.state(own9, i), gs)):
  +p1 = Sp.Pt.local(pt, wc, i)
  +a1 = SpQ0Tz.at.local(own9, top9, x, 2n, room, pt, at, wc, i, live, after)
  +p2 = Sp.Pt.local(p1, w, i)
  +a2 = SpQ0Tz.at.local(own9, top9, x, 0n, room, p1, a1, w, i, live, ShQ.after.refl(own9, i))
  St9Q0Tz.ends.same(own9, top9, gs, i, x, Sn.Code.steps(x), 1n, n, Sn.Pt.next(pt, d, v), Lg.run(n, Nt.Ins.let{Own9.Last(y, Sp.Pt.n(pt)), Own9.Rest(d, pt)}, Nt.Wds.snoc(Sp.Pt.ls(pt), wc), SsQ.Here.state(own9, i), gs),
    Lg.run(n, Own9.Rest(d, pt), Nt.Wds.snoc(Nt.Wds.snoc(Sp.Pt.ls(pt), wc), w), SsQ.Here.state(own9, i), gs), Lr0.run.let(n, Own9.Last(y, Sp.Pt.n(pt)), Own9.Rest(d, pt), Nt.Wds.snoc(Sp.Pt.ls(pt), wc), SsQ.Here.state(own9, i), gs, w, g),
    ih(Sp.Pt.value(p2, Nt.Exp.loc{1n+Sp.Pt.n(pt)}, v), SpQ0Tz.at.value(own9, top9, x, room, p2, a2, Nt.Exp.loc{1n+Sp.Pt.n(pt)}, v, SpQ0Tz.at.last(own9, top9, x, room, p1, a1, w, i, Re.Tree.of(v), holds), good)))

def same.go(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +x: Ss.Fix, +n: Nat, +a: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(2n, room)),
  +u: Fl.Val, tq: @+j: Sv.Ad -> {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q2{}}, Sv.Val.word(u, j), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, +wc: Nt.Wd, +i: Ss.Here, +live: SsQTz.Here.live(own9, x, i), +after: SsQ.Here.after(own9, 2n, Sp.Pt.h(pt), i),
  +l: Sv.Ad, good: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +g: {Nt.State.exp(SsQ.Here.state(own9, i), Sp.Pt.exp(pt, a), Nt.Wds.snoc(Sp.Pt.ls(pt), wc)) == Some{Sv.Val.word(u, l)} : Maybe<&2, Nt.Wd>}, holds: SsQ.Here.holds(own9, i, Re.Tree.of(u), Sv.Val.word(u, l)), ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) ->
  Ss9Q0Tz.Ends(own9, top9, gs, i, x, Sn.Code.steps(x), 1n, n, Sn.Pt.next(pt, d, u), Lg.run(n, Nt.Ins.let{Own9.Last(Sp.Pt.exp(pt, a), Sp.Pt.n(pt)), Own9.Rest(d, pt)}, Nt.Wds.snoc(Sp.Pt.ls(pt), wc), SsQ.Here.state(own9, i), gs)):
  +y = Sp.Pt.exp(pt, a)
  +w = Sv.Val.word(u, l)
  whole.end(own9, top9, gs, x, n, y, d, room, pt, at, u, wc, i, live, after, w,
        Own9Q.if.run(own9, False{}, i, Nt.Test.pair{Bk.Quan.Q2{}}, y, Sl.Exp.any(), Sp.Pt.loc(pt), y, Nt.Wds.snoc(Sp.Pt.ls(pt), wc), w, Own9Q.test.q2(own9, i, y, Nt.Wds.snoc(Sp.Pt.ls(pt), wc), w, False{}, g, tq(l)), g), holds, good, ih)

def same.end(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +x: Ss.Fix, +n: Nat, +a: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(2n, room)),
  +u: Fl.Val, tq: @+j: Sv.Ad -> {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q2{}}, Sv.Val.word(u, j), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, +wc: Nt.Wd, +i: Ss.Here, +live: SsQTz.Here.live(own9, x, i), +after: SsQ.Here.after(own9, 2n, Sp.Pt.h(pt), i),
  given: Hp.Ex(Sv.Ad, l => StQ.Given(own9, Sp.Pt.local(pt, wc, i), a, u, l)), ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) ->
  Ss9Q0Tz.Ends(own9, top9, gs, i, x, Sn.Code.steps(x), 1n, n, Sn.Pt.next(pt, d, u), Lg.run(n, Nt.Ins.let{Own9.Last(Sp.Pt.exp(pt, a), Sp.Pt.n(pt)), Own9.Rest(d, pt)}, Nt.Wds.snoc(Sp.Pt.ls(pt), wc), SsQ.Here.state(own9, i), gs)):
  match given:
    case Tuple{+l, Tuple{good, Tuple{g, holds}}}:
      same.go(own9, top9, gs, x, n, a, d, room, pt, at, u, tq, wc, i, live, after, l, good, g, holds, ih)

def same.cell(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +u: Fl.Val, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +a: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(2n, room)),
  +fits: Ss.T(Fl.Atom.fits(a)), +eu: {Sp.Pt.val(pt, a) == Some{u} : Maybe<&2, Fl.Val>}, +l: Sv.Ad, +g: {SpQ.Pt.eval(own9, pt, a) == Some{Sv.Val.word(u, l)} : Maybe<&2, Nt.Wd>}, +holds: SsQ.Here.holds(own9, Sp.Pt.h(pt), Re.Tree.of(u), Sv.Val.word(u, l)),
  tq: @+j: Sv.Ad -> {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q2{}}, Sv.Val.word(u, j), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>},
  tq2: @+j: Sv.Ad -> {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q2{}}, Sv.Val.word(u, j), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) ->
  Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, u, Sl.Whole.ins(Sp.Pt.exp(pt, a), Sp.Pt.n(pt), Own9.Rest(d, pt))):
  +y = Sp.Pt.exp(pt, a)
  +w = Sv.Val.word(u, l)
  +zs = Re.Pair.trees(Re.Tree.of(u), Re.Tree.of(u))
  +t = tq(l)
  +f0 = Own9Q.if.run(own9, False{}, Sp.Pt.h(pt), Nt.Test.pair{Bk.Quan.Q2{}}, y, Sl.Exp.any(), Nt.Exp.load{y, 0n}, y, Sp.Pt.ls(pt), w, Own9Q.test.q2(own9, Sp.Pt.h(pt), y, Sp.Pt.ls(pt), w, False{}, g, t), g)
  +f1 = Own9Q.if.run(own9, False{}, Sp.Pt.h(pt), Nt.Test.pair{Bk.Quan.Q2{}}, y, Sl.Exp.any(), Nt.Exp.load{y, 1n}, y, Sp.Pt.ls(pt), w, Own9Q.test.q2(own9, Sp.Pt.h(pt), y, Sp.Pt.ls(pt), w, False{}, g, t), g)
  Sa9Q0Tz.cell.use(own9, top9, gs, x, fine, Sn.Code.steps(x), 1n, n, Sn.Pt.next(pt, d, u), Nt.Cell.pair{Bk.Quan.Q1{}}, [Own9.Field(y, 0n), Own9.Field(y, 1n)], Nt.Ins.let{Own9.Last(y, Sp.Pt.n(pt)), Own9.Rest(d, pt)}, Sp.Pt.ls(pt), Sp.Pt.h(pt), SaQ0Tz.at.live(own9, top9, x, Nat.add(2n, room), pt, at), gs, [w, w], zs,
    ScQ.exps.con(own9, Sp.Pt.h(pt), Own9.Field(y, 0n), [Own9.Field(y, 1n)], Sp.Pt.ls(pt), w, [w], f0, ScQ.exps.one(own9, Sp.Pt.h(pt), Own9.Field(y, 1n), Sp.Pt.ls(pt), w, f1)),
    ShQTz.cell(own9, x, fine, Sp.Pt.h(pt), SaQ0Tz.at.live(own9, top9, x, Nat.add(2n, room), pt, at), Nt.Cell.pair{Bk.Quan.Q1{}}, [w, w], zs, SoQ.all.two(own9, Sp.Pt.h(pt), Re.Tree.of(u), Re.Tree.of(u), w, w, holds, holds), Unit{}, {==}, SaQ0Tz.at.room(own9, top9, x, 2n, room, pt, at, {==})),
    +wc => +i => +live => +after => _ => same.end(own9, top9, gs, x, n, a, d, room, pt, at, u, tq2, wc, i, live, after, Own9Q0Tz.given.next(own9, top9, x, fine, a, room, pt, at, fits, u, eu, wc, i, live, after), ih))

def whole.same(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +u: Fl.Val, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +a: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(2n, room)),
  +fits: Ss.T(Fl.Atom.fits(a)), +eu: {Sp.Pt.val(pt, a) == Some{u} : Maybe<&2, Fl.Val>}, +l: Sv.Ad, given: StQ.Given(own9, pt, a, u, l),
  tq: @+j: Sv.Ad -> {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q2{}}, Sv.Val.word(u, j), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>},
  tq2: @+j: Sv.Ad -> {Nt.Test.run(Nt.Test.pair{Bk.Quan.Q2{}}, Sv.Val.word(u, j), Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) ->
  Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, u, Sl.Whole.ins(Sp.Pt.exp(pt, a), Sp.Pt.n(pt), Own9.Rest(d, pt))):
  match given:
    case Tuple{_, Tuple{g, holds}}:
      same.cell(own9, top9, gs, u, x, fine, n, a, d, room, pt, at, fits, eu, l, g, holds, tq, tq2, ih)

def two.end(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +u1: Fl.Val, +u2: Fl.Val, +x: Ss.Fix, +n: Nat, +a: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(2n, room)),
  +wc: Nt.Wd, +i: Ss.Here, +live: SsQTz.Here.live(own9, x, i), +after: SsQ.Here.after(own9, 2n, Sp.Pt.h(pt), i), +hc: SsQ.Here.holds(own9, i, Re.Tree.of(Fl.Val.tup{Bk.Quan.Q1{}, u1, u2}), wc), +good: Ss.T(Re.Val.is_good(Fl.Val.tup{Bk.Quan.Q1{}, u1, u2}, Re.Place.value{})),
  given: Hp.Ex(Sv.Ad, l => StQ.Given(own9, Sp.Pt.local(pt, wc, i), a, Fl.Val.tup{Bk.Quan.Q2{}, u1, u2}, l)), ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) ->
  Ss9Q0Tz.Ends(own9, top9, gs, i, x, Sn.Code.steps(x), 1n, n, Sn.Pt.next(pt, d, Fl.Val.tup{Bk.Quan.Q1{}, u1, u2}), Lg.run(n, Nt.Ins.let{Own9.Last(Sp.Pt.exp(pt, a), Sp.Pt.n(pt)), Own9.Rest(d, pt)}, Nt.Wds.snoc(Sp.Pt.ls(pt), wc), SsQ.Here.state(own9, i), gs)):
  match given:
    case Tuple{+l, Tuple{_, Tuple{g, _}}}:
      whole.end(own9, top9, gs, x, n, Sp.Pt.exp(pt, a), d, room, pt, at, Fl.Val.tup{Bk.Quan.Q1{}, u1, u2}, wc, i, live, after, wc,
        Own9Q.if.run(own9, True{}, i, Nt.Test.pair{Bk.Quan.Q2{}}, Sp.Pt.exp(pt, a), Sl.Exp.any(), Sp.Pt.loc(pt), Sp.Pt.exp(pt, a), Nt.Wds.snoc(Sp.Pt.ls(pt), wc), wc,
          Own9Q.test.q2(own9, i, Sp.Pt.exp(pt, a), Nt.Wds.snoc(Sp.Pt.ls(pt), wc), Sv.Val.word(Fl.Val.tup{Bk.Quan.Q2{}, u1, u2}, l), True{}, g, {==}), SqQ0Tz.get.new(own9, top9, x, Nat.add(2n, room), pt, at, wc, i)), hc, good, ih)

def two.made(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +u1: Fl.Val, +u2: Fl.Val, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +a: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(2n, room)),
  +fits: Ss.T(Fl.Atom.fits(a)), +eu: {Sp.Pt.val(pt, a) == Some{Fl.Val.tup{Bk.Quan.Q2{}, u1, u2}} : Maybe<&2, Fl.Val>}, +l: Sv.Ad, +good: Ss.T(Re.Val.is_good(Fl.Val.tup{Bk.Quan.Q2{}, u1, u2}, Re.Place.value{})),
  +g: {SpQ.Pt.eval(own9, pt, a) == Some{Sv.Val.word(Fl.Val.tup{Bk.Quan.Q2{}, u1, u2}, l)} : Maybe<&2, Nt.Wd>},
  +w1: Nt.Wd, +w2: Nt.Wd, e1: {Nt.State.exp(SpQ.Pt.state(own9, pt), Nt.Exp.load{Sp.Pt.exp(pt, a), 0n}, Sp.Pt.ls(pt)) == Some{w1} : Maybe<&2, Nt.Wd>}, e2: {Nt.State.exp(SpQ.Pt.state(own9, pt), Nt.Exp.load{Sp.Pt.exp(pt, a), 1n}, Sp.Pt.ls(pt)) == Some{w2} : Maybe<&2, Nt.Wd>},
  +h1: SsQ.Here.holds(own9, Sp.Pt.h(pt), Re.Tree.of(u1), w1), +h2: SsQ.Here.holds(own9, Sp.Pt.h(pt), Re.Tree.of(u2), w2), ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) ->
  Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, Fl.Val.tup{Bk.Quan.Q1{}, u1, u2}, Sl.Whole.ins(Sp.Pt.exp(pt, a), Sp.Pt.n(pt), Own9.Rest(d, pt))):
  +y = Sp.Pt.exp(pt, a)
  +w = Sv.Val.word(Fl.Val.tup{Bk.Quan.Q2{}, u1, u2}, l)
  +zs = Re.Pair.trees(Re.Tree.of(u1), Re.Tree.of(u2))
  +t = Own9Q.test.q2(own9, Sp.Pt.h(pt), y, Sp.Pt.ls(pt), w, True{}, g, {==})
  +f0 = Own9Q.if.run(own9, True{}, Sp.Pt.h(pt), Nt.Test.pair{Bk.Quan.Q2{}}, y, Sl.Exp.any(), Nt.Exp.load{y, 0n}, y, Sp.Pt.ls(pt), w1, t, e1)
  +f1 = Own9Q.if.run(own9, True{}, Sp.Pt.h(pt), Nt.Test.pair{Bk.Quan.Q2{}}, y, Sl.Exp.any(), Nt.Exp.load{y, 1n}, y, Sp.Pt.ls(pt), w2, t, e2)
  +T1 = Fl.Val.is_term(u1)
  +T2 = Fl.Val.is_term(u2)
  +G1 = Re.Val.is_good(u1, Re.Place.value{})
  +G2 = Re.Val.is_good(u2, Re.Place.value{})
  +g3 = K.and.l(T1 && T2 && G1, G2, good)
  +g2 = K.and.l(T1 && T2, G1, g3)
  +tree = So.cell.eq(Nt.Cell.pair{Bk.Quan.Q1{}}, Nt.Cell.is_data(Nt.Cell.pair{Bk.Quan.Q1{}}, [w1, w2]), Fl.Val.is_data(Fl.Val.tup{Bk.Quan.Q1{}, u1, u2}), zs,
    Sa.pair.data(Bk.Quan.Q1{}, u1, u2, w1, w2, SaQ.word.is_data(own9, u1, w1, Sp.Pt.h(pt), K.and.l(T1, T2, g2), K.and.r(T1 && T2, G1, g3), h1), SaQ.word.is_data(own9, u2, w2, Sp.Pt.h(pt), K.and.r(T1, T2, g2), K.and.r(T1 && T2 && G1, G2, good), h2)))
  Sa9Q0Tz.cell.use(own9, top9, gs, x, fine, Sn.Code.steps(x), 1n, n, Sn.Pt.next(pt, d, Fl.Val.tup{Bk.Quan.Q1{}, u1, u2}), Nt.Cell.pair{Bk.Quan.Q1{}}, [Own9.Field(y, 0n), Own9.Field(y, 1n)], Nt.Ins.let{Own9.Last(y, Sp.Pt.n(pt)), Own9.Rest(d, pt)}, Sp.Pt.ls(pt), Sp.Pt.h(pt), SaQ0Tz.at.live(own9, top9, x, Nat.add(2n, room), pt, at), gs, [w1, w2], zs,
    ScQ.exps.con(own9, Sp.Pt.h(pt), Own9.Field(y, 0n), [Own9.Field(y, 1n)], Sp.Pt.ls(pt), w1, [w2], f0, ScQ.exps.one(own9, Sp.Pt.h(pt), Own9.Field(y, 1n), Sp.Pt.ls(pt), w2, f1)),
    ShQTz.cell(own9, x, fine, Sp.Pt.h(pt), SaQ0Tz.at.live(own9, top9, x, Nat.add(2n, room), pt, at), Nt.Cell.pair{Bk.Quan.Q1{}}, [w1, w2], zs, SoQ.all.two(own9, Sp.Pt.h(pt), Re.Tree.of(u1), Re.Tree.of(u2), w1, w2, h1, h2), Unit{}, {==}, SaQ0Tz.at.room(own9, top9, x, 2n, room, pt, at, {==})),
    +wc => +i => +live => +after => hc => two.end(own9, top9, gs, u1, u2, x, n, a, d, room, pt, at, wc, i, live, after, (%tree : SsQ.Here.holds(own9, i, _, wc); hc), good,
      Own9Q0Tz.given.next(own9, top9, x, fine, a, room, pt, at, fits, Fl.Val.tup{Bk.Quan.Q2{}, u1, u2}, eu, wc, i, live, after), ih))

def two.loads(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +u1: Fl.Val, +u2: Fl.Val, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +a: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(2n, room)),
  +fits: Ss.T(Fl.Atom.fits(a)), +eu: {Sp.Pt.val(pt, a) == Some{Fl.Val.tup{Bk.Quan.Q2{}, u1, u2}} : Maybe<&2, Fl.Val>}, +l: Sv.Ad, +good: Ss.T(Re.Val.is_good(Fl.Val.tup{Bk.Quan.Q2{}, u1, u2}, Re.Place.value{})),
  +g: {SpQ.Pt.eval(own9, pt, a) == Some{Sv.Val.word(Fl.Val.tup{Bk.Quan.Q2{}, u1, u2}, l)} : Maybe<&2, Nt.Wd>},
  r1: Hp.Ex(Nt.Wd, w => Gc.And({Nt.State.exp(SpQ.Pt.state(own9, pt), Nt.Exp.load{Sp.Pt.exp(pt, a), 0n}, Sp.Pt.ls(pt)) == Some{w} : Maybe<&2, Nt.Wd>}, SsQ.Here.holds(own9, Sp.Pt.h(pt), Re.Tree.of(u1), w))),
  r2: Hp.Ex(Nt.Wd, w => Gc.And({Nt.State.exp(SpQ.Pt.state(own9, pt), Nt.Exp.load{Sp.Pt.exp(pt, a), 1n}, Sp.Pt.ls(pt)) == Some{w} : Maybe<&2, Nt.Wd>}, SsQ.Here.holds(own9, Sp.Pt.h(pt), Re.Tree.of(u2), w))), ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) ->
  Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, Fl.Val.tup{Bk.Quan.Q1{}, u1, u2}, Sl.Whole.ins(Sp.Pt.exp(pt, a), Sp.Pt.n(pt), Own9.Rest(d, pt))):
  match r1 r2:
    case Tuple{+w1, Tuple{e1, h1}} Tuple{+w2, Tuple{e2, h2}}:
      two.made(own9, top9, gs, u1, u2, x, fine, n, a, d, room, pt, at, fits, eu, l, good, g, w1, w2, e1, e2, h1, h2, ih)

def two.cell(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +u1: Fl.Val, +u2: Fl.Val, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +a: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(2n, room)),
  +fits: Ss.T(Fl.Atom.fits(a)), +eu: {Sp.Pt.val(pt, a) == Some{Fl.Val.tup{Bk.Quan.Q2{}, u1, u2}} : Maybe<&2, Fl.Val>}, +l: Sv.Ad, +good: Ss.T(Re.Val.is_good(Fl.Val.tup{Bk.Quan.Q2{}, u1, u2}, Re.Place.value{})),
  +g: {SpQ.Pt.eval(own9, pt, a) == Some{Sv.Val.word(Fl.Val.tup{Bk.Quan.Q2{}, u1, u2}, l)} : Maybe<&2, Nt.Wd>},
  +holds: SsQ.Here.holds(own9, Sp.Pt.h(pt), Re.Tree.of(Fl.Val.tup{Bk.Quan.Q2{}, u1, u2}), Sv.Val.word(Fl.Val.tup{Bk.Quan.Q2{}, u1, u2}, l)), ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) ->
  Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, Fl.Val.tup{Bk.Quan.Q1{}, u1, u2}, Sl.Whole.ins(Sp.Pt.exp(pt, a), Sp.Pt.n(pt), Own9.Rest(d, pt))):
  +w = Sv.Val.word(Fl.Val.tup{Bk.Quan.Q2{}, u1, u2}, l)
  +zs = Re.Pair.trees(Re.Tree.of(u1), Re.Tree.of(u2))
  +q = Fl.Val.is_data(Fl.Val.tup{Bk.Quan.Q2{}, u1, u2})
  +live = SaQ0Tz.at.live(own9, top9, x, Nat.add(2n, room), pt, at)
  two.loads(own9, top9, gs, u1, u2, x, fine, n, a, d, room, pt, at, fits, eu, l, good, g,
    ShQTz.load(own9, x, fine, Sp.Pt.h(pt), live, Nt.Cell.pair{Bk.Quan.Q2{}}, {==}, q, zs, w, holds, 0n, Re.Tree.of(u1), {==}, Sp.tree.value(u1), Sp.Pt.exp(pt, a), Sp.Pt.ls(pt), g),
    ShQTz.load(own9, x, fine, Sp.Pt.h(pt), live, Nt.Cell.pair{Bk.Quan.Q2{}}, {==}, q, zs, w, holds, 1n, Re.Tree.of(u2), {==}, Sp.tree.value(u2), Sp.Pt.exp(pt, a), Sp.Pt.ls(pt), g), ih)

def whole.two(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +u1: Fl.Val, +u2: Fl.Val, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +a: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(2n, room)),
  +fits: Ss.T(Fl.Atom.fits(a)), +eu: {Sp.Pt.val(pt, a) == Some{Fl.Val.tup{Bk.Quan.Q2{}, u1, u2}} : Maybe<&2, Fl.Val>}, +l: Sv.Ad, given: StQ.Given(own9, pt, a, Fl.Val.tup{Bk.Quan.Q2{}, u1, u2}, l), ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) ->
  Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, Fl.Val.tup{Bk.Quan.Q1{}, u1, u2}, Sl.Whole.ins(Sp.Pt.exp(pt, a), Sp.Pt.n(pt), Own9.Rest(d, pt))):
  match given:
    case Tuple{good, Tuple{g, holds}}:
      two.cell(own9, top9, gs, u1, u2, x, fine, n, a, d, room, pt, at, fits, eu, l, good, g, holds, ih)

def Goal(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +x: Ss.Fix, +n: Nat, +a: Fl.Atom, +d: Fl.Code, +pt: Sp.Pt, +v: Fl.Val) -> Data:
  Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, v, Sl.Whole.ins(Sp.Pt.exp(pt, a), Sp.Pt.n(pt), Own9.Rest(d, pt)))

def whole.go(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), u: Fl.Val, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +a: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(2n, room)),
  +fits: Ss.T(Fl.Atom.fits(a)), eu: {Sp.Pt.val(pt, a) == Some{u} : Maybe<&2, Fl.Val>}, +term: Ss.T(Fl.Val.is_term(u)),
  given: Hp.Ex(Sv.Ad, l => StQ.Given(own9, pt, a, u, l)), ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) -> Goal(own9, top9, gs, x, n, a, d, pt, Fl.Val.whole(u)):
  match u given:
    case Fl.Val.tup{Bk.Quan.Q2{}, +u1, +u2} Tuple{+l, g}:
      whole.two(own9, top9, gs, u1, u2, x, fine, n, a, d, room, pt, at, fits, eu, l, g, ih)
    case Fl.Val.tup{Bk.Quan.Q1{}, +u1, +u2} Tuple{+l, g}:
      whole.same(own9, top9, gs, Fl.Val.tup{Bk.Quan.Q1{}, u1, u2}, x, fine, n, a, d, room, pt, at, fits, eu, l, g, +j => {==}, +j => {==}, ih)
    case Fl.Val.tup{Bk.Quan.Q0{}, +u1, +u2} Tuple{+l, g}:
      whole.same(own9, top9, gs, Fl.Val.tup{Bk.Quan.Q0{}, u1, u2}, x, fine, n, a, d, room, pt, at, fits, eu, l, g, +j => {==}, +j => {==}, ih)
    case Fl.Val.lab{+k0} Tuple{+l, g}:
      whole.same(own9, top9, gs, Fl.Val.lab{k0}, x, fine, n, a, d, room, pt, at, fits, eu, l, g, +j => Rf.quan.no(Fl.Val.lab{k0}, Bk.Quan.Q2{}, j, term, {==}), +j => Rf.quan.no(Fl.Val.lab{k0}, Bk.Quan.Q2{}, j, term, {==}), ih)
    case Fl.Val.rfl{} Tuple{+l, g}:
      whole.same(own9, top9, gs, Fl.Val.rfl{}, x, fine, n, a, d, room, pt, at, fits, eu, l, g, +j => Rf.quan.no(Fl.Val.rfl{}, Bk.Quan.Q2{}, j, term, {==}), +j => Rf.quan.no(Fl.Val.rfl{}, Bk.Quan.Q2{}, j, term, {==}), ih)
    case Fl.Val.opq{} Tuple{+l, g}:
      whole.same(own9, top9, gs, Fl.Val.opq{}, x, fine, n, a, d, room, pt, at, fits, eu, l, g, +j => Rf.quan.no(Fl.Val.opq{}, Bk.Quan.Q2{}, j, term, {==}), +j => Rf.quan.no(Fl.Val.opq{}, Bk.Quan.Q2{}, j, term, {==}), ih)
    case Fl.Val.ctor{+k0, +vs} Tuple{+l, g}:
      whole.same(own9, top9, gs, Fl.Val.ctor{k0, vs}, x, fine, n, a, d, room, pt, at, fits, eu, l, g, +j => Rf.quan.no(Fl.Val.ctor{k0, vs}, Bk.Quan.Q2{}, j, term, {==}), +j => Rf.quan.no(Fl.Val.ctor{k0, vs}, Bk.Quan.Q2{}, j, term, {==}), ih)
    case Fl.Val.nat{+n0} Tuple{+l, g}:
      whole.same(own9, top9, gs, Fl.Val.nat{n0}, x, fine, n, a, d, room, pt, at, fits, eu, l, g, +j => Rf.quan.no(Fl.Val.nat{n0}, Bk.Quan.Q2{}, j, term, {==}), +j => Rf.quan.no(Fl.Val.nat{n0}, Bk.Quan.Q2{}, j, term, {==}), ih)
    case Fl.Val.u32{+x0} Tuple{+l, g}:
      whole.same(own9, top9, gs, Fl.Val.u32{x0}, x, fine, n, a, d, room, pt, at, fits, eu, l, g, +j => Rf.quan.no(Fl.Val.u32{x0}, Bk.Quan.Q2{}, j, term, {==}), +j => Rf.quan.no(Fl.Val.u32{x0}, Bk.Quan.Q2{}, j, term, {==}), ih)
    case Fl.Val.word{+n0, +w0} Tuple{+l, g}:
      whole.same(own9, top9, gs, Fl.Val.word{n0, w0}, x, fine, n, a, d, room, pt, at, fits, eu, l, g, +j => Rf.quan.no(Fl.Val.word{n0, w0}, Bk.Quan.Q2{}, j, term, {==}), +j => Rf.quan.no(Fl.Val.word{n0, w0}, Bk.Quan.Q2{}, j, term, {==}), ih)
    case Fl.Val.odd{+k0} Tuple{+l, g}:
      whole.same(own9, top9, gs, Fl.Val.odd{k0}, x, fine, n, a, d, room, pt, at, fits, eu, l, g, +j => Rf.quan.no(Fl.Val.odd{k0}, Bk.Quan.Q2{}, j, term, {==}), +j => Rf.quan.no(Fl.Val.odd{k0}, Bk.Quan.Q2{}, j, term, {==}), ih)
    case Fl.Val.fun{+f0, +vs} Tuple{+l, g}:
      whole.same(own9, top9, gs, Fl.Val.fun{f0, vs}, x, fine, n, a, d, room, pt, at, fits, eu, l, g, +j => Rf.quan.no(Fl.Val.fun{f0, vs}, Bk.Quan.Q2{}, j, term, {==}), +j => Rf.quan.no(Fl.Val.fun{f0, vs}, Bk.Quan.Q2{}, j, term, {==}), ih)
    case Fl.Val.exp{+f0, +vs} Tuple{+l, g}:
      whole.same(own9, top9, gs, Fl.Val.exp{f0, vs}, x, fine, n, a, d, room, pt, at, fits, eu, l, g, +j => Rf.quan.no(Fl.Val.exp{f0, vs}, Bk.Quan.Q2{}, j, term, {==}), +j => Rf.quan.no(Fl.Val.exp{f0, vs}, Bk.Quan.Q2{}, j, term, {==}), ih)
    case Fl.Val.nil{} Tuple{+l, g}:
      whole.same(own9, top9, gs, Fl.Val.nil{}, x, fine, n, a, d, room, pt, at, fits, eu, l, g, +j => Rf.quan.no(Fl.Val.nil{}, Bk.Quan.Q2{}, j, term, {==}), +j => Rf.quan.no(Fl.Val.nil{}, Bk.Quan.Q2{}, j, term, {==}), ih)
    case Fl.Val.con{+x0, +z0} Tuple{+l, g}:
      whole.same(own9, top9, gs, Fl.Val.con{x0, z0}, x, fine, n, a, d, room, pt, at, fits, eu, l, g, +j => Rf.quan.no(Fl.Val.con{x0, z0}, Bk.Quan.Q2{}, j, term, {==}), +j => Rf.quan.no(Fl.Val.con{x0, z0}, Bk.Quan.Q2{}, j, term, {==}), ih)

def whole.op(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +a: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(2n, room)),
  +fits: Ss.T(Fl.Atom.fits(a)), +v: Fl.Val, i: So.Mapped(Sp.Pt.val(pt, a), u => Fl.Val.whole(u), v), terms: Ss.T(Fl.Op.is_fine(Fl.Op.whole{a}, Sp.Pt.e(pt))), ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) ->
  Goal(own9, top9, gs, x, n, a, d, pt, v):
  match i:
    case Tuple{+u, Tuple{+eu, ew}}:
      %ew : Goal(own9, top9, gs, x, n, a, d, pt, _)
      whole.go(own9, top9, gs, u, x, fine, n, a, d, room, pt, at, fits, eu, So.term.of(Sp.Pt.val(pt, a), u, eu, terms),
        StQ.given.word(own9, pt, a, u, SnQ0Tz.atom.word(own9, top9, a, pt, x, fine, Nat.add(2n, room), at, fits, u, eu)), ih)

def sim.whole(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +a: Fl.Atom, +d: Fl.Code, +room: Nat, +p: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, p, Nat.add(2n, room)), +fits: Ss.T(Fl.Op.fits(Fl.Op.whole{a})), ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) -> Sn9Q0Tz.Sim(own9, top9, gs, x, n, Fl.Code.op{Fl.Op.whole{a}, d}, p):
  +s = {Fl.State{Fl.Code.op{Fl.Op.whole{a}, d}, Sp.Pt.e(p), Sp.Pt.fs(p)} : Fl.State}
  St9Q0Tz.ends.with(own9, top9, gs, Sp.Pt.h(p), x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Sl.Code.gen(d, Sl.Env.snoc(Sp.Pt.env(p), Nt.Exp.loc{1n+Sp.Pt.n(p)}), Sp.Pt.k(p), 2n+Sp.Pt.n(p)), 2n, i => Sl.Whole.ins(Sp.Pt.exp(p, a), Sp.Pt.n(p), i), Sp.Pt.ls(p), SpQ.Pt.state(own9, p), gs,
    So9Q0Tz.with.op(own9, top9, gs, Sp.Pt.h(p), x, Sn.Code.steps(x), 1n, n, s, {==}, Fl.Op.run(Fl.Op.whole{a}, Sp.Pt.e(p)), Fl.Op.is_fine(Fl.Op.whole{a}, Sp.Pt.e(p)), v => Sn.Pt.next(p, d, v), Sn9Q0.Pt.run(own9, gs, x, p, n, Sl.Whole.ins(Sp.Pt.exp(p, a), Sp.Pt.n(p), Own9.Rest(d, p))),
      So.has.step(Fl.Op.run(Fl.Op.whole{a}, Sp.Pt.e(p)), Fl.Op.is_fine(Fl.Op.whole{a}, Sp.Pt.e(p)), Ss.Fix.bs(x), s, v => Sn.Pt.next(p, d, v), {==}, {==}),
      +v => +ev => +terms => whole.op(own9, top9, gs, x, fine, n, a, d, room, p, at, fits, v, So.mapped(Sp.Pt.val(p, a), u => Fl.Val.whole(u), v, ev), terms, ih)))
