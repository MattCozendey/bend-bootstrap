# sim_pair.bend, for an engine that may refuse. Made by handover/inside/told_alone.py

import Base
import ./told_noted_own_sim_pt.bend as SpQ0Tz
import ./told_own_sim_spec.bend as SsQTz
import ./told_noted_sim_end.bend as Sn9Q0Tz
import ./told_noted_sim_spec.bend as Ss9Q0Tz
import ../../../../shared/roles/proofs/closed.bend as Cl
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Native/proofs/logged.bend as Lg
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/sim_pair.bend as Own9
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Select/proofs/own/sim_env.bend as SeQ
import ../../../../../Compiler/Select/proofs/own/sim_heap.bend as ShQ
import ../../../../../Compiler/Select/proofs/sim_end.bend as Sn
import ../../../../../Compiler/Select/proofs/sim_pt.bend as Sp
import ../../../../../Compiler/Select/proofs/own/sim_pt.bend as SpQ
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../lane_tops.bend as Tp
import ./told_noted_sim_call.bend as Sc9Q0Tz
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../lane/since.bend as NwQ
import ../../../../../Compiler/Select/proofs/own/sim_call.bend as ScQ
import ../../../../../Compiler/Select/impl.bend as Sl
import ../lane/sim_spec.bend as Ss9Q
import ../../../../../Compiler/Select/proofs/sim_val.bend as Sv
import ./told_lane_sim_spec.bend as Ss9QTz
import ../../../../shared/roles/proofs/any/fine.bend as Hv
import ../../../../../Compiler/Select/proofs/sim_heap.bend as Sh
import ../../../../../Compiler/Select/proofs/own/sim_test.bend as StQ
import ./told_noted_own_sim_pair.bend as Own9Q0Tz
import ../noted/sim_end.bend as Sn9Q0
import ./told_noted_own_sim_atoms.bend as SaQ0Tz
import ../../../../../Compiler/Flow/proofs/view.bend as Fv
import ../../../../../Shared/proofs/kit.bend as K
import ./told_noted_sim_test.bend as St9Q0Tz
import ../../../../../Book/impl.bend as Bk
import ../../../../../Compiler/Select/proofs/sim_good.bend as Sg
import ./told_lane_since.bend as NwQTz
import ../../../../../Compiler/Select/proofs/own/sim_pair.bend as Own9Q
import ../../../../../Compiler/Select/proofs/sim_run.bend as Sr
import ../../../../../Compiler/Code/impl.bend as Cd
import ../noted/leg_test.bend as LtQ0
import ../noted/proofs_leg_run.bend as Lr0
import ./told_noted_sim_atoms.bend as Sa9Q0Tz
import ../../../../../Compiler/Select/proofs/own/sim_val.bend as SvQ

def open.last(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +x: Ss.Fix, +p: Nat, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, room), +u: Fl.Val, +v: Fl.Val, +w: Nt.Wd, +y: Nt.Wd, +hu: SsQ.Here.holds(own9, Sp.Pt.h(pt), Re.Tree.of(u), w), +hv: SsQ.Here.holds(own9, Sp.Pt.h(pt), Re.Tree.of(v), y),
  live: SsQTz.Here.live(own9, x, Sp.Pt.h(pt)), gu: Ss.T(Re.Val.is_good(u, Re.Place.value{})), gv: Ss.T(Re.Val.is_good(v, Re.Place.value{})), ih: Sn9Q0Tz.Continue(own9, top9, gs, x, 1n+p, d, room)) ->
  Ss9Q0Tz.Ends(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, 1n+p, Fl.Step.next{Fl.State{d, Fl.Val.snoc(Fl.Val.snoc(Sp.Pt.e(pt), u), v), Sp.Pt.fs(pt)}}, Lg.run(1n+p, Own9.Open.code(pt, d), Nt.Wds.snoc(Nt.Wds.snoc(Sp.Pt.ls(pt), w), y), SpQ.Pt.state(own9, pt), gs)):
  +lv = {live : SsQTz.Here.live(own9, x, Sp.Pt.h(pt))}
  +p1 = Sp.Pt.local(pt, w, Sp.Pt.h(pt))
  +a1 = SpQ0Tz.at.local(own9, top9, x, 0n, room, pt, at, w, Sp.Pt.h(pt), lv, ShQ.after.refl(own9, Sp.Pt.h(pt)))
  +p2 = Sp.Pt.local(p1, y, Sp.Pt.h(pt))
  +a2 = SpQ0Tz.at.local(own9, top9, x, 0n, room, p1, a1, y, Sp.Pt.h(pt), lv, ShQ.after.refl(own9, Sp.Pt.h(pt)))
  +a3 = SpQ0Tz.at.value(own9, top9, x, room, p2, a2, Sp.Pt.loc(pt), u, SeQ.exp.next(own9, Sp.Pt.loc(pt), Re.Tree.of(u), Nt.Wds.snoc(Sp.Pt.ls(pt), w), Sp.Pt.h(pt), Sp.Pt.h(pt), 0n, ShQ.after.refl(own9, Sp.Pt.h(pt)), y, SpQ0Tz.at.last(own9, top9, x, room, pt, at, w, Sp.Pt.h(pt), Re.Tree.of(u), hu)), gu)
  ih(Sp.Pt.value(Sp.Pt.value(p2, Sp.Pt.loc(pt), u), Nt.Exp.loc{1n+Sp.Pt.n(pt)}, v),
    SpQ0Tz.at.value(own9, top9, x, room, Sp.Pt.value(p2, Sp.Pt.loc(pt), u), a3, Nt.Exp.loc{1n+Sp.Pt.n(pt)}, v, SpQ0Tz.at.last(own9, top9, x, room, p1, a1, y, Sp.Pt.h(pt), Re.Tree.of(v), hv), gv))

def open.tail(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +x: Ss.Fix, +p: Nat, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, room), +u: Fl.Val, +v: Fl.Val, +a: Sv.Ad, +w: Nt.Wd,
  +g: {Nt.State.exp(SpQ.Pt.state(own9, pt), Sp.Pt.exp(pt, b), Nt.Wds.snoc(Sp.Pt.ls(pt), w)) == Some{Sv.Val.word(Fl.Val.con{u, v}, a)} : Maybe<&2, Nt.Wd>},
  +hu: SsQ.Here.holds(own9, Sp.Pt.h(pt), Re.Tree.of(u), w), +live: SsQTz.Here.live(own9, x, Sp.Pt.h(pt)), gu: Ss.T(Re.Val.is_good(u, Re.Place.value{})), gv: Ss.T(Re.Val.is_good(v, Re.Place.value{})),
  r: Hp.Ex(Nt.Wd, y => Gc.And({Ss9Q.Helper.run(own9, gs, x, p, Sl.Rt.tail(), [Sv.Val.word(Fl.Val.con{u, v}, a)], Sp.Pt.h(pt)) == Nt.Res.ret{y, SpQ.Pt.state(own9, pt)} : Nt.Res}, SsQ.Here.holds(own9, Sp.Pt.h(pt), Re.Tree.of(v), y))), ih: Sn9Q0Tz.Continue(own9, top9, gs, x, 1n+p, d, room)) ->
  Ss9Q0Tz.Ends(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, 1n+p, Fl.Step.next{Fl.State{d, Fl.Val.snoc(Fl.Val.snoc(Sp.Pt.e(pt), u), v), Sp.Pt.fs(pt)}}, Lg.run(1n+p, Nt.Ins.call{Sl.Rt.tail(), [Sp.Pt.exp(pt, b)], Own9.Open.code(pt, d)}, Nt.Wds.snoc(Sp.Pt.ls(pt), w), SpQ.Pt.state(own9, pt), gs)):
  match r:
    case Tuple{+y, Tuple{+e2, +hv}}:
      Sc9Q0Tz.call.ret(own9, top9, gs, x, Sn.Code.steps(x), 1n, p, Fl.Step.next{Fl.State{d, Fl.Val.snoc(Fl.Val.snoc(Sp.Pt.e(pt), u), v), Sp.Pt.fs(pt)}}, Sl.Rt.tail(), [Sp.Pt.exp(pt, b)], Own9.Open.code(pt, d), Nt.Wds.snoc(Sp.Pt.ls(pt), w), Sp.Pt.h(pt), gs, [Sv.Val.word(Fl.Val.con{u, v}, a)], y, Sp.Pt.h(pt),
        ScQ.exps.one(own9, Sp.Pt.h(pt), Sp.Pt.exp(pt, b), Nt.Wds.snoc(Sp.Pt.ls(pt), w), Sv.Val.word(Fl.Val.con{u, v}, a), g), e2, NwQ.refl(own9, x, Sp.Pt.h(pt)),
        open.last(own9, top9, gs, x, p, d, room, pt, at, u, v, w, y, hu, hv, live, gu, gv, ih), {==})

def open.call(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +p: Nat, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, room), +u: Fl.Val, +v: Fl.Val, +c: Sv.Ad, +term: Ss.T(Fl.Val.is_term(u)), +w: Nt.Wd,
  +g: {Nt.State.exp(SpQ.Pt.state(own9, pt), Sp.Pt.exp(pt, b), Nt.Wds.snoc(Sp.Pt.ls(pt), w)) == Some{Sv.Val.word(Fl.Val.con{u, v}, c)} : Maybe<&2, Nt.Wd>}, +holds: SsQ.Here.holds(own9, Sp.Pt.h(pt), Re.Tree.of(Fl.Val.con{u, v}), Sv.Val.word(Fl.Val.con{u, v}, c)),
  +hu: SsQ.Here.holds(own9, Sp.Pt.h(pt), Re.Tree.of(u), w), +live: SsQTz.Here.live(own9, x, Sp.Pt.h(pt)), gu: Ss.T(Re.Val.is_good(u, Re.Place.value{})), gv: Ss.T(Re.Val.is_good(v, Re.Place.value{})), ih: Sn9Q0Tz.Continue(own9, top9, gs, x, 1n+p, d, room)) ->
  Ss9Q0Tz.Ends(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, 1n+p, Fl.Step.next{Fl.State{d, Fl.Val.snoc(Fl.Val.snoc(Sp.Pt.e(pt), u), v), Sp.Pt.fs(pt)}}, Lg.run(1n+p, Nt.Ins.call{Sl.Rt.tail(), [Sp.Pt.exp(pt, b)], Own9.Open.code(pt, d)}, Nt.Wds.snoc(Sp.Pt.ls(pt), w), SpQ.Pt.state(own9, pt), gs)):
  open.tail(own9, top9, gs, x, p, b, d, room, pt, at, u, v, c, w, g, hu, live, gu, gv,
    Sh.ex.of(Nt.Wd, y => Gc.And({Ss9Q.Helper.run(own9, gs, x, p, Sl.Rt.tail(), [Sv.Val.word(Fl.Val.con{u, v}, c)], Sp.Pt.h(pt)) == Nt.Res.ret{y, SpQ.Pt.state(own9, pt)} : Nt.Res}, SsQ.Here.holds(own9, Sp.Pt.h(pt), Re.Tree.of(v), y)),
      Ss9QTz.tail(own9, gs, ag, x, fine, Sp.Pt.h(pt), live, u, v, term, Sv.Val.word(Fl.Val.con{u, v}, c), holds, p)), ih)

def open.next(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +p: Nat, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, room), +u: Fl.Val, +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(u)),
  +w: Nt.Wd, +hu: SsQ.Here.holds(own9, Sp.Pt.h(pt), Re.Tree.of(u), w), +live: SsQTz.Here.live(own9, x, Sp.Pt.h(pt)), gu: Ss.T(Re.Val.is_good(u, Re.Place.value{})), gv: Ss.T(Re.Val.is_good(v, Re.Place.value{})),
  i: Hp.Ex(Sv.Ad, a => StQ.Given(own9, Sp.Pt.local(pt, w, Sp.Pt.h(pt)), b, Fl.Val.con{u, v}, a)), ih: Sn9Q0Tz.Continue(own9, top9, gs, x, 1n+p, d, room)) ->
  Ss9Q0Tz.Ends(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, 1n+p, Fl.Step.next{Fl.State{d, Fl.Val.snoc(Fl.Val.snoc(Sp.Pt.e(pt), u), v), Sp.Pt.fs(pt)}}, Lg.run(1n+p, Nt.Ins.call{Sl.Rt.tail(), [Sp.Pt.exp(pt, b)], Own9.Open.code(pt, d)}, Nt.Wds.snoc(Sp.Pt.ls(pt), w), SpQ.Pt.state(own9, pt), gs)):
  match i:
    case Tuple{+c, Tuple{_, Tuple{g, holds}}}:
      open.call(own9, top9, gs, ag, x, fine, p, b, d, room, pt, at, u, v, c, term, w, g, holds, hu, live, gu, gv, ih)

def open.head(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +p: Nat, +b: Fl.Atom, +fits: Ss.T(Fl.Atom.fits(b)), +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, room), +u: Fl.Val, +v: Fl.Val, +a: Sv.Ad,
  ev: {Sp.Pt.val(pt, b) == Some{Fl.Val.con{u, v}} : Maybe<&2, Fl.Val>}, +term: Ss.T(Fl.Val.is_term(u)), +g: {SpQ.Pt.eval(own9, pt, b) == Some{Sv.Val.word(Fl.Val.con{u, v}, a)} : Maybe<&2, Nt.Wd>}, +live: SsQTz.Here.live(own9, x, Sp.Pt.h(pt)),
  gu: Ss.T(Re.Val.is_good(u, Re.Place.value{})), gv: Ss.T(Re.Val.is_good(v, Re.Place.value{})),
  r: Hp.Ex(Nt.Wd, y => Gc.And({Ss9Q.Helper.run(own9, gs, x, p, Sl.Rt.head(), [Sv.Val.word(Fl.Val.con{u, v}, a)], Sp.Pt.h(pt)) == Nt.Res.ret{y, SpQ.Pt.state(own9, pt)} : Nt.Res}, SsQ.Here.holds(own9, Sp.Pt.h(pt), Re.Tree.of(u), y))), ih: Sn9Q0Tz.Continue(own9, top9, gs, x, 1n+p, d, room)) ->
  Ss9Q0Tz.Ends(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, 1n+p, Fl.Step.next{Fl.State{d, Fl.Val.snoc(Fl.Val.snoc(Sp.Pt.e(pt), u), v), Sp.Pt.fs(pt)}}, Sn9Q0.Pt.run(own9, gs, x, pt, 1n+p, Nt.Ins.call{Sl.Rt.head(), [Sp.Pt.exp(pt, b)], Nt.Ins.call{Sl.Rt.tail(), [Sp.Pt.exp(pt, b)], Own9.Open.code(pt, d)}})):
  match r:
    case Tuple{+y, Tuple{+e2, +hu}}:
      Sc9Q0Tz.call.ret(own9, top9, gs, x, Sn.Code.steps(x), 1n, p, Fl.Step.next{Fl.State{d, Fl.Val.snoc(Fl.Val.snoc(Sp.Pt.e(pt), u), v), Sp.Pt.fs(pt)}}, Sl.Rt.head(), [Sp.Pt.exp(pt, b)], Nt.Ins.call{Sl.Rt.tail(), [Sp.Pt.exp(pt, b)], Own9.Open.code(pt, d)}, Sp.Pt.ls(pt), Sp.Pt.h(pt), gs,
        [Sv.Val.word(Fl.Val.con{u, v}, a)], y, Sp.Pt.h(pt), ScQ.exps.one(own9, Sp.Pt.h(pt), Sp.Pt.exp(pt, b), Sp.Pt.ls(pt), Sv.Val.word(Fl.Val.con{u, v}, a), g), e2, NwQ.refl(own9, x, Sp.Pt.h(pt)),
        open.next(own9, top9, gs, ag, x, fine, p, b, d, room, pt, at, u, v, term, y, hu, live, gu, gv, Own9Q0Tz.again(own9, top9, x, fine, room, pt, at, b, fits, Fl.Val.con{u, v}, ev, y, live), ih), {==})

def open.use(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +ag: Hv.Fine(gs), v: Fl.Val, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +p: Nat, +b: Fl.Atom, +fits: Ss.T(Fl.Atom.fits(b)), +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, room), +a: Sv.Ad,
  ev: {Sp.Pt.val(pt, b) == Some{v} : Maybe<&2, Fl.Val>}, +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +g: {SpQ.Pt.eval(own9, pt, b) == Some{Sv.Val.word(v, a)} : Maybe<&2, Nt.Wd>}, +holds: SsQ.Here.holds(own9, Sp.Pt.h(pt), Re.Tree.of(v), Sv.Val.word(v, a)), ih: Sn9Q0Tz.Continue(own9, top9, gs, x, 1n+p, d, room)) ->
  Ss9Q0Tz.Ends(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, 1n+p, Fl.Step.open(v, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Sn9Q0.Pt.run(own9, gs, x, pt, 1n+p, Nt.Ins.call{Sl.Rt.head(), [Sp.Pt.exp(pt, b)], Nt.Ins.call{Sl.Rt.tail(), [Sp.Pt.exp(pt, b)], Own9.Open.code(pt, d)}})):
  Fv.val.at.f(12n, Fl.Step, v, u => Fl.Step.open(u, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), _ => Fl.Step.wrong{},
    u => st => {Sp.Pt.val(pt, b) == Some{u} : Maybe<&2, Fl.Val>} -> @+g0: Ss.T(Re.Val.is_good(u, Re.Place.value{})) -> @+ge: {SpQ.Pt.eval(own9, pt, b) == Some{Sv.Val.word(u, a)} : Maybe<&2, Nt.Wd>} -> @+hl: SsQ.Here.holds(own9, Sp.Pt.h(pt), Re.Tree.of(u), Sv.Val.word(u, a)) -> (Sn9Q0Tz.Continue(own9, top9, gs, x, 1n+p, d, room)) -> Ss9Q0Tz.Ends(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, 1n+p, st, Sn9Q0.Pt.run(own9, gs, x, pt, 1n+p, Nt.Ins.call{Sl.Rt.head(), [Sp.Pt.exp(pt, b)], Nt.Ins.call{Sl.Rt.tail(), [Sp.Pt.exp(pt, b)], Own9.Open.code(pt, d)}})),
    _ => _ => _ => _ => _ => _ => Inl{Inl{{==}}}, {==},
    a1 => b1 => ev0 => g0 => ge => hl => ih0 =>
      open.head(own9, top9, gs, ag, x, fine, p, b, fits, d, room, pt, at, a1, b1, a, ev0, K.and.l(Fl.Val.is_term(a1), Re.Val.is_good(a1, Re.Place.value{}), K.and.l(Fl.Val.is_term(a1) && Re.Val.is_good(a1, Re.Place.value{}), Re.Val.is_good(b1, Re.Place.value{}), g0)), ge,
        SaQ0Tz.at.live(own9, top9, x, room, pt, at), K.and.r(Fl.Val.is_term(a1), Re.Val.is_good(a1, Re.Place.value{}), K.and.l(Fl.Val.is_term(a1) && Re.Val.is_good(a1, Re.Place.value{}), Re.Val.is_good(b1, Re.Place.value{}), g0)),
        K.and.r(Fl.Val.is_term(a1) && Re.Val.is_good(a1, Re.Place.value{}), Re.Val.is_good(b1, Re.Place.value{}), g0),
        Sh.ex.of(Nt.Wd, y => Gc.And({Ss9Q.Helper.run(own9, gs, x, p, Sl.Rt.head(), [Sv.Val.word(Fl.Val.con{a1, b1}, a)], Sp.Pt.h(pt)) == Nt.Res.ret{y, SpQ.Pt.state(own9, pt)} : Nt.Res}, SsQ.Here.holds(own9, Sp.Pt.h(pt), Re.Tree.of(a1), y)),
          Ss9QTz.head(own9, gs, ag, x, fine, Sp.Pt.h(pt), SaQ0Tz.at.live(own9, top9, x, room, pt, at), a1, b1, K.and.l(Fl.Val.is_term(a1), Re.Val.is_good(a1, Re.Place.value{}), K.and.l(Fl.Val.is_term(a1) && Re.Val.is_good(a1, Re.Place.value{}), Re.Val.is_good(b1, Re.Place.value{}), g0)),
            Sv.Val.word(Fl.Val.con{a1, b1}, a), hl, p)), ih0))(ev, good, g, holds, ih)

def open.given(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +v: Fl.Val, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +p: Nat, +b: Fl.Atom, +fits: Ss.T(Fl.Atom.fits(b)), +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, room), +a: Sv.Ad,
  ev: {Sp.Pt.val(pt, b) == Some{v} : Maybe<&2, Fl.Val>}, given: StQ.Given(own9, pt, b, v, a), ih: Sn9Q0Tz.Continue(own9, top9, gs, x, 1n+p, d, room)) -> Ss9Q0Tz.Ends(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, 1n+p, Fl.Step.open(v, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Sn9Q0.Pt.run(own9, gs, x, pt, 1n+p, Nt.Ins.call{Sl.Rt.head(), [Sp.Pt.exp(pt, b)], Nt.Ins.call{Sl.Rt.tail(), [Sp.Pt.exp(pt, b)], Own9.Open.code(pt, d)}})):
  match given:
    case Tuple{good, Tuple{g, holds}}:
      open.use(own9, top9, gs, ag, v, x, fine, p, b, fits, d, room, pt, at, a, ev, good, g, holds, ih)

def sim.open(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), n: Nat, +b: Fl.Atom, +d: Fl.Code, +room: Nat, p: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, p, room), +fits: Ss.T(Fl.Atom.fits(b)), ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) ->
  Sn9Q0Tz.Sim(own9, top9, gs, x, n, Fl.Code.open{b, d}, p):
  match n p:
    case 0n Sp.Pt{+env, +k, +m, +ls, +h, +e, +fs}:
      St9Q0Tz.ends.with(own9, top9, gs, h, x, Sn.Code.steps(x), 1n, 0n, Fl.Step.next{Fl.State{Fl.Code.open{b, d}, e, fs}}, Sl.Code.gen(d, Sl.Env.with(Sl.Exp.locs(2n, m, Nil{}), env), k, 2n+m), 0n, i => Nt.Ins.call{Sl.Rt.head(), [Sl.Atom.exp(env, b)], Nt.Ins.call{Sl.Rt.tail(), [Sl.Atom.exp(env, b)], i}}, ls, SsQ.Here.state(own9, h), gs,
        Sn9Q0Tz.ends.more(own9, top9, gs, h, x, Sn.Code.steps(x), 1n, 0n, Fl.Step.next{Fl.State{Fl.Code.open{b, d}, e, fs}}, Lg.run(0n, Nt.Ins.call{Sl.Rt.head(), [Sl.Atom.exp(env, b)], Nt.Ins.call{Sl.Rt.tail(), [Sl.Atom.exp(env, b)], Sn.Gen.code(Sl.Code.gen(d, Sl.Env.with(Sl.Exp.locs(2n, m, Nil{}), env), k, 2n+m))}}, ls, SsQ.Here.state(own9, h), gs), {==}, {==}))
    case 1n+(+p) Sp.Pt{+env, +k, +m, +ls, +h, +e, +fs}:
      +s = {Fl.State{Fl.Code.open{b, d}, e, fs} : Fl.State}
      St9Q0Tz.ends.with(own9, top9, gs, h, x, Sn.Code.steps(x), 1n, 1n+p, Fl.Step.next{s}, Sl.Code.gen(d, Sl.Env.with(Sl.Exp.locs(2n, m, Nil{}), env), k, 2n+m), 0n, i => Nt.Ins.call{Sl.Rt.head(), [Sl.Atom.exp(env, b)], Nt.Ins.call{Sl.Rt.tail(), [Sl.Atom.exp(env, b)], i}}, ls, SsQ.Here.state(own9, h), gs,
        St9Q0Tz.with.any(own9, top9, gs, h, x, fine, Sn.Code.steps(x), 1n, 1n+p, Sp.Pt{env, k, m, ls, h, e, fs}, room, at, b, fits, s, {==}, v => Fl.Step.open(v, d, e, fs), Lg.run(1n+p, Nt.Ins.call{Sl.Rt.head(), [Sl.Atom.exp(env, b)], Nt.Ins.call{Sl.Rt.tail(), [Sl.Atom.exp(env, b)], Sn.Gen.code(Sl.Code.gen(d, Sl.Env.with(Sl.Exp.locs(2n, m, Nil{}), env), k, 2n+m))}}, ls, SsQ.Here.state(own9, h), gs),
          Sn.any.step(Fl.Atom.val(e, b), Ss.Fix.bs(x), s, v => Fl.Step.open(v, d, e, fs), {==}, {==}),
          +v => +a => ev => given => open.given(own9, top9, gs, ag, v, x, fine, p, b, fits, d, room, Sp.Pt{env, k, m, ls, h, e, fs}, at, a, ev, given, ih)))

def Cont(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +x: Ss.Fix, +n: Nat, +c: Nt.Ins, -f: Maybe<&2, Fl.Two> -> Fl.Step, +ls: List<&2, Nt.Wd>, +h: Ss.Here) -> Type:
  @+q1: Bk.Quan -> @+u: Fl.Val -> @+v: Fl.Val -> @+i: Ss.Here -> SsQTz.Here.live(own9, x, i) -> SsQ.Here.after(own9, Fl.Split.room(), h, i) -> @+w: Nt.Wd -> SsQ.Here.holds(own9, i, Re.Tree.of(Fl.Val.tup{q1, u, v}), w) ->
    Ss.T(Sg.Two.good(Some{Fl.Two{q1, u, v}})) -> Ss9Q0Tz.Ends(own9, top9, gs, i, x, Sn.Code.steps(x), 1n, n, f(Some{Fl.Two{q1, u, v}}), Lg.run(n, c, Nt.Wds.snoc(ls, w), SsQ.Here.state(own9, i), gs))

def cont.use(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +x: Ss.Fix, +p: Nat, +c: Nt.Ins, -f: Maybe<&2, Fl.Two> -> Fl.Step, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +ea: Nt.Exp, +w0: Nt.Wd, +g: {Nt.State.exp(SsQ.Here.state(own9, h), ea, ls) == Some{w0} : Maybe<&2, Nt.Wd>},
  no: {Nt.Test.run(Nt.Test.is_pair{}, w0, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, +ag: Hv.Fine(gs), +fine: SsQ.Fix.fine(own9, x), +here: SsQTz.Here.live(own9, x, h), +q1: Bk.Quan, +u: Fl.Val, +v: Fl.Val, good: Ss.T(Sg.Two.good(Some{Fl.Two{q1, u, v}})), +w: Nt.Wd, +i: Ss.Here,
  +e: {Ss9Q.Helper.run(own9, gs, x, p, Sl.Rt.split(), [w0], h) == Nt.Res.ret{w, SsQ.Here.state(own9, i)} : Nt.Res}, live: SsQTz.Here.live(own9, x, i), +after: SsQ.Here.after(own9, Fl.Split.room(), h, i), +holds: SsQ.Here.holds(own9, i, Re.Tree.of(Fl.Val.tup{q1, u, v}), w),
  cont: Cont(own9, top9, gs, x, 1n+p, c, f, ls, h)) -> Ss9Q0Tz.Ends(own9, top9, gs, h, x, Sn.Code.steps(x), 1n, 1n+p, f(Some{Fl.Two{q1, u, v}}), Lg.run(1n+p, Nt.Ins.fix{Nt.Test.is_pair{}, ea, Sl.Exp.any(), ea, Sl.Rt.split(), [ea], c}, ls, SsQ.Here.state(own9, h), gs)):
  Sc9Q0Tz.fix.ret(own9, top9, gs, x, Sn.Code.steps(x), 1n, p, f(Some{Fl.Two{q1, u, v}}), Nt.Test.is_pair{}, ea, Sl.Rt.split(), c, ls, h, gs, w0, w, i, g, no, e,
    Own9.pair.some(w, Nt.Cell.pair{q1}, Fl.Val.is_data(Fl.Val.tup{q1, u, v}), ShQ.pointer(own9, i, Nt.Cell.pair{q1}, {==}, Fl.Val.is_data(Fl.Val.tup{q1, u, v}), Re.Pair.trees(Re.Tree.of(u), Re.Tree.of(v)), w, holds)), NwQ.one(own9, x, Fl.Split.room(), h, i, after, NwQTz.helper(own9, gs, ag, x, fine, h, here, p, Sl.Rt.split(), {==}, [w0], w, i, e)),
    cont(q1, u, v, i, live, after, w, holds, good), {==})

def pair.res(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), t: Maybe<&2, Fl.Two>, +x: Ss.Fix, +p: Nat, +c: Nt.Ins, -f: Maybe<&2, Fl.Two> -> Fl.Step, stuck: {f(None{}) == Fl.Step.stuck{} : Fl.Step}, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +ea: Nt.Exp, +w: Nt.Wd,
  +g: {Nt.State.exp(SsQ.Here.state(own9, h), ea, ls) == Some{w} : Maybe<&2, Nt.Wd>}, +no: {Nt.Test.run(Nt.Test.is_pair{}, w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, +ag: Hv.Fine(gs), +fine: SsQ.Fix.fine(own9, x), +here: SsQTz.Here.live(own9, x, h), good: Ss.T(Sg.Two.good(t)),
  r: Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), p, Ss9Q.Helper.run(own9, gs, x, p, Sl.Rt.split(), [w], h)), SsQTz.Gives.maybe(own9, x, Fl.Split.room(), h, Ss.Two.val(t), Ss9Q.Helper.run(own9, gs, x, p, Sl.Rt.split(), [w], h))),
  cont: Cont(own9, top9, gs, x, 1n+p, c, f, ls, h)) -> Ss9Q0Tz.Ends(own9, top9, gs, h, x, Sn.Code.steps(x), 1n, 1n+p, f(t), Lg.run(1n+p, Nt.Ins.fix{Nt.Test.is_pair{}, ea, Sl.Exp.any(), ea, Sl.Rt.split(), [ea], c}, ls, SsQ.Here.state(own9, h), gs)):
  match t r:
    case +t0 Inl{m}:
      Sc9Q0Tz.fix.more(own9, top9, gs, x, 1n, p, f(t0), Nt.Test.is_pair{}, ea, Sl.Rt.split(), c, ls, h, gs, w, g, no, m, {==})
    case None{} Inr{m}:
      %Equal.sym(Fl.Step, f(None{}), Fl.Step.stuck{}, stuck) : Ss9Q0Tz.Ends(own9, top9, gs, h, x, Sn.Code.steps(x), 1n, 1n+p, _, Lg.run(1n+p, Nt.Ins.fix{Nt.Test.is_pair{}, ea, Sl.Exp.any(), ea, Sl.Rt.split(), [ea], c}, ls, SsQ.Here.state(own9, h), gs))
      Sc9Q0Tz.fix.none(own9, top9, gs, x, Sn.Code.steps(x), 1n, p, Nt.Test.is_pair{}, ea, Sl.Rt.split(), c, ls, h, gs, w, g, no, m, {==})
    case Some{Fl.Two{+q1, +u, +v}} Inr{Tuple{+w1, Tuple{+i, Tuple{e, Tuple{live, Tuple{after, holds}}}}}}:
      cont.use(own9, top9, gs, x, p, c, f, ls, h, ea, w, g, no, ag, fine, here, q1, u, v, good, w1, i, e, live, after, holds, cont)

def pair.other(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +ag: Hv.Fine(gs), n: Nat, +v: Fl.Val, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +c: Nt.Ins, -f: Maybe<&2, Fl.Two> -> Fl.Step, stuck: {f(None{}) == Fl.Step.stuck{} : Fl.Step}, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: SsQTz.Here.live(own9, x, h),
  +room: Ss.Here.room(h, Fl.Split.room()), +ea: Nt.Exp, +a: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +g: {Nt.State.exp(SsQ.Here.state(own9, h), ea, ls) == Some{Sv.Val.word(v, a)} : Maybe<&2, Nt.Wd>}, +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), Sv.Val.word(v, a)),
  +other: {Ss.Is.pair(v) == False{} : Bool}, cont: Cont(own9, top9, gs, x, n, c, f, ls, h)) -> Ss9Q0Tz.Ends(own9, top9, gs, h, x, Sn.Code.steps(x), 1n, n, f(Fl.Val.two(v)), Lg.run(n, Nt.Ins.fix{Nt.Test.is_pair{}, ea, Sl.Exp.any(), ea, Sl.Rt.split(), [ea], c}, ls, SsQ.Here.state(own9, h), gs)):
  match n:
    case 0n:
      Sc9Q0Tz.fix.zero(own9, top9, gs, x, 1n, f(Fl.Val.two(v)), Nt.Test.is_pair{}, ea, Sl.Rt.split(), c, ls, h, gs, Sv.Val.word(v, a), g, Own9.no.pair(v, a, term, other))
    case 1n+(+p):
      pair.res(own9, top9, gs, Fl.Val.two(v), x, p, c, f, stuck, ls, h, ea, Sv.Val.word(v, a), g, Own9.no.pair(v, a, term, other), ag, fine, live, Sg.two.good(v, good),
        Ss9QTz.split(own9, gs, ag, x, fine, h, live, room, v, term, good, other, Sv.Val.word(v, a), holds, p), cont)

def pair.all(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +ag: Hv.Fine(gs), v: Fl.Val, +n: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +c: Nt.Ins, -f: Maybe<&2, Fl.Two> -> Fl.Step, stuck: {f(None{}) == Fl.Step.stuck{} : Fl.Step}, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +live: SsQTz.Here.live(own9, x, h),
  +room: Ss.Here.room(h, Fl.Split.room()), +ea: Nt.Exp, +a: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +g: {Nt.State.exp(SsQ.Here.state(own9, h), ea, ls) == Some{Sv.Val.word(v, a)} : Maybe<&2, Nt.Wd>}, +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), Sv.Val.word(v, a)),
  cont: Cont(own9, top9, gs, x, n, c, f, ls, h)) -> Ss9Q0Tz.Ends(own9, top9, gs, h, x, Sn.Code.steps(x), 1n, n, f(Fl.Val.two(v)), Lg.run(n, Nt.Ins.fix{Nt.Test.is_pair{}, ea, Sl.Exp.any(), ea, Sl.Rt.split(), [ea], c}, ls, SsQ.Here.state(own9, h), gs)):
  Fv.val.at.f(3n, Bool, v, u => Ss.Is.pair(u), _ => False{},
    u => b => {f(None{}) == Fl.Step.stuck{} : Fl.Step} -> @+t0: Ss.T(Fl.Val.is_term(u)) -> @+g0: Ss.T(Re.Val.is_good(u, Re.Place.value{})) -> @+ge: {Nt.State.exp(SsQ.Here.state(own9, h), ea, ls) == Some{Sv.Val.word(u, a)} : Maybe<&2, Nt.Wd>} -> @+hl: SsQ.Here.holds(own9, h, Re.Tree.of(u), Sv.Val.word(u, a)) -> Cont(own9, top9, gs, x, n, c, f, ls, h) -> @+e0: {Ss.Is.pair(u) == b : Bool} -> Ss9Q0Tz.Ends(own9, top9, gs, h, x, Sn.Code.steps(x), 1n, n, f(Fl.Val.two(u)), Lg.run(n, Nt.Ins.fix{Nt.Test.is_pair{}, ea, Sl.Exp.any(), ea, Sl.Rt.split(), [ea], c}, ls, SsQ.Here.state(own9, h), gs)),
    u => st0 => t0 => g0 => ge => hl => ct => e0 => pair.other(own9, top9, gs, ag, n, u, x, fine, c, f, st0, ls, h, live, room, ea, a, t0, g0, ge, hl, e0, ct), {==},
    q1 => a1 => b1 => _ => _ => g0 => ge => hl => ct => _ =>
      Sc9Q0Tz.fix.has(own9, top9, gs, x, Sn.Code.steps(x), 1n, n, f(Some{Fl.Two{q1, a1, b1}}), Nt.Test.is_pair{}, ea, Sl.Rt.split(), [ea], c, ls, h, gs, Sv.Val.word(Fl.Val.tup{q1, a1, b1}, a), ge, {==},
        ct(q1, a1, b1, h, live, Own9Q.after.same(own9, Fl.Split.room(), h), Sv.Val.word(Fl.Val.tup{q1, a1, b1}, a), hl, Sg.two.good(Fl.Val.tup{q1, a1, b1}, g0))))(stuck, term, good, g, holds, cont, {==})

def pair.point(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +x: Ss.Fix, +n: Nat, +d: Fl.Code, +a0: Nat, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(a0, room)), +q1: Bk.Quan, +u: Fl.Val, +v: Fl.Val, +i: Ss.Here, live: SsQTz.Here.live(own9, x, i), after: SsQ.Here.after(own9, a0, Sp.Pt.h(pt), i), +w: Nt.Wd,
  +holds: SsQ.Here.holds(own9, i, Re.Tree.of(Fl.Val.tup{q1, u, v}), w), +good: Ss.T(Sg.Two.good(Some{Fl.Two{q1, u, v}})), ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) -> Sn9Q0Tz.Sim(own9, top9, gs, x, n, d, Sp.Pt{Sl.Env.with(Sl.Exp.loads(2n, Sp.Pt.n(pt), 0n), Sp.Pt.env(pt)), Sp.Pt.k(pt), 1n+Sp.Pt.n(pt), Nt.Wds.snoc(Sp.Pt.ls(pt), w), i, Fl.Val.snoc(Fl.Val.snoc(Sp.Pt.e(pt), u), v), Sp.Pt.fs(pt)}):
  +p1 = Sp.Pt.local(pt, w, i)
  +a1 = SpQ0Tz.at.local(own9, top9, x, a0, room, pt, at, w, i, live, after)
  +l0 = {Nt.Exp.load{Sp.Pt.loc(pt), 0n} : Nt.Exp}
  +l1 = {Nt.Exp.load{Sp.Pt.loc(pt), 1n} : Nt.Exp}
  +hs = Own9Q0Tz.load.pair(own9, top9, x, Nat.add(a0, room), pt, at, w, i, q1, u, v, holds)
  +hu = Sh.fst(SeQ.Exp.holds(own9, l0, Re.Tree.of(u), Nt.Wds.snoc(Sp.Pt.ls(pt), w), i), SeQ.Exp.holds(own9, l1, Re.Tree.of(v), Nt.Wds.snoc(Sp.Pt.ls(pt), w), i), hs)
  +hv = Sh.snd(SeQ.Exp.holds(own9, l0, Re.Tree.of(u), Nt.Wds.snoc(Sp.Pt.ls(pt), w), i), SeQ.Exp.holds(own9, l1, Re.Tree.of(v), Nt.Wds.snoc(Sp.Pt.ls(pt), w), i), hs)
  +a2 = SpQ0Tz.at.value(own9, top9, x, room, p1, a1, l0, u, hu, K.and.l(Re.Val.is_good(u, Re.Place.value{}), Re.Val.is_good(v, Re.Place.value{}), good))
  ih(Sp.Pt.value(Sp.Pt.value(p1, l0, u), l1, v), SpQ0Tz.at.value(own9, top9, x, room, Sp.Pt.value(p1, l0, u), a2, l1, v, hv, K.and.r(Re.Val.is_good(u, Re.Place.value{}), Re.Val.is_good(v, Re.Place.value{}), good)))

def split.pick(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), b: Bool, +x: Ss.Fix, +n: Nat, +d: Fl.Code, +pt: Sp.Pt, +u: Fl.Val, +v: Fl.Val, +i: Ss.Here, +w: Nt.Wd, ih: Sn9Q0Tz.Sim(own9, top9, gs, x, n, d, Sp.Pt{Sl.Env.with(Sl.Exp.loads(2n, Sp.Pt.n(pt), 0n), Sp.Pt.env(pt)), Sp.Pt.k(pt), 1n+Sp.Pt.n(pt), Nt.Wds.snoc(Sp.Pt.ls(pt), w), i, Fl.Val.snoc(Fl.Val.snoc(Sp.Pt.e(pt), u), v), Sp.Pt.fs(pt)})) ->
  Ss9Q0Tz.Ends(own9, top9, gs, i, x, Sn.Code.steps(x), 1n, n, Fl.Step.if(b, Fl.State{d, Fl.Val.snoc(Fl.Val.snoc(Sp.Pt.e(pt), u), v), Sp.Pt.fs(pt)}), Lg.run(n, Sr.Pick(b, Own9.Split.code(pt, d), Sl.Ins.stuck()), Nt.Wds.snoc(Sp.Pt.ls(pt), w), SsQ.Here.state(own9, i), gs)):
  match b:
    case True{}:
      ih
    case False{}:
      St9Q0Tz.ends.halt(own9, top9, gs, x, Sn.Code.steps(x), 1n, n, Nt.Wds.snoc(Sp.Pt.ls(pt), w), i, gs)

def split.run(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +x: Ss.Fix, +n: Nat, +c: Bool, +d: Fl.Code, +pt: Sp.Pt, +q1: Bk.Quan, +u: Fl.Val, +v: Fl.Val, +i: Ss.Here, +w: Nt.Wd, g: {Nt.State.exp(SsQ.Here.state(own9, i), Sp.Pt.loc(pt), Nt.Wds.snoc(Sp.Pt.ls(pt), w)) == Some{w} : Maybe<&2, Nt.Wd>},
  +holds: SsQ.Here.holds(own9, i, Re.Tree.of(Fl.Val.tup{q1, u, v}), w), ih: Sn9Q0Tz.Sim(own9, top9, gs, x, n, d, Sp.Pt{Sl.Env.with(Sl.Exp.loads(2n, Sp.Pt.n(pt), 0n), Sp.Pt.env(pt)), Sp.Pt.k(pt), 1n+Sp.Pt.n(pt), Nt.Wds.snoc(Sp.Pt.ls(pt), w), i, Fl.Val.snoc(Fl.Val.snoc(Sp.Pt.e(pt), u), v), Sp.Pt.fs(pt)})) ->
  Ss9Q0Tz.Ends(own9, top9, gs, i, x, Sn.Code.steps(x), 1n, n, Fl.Step.split(c, Some{Fl.Two{q1, u, v}}, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Lg.run(n, Own9.Split.ins(pt, c, d), Nt.Wds.snoc(Sp.Pt.ls(pt), w), SsQ.Here.state(own9, i), gs)):
  +b = Nt.Bool.is_eq(c, Cd.Quan.is_dead(q1))
  St9Q0Tz.ends.same(own9, top9, gs, i, x, Sn.Code.steps(x), 1n, n, Fl.Step.if(b, Fl.State{d, Fl.Val.snoc(Fl.Val.snoc(Sp.Pt.e(pt), u), v), Sp.Pt.fs(pt)}), Lg.run(n, Own9.Split.ins(pt, c, d), Nt.Wds.snoc(Sp.Pt.ls(pt), w), SsQ.Here.state(own9, i), gs), Lg.run(n, Sr.Pick(b, Own9.Split.code(pt, d), Sl.Ins.stuck()), Nt.Wds.snoc(Sp.Pt.ls(pt), w), SsQ.Here.state(own9, i), gs),
    LtQ0.run.one(own9, n, b, Sl.Test.first(c), Sp.Pt.loc(pt), Own9.Split.code(pt, d), Sl.Ins.stuck(), Nt.Wds.snoc(Sp.Pt.ls(pt), w), i, gs, w, g,
      Own9.first.word(c, q1, Fl.Val.is_data(Fl.Val.tup{q1, u, v}), w, ShQ.pointer(own9, i, Nt.Cell.pair{q1}, {==}, Fl.Val.is_data(Fl.Val.tup{q1, u, v}), Re.Pair.trees(Re.Tree.of(u), Re.Tree.of(v)), w, holds))),
    split.pick(own9, top9, gs, b, x, n, d, pt, u, v, i, w, ih))

def split.cont(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +x: Ss.Fix, +n: Nat, +c: Bool, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(Fl.Split.room(), room)), ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) -> Cont(own9, top9, gs, x, n, Own9.Split.ins(pt, c, d), t => Fl.Step.split(c, t, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Sp.Pt.ls(pt), Sp.Pt.h(pt)):
  +q1 => +u => +v => +i => +live => +after => +w => +holds => good =>
    split.run(own9, top9, gs, x, n, c, d, pt, q1, u, v, i, w, Own9Q0Tz.get.new(own9, top9, x, Nat.add(Fl.Split.room(), room), pt, at, w, i), holds, pair.point(own9, top9, gs, x, n, d, Fl.Split.room(), room, pt, at, q1, u, v, i, live, after, w, holds, good, ih))

def split.given(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +c: Bool, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(Fl.Split.room(), room)), +v: Fl.Val, +a: Sv.Ad, term: Ss.T(Fl.Val.is_term(v)), given: StQ.Given(own9, pt, b, v, a), ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) ->
  Ss9Q0Tz.Ends(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Fl.Step.split(c, Fl.Val.two(v), d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Sn9Q0.Pt.run(own9, gs, x, pt, n, Sl.Ins.pair(Sp.Pt.exp(pt, b), Own9.Split.ins(pt, c, d)))):
  match given:
    case Tuple{good, Tuple{g, holds}}:
      pair.all(own9, top9, gs, ag, v, n, x, fine, Own9.Split.ins(pt, c, d), t => Fl.Step.split(c, t, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), {==}, Sp.Pt.ls(pt), Sp.Pt.h(pt), SaQ0Tz.at.live(own9, top9, x, Nat.add(Fl.Split.room(), room), pt, at), SaQ0Tz.at.room(own9, top9, x, Fl.Split.room(), room, pt, at, {==}), Sp.Pt.exp(pt, b), a, term, good, g, holds,
        split.cont(own9, top9, gs, x, n, c, d, room, pt, at, ih))

def sim.split(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +c: Bool, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +p: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, p, Nat.add(Fl.Split.room(), room)), +fits: Ss.T(Fl.Atom.fits(b)), ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) -> Sn9Q0Tz.Sim(own9, top9, gs, x, n, Fl.Code.split{c, b, d}, p):
  +s = {Fl.State{Fl.Code.split{c, b, d}, Sp.Pt.e(p), Sp.Pt.fs(p)} : Fl.State}
  St9Q0Tz.ends.with(own9, top9, gs, Sp.Pt.h(p), x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Sl.Code.gen(d, Sl.Env.with(Sl.Exp.loads(2n, Sp.Pt.n(p), 0n), Sp.Pt.env(p)), Sp.Pt.k(p), 1n+Sp.Pt.n(p)), Fl.Split.room(), i => Sl.Ins.pair(Sp.Pt.exp(p, b), Nt.Ins.if{Sl.Test.first(c), Sp.Pt.loc(p), Sl.Exp.any(), i, Sl.Ins.stuck()}), Sp.Pt.ls(p), SpQ.Pt.state(own9, p), gs,
    St9Q0Tz.with.one(own9, top9, gs, Sp.Pt.h(p), x, fine, Sn.Code.steps(x), 1n, n, p, Nat.add(Fl.Split.room(), room), at, b, fits, s, {==}, v => Fl.Step.split(c, Fl.Val.two(v), d, Sp.Pt.e(p), Sp.Pt.fs(p)), Sn9Q0.Pt.run(own9, gs, x, p, n, Sl.Ins.pair(Sp.Pt.exp(p, b), Nt.Ins.if{Sl.Test.first(c), Sp.Pt.loc(p), Sl.Exp.any(), Sn.Gen.code(Sl.Code.gen(d, Sl.Env.with(Sl.Exp.loads(2n, Sp.Pt.n(p), 0n), Sp.Pt.env(p)), Sp.Pt.k(p), 1n+Sp.Pt.n(p))), Sl.Ins.stuck()})),
      Sn.one.step(Sp.Pt.val(p, b), Ss.Fix.bs(x), s, v => Fl.Step.split(c, Fl.Val.two(v), d, Sp.Pt.e(p), Sp.Pt.fs(p)), {==}, {==}),
      +v => +a => ev => term => given => split.given(own9, top9, gs, ag, x, fine, n, c, b, d, room, p, at, v, a, term, given, ih)))

def unpair.point(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +x: Ss.Fix, +n: Nat, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(Fl.Split.room(), room)), +q1: Bk.Quan, +u: Fl.Val, +v: Fl.Val, +i: Ss.Here, +live: SsQTz.Here.live(own9, x, i), after: SsQ.Here.after(own9, Fl.Split.room(), Sp.Pt.h(pt), i), +w: Nt.Wd,
  +holds: SsQ.Here.holds(own9, i, Re.Tree.of(Fl.Val.tup{q1, u, v}), w), +good: Ss.T(Sg.Two.good(Some{Fl.Two{q1, u, v}})), ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) -> Sn9Q0Tz.Sim(own9, top9, gs, x, n, d, Sp.Pt{Sl.Env.with(Con{Nt.Exp.loc{1n+Sp.Pt.n(pt)}, Sl.Exp.loads(2n, Sp.Pt.n(pt), 0n)}, Sp.Pt.env(pt)), Sp.Pt.k(pt), 2n+Sp.Pt.n(pt), Nt.Wds.snoc(Nt.Wds.snoc(Sp.Pt.ls(pt), w), Nt.Wd.lab{Cd.Name.quan(Cd.Quan.is_dead(q1))}), i, Fl.Val.snoc(Fl.Val.snoc(Fl.Val.snoc(Sp.Pt.e(pt), Fl.Val.lab{Cd.Name.quan(Cd.Quan.is_dead(q1))}), u), v), Sp.Pt.fs(pt)}):
  +j = {Nt.Wd.lab{Cd.Name.quan(Cd.Quan.is_dead(q1))} : Nt.Wd}
  +p1 = Sp.Pt.local(pt, w, i)
  +a1 = SpQ0Tz.at.local(own9, top9, x, Fl.Split.room(), room, pt, at, w, i, live, after)
  +p2 = Sp.Pt.local(p1, j, i)
  +a2 = SpQ0Tz.at.local(own9, top9, x, 0n, room, p1, a1, j, i, live, ShQ.after.refl(own9, i))
  +l0 = {Nt.Exp.load{Sp.Pt.loc(pt), 0n} : Nt.Exp}
  +l1 = {Nt.Exp.load{Sp.Pt.loc(pt), 1n} : Nt.Exp}
  +hs = Own9Q0Tz.load.pair(own9, top9, x, Nat.add(Fl.Split.room(), room), pt, at, w, i, q1, u, v, holds)
  +hu = Sh.fst(SeQ.Exp.holds(own9, l0, Re.Tree.of(u), Nt.Wds.snoc(Sp.Pt.ls(pt), w), i), SeQ.Exp.holds(own9, l1, Re.Tree.of(v), Nt.Wds.snoc(Sp.Pt.ls(pt), w), i), hs)
  +hv = Sh.snd(SeQ.Exp.holds(own9, l0, Re.Tree.of(u), Nt.Wds.snoc(Sp.Pt.ls(pt), w), i), SeQ.Exp.holds(own9, l1, Re.Tree.of(v), Nt.Wds.snoc(Sp.Pt.ls(pt), w), i), hs)
  +q0 = {Fl.Val.lab{Cd.Name.quan(Cd.Quan.is_dead(q1))} : Fl.Val}
  +p3 = Sp.Pt.value(p2, Nt.Exp.loc{1n+Sp.Pt.n(pt)}, q0)
  +a3 = SpQ0Tz.at.value(own9, top9, x, room, p2, a2, Nt.Exp.loc{1n+Sp.Pt.n(pt)}, q0, SpQ0Tz.at.last(own9, top9, x, room, p1, a1, j, i, Re.Tree.of(q0), SpQ.leaf.here(own9, i, j, {==})), {==})
  +p4 = Sp.Pt.value(p3, l0, u)
  +a4 = SpQ0Tz.at.value(own9, top9, x, room, p3, a3, l0, u, SeQ.exp.next(own9, l0, Re.Tree.of(u), Nt.Wds.snoc(Sp.Pt.ls(pt), w), i, i, 0n, ShQ.after.refl(own9, i), j, hu), K.and.l(Re.Val.is_good(u, Re.Place.value{}), Re.Val.is_good(v, Re.Place.value{}), good))
  ih(Sp.Pt.value(p4, l1, v), SpQ0Tz.at.value(own9, top9, x, room, p4, a4, l1, v, SeQ.exp.next(own9, l1, Re.Tree.of(v), Nt.Wds.snoc(Sp.Pt.ls(pt), w), i, i, 0n, ShQ.after.refl(own9, i), j, hv), K.and.r(Re.Val.is_good(u, Re.Place.value{}), Re.Val.is_good(v, Re.Place.value{}), good)))

def unpair.run(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +x: Ss.Fix, +n: Nat, +d: Fl.Code, +pt: Sp.Pt, +q1: Bk.Quan, +u: Fl.Val, +v: Fl.Val, +i: Ss.Here, +w: Nt.Wd, g: {Nt.State.exp(SsQ.Here.state(own9, i), Sp.Pt.loc(pt), Nt.Wds.snoc(Sp.Pt.ls(pt), w)) == Some{w} : Maybe<&2, Nt.Wd>},
  +holds: SsQ.Here.holds(own9, i, Re.Tree.of(Fl.Val.tup{q1, u, v}), w), ih: Sn9Q0Tz.Sim(own9, top9, gs, x, n, d, Sp.Pt{Sl.Env.with(Con{Nt.Exp.loc{1n+Sp.Pt.n(pt)}, Sl.Exp.loads(2n, Sp.Pt.n(pt), 0n)}, Sp.Pt.env(pt)), Sp.Pt.k(pt), 2n+Sp.Pt.n(pt), Nt.Wds.snoc(Nt.Wds.snoc(Sp.Pt.ls(pt), w), Nt.Wd.lab{Cd.Name.quan(Cd.Quan.is_dead(q1))}), i, Fl.Val.snoc(Fl.Val.snoc(Fl.Val.snoc(Sp.Pt.e(pt), Fl.Val.lab{Cd.Name.quan(Cd.Quan.is_dead(q1))}), u), v), Sp.Pt.fs(pt)})) -> Ss9Q0Tz.Ends(own9, top9, gs, i, x, Sn.Code.steps(x), 1n, n, Fl.Step.unpair(Some{Fl.Two{q1, u, v}}, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Lg.run(n, Nt.Ins.let{Sl.Exp.flag(Sp.Pt.loc(pt)), Sn.Gen.code(Sl.Code.gen(d, Sl.Env.with(Con{Nt.Exp.loc{1n+Sp.Pt.n(pt)}, Sl.Exp.loads(2n, Sp.Pt.n(pt), 0n)}, Sp.Pt.env(pt)), Sp.Pt.k(pt), 2n+Sp.Pt.n(pt)))}, Nt.Wds.snoc(Sp.Pt.ls(pt), w), SsQ.Here.state(own9, i), gs)):
  St9Q0Tz.ends.same(own9, top9, gs, i, x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Fl.Val.snoc(Fl.Val.snoc(Fl.Val.snoc(Sp.Pt.e(pt), Fl.Val.lab{Cd.Name.quan(Cd.Quan.is_dead(q1))}), u), v), Sp.Pt.fs(pt)}}, Lg.run(n, Nt.Ins.let{Sl.Exp.flag(Sp.Pt.loc(pt)), Sn.Gen.code(Sl.Code.gen(d, Sl.Env.with(Con{Nt.Exp.loc{1n+Sp.Pt.n(pt)}, Sl.Exp.loads(2n, Sp.Pt.n(pt), 0n)}, Sp.Pt.env(pt)), Sp.Pt.k(pt), 2n+Sp.Pt.n(pt)))}, Nt.Wds.snoc(Sp.Pt.ls(pt), w), SsQ.Here.state(own9, i), gs), Lg.run(n, Sn.Gen.code(Sl.Code.gen(d, Sl.Env.with(Con{Nt.Exp.loc{1n+Sp.Pt.n(pt)}, Sl.Exp.loads(2n, Sp.Pt.n(pt), 0n)}, Sp.Pt.env(pt)), Sp.Pt.k(pt), 2n+Sp.Pt.n(pt))), Nt.Wds.snoc(Nt.Wds.snoc(Sp.Pt.ls(pt), w), Nt.Wd.lab{Cd.Name.quan(Cd.Quan.is_dead(q1))}), SsQ.Here.state(own9, i), gs),
    Lr0.run.let(n, Sl.Exp.flag(Sp.Pt.loc(pt)), Sn.Gen.code(Sl.Code.gen(d, Sl.Env.with(Con{Nt.Exp.loc{1n+Sp.Pt.n(pt)}, Sl.Exp.loads(2n, Sp.Pt.n(pt), 0n)}, Sp.Pt.env(pt)), Sp.Pt.k(pt), 2n+Sp.Pt.n(pt))), Nt.Wds.snoc(Sp.Pt.ls(pt), w), SsQ.Here.state(own9, i), gs, Nt.Wd.lab{Cd.Name.quan(Cd.Quan.is_dead(q1))}, Own9Q.flag.of(own9, q1, i, Sp.Pt.loc(pt), Nt.Wds.snoc(Sp.Pt.ls(pt), w), w, g,
      Own9.dead.word(q1, Fl.Val.is_data(Fl.Val.tup{q1, u, v}), w, ShQ.pointer(own9, i, Nt.Cell.pair{q1}, {==}, Fl.Val.is_data(Fl.Val.tup{q1, u, v}), Re.Pair.trees(Re.Tree.of(u), Re.Tree.of(v)), w, holds)))), ih)

def unpair.cont(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +x: Ss.Fix, +n: Nat, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(Fl.Split.room(), room)), ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) -> Cont(own9, top9, gs, x, n, Nt.Ins.let{Sl.Exp.flag(Sp.Pt.loc(pt)), Sn.Gen.code(Sl.Code.gen(d, Sl.Env.with(Con{Nt.Exp.loc{1n+Sp.Pt.n(pt)}, Sl.Exp.loads(2n, Sp.Pt.n(pt), 0n)}, Sp.Pt.env(pt)), Sp.Pt.k(pt), 2n+Sp.Pt.n(pt)))}, t => Fl.Step.unpair(t, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Sp.Pt.ls(pt), Sp.Pt.h(pt)):
  +q1 => +u => +v => +i => +live => +after => +w => +holds => good =>
    unpair.run(own9, top9, gs, x, n, d, pt, q1, u, v, i, w, Own9Q0Tz.get.new(own9, top9, x, Nat.add(Fl.Split.room(), room), pt, at, w, i), holds, unpair.point(own9, top9, gs, x, n, d, room, pt, at, q1, u, v, i, live, after, w, holds, good, ih))

def unpair.given(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(Fl.Split.room(), room)), +v: Fl.Val, +a: Sv.Ad, term: Ss.T(Fl.Val.is_term(v)), given: StQ.Given(own9, pt, b, v, a), ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) ->
  Ss9Q0Tz.Ends(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Fl.Step.unpair(Fl.Val.two(v), d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Sn9Q0.Pt.run(own9, gs, x, pt, n, Sl.Ins.pair(Sp.Pt.exp(pt, b), Nt.Ins.let{Sl.Exp.flag(Sp.Pt.loc(pt)), Sn.Gen.code(Sl.Code.gen(d, Sl.Env.with(Con{Nt.Exp.loc{1n+Sp.Pt.n(pt)}, Sl.Exp.loads(2n, Sp.Pt.n(pt), 0n)}, Sp.Pt.env(pt)), Sp.Pt.k(pt), 2n+Sp.Pt.n(pt)))}))):
  match given:
    case Tuple{good, Tuple{g, holds}}:
      pair.all(own9, top9, gs, ag, v, n, x, fine, Nt.Ins.let{Sl.Exp.flag(Sp.Pt.loc(pt)), Sn.Gen.code(Sl.Code.gen(d, Sl.Env.with(Con{Nt.Exp.loc{1n+Sp.Pt.n(pt)}, Sl.Exp.loads(2n, Sp.Pt.n(pt), 0n)}, Sp.Pt.env(pt)), Sp.Pt.k(pt), 2n+Sp.Pt.n(pt)))}, t => Fl.Step.unpair(t, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), {==}, Sp.Pt.ls(pt), Sp.Pt.h(pt), SaQ0Tz.at.live(own9, top9, x, Nat.add(Fl.Split.room(), room), pt, at), SaQ0Tz.at.room(own9, top9, x, Fl.Split.room(), room, pt, at, {==}), Sp.Pt.exp(pt, b), a, term, good, g, holds,
        unpair.cont(own9, top9, gs, x, n, d, room, pt, at, ih))

def sim.unpair(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +p: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, p, Nat.add(Fl.Split.room(), room)), +fits: Ss.T(Fl.Atom.fits(b)), ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) -> Sn9Q0Tz.Sim(own9, top9, gs, x, n, Fl.Code.unpair{b, d}, p):
  +s = {Fl.State{Fl.Code.unpair{b, d}, Sp.Pt.e(p), Sp.Pt.fs(p)} : Fl.State}
  St9Q0Tz.ends.with(own9, top9, gs, Sp.Pt.h(p), x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Sl.Code.gen(d, Sl.Env.with(Con{Nt.Exp.loc{1n+Sp.Pt.n(p)}, Sl.Exp.loads(2n, Sp.Pt.n(p), 0n)}, Sp.Pt.env(p)), Sp.Pt.k(p), 2n+Sp.Pt.n(p)), Fl.Split.room(), i => Sl.Ins.pair(Sp.Pt.exp(p, b), Nt.Ins.let{Sl.Exp.flag(Sp.Pt.loc(p)), i}), Sp.Pt.ls(p), SpQ.Pt.state(own9, p), gs,
    St9Q0Tz.with.one(own9, top9, gs, Sp.Pt.h(p), x, fine, Sn.Code.steps(x), 1n, n, p, Nat.add(Fl.Split.room(), room), at, b, fits, s, {==}, v => Fl.Step.unpair(Fl.Val.two(v), d, Sp.Pt.e(p), Sp.Pt.fs(p)), Sn9Q0.Pt.run(own9, gs, x, p, n, Sl.Ins.pair(Sp.Pt.exp(p, b), Nt.Ins.let{Sl.Exp.flag(Sp.Pt.loc(p)), Sn.Gen.code(Sl.Code.gen(d, Sl.Env.with(Con{Nt.Exp.loc{1n+Sp.Pt.n(p)}, Sl.Exp.loads(2n, Sp.Pt.n(p), 0n)}, Sp.Pt.env(p)), Sp.Pt.k(p), 2n+Sp.Pt.n(p)))})),
      Sn.one.step(Sp.Pt.val(p, b), Ss.Fix.bs(x), s, v => Fl.Step.unpair(Fl.Val.two(v), d, Sp.Pt.e(p), Sp.Pt.fs(p)), {==}, {==}),
      +v => +a => ev => term => given => unpair.given(own9, top9, gs, ag, x, fine, n, b, d, room, p, at, v, a, term, given, ih)))

def norm.use(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +x: Ss.Fix, +p: Nat, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(Fl.Norm.room(), room)), +ea: Nt.Exp, +w: Nt.Wd, +g: {Nt.State.exp(SpQ.Pt.state(own9, pt), ea, Sp.Pt.ls(pt)) == Some{w} : Maybe<&2, Nt.Wd>},
  no: {Nt.Test.run(Nt.Test.is_ctor{}, w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, +ag: Hv.Fine(gs), +fine: SsQ.Fix.fine(own9, x), +here: SsQTz.Here.live(own9, x, Sp.Pt.h(pt)), +u: Fl.Val, good: Ss.T(Re.Val.is_good(u, Re.Place.value{})),
  s: @+a: Sv.Ad -> @+y: Nt.Wd -> {Nt.Test.run(Nt.Test.none{}, Sv.Val.word(u, a), y) == Some{False{}} : Maybe<&2, Bool>}, +w1: Nt.Wd, +i: Ss.Here,
  +e1: {Ss9Q.Helper.run(own9, gs, x, p, Sl.Rt.norm(), [w], Sp.Pt.h(pt)) == Nt.Res.ret{w1, SsQ.Here.state(own9, i)} : Nt.Res}, live: SsQTz.Here.live(own9, x, i), +after: SsQ.Here.after(own9, Fl.Norm.room(), Sp.Pt.h(pt), i), +holds: SsQ.Here.holds(own9, i, Re.Tree.of(u), w1), ih: Sn9Q0Tz.Continue(own9, top9, gs, x, 1n+p, d, room)) ->
  Ss9Q0Tz.Ends(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, 1n+p, Fl.Step.bind(Some{u}, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Sn9Q0.Pt.run(own9, gs, x, pt, 1n+p, Nt.Ins.fix{Nt.Test.is_ctor{}, ea, Sl.Exp.any(), ea, Sl.Rt.norm(), [ea], Sn.Pt.bind(pt, d)})):
  Sc9Q0Tz.fix.ret(own9, top9, gs, x, Sn.Code.steps(x), 1n, p, Fl.Step.bind(Some{u}, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Nt.Test.is_ctor{}, ea, Sl.Rt.norm(), Sn.Pt.bind(pt, d), Sp.Pt.ls(pt), Sp.Pt.h(pt), gs, w, w1, i, g, no, e1,
    Own9.gives.some(u, w1, s, SvQ.tree.word(own9, Re.Tree.of(u), i, w1, Sp.tree.value(u), holds)), NwQ.one(own9, x, Fl.Norm.room(), Sp.Pt.h(pt), i, after, NwQTz.helper(own9, gs, ag, x, fine, Sp.Pt.h(pt), here, p, Sl.Rt.norm(), {==}, [w], w1, i, e1)), Sa9Q0Tz.bind.point(own9, top9, gs, x, 1n+p, d, Fl.Norm.room(), room, pt, at, u, i, live, after, w1, holds, good, ih), {==})

def norm.res(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), t: Maybe<&2, Fl.Val>, +x: Ss.Fix, +p: Nat, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(Fl.Norm.room(), room)), +ea: Nt.Exp, +w: Nt.Wd, +g: {Nt.State.exp(SpQ.Pt.state(own9, pt), ea, Sp.Pt.ls(pt)) == Some{w} : Maybe<&2, Nt.Wd>},
  +no: {Nt.Test.run(Nt.Test.is_ctor{}, w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, +ag: Hv.Fine(gs), +fine: SsQ.Fix.fine(own9, x), +here: SsQTz.Here.live(own9, x, Sp.Pt.h(pt)), good: Ss.T(Sg.Maybe.good(t)), s: @+a: Sv.Ad -> @+y: Nt.Wd -> Own9.Some.word(t, a, y),
  r: Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), p, Ss9Q.Helper.run(own9, gs, x, p, Sl.Rt.norm(), [w], Sp.Pt.h(pt))), SsQTz.Gives.maybe(own9, x, Fl.Norm.room(), Sp.Pt.h(pt), t, Ss9Q.Helper.run(own9, gs, x, p, Sl.Rt.norm(), [w], Sp.Pt.h(pt)))), ih: Sn9Q0Tz.Continue(own9, top9, gs, x, 1n+p, d, room)) -> Ss9Q0Tz.Ends(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, 1n+p, Fl.Step.bind(t, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Sn9Q0.Pt.run(own9, gs, x, pt, 1n+p, Nt.Ins.fix{Nt.Test.is_ctor{}, ea, Sl.Exp.any(), ea, Sl.Rt.norm(), [ea], Sn.Pt.bind(pt, d)})):
  match t r:
    case +t0 Inl{r0}:
      Sc9Q0Tz.fix.more(own9, top9, gs, x, 1n, p, Fl.Step.bind(t0, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Nt.Test.is_ctor{}, ea, Sl.Rt.norm(), Sn.Pt.bind(pt, d), Sp.Pt.ls(pt), Sp.Pt.h(pt), gs, w, g, no, r0, {==})
    case None{} Inr{r0}:
      Sc9Q0Tz.fix.none(own9, top9, gs, x, Sn.Code.steps(x), 1n, p, Nt.Test.is_ctor{}, ea, Sl.Rt.norm(), Sn.Pt.bind(pt, d), Sp.Pt.ls(pt), Sp.Pt.h(pt), gs, w, g, no, r0, {==})
    case Some{+u} Inr{Tuple{+w1, Tuple{+i, Tuple{e1, Tuple{live, Tuple{after, holds}}}}}}:
      norm.use(own9, top9, gs, x, p, d, room, pt, at, ea, w, g, no, ag, fine, here, u, good, s, w1, i, e1, live, after, holds, ih)

def norm.other(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +ag: Hv.Fine(gs), n: Nat, +v: Fl.Val, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(Fl.Norm.room(), room)), +ea: Nt.Exp, +a: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})),
  +g: {Nt.State.exp(SpQ.Pt.state(own9, pt), ea, Sp.Pt.ls(pt)) == Some{Sv.Val.word(v, a)} : Maybe<&2, Nt.Wd>}, +holds: SsQ.Here.holds(own9, Sp.Pt.h(pt), Re.Tree.of(v), Sv.Val.word(v, a)), +o1: {Sv.Is.ctor(v) == False{} : Bool}, o2: {Maybe.is_some(&2, Fl.View, Fl.Val.view(v)) == False{} : Bool},
  ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) -> Ss9Q0Tz.Ends(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Fl.Step.bind(Fl.Val.norm(v), d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Sn9Q0.Pt.run(own9, gs, x, pt, n, Nt.Ins.fix{Nt.Test.is_ctor{}, ea, Sl.Exp.any(), ea, Sl.Rt.norm(), [ea], Sn.Pt.bind(pt, d)})):
  match n:
    case 0n:
      Sc9Q0Tz.fix.zero(own9, top9, gs, x, 1n, Fl.Step.bind(Fl.Val.norm(v), d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Nt.Test.is_ctor{}, ea, Sl.Rt.norm(), Sn.Pt.bind(pt, d), Sp.Pt.ls(pt), Sp.Pt.h(pt), gs, Sv.Val.word(v, a), g, Own9.no.ctor(v, a, term, o1))
    case 1n+(+p):
      norm.res(own9, top9, gs, Fl.Val.norm(v), x, p, d, room, pt, at, ea, Sv.Val.word(v, a), g, Own9.no.ctor(v, a, term, o1), ag, fine, SaQ0Tz.at.live(own9, top9, x, Nat.add(Fl.Norm.room(), room), pt, at), Sg.norm.good(v, good), +c => +y => Own9.norm.some(v, c, y),
        Ss9QTz.norm(own9, gs, ag, x, fine, Sp.Pt.h(pt), SaQ0Tz.at.live(own9, top9, x, Nat.add(Fl.Norm.room(), room), pt, at), SaQ0Tz.at.room(own9, top9, x, Fl.Norm.room(), room, pt, at, {==}), v, term, good, o2, Sv.Val.word(v, a), holds, p), ih)

def norm.hit(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +v: Fl.Val, +n: Nat, +x: Ss.Fix, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(Fl.Norm.room(), room)), +ea: Nt.Exp, +a: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})),
  +g: {Nt.State.exp(SpQ.Pt.state(own9, pt), ea, Sp.Pt.ls(pt)) == Some{Sv.Val.word(v, a)} : Maybe<&2, Nt.Wd>}, +holds: SsQ.Here.holds(own9, Sp.Pt.h(pt), Re.Tree.of(v), Sv.Val.word(v, a)), +t1: {Sv.Is.ctor(v) == True{} : Bool}, ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) -> Ss9Q0Tz.Ends(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Fl.Step.bind(Some{v}, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Sn9Q0.Pt.run(own9, gs, x, pt, n, Nt.Ins.fix{Nt.Test.is_ctor{}, ea, Sl.Exp.any(), ea, Sl.Rt.norm(), [ea], Sn.Pt.bind(pt, d)})):
  Sc9Q0Tz.fix.has(own9, top9, gs, x, Sn.Code.steps(x), 1n, n, Fl.Step.bind(Some{v}, d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Nt.Test.is_ctor{}, ea, Sl.Rt.norm(), [ea], Sn.Pt.bind(pt, d), Sp.Pt.ls(pt), Sp.Pt.h(pt), gs, Sv.Val.word(v, a), g, (%t1 : {Nt.Test.run(Nt.Test.is_ctor{}, Sv.Val.word(v, a), Nt.Wd.none{}) == Some{_} : Maybe<&2, Bool>}; Sv.test.is_ctor(v, a, Nt.Wd.none{}, term)),
    Sa9Q0Tz.bind.point(own9, top9, gs, x, n, d, Fl.Norm.room(), room, pt, at, v, Sp.Pt.h(pt), SaQ0Tz.at.live(own9, top9, x, Nat.add(Fl.Norm.room(), room), pt, at), Own9Q.after.same(own9, Fl.Norm.room(), Sp.Pt.h(pt)), Sv.Val.word(v, a), holds, good, ih))

def norm.all(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +ag: Hv.Fine(gs), v: Fl.Val, +n: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(Fl.Norm.room(), room)), +ea: Nt.Exp, +a: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})),
  +g: {Nt.State.exp(SpQ.Pt.state(own9, pt), ea, Sp.Pt.ls(pt)) == Some{Sv.Val.word(v, a)} : Maybe<&2, Nt.Wd>}, +holds: SsQ.Here.holds(own9, Sp.Pt.h(pt), Re.Tree.of(v), Sv.Val.word(v, a)), ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) -> Ss9Q0Tz.Ends(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Fl.Step.bind(Fl.Val.norm(v), d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Sn9Q0.Pt.run(own9, gs, x, pt, n, Nt.Ins.fix{Nt.Test.is_ctor{}, ea, Sl.Exp.any(), ea, Sl.Rt.norm(), [ea], Sn.Pt.bind(pt, d)})):
  match v:
    case Fl.Val.ctor{+k1, +vs1}: norm.hit(own9, top9, gs, Fl.Val.ctor{k1, vs1}, n, x, d, room, pt, at, ea, a, term, good, g, holds, {==}, ih)
    case Fl.Val.nat{+n1}: norm.hit(own9, top9, gs, Fl.Val.nat{n1}, n, x, d, room, pt, at, ea, a, term, good, g, holds, {==}, ih)
    case Fl.Val.u32{+u1}: norm.hit(own9, top9, gs, Fl.Val.u32{u1}, n, x, d, room, pt, at, ea, a, term, good, g, holds, {==}, ih)
    case Fl.Val.word{+n1, +w1}: norm.hit(own9, top9, gs, Fl.Val.word{n1, w1}, n, x, d, room, pt, at, ea, a, term, good, g, holds, {==}, ih)
    case Fl.Val.lab{+k1}: norm.other(own9, top9, gs, ag, n, Fl.Val.lab{k1}, x, fine, d, room, pt, at, ea, a, term, good, g, holds, {==}, {==}, ih)
    case Fl.Val.rfl{}: norm.other(own9, top9, gs, ag, n, Fl.Val.rfl{}, x, fine, d, room, pt, at, ea, a, term, good, g, holds, {==}, {==}, ih)
    case Fl.Val.opq{}: norm.other(own9, top9, gs, ag, n, Fl.Val.opq{}, x, fine, d, room, pt, at, ea, a, term, good, g, holds, {==}, {==}, ih)
    case Fl.Val.tup{+q1, +a1, +b1}: norm.other(own9, top9, gs, ag, n, Fl.Val.tup{q1, a1, b1}, x, fine, d, room, pt, at, ea, a, term, good, g, holds, {==}, {==}, ih)
    case Fl.Val.odd{+k1}: norm.other(own9, top9, gs, ag, n, Fl.Val.odd{k1}, x, fine, d, room, pt, at, ea, a, term, good, g, holds, {==}, {==}, ih)
    case Fl.Val.fun{+f1, +vs1}: norm.other(own9, top9, gs, ag, n, Fl.Val.fun{f1, vs1}, x, fine, d, room, pt, at, ea, a, term, good, g, holds, {==}, {==}, ih)
    case Fl.Val.exp{+f1, +vs1}: norm.other(own9, top9, gs, ag, n, Fl.Val.exp{f1, vs1}, x, fine, d, room, pt, at, ea, a, term, good, g, holds, {==}, {==}, ih)
    case Fl.Val.nil{}: norm.other(own9, top9, gs, ag, n, Fl.Val.nil{}, x, fine, d, room, pt, at, ea, a, term, good, g, holds, {==}, {==}, ih)
    case Fl.Val.con{+a1, +b1}: norm.other(own9, top9, gs, ag, n, Fl.Val.con{a1, b1}, x, fine, d, room, pt, at, ea, a, term, good, g, holds, {==}, {==}, ih)

def norm.given(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(Fl.Norm.room(), room)), +v: Fl.Val, +a: Sv.Ad, term: Ss.T(Fl.Val.is_term(v)), given: StQ.Given(own9, pt, b, v, a), ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) ->
  Ss9Q0Tz.Ends(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Fl.Step.bind(Fl.Val.norm(v), d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Sn9Q0.Pt.run(own9, gs, x, pt, n, Sl.Ins.norm(Sp.Pt.exp(pt, b), Sn.Pt.bind(pt, d)))):
  match given:
    case Tuple{good, Tuple{g, holds}}:
      norm.all(own9, top9, gs, ag, v, n, x, fine, d, room, pt, at, Sp.Pt.exp(pt, b), a, term, good, g, holds, ih)

def sim.norm(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +p: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, p, Nat.add(Fl.Norm.room(), room)), +fits: Ss.T(Fl.Atom.fits(b)), ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) -> Sn9Q0Tz.Sim(own9, top9, gs, x, n, Fl.Code.norm{b, d}, p):
  +s = {Fl.State{Fl.Code.norm{b, d}, Sp.Pt.e(p), Sp.Pt.fs(p)} : Fl.State}
  St9Q0Tz.ends.with(own9, top9, gs, Sp.Pt.h(p), x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Sl.Code.gen(d, Sl.Env.snoc(Sp.Pt.env(p), Sp.Pt.loc(p)), Sp.Pt.k(p), 1n+Sp.Pt.n(p)), Fl.Norm.room(), i => Sl.Ins.norm(Sp.Pt.exp(p, b), i), Sp.Pt.ls(p), SpQ.Pt.state(own9, p), gs,
    St9Q0Tz.with.one(own9, top9, gs, Sp.Pt.h(p), x, fine, Sn.Code.steps(x), 1n, n, p, Nat.add(Fl.Norm.room(), room), at, b, fits, s, {==}, v => Fl.Step.bind(Fl.Val.norm(v), d, Sp.Pt.e(p), Sp.Pt.fs(p)), Sn9Q0.Pt.run(own9, gs, x, p, n, Sl.Ins.norm(Sp.Pt.exp(p, b), Sn.Pt.bind(p, d))),
      Sn.one.step(Sp.Pt.val(p, b), Ss.Fix.bs(x), s, v => Fl.Step.bind(Fl.Val.norm(v), d, Sp.Pt.e(p), Sp.Pt.fs(p)), {==}, {==}),
      +v => +a => ev => term => given => norm.given(own9, top9, gs, ag, x, fine, n, b, d, room, p, at, v, a, term, given, ih)))

def pair.no(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +x: Ss.Fix, +n: Nat, +c: Bool, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, room), +v: Fl.Val, +a: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v)), no: {Ss.Is.pair(v) == False{} : Bool}) -> Ss9Q0Tz.Ends(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Fl.Step.stuck{}, Lg.run(n, Own9.Split.ins(pt, c, d), Nt.Wds.snoc(Sp.Pt.ls(pt), Sv.Val.word(v, a)), SpQ.Pt.state(own9, pt), gs)):
  +w = Sv.Val.word(v, a)
  St9Q0Tz.ends.same(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Fl.Step.stuck{}, Lg.run(n, Own9.Split.ins(pt, c, d), Nt.Wds.snoc(Sp.Pt.ls(pt), Sv.Val.word(v, a)), SpQ.Pt.state(own9, pt), gs), Lg.run(n, Sl.Ins.stuck(), Nt.Wds.snoc(Sp.Pt.ls(pt), Sv.Val.word(v, a)), SpQ.Pt.state(own9, pt), gs),
    LtQ0.run.one(own9, n, False{}, Sl.Test.first(c), Sp.Pt.loc(pt), Own9.Split.code(pt, d), Sl.Ins.stuck(), Nt.Wds.snoc(Sp.Pt.ls(pt), w), Sp.Pt.h(pt), gs, w, Own9Q0Tz.get.new(own9, top9, x, room, pt, at, w, Sp.Pt.h(pt)),
      Own9.first.not(c, w, Sv.word.sort(v, a, term), (%no : {Nt.Test.run(Nt.Test.is_pair{}, w, Nt.Wd.none{}) == Some{_} : Maybe<&2, Bool>}; Sv.test.pair(v, a, Nt.Wd.none{}, term)))),
    St9Q0Tz.ends.halt(own9, top9, gs, x, Sn.Code.steps(x), 1n, n, Nt.Wds.snoc(Sp.Pt.ls(pt), w), Sp.Pt.h(pt), gs))

def pair.on(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), v: Fl.Val, +x: Ss.Fix, +n: Nat, +c: Bool, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, room), +a: Sv.Ad, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +holds: SsQ.Here.holds(own9, Sp.Pt.h(pt), Re.Tree.of(v), Sv.Val.word(v, a)), ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) -> Ss9Q0Tz.Ends(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Fl.Step.split(c, Fl.Val.pair(v), d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Lg.run(n, Own9.Split.ins(pt, c, d), Nt.Wds.snoc(Sp.Pt.ls(pt), Sv.Val.word(v, a)), SpQ.Pt.state(own9, pt), gs)):
  Fv.val.at.f(3n, Gc.And(Maybe<&2, Fl.Two>, Bool), v, u => (Fl.Val.pair(u), Ss.Is.pair(u)), _ => (None{}, False{}),
    u => p => @+t0: Ss.T(Fl.Val.is_term(u)) -> @+g0: Ss.T(Re.Val.is_good(u, Re.Place.value{})) -> @+hl: SsQ.Here.holds(own9, Sp.Pt.h(pt), Re.Tree.of(u), Sv.Val.word(u, a)) -> (Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) -> @+e0: {Ss.Is.pair(u) == Sh.snd(Maybe<&2, Fl.Two>, Bool, p) : Bool} -> Ss9Q0Tz.Ends(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Fl.Step.split(c, Sh.fst(Maybe<&2, Fl.Two>, Bool, p), d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Lg.run(n, Own9.Split.ins(pt, c, d), Nt.Wds.snoc(Sp.Pt.ls(pt), Sv.Val.word(u, a)), SpQ.Pt.state(own9, pt), gs)),
    u => t0 => _ => _ => _ => e0 => pair.no(own9, top9, gs, x, n, c, d, room, pt, at, u, a, t0, e0), {==},
    q1 => a1 => b1 => _ => g0 => hl => ih0 => _ =>
      split.run(own9, top9, gs, x, n, c, d, pt, q1, a1, b1, Sp.Pt.h(pt), Sv.Val.word(Fl.Val.tup{q1, a1, b1}, a), Own9Q0Tz.get.new(own9, top9, x, room, pt, at, Sv.Val.word(Fl.Val.tup{q1, a1, b1}, a), Sp.Pt.h(pt)), hl, pair.point(own9, top9, gs, x, n, d, 0n, room, pt, at, q1, a1, b1, Sp.Pt.h(pt), SaQ0Tz.at.live(own9, top9, x, room, pt, at), ShQ.after.refl(own9, Sp.Pt.h(pt)), Sv.Val.word(Fl.Val.tup{q1, a1, b1}, a), hl, Own9.two.of(q1, a1, b1, g0), ih0)))(term, good, holds, ih, {==})

def pair.given(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +x: Ss.Fix, +n: Nat, +c: Bool, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, room), +v: Fl.Val, +a: Sv.Ad, term: Ss.T(Fl.Val.is_term(v)), given: StQ.Given(own9, pt, b, v, a), ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) -> Ss9Q0Tz.Ends(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Fl.Step.split(c, Fl.Val.pair(v), d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Sn9Q0.Pt.run(own9, gs, x, pt, n, Nt.Ins.let{Sp.Pt.exp(pt, b), Own9.Split.ins(pt, c, d)})):
  match given:
    case Tuple{good, Tuple{g, holds}}:
      St9Q0Tz.ends.same(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Fl.Step.split(c, Fl.Val.pair(v), d, Sp.Pt.e(pt), Sp.Pt.fs(pt)), Sn9Q0.Pt.run(own9, gs, x, pt, n, Nt.Ins.let{Sp.Pt.exp(pt, b), Own9.Split.ins(pt, c, d)}), Lg.run(n, Own9.Split.ins(pt, c, d), Nt.Wds.snoc(Sp.Pt.ls(pt), Sv.Val.word(v, a)), SpQ.Pt.state(own9, pt), gs), Lr0.run.let(n, Sp.Pt.exp(pt, b), Own9.Split.ins(pt, c, d), Sp.Pt.ls(pt), SpQ.Pt.state(own9, pt), gs, Sv.Val.word(v, a), g),
        pair.on(own9, top9, gs, v, x, n, c, d, room, pt, at, a, term, good, holds, ih))

def sim.pair(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +c: Bool, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +p: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, p, room), +fits: Ss.T(Fl.Atom.fits(b)), ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) -> Sn9Q0Tz.Sim(own9, top9, gs, x, n, Fl.Code.pair{c, b, d}, p):
  +s = {Fl.State{Fl.Code.pair{c, b, d}, Sp.Pt.e(p), Sp.Pt.fs(p)} : Fl.State}
  St9Q0Tz.ends.with(own9, top9, gs, Sp.Pt.h(p), x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Sl.Code.gen(d, Sl.Env.with(Sl.Exp.loads(2n, Sp.Pt.n(p), 0n), Sp.Pt.env(p)), Sp.Pt.k(p), 1n+Sp.Pt.n(p)), 0n, i => Nt.Ins.let{Sp.Pt.exp(p, b), Nt.Ins.if{Sl.Test.first(c), Sp.Pt.loc(p), Sl.Exp.any(), i, Sl.Ins.stuck()}}, Sp.Pt.ls(p), SpQ.Pt.state(own9, p), gs,
    St9Q0Tz.with.one(own9, top9, gs, Sp.Pt.h(p), x, fine, Sn.Code.steps(x), 1n, n, p, room, at, b, fits, s, {==}, v => Fl.Step.split(c, Fl.Val.pair(v), d, Sp.Pt.e(p), Sp.Pt.fs(p)), Sn9Q0.Pt.run(own9, gs, x, p, n, Nt.Ins.let{Sp.Pt.exp(p, b), Nt.Ins.if{Sl.Test.first(c), Sp.Pt.loc(p), Sl.Exp.any(), Sn.Gen.code(Sl.Code.gen(d, Sl.Env.with(Sl.Exp.loads(2n, Sp.Pt.n(p), 0n), Sp.Pt.env(p)), Sp.Pt.k(p), 1n+Sp.Pt.n(p))), Sl.Ins.stuck()}}),
      Sn.one.step(Sp.Pt.val(p, b), Ss.Fix.bs(x), s, v => Fl.Step.split(c, Fl.Val.pair(v), d, Sp.Pt.e(p), Sp.Pt.fs(p)), {==}, {==}),
      +v => +a => ev => term => given => pair.given(own9, top9, gs, x, n, c, b, d, room, p, at, v, a, term, given, ih)))
