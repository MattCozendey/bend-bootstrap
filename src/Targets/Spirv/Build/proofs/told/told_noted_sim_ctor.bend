# sim_ctor.bend, for an engine that may refuse. Made by handover/inside/told_alone.py

import Base
import ./told_noted_own_sim_pt.bend as SpQ0Tz
import ./told_noted_sim_end.bend as Sn9Q0Tz
import ./told_noted_sim_op.bend as So9Q0Tz
import ../../../../shared/roles/proofs/closed.bend as Cl
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Shared/proofs/nums.bend as Nu
import ../../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/sim_ctor.bend as Own9
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Select/proofs/sim_atoms.bend as Sa
import ../../../../../Compiler/Select/proofs/own/sim_atoms.bend as SaQ
import ../../../../../Compiler/Select/proofs/sim_end.bend as Sn
import ../../../../../Compiler/Select/proofs/sim_pt.bend as Sp
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../lane_tops.bend as Tp
import ./told_own_sim_spec.bend as SsQTz
import ./told_noted_sim_test.bend as St9Q0Tz
import ../noted/sim_ctor.bend as MeTz
import ./told_noted_sim_atoms.bend as Sa9Q0Tz
import ../../../../../Compiler/Native/proofs/leg.bend as Leg
import ../../../../../Compiler/Native/proofs/logged.bend as Lg
import ../../../../../Compiler/Select/proofs/leg_run.bend as Lr
import ../noted/proofs_leg_run.bend as Lr0
import ../lane/since.bend as NwQ
import ../../../../../Compiler/Select/proofs/own/sim_ctor.bend as Own9Q
import ../../../../../Compiler/Select/impl.bend as Sl
import ../noted/sim_end.bend as Sn9Q0
import ../../../../../Compiler/Select/proofs/own/sim_pt.bend as SpQ
import ../lane/sim_spec.bend as Ss9Q
import ./told_lane_since.bend as NwQTz
import ../../../../shared/roles/proofs/any/fine.bend as Hv
import ../../../../shared/roles/proofs/any/sim_spec.bend as Ss9
import ./told_noted_own_sim_atoms.bend as SaQ0Tz
import ./told_lane_sim_spec.bend as Ss9QTz
import ../../../../../Compiler/Select/proofs/sim_run.bend as Sr
import ../../../../../Compiler/Select/proofs/own/sim_op.bend as SoQ
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Select/proofs/own/sim_call.bend as ScQ
import ../../../../../Compiler/Select/proofs/own/sim_end.bend as SnQ
import ../../../../../Compiler/Select/proofs/sim_val.bend as Sv
import ../../../../../Compiler/Flow/proofs/view.bend as Vf
import ../../../../../Shared/shared.bend as Sd
import ../../../../../Compiler/Select/proofs/own/sim_two.bend as SwQ
import ../../../../../Program/impl.bend as Pg
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Select/proofs/own/sim_test.bend as StQ
import ./told_noted_own_sim_end.bend as SnQ0Tz
import ../../../../../Compiler/Select/proofs/sim_op.bend as So
import ./told_noted_sim_make.bend as Mk9Q0Tz
import ../../../../../Compiler/Select/proofs/sim_make.bend as Mk
import ./told_noted_sim_call.bend as Sc9Q0Tz

def plain.go(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +k0: List<&2, Word(8n)>, +as: List<&2, Fl.Atom>, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(List.length(&2, Fl.Atom, as), room)), +vs: Fl.Val, +len: {Fl.Val.length(vs) == List.length(&2, Fl.Atom, as) : Nat},
  +low: Ss.T(Nat.is_lt(0n, List.length(&2, Fl.Atom, as))), +high: Ss.T(Nat.is_lt(List.length(&2, Fl.Atom, as), Nu.n16())), +terms: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), w: SaQ.Atoms.word(own9, pt, as, vs), ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) ->
  Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, Fl.Val.ctor{k0, vs}, Nt.Ins.cell{Nt.Cell.ctor{k0, List.length(&2, Nt.Exp, Sp.Pt.exps(pt, as))}, Sp.Pt.exps(pt, as), Sn.Pt.bind(pt, d)}):
  match w:
    case Tuple{+good, Tuple{+ws, Tuple{g, +all}}}:
      +lw = Equal.trans(Nat, Nv.Wds.length(ws), Fl.Val.length(vs), List.length(&2, Fl.Atom, as), SaQ.all.length(own9, Sp.Pt.h(pt), vs, ws, good, all), len)
      +le = Sa.exps.length(as, Sp.Pt.env(pt))
      So9Q0Tz.cell.op(own9, top9, gs, x, fine, n, d, List.length(&2, Fl.Atom, as), room, pt, at, Fl.Val.ctor{k0, vs}, Nt.Cell.ctor{k0, List.length(&2, Nt.Exp, Sp.Pt.exps(pt, as))}, Sp.Pt.exps(pt, as), ws, Re.Val.tree(vs, True{}), g, all, Unit{},
        Own9.ctor.shape(k0, List.length(&2, Nt.Exp, Sp.Pt.exps(pt, as)), ws, Equal.trans(Nat, List.length(&2, Nt.Exp, Sp.Pt.exps(pt, as)), List.length(&2, Fl.Atom, as), Nv.Wds.length(ws), le, Equal.sym(Nat, Nv.Wds.length(ws), List.length(&2, Fl.Atom, as), lw)),
          (%Equal.sym(Nat, Nv.Wds.length(ws), List.length(&2, Fl.Atom, as), lw) : Ss.T(Nat.is_lt(0n, _)); low), (%Equal.sym(Nat, Nv.Wds.length(ws), List.length(&2, Fl.Atom, as), lw) : Ss.T(Nat.is_lt(_, Nu.n16())); high)),
        Own9.ctor.tree(k0, vs, ws, List.length(&2, Nt.Exp, Sp.Pt.exps(pt, as)), Equal.trans(Nat, List.length(&2, Nt.Exp, Sp.Pt.exps(pt, as)), List.length(&2, Fl.Atom, as), Fl.Val.length(vs), le, Equal.sym(Nat, Fl.Val.length(vs), List.length(&2, Fl.Atom, as), len)), (%Equal.sym(Nat, Fl.Val.length(vs), List.length(&2, Fl.Atom, as), len) : Ss.T(Nat.is_lt(0n, _)); low), SaQ.all.data(own9, Sp.Pt.h(pt), vs, ws, terms, all)),
        lw, Own9.ctor.good(k0, vs, (%Equal.sym(Nat, Fl.Val.length(vs), List.length(&2, Fl.Atom, as), len) : Ss.T(Nat.is_lt(_, Nu.n16())); high), terms), ih, {==})

def box.end(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +x: Ss.Fix, +p: Nat, +k0: List<&2, Word(8n)>, +vs: Fl.Val, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(Fl.Val.length(vs), room)), +o: Nt.Test, +ex: Nt.Exp, +ey: Nt.Exp, +er: Nt.Exp, +es: List<&2, Nt.Exp>, +ws: List<&2, Nt.Wd>, t: {Nt.State.test(SpQ.Pt.state(own9, pt), o, ex, ey, Sp.Pt.ls(pt)) == Some{False{}} : Maybe<&2, Bool>}, exps: {Nt.State.exps(SpQ.Pt.state(own9, pt), es, Sp.Pt.ls(pt)) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>},
  good: Ss.T(Re.Val.is_good(Fl.Val.ctor{k0, vs}, Re.Place.value{})), ih: Sn9Q0Tz.Continue(own9, top9, gs, x, 1n+p, d, room), +w: Nt.Wd, +i: Ss.Here, g: {Ss9Q.Helper.run(own9, gs, x, p, Sl.Rt.box(Nt.Special.of(k0)), ws, Sp.Pt.h(pt)) == Nt.Res.ret{w, SsQ.Here.state(own9, i)} : Nt.Res},
  live: SsQTz.Here.live(own9, x, i), after: SsQ.Here.after(own9, Fl.Val.length(vs), Sp.Pt.h(pt), i), +holds: SsQ.Here.holds(own9, i, Re.Tree.of(Fl.Val.ctor{k0, vs}), w), since: NwQ.Since(own9, x, Sp.Pt.h(pt), i)) -> Sn9Q0Tz.Pt.goal(own9, top9, gs, x, 1n+p, d, pt, Fl.Val.ctor{k0, vs}, Nt.Ins.fix{o, ex, ey, er, Sl.Rt.box(Nt.Special.of(k0)), es, Sn.Pt.bind(pt, d)}):
  St9Q0Tz.ends.same(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, 1n+p, Sn.Pt.next(pt, d, Fl.Val.ctor{k0, vs}), Sn9Q0.Pt.run(own9, gs, x, pt, 1n+p, Nt.Ins.fix{o, ex, ey, er, Sl.Rt.box(Nt.Special.of(k0)), es, Sn.Pt.bind(pt, d)}), Lg.run(1n+p, Sn.Pt.bind(pt, d), Nt.Wds.snoc(Sp.Pt.ls(pt), w), SsQ.Here.state(own9, i), gs),
    Equal.trans(Nt.Res, Sn9Q0.Pt.run(own9, gs, x, pt, 1n+p, Nt.Ins.fix{o, ex, ey, er, Sl.Rt.box(Nt.Special.of(k0)), es, Sn.Pt.bind(pt, d)}), Leg.need(Nt.Res.ret{w, SsQ.Here.state(own9, i)}, w => s2 => Lg.run(1n+p, Sn.Pt.bind(pt, d), Nt.Wds.snoc(Sp.Pt.ls(pt), w), s2, gs)), Lg.run(1n+p, Sn.Pt.bind(pt, d), Nt.Wds.snoc(Sp.Pt.ls(pt), w), SsQ.Here.state(own9, i), gs),
      Lr0.run.fix.call(p, o, ex, ey, er, Sl.Rt.box(Nt.Special.of(k0)), es, Sn.Pt.bind(pt, d), Sp.Pt.ls(pt), SpQ.Pt.state(own9, pt), gs, ws, Nt.Res.ret{w, SsQ.Here.state(own9, i)}, t, exps, g, MeTz.box.helper(Nt.Special.of(k0))),
      Lr.need.some(w, SsQ.Here.state(own9, i), w => s2 => Lg.run(1n+p, Sn.Pt.bind(pt, d), Nt.Wds.snoc(Sp.Pt.ls(pt), w), s2, gs), Own9Q.some.word(own9, Fl.Val.ctor{k0, vs}, w, i, {==}, holds))),
    Sn9Q0Tz.ends.since(own9, top9, gs, Sp.Pt.h(pt), i, x, Sn.Code.steps(x), 1n, 1n+p, Sn.Pt.next(pt, d, Fl.Val.ctor{k0, vs}), Lg.run(1n+p, Sn.Pt.bind(pt, d), Nt.Wds.snoc(Sp.Pt.ls(pt), w), SsQ.Here.state(own9, i), gs), since, Sa9Q0Tz.bind.point(own9, top9, gs, x, 1n+p, d, Fl.Val.length(vs), room, pt, at, Fl.Val.ctor{k0, vs}, i, live, after, w, holds, good, ih)))

def box.use(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +x: Ss.Fix, +p: Nat, +k0: List<&2, Word(8n)>, +vs: Fl.Val, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(Fl.Val.length(vs), room)), +o: Nt.Test, +ex: Nt.Exp, +ey: Nt.Exp, +er: Nt.Exp, +es: List<&2, Nt.Exp>, +ws: List<&2, Nt.Wd>, t: {Nt.State.test(SpQ.Pt.state(own9, pt), o, ex, ey, Sp.Pt.ls(pt)) == Some{False{}} : Maybe<&2, Bool>}, exps: {Nt.State.exps(SpQ.Pt.state(own9, pt), es, Sp.Pt.ls(pt)) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>},
  good: Ss.T(Re.Val.is_good(Fl.Val.ctor{k0, vs}, Re.Place.value{})), ih: Sn9Q0Tz.Continue(own9, top9, gs, x, 1n+p, d, room), +ag: Hv.Fine(gs), +fine: SsQ.Fix.fine(own9, x), +here: SsQTz.Here.live(own9, x, Sp.Pt.h(pt)), +boxed: Ss.T(Ss.Box.is(Nt.Special.of(k0))), r: SsQTz.Gives(own9, x, Fl.Val.length(vs), Sp.Pt.h(pt), Re.Tree.of(Fl.Val.ctor{k0, vs}), Ss9Q.Helper.run(own9, gs, x, p, Sl.Rt.box(Nt.Special.of(k0)), ws, Sp.Pt.h(pt)))) ->
  Sn9Q0Tz.Pt.goal(own9, top9, gs, x, 1n+p, d, pt, Fl.Val.ctor{k0, vs}, Nt.Ins.fix{o, ex, ey, er, Sl.Rt.box(Nt.Special.of(k0)), es, Sn.Pt.bind(pt, d)}):
  match r:
    case Tuple{+w, Tuple{+i, Tuple{+g, Tuple{live, Tuple{+after, holds}}}}}:
      box.end(own9, top9, gs, x, p, k0, vs, d, room, pt, at, o, ex, ey, er, es, ws, t, exps, good, ih, w, i, g, live, after, holds, NwQ.one(own9, x, Fl.Val.length(vs), Sp.Pt.h(pt), i, after, NwQTz.helper(own9, gs, ag, x, fine, Sp.Pt.h(pt), here, p, Sl.Rt.box(Nt.Special.of(k0)), Ss9.box.in(Nt.Special.of(k0), boxed), ws, w, i, g)))

def box.go(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +ag: Hv.Fine(gs), n: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +k0: List<&2, Word(8n)>, +vs: Fl.Val, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(Fl.Val.length(vs), room)), +o: Nt.Test, +ex: Nt.Exp, +ey: Nt.Exp, +er: Nt.Exp, +es: List<&2, Nt.Exp>, +ws: List<&2, Nt.Wd>, +t: {Nt.State.test(SpQ.Pt.state(own9, pt), o, ex, ey, Sp.Pt.ls(pt)) == Some{False{}} : Maybe<&2, Bool>}, exps: {Nt.State.exps(SpQ.Pt.state(own9, pt), es, Sp.Pt.ls(pt)) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>},
  +all: SsQ.Here.all(own9, Sp.Pt.h(pt), Re.Val.tree(vs, True{}), ws), +boxed: Ss.T(Ss.Box.is(Nt.Special.of(k0))), +count: {Fl.Val.length(vs) == Ss.Box.takes(Nt.Special.of(k0)) : Nat}, +terms: Ss.T(Re.Val.is_good(vs, Re.Place.fields{})), good: Ss.T(Re.Val.is_good(Fl.Val.ctor{k0, vs}, Re.Place.value{})), ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) ->
  Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, Fl.Val.ctor{k0, vs}, Nt.Ins.fix{o, ex, ey, er, Sl.Rt.box(Nt.Special.of(k0)), es, Sn.Pt.bind(pt, d)}):
  match n:
    case 0n:
      Sn9Q0Tz.ends.more(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, 0n, Sn.Pt.next(pt, d, Fl.Val.ctor{k0, vs}), Sn9Q0.Pt.run(own9, gs, x, pt, 0n, Nt.Ins.fix{o, ex, ey, er, Sl.Rt.box(Nt.Special.of(k0)), es, Sn.Pt.bind(pt, d)}),
        Sr.res.fix(Nt.State.test(SpQ.Pt.state(own9, pt), o, ex, ey, Sp.Pt.ls(pt)), False{}, Nt.State.exp(SpQ.Pt.state(own9, pt), er, Sp.Pt.ls(pt)), w => Lg.run(0n, Sn.Pt.bind(pt, d), Nt.Wds.snoc(Sp.Pt.ls(pt), w), SpQ.Pt.state(own9, pt), gs), u => Nt.Res.more{}, t), {==})
    case 1n+(+p):
      box.use(own9, top9, gs, x, p, k0, vs, d, room, pt, at, o, ex, ey, er, es, ws, t, exps, good, ih, ag, fine, SaQ0Tz.at.live(own9, top9, x, Nat.add(Fl.Val.length(vs), room), pt, at), boxed, Ss9QTz.box(own9, gs, ag, x, fine, Sp.Pt.h(pt), SaQ0Tz.at.live(own9, top9, x, Nat.add(Fl.Val.length(vs), room), pt, at), k0, vs, boxed, count, SaQ0Tz.at.room(own9, top9, x, Fl.Val.length(vs), room, pt, at, Own9.takes.some(Nt.Special.of(k0), Fl.Val.length(vs), count)), terms, ws, all, p))

def fix.num(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +x: Ss.Fix, +n: Nat, +d: Fl.Code, +a: Nat, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(a, room)), +v: Fl.Val, +flat: Ss.T(Fl.Val.is_flat(v)), +o: Nt.Test, +ex: Nt.Exp, +ey: Nt.Exp, +er: Nt.Exp, +u0: Nat, +es: List<&2, Nt.Exp>,
  t: {Nt.State.test(SpQ.Pt.state(own9, pt), o, ex, ey, Sp.Pt.ls(pt)) == Some{True{}} : Maybe<&2, Bool>}, g: {Nt.State.exp(SpQ.Pt.state(own9, pt), er, Sp.Pt.ls(pt)) == Some{Sl.Wd.of(v)} : Maybe<&2, Nt.Wd>}, ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) -> Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, v, Nt.Ins.fix{o, ex, ey, er, u0, es, Sn.Pt.bind(pt, d)}):
  St9Q0Tz.ends.same(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Sn.Pt.next(pt, d, v), Sn9Q0.Pt.run(own9, gs, x, pt, n, Nt.Ins.fix{o, ex, ey, er, u0, es, Sn.Pt.bind(pt, d)}), Lg.run(n, Sn.Pt.bind(pt, d), Nt.Wds.snoc(Sp.Pt.ls(pt), Sl.Wd.of(v)), SpQ.Pt.state(own9, pt), gs),
    Lr0.run.fix.has(n, o, ex, ey, er, u0, es, Sn.Pt.bind(pt, d), Sp.Pt.ls(pt), SpQ.Pt.state(own9, pt), gs, Sl.Wd.of(v), t, g),
    Sa9Q0Tz.bind.point(own9, top9, gs, x, n, d, a, room, pt, at, v, Sp.Pt.h(pt), SaQ0Tz.at.live(own9, top9, x, Nat.add(a, room), pt, at), SoQ.after.same(own9, a, Sp.Pt.h(pt)), Sl.Wd.of(v), SpQ.flat.holds(own9, v, Sp.Pt.h(pt), flat), Sp.flat.good(v, flat), ih))

def succ.box(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +u: Fl.Val, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +k0: List<&2, Word(8n)>, +es: {Nt.Special.of(k0) == Nt.Special.succ{} : Nt.Special}, +a: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(1n, room)), +i: Sv.Ad, +term: Ss.T(Fl.Val.is_term(u)), +good: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +g: {SpQ.Pt.eval(own9, pt, a) == Some{Sv.Val.word(u, i)} : Maybe<&2, Nt.Wd>}, +holds: SsQ.Here.holds(own9, Sp.Pt.h(pt), Re.Tree.of(u), Sv.Val.word(u, i)), no: {Sv.Is.small(u) == False{} : Bool}, ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) -> Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, Fl.Val.ctor{k0, Fl.Val.con{u, Fl.Val.nil{}}}, Sl.Ctor.special(Nt.Special.succ{}, k0, [Sp.Pt.exp(pt, a)], Sn.Pt.bind(pt, d))):
  %es : Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, Fl.Val.ctor{k0, Fl.Val.con{u, Fl.Val.nil{}}}, Nt.Ins.fix{Nt.Test.small{}, Sp.Pt.exp(pt, a), Sl.Exp.any(), Nt.Exp.op{Nt.Op.succ{}, Sp.Pt.exp(pt, a), Sl.Exp.any()}, Sl.Rt.box(_), [Sp.Pt.exp(pt, a)], Sn.Pt.bind(pt, d)})
  box.go(own9, top9, gs, ag, n, x, fine, k0, Fl.Val.con{u, Fl.Val.nil{}}, d, room, pt, at, Nt.Test.small{}, Sp.Pt.exp(pt, a), Sl.Exp.any(), Nt.Exp.op{Nt.Op.succ{}, Sp.Pt.exp(pt, a), Sl.Exp.any()}, [Sp.Pt.exp(pt, a)], [Sv.Val.word(u, i)],
    SnQ.test.one(own9, Sp.Pt.h(pt), Nt.Test.small{}, Sp.Pt.exp(pt, a), Sp.Pt.ls(pt), Sv.Val.word(u, i), False{}, g, (%no : {Nt.Test.run(Nt.Test.small{}, Sv.Val.word(u, i), Nt.Wd.none{}) == Some{_} : Maybe<&2, Bool>}; Sv.test.small(u, i, Nt.Wd.none{}, term))),
    ScQ.exps.one(own9, Sp.Pt.h(pt), Sp.Pt.exp(pt, a), Sp.Pt.ls(pt), Sv.Val.word(u, i), g), SaQ.all.con(own9, Sp.Pt.h(pt), Re.Tree.of(u), Gc.Tree.nil{}, Sv.Val.word(u, i), Nil{}, holds, Own9Q.all.nil(own9, Sp.Pt.h(pt))),
    (%Equal.sym(Nt.Special, Nt.Special.of(k0), Nt.Special.succ{}, es) : Ss.T(Ss.Box.is(_)); {==}), (%Equal.sym(Nt.Special, Nt.Special.of(k0), Nt.Special.succ{}, es) : {1n == Ss.Box.takes(_) : Nat}; {==}),
    Own9.one.good(u, term, good), Own9.ctor.good(k0, Fl.Val.con{u, Fl.Val.nil{}}, {==}, Own9.one.good(u, term, good)), ih)

def succ.nat(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +ag: Hv.Fine(gs), b: Bool, +n1: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +k0: List<&2, Word(8n)>, +es: {Nt.Special.of(k0) == Nt.Special.succ{} : Nt.Special}, +a: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(1n, room)), +i: Sv.Ad, +eb: {Nt.Nat.is_top(n1) == b : Bool}, +term: Ss.T(Fl.Val.is_term(Fl.Val.nat{n1})), +good: Ss.T(Re.Val.is_good(Fl.Val.nat{n1}, Re.Place.value{})), +g: {SpQ.Pt.eval(own9, pt, a) == Some{Sv.Val.word(Fl.Val.nat{n1}, i)} : Maybe<&2, Nt.Wd>}, +holds: SsQ.Here.holds(own9, Sp.Pt.h(pt), Re.Tree.of(Fl.Val.nat{n1}), Sv.Val.word(Fl.Val.nat{n1}, i)), ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) -> Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, Fl.Val.pack.of(Nt.Special.succ{}, k0, Fl.Val.con{Fl.Val.nat{n1}, Fl.Val.nil{}}), Sl.Ctor.special(Nt.Special.succ{}, k0, [Sp.Pt.exp(pt, a)], Sn.Pt.bind(pt, d))):
  match b:
    case False{}:
      +more = Own9.top.false(Nt.Nat.fits(n1), Nt.Nat.fits(1n+n1), good, eb)
      %Equal.sym(Bool, Nt.Nat.is_top(n1), False{}, eb) : Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, Fl.Pack.nat(_, n1, k0, Fl.Val.con{Fl.Val.nat{n1}, Fl.Val.nil{}}), Sl.Ctor.special(Nt.Special.succ{}, k0, [Sp.Pt.exp(pt, a)], Sn.Pt.bind(pt, d)))
      fix.num(own9, top9, gs, x, n, d, 1n, room, pt, at, Fl.Val.nat{1n+n1}, more, Nt.Test.small{}, Sp.Pt.exp(pt, a), Sl.Exp.any(), Nt.Exp.op{Nt.Op.succ{}, Sp.Pt.exp(pt, a), Sl.Exp.any()}, Sl.Rt.box(Nt.Special.succ{}), [Sp.Pt.exp(pt, a)],
        SnQ.test.one(own9, Sp.Pt.h(pt), Nt.Test.small{}, Sp.Pt.exp(pt, a), Sp.Pt.ls(pt), Nt.Wd.nat{n1}, True{}, g, (%Equal.sym(Bool, Nt.Nat.is_top(n1), False{}, eb) : {Some{Bool.not(_)} == Some{True{}} : Maybe<&2, Bool>}; {==})),
        SoQ.op.one(own9, Sp.Pt.h(pt), Nt.Op.succ{}, Sp.Pt.exp(pt, a), Sp.Pt.ls(pt), Nt.Wd.nat{n1}, Some{Nt.Wd.nat{1n+n1}}, g, (%Equal.sym(Bool, Nt.Nat.fits(1n+n1), True{}, more) : {Nt.Op.fit(_, Nt.Wd.nat{1n+n1}) == Some{Nt.Wd.nat{1n+n1}} : Maybe<&2, Nt.Wd>}; {==})), ih)
    case True{}:
      %Equal.sym(Bool, Nt.Nat.is_top(n1), True{}, eb) : Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, Fl.Pack.nat(_, n1, k0, Fl.Val.con{Fl.Val.nat{n1}, Fl.Val.nil{}}), Sl.Ctor.special(Nt.Special.succ{}, k0, [Sp.Pt.exp(pt, a)], Sn.Pt.bind(pt, d)))
      succ.box(own9, top9, gs, ag, Fl.Val.nat{n1}, x, fine, n, k0, es, a, d, room, pt, at, i, term, good, g, holds, (%Equal.sym(Bool, Nt.Nat.is_top(n1), True{}, eb) : {Bool.not(_) == False{} : Bool}; {==}), ih)

def succ.go(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +ag: Hv.Fine(gs), u: Fl.Val, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +k0: List<&2, Word(8n)>, +es: {Nt.Special.of(k0) == Nt.Special.succ{} : Nt.Special}, +a: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(1n, room)), +i: Sv.Ad, +term: Ss.T(Fl.Val.is_term(u)), +good: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +g: {SpQ.Pt.eval(own9, pt, a) == Some{Sv.Val.word(u, i)} : Maybe<&2, Nt.Wd>}, +holds: SsQ.Here.holds(own9, Sp.Pt.h(pt), Re.Tree.of(u), Sv.Val.word(u, i)), ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) -> Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, Fl.Val.pack.of(Nt.Special.succ{}, k0, Fl.Val.con{u, Fl.Val.nil{}}), Sl.Ctor.special(Nt.Special.succ{}, k0, [Sp.Pt.exp(pt, a)], Sn.Pt.bind(pt, d))):
  Vf.val.at.f(5n, Own9.PackB, u,
    w => Own9.PackB{Fl.Val.pack.of(Nt.Special.succ{}, k0, Fl.Val.con{w, Fl.Val.nil{}}), Sv.Is.small(w)},
    w => Own9.PackB{Fl.Val.ctor{k0, Fl.Val.con{w, Fl.Val.nil{}}}, False{}},
    w => r => @+t0: Ss.T(Fl.Val.is_term(w)) -> @+g0: Ss.T(Re.Val.is_good(w, Re.Place.value{})) -> @+e0: {SpQ.Pt.eval(own9, pt, a) == Some{Sv.Val.word(w, i)} : Maybe<&2, Nt.Wd>} -> @+h0: SsQ.Here.holds(own9, Sp.Pt.h(pt), Re.Tree.of(w), Sv.Val.word(w, i)) -> {Own9.PackB.fl(r) == Sv.Is.small(w) : Bool} -> (Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) ->
      Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, Own9.PackB.val(r), Sl.Ctor.special(Nt.Special.succ{}, k0, [Sp.Pt.exp(pt, a)], Sn.Pt.bind(pt, d))),
    w => t0 => g0 => e0 => h0 => fl => ih0 => succ.box(own9, top9, gs, ag, w, x, fine, n, k0, es, a, d, room, pt, at, i, t0, g0, e0, h0, Equal.sym(Bool, False{}, Sv.Is.small(w), fl), ih0),
    {==},
    n1 => t0 => g0 => e0 => h0 => _ => ih0 => succ.nat(own9, top9, gs, ag, Nt.Nat.is_top(n1), n1, x, fine, n, k0, es, a, d, room, pt, at, i, {==}, t0, g0, e0, h0, ih0))(term, good, g, holds, {==}, ih)

def u32.box(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +u: Fl.Val, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +k0: List<&2, Word(8n)>, +es: {Nt.Special.of(k0) == Nt.Special.u32{} : Nt.Special}, +a: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(1n, room)), +i: Sv.Ad, +term: Ss.T(Fl.Val.is_term(u)), +good: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +g: {SpQ.Pt.eval(own9, pt, a) == Some{Sv.Val.word(u, i)} : Maybe<&2, Nt.Wd>}, +holds: SsQ.Here.holds(own9, Sp.Pt.h(pt), Re.Tree.of(u), Sv.Val.word(u, i)), no: {Fl.Val.is_num(Nt.Num.word{Nu.n32()}, u) == False{} : Bool}, ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) -> Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, Fl.Val.ctor{k0, Fl.Val.con{u, Fl.Val.nil{}}}, Sl.Ctor.special(Nt.Special.u32{}, k0, [Sp.Pt.exp(pt, a)], Sn.Pt.bind(pt, d))):
  %es : Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, Fl.Val.ctor{k0, Fl.Val.con{u, Fl.Val.nil{}}}, Nt.Ins.fix{Nt.Test.num{Nt.Num.word{Nu.n32()}}, Sp.Pt.exp(pt, a), Sl.Exp.any(), Nt.Exp.op{Nt.Op.to_u32{}, Sp.Pt.exp(pt, a), Sl.Exp.any()}, Sl.Rt.box(_), [Sp.Pt.exp(pt, a)], Sn.Pt.bind(pt, d)})
  box.go(own9, top9, gs, ag, n, x, fine, k0, Fl.Val.con{u, Fl.Val.nil{}}, d, room, pt, at, Nt.Test.num{Nt.Num.word{Nu.n32()}}, Sp.Pt.exp(pt, a), Sl.Exp.any(), Nt.Exp.op{Nt.Op.to_u32{}, Sp.Pt.exp(pt, a), Sl.Exp.any()}, [Sp.Pt.exp(pt, a)], [Sv.Val.word(u, i)],
    SnQ.test.one(own9, Sp.Pt.h(pt), Nt.Test.num{Nt.Num.word{Nu.n32()}}, Sp.Pt.exp(pt, a), Sp.Pt.ls(pt), Sv.Val.word(u, i), False{}, g, (%no : {Nt.Test.run(Nt.Test.num{Nt.Num.word{Nu.n32()}}, Sv.Val.word(u, i), Nt.Wd.none{}) == Some{_} : Maybe<&2, Bool>}; Sv.test.num(u, Nt.Num.word{Nu.n32()}, i, Nt.Wd.none{}, term))),
    ScQ.exps.one(own9, Sp.Pt.h(pt), Sp.Pt.exp(pt, a), Sp.Pt.ls(pt), Sv.Val.word(u, i), g), SaQ.all.con(own9, Sp.Pt.h(pt), Re.Tree.of(u), Gc.Tree.nil{}, Sv.Val.word(u, i), Nil{}, holds, Own9Q.all.nil(own9, Sp.Pt.h(pt))),
    (%Equal.sym(Nt.Special, Nt.Special.of(k0), Nt.Special.u32{}, es) : Ss.T(Ss.Box.is(_)); {==}), (%Equal.sym(Nt.Special, Nt.Special.of(k0), Nt.Special.u32{}, es) : {1n == Ss.Box.takes(_) : Nat}; {==}),
    Own9.one.good(u, term, good), Own9.ctor.good(k0, Fl.Val.con{u, Fl.Val.nil{}}, {==}, Own9.one.good(u, term, good)), ih)

def u32.full(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +w1: Word(Nu.n32()), +x: Ss.Fix, +n: Nat, +k0: List<&2, Word(8n)>, +a: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(1n, room)), +i: Sv.Ad, +g: {SpQ.Pt.eval(own9, pt, a) == Some{Sv.Val.word(Fl.Val.word{Nu.n32(), w1}, i)} : Maybe<&2, Nt.Wd>}, ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) -> Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, Fl.Val.u32{U32{w1}}, Sl.Ctor.special(Nt.Special.u32{}, k0, [Sp.Pt.exp(pt, a)], Sn.Pt.bind(pt, d))):
  fix.num(own9, top9, gs, x, n, d, 1n, room, pt, at, Fl.Val.u32{U32{w1}}, {==}, Nt.Test.num{Nt.Num.word{Nu.n32()}}, Sp.Pt.exp(pt, a), Sl.Exp.any(), Nt.Exp.op{Nt.Op.to_u32{}, Sp.Pt.exp(pt, a), Sl.Exp.any()}, Sl.Rt.box(Nt.Special.u32{}), [Sp.Pt.exp(pt, a)],
    SnQ.test.one(own9, Sp.Pt.h(pt), Nt.Test.num{Nt.Num.word{Nu.n32()}}, Sp.Pt.exp(pt, a), Sp.Pt.ls(pt), Nt.Wd.word{Nu.n32(), w1}, True{}, g, {==}),
    SoQ.op.one(own9, Sp.Pt.h(pt), Nt.Op.to_u32{}, Sp.Pt.exp(pt, a), Sp.Pt.ls(pt), Nt.Wd.word{Nu.n32(), w1}, Some{Nt.Wd.u32{w1}}, g, (%Equal.sym(Word(Nu.n32()), Sd.Word.resize(Nu.n32(), Nu.n32(), w1), w1, Own9.resize.same(Nu.n32(), w1)) : {Some{Nt.Wd.u32{_}} == Some{Nt.Wd.u32{w1}} : Maybe<&2, Nt.Wd>}; {==})), ih)

def u32.word(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +ag: Hv.Fine(gs), n1: Nat, +w1: Word(n1), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +k0: List<&2, Word(8n)>, +es: {Nt.Special.of(k0) == Nt.Special.u32{} : Nt.Special}, +a: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(1n, room)), +i: Sv.Ad, +term: Ss.T(Fl.Val.is_term(Fl.Val.word{n1, w1})), +good: Ss.T(Re.Val.is_good(Fl.Val.word{n1, w1}, Re.Place.value{})), +g: {SpQ.Pt.eval(own9, pt, a) == Some{Sv.Val.word(Fl.Val.word{n1, w1}, i)} : Maybe<&2, Nt.Wd>}, +holds: SsQ.Here.holds(own9, Sp.Pt.h(pt), Re.Tree.of(Fl.Val.word{n1, w1}), Sv.Val.word(Fl.Val.word{n1, w1}, i)), ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) -> Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, Fl.Pack.u32(n1, w1, k0, Fl.Val.con{Fl.Val.word{n1, w1}, Fl.Val.nil{}}), Sl.Ctor.special(Nt.Special.u32{}, k0, [Sp.Pt.exp(pt, a)], Sn.Pt.bind(pt, d))):
  Vf.pack.u32.elim(n1, w1, k0, m0 => u0 => Fl.Val.con{Fl.Val.word{m0, u0}, Fl.Val.nil{}},
    m0 => u0 => r => @+t0: Ss.T(Fl.Val.is_term(Fl.Val.word{m0, u0})) -> @+g0: Ss.T(Re.Val.is_good(Fl.Val.word{m0, u0}, Re.Place.value{})) -> @+e0: {SpQ.Pt.eval(own9, pt, a) == Some{Sv.Val.word(Fl.Val.word{m0, u0}, i)} : Maybe<&2, Nt.Wd>} -> @+h0: SsQ.Here.holds(own9, Sp.Pt.h(pt), Re.Tree.of(Fl.Val.word{m0, u0}), Sv.Val.word(Fl.Val.word{m0, u0}, i)) -> (Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) ->
      Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, r, Sl.Ctor.special(Nt.Special.u32{}, k0, [Sp.Pt.exp(pt, a)], Sn.Pt.bind(pt, d))),
    u0 => t0 => g0 => e0 => h0 => ih0 => u32.full(own9, top9, gs, u0, x, n, k0, a, d, room, pt, at, i, e0, ih0),
    m0 => u0 => ne => t0 => g0 => e0 => h0 => ih0 => u32.box(own9, top9, gs, ag, Fl.Val.word{m0, u0}, x, fine, n, k0, es, a, d, room, pt, at, i, t0, g0, e0, h0, ne, ih0))(term, good, g, holds, ih)

def u32.go(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +ag: Hv.Fine(gs), u: Fl.Val, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +k0: List<&2, Word(8n)>, +es: {Nt.Special.of(k0) == Nt.Special.u32{} : Nt.Special}, +a: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(1n, room)), +i: Sv.Ad, +term: Ss.T(Fl.Val.is_term(u)), +good: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +g: {SpQ.Pt.eval(own9, pt, a) == Some{Sv.Val.word(u, i)} : Maybe<&2, Nt.Wd>}, +holds: SsQ.Here.holds(own9, Sp.Pt.h(pt), Re.Tree.of(u), Sv.Val.word(u, i)), ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) -> Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, Fl.Val.pack.of(Nt.Special.u32{}, k0, Fl.Val.con{u, Fl.Val.nil{}}), Sl.Ctor.special(Nt.Special.u32{}, k0, [Sp.Pt.exp(pt, a)], Sn.Pt.bind(pt, d))):
  Vf.val.at.f(7n, Own9.PackB, u,
    w => Own9.PackB{Fl.Val.pack.of(Nt.Special.u32{}, k0, Fl.Val.con{w, Fl.Val.nil{}}), Fl.Val.is_num(Nt.Num.word{Nu.n32()}, w)},
    w => Own9.PackB{Fl.Val.ctor{k0, Fl.Val.con{w, Fl.Val.nil{}}}, False{}},
    w => r => @+t0: Ss.T(Fl.Val.is_term(w)) -> @+g0: Ss.T(Re.Val.is_good(w, Re.Place.value{})) -> @+e0: {SpQ.Pt.eval(own9, pt, a) == Some{Sv.Val.word(w, i)} : Maybe<&2, Nt.Wd>} -> @+h0: SsQ.Here.holds(own9, Sp.Pt.h(pt), Re.Tree.of(w), Sv.Val.word(w, i)) -> {Own9.PackB.fl(r) == Fl.Val.is_num(Nt.Num.word{Nu.n32()}, w) : Bool} -> (Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) ->
      Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, Own9.PackB.val(r), Sl.Ctor.special(Nt.Special.u32{}, k0, [Sp.Pt.exp(pt, a)], Sn.Pt.bind(pt, d))),
    w => t0 => g0 => e0 => h0 => fl => ih0 => u32.box(own9, top9, gs, ag, w, x, fine, n, k0, es, a, d, room, pt, at, i, t0, g0, e0, h0, Equal.sym(Bool, False{}, Fl.Val.is_num(Nt.Num.word{Nu.n32()}, w), fl), ih0),
    {==},
    n1 => w1 => t0 => g0 => e0 => h0 => _ => ih0 => u32.word(own9, top9, gs, ag, n1, w1, x, fine, n, k0, es, a, d, room, pt, at, i, t0, g0, e0, h0, ih0))(term, good, g, holds, {==}, ih)

def wcon.box(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +u: Fl.Val, +v: Fl.Val, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +k0: List<&2, Word(8n)>, +es: {Nt.Special.of(k0) == Nt.Special.wcon{} : Nt.Special}, +a: Fl.Atom, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(2n, room)), +i: Sv.Ad, +j: Sv.Ad, +t1: Ss.T(Fl.Val.is_term(u)), +t2: Ss.T(Fl.Val.is_term(v)), +o1: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +o2: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +g1: {SpQ.Pt.eval(own9, pt, a) == Some{Sv.Val.word(u, i)} : Maybe<&2, Nt.Wd>}, +g2: {SpQ.Pt.eval(own9, pt, b) == Some{Sv.Val.word(v, j)} : Maybe<&2, Nt.Wd>}, +h1: SsQ.Here.holds(own9, Sp.Pt.h(pt), Re.Tree.of(u), Sv.Val.word(u, i)), +h2: SsQ.Here.holds(own9, Sp.Pt.h(pt), Re.Tree.of(v), Sv.Val.word(v, j)), no: {Own9.Bits.of(Sv.Val.bit(u), v) == False{} : Bool}, ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) -> Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, Fl.Val.ctor{k0, Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}}, Sl.Ctor.special(Nt.Special.wcon{}, k0, [Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)], Sn.Pt.bind(pt, d))):
  %es : Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, Fl.Val.ctor{k0, Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}}, Nt.Ins.fix{Nt.Test.bits{}, Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b), Nt.Exp.op{Nt.Op.cons{}, Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)}, Sl.Rt.box(_), [Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)], Sn.Pt.bind(pt, d)})
  box.go(own9, top9, gs, ag, n, x, fine, k0, Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}, d, room, pt, at, Nt.Test.bits{}, Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b), Nt.Exp.op{Nt.Op.cons{}, Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)}, [Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)], [Sv.Val.word(u, i), Sv.Val.word(v, j)],
    SwQ.test.two(own9, Sp.Pt.h(pt), Nt.Test.bits{}, Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b), Sp.Pt.ls(pt), Sv.Val.word(u, i), Sv.Val.word(v, j), False{}, g1, g2,
      (%no : {Nt.Test.run(Nt.Test.bits{}, Sv.Val.word(u, i), Sv.Val.word(v, j)) == Some{_} : Maybe<&2, Bool>}; Own9.bits.test(u, v, i, j, t1, t2))),
    ScQ.exps.con(own9, Sp.Pt.h(pt), Sp.Pt.exp(pt, a), [Sp.Pt.exp(pt, b)], Sp.Pt.ls(pt), Sv.Val.word(u, i), [Sv.Val.word(v, j)], g1, ScQ.exps.one(own9, Sp.Pt.h(pt), Sp.Pt.exp(pt, b), Sp.Pt.ls(pt), Sv.Val.word(v, j), g2)),
    SaQ.all.con(own9, Sp.Pt.h(pt), Re.Tree.of(u), Gc.Tree.con{Re.Tree.of(v), Gc.Tree.nil{}}, Sv.Val.word(u, i), [Sv.Val.word(v, j)], h1, SaQ.all.con(own9, Sp.Pt.h(pt), Re.Tree.of(v), Gc.Tree.nil{}, Sv.Val.word(v, j), Nil{}, h2, Own9Q.all.nil(own9, Sp.Pt.h(pt)))),
    (%Equal.sym(Nt.Special, Nt.Special.of(k0), Nt.Special.wcon{}, es) : Ss.T(Ss.Box.is(_)); {==}), (%Equal.sym(Nt.Special, Nt.Special.of(k0), Nt.Special.wcon{}, es) : {2n == Ss.Box.takes(_) : Nat}; {==}),
    Own9.two.good(u, v, t1, o1, t2, o2), Own9.ctor.good(k0, Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}, {==}, Own9.two.good(u, v, t1, o1, t2, o2)), ih)

def wcon.full(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +j1: List<&2, Word(8n)>, +n1: Nat, +w1: Word(n1), +c1: Bool, +x: Ss.Fix, +n: Nat, +k0: List<&2, Word(8n)>, +a: Fl.Atom, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(2n, room)), +i: Sv.Ad, +j: Sv.Ad, +eb: Ss.T(Nat.is_lt(n1, Nu.n32())), +em: {Pg.Program.unbit(j1) == Some{c1} : Maybe<&2, Bool>}, +g1: {SpQ.Pt.eval(own9, pt, a) == Some{Sv.Val.word(Fl.Val.ctor{j1, Fl.Val.nil{}}, i)} : Maybe<&2, Nt.Wd>}, +g2: {SpQ.Pt.eval(own9, pt, b) == Some{Sv.Val.word(Fl.Val.word{n1, w1}, j)} : Maybe<&2, Nt.Wd>}, ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) ->
  Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, Fl.Val.word{1n+n1, WCon{c1, w1}}, Sl.Ctor.special(Nt.Special.wcon{}, k0, [Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)], Sn.Pt.bind(pt, d))):
  fix.num(own9, top9, gs, x, n, d, 2n, room, pt, at, Fl.Val.word{1n+n1, WCon{c1, w1}}, Own9.word.fits(n1, eb), Nt.Test.bits{}, Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b), Nt.Exp.op{Nt.Op.cons{}, Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)}, Sl.Rt.box(Nt.Special.wcon{}), [Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)],
    SwQ.test.two(own9, Sp.Pt.h(pt), Nt.Test.bits{}, Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b), Sp.Pt.ls(pt), Nt.Wd.ctor{j1}, Nt.Wd.word{n1, w1}, True{}, g1, g2,
      (%Equal.sym(Maybe<&2, Bool>, Pg.Program.unbit(j1), Some{c1}, em) : {Some{Maybe.is_some(&2, Bool, _) && Nat.is_lt(n1, Nu.n32())} == Some{True{}} : Maybe<&2, Bool>};
        %Equal.sym(Bool, Nat.is_lt(n1, Nu.n32()), True{}, eb) : {Some{True{} && _} == Some{True{}} : Maybe<&2, Bool>}; {==})),
    SoQ.op.two(own9, Sp.Pt.h(pt), Nt.Op.cons{}, Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b), Sp.Pt.ls(pt), Nt.Wd.ctor{j1}, Nt.Wd.word{n1, w1}, Some{Nt.Wd.word{1n+n1, WCon{c1, w1}}}, g1, g2,
      (%Equal.sym(Maybe<&2, Bool>, Pg.Program.unbit(j1), Some{c1}, em) : {Maybe.bind(&2, Nt.Wd, Nt.Wd, Nt.Op.cons.of(_, n1, w1), w => Nt.Wd.fit(w)) == Some{Nt.Wd.word{1n+n1, WCon{c1, w1}}} : Maybe<&2, Nt.Wd>};
        %Equal.sym(Bool, Nat.is_le(1n+n1, Nu.n32()), True{}, Own9.word.fits(n1, eb)) : {Nt.Op.fit(_, Nt.Wd.word{1n+n1, WCon{c1, w1}}) == Some{Nt.Wd.word{1n+n1, WCon{c1, w1}}} : Maybe<&2, Nt.Wd>}; {==})), ih)

def wcon.word(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +ag: Hv.Fine(gs), b0: Bool, m0: Maybe<&2, Bool>, +j1: List<&2, Word(8n)>, +n1: Nat, +w1: Word(n1), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +k0: List<&2, Word(8n)>, +es: {Nt.Special.of(k0) == Nt.Special.wcon{} : Nt.Special}, +a: Fl.Atom, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(2n, room)), +i: Sv.Ad, +j: Sv.Ad, +eb: {Nat.is_lt(n1, Nu.n32()) == b0 : Bool}, +em: {Pg.Program.unbit(j1) == m0 : Maybe<&2, Bool>}, +t1: Ss.T(Fl.Val.is_term(Fl.Val.ctor{j1, Fl.Val.nil{}})), +t2: Ss.T(Fl.Val.is_term(Fl.Val.word{n1, w1})), +o1: Ss.T(Re.Val.is_good(Fl.Val.ctor{j1, Fl.Val.nil{}}, Re.Place.value{})), +o2: Ss.T(Re.Val.is_good(Fl.Val.word{n1, w1}, Re.Place.value{})), +g1: {SpQ.Pt.eval(own9, pt, a) == Some{Sv.Val.word(Fl.Val.ctor{j1, Fl.Val.nil{}}, i)} : Maybe<&2, Nt.Wd>}, +g2: {SpQ.Pt.eval(own9, pt, b) == Some{Sv.Val.word(Fl.Val.word{n1, w1}, j)} : Maybe<&2, Nt.Wd>}, +h1: SsQ.Here.holds(own9, Sp.Pt.h(pt), Re.Tree.of(Fl.Val.ctor{j1, Fl.Val.nil{}}), Sv.Val.word(Fl.Val.ctor{j1, Fl.Val.nil{}}, i)), +h2: SsQ.Here.holds(own9, Sp.Pt.h(pt), Re.Tree.of(Fl.Val.word{n1, w1}), Sv.Val.word(Fl.Val.word{n1, w1}, j)), ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) ->
  Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, Fl.Pack.con(Nat.is_lt(n1, Nu.n32()), j1, n1, w1, k0, Fl.Val.con{Fl.Val.ctor{j1, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.word{n1, w1}, Fl.Val.nil{}}}), Sl.Ctor.special(Nt.Special.wcon{}, k0, [Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)], Sn.Pt.bind(pt, d))):
  match b0 m0:
    case True{} Some{+c1}:
      %Equal.sym(Bool, Nat.is_lt(n1, Nu.n32()), True{}, eb) : Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, Fl.Pack.con(_, j1, n1, w1, k0, Fl.Val.con{Fl.Val.ctor{j1, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.word{n1, w1}, Fl.Val.nil{}}}), Sl.Ctor.special(Nt.Special.wcon{}, k0, [Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)], Sn.Pt.bind(pt, d)))
      %Equal.sym(Maybe<&2, Bool>, Pg.Program.unbit(j1), Some{c1}, em) : Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, Fl.Pack.con.if(_, n1, w1, k0, Fl.Val.con{Fl.Val.ctor{j1, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.word{n1, w1}, Fl.Val.nil{}}}), Sl.Ctor.special(Nt.Special.wcon{}, k0, [Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)], Sn.Pt.bind(pt, d)))
      wcon.full(own9, top9, gs, j1, n1, w1, c1, x, n, k0, a, b, d, room, pt, at, i, j, eb, em, g1, g2, ih)
    case True{} None{}:
      %Equal.sym(Bool, Nat.is_lt(n1, Nu.n32()), True{}, eb) : Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, Fl.Pack.con(_, j1, n1, w1, k0, Fl.Val.con{Fl.Val.ctor{j1, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.word{n1, w1}, Fl.Val.nil{}}}), Sl.Ctor.special(Nt.Special.wcon{}, k0, [Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)], Sn.Pt.bind(pt, d)))
      %Equal.sym(Maybe<&2, Bool>, Pg.Program.unbit(j1), None{}, em) : Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, Fl.Pack.con.if(_, n1, w1, k0, Fl.Val.con{Fl.Val.ctor{j1, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.word{n1, w1}, Fl.Val.nil{}}}), Sl.Ctor.special(Nt.Special.wcon{}, k0, [Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)], Sn.Pt.bind(pt, d)))
      wcon.box(own9, top9, gs, ag, Fl.Val.ctor{j1, Fl.Val.nil{}}, Fl.Val.word{n1, w1}, x, fine, n, k0, es, a, b, d, room, pt, at, i, j, t1, t2, o1, o2, g1, g2, h1, h2, (%Equal.sym(Maybe<&2, Bool>, Pg.Program.unbit(j1), None{}, em) : {Own9.Bits.if(Maybe.is_some(&2, Bool, _), n1) == False{} : Bool}; {==}), ih)
    case False{} _:
      %Equal.sym(Bool, Nat.is_lt(n1, Nu.n32()), False{}, eb) : Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, Fl.Pack.con(_, j1, n1, w1, k0, Fl.Val.con{Fl.Val.ctor{j1, Fl.Val.nil{}}, Fl.Val.con{Fl.Val.word{n1, w1}, Fl.Val.nil{}}}), Sl.Ctor.special(Nt.Special.wcon{}, k0, [Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)], Sn.Pt.bind(pt, d)))
      wcon.box(own9, top9, gs, ag, Fl.Val.ctor{j1, Fl.Val.nil{}}, Fl.Val.word{n1, w1}, x, fine, n, k0, es, a, b, d, room, pt, at, i, j, t1, t2, o1, o2, g1, g2, h1, h2, (%Equal.sym(Bool, Nat.is_lt(n1, Nu.n32()), False{}, eb) : {Bool.and(Maybe.is_some(&2, Bool, Pg.Program.unbit(j1)), _) == False{} : Bool}; K.and.f(Maybe.is_some(&2, Bool, Pg.Program.unbit(j1)))), ih)

def wcon.nil(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +ag: Hv.Fine(gs), v: Fl.Val, +j1: List<&2, Word(8n)>, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +k0: List<&2, Word(8n)>, +es: {Nt.Special.of(k0) == Nt.Special.wcon{} : Nt.Special}, +a: Fl.Atom, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(2n, room)), +i: Sv.Ad, +j: Sv.Ad, +t1: Ss.T(Fl.Val.is_term(Fl.Val.ctor{j1, Fl.Val.nil{}})), +t2: Ss.T(Fl.Val.is_term(v)), +o1: Ss.T(Re.Val.is_good(Fl.Val.ctor{j1, Fl.Val.nil{}}, Re.Place.value{})), +o2: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +g1: {SpQ.Pt.eval(own9, pt, a) == Some{Sv.Val.word(Fl.Val.ctor{j1, Fl.Val.nil{}}, i)} : Maybe<&2, Nt.Wd>}, +g2: {SpQ.Pt.eval(own9, pt, b) == Some{Sv.Val.word(v, j)} : Maybe<&2, Nt.Wd>}, +h1: SsQ.Here.holds(own9, Sp.Pt.h(pt), Re.Tree.of(Fl.Val.ctor{j1, Fl.Val.nil{}}), Sv.Val.word(Fl.Val.ctor{j1, Fl.Val.nil{}}, i)), +h2: SsQ.Here.holds(own9, Sp.Pt.h(pt), Re.Tree.of(v), Sv.Val.word(v, j)), ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) -> Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, Fl.Val.pack.of(Nt.Special.wcon{}, k0, Fl.Val.con{Fl.Val.ctor{j1, Fl.Val.nil{}}, Fl.Val.con{v, Fl.Val.nil{}}}), Sl.Ctor.special(Nt.Special.wcon{}, k0, [Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)], Sn.Pt.bind(pt, d))):
  Vf.val.at.f(7n, Own9.PackB, v,
    w => Own9.PackB{Fl.Val.pack.of(Nt.Special.wcon{}, k0, Fl.Val.con{Fl.Val.ctor{j1, Fl.Val.nil{}}, Fl.Val.con{w, Fl.Val.nil{}}}), Own9.Bits.of(Sv.Val.bit(Fl.Val.ctor{j1, Fl.Val.nil{}}), w)},
    w => Own9.PackB{Fl.Val.ctor{k0, Fl.Val.con{Fl.Val.ctor{j1, Fl.Val.nil{}}, Fl.Val.con{w, Fl.Val.nil{}}}}, False{}},
    w => r => @+t0: Ss.T(Fl.Val.is_term(w)) -> @+o0: Ss.T(Re.Val.is_good(w, Re.Place.value{})) -> @+g0: {SpQ.Pt.eval(own9, pt, b) == Some{Sv.Val.word(w, j)} : Maybe<&2, Nt.Wd>} -> @+h0: SsQ.Here.holds(own9, Sp.Pt.h(pt), Re.Tree.of(w), Sv.Val.word(w, j)) -> {Own9.PackB.fl(r) == Own9.Bits.of(Sv.Val.bit(Fl.Val.ctor{j1, Fl.Val.nil{}}), w) : Bool} -> (Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) ->
      Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, Own9.PackB.val(r), Sl.Ctor.special(Nt.Special.wcon{}, k0, [Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)], Sn.Pt.bind(pt, d))),
    w => t0 => o0 => g0 => h0 => fl => ih0 => wcon.box(own9, top9, gs, ag, Fl.Val.ctor{j1, Fl.Val.nil{}}, w, x, fine, n, k0, es, a, b, d, room, pt, at, i, j, t1, t0, o1, o0, g1, g0, h1, h0, Equal.sym(Bool, False{}, Own9.Bits.of(Sv.Val.bit(Fl.Val.ctor{j1, Fl.Val.nil{}}), w), fl), ih0),
    {==},
    n1 => w1 => t0 => o0 => g0 => h0 => _ => ih0 => wcon.word(own9, top9, gs, ag, Nat.is_lt(n1, Nu.n32()), Pg.Program.unbit(j1), j1, n1, w1, x, fine, n, k0, es, a, b, d, room, pt, at, i, j, {==}, {==}, t1, t0, o1, o0, g1, g0, h1, h0, ih0))(t2, o2, g2, h2, {==}, ih)

def wcon.go(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +ag: Hv.Fine(gs), u: Fl.Val, +v: Fl.Val, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +k0: List<&2, Word(8n)>, +es: {Nt.Special.of(k0) == Nt.Special.wcon{} : Nt.Special}, +a: Fl.Atom, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(2n, room)), +i: Sv.Ad, +j: Sv.Ad, +t1: Ss.T(Fl.Val.is_term(u)), +t2: Ss.T(Fl.Val.is_term(v)), +o1: Ss.T(Re.Val.is_good(u, Re.Place.value{})), +o2: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +g1: {SpQ.Pt.eval(own9, pt, a) == Some{Sv.Val.word(u, i)} : Maybe<&2, Nt.Wd>}, +g2: {SpQ.Pt.eval(own9, pt, b) == Some{Sv.Val.word(v, j)} : Maybe<&2, Nt.Wd>}, +h1: SsQ.Here.holds(own9, Sp.Pt.h(pt), Re.Tree.of(u), Sv.Val.word(u, i)), +h2: SsQ.Here.holds(own9, Sp.Pt.h(pt), Re.Tree.of(v), Sv.Val.word(v, j)), ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) -> Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, Fl.Val.pack.of(Nt.Special.wcon{}, k0, Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}), Sl.Ctor.special(Nt.Special.wcon{}, k0, [Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)], Sn.Pt.bind(pt, d))):
  Vf.val.at.f(4n, Own9.PackM, u,
    w => Own9.PackM{Fl.Val.pack.of(Nt.Special.wcon{}, k0, Fl.Val.con{w, Fl.Val.con{v, Fl.Val.nil{}}}), Sv.Val.bit(w)},
    w => Own9.PackM{Fl.Val.ctor{k0, Fl.Val.con{w, Fl.Val.con{v, Fl.Val.nil{}}}}, None{}},
    w => r => @+t0: Ss.T(Fl.Val.is_term(w)) -> @+o0: Ss.T(Re.Val.is_good(w, Re.Place.value{})) -> @+g0: {SpQ.Pt.eval(own9, pt, a) == Some{Sv.Val.word(w, i)} : Maybe<&2, Nt.Wd>} -> @+h0: SsQ.Here.holds(own9, Sp.Pt.h(pt), Re.Tree.of(w), Sv.Val.word(w, i)) -> {Own9.PackM.bit(r) == Sv.Val.bit(w) : Maybe<&2, Bool>} -> (Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) ->
      Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, Own9.PackM.val(r), Sl.Ctor.special(Nt.Special.wcon{}, k0, [Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)], Sn.Pt.bind(pt, d))),
    w => t0 => o0 => g0 => h0 => bm => ih0 => wcon.box(own9, top9, gs, ag, w, v, x, fine, n, k0, es, a, b, d, room, pt, at, i, j, t0, t2, o0, o2, g0, g2, h0, h2, (%bm : {Own9.Bits.of(_, v) == False{} : Bool}; Own9.bits.none(v)), ih0),
    {==},
    k1 => vs1 => t0 => o0 => g0 => h0 => _ => ih0 =>
      Vf.val.list_elim(vs1, z => Re.Val.is_good(Fl.Val.ctor{k1, z}, Re.Place.value{}),
        z => @+tz: Ss.T(Fl.Val.is_term(Fl.Val.ctor{k1, z})) -> @+gz: {SpQ.Pt.eval(own9, pt, a) == Some{Sv.Val.word(Fl.Val.ctor{k1, z}, i)} : Maybe<&2, Nt.Wd>} -> @+hz: SsQ.Here.holds(own9, Sp.Pt.h(pt), Re.Tree.of(Fl.Val.ctor{k1, z}), Sv.Val.word(Fl.Val.ctor{k1, z}, i)) -> (Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) ->
          Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, Fl.Val.pack.of(Nt.Special.wcon{}, k0, Fl.Val.con{Fl.Val.ctor{k1, z}, Fl.Val.con{v, Fl.Val.nil{}}}), Sl.Ctor.special(Nt.Special.wcon{}, k0, [Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)], Sn.Pt.bind(pt, d))),
        o0, {==},
        oz => tz => gz => hz => ih1 => wcon.nil(own9, top9, gs, ag, v, k1, x, fine, n, k0, es, a, b, d, room, pt, at, i, j, tz, t2, oz, o2, gz, g2, hz, h2, ih1),
        a1 => b1 => oz => tz => gz => hz => ih1 => wcon.box(own9, top9, gs, ag, Fl.Val.ctor{k1, Fl.Val.con{a1, b1}}, v, x, fine, n, k0, es, a, b, d, room, pt, at, i, j, tz, t2, oz, o2, gz, g2, hz, h2, Own9.bits.none(v), ih1))(t0, g0, h0, ih0))(t1, o1, g1, h1, {==}, ih)

def ctor.plain(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +s: Nt.Special, +k0: List<&2, Word(8n)>, +as: List<&2, Fl.Atom>, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(List.length(&2, Fl.Atom, as), room)), +fa: Ss.T(Fl.Atoms.fit(as)),
  +size: Ss.T(Fl.Fields.fit(List.length(&2, Fl.Atom, as))), +vs: Fl.Val, +ev: {Fl.Atom.vals(Sp.Pt.e(pt), as) == Some{vs} : Maybe<&2, Fl.Val>}, +terms: Ss.T(Fl.Atoms.are_terms(Sp.Pt.e(pt), as)), +pl: Ss.T(Own9.Plain(s, List.length(&2, Fl.Atom, as))), ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) ->
  Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, Fl.Val.pack.of(s, k0, vs), Sl.Ctor.special(s, k0, Sp.Pt.exps(pt, as), Sn.Pt.bind(pt, d))):
  +len = Sa.vals.length(as, Sp.Pt.e(pt), vs, ev)
  +w = SaQ0Tz.atoms.word(own9, top9, as, pt, x, fine, Nat.add(List.length(&2, Fl.Atom, as), room), at, fa, vs, ev)
  %Equal.sym(Fl.Val, Fl.Val.pack.of(s, k0, vs), Fl.Val.ctor{k0, vs}, Own9.pack.plain(s, vs, k0, (%Equal.sym(Nat, Fl.Val.length(vs), List.length(&2, Fl.Atom, as), len) : Ss.T(Own9.Plain(s, _)); pl))) : Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, _, Sl.Ctor.special(s, k0, Sp.Pt.exps(pt, as), Sn.Pt.bind(pt, d)))
  %Equal.sym(Nt.Ins, Sl.Ctor.special(s, k0, Sp.Pt.exps(pt, as), Sn.Pt.bind(pt, d)), Nt.Ins.cell{Nt.Cell.ctor{k0, List.length(&2, Nt.Exp, Sp.Pt.exps(pt, as))}, Sp.Pt.exps(pt, as), Sn.Pt.bind(pt, d)}, Own9.special.plain(s, Sp.Pt.exps(pt, as), k0, Sn.Pt.bind(pt, d), (%Equal.sym(Nat, List.length(&2, Nt.Exp, Sp.Pt.exps(pt, as)), List.length(&2, Fl.Atom, as), Sa.exps.length(as, Sp.Pt.env(pt))) : Ss.T(Own9.Plain(s, _)); pl))) : Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, Fl.Val.ctor{k0, vs}, _)
  plain.go(own9, top9, gs, x, fine, n, k0, as, d, room, pt, at, vs, len, K.and.l(Nat.is_lt(0n, List.length(&2, Fl.Atom, as)), Nat.is_lt(List.length(&2, Fl.Atom, as), Nu.n16()), size), K.and.r(Nat.is_lt(0n, List.length(&2, Fl.Atom, as)), Nat.is_lt(List.length(&2, Fl.Atom, as), Nu.n16()), size),
    Sa.vals.fields(as, Sp.Pt.e(pt), vs, ev, Own9Q.atoms.held(own9, pt, as, vs, w), terms), w, ih)

def succ.given(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +k0: List<&2, Word(8n)>, +es: {Nt.Special.of(k0) == Nt.Special.succ{} : Nt.Special}, +a: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(1n, room)), +u: Fl.Val, +term: Ss.T(Fl.Val.is_term(u)), i: Hp.Ex(Sv.Ad, j => StQ.Given(own9, pt, a, u, j)), ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) -> Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, Fl.Val.pack.of(Nt.Special.succ{}, k0, Fl.Val.con{u, Fl.Val.nil{}}), Sl.Ctor.special(Nt.Special.succ{}, k0, [Sp.Pt.exp(pt, a)], Sn.Pt.bind(pt, d))):
  match i:
    case Tuple{+j, Tuple{good, Tuple{g, holds}}}:
      succ.go(own9, top9, gs, ag, u, x, fine, n, k0, es, a, d, room, pt, at, j, term, good, g, holds, ih)

def succ.at(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +k0: List<&2, Word(8n)>, +es: {Nt.Special.of(k0) == Nt.Special.succ{} : Nt.Special}, +a: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(1n, room)), +fa: Ss.T(Fl.Atom.fits(a)), +vs: Fl.Val, i: Sa.Vals.con(Sp.Pt.val(pt, a), Some{Fl.Val.nil{}}, vs), +ta: Ss.T(Fl.Atom.is_term(Sp.Pt.e(pt), a)), ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) -> Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, Fl.Val.pack.of(Nt.Special.succ{}, k0, vs), Sl.Ctor.special(Nt.Special.succ{}, k0, [Sp.Pt.exp(pt, a)], Sn.Pt.bind(pt, d))):
  match i:
    case Tuple{+u, Tuple{+us, Tuple{+e1, Tuple{e2, e3}}}}:
      %e3 : Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, Fl.Val.pack.of(Nt.Special.succ{}, k0, _), Sl.Ctor.special(Nt.Special.succ{}, k0, [Sp.Pt.exp(pt, a)], Sn.Pt.bind(pt, d)))
      %K.some.inj(Fl.Val, Fl.Val.nil{}, us, e2) : Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, Fl.Val.pack.of(Nt.Special.succ{}, k0, Fl.Val.con{u, _}), Sl.Ctor.special(Nt.Special.succ{}, k0, [Sp.Pt.exp(pt, a)], Sn.Pt.bind(pt, d)))
      succ.given(own9, top9, gs, ag, x, fine, n, k0, es, a, d, room, pt, at, u, So.term.of(Sp.Pt.val(pt, a), u, e1, ta), StQ.given.word(own9, pt, a, u, SnQ0Tz.atom.word(own9, top9, a, pt, x, fine, Nat.add(1n, room), at, fa, u, e1)), ih)

def u32.given(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +k0: List<&2, Word(8n)>, +es: {Nt.Special.of(k0) == Nt.Special.u32{} : Nt.Special}, +a: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(1n, room)), +u: Fl.Val, +term: Ss.T(Fl.Val.is_term(u)), i: Hp.Ex(Sv.Ad, j => StQ.Given(own9, pt, a, u, j)), ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) -> Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, Fl.Val.pack.of(Nt.Special.u32{}, k0, Fl.Val.con{u, Fl.Val.nil{}}), Sl.Ctor.special(Nt.Special.u32{}, k0, [Sp.Pt.exp(pt, a)], Sn.Pt.bind(pt, d))):
  match i:
    case Tuple{+j, Tuple{good, Tuple{g, holds}}}:
      u32.go(own9, top9, gs, ag, u, x, fine, n, k0, es, a, d, room, pt, at, j, term, good, g, holds, ih)

def u32.at(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +k0: List<&2, Word(8n)>, +es: {Nt.Special.of(k0) == Nt.Special.u32{} : Nt.Special}, +a: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(1n, room)), +fa: Ss.T(Fl.Atom.fits(a)), +vs: Fl.Val, i: Sa.Vals.con(Sp.Pt.val(pt, a), Some{Fl.Val.nil{}}, vs), +ta: Ss.T(Fl.Atom.is_term(Sp.Pt.e(pt), a)), ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) -> Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, Fl.Val.pack.of(Nt.Special.u32{}, k0, vs), Sl.Ctor.special(Nt.Special.u32{}, k0, [Sp.Pt.exp(pt, a)], Sn.Pt.bind(pt, d))):
  match i:
    case Tuple{+u, Tuple{+us, Tuple{+e1, Tuple{e2, e3}}}}:
      %e3 : Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, Fl.Val.pack.of(Nt.Special.u32{}, k0, _), Sl.Ctor.special(Nt.Special.u32{}, k0, [Sp.Pt.exp(pt, a)], Sn.Pt.bind(pt, d)))
      %K.some.inj(Fl.Val, Fl.Val.nil{}, us, e2) : Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, Fl.Val.pack.of(Nt.Special.u32{}, k0, Fl.Val.con{u, _}), Sl.Ctor.special(Nt.Special.u32{}, k0, [Sp.Pt.exp(pt, a)], Sn.Pt.bind(pt, d)))
      u32.given(own9, top9, gs, ag, x, fine, n, k0, es, a, d, room, pt, at, u, So.term.of(Sp.Pt.val(pt, a), u, e1, ta), StQ.given.word(own9, pt, a, u, SnQ0Tz.atom.word(own9, top9, a, pt, x, fine, Nat.add(1n, room), at, fa, u, e1)), ih)

def wcon.given(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +k0: List<&2, Word(8n)>, +es: {Nt.Special.of(k0) == Nt.Special.wcon{} : Nt.Special}, +a: Fl.Atom, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(2n, room)), +u: Fl.Val, +v: Fl.Val, +t1: Ss.T(Fl.Val.is_term(u)), +t2: Ss.T(Fl.Val.is_term(v)), p1: Hp.Ex(Sv.Ad, j => StQ.Given(own9, pt, a, u, j)), p2: Hp.Ex(Sv.Ad, j => StQ.Given(own9, pt, b, v, j)), ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) ->
  Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, Fl.Val.pack.of(Nt.Special.wcon{}, k0, Fl.Val.con{u, Fl.Val.con{v, Fl.Val.nil{}}}), Sl.Ctor.special(Nt.Special.wcon{}, k0, [Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)], Sn.Pt.bind(pt, d))):
  match p1 p2:
    case Tuple{+i, Tuple{o1, Tuple{g1, h1}}} Tuple{+j, Tuple{o2, Tuple{g2, h2}}}:
      wcon.go(own9, top9, gs, ag, u, v, x, fine, n, k0, es, a, b, d, room, pt, at, i, j, t1, t2, o1, o2, g1, g2, h1, h2, ih)

def wcon.at2(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +k0: List<&2, Word(8n)>, +es: {Nt.Special.of(k0) == Nt.Special.wcon{} : Nt.Special}, +a: Fl.Atom, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(2n, room)), +fa: Ss.T(Fl.Atom.fits(a)), +fb: Ss.T(Fl.Atom.fits(b)), +u: Fl.Val, +e1: {Sp.Pt.val(pt, a) == Some{u} : Maybe<&2, Fl.Val>}, +us: Fl.Val, i: Sa.Vals.con(Sp.Pt.val(pt, b), Some{Fl.Val.nil{}}, us),
  +ta: Ss.T(Fl.Atom.is_term(Sp.Pt.e(pt), a)), +tb: Ss.T(Fl.Atom.is_term(Sp.Pt.e(pt), b)), ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) -> Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, Fl.Val.pack.of(Nt.Special.wcon{}, k0, Fl.Val.con{u, us}), Sl.Ctor.special(Nt.Special.wcon{}, k0, [Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)], Sn.Pt.bind(pt, d))):
  match i:
    case Tuple{+v, Tuple{+zs, Tuple{+e2, Tuple{e3, e4}}}}:
      %e4 : Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, Fl.Val.pack.of(Nt.Special.wcon{}, k0, Fl.Val.con{u, _}), Sl.Ctor.special(Nt.Special.wcon{}, k0, [Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)], Sn.Pt.bind(pt, d)))
      %K.some.inj(Fl.Val, Fl.Val.nil{}, zs, e3) : Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, Fl.Val.pack.of(Nt.Special.wcon{}, k0, Fl.Val.con{u, Fl.Val.con{v, _}}), Sl.Ctor.special(Nt.Special.wcon{}, k0, [Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)], Sn.Pt.bind(pt, d)))
      wcon.given(own9, top9, gs, ag, x, fine, n, k0, es, a, b, d, room, pt, at, u, v, So.term.of(Sp.Pt.val(pt, a), u, e1, ta), So.term.of(Sp.Pt.val(pt, b), v, e2, tb),
        StQ.given.word(own9, pt, a, u, SnQ0Tz.atom.word(own9, top9, a, pt, x, fine, Nat.add(2n, room), at, fa, u, e1)), StQ.given.word(own9, pt, b, v, SnQ0Tz.atom.word(own9, top9, b, pt, x, fine, Nat.add(2n, room), at, fb, v, e2)), ih)

def wcon.at(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +k0: List<&2, Word(8n)>, +es: {Nt.Special.of(k0) == Nt.Special.wcon{} : Nt.Special}, +a: Fl.Atom, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(2n, room)), +fa: Ss.T(Fl.Atom.fits(a)), +fb: Ss.T(Fl.Atom.fits(b)), +vs: Fl.Val, i: Sa.Vals.con(Sp.Pt.val(pt, a), Fl.Atom.vals(Sp.Pt.e(pt), [b]), vs), +ta: Ss.T(Fl.Atom.is_term(Sp.Pt.e(pt), a)), +tb: Ss.T(Fl.Atom.is_term(Sp.Pt.e(pt), b)), ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) ->
  Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, Fl.Val.pack.of(Nt.Special.wcon{}, k0, vs), Sl.Ctor.special(Nt.Special.wcon{}, k0, [Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)], Sn.Pt.bind(pt, d))):
  match i:
    case Tuple{+u, Tuple{+us, Tuple{+e1, Tuple{e2, e3}}}}:
      %e3 : Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, Fl.Val.pack.of(Nt.Special.wcon{}, k0, _), Sl.Ctor.special(Nt.Special.wcon{}, k0, [Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)], Sn.Pt.bind(pt, d)))
      wcon.at2(own9, top9, gs, ag, x, fine, n, k0, es, a, b, d, room, pt, at, fa, fb, u, e1, us, Sa.vals.con(Sp.Pt.val(pt, b), Some{Fl.Val.nil{}}, us, e2), ta, tb, ih)

def ctor.go(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +ag: Hv.Fine(gs), s: Nt.Special, as: List<&2, Fl.Atom>, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +k0: List<&2, Word(8n)>, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(List.length(&2, Fl.Atom, as), room)), +fa: Ss.T(Fl.Atoms.fit(as)), +size: Ss.T(Fl.Fields.fit(List.length(&2, Fl.Atom, as))), +vs: Fl.Val,
  +ev: {Fl.Atom.vals(Sp.Pt.e(pt), as) == Some{vs} : Maybe<&2, Fl.Val>}, +terms: Ss.T(Fl.Atoms.are_terms(Sp.Pt.e(pt), as)), +es: {Nt.Special.of(k0) == s : Nt.Special}, ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) -> Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, Fl.Val.pack.of(s, k0, vs), Sl.Ctor.special(s, k0, Sp.Pt.exps(pt, as), Sn.Pt.bind(pt, d))):
  match s as:
    case Nt.Special.zero{} Nil{}:
      K.ff(Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, Fl.Val.pack.of(Nt.Special.zero{}, k0, vs), Sl.Ctor.special(Nt.Special.zero{}, k0, Sp.Pt.exps(pt, Nil{}), Sn.Pt.bind(pt, d))), size)
    case Nt.Special.zero{} Con{+a, +rest}:
      ctor.plain(own9, top9, gs, x, fine, n, Nt.Special.zero{}, k0, Con{a, rest}, d, room, pt, at, fa, size, vs, ev, terms, {==}, ih)
    case Nt.Special.wnil{} Nil{}:
      K.ff(Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, Fl.Val.pack.of(Nt.Special.wnil{}, k0, vs), Sl.Ctor.special(Nt.Special.wnil{}, k0, Sp.Pt.exps(pt, Nil{}), Sn.Pt.bind(pt, d))), size)
    case Nt.Special.wnil{} Con{+a, +rest}:
      ctor.plain(own9, top9, gs, x, fine, n, Nt.Special.wnil{}, k0, Con{a, rest}, d, room, pt, at, fa, size, vs, ev, terms, {==}, ih)
    case Nt.Special.none{} +as0:
      ctor.plain(own9, top9, gs, x, fine, n, Nt.Special.none{}, k0, as0, d, room, pt, at, fa, size, vs, ev, terms, {==}, ih)
    case Nt.Special.succ{} Nil{}:
      K.ff(Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, Fl.Val.pack.of(Nt.Special.succ{}, k0, vs), Sl.Ctor.special(Nt.Special.succ{}, k0, Sp.Pt.exps(pt, Nil{}), Sn.Pt.bind(pt, d))), size)
    case Nt.Special.succ{} Con{+a, Nil{}}:
      succ.at(own9, top9, gs, ag, x, fine, n, k0, es, a, d, room, pt, at, K.and.l(Fl.Atom.fits(a), True{}, fa), vs, Sa.vals.con(Sp.Pt.val(pt, a), Some{Fl.Val.nil{}}, vs, ev), K.and.l(Fl.Atom.is_term(Sp.Pt.e(pt), a), True{}, terms), ih)
    case Nt.Special.succ{} Con{+a, Con{+b, +rest}}:
      ctor.plain(own9, top9, gs, x, fine, n, Nt.Special.succ{}, k0, Con{a, Con{b, rest}}, d, room, pt, at, fa, size, vs, ev, terms, {==}, ih)
    case Nt.Special.u32{} Nil{}:
      K.ff(Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, Fl.Val.pack.of(Nt.Special.u32{}, k0, vs), Sl.Ctor.special(Nt.Special.u32{}, k0, Sp.Pt.exps(pt, Nil{}), Sn.Pt.bind(pt, d))), size)
    case Nt.Special.u32{} Con{+a, Nil{}}:
      u32.at(own9, top9, gs, ag, x, fine, n, k0, es, a, d, room, pt, at, K.and.l(Fl.Atom.fits(a), True{}, fa), vs, Sa.vals.con(Sp.Pt.val(pt, a), Some{Fl.Val.nil{}}, vs, ev), K.and.l(Fl.Atom.is_term(Sp.Pt.e(pt), a), True{}, terms), ih)
    case Nt.Special.u32{} Con{+a, Con{+b, +rest}}:
      ctor.plain(own9, top9, gs, x, fine, n, Nt.Special.u32{}, k0, Con{a, Con{b, rest}}, d, room, pt, at, fa, size, vs, ev, terms, {==}, ih)
    case Nt.Special.wcon{} Nil{}:
      K.ff(Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, Fl.Val.pack.of(Nt.Special.wcon{}, k0, vs), Sl.Ctor.special(Nt.Special.wcon{}, k0, Sp.Pt.exps(pt, Nil{}), Sn.Pt.bind(pt, d))), size)
    case Nt.Special.wcon{} Con{+a, Nil{}}:
      ctor.plain(own9, top9, gs, x, fine, n, Nt.Special.wcon{}, k0, Con{a, Nil{}}, d, room, pt, at, fa, size, vs, ev, terms, {==}, ih)
    case Nt.Special.wcon{} Con{+a, Con{+b, Nil{}}}:
      wcon.at(own9, top9, gs, ag, x, fine, n, k0, es, a, b, d, room, pt, at, K.and.l(Fl.Atom.fits(a), Fl.Atoms.fit([b]), fa), K.and.l(Fl.Atom.fits(b), True{}, K.and.r(Fl.Atom.fits(a), Fl.Atoms.fit([b]), fa)), vs,
        Sa.vals.con(Sp.Pt.val(pt, a), Fl.Atom.vals(Sp.Pt.e(pt), [b]), vs, ev), K.and.l(Fl.Atom.is_term(Sp.Pt.e(pt), a), Fl.Atoms.are_terms(Sp.Pt.e(pt), [b]), terms), K.and.l(Fl.Atom.is_term(Sp.Pt.e(pt), b), True{}, K.and.r(Fl.Atom.is_term(Sp.Pt.e(pt), a), Fl.Atoms.are_terms(Sp.Pt.e(pt), [b]), terms)), ih)
    case Nt.Special.wcon{} Con{+a, Con{+b, Con{+c, +rest}}}:
      ctor.plain(own9, top9, gs, x, fine, n, Nt.Special.wcon{}, k0, Con{a, Con{b, Con{c, rest}}}, d, room, pt, at, fa, size, vs, ev, terms, {==}, ih)

def node.two(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +a: Fl.Atom, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(2n, room)), +fa: Ss.T(Fl.Atom.fits(a)), +fb: Ss.T(Fl.Atom.fits(b)), +u: Fl.Val, +e1: {Sp.Pt.val(pt, a) == Some{u} : Maybe<&2, Fl.Val>}, +us: Fl.Val, i: Sa.Vals.con(Sp.Pt.val(pt, b), Some{Fl.Val.nil{}}, us),
  +ta: Ss.T(Fl.Atom.is_term(Sp.Pt.e(pt), a)), +tb: Ss.T(Fl.Atom.is_term(Sp.Pt.e(pt), b)), ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) -> Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, Fl.Val.ctor{Sl.Name.node(), Fl.Val.con{u, us}}, Nt.Ins.call{Sl.Rt.node(), [Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)], Sn.Pt.bind(pt, d)}):
  match i:
    case Tuple{+v, Tuple{+zs, Tuple{+e2, Tuple{e3, e4}}}}:
      %e4 : Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, Fl.Val.ctor{Sl.Name.node(), Fl.Val.con{u, _}}, Nt.Ins.call{Sl.Rt.node(), [Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)], Sn.Pt.bind(pt, d)})
      %K.some.inj(Fl.Val, Fl.Val.nil{}, zs, e3) : Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, Fl.Val.ctor{Sl.Name.node(), Fl.Val.con{u, Fl.Val.con{v, _}}}, Nt.Ins.call{Sl.Rt.node(), [Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)], Sn.Pt.bind(pt, d)})
      Mk9Q0Tz.node(own9, top9, gs, ag, x, fine, n, a, b, d, room, pt, at, u, v, SnQ0Tz.atom.word(own9, top9, a, pt, x, fine, Nat.add(2n, room), at, fa, u, e1), SnQ0Tz.atom.word(own9, top9, b, pt, x, fine, Nat.add(2n, room), at, fb, v, e2), So.term.of(Sp.Pt.val(pt, a), u, e1, ta), So.term.of(Sp.Pt.val(pt, b), v, e2, tb), ih)

def node.one(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +a: Fl.Atom, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(2n, room)), +fa: Ss.T(Fl.Atom.fits(a)), +fb: Ss.T(Fl.Atom.fits(b)), +vs: Fl.Val, i: Sa.Vals.con(Sp.Pt.val(pt, a), Fl.Atom.vals(Sp.Pt.e(pt), [b]), vs),
  +ta: Ss.T(Fl.Atom.is_term(Sp.Pt.e(pt), a)), +tb: Ss.T(Fl.Atom.is_term(Sp.Pt.e(pt), b)), ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) -> Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, Fl.Val.ctor{Sl.Name.node(), vs}, Nt.Ins.call{Sl.Rt.node(), [Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)], Sn.Pt.bind(pt, d)}):
  match i:
    case Tuple{+u, Tuple{+us, Tuple{+e1, Tuple{e2, e3}}}}:
      %e3 : Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, Fl.Val.ctor{Sl.Name.node(), _}, Nt.Ins.call{Sl.Rt.node(), [Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)], Sn.Pt.bind(pt, d)})
      node.two(own9, top9, gs, ag, x, fine, n, a, b, d, room, pt, at, fa, fb, u, e1, us, Sa.vals.con(Sp.Pt.val(pt, b), Some{Fl.Val.nil{}}, us, e2), ta, tb, ih)

def node.op(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +ag: Hv.Fine(gs), as: List<&2, Fl.Atom>, two: {List.length(&2, Fl.Atom, as) == 2n : Nat}, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(List.length(&2, Fl.Atom, as), room)), +fa: Ss.T(Fl.Atoms.fit(as)), +vs: Fl.Val, +ev: {Fl.Atom.vals(Sp.Pt.e(pt), as) == Some{vs} : Maybe<&2, Fl.Val>}, +terms: Ss.T(Fl.Atoms.are_terms(Sp.Pt.e(pt), as)), ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) ->
  Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, Fl.Val.ctor{Sl.Name.node(), vs}, Nt.Ins.call{Sl.Rt.node(), Sp.Pt.exps(pt, as), Sn.Pt.bind(pt, d)}):
  match as two:
    case Nil{} t:
      K.zero.succ(Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, Fl.Val.ctor{Sl.Name.node(), vs}, Nt.Ins.call{Sl.Rt.node(), Nil{}, Sn.Pt.bind(pt, d)}), 1n, t)
    case Con{+a, Nil{}} t:
      K.zero.succ(Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, Fl.Val.ctor{Sl.Name.node(), vs}, Nt.Ins.call{Sl.Rt.node(), [Sp.Pt.exp(pt, a)], Sn.Pt.bind(pt, d)}), 0n, K.succ.inj(0n, 1n, t))
    case Con{+a, Con{+b, Nil{}}} _:
      node.one(own9, top9, gs, ag, x, fine, n, a, b, d, room, pt, at, K.and.l(Fl.Atom.fits(a), Fl.Atoms.fit([b]), fa), K.and.l(Fl.Atom.fits(b), True{}, K.and.r(Fl.Atom.fits(a), Fl.Atoms.fit([b]), fa)), vs, Sa.vals.con(Sp.Pt.val(pt, a), Fl.Atom.vals(Sp.Pt.e(pt), [b]), vs, ev), K.and.l(Fl.Atom.is_term(Sp.Pt.e(pt), a), Fl.Atoms.are_terms(Sp.Pt.e(pt), [b]), terms), K.and.l(Fl.Atom.is_term(Sp.Pt.e(pt), b), True{}, K.and.r(Fl.Atom.is_term(Sp.Pt.e(pt), a), Fl.Atoms.are_terms(Sp.Pt.e(pt), [b]), terms)), ih)
    case Con{+a, Con{+b, Con{+c, +rest}}} t:
      K.zero.succ(Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, Fl.Val.ctor{Sl.Name.node(), vs}, Nt.Ins.call{Sl.Rt.node(), Sp.Pt.exps(pt, Con{a, Con{b, Con{c, rest}}}), Sn.Pt.bind(pt, d)}), List.length(&2, Fl.Atom, rest), Equal.sym(Nat, 1n+List.length(&2, Fl.Atom, rest), 0n, K.succ.inj(1n+List.length(&2, Fl.Atom, rest), 0n, K.succ.inj(2n+List.length(&2, Fl.Atom, rest), 1n, t))))

def ctor.kind(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +ag: Hv.Fine(gs), t: Sl.Tree, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +k0: List<&2, Word(8n)>, +as: List<&2, Fl.Atom>, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(List.length(&2, Fl.Atom, as), room)), +fa: Ss.T(Fl.Atoms.fit(as)), +size: Ss.T(Fl.Fields.fit(List.length(&2, Fl.Atom, as))), +vs: Fl.Val, +ev: {Fl.Atom.vals(Sp.Pt.e(pt), as) == Some{vs} : Maybe<&2, Fl.Val>}, +terms: Ss.T(Fl.Atoms.are_terms(Sp.Pt.e(pt), as)),
  ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room), i: Mk.Is.of(t, k0, List.length(&2, Fl.Atom, as))) -> Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, Fl.Val.pack(k0, vs), Sl.Ctor.ins(t, k0, Sp.Pt.exps(pt, as), Sn.Pt.bind(pt, d))):
  match t i:
    case Sl.Tree.none{} _:
      ctor.go(own9, top9, gs, ag, Nt.Special.of(k0), as, x, fine, n, k0, d, room, pt, at, fa, size, vs, ev, terms, {==}, ih)
    case Sl.Tree.leaf{} _:
      ctor.go(own9, top9, gs, ag, Nt.Special.of(k0), as, x, fine, n, k0, d, room, pt, at, fa, size, vs, ev, terms, {==}, ih)
    case Sl.Tree.node{} Tuple{name, two}:
      %Equal.sym(List<&2, Word(8n)>, k0, Sl.Name.node(), name) : Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, Fl.Val.pack(_, vs), Nt.Ins.call{Sl.Rt.node(), Sp.Pt.exps(pt, as), Sn.Pt.bind(pt, d)})
      node.op(own9, top9, gs, ag, as, two, x, fine, n, d, room, pt, at, fa, vs, ev, terms, ih)

def ctor.op(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +k0: List<&2, Word(8n)>, +as: List<&2, Fl.Atom>, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(List.length(&2, Fl.Atom, as), room)), +fits: Ss.T(Fl.Op.fits(Fl.Op.ctor{k0, as})), +v: Fl.Val, i: So.Mapped(Fl.Atom.vals(Sp.Pt.e(pt), as), vs => Fl.Val.pack(k0, vs), v),
  +terms: Ss.T(Fl.Op.is_fine(Fl.Op.ctor{k0, as}, Sp.Pt.e(pt))), ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) -> Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, v, Sl.Op.ins(Fl.Op.ctor{k0, as}, Sp.Pt.env(pt), Sp.Pt.n(pt), Sn.Pt.bind(pt, d))):
  match i:
    case Tuple{+vs, Tuple{+ev, e3}}:
      %e3 : Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, _, Sl.Op.ins(Fl.Op.ctor{k0, as}, Sp.Pt.env(pt), Sp.Pt.n(pt), Sn.Pt.bind(pt, d)))
      %Equal.sym(Nat, List.length(&2, Nt.Exp, Sp.Pt.exps(pt, as)), List.length(&2, Fl.Atom, as), Sa.exps.length(as, Sp.Pt.env(pt))) : Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, Fl.Val.pack(k0, vs), Sl.Ctor.ins(Sl.Tree.of(k0, _), k0, Sp.Pt.exps(pt, as), Sn.Pt.bind(pt, d)))
      ctor.kind(own9, top9, gs, ag, Sl.Tree.of(k0, List.length(&2, Fl.Atom, as)), x, fine, n, k0, as, d, room, pt, at, K.and.l(Fl.Atoms.fit(as), Fl.Fields.fit(List.length(&2, Fl.Atom, as)), fits), K.and.r(Fl.Atoms.fit(as), Fl.Fields.fit(List.length(&2, Fl.Atom, as)), fits), vs, ev, terms, ih, Mk.of(k0, List.length(&2, Fl.Atom, as)))

def sim.ctor(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +k0: List<&2, Word(8n)>, +as: List<&2, Fl.Atom>, +d: Fl.Code, +room: Nat, +p: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, p, Nat.add(List.length(&2, Fl.Atom, as), room)), +fits: Ss.T(Fl.Op.fits(Fl.Op.ctor{k0, as})), ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) -> Sn9Q0Tz.Sim(own9, top9, gs, x, n, Fl.Code.op{Fl.Op.ctor{k0, as}, d}, p):
  So9Q0Tz.step.op(own9, top9, gs, x, n, p, Fl.Op.ctor{k0, as}, d,
    +v => +ev => +terms => ctor.op(own9, top9, gs, ag, x, fine, n, k0, as, d, room, p, at, fits, v, So.mapped(Fl.Atom.vals(Sp.Pt.e(p), as), vs => Fl.Val.pack(k0, vs), v, ev), terms, ih))

def con.use(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +x: Ss.Fix, +p: Nat, +a: Fl.Atom, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(2n, room)), +u: Fl.Val, +v: Fl.Val, +i: Sv.Ad, +j: Sv.Ad, +g1: {SpQ.Pt.eval(own9, pt, a) == Some{Sv.Val.word(u, i)} : Maybe<&2, Nt.Wd>}, +g2: {SpQ.Pt.eval(own9, pt, b) == Some{Sv.Val.word(v, j)} : Maybe<&2, Nt.Wd>}, good: Ss.T(Re.Val.is_good(Fl.Val.con{u, v}, Re.Place.value{})), ih: Sn9Q0Tz.Continue(own9, top9, gs, x, 1n+p, d, room),
  +ag: Hv.Fine(gs), +fine: SsQ.Fix.fine(own9, x), +here: SsQTz.Here.live(own9, x, Sp.Pt.h(pt)), r: SsQTz.Gives(own9, x, 2n, Sp.Pt.h(pt), Re.Tree.of(Fl.Val.con{u, v}), Ss9Q.Helper.run(own9, gs, x, p, Sl.Rt.cons(), [Sv.Val.word(u, i), Sv.Val.word(v, j)], Sp.Pt.h(pt)))) -> Sn9Q0Tz.Pt.goal(own9, top9, gs, x, 1n+p, d, pt, Fl.Val.con{u, v}, Nt.Ins.call{Sl.Rt.cons(), [Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)], Sn.Pt.bind(pt, d)}):
  match r:
    case Tuple{+w, Tuple{+l, Tuple{+g, Tuple{live, Tuple{+after, holds}}}}}:
      Sc9Q0Tz.call.ret(own9, top9, gs, x, Sn.Code.steps(x), 1n, p, Sn.Pt.next(pt, d, Fl.Val.con{u, v}), Sl.Rt.cons(), [Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)], Sn.Pt.bind(pt, d), Sp.Pt.ls(pt), Sp.Pt.h(pt), gs, [Sv.Val.word(u, i), Sv.Val.word(v, j)], w, l,
        ScQ.exps.con(own9, Sp.Pt.h(pt), Sp.Pt.exp(pt, a), [Sp.Pt.exp(pt, b)], Sp.Pt.ls(pt), Sv.Val.word(u, i), [Sv.Val.word(v, j)], g1, ScQ.exps.one(own9, Sp.Pt.h(pt), Sp.Pt.exp(pt, b), Sp.Pt.ls(pt), Sv.Val.word(v, j), g2)), g, NwQ.one(own9, x, 2n, Sp.Pt.h(pt), l, after, NwQTz.helper(own9, gs, ag, x, fine, Sp.Pt.h(pt), here, p, Sl.Rt.cons(), {==}, [Sv.Val.word(u, i), Sv.Val.word(v, j)], w, l, g)),
        Sa9Q0Tz.bind.point(own9, top9, gs, x, 1n+p, d, 2n, room, pt, at, Fl.Val.con{u, v}, l, live, after, w, holds, good, ih), {==})

def con.go(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +ag: Hv.Fine(gs), n: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +a: Fl.Atom, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(2n, room)), +u: Fl.Val, +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(u)), i1: Hp.Ex(Sv.Ad, j => StQ.Given(own9, pt, a, u, j)), i2: Hp.Ex(Sv.Ad, j => StQ.Given(own9, pt, b, v, j)), ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) -> Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, Fl.Val.con{u, v}, Nt.Ins.call{Sl.Rt.cons(), [Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)], Sn.Pt.bind(pt, d)}):
  match n i1 i2:
    case 0n _ _:
      Sn9Q0Tz.ends.more(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, 0n, Sn.Pt.next(pt, d, Fl.Val.con{u, v}), Sn9Q0.Pt.run(own9, gs, x, pt, 0n, Nt.Ins.call{Sl.Rt.cons(), [Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)], Sn.Pt.bind(pt, d)}), {==}, {==})
    case 1n+(+p) Tuple{+i, Tuple{+o1, Tuple{+g1, h1}}} Tuple{+j, Tuple{+o2, Tuple{+g2, h2}}}:
      +good = K.and.i(Fl.Val.is_term(u) && Re.Val.is_good(u, Re.Place.value{}), Re.Val.is_good(v, Re.Place.value{}), K.and.i(Fl.Val.is_term(u), Re.Val.is_good(u, Re.Place.value{}), term, o1), o2)
      con.use(own9, top9, gs, x, p, a, b, d, room, pt, at, u, v, i, j, g1, g2, good, ih,
        ag, fine, SaQ0Tz.at.live(own9, top9, x, Nat.add(2n, room), pt, at), Ss9QTz.cons(own9, gs, ag, x, fine, Sp.Pt.h(pt), SaQ0Tz.at.live(own9, top9, x, Nat.add(2n, room), pt, at), SaQ0Tz.at.room(own9, top9, x, 2n, room, pt, at, {==}), u, v, good, Sv.Val.word(u, i), Sv.Val.word(v, j), h1, h2, p))

def con.op(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +a: Fl.Atom, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(2n, room)), +fits: Ss.T(Fl.Op.fits(Fl.Op.con{a, b})), +y: Fl.Val,
  i: So.Both(Sp.Pt.val(pt, a), Sp.Pt.val(pt, b), x => y => Some{Fl.Val.con{x, y}}, y), +terms: Ss.T(Fl.Op.is_fine(Fl.Op.con{a, b}, Sp.Pt.e(pt))), ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) -> Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, y, Nt.Ins.call{Sl.Rt.cons(), [Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)], Sn.Pt.bind(pt, d)}):
  match i:
    case Tuple{+u, Tuple{+v, Tuple{+e1, Tuple{+e2, e3}}}}:
      %K.some.inj(Fl.Val, Fl.Val.con{u, v}, y, e3) : Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, _, Nt.Ins.call{Sl.Rt.cons(), [Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)], Sn.Pt.bind(pt, d)})
      con.go(own9, top9, gs, ag, n, x, fine, a, b, d, room, pt, at, u, v, So.term.of(Sp.Pt.val(pt, a), u, e1, terms), StQ.given.word(own9, pt, a, u, SnQ0Tz.atom.word(own9, top9, a, pt, x, fine, Nat.add(2n, room), at, K.and.l(Fl.Atom.fits(a), Fl.Atom.fits(b), fits), u, e1)),
        StQ.given.word(own9, pt, b, v, SnQ0Tz.atom.word(own9, top9, b, pt, x, fine, Nat.add(2n, room), at, K.and.r(Fl.Atom.fits(a), Fl.Atom.fits(b), fits), v, e2)), ih)

def sim.con(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +a: Fl.Atom, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +p: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, p, Nat.add(2n, room)), +fits: Ss.T(Fl.Op.fits(Fl.Op.con{a, b})), ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) -> Sn9Q0Tz.Sim(own9, top9, gs, x, n, Fl.Code.op{Fl.Op.con{a, b}, d}, p):
  So9Q0Tz.step.op(own9, top9, gs, x, n, p, Fl.Op.con{a, b}, d,
    +v => +ev => +terms => con.op(own9, top9, gs, ag, x, fine, n, a, b, d, room, p, at, fits, v, So.both(Sp.Pt.val(p, a), Sp.Pt.val(p, b), x => y => Some{Fl.Val.con{x, y}}, v, ev), terms, ih))
