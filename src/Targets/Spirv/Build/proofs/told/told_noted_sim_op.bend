# sim_op.bend, for an engine that may refuse. Made by handover/inside/told_alone.py

import Base
import ./told_noted_own_sim_pt.bend as SpQ0Tz
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/sim_pt.bend as Sp
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../lane_tops.bend as Tp
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Select/proofs/sim_env.bend as Se
import ./told_noted_sim_spec.bend as Ss9Q0Tz
import ./told_noted_sim_end.bend as Sn9Q0Tz
import ../../../../shared/roles/proofs/closed.bend as Cl
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Select/proofs/sim_op.bend as Own9
import ../../../../../Compiler/Select/proofs/sim_path.bend as Ph
import ./told_noted_sim_test.bend as St9Q0Tz
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Select/proofs/sim_end.bend as Sn
import ../noted/sim_end.bend as Sn9Q0
import ../../../../../Compiler/Select/proofs/own/sim_pt.bend as SpQ
import ./told_own_sim_spec.bend as SsQTz
import ./told_noted_sim_atoms.bend as Sa9Q0Tz
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Native/proofs/logged.bend as Lg
import ../../../../../Compiler/Runtime/proofs/lane_marked.bend as Mk
import ../../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ./told_noted_own_sim_atoms.bend as SaQ0Tz
import ./told_own_sim_heap.bend as ShQTz
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Select/proofs/sim_heap.bend as Sh
import ../../../../../Book/impl.bend as Bk
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Select/proofs/own/sim_op.bend as Own9Q
import ../../../../../Compiler/Select/proofs/sim_atoms.bend as Sa
import ../../../../../Compiler/Select/proofs/own/sim_atoms.bend as SaQ
import ../../../../../Compiler/Select/proofs/own/sim_call.bend as ScQ
import ../../../../../Compiler/Select/proofs/own/sim_end.bend as SnQ
import ./told_noted_own_sim_end.bend as SnQ0Tz
import ../../../../../Compiler/Select/proofs/own/sim_env.bend as SeQ
import ../../../../../Compiler/Select/proofs/valid.bend as Vd
import ../../../../../Compiler/Select/proofs/valid_head.bend as H
import ../noted/proofs_leg_run.bend as Lr0
import ../../../../../Compiler/Select/proofs/own/frames_good.bend as SgQ

def lane.of(+own9: Ow.Own, +top9: Tp.Top, +x: Ss.Fix, +a: Nat, p: Sp.Pt, at: SpQ0Tz.At(own9, top9, x, p, a)) -> Tp.Is.lane(own9):
  match p at:
    case Sp.Pt{+env, +k, +n, +ls, +h, +e, +fs} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{il, _}}}}}}}}:
      il

def got.last(+own9: Ow.Own, +top9: Tp.Top, +x: Ss.Fix, +a: Nat, p: Sp.Pt, at: SpQ0Tz.At(own9, top9, x, p, a), +w: Nt.Wd) -> {Nt.Wds.get(Nt.Wds.snoc(Sp.Pt.ls(p), w), Sp.Pt.n(p)) == Some{w} : Maybe<&2, Nt.Wd>}:
  match p at:
    case Sp.Pt{+env, +k, +n, +ls, +h, +e, +fs} Tuple{_, Tuple{_, Tuple{len, _}}}:
      (%len : {Nt.Wds.get(Nt.Wds.snoc(ls, w), _) == Some{w} : Maybe<&2, Nt.Wd>}; Se.get.last(ls, w))

def with.op(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +h0: Ss.Here, +x: Ss.Fix, -y: Nat, -k: Nat, -n: Nat, +s: Fl.State, +l: Ph.Inner(s), -m: Maybe<&2, Fl.Val>, -b: Bool, -f: Fl.Val -> Fl.Step, -r: Nt.Res, o: Own9.Has(Ss.Fix.bs(x), s, m, b, f),
  go: @+v: Fl.Val -> {m == Some{v} : Maybe<&2, Fl.Val>} -> Ss.T(b) -> Ss9Q0Tz.Ends(own9, top9, gs, h0, x, y, k, n, f(v), r)) -> Ss9Q0Tz.Ends(own9, top9, gs, h0, x, y, k, n, Fl.Step.next{s}, r):
  match o:
    case Inl{e}:
      Sn9Q0Tz.ends.wrong(own9, top9, gs, h0, x, y, k, n, s, r, e)
    case Inr{Tuple{+v, Tuple{+ev, Tuple{fine, es}}}}:
      Sn9Q0Tz.ends.go(own9, top9, gs, h0, x, y, k, n, s, l, f(v), r, r, es, {==}, go(v, ev, fine))

def step.op(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +x: Ss.Fix, +n: Nat, +pt: Sp.Pt, +o: Fl.Op, +d: Fl.Code,
  go: @+v: Fl.Val -> {Fl.Op.run(o, Sp.Pt.e(pt)) == Some{v} : Maybe<&2, Fl.Val>} -> Ss.T(Fl.Op.is_fine(o, Sp.Pt.e(pt))) ->
    Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, v, Sl.Op.ins(o, Sp.Pt.env(pt), Sp.Pt.n(pt), Sn.Pt.bind(pt, d)))) ->
  Ss9Q0Tz.Ends(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Sn.Pt.step(pt, Fl.Code.op{o, d}),
    Sn9Q0.Pt.run(own9, gs, x, pt, n, Sn.Gen.code(Sl.Gen.with(Sl.Code.gen(d, Sl.Env.snoc(Sp.Pt.env(pt), Sp.Pt.loc(pt)), Sp.Pt.k(pt), 1n+Sp.Pt.n(pt)), Fl.Op.room(o), i => Sl.Op.ins(o, Sp.Pt.env(pt), Sp.Pt.n(pt), i))))):
  +s = {Fl.State{Fl.Code.op{o, d}, Sp.Pt.e(pt), Sp.Pt.fs(pt)} : Fl.State}
  St9Q0Tz.ends.with(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Sl.Code.gen(d, Sl.Env.snoc(Sp.Pt.env(pt), Sp.Pt.loc(pt)), Sp.Pt.k(pt), 1n+Sp.Pt.n(pt)), Fl.Op.room(o),
    i => Sl.Op.ins(o, Sp.Pt.env(pt), Sp.Pt.n(pt), i), Sp.Pt.ls(pt), SpQ.Pt.state(own9, pt), gs,
    with.op(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, s, {==}, Fl.Op.run(o, Sp.Pt.e(pt)), Fl.Op.is_fine(o, Sp.Pt.e(pt)), v => Sn.Pt.next(pt, d, v),
      Sn9Q0.Pt.run(own9, gs, x, pt, n, Sl.Op.ins(o, Sp.Pt.env(pt), Sp.Pt.n(pt), Sn.Pt.bind(pt, d))),
      Own9.has.step(Fl.Op.run(o, Sp.Pt.e(pt)), Fl.Op.is_fine(o, Sp.Pt.e(pt)), Ss.Fix.bs(x), s, v => Sn.Pt.next(pt, d, v), {==}, {==}), go))

def cell.point(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +x: Ss.Fix, +n: Nat, +d: Fl.Code, +a: Nat, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(a, room)), +v: Fl.Val, +t: Nt.Cell, +ws: List<&2, Nt.Wd>, +zs: Gc.Tree, +tree: {Gc.Tree.cell{t, Nt.Cell.is_data(t, ws), zs} == Re.Tree.of(v) : Gc.Tree},
  +len: {Nv.Wds.length(ws) == a : Nat}, good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room),
  +w: Nt.Wd, +i: Ss.Here, live: SsQTz.Here.live(own9, x, i), after: SsQ.Here.after(own9, Nv.Wds.length(ws), Sp.Pt.h(pt), i), +holds: SsQ.Here.holds(own9, i, Gc.Tree.cell{t, Nt.Cell.is_data(t, ws), zs}, w), no: {Mk.is_frame(t) == False{} : Bool}) ->
  Ss9Q0Tz.Ends(own9, top9, gs, i, x, Sn.Code.steps(x), 1n, n, Sn.Pt.next(pt, d, v), Lg.Log(t, w, Lg.run(n, Sn.Pt.bind(pt, d), Nt.Wds.snoc(Sp.Pt.ls(pt), w), SsQ.Here.state(own9, i), gs))):
  %Equal.sym(Nt.Res, Lg.Log(t, w, Lg.run(n, Sn.Pt.bind(pt, d), Nt.Wds.snoc(Sp.Pt.ls(pt), w), SsQ.Here.state(own9, i), gs)), Lg.run(n, Sn.Pt.bind(pt, d), Nt.Wds.snoc(Sp.Pt.ls(pt), w), SsQ.Here.state(own9, i), gs), Tp.log.not(t, w, Lg.run(n, Sn.Pt.bind(pt, d), Nt.Wds.snoc(Sp.Pt.ls(pt), w), SsQ.Here.state(own9, i), gs), no)) : Ss9Q0Tz.Ends(own9, top9, gs, i, x, Sn.Code.steps(x), 1n, n, Sn.Pt.next(pt, d, v), _)
  Sa9Q0Tz.bind.point(own9, top9, gs, x, n, d, a, room, pt, at, v, i, live, (%len : SsQ.Here.after(own9, _, Sp.Pt.h(pt), i); after), w, (%tree : SsQ.Here.holds(own9, i, _, w); holds), good, ih)

def cell.op(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +d: Fl.Code, +a: Nat, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(a, room)), +v: Fl.Val, +t: Nt.Cell, +es: List<&2, Nt.Exp>, +ws: List<&2, Nt.Wd>, +zs: Gc.Tree,
  exps: {Nt.State.exps(SpQ.Pt.state(own9, pt), es, Sp.Pt.ls(pt)) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, +all: SsQ.Here.all(own9, Sp.Pt.h(pt), zs, ws), +fr9: Ow.Fresh(own9, t, zs), +shape: Hp.Cell.shape(t, ws), +tree: {Gc.Tree.cell{t, Nt.Cell.is_data(t, ws), zs} == Re.Tree.of(v) : Gc.Tree},
  +len: {Nv.Wds.length(ws) == a : Nat}, good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room), +no: {Mk.is_frame(t) == False{} : Bool}) -> Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, v, Nt.Ins.cell{t, es, Sn.Pt.bind(pt, d)}):
  Sa9Q0Tz.cell.use(own9, top9, gs, x, fine, Sn.Code.steps(x), 1n, n, Sn.Pt.next(pt, d, v), t, es, Sn.Pt.bind(pt, d), Sp.Pt.ls(pt), Sp.Pt.h(pt), SaQ0Tz.at.live(own9, top9, x, Nat.add(a, room), pt, at), gs, ws, zs, exps,
    ShQTz.cell(own9, x, fine, Sp.Pt.h(pt), SaQ0Tz.at.live(own9, top9, x, Nat.add(a, room), pt, at), t, ws, zs, all, fr9, shape, (%Equal.sym(Nat, Nv.Wds.length(ws), a, len) : Ss.Here.room(Sp.Pt.h(pt), _); SaQ0Tz.at.room(own9, top9, x, a, room, pt, at, (%len : Ss.T(Nat.is_lt(0n, _)); Sh.shape.some(t, ws, shape))))),
    +w => +i => +live => +after => +holds => cell.point(own9, top9, gs, x, n, d, a, room, pt, at, v, t, ws, zs, tree, len, good, ih, w, i, live, after, holds, no))

def tup.go(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +q1: Bk.Quan, +a: Fl.Atom, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(2n, room)), +u1: Fl.Val, +u2: Fl.Val, w1: SnQ.Atom.word(own9, pt, a, u1), w2: SnQ.Atom.word(own9, pt, b, u2),
  +t1: Ss.T(Fl.Val.is_term(u1)), +t2: Ss.T(Fl.Val.is_term(u2)), ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) -> Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, Fl.Val.tup{q1, u1, u2}, Nt.Ins.cell{Nt.Cell.pair{q1}, [Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)], Sn.Pt.bind(pt, d)}):
  match w1 w2:
    case Tuple{Tuple{+w, Tuple{g1, +h1}}, +o1} Tuple{Tuple{+y, Tuple{g2, +h2}}, +o2}:
      cell.op(own9, top9, gs, x, fine, n, d, 2n, room, pt, at, Fl.Val.tup{q1, u1, u2}, Nt.Cell.pair{q1}, [Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)], [w, y], Re.Pair.trees(Re.Tree.of(u1), Re.Tree.of(u2)),
        ScQ.exps.con(own9, Sp.Pt.h(pt), Sp.Pt.exp(pt, a), [Sp.Pt.exp(pt, b)], Sp.Pt.ls(pt), w, [y], g1, ScQ.exps.one(own9, Sp.Pt.h(pt), Sp.Pt.exp(pt, b), Sp.Pt.ls(pt), y, g2)), Own9Q.all.two(own9, Sp.Pt.h(pt), Re.Tree.of(u1), Re.Tree.of(u2), w, y, h1, h2), Unit{}, {==},
        Own9.cell.eq(Nt.Cell.pair{q1}, Nt.Cell.is_data(Nt.Cell.pair{q1}, [w, y]), Fl.Val.is_data(Fl.Val.tup{q1, u1, u2}), Re.Pair.trees(Re.Tree.of(u1), Re.Tree.of(u2)),
          Sa.pair.data(q1, u1, u2, w, y, SaQ.word.is_data(own9, u1, w, Sp.Pt.h(pt), t1, o1, h1), SaQ.word.is_data(own9, u2, y, Sp.Pt.h(pt), t2, o2, h2))), {==},
        K.and.i(Fl.Val.is_term(u1) && Fl.Val.is_term(u2) && Re.Val.is_good(u1, Re.Place.value{}), Re.Val.is_good(u2, Re.Place.value{}), K.and.i(Fl.Val.is_term(u1) && Fl.Val.is_term(u2), Re.Val.is_good(u1, Re.Place.value{}),
          K.and.i(Fl.Val.is_term(u1), Fl.Val.is_term(u2), t1, t2), o1), o2), ih, {==})

def tup.op(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +q1: Bk.Quan, +a: Fl.Atom, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(2n, room)), +fits: Ss.T(Fl.Op.fits(Fl.Op.tup{q1, a, b})), +v: Fl.Val,
  i: Own9.Both(Sp.Pt.val(pt, a), Sp.Pt.val(pt, b), x => y => Some{Fl.Val.tup{q1, x, y}}, v), +terms: Ss.T(Fl.Op.is_fine(Fl.Op.tup{q1, a, b}, Sp.Pt.e(pt))), ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) ->
  Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, v, Nt.Ins.cell{Nt.Cell.pair{q1}, [Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)], Sn.Pt.bind(pt, d)}):
  match i:
    case Tuple{+u1, Tuple{+u2, Tuple{+e1, Tuple{+e2, e3}}}}:
      %K.some.inj(Fl.Val, Fl.Val.tup{q1, u1, u2}, v, e3) : Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, _, Nt.Ins.cell{Nt.Cell.pair{q1}, [Sp.Pt.exp(pt, a), Sp.Pt.exp(pt, b)], Sn.Pt.bind(pt, d)})
      tup.go(own9, top9, gs, x, fine, n, q1, a, b, d, room, pt, at, u1, u2, SnQ0Tz.atom.word(own9, top9, a, pt, x, fine, Nat.add(2n, room), at, K.and.l(Fl.Atom.fits(a), Fl.Atom.fits(b), fits), u1, e1), SnQ0Tz.atom.word(own9, top9, b, pt, x, fine, Nat.add(2n, room), at, K.and.r(Fl.Atom.fits(a), Fl.Atom.fits(b), fits), u2, e2),
        Own9.term.of(Sp.Pt.val(pt, a), u1, e1, K.and.l(Fl.Atom.is_term(Sp.Pt.e(pt), a), Fl.Atom.is_term(Sp.Pt.e(pt), b), terms)), Own9.term.of(Sp.Pt.val(pt, b), u2, e2, K.and.r(Fl.Atom.is_term(Sp.Pt.e(pt), a), Fl.Atom.is_term(Sp.Pt.e(pt), b), terms)), ih)

def sim.tup(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +q1: Bk.Quan, +a: Fl.Atom, +b: Fl.Atom, +d: Fl.Code, +room: Nat, +p: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, p, Nat.add(2n, room)), +fits: Ss.T(Fl.Op.fits(Fl.Op.tup{q1, a, b})), ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) -> Sn9Q0Tz.Sim(own9, top9, gs, x, n, Fl.Code.op{Fl.Op.tup{q1, a, b}, d}, p):
  step.op(own9, top9, gs, x, n, p, Fl.Op.tup{q1, a, b}, d,
    +v => +ev => +terms => tup.op(own9, top9, gs, x, fine, n, q1, a, b, d, room, p, at, fits, v, Own9.both(Sp.Pt.val(p, a), Sp.Pt.val(p, b), x => y => Some{Fl.Val.tup{q1, x, y}}, v, ev), terms, ih))

def fun.con(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +f: Nt.Fn, +a: Fl.Atom, +rest: List<&2, Fl.Atom>, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(1n+List.length(&2, Fl.Atom, Con{a, rest}), room)), +vs: Fl.Val,
  high: Gc.Le(Nat.add(1n, 1n+List.length(&2, Fl.Atom, rest)), Nt.Cell.limit()), +len: {Fl.Val.length(vs) == 1n+List.length(&2, Nt.Exp, Sp.Pt.exps(pt, rest)) : Nat}, w: SaQ.Atoms.word(own9, pt, Con{a, rest}, vs), ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) -> Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, Fl.Val.fun{f, vs}, Sl.Hold.cell(Sp.Pt.exps(pt, Con{a, rest}), Nt.Wd.fun{f}, Nt.Cell.fun{}, f, Sn.Pt.bind(pt, d))):
  match w:
    case Tuple{+good, Tuple{+ws, Tuple{g, +all}}}:
      +lw = Equal.trans(Nat, Nv.Wds.length(ws), Fl.Val.length(vs), 1n+List.length(&2, Nt.Exp, Sp.Pt.exps(pt, rest)), SaQ.all.length(own9, Sp.Pt.h(pt), vs, ws, good, all), len)
      cell.op(own9, top9, gs, x, fine, n, d, 2n+List.length(&2, Fl.Atom, rest), room, pt, at, Fl.Val.fun{f, vs}, Nt.Cell.fun{}, Con{Nt.Exp.imm{Own9.Fields.header(pt, f, rest)}, Sp.Pt.exps(pt, Con{a, rest})}, Con{Own9.Fields.header(pt, f, rest), ws}, Gc.Tree.con{Gc.Tree.leaf{Own9.Fields.header(pt, f, rest)}, Re.Val.tree(vs, True{})},
        ScQ.exps.con(own9, Sp.Pt.h(pt), Nt.Exp.imm{Own9.Fields.header(pt, f, rest)}, Sp.Pt.exps(pt, Con{a, rest}), Sp.Pt.ls(pt), Own9.Fields.header(pt, f, rest), ws, SeQ.exp.imm(own9, Sp.Pt.h(pt), Own9.Fields.header(pt, f, rest), Sp.Pt.ls(pt)), g),
        SaQ.all.con(own9, Sp.Pt.h(pt), Gc.Tree.leaf{Own9.Fields.header(pt, f, rest)}, Re.Val.tree(vs, True{}), Own9.Fields.header(pt, f, rest), ws, SpQ.leaf.here(own9, Sp.Pt.h(pt), Own9.Fields.header(pt, f, rest), {==}), all), Unit{},
        Own9.fun.shape(2n+List.length(&2, Nt.Exp, Sp.Pt.exps(pt, rest)), f, ws, Nat.add(1n, 1n+List.length(&2, Fl.Atom, rest)), Equal.cong(Nat, Nat, x => 2n+x, List.length(&2, Fl.Atom, rest), List.length(&2, Nt.Exp, Sp.Pt.exps(pt, rest)), Equal.sym(Nat, List.length(&2, Nt.Exp, Sp.Pt.exps(pt, rest)), List.length(&2, Fl.Atom, rest), Sa.exps.length(rest, Sp.Pt.env(pt)))),
          Equal.cong(Nat, Nat, x => 1n+x, 1n+List.length(&2, Nt.Exp, Sp.Pt.exps(pt, rest)), Nv.Wds.length(ws), Equal.sym(Nat, Nv.Wds.length(ws), 1n+List.length(&2, Nt.Exp, Sp.Pt.exps(pt, rest)), lw)), K.le.add(2n, List.length(&2, Nt.Exp, Sp.Pt.exps(pt, rest))), high),
        Own9.held.eq(Fl.Val.length(vs), List.length(&2, Nt.Exp, Sp.Pt.exps(pt, rest)), Nt.Wd.fun{f}, Nt.Cell.fun{}, f, Re.Val.tree(vs, True{}), len),
        (%Sa.exps.length(rest, Sp.Pt.env(pt)) : {1n+Nv.Wds.length(ws) == 2n+_ : Nat}; Equal.cong(Nat, Nat, x => 1n+x, Nv.Wds.length(ws), 1n+List.length(&2, Nt.Exp, Sp.Pt.exps(pt, rest)), lw)), good, ih, {==})

def fun.pair(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +f: Nt.Fn, +a: Fl.Atom, +rest: List<&2, Fl.Atom>, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(1n+List.length(&2, Fl.Atom, Con{a, rest}), room)), +vs: Fl.Val, +ev: {Fl.Atom.vals(Sp.Pt.e(pt), Con{a, rest}) == Some{vs} : Maybe<&2, Fl.Val>},
  p: K.P2(Vd.T(Fl.Atom.fits(a) && Fl.Atoms.fit(rest)), Gc.Le(Nat.add(1n, 1n+List.length(&2, Fl.Atom, rest)), Nt.Cell.limit())), ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) -> Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, Fl.Val.fun{f, vs}, Sl.Hold.cell(Sp.Pt.exps(pt, Con{a, rest}), Nt.Wd.fun{f}, Nt.Cell.fun{}, f, Sn.Pt.bind(pt, d))):
  (fits, high) = p
  fun.con(own9, top9, gs, x, fine, n, f, a, rest, d, room, pt, at, vs, high, Own9.rest.length(a, rest, Sp.Pt.env(pt), Sp.Pt.e(pt), vs, ev), SaQ0Tz.atoms.word(own9, top9, Con{a, rest}, pt, x, fine, Nat.add(2n+List.length(&2, Fl.Atom, rest), room), at, fits, vs, ev), ih)

def fun.go(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), as: List<&2, Fl.Atom>, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +f: Nt.Fn, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(1n+List.length(&2, Fl.Atom, as), room)), fits: Vd.T(Fl.Atoms.hold(as, 1n)), +vs: Fl.Val, +ev: {Fl.Atom.vals(Sp.Pt.e(pt), as) == Some{vs} : Maybe<&2, Fl.Val>}, ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) ->
  Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, Fl.Val.fun{f, vs}, Sl.Hold.cell(Sp.Pt.exps(pt, as), Nt.Wd.fun{f}, Nt.Cell.fun{}, f, Sn.Pt.bind(pt, d))):
  match as:
    case Nil{}:
      %K.some.inj(Fl.Val, Fl.Val.nil{}, vs, ev) : Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, Fl.Val.fun{f, _}, Sl.Hold.cell(Sp.Pt.exps(pt, Nil{}), Nt.Wd.fun{f}, Nt.Cell.fun{}, f, Sn.Pt.bind(pt, d)))
      St9Q0Tz.ends.same(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Sn.Pt.next(pt, d, Fl.Val.fun{f, Fl.Val.nil{}}), Sn9Q0.Pt.run(own9, gs, x, pt, n, Sl.Hold.cell(Sp.Pt.exps(pt, Nil{}), Nt.Wd.fun{f}, Nt.Cell.fun{}, f, Sn.Pt.bind(pt, d))), Lg.run(n, Sn.Pt.bind(pt, d), Nt.Wds.snoc(Sp.Pt.ls(pt), Nt.Wd.fun{f}), SpQ.Pt.state(own9, pt), gs), Lr0.run.let(n, Nt.Exp.imm{Nt.Wd.fun{f}}, Sn.Pt.bind(pt, d), Sp.Pt.ls(pt), SpQ.Pt.state(own9, pt), gs, Nt.Wd.fun{f}, SeQ.exp.imm(own9, Sp.Pt.h(pt), Nt.Wd.fun{f}, Sp.Pt.ls(pt))),
        Sa9Q0Tz.bind.point(own9, top9, gs, x, n, d, 1n, room, pt, at, Fl.Val.fun{f, Fl.Val.nil{}}, Sp.Pt.h(pt), SaQ0Tz.at.live(own9, top9, x, Nat.add(1n, room), pt, at), Own9Q.after.same(own9, 1n, Sp.Pt.h(pt)), Nt.Wd.fun{f}, SpQ.leaf.here(own9, Sp.Pt.h(pt), Nt.Wd.fun{f}, {==}), {==}, ih))
    case Con{+a, +rest}:
      fun.pair(own9, top9, gs, x, fine, n, f, a, rest, d, room, pt, at, vs, ev, H.hold.con(a, rest, 1n, fits), ih)

def fun.op(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +f: Nt.Fn, +as: List<&2, Fl.Atom>, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(1n+List.length(&2, Fl.Atom, as), room)), +fits: Ss.T(Fl.Atoms.hold(as, 1n)), +v: Fl.Val,
  i: Own9.Mapped(Fl.Atom.vals(Sp.Pt.e(pt), as), vs => Fl.Val.fun{f, vs}, v), ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) -> Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, v, Sl.Hold.cell(Sp.Pt.exps(pt, as), Nt.Wd.fun{f}, Nt.Cell.fun{}, f, Sn.Pt.bind(pt, d))):
  match i:
    case Tuple{+vs, Tuple{+ev, e3}}:
      %e3 : Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, _, Sl.Hold.cell(Sp.Pt.exps(pt, as), Nt.Wd.fun{f}, Nt.Cell.fun{}, f, Sn.Pt.bind(pt, d)))
      fun.go(own9, top9, gs, as, x, fine, n, f, d, room, pt, at, fits, vs, ev, ih)

def sim.fun(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +f: Nt.Fn, +as: List<&2, Fl.Atom>, +d: Fl.Code, +room: Nat, +p: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, p, Nat.add(1n+List.length(&2, Fl.Atom, as), room)), +fits: Ss.T(Fl.Op.fits(Fl.Op.fun{f, as})), ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) -> Sn9Q0Tz.Sim(own9, top9, gs, x, n, Fl.Code.op{Fl.Op.fun{f, as}, d}, p):
  step.op(own9, top9, gs, x, n, p, Fl.Op.fun{f, as}, d,
    +v => +ev => +terms => fun.op(own9, top9, gs, x, fine, n, f, as, d, room, p, at, fits, v, Own9.mapped(Fl.Atom.vals(Sp.Pt.e(p), as), vs => Fl.Val.fun{f, vs}, v, ev), ih))

def exp.con(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +f: Nt.Fn, +a: Fl.Atom, +rest: List<&2, Fl.Atom>, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(1n+List.length(&2, Fl.Atom, Con{a, rest}), room)), +vs: Fl.Val,
  high: Gc.Le(Nat.add(1n, 1n+List.length(&2, Fl.Atom, rest)), Nt.Cell.limit()), +len: {Fl.Val.length(vs) == 1n+List.length(&2, Nt.Exp, Sp.Pt.exps(pt, rest)) : Nat}, w: SaQ.Atoms.word(own9, pt, Con{a, rest}, vs), ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) -> Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, Fl.Val.exp{f, vs}, Sl.Hold.cell(Sp.Pt.exps(pt, Con{a, rest}), Nt.Wd.exp{f}, Nt.Cell.exp{}, f, Sn.Pt.bind(pt, d))):
  match w:
    case Tuple{+good, Tuple{+ws, Tuple{g, +all}}}:
      +lw = Equal.trans(Nat, Nv.Wds.length(ws), Fl.Val.length(vs), 1n+List.length(&2, Nt.Exp, Sp.Pt.exps(pt, rest)), SaQ.all.length(own9, Sp.Pt.h(pt), vs, ws, good, all), len)
      cell.op(own9, top9, gs, x, fine, n, d, 2n+List.length(&2, Fl.Atom, rest), room, pt, at, Fl.Val.exp{f, vs}, Nt.Cell.exp{}, Con{Nt.Exp.imm{Own9.Fields.header(pt, f, rest)}, Sp.Pt.exps(pt, Con{a, rest})}, Con{Own9.Fields.header(pt, f, rest), ws}, Gc.Tree.con{Gc.Tree.leaf{Own9.Fields.header(pt, f, rest)}, Re.Val.tree(vs, True{})},
        ScQ.exps.con(own9, Sp.Pt.h(pt), Nt.Exp.imm{Own9.Fields.header(pt, f, rest)}, Sp.Pt.exps(pt, Con{a, rest}), Sp.Pt.ls(pt), Own9.Fields.header(pt, f, rest), ws, SeQ.exp.imm(own9, Sp.Pt.h(pt), Own9.Fields.header(pt, f, rest), Sp.Pt.ls(pt)), g),
        SaQ.all.con(own9, Sp.Pt.h(pt), Gc.Tree.leaf{Own9.Fields.header(pt, f, rest)}, Re.Val.tree(vs, True{}), Own9.Fields.header(pt, f, rest), ws, SpQ.leaf.here(own9, Sp.Pt.h(pt), Own9.Fields.header(pt, f, rest), {==}), all), Unit{},
        Own9.exp.shape(2n+List.length(&2, Nt.Exp, Sp.Pt.exps(pt, rest)), f, ws, Nat.add(1n, 1n+List.length(&2, Fl.Atom, rest)), Equal.cong(Nat, Nat, x => 2n+x, List.length(&2, Fl.Atom, rest), List.length(&2, Nt.Exp, Sp.Pt.exps(pt, rest)), Equal.sym(Nat, List.length(&2, Nt.Exp, Sp.Pt.exps(pt, rest)), List.length(&2, Fl.Atom, rest), Sa.exps.length(rest, Sp.Pt.env(pt)))),
          Equal.cong(Nat, Nat, x => 1n+x, 1n+List.length(&2, Nt.Exp, Sp.Pt.exps(pt, rest)), Nv.Wds.length(ws), Equal.sym(Nat, Nv.Wds.length(ws), 1n+List.length(&2, Nt.Exp, Sp.Pt.exps(pt, rest)), lw)), K.le.add(2n, List.length(&2, Nt.Exp, Sp.Pt.exps(pt, rest))), high),
        Own9.held.eq(Fl.Val.length(vs), List.length(&2, Nt.Exp, Sp.Pt.exps(pt, rest)), Nt.Wd.exp{f}, Nt.Cell.exp{}, f, Re.Val.tree(vs, True{}), len),
        (%Sa.exps.length(rest, Sp.Pt.env(pt)) : {1n+Nv.Wds.length(ws) == 2n+_ : Nat}; Equal.cong(Nat, Nat, x => 1n+x, Nv.Wds.length(ws), 1n+List.length(&2, Nt.Exp, Sp.Pt.exps(pt, rest)), lw)), good, ih, {==})

def exp.pair(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +f: Nt.Fn, +a: Fl.Atom, +rest: List<&2, Fl.Atom>, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(1n+List.length(&2, Fl.Atom, Con{a, rest}), room)), +vs: Fl.Val, +ev: {Fl.Atom.vals(Sp.Pt.e(pt), Con{a, rest}) == Some{vs} : Maybe<&2, Fl.Val>},
  p: K.P2(Vd.T(Fl.Atom.fits(a) && Fl.Atoms.fit(rest)), Gc.Le(Nat.add(1n, 1n+List.length(&2, Fl.Atom, rest)), Nt.Cell.limit())), ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) -> Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, Fl.Val.exp{f, vs}, Sl.Hold.cell(Sp.Pt.exps(pt, Con{a, rest}), Nt.Wd.exp{f}, Nt.Cell.exp{}, f, Sn.Pt.bind(pt, d))):
  (fits, high) = p
  exp.con(own9, top9, gs, x, fine, n, f, a, rest, d, room, pt, at, vs, high, Own9.rest.length(a, rest, Sp.Pt.env(pt), Sp.Pt.e(pt), vs, ev), SaQ0Tz.atoms.word(own9, top9, Con{a, rest}, pt, x, fine, Nat.add(2n+List.length(&2, Fl.Atom, rest), room), at, fits, vs, ev), ih)

def exp.go(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), as: List<&2, Fl.Atom>, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +f: Nt.Fn, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(1n+List.length(&2, Fl.Atom, as), room)), fits: Vd.T(Fl.Atoms.hold(as, 1n)), +vs: Fl.Val, +ev: {Fl.Atom.vals(Sp.Pt.e(pt), as) == Some{vs} : Maybe<&2, Fl.Val>}, ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) ->
  Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, Fl.Val.exp{f, vs}, Sl.Hold.cell(Sp.Pt.exps(pt, as), Nt.Wd.exp{f}, Nt.Cell.exp{}, f, Sn.Pt.bind(pt, d))):
  match as:
    case Nil{}:
      %K.some.inj(Fl.Val, Fl.Val.nil{}, vs, ev) : Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, Fl.Val.exp{f, _}, Sl.Hold.cell(Sp.Pt.exps(pt, Nil{}), Nt.Wd.exp{f}, Nt.Cell.exp{}, f, Sn.Pt.bind(pt, d)))
      St9Q0Tz.ends.same(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Sn.Pt.next(pt, d, Fl.Val.exp{f, Fl.Val.nil{}}), Sn9Q0.Pt.run(own9, gs, x, pt, n, Sl.Hold.cell(Sp.Pt.exps(pt, Nil{}), Nt.Wd.exp{f}, Nt.Cell.exp{}, f, Sn.Pt.bind(pt, d))), Lg.run(n, Sn.Pt.bind(pt, d), Nt.Wds.snoc(Sp.Pt.ls(pt), Nt.Wd.exp{f}), SpQ.Pt.state(own9, pt), gs), Lr0.run.let(n, Nt.Exp.imm{Nt.Wd.exp{f}}, Sn.Pt.bind(pt, d), Sp.Pt.ls(pt), SpQ.Pt.state(own9, pt), gs, Nt.Wd.exp{f}, SeQ.exp.imm(own9, Sp.Pt.h(pt), Nt.Wd.exp{f}, Sp.Pt.ls(pt))),
        Sa9Q0Tz.bind.point(own9, top9, gs, x, n, d, 1n, room, pt, at, Fl.Val.exp{f, Fl.Val.nil{}}, Sp.Pt.h(pt), SaQ0Tz.at.live(own9, top9, x, Nat.add(1n, room), pt, at), Own9Q.after.same(own9, 1n, Sp.Pt.h(pt)), Nt.Wd.exp{f}, SpQ.leaf.here(own9, Sp.Pt.h(pt), Nt.Wd.exp{f}, {==}), {==}, ih))
    case Con{+a, +rest}:
      exp.pair(own9, top9, gs, x, fine, n, f, a, rest, d, room, pt, at, vs, ev, H.hold.con(a, rest, 1n, fits), ih)

def exp.op(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +f: Nt.Fn, +as: List<&2, Fl.Atom>, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(1n+List.length(&2, Fl.Atom, as), room)), +fits: Ss.T(Fl.Atoms.hold(as, 1n)), +v: Fl.Val,
  i: Own9.Mapped(Fl.Atom.vals(Sp.Pt.e(pt), as), vs => Fl.Val.exp{f, vs}, v), ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) -> Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, v, Sl.Hold.cell(Sp.Pt.exps(pt, as), Nt.Wd.exp{f}, Nt.Cell.exp{}, f, Sn.Pt.bind(pt, d))):
  match i:
    case Tuple{+vs, Tuple{+ev, e3}}:
      %e3 : Sn9Q0Tz.Pt.goal(own9, top9, gs, x, n, d, pt, _, Sl.Hold.cell(Sp.Pt.exps(pt, as), Nt.Wd.exp{f}, Nt.Cell.exp{}, f, Sn.Pt.bind(pt, d)))
      exp.go(own9, top9, gs, as, x, fine, n, f, d, room, pt, at, fits, vs, ev, ih)

def sim.exp(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +f: Nt.Fn, +as: List<&2, Fl.Atom>, +d: Fl.Code, +room: Nat, +p: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, p, Nat.add(1n+List.length(&2, Fl.Atom, as), room)), +fits: Ss.T(Fl.Op.fits(Fl.Op.exp{f, as})), ih: Sn9Q0Tz.Continue(own9, top9, gs, x, n, d, room)) -> Sn9Q0Tz.Sim(own9, top9, gs, x, n, Fl.Code.op{Fl.Op.exp{f, as}, d}, p):
  step.op(own9, top9, gs, x, n, p, Fl.Op.exp{f, as}, d,
    +v => +ev => +terms => exp.op(own9, top9, gs, x, fine, n, f, as, d, room, p, at, fits, v, Own9.mapped(Fl.Atom.vals(Sp.Pt.e(p), as), vs => Fl.Val.exp{f, vs}, v, ev), ih))

def frame.point(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +x: Ss.Fix, +n: Nat, +d: Fl.Code, +a: Nat, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(a, room)), +f: Nt.Fn, +vs: Fl.Val, good: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), ih: @+t9: Tp.Top -> @+q: Sp.Pt -> SpQ0Tz.At(own9, t9, x, q, room) -> Sn9Q0Tz.Sim(own9, t9, gs, x, n, d, q),
  +w: Nt.Wd, +i: Ss.Here, live: SsQTz.Here.live(own9, x, i), after: SsQ.Here.after(own9, a, Sp.Pt.h(pt), i), +holds: SsQ.Here.holds(own9, i, Re.Frames.tree(Con{Fl.Frame{f, vs}, Sp.Pt.fs(pt)}), w)) ->
  Ss9Q0Tz.Ends(own9, Tp.Top{w, 1n+Tp.Top.len(top9)}, gs, i, x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Sp.Pt.e(pt), Con{Fl.Frame{f, vs}, Sp.Pt.fs(pt)}}}, Lg.run(n, Sn.Gen.code(Sl.Code.gen(d, Sp.Pt.env(pt), Sp.Pt.loc(pt), 1n+Sp.Pt.n(pt))), Nt.Wds.snoc(Sp.Pt.ls(pt), w), SsQ.Here.state(own9, i), gs)):
  +p1 = Sp.Pt.local(pt, w, i)
  ih(Tp.Top{w, 1n+Tp.Top.len(top9)}, Sp.Pt.frame(p1, Sp.Pt.loc(pt), Fl.Frame{f, vs}), SpQ0Tz.at.frame(own9, top9, x, room, p1, SpQ0Tz.at.local(own9, top9, x, a, room, pt, at, w, i, live, after), Sp.Pt.n(pt), w, got.last(own9, top9, x, Nat.add(a, room), pt, at, w), f, vs, SpQ0Tz.at.last(own9, top9, x, Nat.add(a, room), pt, at, w, i, Re.Frames.tree(Con{Fl.Frame{f, vs}, Sp.Pt.fs(pt)}), holds), good))

def push.made(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +x: Ss.Fix, +n: Nat, +d: Fl.Code, +a: Nat, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(a, room)), +f: Nt.Fn, +vs: Fl.Val, good: Ss.T(Re.Val.is_good(vs, Re.Place.held{})), ih: @+t9: Tp.Top -> @+q: Sp.Pt -> SpQ0Tz.At(own9, t9, x, q, room) -> Sn9Q0Tz.Sim(own9, t9, gs, x, n, d, q), +ws: List<&2, Nt.Wd>, +zs: Gc.Tree,
  tree: {Gc.Tree.cell{Nt.Cell.frame{}, Nt.Cell.is_data(Nt.Cell.frame{}, ws), zs} == Re.Frames.tree(Con{Fl.Frame{f, vs}, Sp.Pt.fs(pt)}) : Gc.Tree}, len: {Nv.Wds.length(ws) == a : Nat},
  +w: Nt.Wd, +i: Ss.Here, live: SsQTz.Here.live(own9, x, i), after: SsQ.Here.after(own9, Nv.Wds.length(ws), Sp.Pt.h(pt), i), holds: SsQ.Here.holds(own9, i, Gc.Tree.cell{Nt.Cell.frame{}, Nt.Cell.is_data(Nt.Cell.frame{}, ws), zs}, w)) ->
  Ss9Q0Tz.Ends(own9, Tp.Top{w, 1n+Tp.Top.len(top9)}, gs, i, x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Sp.Pt.e(pt), Con{Fl.Frame{f, vs}, Sp.Pt.fs(pt)}}}, Lg.run(n, Sn.Gen.code(Sl.Code.gen(d, Sp.Pt.env(pt), Sp.Pt.loc(pt), 1n+Sp.Pt.n(pt))), Nt.Wds.snoc(Sp.Pt.ls(pt), w), SsQ.Here.state(own9, i), gs)):
  frame.point(own9, top9, gs, x, n, d, a, room, pt, at, f, vs, good, ih, w, i, live, (%len : SsQ.Here.after(own9, _, Sp.Pt.h(pt), i); after), (%tree : SsQ.Here.holds(own9, i, _, w); holds))

def push.go(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +f: Nt.Fn, +as: List<&2, Fl.Atom>, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(Nat.add(2n, List.length(&2, Fl.Atom, as)), room)), +vs: Fl.Val, +lv: {Fl.Val.length(vs) == List.length(&2, Fl.Atom, as) : Nat}, high: Gc.Le(Nat.add(2n, List.length(&2, Fl.Atom, as)), Nt.Cell.limit()),
  w1: SaQ.Atoms.word(own9, pt, as, vs), w2: Tp.Held(own9, top9, Sp.Pt.k(pt), Sp.Pt.fs(pt), Sp.Pt.ls(pt), Sp.Pt.h(pt)), ih: @+t9: Tp.Top -> @+q: Sp.Pt -> SpQ0Tz.At(own9, t9, x, q, room) -> Sn9Q0Tz.Sim(own9, t9, gs, x, n, d, q)) -> Ss9Q0Tz.Ends(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Sp.Pt.e(pt), Con{Fl.Frame{f, vs}, Sp.Pt.fs(pt)}}}, Sn9Q0.Pt.run(own9, gs, x, pt, n, Nt.Ins.cell{Nt.Cell.frame{}, Con{Nt.Exp.imm{Nt.Wd.hdr{Nat.add(2n, List.length(&2, Fl.Atom, as)), f}}, Con{Sp.Pt.k(pt), Sp.Pt.exps(pt, as)}}, Sn.Gen.code(Sl.Code.gen(d, Sp.Pt.env(pt), Sp.Pt.loc(pt), 1n+Sp.Pt.n(pt)))})):
  match w1 w2:
    case Tuple{+good, Tuple{+ws, Tuple{g, +all}}} Tuple{+wk, Tuple{gk, Tuple{hk, ek}}}:
      +lw = Equal.trans(Nat, Nv.Wds.length(ws), Fl.Val.length(vs), List.length(&2, Fl.Atom, as), SaQ.all.length(own9, Sp.Pt.h(pt), vs, ws, good, all), lv)
      +ys = {Con{Nt.Wd.hdr{Nat.add(2n, List.length(&2, Fl.Atom, as)), f}, Con{wk, ws}} : List<&2, Nt.Wd>}
      +zs = {Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{Nat.add(2n, List.length(&2, Fl.Atom, as)), f}}, Gc.Tree.con{Re.Frames.tree(Sp.Pt.fs(pt)), Re.Val.tree(vs, True{})}} : Gc.Tree}
      +len = {Equal.cong(Nat, Nat, x => 2n+x, Nv.Wds.length(ws), List.length(&2, Fl.Atom, as), lw) : {Nv.Wds.length(ys) == Nat.add(2n, List.length(&2, Fl.Atom, as)) : Nat}}
      Sa9Q0Tz.cell.frame(own9, top9, gs, x, fine, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Sp.Pt.e(pt), Con{Fl.Frame{f, vs}, Sp.Pt.fs(pt)}}}, Con{Nt.Exp.imm{Nt.Wd.hdr{Nat.add(2n, List.length(&2, Fl.Atom, as)), f}}, Con{Sp.Pt.k(pt), Sp.Pt.exps(pt, as)}}, Sn.Gen.code(Sl.Code.gen(d, Sp.Pt.env(pt), Sp.Pt.loc(pt), 1n+Sp.Pt.n(pt))), Sp.Pt.ls(pt), Sp.Pt.h(pt), SaQ0Tz.at.live(own9, top9, x, Nat.add(Nat.add(2n, List.length(&2, Fl.Atom, as)), room), pt, at), gs, Nt.Wd.hdr{Nat.add(2n, List.length(&2, Fl.Atom, as)), f}, wk, ws, zs, Fl.Frame{f, vs}, Sp.Pt.fs(pt), lane.of(own9, top9, x, Nat.add(Nat.add(2n, List.length(&2, Fl.Atom, as)), room), pt, at), Equal.cong(Tp.Top, Nt.Wd, z => Tp.Top.word(z), Tp.Top{wk, Tp.Len(Sp.Pt.fs(pt))}, top9, ek), Own9.frames.eq(Nat.add(2n, List.length(&2, Fl.Atom, as)), f, vs, Sp.Pt.fs(pt), Equal.cong(Nat, Nat, x => 2n+x, List.length(&2, Fl.Atom, as), Fl.Val.length(vs), Equal.sym(Nat, Fl.Val.length(vs), List.length(&2, Fl.Atom, as), lv))),
        ScQ.exps.con(own9, Sp.Pt.h(pt), Nt.Exp.imm{Nt.Wd.hdr{Nat.add(2n, List.length(&2, Fl.Atom, as)), f}}, Con{Sp.Pt.k(pt), Sp.Pt.exps(pt, as)}, Sp.Pt.ls(pt), Nt.Wd.hdr{Nat.add(2n, List.length(&2, Fl.Atom, as)), f}, Con{wk, ws}, SeQ.exp.imm(own9, Sp.Pt.h(pt), Nt.Wd.hdr{Nat.add(2n, List.length(&2, Fl.Atom, as)), f}, Sp.Pt.ls(pt)), ScQ.exps.con(own9, Sp.Pt.h(pt), Sp.Pt.k(pt), Sp.Pt.exps(pt, as), Sp.Pt.ls(pt), wk, ws, gk, g)),
        ShQTz.cell(own9, x, fine, Sp.Pt.h(pt), SaQ0Tz.at.live(own9, top9, x, Nat.add(Nat.add(2n, List.length(&2, Fl.Atom, as)), room), pt, at), Nt.Cell.frame{}, ys, zs,
          SaQ.all.con(own9, Sp.Pt.h(pt), Gc.Tree.leaf{Nt.Wd.hdr{Nat.add(2n, List.length(&2, Fl.Atom, as)), f}}, Gc.Tree.con{Re.Frames.tree(Sp.Pt.fs(pt)), Re.Val.tree(vs, True{})}, Nt.Wd.hdr{Nat.add(2n, List.length(&2, Fl.Atom, as)), f}, Con{wk, ws}, SpQ.leaf.here(own9, Sp.Pt.h(pt), Nt.Wd.hdr{Nat.add(2n, List.length(&2, Fl.Atom, as)), f}, {==}), SaQ.all.con(own9, Sp.Pt.h(pt), Re.Frames.tree(Sp.Pt.fs(pt)), Re.Val.tree(vs, True{}), wk, ws, hk, all)), SgQ.fresh(own9, Gc.Tree.leaf{Nt.Wd.hdr{Nat.add(2n, List.length(&2, Fl.Atom, as)), f}}, Re.Val.tree(vs, True{}), Sp.Pt.fs(pt), SaQ0Tz.at.top(own9, top9, x, Nat.add(Nat.add(2n, List.length(&2, Fl.Atom, as)), room), pt, at)),
          Own9.frame.shape(Nat.add(2n, List.length(&2, Fl.Atom, as)), f, Con{wk, ws}, Nat.add(2n, List.length(&2, Fl.Atom, as)), {==}, Equal.sym(Nat, Nv.Wds.length(ys), Nat.add(2n, List.length(&2, Fl.Atom, as)), len), K.le.add(2n, List.length(&2, Fl.Atom, as)), high),
          (%Equal.sym(Nat, Nv.Wds.length(ys), Nat.add(2n, List.length(&2, Fl.Atom, as)), len) : Ss.Here.room(Sp.Pt.h(pt), _); SaQ0Tz.at.room(own9, top9, x, Nat.add(2n, List.length(&2, Fl.Atom, as)), room, pt, at, {==}))),
        +w => +i => live => after => holds => push.made(own9, top9, gs, x, n, d, Nat.add(2n, List.length(&2, Fl.Atom, as)), room, pt, at, f, vs, good, ih, ys, zs,
          Own9.frames.eq(Nat.add(2n, List.length(&2, Fl.Atom, as)), f, vs, Sp.Pt.fs(pt), Equal.cong(Nat, Nat, x => 2n+x, List.length(&2, Fl.Atom, as), Fl.Val.length(vs), Equal.sym(Nat, Fl.Val.length(vs), List.length(&2, Fl.Atom, as), lv))), len, w, i, live, after, holds))

def push.op(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +f: Nt.Fn, +as: List<&2, Fl.Atom>, +d: Fl.Code, +room: Nat, +pt: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, pt, Nat.add(Nat.add(2n, List.length(&2, Fl.Atom, as)), room)), +vs: Fl.Val, +ev: {Fl.Atom.vals(Sp.Pt.e(pt), as) == Some{vs} : Maybe<&2, Fl.Val>},
  p: K.P2(Vd.T(Fl.Atoms.fit(as)), Gc.Le(Nat.add(2n, List.length(&2, Fl.Atom, as)), Nt.Cell.limit())), ih: @+t9: Tp.Top -> @+q: Sp.Pt -> SpQ0Tz.At(own9, t9, x, q, room) -> Sn9Q0Tz.Sim(own9, t9, gs, x, n, d, q)) -> Ss9Q0Tz.Ends(own9, top9, gs, Sp.Pt.h(pt), x, Sn.Code.steps(x), 1n, n, Fl.Step.next{Fl.State{d, Sp.Pt.e(pt), Con{Fl.Frame{f, vs}, Sp.Pt.fs(pt)}}}, Sn9Q0.Pt.run(own9, gs, x, pt, n, Nt.Ins.cell{Nt.Cell.frame{}, Con{Nt.Exp.imm{Nt.Wd.hdr{Nat.add(2n, List.length(&2, Fl.Atom, as)), f}}, Con{Sp.Pt.k(pt), Sp.Pt.exps(pt, as)}}, Sn.Gen.code(Sl.Code.gen(d, Sp.Pt.env(pt), Sp.Pt.loc(pt), 1n+Sp.Pt.n(pt)))})):
  (fits, high) = p
  push.go(own9, top9, gs, x, fine, n, f, as, d, room, pt, at, vs, Sa.vals.length(as, Sp.Pt.e(pt), vs, ev), high, SaQ0Tz.atoms.word(own9, top9, as, pt, x, fine, Nat.add(Nat.add(2n, List.length(&2, Fl.Atom, as)), room), at, fits, vs, ev), SnQ0Tz.frame.word(own9, top9, pt, x, fine, Nat.add(Nat.add(2n, List.length(&2, Fl.Atom, as)), room), at), ih)

def sim.push(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +n: Nat, +f: Nt.Fn, +as: List<&2, Fl.Atom>, +d: Fl.Code, +room: Nat, +p: Sp.Pt, +at: SpQ0Tz.At(own9, top9, x, p, Nat.add(Nat.add(2n, List.length(&2, Fl.Atom, as)), room)), +fits: Vd.T(Fl.Atoms.hold(as, 2n)), ih: @+t9: Tp.Top -> @+q: Sp.Pt -> SpQ0Tz.At(own9, t9, x, q, room) -> Sn9Q0Tz.Sim(own9, t9, gs, x, n, d, q)) -> Sn9Q0Tz.Sim(own9, top9, gs, x, n, Fl.Code.push{f, as, d}, p):
  +s = {Fl.State{Fl.Code.push{f, as, d}, Sp.Pt.e(p), Sp.Pt.fs(p)} : Fl.State}
  St9Q0Tz.ends.with(own9, top9, gs, Sp.Pt.h(p), x, Sn.Code.steps(x), 1n, n, Fl.Step.next{s}, Sl.Code.gen(d, Sp.Pt.env(p), Sp.Pt.loc(p), 1n+Sp.Pt.n(p)), Nat.add(2n, List.length(&2, Fl.Atom, as)), i => Nt.Ins.cell{Nt.Cell.frame{}, Con{Nt.Exp.imm{Nt.Wd.hdr{Nat.add(2n, List.length(&2, Fl.Atom, as)), f}}, Con{Sp.Pt.k(p), Sp.Pt.exps(p, as)}}, i}, Sp.Pt.ls(p), SpQ.Pt.state(own9, p), gs,
    with.op(own9, top9, gs, Sp.Pt.h(p), x, Sn.Code.steps(x), 1n, n, s, {==}, Fl.Atom.vals(Sp.Pt.e(p), as), True{}, vs => Fl.Step.next{Fl.State{d, Sp.Pt.e(p), Con{Fl.Frame{f, vs}, Sp.Pt.fs(p)}}}, Sn9Q0.Pt.run(own9, gs, x, p, n, Nt.Ins.cell{Nt.Cell.frame{}, Con{Nt.Exp.imm{Nt.Wd.hdr{Nat.add(2n, List.length(&2, Fl.Atom, as)), f}}, Con{Sp.Pt.k(p), Sp.Pt.exps(p, as)}}, Sn.Gen.code(Sl.Code.gen(d, Sp.Pt.env(p), Sp.Pt.loc(p), 1n+Sp.Pt.n(p)))}),
      Own9.has.step(Fl.Atom.vals(Sp.Pt.e(p), as), True{}, Ss.Fix.bs(x), s, vs => Fl.Step.next{Fl.State{d, Sp.Pt.e(p), Con{Fl.Frame{f, vs}, Sp.Pt.fs(p)}}}, {==}, {==}),
      +vs => +ev => _ => push.op(own9, top9, gs, x, fine, n, f, as, d, room, p, at, vs, ev, Own9.push.high(as, fits), ih)))
