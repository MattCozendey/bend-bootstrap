# own_done_ends.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen_done.py

import Base
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9
import ./own_last_code.bend as Le0
import ../../../../../Compiler/Select/proofs/own/own_done_later.bend as DlN
import ../../../../../Compiler/Select/proofs/own/last_code.bend as Le
import ../../../../../Compiler/Select/proofs/own/last.bend as Ls
import ../../../../../Compiler/Select/proofs/done_ends.bend as Me9
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../seen/own_rt_kit.bend as RkQ0
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../seen/own_rt_fields.bend as RfQ0
import ../seen/own_sim_spec.bend as SsQ0
import ../seen/plain_sim_run.bend as Sr0
import ../../../../../Compiler/Select/proofs/own/own_done_ends.bend as Me0
import ./own_own_done_goal.bend as DnN0
import ../../../../../Compiler/Select/proofs/own/own_done_goal.bend as DnN
import ../../../../../Compiler/Select/proofs/done_spec.bend as Ds
import ../../../../../Compiler/Select/proofs/own/own_done_spec.bend as DsN
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Flow/spec.bend as Fs
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Shared/proofs/kit.bend as K
import ../seen/plain_rt_kit.bend as Rk0
import ../../../../../Session/impl.bend as Sn
import ../../../../../Compiler/Select/proofs/done_parts.bend as Dp
import ../seen/own_sim_arm.bend as SmQ0
import ../../../../../Compiler/Select/proofs/done_read.bend as Dr
import ../../../../../Shared/shared.bend as Sd
import ./own_last_read.bend as Lr0
import ../../../../../Compiler/Select/proofs/own/own_ctor_open.bend as CoN
import ../../../../../Compiler/Select/proofs/done_loop.bend as Do
import ../../../../../Compiler/Select/proofs/sim_arm.bend as Sm
import ../../../../../Compiler/Select/proofs/sim_val.bend as Sv
import ./own_own_byte.bend as BtN0
import ../../../../../Compiler/Select/proofs/ctor_open.bend as Co
import ../../../../../Compiler/Select/proofs/sim_run.bend as Sr
import ../../../../../Compiler/Select/proofs/done_ask.bend as Da
import ../../../../../Compiler/Select/proofs/done_cases.bend as Dc
import ../../../../../Compiler/Select/proofs/own/last_ask.bend as Lk
import ./own_own_ctor_open.bend as CoN0

def free.exp(+own9: Ls.Lane(), x: Ss.Fix, fine: SsQ.Fix.fine(Ls.own(own9), x), c: Ss.Here, live: Ls.Here.live(own9, x, c), +a: Nat, +ls: List<&2, Nt.Wd>, e: DlN.Here.free(own9, x, c, a)) -> {Gv9.State.exp(Ls.own(own9), SsQ.Here.state(Ls.own(own9), c), Le.Exp.free(own9, Me9.Layout.of(x)), ls) == Some{Nt.Wd.adr{a}} : Maybe<&2, Nt.Wd>}:
  match x fine c:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, _} Ss.Here{+m, +r, +g, +new, +old}:
      %e : {Gv9.State.exp(Ls.own(own9), Ow.state(Ls.own(own9), m, r, g), Le.Exp.free(own9, y), ls) == Some{Nt.Wd.adr{_}} : Maybe<&2, Nt.Wd>}
      Le0.exp(own9, y, layout, q, max, m, r, g, new, old, Ls.live.out(own9, y, q, max, st, ps, m, r, g, new, old, live), ls)

def out.exps(+own9: Ls.Lane(), +x: Ss.Fix, +fine: SsQ.Fix.fine(Ls.own(own9), x), +c: Ss.Here, +live: Ls.Here.live(own9, x, c), +a: Nat, +free: DlN.Here.free(own9, x, c, a), +ls: List<&2, Nt.Wd>, +e: Nt.Exp, +w: Nt.Wd, +s: Nt.Wd, +ev: {Gv9.State.exp(Ls.own(own9), SsQ.Here.state(Ls.own(own9), c), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  {Gv9.State.exps(Ls.own(own9), SsQ.Here.state(Ls.own(own9), c), [e, Le.Exp.free(own9, Me9.Layout.of(x)), Rt.N(0n), Rt.W(s)], ls) == Some{[w, Nt.Wd.adr{a}, Nt.Wd.num{0n}, s]} : Maybe<&2, List<&2, Nt.Wd>>}:
  RkQ0.exps.con(Ls.own(own9), c, e, [Le.Exp.free(own9, Me9.Layout.of(x)), Rt.N(0n), Rt.W(s)], ls, w, [Nt.Wd.adr{a}, Nt.Wd.num{0n}, s], ev,
    RkQ0.exps.con(Ls.own(own9), c, Le.Exp.free(own9, Me9.Layout.of(x)), [Rt.N(0n), Rt.W(s)], ls, Nt.Wd.adr{a}, [Nt.Wd.num{0n}, s], free.exp(own9, x, fine, c, live, a, ls, free),
      RkQ0.exps.two(Ls.own(own9), c, Rt.N(0n), Rt.W(s), ls, Nt.Wd.num{0n}, s, RkQ0.exp.imm(Ls.own(own9), c, Nt.Wd.num{0n}, ls), RkQ0.exp.imm(Ls.own(own9), c, s, ls))))

def out.run(+own9: Ls.Lane(), +p: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(Ls.own(own9), x), +c: Ss.Here, +live: Ls.Here.live(own9, x, c), +a: Nat, +free: DlN.Here.free(own9, x, c, a), +ls: List<&2, Nt.Wd>, +e: Nt.Exp, +w: Nt.Wd, +s: Nt.Wd, +ev: {Gv9.State.exp(Ls.own(own9), SsQ.Here.state(Ls.own(own9), c), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}) -> {RfQ0.Runs(Ls.own(own9), x, 1n+p, Le.Out.code(own9, Me9.Layout.of(x), e, s), ls, c) == SsQ0.Helper.run(Ls.own(own9), x, p, Rt.Rt.output(), [w, Nt.Wd.adr{a}, Nt.Wd.num{0n}, s], c) : Nt.Res}:
  Sr0.run.jump(Ls.own(own9), p, Nt.Fn.rt{Rt.Rt.output()}, [e, Le.Exp.free(own9, Me9.Layout.of(x)), Rt.N(0n), Rt.W(s)], ls, SsQ.Here.state(Ls.own(own9), c), Ss.Fix.fs(x), [w, Nt.Wd.adr{a}, Nt.Wd.num{0n}, s], out.exps(own9, x, fine, c, live, a, free, ls, e, w, s, ev))

def out.goal(+own9: Ls.Lane(), n: Nat, +x: Ss.Fix, +fine: SsQ.Fix.fine(Ls.own(own9), x), +v: Fl.Val, +z: Maybe<&2, Gc.Tree>, +u: Fl.Val, +good: Ss.T(Fl.Val.is_term(u) && Re.Val.is_good(u, Re.Place.value{})), +c: Ss.Here, +live: Ls.Here.live(own9, x, c), +a: Nat, +frame: DlN.Frame(own9, x, c, a, z), +ls: List<&2, Nt.Wd>, +e: Nt.Exp, +w: Nt.Wd, +s: Nt.Wd, +ev: {Gv9.State.exp(Ls.own(own9), SsQ.Here.state(Ls.own(own9), c), e, ls) == Some{w} : Maybe<&2, Nt.Wd>},
  +holds: SsQ.Here.holds(Ls.own(own9), c, Re.Tree.of(u), w), +need: Ls.Need(x, a, Gc.Tree.words(Re.Tree.of(u))), +le: Gc.Le(Ds.Val.size(u), Ds.Val.size(v)), ends: (@+r: Nt.Res -> DnN.Out(own9, x, z, s, Nil{}, Fs.Val.bytes(u), r) -> DsN.Ended(own9, x, Fs.Val.turn(v), r))) ->
  Me0.Goal(own9, x, v, n, RfQ0.Runs(Ls.own(own9), x, n, Le.Out.code(own9, Me9.Layout.of(x), e, s), ls, c)):
  match n:
    case 0n:
      Inl{({==}, Me9.steps.few(0n, Ds.Val.size(v), Gc.Steps(Ss.Fix.max(x)), {==}))}
    case 1n+(+p):
      +r = SsQ0.Helper.run(Ls.own(own9), x, p, Rt.Rt.output(), [w, Nt.Wd.adr{a}, Nt.Wd.num{0n}, s], c)
      Me0.goal.eq(own9, x, v, 1n+p, RfQ0.Runs(Ls.own(own9), x, 1n+p, Le.Out.code(own9, Me9.Layout.of(x), e, s), ls, c), r, out.run(own9, p, x, fine, c, live, a, DlN.frame.free(own9, x, c, a, z, frame), ls, e, w, s, ev),
        Me0.goal.up(own9, x, v, z, s, u, p, r, le, DnN0.output(own9, x, fine, a, z, s, c, (live, (frame, Me9.bytes.nil(c, a))), u, good, w, holds, need, p), ends(r)))

def halt.goal(+own9: Ls.Lane(), +x: Ss.Fix, +fine: SsQ.Fix.fine(Ls.own(own9), x), +n: Nat, +v: Fl.Val, +good: Ss.T(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{})), +c: Ss.Here, +live: Ls.Here.live(own9, x, c), +a: Nat, +frame: DlN.Frame(own9, x, c, a, None{}), +need: Ls.Need(x, a, Gc.Tree.words(Re.Tree.of(v))), +w: Nt.Wd, +v0: Nt.Wd, +u: Nt.Wd, +holds: SsQ.Here.holds(Ls.own(own9), c, Re.Tree.of(v), w), +ask: {Fs.Val.ask(Fs.Val.live(v)) == Fs.Turn.none{} : Fs.Turn}) -> Me0.Goal(own9, x, v, n, RfQ0.Runs(Ls.own(own9), x, n, Le.Out.code(own9, Me9.Layout.of(x), Rt.L(0n), Nt.Status.ok()), [w, v0, u], c)):
  out.goal(own9, n, x, fine, v, None{}, v, good, c, live, a, frame, [w, v0, u], Rt.L(0n), w, Nt.Status.ok(), RkQ0.exp.loc(Ls.own(own9), c, 0n, [w, v0, u], w, {==}), holds, need, K.le.refl(Ds.Val.size(v)), +r => o => Me0.halt.ends(own9, Fs.Val.bytes(v), x, v, r, {==}, ask, o))

def ask.run(+own9: Ls.Lane(), +x: Ss.Fix, +n: Nat, +c: Ss.Here, +w: Nt.Wd, +v0: Nt.Wd, +u: Nt.Wd, +w3: Nt.Wd, +w4: Nt.Wd, e3: {Gv9.State.exp(Ls.own(own9), SsQ.Here.state(Ls.own(own9), c), Nt.Exp.field{Sn.Session.name.do(), Rt.L(2n), 0n}, [w, v0, u]) == Some{w3} : Maybe<&2, Nt.Wd>}, e4: {Gv9.State.exp(Ls.own(own9), SsQ.Here.state(Ls.own(own9), c), Nt.Exp.field{Sn.Session.name.do(), Rt.L(2n), 1n}, [w, v0, u, w3]) == Some{w4} : Maybe<&2, Nt.Wd>}) ->
  {RfQ0.Runs(Ls.own(own9), x, n, Le.Ask.code(own9, Me9.Layout.of(x)), [w, v0, u], c) == RfQ0.Runs(Ls.own(own9), x, n, Le.Out.code(own9, Me9.Layout.of(x), Rt.L(3n), Nt.Status.more()), [w, v0, u, w3, w4], Me9.Here.keep(c, w4)) : Nt.Res}:
  %Me0.keep.state(own9, c, w4) : {RfQ0.Runs(Ls.own(own9), x, n, Le.Ask.code(own9, Me9.Layout.of(x)), [w, v0, u], c) == Gv9.Ins.run(Ls.own(own9), n, Le.Out.code(own9, Me9.Layout.of(x), Rt.L(3n), Nt.Status.more()), [w, v0, u, w3, w4], _, Ss.Fix.fs(x)) : Nt.Res}
  Equal.trans(Nt.Res, RfQ0.Runs(Ls.own(own9), x, n, Le.Ask.code(own9, Me9.Layout.of(x)), [w, v0, u], c), RfQ0.Runs(Ls.own(own9), x, n, Nt.Ins.let{Nt.Exp.field{Sn.Session.name.do(), Rt.L(2n), 1n}, Nt.Ins.set{Nt.Reg.next(), Rt.L(4n), Le.Out.code(own9, Me9.Layout.of(x), Rt.L(3n), Nt.Status.more())}}, [w, v0, u, w3], c), Gv9.Ins.run(Ls.own(own9), n, Le.Out.code(own9, Me9.Layout.of(x), Rt.L(3n), Nt.Status.more()), [w, v0, u, w3, w4], Nt.State.set(SsQ.Here.state(Ls.own(own9), c), Nt.Reg.next(), w4), Ss.Fix.fs(x)),
    Sr0.run.let(Ls.own(own9), n, Nt.Exp.field{Sn.Session.name.do(), Rt.L(2n), 0n}, Nt.Ins.let{Nt.Exp.field{Sn.Session.name.do(), Rt.L(2n), 1n}, Nt.Ins.set{Nt.Reg.next(), Rt.L(4n), Le.Out.code(own9, Me9.Layout.of(x), Rt.L(3n), Nt.Status.more())}}, [w, v0, u], SsQ.Here.state(Ls.own(own9), c), Ss.Fix.fs(x), w3, e3),
    Equal.trans(Nt.Res, RfQ0.Runs(Ls.own(own9), x, n, Nt.Ins.let{Nt.Exp.field{Sn.Session.name.do(), Rt.L(2n), 1n}, Nt.Ins.set{Nt.Reg.next(), Rt.L(4n), Le.Out.code(own9, Me9.Layout.of(x), Rt.L(3n), Nt.Status.more())}}, [w, v0, u, w3], c), RfQ0.Runs(Ls.own(own9), x, n, Nt.Ins.set{Nt.Reg.next(), Rt.L(4n), Le.Out.code(own9, Me9.Layout.of(x), Rt.L(3n), Nt.Status.more())}, [w, v0, u, w3, w4], c), Gv9.Ins.run(Ls.own(own9), n, Le.Out.code(own9, Me9.Layout.of(x), Rt.L(3n), Nt.Status.more()), [w, v0, u, w3, w4], Nt.State.set(SsQ.Here.state(Ls.own(own9), c), Nt.Reg.next(), w4), Ss.Fix.fs(x)),
      Sr0.run.let(Ls.own(own9), n, Nt.Exp.field{Sn.Session.name.do(), Rt.L(2n), 1n}, Nt.Ins.set{Nt.Reg.next(), Rt.L(4n), Le.Out.code(own9, Me9.Layout.of(x), Rt.L(3n), Nt.Status.more())}, [w, v0, u, w3], SsQ.Here.state(Ls.own(own9), c), Ss.Fix.fs(x), w4, e4),
      Rk0.run.set(Ls.own(own9), n, Nt.Reg.next(), Rt.L(4n), Le.Out.code(own9, Me9.Layout.of(x), Rt.L(3n), Nt.Status.more()), [w, v0, u, w3, w4], SsQ.Here.state(Ls.own(own9), c), Ss.Fix.fs(x), w4, RkQ0.exp.loc(Ls.own(own9), c, 4n, [w, v0, u, w3, w4], w4, {==}))))

def ask.last(+own9: Ls.Lane(), +x: Ss.Fix, +fine: SsQ.Fix.fine(Ls.own(own9), x), +n: Nat, +v: Fl.Val, +c: Ss.Here, +live: Ls.Here.live(own9, x, c), +a: Nat, +frame: DlN.Frame(own9, x, c, a, None{}), +need: Ls.Need(x, a, Gc.Tree.words(Re.Tree.of(v))), +w: Nt.Wd, +v0: Nt.Wd, +u: Nt.Wd, +f0: Fl.Val, +f1: Fl.Val, +w3: Nt.Wd, +w4: Nt.Wd, h3: SsQ.Here.holds(Ls.own(own9), c, Re.Tree.of(f0), w3), h4: SsQ.Here.holds(Ls.own(own9), c, Re.Tree.of(f1), w4), p0: Dp.Field(f0, v), p1: Dp.Field(f1, v),
  t: Gc.And({Fs.Val.bytes(v) == None{} : Maybe<&2, List<&2, Word(8n)>>}, {Fs.Val.ask(Fs.Val.live(v)) == Fs.Ask.if(True{}, Fs.Val.bytes(f0), f1) : Fs.Turn})) -> Me0.Goal(own9, x, v, n, RfQ0.Runs(Ls.own(own9), x, n, Le.Out.code(own9, Me9.Layout.of(x), Rt.L(3n), Nt.Status.more()), [w, v0, u, w3, w4], Me9.Here.keep(c, w4))):
  match p0 p1 t:
    case Tuple{g0, Tuple{s0, l0}} Tuple{g1, _} Tuple{eb, ask}:
      out.goal(own9, n, x, fine, v, Some{Re.Tree.of(f1)}, f0, g0, Me9.Here.keep(c, w4), Me0.keep.live(own9, x, c, w4, live), a, Me0.keep.frame(own9, x, c, a, w4, Re.Tree.of(f1), frame, h4), [w, v0, u, w3, w4], Rt.L(3n), w3, Nt.Status.more(), RkQ0.exp.loc(Ls.own(own9), Me9.Here.keep(c, w4), 3n, [w, v0, u, w3, w4], w3, {==}), Me0.keep.holds(own9, c, w4, Re.Tree.of(f0), w3, h3),
        Ls.need.less(x, a, Gc.Tree.words(Re.Tree.of(v)), Gc.Tree.words(Re.Tree.of(f0)), Me9.le.less(Gc.Tree.words(Re.Tree.of(f0)), Gc.Tree.words(Re.Tree.of(v)), l0), need), Me9.le.less(Ds.Val.size(f0), Ds.Val.size(v), s0),
        +r => o => Me0.ask.ends(own9, Fs.Val.bytes(f0), x, v, f0, f1, g1, r, {==}, eb, ask, o))

def ask.second(+own9: Ls.Lane(), +x: Ss.Fix, +fine: SsQ.Fix.fine(Ls.own(own9), x), +n: Nat, +v: Fl.Val, +good: Ss.T(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{})), +c: Ss.Here, +live: Ls.Here.live(own9, x, c), +a: Nat, +frame: DlN.Frame(own9, x, c, a, None{}), +need: Ls.Need(x, a, Gc.Tree.words(Re.Tree.of(v))), +w: Nt.Wd, +v0: Nt.Wd, +u: Nt.Wd, +k: List<&2, Word(8n)>, +f0: Fl.Val, +f1: Fl.Val, +ec: {Dr.Read(v) == Some{Fl.View{k, Fl.Val.con{f0, Fl.Val.con{f1, Fl.Val.nil{}}}}} : Maybe<&2, Fl.View>}, +ek: {Sd.Name.is_eq(k, Sn.Session.name.do()) == True{} : Bool}, +w3: Nt.Wd, e3: {Gv9.State.exp(Ls.own(own9), SsQ.Here.state(Ls.own(own9), c), Nt.Exp.field{Sn.Session.name.do(), Rt.L(2n), 0n}, [w, v0, u]) == Some{w3} : Maybe<&2, Nt.Wd>}, h3: SsQ.Here.holds(Ls.own(own9), c, Re.Tree.of(f0), w3), p: Gc.And(Dp.Field(f0, v), Dp.Field(f1, v)), s: SmQ0.Field(Ls.own(own9), c, [w, v0, u, w3], Rt.L(2n), Sn.Session.name.do(), 1n, f1)) -> Me0.Goal(own9, x, v, n, RfQ0.Runs(Ls.own(own9), x, n, Le.Ask.code(own9, Me9.Layout.of(x)), [w, v0, u], c)):
  match p s:
    case Tuple{p0, p1} Tuple{+w4, Tuple{e4, h4}}:
      Me0.goal.eq(own9, x, v, n, RfQ0.Runs(Ls.own(own9), x, n, Le.Ask.code(own9, Me9.Layout.of(x)), [w, v0, u], c), RfQ0.Runs(Ls.own(own9), x, n, Le.Out.code(own9, Me9.Layout.of(x), Rt.L(3n), Nt.Status.more()), [w, v0, u, w3, w4], Me9.Here.keep(c, w4)), ask.run(own9, x, n, c, w, v0, u, w3, w4, e3, e4),
        ask.last(own9, x, fine, n, v, c, live, a, frame, need, w, v0, u, f0, f1, w3, w4, h3, h4, p0, p1, Le.turn(v, good, k, f0, f1, ec, ek)))

def ask.first(+own9: Ls.Lane(), +x: Ss.Fix, +fine: SsQ.Fix.fine(Ls.own(own9), x), +n: Nat, +v: Fl.Val, +good: Ss.T(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{})), +c: Ss.Here, +live: Ls.Here.live(own9, x, c), +a: Nat, +frame: DlN.Frame(own9, x, c, a, None{}), +need: Ls.Need(x, a, Gc.Tree.words(Re.Tree.of(v))), +w: Nt.Wd, +v0: Nt.Wd, +u: Nt.Wd, +opn: CoN.Opened(Ls.deep(own9), c, Dr.Val.read(v), u), +k: List<&2, Word(8n)>, +f0: Fl.Val, +f1: Fl.Val, +ec: {Dr.Read(v) == Some{Fl.View{k, Fl.Val.con{f0, Fl.Val.con{f1, Fl.Val.nil{}}}}} : Maybe<&2, Fl.View>}, +ek: {Sd.Name.is_eq(k, Sn.Session.name.do()) == True{} : Bool}, +label: Ss.T(Nt.Label.is(Sv.View.label(Dr.Read(v)), Sn.Session.name.do())), +at1: {Fl.Val.at(Sm.View.fields(Dr.Read(v)), 1n) == Some{f1} : Maybe<&2, Fl.Val>}, s: SmQ0.Field(Ls.own(own9), c, [w, v0, u], Rt.L(2n), Sn.Session.name.do(), 0n, f0)) -> Me0.Goal(own9, x, v, n, RfQ0.Runs(Ls.own(own9), x, n, Le.Ask.code(own9, Me9.Layout.of(x)), [w, v0, u], c)):
  match s:
    case Tuple{+w3, Tuple{e3, h3}}:
      ask.second(own9, x, fine, n, v, good, c, live, a, frame, need, w, v0, u, k, f0, f1, ec, ek, w3, e3, h3, Do.fields.at(v, K.and.r(Fl.Val.is_term(v), Re.Val.is_good(v, Re.Place.value{}), good), k, f0, f1, ec, Me9.do.known(k, ek)),
        Lr0.open.field(own9, Dr.Val.read(v), 1n, x, fine, c, live, [w, v0, u, w3], Rt.L(2n), Sn.Session.name.do(), f1, u, RkQ0.exp.loc(Ls.own(own9), c, 2n, [w, v0, u, w3], u, {==}), label, at1, {==}, opn))

def ask.goal(+own9: Ls.Lane(), +x: Ss.Fix, +fine: SsQ.Fix.fine(Ls.own(own9), x), +n: Nat, +v: Fl.Val, +good: Ss.T(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{})), +c: Ss.Here, +live: Ls.Here.live(own9, x, c), +a: Nat, +frame: DlN.Frame(own9, x, c, a, None{}), +need: Ls.Need(x, a, Gc.Tree.words(Re.Tree.of(v))), +w: Nt.Wd, +v0: Nt.Wd, +u: Nt.Wd, +opn: CoN.Opened(Ls.deep(own9), c, Dr.Val.read(v), u), +k: List<&2, Word(8n)>, +f0: Fl.Val, +f1: Fl.Val, +ec: {Dr.Read(v) == Some{Fl.View{k, Fl.Val.con{f0, Fl.Val.con{f1, Fl.Val.nil{}}}}} : Maybe<&2, Fl.View>}, +ek: {Sd.Name.is_eq(k, Sn.Session.name.do()) == True{} : Bool}) -> Me0.Goal(own9, x, v, n, RfQ0.Runs(Ls.own(own9), x, n, Le.Ask.code(own9, Me9.Layout.of(x)), [w, v0, u], c)):
  +label = {(%Equal.sym(Maybe<&2, Fl.View>, Dr.Read(v), Some{Fl.View{k, Fl.Val.con{f0, Fl.Val.con{f1, Fl.Val.nil{}}}}}, ec) : Ss.T(Nt.Label.is(Sv.View.label(_), Sn.Session.name.do())); ek) : Ss.T(Nt.Label.is(Sv.View.label(Dr.Read(v)), Sn.Session.name.do()))}
  +at0 = {(%Equal.sym(Maybe<&2, Fl.View>, Dr.Read(v), Some{Fl.View{k, Fl.Val.con{f0, Fl.Val.con{f1, Fl.Val.nil{}}}}}, ec) : {Fl.Val.at(Sm.View.fields(_), 0n) == Some{f0} : Maybe<&2, Fl.Val>}; {==}) : {Fl.Val.at(Sm.View.fields(Dr.Read(v)), 0n) == Some{f0} : Maybe<&2, Fl.Val>}}
  +at1 = {(%Equal.sym(Maybe<&2, Fl.View>, Dr.Read(v), Some{Fl.View{k, Fl.Val.con{f0, Fl.Val.con{f1, Fl.Val.nil{}}}}}, ec) : {Fl.Val.at(Sm.View.fields(_), 1n) == Some{f1} : Maybe<&2, Fl.Val>}; {==}) : {Fl.Val.at(Sm.View.fields(Dr.Read(v)), 1n) == Some{f1} : Maybe<&2, Fl.Val>}}
  ask.first(own9, x, fine, n, v, good, c, live, a, frame, need, w, v0, u, opn, k, f0, f1, ec, ek, label, at1, Lr0.open.field(own9, Dr.Val.read(v), 0n, x, fine, c, live, [w, v0, u], Rt.L(2n), Sn.Session.name.do(), f0, u, RkQ0.exp.loc(Ls.own(own9), c, 2n, [w, v0, u], u, {==}), label, at0, {==}, opn))

def open.eq(+own9: Ls.Lane(), +x: Ss.Fix, +n: Nat, -b: Bool, +v: Fl.Val, +c: Ss.Here, +w: Nt.Wd, +v0: Nt.Wd, +u: Nt.Wd, opn: CoN.Opened(Ls.deep(own9), c, Dr.Val.read(v), u), e: {Co.Is.exact(Dr.Read(v), Sn.Session.name.do(), 2n) == b : Bool}) ->
  {RfQ0.Runs(Ls.own(own9), x, n, Le.Open.code(own9, Me9.Layout.of(x)), [w, v0, u], c) == RfQ0.Runs(Ls.own(own9), x, n, Sr.Pick(b, Le.Ask.code(own9, Me9.Layout.of(x)), Le.Out.code(own9, Me9.Layout.of(x), Rt.L(0n), Nt.Status.ok())), [w, v0, u], c) : Nt.Res}:
  %e : {RfQ0.Runs(Ls.own(own9), x, n, Le.Open.code(own9, Me9.Layout.of(x)), [w, v0, u], c) == RfQ0.Runs(Ls.own(own9), x, n, Sr.Pick(_, Le.Ask.code(own9, Me9.Layout.of(x)), Le.Out.code(own9, Me9.Layout.of(x), Rt.L(0n), Nt.Status.ok())), [w, v0, u], c) : Nt.Res}
  BtN0.exact.if(Ls.deep(own9), x, n, Sn.Session.name.do(), 2n, 2n, Le.Ask.code(own9, Me9.Layout.of(x)), Le.Out.code(own9, Me9.Layout.of(x), Rt.L(0n), Nt.Status.ok()), [w, v0, u], c, Dr.Val.read(v), u, {==}, {==}, opn)

def case.goal(+own9: Ls.Lane(), +x: Ss.Fix, +fine: SsQ.Fix.fine(Ls.own(own9), x), +n: Nat, +v: Fl.Val, +good: Ss.T(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{})), +c: Ss.Here, +live: Ls.Here.live(own9, x, c), +a: Nat, +frame: DlN.Frame(own9, x, c, a, None{}), +need: Ls.Need(x, a, Gc.Tree.words(Re.Tree.of(v))), +w: Nt.Wd, +v0: Nt.Wd, +u: Nt.Wd, +holds: SsQ.Here.holds(Ls.own(own9), c, Re.Tree.of(v), w), +opn: CoN.Opened(Ls.deep(own9), c, Dr.Val.read(v), u), s: Dc.Ask.case(Dr.Read(v))) -> Me0.Goal(own9, x, v, n, RfQ0.Runs(Ls.own(own9), x, n, Le.Open.code(own9, Me9.Layout.of(x)), [w, v0, u], c)):
  match s:
    case Inl{Tuple{+k, Tuple{+f0, Tuple{+f1, Tuple{+ec, ek1}}}}}:
      +ek = {ek1 : {Sd.Name.is_eq(k, Sn.Session.name.do()) == True{} : Bool}}
      Me0.goal.eq(own9, x, v, n, RfQ0.Runs(Ls.own(own9), x, n, Le.Open.code(own9, Me9.Layout.of(x)), [w, v0, u], c), RfQ0.Runs(Ls.own(own9), x, n, Le.Ask.code(own9, Me9.Layout.of(x)), [w, v0, u], c),
        open.eq(own9, x, n, True{}, v, c, w, v0, u, opn, (%Equal.sym(Maybe<&2, Fl.View>, Dr.Read(v), Some{Fl.View{k, Fl.Val.con{f0, Fl.Val.con{f1, Fl.Val.nil{}}}}}, ec) : {Co.Is.exact(_, Sn.Session.name.do(), 2n) == True{} : Bool}; Dc.two.exact(k, Sn.Session.name.do(), f0, f1, ek))), ask.goal(own9, x, fine, n, v, good, c, live, a, frame, need, w, v0, u, opn, k, f0, f1, ec, ek))
    case Inr{Tuple{e1, e2}}:
      Me0.goal.eq(own9, x, v, n, RfQ0.Runs(Ls.own(own9), x, n, Le.Open.code(own9, Me9.Layout.of(x)), [w, v0, u], c), RfQ0.Runs(Ls.own(own9), x, n, Le.Out.code(own9, Me9.Layout.of(x), Rt.L(0n), Nt.Status.ok()), [w, v0, u], c), open.eq(own9, x, n, False{}, v, c, w, v0, u, opn, e1),
        halt.goal(own9, x, fine, n, v, good, c, live, a, frame, need, w, v0, u, holds, Equal.trans(Fs.Turn, Fs.Val.ask(Fs.Val.live(v)), Da.Ask.of(Dr.Read(v)), Fs.Turn.none{}, Lk.ask.read(v, K.and.r(Fl.Val.is_term(v), Re.Val.is_good(v, Re.Place.value{}), good)), e2)))

def open.goal(+own9: Ls.Lane(), +x: Ss.Fix, +fine: SsQ.Fix.fine(Ls.own(own9), x), +n: Nat, +v: Fl.Val, +good: Ss.T(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{})), +h: Ss.Here, +live: Ls.Here.live(own9, x, h), +a: Nat, +frame: DlN.Frame(own9, x, h, a, None{}), +need: Ls.Need(x, a, Gc.Tree.words(Re.Tree.of(v))), +w: Nt.Wd, +v0: Nt.Wd, +holds: SsQ.Here.holds(Ls.own(own9), h, Re.Tree.of(v), w), +r: Nt.Res, g: CoN0.Goes(Ls.deep(own9), x, h, a, 0n, n, Le.Open.code(own9, Me9.Layout.of(x)), [w, v0], Dr.Val.read(v), r)) -> Me0.Goal(own9, x, v, n, r):
  match g:
    case Inl{Tuple{e, lt}}:
      Inl{(e, Me9.steps.few(n, Ds.Val.size(v), Gc.Steps(Ss.Fix.max(x)), lt))}
    case Inr{Tuple{+m, Tuple{+u, Tuple{e, Tuple{+keeps, opn}}}}}:
      +c = Ds.Here.with(h, m)
      +later = {DlN.later.same(own9, h, m, a, 0n, keeps) : DlN.Later(own9, h, c)}
      Me0.goal.eq(own9, x, v, n, r, RfQ0.Runs(Ls.own(own9), x, n, Le.Open.code(own9, Me9.Layout.of(x)), [w, v0, u], c), e, case.goal(own9, x, fine, n, v, good, c, DlN.live.with(own9, x, h, m, a, 0n, keeps, live), a, DlN.later.frame(own9, x, h, c, a, None{}, later, frame), need, w, v0, u,
        DlN.later.holds(own9, h, c, Re.Tree.of(v), w, later, holds), opn, Dc.ask.case(Dr.Read(v), Dc.read.good(v, K.and.r(Fl.Val.is_term(v), Re.Val.is_good(v, Re.Place.value{}), good)))))

def done.goal(+own9: Ls.Lane(), +x: Ss.Fix, +fine: SsQ.Fix.fine(Ls.own(own9), x), +n: Nat, +v: Fl.Val, +good: Ss.T(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{})), +h: Ss.Here, +live: Ls.Here.live(own9, x, h), +a: Nat, +frame: DlN.Frame(own9, x, h, a, None{}), +need: Ls.Need(x, a, Gc.Tree.words(Re.Tree.of(v))), +w: Nt.Wd, +v0: Nt.Wd, +holds: SsQ.Here.holds(Ls.own(own9), h, Re.Tree.of(v), w)) -> Me0.Goal(own9, x, v, n, RfQ0.Runs(Ls.own(own9), x, n, Le.Done.code(own9, Me9.Layout.of(x)), [w, v0], h)):
  open.goal(own9, x, fine, n, v, good, h, live, a, frame, need, w, v0, holds, RfQ0.Runs(Ls.own(own9), x, n, Le.Done.code(own9, Me9.Layout.of(x)), [w, v0], h),
    Lr0.open.run(own9, x, fine, h, live, DlN.frame.spare(own9, x, h, a, None{}, frame), v, K.and.l(Fl.Val.is_term(v), Re.Val.is_good(v, Re.Place.value{}), good), K.and.r(Fl.Val.is_term(v), Re.Val.is_good(v, Re.Place.value{}), good), w, holds, a, 0n, Ds.past.apart(h, a, 0n, DlN.frame.past(own9, x, h, a, None{}, frame)), n, Rt.L(0n), Le.Open.code(own9, Me9.Layout.of(x)), [w, v0], RkQ0.exp.loc(Ls.own(own9), h, 0n, [w, v0], w, {==})))
