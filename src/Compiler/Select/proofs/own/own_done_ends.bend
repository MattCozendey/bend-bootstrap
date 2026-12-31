# done_ends.bend, for the heap of a program and for that of a lane (Compiler/Runtime/proofs/own_heap.bend). Made by handover/inside/own_done.py

import Base
import ../done_ends.bend as Me9
import ../../../Runtime/impl.bend as Rt
import ../../../Flow/impl.bend as Fl
import ../../../Runtime/proofs/gc_lin.bend as L
import ../../../Runtime/proofs/gc_write.bend as Wr
import ../../../../Shared/proofs/kit.bend as K
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../../../Runtime/proofs/own_heap.bend as Ow
import ./deep.bend as Dp9
import ./last.bend as Ls
import ./sim_spec.bend as SsQ
import ./own_done_later.bend as DlN
import ./sim_heap.bend as ShQ
import ../sim_spec.bend as Ss
import ../../../Native/impl.bend as Nt
import ../../../Runtime/proofs/gc_heap.bend as Hp
import ./rt_kit.bend as RkQ
import ./rt_fields.bend as RfQ
import ../sim_run.bend as Sr
import ./own_done_spec.bend as DsN
import ../../../Flow/spec.bend as Fs
import ../done_spec.bend as Ds
import ./own_done_goal.bend as DnN
import ../rel.bend as Re
import ../../../../Session/impl.bend as Sn
import ../rt_kit.bend as Rk
import ../done_parts.bend as Dp
import ./sim_arm.bend as SmQ
import ../../../../Shared/shared.bend as Sd
import ../done_read.bend as Dr
import ./own_ctor_open.bend as CoN
import ../sim_arm.bend as Sm
import ../sim_val.bend as Sv
import ../done_loop.bend as Do
import ./last_read.bend as Lr
import ./own_byte.bend as BtN
import ../ctor_open.bend as Co
import ../done_ask.bend as Da
import ../done_cases.bend as Dc
import ../sim_begin.bend as Sb
import ../../impl.bend as Sl
import ./sim_take.bend as TkQ

def past.free(+own9: Ls.Lane(), +y: Rt.Layout, +fine: Gc.Layout.fine(y), r: Gc.Regs, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +fit: Gc.Regs.fit(y, r, new, old), +room: Gc.Regs.room(r, 0n)) -> Gc.Le(Nat.add(Fl.Split.room(), Gc.Regs.hp(r)), Ls.Free(own9, r, y)):
  match r fit:
    case Gc.Regs{+hp, +lim, +from, +to, +top, +full, +end, +next} Inl{in}:
      (el, (_, (_, (fo, _)))) = in
      +rs = {Gc.Regs{hp, lim, from, to, top, full, end, next} : Gc.Regs}
      Me9.free.le(y, rs, True{}, Nat.add(Fl.Split.room(), hp), Wr.small.yes(y, rs, new, old, in),
        Me9.nursery.sum(Fl.Split.room(), hp, lim, Rt.Layout.spare(y), Rt.Layout.old(y), top, Me9.spare.room(y, fine), room, (%Equal.sym(Nat, lim, Rt.Layout.lim(y), el) : Gc.Le(Nat.add(Rt.Layout.spare(y), _), Rt.Layout.old(y)); Me9.lim.old(y, fine)), Wr.old.le(from, to, old, Rt.Layout.old(y), top, fo)))
    case Gc.Regs{+hp, +lim, +from, +to, +top, +full, +end, +next} Inr{in}:
      +rs = {Gc.Regs{hp, lim, from, to, top, full, end, next} : Gc.Regs}
      Me9.free.le(y, rs, False{}, Nat.add(Fl.Split.room(), hp), Wr.small.no(y, fine, rs, new, old, in), L.le.both(Fl.Split.room(), Rt.Layout.spare(y), hp, hp, Me9.spare.room(y, fine), K.le.refl(hp)))

def frame(+own9: Ls.Lane(), x: Ss.Fix, fine: Ss.Fix.fine(x), h: Ss.Here, tight: Ls.Here.tight(own9, x, h)) -> DlN.Frame(own9, x, h, Me9.Free.at(x, h), None{}):
  match x fine h tight:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, _} Ss.Here{+m, +r, +g, +new, +old} Tuple{+live, +room}:
      (Me9.spare.here(y, layout, r, room), (past.free(own9, y, layout, r, new, old, Wr.live.fit(y, q, max, r, g, new, old, Ls.live.out(own9, y, q, max, st, ps, m, r, g, new, old, live)), room), ({==}, Unit{})))

def keep.state(+own9: Ls.Lane(), c: Ss.Here, +w: Nt.Wd) -> {Nt.State.set(SsQ.Here.state(Ls.own(own9), c), Nt.Reg.next(), w) == SsQ.Here.state(Ls.own(own9), Me9.Here.keep(c, w)) : Nt.State}:
  match c:
    case Ss.Here{+m, +r, +g, _, _}:
      Hp.set.next(m, r, g, w)

def keep.live(+own9: Ls.Lane(), x: Ss.Fix, c: Ss.Here, +w: Nt.Wd, +live: Ls.Here.live(own9, x, c)) -> Ls.Here.live(own9, x, Me9.Here.keep(c, w)):
  match x c:
    case Ss.Fix{+y, +q, +max, +st, +ps} Ss.Here{+m, +r, +g, +new, +old}:
      Ls.live.in(own9, y, q, max, st, ps, m, Hp.Regs.keep(r, w), g, new, old, Hp.next(y, q, max, r, g, new, old, Ls.live.out(own9, y, q, max, st, ps, m, r, g, new, old, live), w), Ls.live.flats(own9, y, q, max, st, ps, m, r, g, new, old, live))

def keep.holds(+own9: Ls.Lane(), c: Ss.Here, -w: Nt.Wd, +z: Gc.Tree, +u: Nt.Wd, h: SsQ.Here.holds(Ls.own(own9), c, z, u)) -> SsQ.Here.holds(Ls.own(own9), Me9.Here.keep(c, w), z, u):
  match c:
    case Ss.Here{_, _, _, _, _}:
      h

def keep.frame(+own9: Ls.Lane(), x: Ss.Fix, c: Ss.Here, +a: Nat, +w: Nt.Wd, +t: Gc.Tree, f: DlN.Frame(own9, x, c, a, None{}), h: SsQ.Here.holds(Ls.own(own9), c, t, w)) -> DlN.Frame(own9, x, Me9.Here.keep(c, w), a, Some{t}):
  match x c f:
    case Ss.Fix{+y, _, _, _, _} Ss.Here{+m, Gc.Regs{_, _, _, _, _, _, _, _}, _, +new, +old} Tuple{s, Tuple{p, Tuple{e, _}}}:
      (s, (p, (e, h)))

def free.exp(+own9: Ls.Lane(), x: Ss.Fix, fine: Ss.Fix.fine(x), c: Ss.Here, live: Ls.Here.live(own9, x, c), +a: Nat, +ls: List<&2, Nt.Wd>, e: DlN.Here.free(own9, x, c, a)) -> {Nt.State.exp(SsQ.Here.state(Ls.own(own9), c), Rt.Exp.free(Me9.Layout.of(x)), ls) == Some{Nt.Wd.adr{a}} : Maybe<&2, Nt.Wd>}:
  match x fine c:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, _} Ss.Here{+m, +r, +g, +new, +old}:
      %e : {Nt.State.exp(Ow.state(Ls.own(own9), m, r, g), Rt.Exp.free(y), ls) == Some{Nt.Wd.adr{_}} : Maybe<&2, Nt.Wd>}
      Hp.free(y, layout, q, max, m, r, g, new, old, Ls.live.out(own9, y, q, max, st, ps, m, r, g, new, old, live), ls)

def out.exps(+own9: Ls.Lane(), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +c: Ss.Here, +live: Ls.Here.live(own9, x, c), +a: Nat, +free: DlN.Here.free(own9, x, c, a), +ls: List<&2, Nt.Wd>, +e: Nt.Exp, +w: Nt.Wd, +s: Nt.Wd, +ev: {Nt.State.exp(SsQ.Here.state(Ls.own(own9), c), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  {Nt.State.exps(SsQ.Here.state(Ls.own(own9), c), [e, Rt.Exp.free(Me9.Layout.of(x)), Rt.N(0n), Rt.W(s)], ls) == Some{[w, Nt.Wd.adr{a}, Nt.Wd.num{0n}, s]} : Maybe<&2, List<&2, Nt.Wd>>}:
  RkQ.exps.con(Ls.own(own9), c, e, [Rt.Exp.free(Me9.Layout.of(x)), Rt.N(0n), Rt.W(s)], ls, w, [Nt.Wd.adr{a}, Nt.Wd.num{0n}, s], ev,
    RkQ.exps.con(Ls.own(own9), c, Rt.Exp.free(Me9.Layout.of(x)), [Rt.N(0n), Rt.W(s)], ls, Nt.Wd.adr{a}, [Nt.Wd.num{0n}, s], free.exp(own9, x, fine, c, live, a, ls, free),
      RkQ.exps.two(Ls.own(own9), c, Rt.N(0n), Rt.W(s), ls, Nt.Wd.num{0n}, s, RkQ.exp.imm(Ls.own(own9), c, Nt.Wd.num{0n}, ls), RkQ.exp.imm(Ls.own(own9), c, s, ls))))

def out.run(+own9: Ls.Lane(), +p: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +c: Ss.Here, +live: Ls.Here.live(own9, x, c), +a: Nat, +free: DlN.Here.free(own9, x, c, a), +ls: List<&2, Nt.Wd>, +e: Nt.Exp, +w: Nt.Wd, +s: Nt.Wd, +ev: {Nt.State.exp(SsQ.Here.state(Ls.own(own9), c), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}) -> {RfQ.Runs(Ls.own(own9), x, 1n+p, Me9.Out.code(Me9.Layout.of(x), e, s), ls, c) == SsQ.Helper.run(Ls.own(own9), x, p, Rt.Rt.output(), [w, Nt.Wd.adr{a}, Nt.Wd.num{0n}, s], c) : Nt.Res}:
  Sr.run.jump(p, Nt.Fn.rt{Rt.Rt.output()}, [e, Rt.Exp.free(Me9.Layout.of(x)), Rt.N(0n), Rt.W(s)], ls, SsQ.Here.state(Ls.own(own9), c), Ss.Fix.fs(x), [w, Nt.Wd.adr{a}, Nt.Wd.num{0n}, s], out.exps(own9, x, fine, c, live, a, free, ls, e, w, s, ev))

def Goal(+own9: Ls.Lane(), +x: Ss.Fix, +v: Fl.Val, +n: Nat, +r: Nt.Res) -> Data:
  Gc.Alt(Ss.Ends.more(Ds.Done.steps(Ss.Fix.max(x), v), n, r), Gc.Alt(Ls.Full(r), DsN.Ended(own9, x, Fs.Val.turn(v), r)))

def goal.eq(+own9: Ls.Lane(), -x: Ss.Fix, -v: Fl.Val, -n: Nat, -r: Nt.Res, -r2: Nt.Res, e: {r == r2 : Nt.Res}, g: Goal(own9, x, v, n, r2)) -> Goal(own9, x, v, n, r):
  %Equal.sym(Nt.Res, r, r2, e) : Goal(own9, x, v, n, _)
  g

def goal.up(+own9: Ls.Lane(), +x: Ss.Fix, +v: Fl.Val, +z: Maybe<&2, Gc.Tree>, +s: Nt.Wd, +u: Fl.Val, +n: Nat, +r: Nt.Res, le: Gc.Le(Ds.Val.size(u), Ds.Val.size(v)), g: DnN.Goal(own9, x, z, s, Nil{}, u, n, r), ends: (DnN.Out(own9, x, z, s, Nil{}, Fs.Val.bytes(u), r) -> DsN.Ended(own9, x, Fs.Val.turn(v), r))) -> Goal(own9, x, v, 1n+n, r):
  match g:
    case Inl{Tuple{e, lt}}:
      Inl{(e, Me9.steps.next(Ds.Val.size(u), Ds.Val.size(v), n, Gc.Steps(Ss.Fix.max(x)), le, lt))}
    case Inr{Inl{f}}:
      Inr{Inl{f}}
    case Inr{Inr{o}}:
      Inr{Inr{ends(o)}}

def out.goal(+own9: Ls.Lane(), n: Nat, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +v: Fl.Val, +z: Maybe<&2, Gc.Tree>, +u: Fl.Val, +good: Ss.T(Fl.Val.is_term(u) && Re.Val.is_good(u, Re.Place.value{})), +c: Ss.Here, +live: Ls.Here.live(own9, x, c), +a: Nat, +frame: DlN.Frame(own9, x, c, a, z), +ls: List<&2, Nt.Wd>, +e: Nt.Exp, +w: Nt.Wd, +s: Nt.Wd, +ev: {Nt.State.exp(SsQ.Here.state(Ls.own(own9), c), e, ls) == Some{w} : Maybe<&2, Nt.Wd>},
  +holds: SsQ.Here.holds(Ls.own(own9), c, Re.Tree.of(u), w), +need: Unit, +le: Gc.Le(Ds.Val.size(u), Ds.Val.size(v)), ends: (@+r: Nt.Res -> DnN.Out(own9, x, z, s, Nil{}, Fs.Val.bytes(u), r) -> DsN.Ended(own9, x, Fs.Val.turn(v), r))) ->
  Goal(own9, x, v, n, RfQ.Runs(Ls.own(own9), x, n, Me9.Out.code(Me9.Layout.of(x), e, s), ls, c)):
  match n:
    case 0n:
      Inl{({==}, Me9.steps.few(0n, Ds.Val.size(v), Gc.Steps(Ss.Fix.max(x)), {==}))}
    case 1n+(+p):
      +r = SsQ.Helper.run(Ls.own(own9), x, p, Rt.Rt.output(), [w, Nt.Wd.adr{a}, Nt.Wd.num{0n}, s], c)
      goal.eq(own9, x, v, 1n+p, RfQ.Runs(Ls.own(own9), x, 1n+p, Me9.Out.code(Me9.Layout.of(x), e, s), ls, c), r, out.run(own9, p, x, fine, c, live, a, DlN.frame.free(own9, x, c, a, z, frame), ls, e, w, s, ev),
        goal.up(own9, x, v, z, s, u, p, r, le, DnN.output(own9, x, fine, a, z, s, c, (live, (frame, Me9.bytes.nil(c, a))), u, good, w, holds, need, p), ends(r)))

def halt.ends(+own9: Ls.Lane(), bs: Maybe<&2, List<&2, Word(8n)>>, +x: Ss.Fix, +v: Fl.Val, +r: Nt.Res, eb: {Fs.Val.bytes(v) == bs : Maybe<&2, List<&2, Word(8n)>>}, ask: {Fs.Val.ask(Fs.Val.live(v)) == Fs.Turn.none{} : Fs.Turn}, o: DnN.Out(own9, x, None{}, Nt.Status.ok(), Nil{}, bs, r)) -> DsN.Ended(own9, x, Fs.Val.turn(v), r):
  match bs o:
    case Some{+cs} Tuple{+k, Tuple{er, Tuple{rd, _}}}:
      %Equal.sym(Fs.Turn, Fs.Val.turn(v), Fs.Turn.halt{cs}, Me9.turn.some(v, cs, eb)) : DsN.Ended(own9, x, _, r)
      (SsQ.Here.state(Ls.own(own9), k), (er, rd))
    case None{} Tuple{+s, er}:
      %Equal.sym(Fs.Turn, Fs.Val.turn(v), Fs.Turn.none{}, Me9.turn.none(v, Fs.Turn.none{}, eb, ask)) : DsN.Ended(own9, x, _, r)
      (s, er)

def halt.goal(+own9: Ls.Lane(), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +v: Fl.Val, +good: Ss.T(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{})), +c: Ss.Here, +live: Ls.Here.live(own9, x, c), +a: Nat, +frame: DlN.Frame(own9, x, c, a, None{}), +need: Unit, +w: Nt.Wd, +v0: Nt.Wd, +u: Nt.Wd, +holds: SsQ.Here.holds(Ls.own(own9), c, Re.Tree.of(v), w), +ask: {Fs.Val.ask(Fs.Val.live(v)) == Fs.Turn.none{} : Fs.Turn}) -> Goal(own9, x, v, n, RfQ.Runs(Ls.own(own9), x, n, Me9.Out.code(Me9.Layout.of(x), Rt.L(0n), Nt.Status.ok()), [w, v0, u], c)):
  out.goal(own9, n, x, fine, v, None{}, v, good, c, live, a, frame, [w, v0, u], Rt.L(0n), w, Nt.Status.ok(), RkQ.exp.loc(Ls.own(own9), c, 0n, [w, v0, u], w, {==}), holds, need, K.le.refl(Ds.Val.size(v)), +r => o => halt.ends(own9, Fs.Val.bytes(v), x, v, r, {==}, ask, o))

def ask.ends(+own9: Ls.Lane(), bs: Maybe<&2, List<&2, Word(8n)>>, +x: Ss.Fix, +v: Fl.Val, +a: Fl.Val, +b: Fl.Val, +good: Ss.T(Fl.Val.is_term(b) && Re.Val.is_good(b, Re.Place.value{})), +r: Nt.Res, ea: {Fs.Val.bytes(a) == bs : Maybe<&2, List<&2, Word(8n)>>}, eb: {Fs.Val.bytes(v) == None{} : Maybe<&2, List<&2, Word(8n)>>}, ask: {Fs.Val.ask(Fs.Val.live(v)) == Fs.Ask.if(True{}, Fs.Val.bytes(a), b) : Fs.Turn},
  o: DnN.Out(own9, x, Some{Re.Tree.of(b)}, Nt.Status.more(), Nil{}, bs, r)) -> DsN.Ended(own9, x, Fs.Val.turn(v), r):
  match bs o:
    case Some{+cs} Tuple{+k, Tuple{er, Tuple{rd, Tuple{lv, nx}}}}:
      %Equal.sym(Fs.Turn, Fs.Val.turn(v), Fs.Turn.ask{cs, b}, Me9.turn.none(v, Fs.Turn.ask{cs, b}, eb, Equal.trans(Fs.Turn, Fs.Val.ask(Fs.Val.live(v)), Fs.Ask.if(True{}, Fs.Val.bytes(a), b), Fs.Turn.ask{cs, b}, ask, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Fs.Turn, m => Fs.Ask.if(True{}, m, b), Fs.Val.bytes(a), Some{cs}, ea)))) : DsN.Ended(own9, x, _, r)
      (k, (er, (rd, (lv, (nx, good)))))
    case None{} Tuple{+s, er}:
      %Equal.sym(Fs.Turn, Fs.Val.turn(v), Fs.Turn.none{}, Me9.turn.none(v, Fs.Turn.none{}, eb, Equal.trans(Fs.Turn, Fs.Val.ask(Fs.Val.live(v)), Fs.Ask.if(True{}, Fs.Val.bytes(a), b), Fs.Turn.none{}, ask, Equal.cong(Maybe<&2, List<&2, Word(8n)>>, Fs.Turn, m => Fs.Ask.if(True{}, m, b), Fs.Val.bytes(a), None{}, ea)))) : DsN.Ended(own9, x, _, r)
      (s, er)

def ask.run(+own9: Ls.Lane(), +x: Ss.Fix, +n: Nat, +c: Ss.Here, +w: Nt.Wd, +v0: Nt.Wd, +u: Nt.Wd, +w3: Nt.Wd, +w4: Nt.Wd, e3: {Nt.State.exp(SsQ.Here.state(Ls.own(own9), c), Nt.Exp.field{Sn.Session.name.do(), Rt.L(2n), 0n}, [w, v0, u]) == Some{w3} : Maybe<&2, Nt.Wd>}, e4: {Nt.State.exp(SsQ.Here.state(Ls.own(own9), c), Nt.Exp.field{Sn.Session.name.do(), Rt.L(2n), 1n}, [w, v0, u, w3]) == Some{w4} : Maybe<&2, Nt.Wd>}) ->
  {RfQ.Runs(Ls.own(own9), x, n, Me9.Ask.code(Me9.Layout.of(x)), [w, v0, u], c) == RfQ.Runs(Ls.own(own9), x, n, Me9.Out.code(Me9.Layout.of(x), Rt.L(3n), Nt.Status.more()), [w, v0, u, w3, w4], Me9.Here.keep(c, w4)) : Nt.Res}:
  %keep.state(own9, c, w4) : {RfQ.Runs(Ls.own(own9), x, n, Me9.Ask.code(Me9.Layout.of(x)), [w, v0, u], c) == Nt.Ins.run(n, Me9.Out.code(Me9.Layout.of(x), Rt.L(3n), Nt.Status.more()), [w, v0, u, w3, w4], _, Ss.Fix.fs(x)) : Nt.Res}
  Equal.trans(Nt.Res, RfQ.Runs(Ls.own(own9), x, n, Me9.Ask.code(Me9.Layout.of(x)), [w, v0, u], c), RfQ.Runs(Ls.own(own9), x, n, Nt.Ins.let{Nt.Exp.field{Sn.Session.name.do(), Rt.L(2n), 1n}, Nt.Ins.set{Nt.Reg.next(), Rt.L(4n), Me9.Out.code(Me9.Layout.of(x), Rt.L(3n), Nt.Status.more())}}, [w, v0, u, w3], c), Nt.Ins.run(n, Me9.Out.code(Me9.Layout.of(x), Rt.L(3n), Nt.Status.more()), [w, v0, u, w3, w4], Nt.State.set(SsQ.Here.state(Ls.own(own9), c), Nt.Reg.next(), w4), Ss.Fix.fs(x)),
    Sr.run.let(n, Nt.Exp.field{Sn.Session.name.do(), Rt.L(2n), 0n}, Nt.Ins.let{Nt.Exp.field{Sn.Session.name.do(), Rt.L(2n), 1n}, Nt.Ins.set{Nt.Reg.next(), Rt.L(4n), Me9.Out.code(Me9.Layout.of(x), Rt.L(3n), Nt.Status.more())}}, [w, v0, u], SsQ.Here.state(Ls.own(own9), c), Ss.Fix.fs(x), w3, e3),
    Equal.trans(Nt.Res, RfQ.Runs(Ls.own(own9), x, n, Nt.Ins.let{Nt.Exp.field{Sn.Session.name.do(), Rt.L(2n), 1n}, Nt.Ins.set{Nt.Reg.next(), Rt.L(4n), Me9.Out.code(Me9.Layout.of(x), Rt.L(3n), Nt.Status.more())}}, [w, v0, u, w3], c), RfQ.Runs(Ls.own(own9), x, n, Nt.Ins.set{Nt.Reg.next(), Rt.L(4n), Me9.Out.code(Me9.Layout.of(x), Rt.L(3n), Nt.Status.more())}, [w, v0, u, w3, w4], c), Nt.Ins.run(n, Me9.Out.code(Me9.Layout.of(x), Rt.L(3n), Nt.Status.more()), [w, v0, u, w3, w4], Nt.State.set(SsQ.Here.state(Ls.own(own9), c), Nt.Reg.next(), w4), Ss.Fix.fs(x)),
      Sr.run.let(n, Nt.Exp.field{Sn.Session.name.do(), Rt.L(2n), 1n}, Nt.Ins.set{Nt.Reg.next(), Rt.L(4n), Me9.Out.code(Me9.Layout.of(x), Rt.L(3n), Nt.Status.more())}, [w, v0, u, w3], SsQ.Here.state(Ls.own(own9), c), Ss.Fix.fs(x), w4, e4),
      Rk.run.set(n, Nt.Reg.next(), Rt.L(4n), Me9.Out.code(Me9.Layout.of(x), Rt.L(3n), Nt.Status.more()), [w, v0, u, w3, w4], SsQ.Here.state(Ls.own(own9), c), Ss.Fix.fs(x), w4, RkQ.exp.loc(Ls.own(own9), c, 4n, [w, v0, u, w3, w4], w4, {==}))))

def ask.last(+own9: Ls.Lane(), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +v: Fl.Val, +c: Ss.Here, +live: Ls.Here.live(own9, x, c), +a: Nat, +frame: DlN.Frame(own9, x, c, a, None{}), +need: Unit, +w: Nt.Wd, +v0: Nt.Wd, +u: Nt.Wd, +f0: Fl.Val, +f1: Fl.Val, +w3: Nt.Wd, +w4: Nt.Wd, h3: SsQ.Here.holds(Ls.own(own9), c, Re.Tree.of(f0), w3), h4: SsQ.Here.holds(Ls.own(own9), c, Re.Tree.of(f1), w4), p0: Dp.Field(f0, v), p1: Dp.Field(f1, v),
  t: Gc.And({Fs.Val.bytes(v) == None{} : Maybe<&2, List<&2, Word(8n)>>}, {Fs.Val.ask(Fs.Val.live(v)) == Fs.Ask.if(True{}, Fs.Val.bytes(f0), f1) : Fs.Turn})) -> Goal(own9, x, v, n, RfQ.Runs(Ls.own(own9), x, n, Me9.Out.code(Me9.Layout.of(x), Rt.L(3n), Nt.Status.more()), [w, v0, u, w3, w4], Me9.Here.keep(c, w4))):
  match p0 p1 t:
    case Tuple{g0, Tuple{s0, l0}} Tuple{g1, _} Tuple{eb, ask}:
      out.goal(own9, n, x, fine, v, Some{Re.Tree.of(f1)}, f0, g0, Me9.Here.keep(c, w4), keep.live(own9, x, c, w4, live), a, keep.frame(own9, x, c, a, w4, Re.Tree.of(f1), frame, h4), [w, v0, u, w3, w4], Rt.L(3n), w3, Nt.Status.more(), RkQ.exp.loc(Ls.own(own9), Me9.Here.keep(c, w4), 3n, [w, v0, u, w3, w4], w3, {==}), keep.holds(own9, c, w4, Re.Tree.of(f0), w3, h3),
        Unit{}, Me9.le.less(Ds.Val.size(f0), Ds.Val.size(v), s0),
        +r => o => ask.ends(own9, Fs.Val.bytes(f0), x, v, f0, f1, g1, r, {==}, eb, ask, o))

def ask.second(+own9: Ls.Lane(), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +v: Fl.Val, +good: Ss.T(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{})), +c: Ss.Here, +live: Ls.Here.live(own9, x, c), +a: Nat, +frame: DlN.Frame(own9, x, c, a, None{}), +need: Unit, +w: Nt.Wd, +v0: Nt.Wd, +u: Nt.Wd, +k: List<&2, Word(8n)>, +f0: Fl.Val, +f1: Fl.Val, +ec: {Dr.Read(v) == Some{Fl.View{k, Fl.Val.con{f0, Fl.Val.con{f1, Fl.Val.nil{}}}}} : Maybe<&2, Fl.View>}, +ek: {Sd.Name.is_eq(k, Sn.Session.name.do()) == True{} : Bool}, +w3: Nt.Wd, e3: {Nt.State.exp(SsQ.Here.state(Ls.own(own9), c), Nt.Exp.field{Sn.Session.name.do(), Rt.L(2n), 0n}, [w, v0, u]) == Some{w3} : Maybe<&2, Nt.Wd>}, h3: SsQ.Here.holds(Ls.own(own9), c, Re.Tree.of(f0), w3), p: Gc.And(Dp.Field(f0, v), Dp.Field(f1, v)), s: SmQ.Field(Ls.own(own9), c, [w, v0, u, w3], Rt.L(2n), Sn.Session.name.do(), 1n, f1)) -> Goal(own9, x, v, n, RfQ.Runs(Ls.own(own9), x, n, Me9.Ask.code(Me9.Layout.of(x)), [w, v0, u], c)):
  match p s:
    case Tuple{p0, p1} Tuple{+w4, Tuple{e4, h4}}:
      goal.eq(own9, x, v, n, RfQ.Runs(Ls.own(own9), x, n, Me9.Ask.code(Me9.Layout.of(x)), [w, v0, u], c), RfQ.Runs(Ls.own(own9), x, n, Me9.Out.code(Me9.Layout.of(x), Rt.L(3n), Nt.Status.more()), [w, v0, u, w3, w4], Me9.Here.keep(c, w4)), ask.run(own9, x, n, c, w, v0, u, w3, w4, e3, e4),
        ask.last(own9, x, fine, n, v, c, live, a, frame, need, w, v0, u, f0, f1, w3, w4, h3, h4, p0, p1, Me9.ask.turn(v, good, k, f0, f1, ec, ek)))

def ask.first(+own9: Ls.Lane(), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +v: Fl.Val, +good: Ss.T(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{})), +c: Ss.Here, +live: Ls.Here.live(own9, x, c), +a: Nat, +frame: DlN.Frame(own9, x, c, a, None{}), +need: Unit, +w: Nt.Wd, +v0: Nt.Wd, +u: Nt.Wd, +opn: CoN.Opened(Ls.deep(own9), c, Dr.Val.read(v), u), +k: List<&2, Word(8n)>, +f0: Fl.Val, +f1: Fl.Val, +ec: {Dr.Read(v) == Some{Fl.View{k, Fl.Val.con{f0, Fl.Val.con{f1, Fl.Val.nil{}}}}} : Maybe<&2, Fl.View>}, +ek: {Sd.Name.is_eq(k, Sn.Session.name.do()) == True{} : Bool}, +label: Ss.T(Nt.Label.is(Sv.View.label(Dr.Read(v)), Sn.Session.name.do())), +at1: {Fl.Val.at(Sm.View.fields(Dr.Read(v)), 1n) == Some{f1} : Maybe<&2, Fl.Val>}, s: SmQ.Field(Ls.own(own9), c, [w, v0, u], Rt.L(2n), Sn.Session.name.do(), 0n, f0)) -> Goal(own9, x, v, n, RfQ.Runs(Ls.own(own9), x, n, Me9.Ask.code(Me9.Layout.of(x)), [w, v0, u], c)):
  match s:
    case Tuple{+w3, Tuple{e3, h3}}:
      ask.second(own9, x, fine, n, v, good, c, live, a, frame, need, w, v0, u, k, f0, f1, ec, ek, w3, e3, h3, Do.fields.at(v, K.and.r(Fl.Val.is_term(v), Re.Val.is_good(v, Re.Place.value{}), good), k, f0, f1, ec, Me9.do.known(k, ek)),
        Lr.open.field(own9, Dr.Val.read(v), 1n, x, fine, c, live, [w, v0, u, w3], Rt.L(2n), Sn.Session.name.do(), f1, u, RkQ.exp.loc(Ls.own(own9), c, 2n, [w, v0, u, w3], u, {==}), label, at1, {==}, opn))

def ask.goal(+own9: Ls.Lane(), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +v: Fl.Val, +good: Ss.T(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{})), +c: Ss.Here, +live: Ls.Here.live(own9, x, c), +a: Nat, +frame: DlN.Frame(own9, x, c, a, None{}), +need: Unit, +w: Nt.Wd, +v0: Nt.Wd, +u: Nt.Wd, +opn: CoN.Opened(Ls.deep(own9), c, Dr.Val.read(v), u), +k: List<&2, Word(8n)>, +f0: Fl.Val, +f1: Fl.Val, +ec: {Dr.Read(v) == Some{Fl.View{k, Fl.Val.con{f0, Fl.Val.con{f1, Fl.Val.nil{}}}}} : Maybe<&2, Fl.View>}, +ek: {Sd.Name.is_eq(k, Sn.Session.name.do()) == True{} : Bool}) -> Goal(own9, x, v, n, RfQ.Runs(Ls.own(own9), x, n, Me9.Ask.code(Me9.Layout.of(x)), [w, v0, u], c)):
  +label = {(%Equal.sym(Maybe<&2, Fl.View>, Dr.Read(v), Some{Fl.View{k, Fl.Val.con{f0, Fl.Val.con{f1, Fl.Val.nil{}}}}}, ec) : Ss.T(Nt.Label.is(Sv.View.label(_), Sn.Session.name.do())); ek) : Ss.T(Nt.Label.is(Sv.View.label(Dr.Read(v)), Sn.Session.name.do()))}
  +at0 = {(%Equal.sym(Maybe<&2, Fl.View>, Dr.Read(v), Some{Fl.View{k, Fl.Val.con{f0, Fl.Val.con{f1, Fl.Val.nil{}}}}}, ec) : {Fl.Val.at(Sm.View.fields(_), 0n) == Some{f0} : Maybe<&2, Fl.Val>}; {==}) : {Fl.Val.at(Sm.View.fields(Dr.Read(v)), 0n) == Some{f0} : Maybe<&2, Fl.Val>}}
  +at1 = {(%Equal.sym(Maybe<&2, Fl.View>, Dr.Read(v), Some{Fl.View{k, Fl.Val.con{f0, Fl.Val.con{f1, Fl.Val.nil{}}}}}, ec) : {Fl.Val.at(Sm.View.fields(_), 1n) == Some{f1} : Maybe<&2, Fl.Val>}; {==}) : {Fl.Val.at(Sm.View.fields(Dr.Read(v)), 1n) == Some{f1} : Maybe<&2, Fl.Val>}}
  ask.first(own9, x, fine, n, v, good, c, live, a, frame, need, w, v0, u, opn, k, f0, f1, ec, ek, label, at1, Lr.open.field(own9, Dr.Val.read(v), 0n, x, fine, c, live, [w, v0, u], Rt.L(2n), Sn.Session.name.do(), f0, u, RkQ.exp.loc(Ls.own(own9), c, 2n, [w, v0, u], u, {==}), label, at0, {==}, opn))

def open.eq(+own9: Ls.Lane(), +x: Ss.Fix, +n: Nat, -b: Bool, +v: Fl.Val, +c: Ss.Here, +w: Nt.Wd, +v0: Nt.Wd, +u: Nt.Wd, opn: CoN.Opened(Ls.deep(own9), c, Dr.Val.read(v), u), e: {Co.Is.exact(Dr.Read(v), Sn.Session.name.do(), 2n) == b : Bool}) ->
  {RfQ.Runs(Ls.own(own9), x, n, Me9.Open.code(Me9.Layout.of(x)), [w, v0, u], c) == RfQ.Runs(Ls.own(own9), x, n, Sr.Pick(b, Me9.Ask.code(Me9.Layout.of(x)), Me9.Out.code(Me9.Layout.of(x), Rt.L(0n), Nt.Status.ok())), [w, v0, u], c) : Nt.Res}:
  %e : {RfQ.Runs(Ls.own(own9), x, n, Me9.Open.code(Me9.Layout.of(x)), [w, v0, u], c) == RfQ.Runs(Ls.own(own9), x, n, Sr.Pick(_, Me9.Ask.code(Me9.Layout.of(x)), Me9.Out.code(Me9.Layout.of(x), Rt.L(0n), Nt.Status.ok())), [w, v0, u], c) : Nt.Res}
  BtN.exact.if(Ls.deep(own9), x, n, Sn.Session.name.do(), 2n, 2n, Me9.Ask.code(Me9.Layout.of(x)), Me9.Out.code(Me9.Layout.of(x), Rt.L(0n), Nt.Status.ok()), [w, v0, u], c, Dr.Val.read(v), u, {==}, {==}, opn)

def case.goal(+own9: Ls.Lane(), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +v: Fl.Val, +good: Ss.T(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{})), +c: Ss.Here, +live: Ls.Here.live(own9, x, c), +a: Nat, +frame: DlN.Frame(own9, x, c, a, None{}), +need: Unit, +w: Nt.Wd, +v0: Nt.Wd, +u: Nt.Wd, +holds: SsQ.Here.holds(Ls.own(own9), c, Re.Tree.of(v), w), +opn: CoN.Opened(Ls.deep(own9), c, Dr.Val.read(v), u), s: Dc.Ask.case(Dr.Read(v))) -> Goal(own9, x, v, n, RfQ.Runs(Ls.own(own9), x, n, Me9.Open.code(Me9.Layout.of(x)), [w, v0, u], c)):
  match s:
    case Inl{Tuple{+k, Tuple{+f0, Tuple{+f1, Tuple{+ec, ek1}}}}}:
      +ek = {ek1 : {Sd.Name.is_eq(k, Sn.Session.name.do()) == True{} : Bool}}
      goal.eq(own9, x, v, n, RfQ.Runs(Ls.own(own9), x, n, Me9.Open.code(Me9.Layout.of(x)), [w, v0, u], c), RfQ.Runs(Ls.own(own9), x, n, Me9.Ask.code(Me9.Layout.of(x)), [w, v0, u], c),
        open.eq(own9, x, n, True{}, v, c, w, v0, u, opn, (%Equal.sym(Maybe<&2, Fl.View>, Dr.Read(v), Some{Fl.View{k, Fl.Val.con{f0, Fl.Val.con{f1, Fl.Val.nil{}}}}}, ec) : {Co.Is.exact(_, Sn.Session.name.do(), 2n) == True{} : Bool}; Dc.two.exact(k, Sn.Session.name.do(), f0, f1, ek))), ask.goal(own9, x, fine, n, v, good, c, live, a, frame, need, w, v0, u, opn, k, f0, f1, ec, ek))
    case Inr{Tuple{e1, e2}}:
      goal.eq(own9, x, v, n, RfQ.Runs(Ls.own(own9), x, n, Me9.Open.code(Me9.Layout.of(x)), [w, v0, u], c), RfQ.Runs(Ls.own(own9), x, n, Me9.Out.code(Me9.Layout.of(x), Rt.L(0n), Nt.Status.ok()), [w, v0, u], c), open.eq(own9, x, n, False{}, v, c, w, v0, u, opn, e1),
        halt.goal(own9, x, fine, n, v, good, c, live, a, frame, need, w, v0, u, holds, Equal.trans(Fs.Turn, Fs.Val.ask(Fs.Val.live(v)), Da.Ask.of(Dr.Read(v)), Fs.Turn.none{}, Da.ask.read(v, K.and.r(Fl.Val.is_term(v), Re.Val.is_good(v, Re.Place.value{}), good)), e2)))

def open.goal(+own9: Ls.Lane(), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +v: Fl.Val, +good: Ss.T(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{})), +h: Ss.Here, +live: Ls.Here.live(own9, x, h), +a: Nat, +frame: DlN.Frame(own9, x, h, a, None{}), +need: Unit, +w: Nt.Wd, +v0: Nt.Wd, +holds: SsQ.Here.holds(Ls.own(own9), h, Re.Tree.of(v), w), +r: Nt.Res, g: CoN.Goes(Ls.deep(own9), x, h, a, 0n, n, Me9.Open.code(Me9.Layout.of(x)), [w, v0], Dr.Val.read(v), r)) -> Goal(own9, x, v, n, r):
  match g:
    case Inl{Tuple{e, lt}}:
      Inl{(e, Me9.steps.few(n, Ds.Val.size(v), Gc.Steps(Ss.Fix.max(x)), lt))}
    case Inr{Tuple{+m, Tuple{+u, Tuple{e, Tuple{+keeps, opn}}}}}:
      +c = Ds.Here.with(h, m)
      +later = {DlN.later.same(own9, h, m, a, 0n, keeps) : DlN.Later(own9, h, c)}
      goal.eq(own9, x, v, n, r, RfQ.Runs(Ls.own(own9), x, n, Me9.Open.code(Me9.Layout.of(x)), [w, v0, u], c), e, case.goal(own9, x, fine, n, v, good, c, DlN.live.with(own9, x, h, m, a, 0n, keeps, live), a, DlN.later.frame(own9, x, h, c, a, None{}, later, frame), need, w, v0, u,
        DlN.later.holds(own9, h, c, Re.Tree.of(v), w, later, holds), opn, Dc.ask.case(Dr.Read(v), Dc.read.good(v, K.and.r(Fl.Val.is_term(v), Re.Val.is_good(v, Re.Place.value{}), good)))))

def done.goal(+own9: Ls.Lane(), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +n: Nat, +v: Fl.Val, +good: Ss.T(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{})), +h: Ss.Here, +live: Ls.Here.live(own9, x, h), +a: Nat, +frame: DlN.Frame(own9, x, h, a, None{}), +need: Unit, +w: Nt.Wd, +v0: Nt.Wd, +holds: SsQ.Here.holds(Ls.own(own9), h, Re.Tree.of(v), w)) -> Goal(own9, x, v, n, RfQ.Runs(Ls.own(own9), x, n, Me9.Done.code(Me9.Layout.of(x)), [w, v0], h)):
  open.goal(own9, x, fine, n, v, good, h, live, a, frame, need, w, v0, holds, RfQ.Runs(Ls.own(own9), x, n, Me9.Done.code(Me9.Layout.of(x)), [w, v0], h),
    Lr.open.run(own9, x, fine, h, live, DlN.frame.spare(own9, x, h, a, None{}, frame), v, K.and.l(Fl.Val.is_term(v), Re.Val.is_good(v, Re.Place.value{}), good), K.and.r(Fl.Val.is_term(v), Re.Val.is_good(v, Re.Place.value{}), good), w, holds, a, 0n, Ds.past.apart(h, a, 0n, DlN.frame.past(own9, x, h, a, None{}, frame)), n, Rt.L(0n), Me9.Open.code(Me9.Layout.of(x)), [w, v0], RkQ.exp.loc(Ls.own(own9), h, 0n, [w, v0], w, {==})))

def call.goal(+own9: Ls.Lane(), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +v: Fl.Val, +good: Ss.T(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{})), +h: Ss.Here, tight: Ls.Here.tight(own9, x, h), +w: Nt.Wd, +v0: Nt.Wd, +holds: SsQ.Here.holds(Ls.own(own9), h, Re.Tree.of(v), w), +need: Unit, +frame: DlN.Frame(own9, x, h, Me9.Free.at(x, h), None{}), +o: Ss.Go, +names: {Ss.Go.fn(o) == Some{Nt.Fn.rt{Sl.Rt.done()}} : Maybe<&2, Nt.Fn>}, +n: Nat) ->
  Goal(own9, x, v, n, Ss.Go.run(n, o, [w, v0], SsQ.Here.state(Ls.own(own9), h), Ss.Fix.fs(x))):
  (live, _) = tight
  goal.eq(own9, x, v, n, Ss.Go.run(n, o, [w, v0], SsQ.Here.state(Ls.own(own9), h), Ss.Fix.fs(x)), RfQ.Runs(Ls.own(own9), x, n, Me9.Done.code(Me9.Layout.of(x)), [w, v0], h),
    Equal.trans(Nt.Res, Ss.Go.run(n, o, [w, v0], SsQ.Here.state(Ls.own(own9), h), Ss.Fix.fs(x)), Gc.Fn.run(n, Nt.Fn.rt{Sl.Rt.done()}, [w, v0], SsQ.Here.state(Ls.own(own9), h), Ss.Fix.fs(x)), RfQ.Runs(Ls.own(own9), x, n, Me9.Done.code(Me9.Layout.of(x)), [w, v0], h),
      Sb.go.run.of(o, n, Nt.Fn.rt{Sl.Rt.done()}, names, 2n, Me9.Done.code(Me9.Layout.of(x)), [w, v0], SsQ.Here.state(Ls.own(own9), h), Ss.Fix.fs(x), Me9.done.found(x), {==}), Rk.fn.run(n, Nt.Fn.rt{Sl.Rt.done()}, 2n, Me9.Done.code(Me9.Layout.of(x)), [w, v0], SsQ.Here.state(Ls.own(own9), h), Ss.Fix.fs(x), Me9.done.found(x), {==})),
    done.goal(own9, x, fine, n, v, good, h, live, Me9.Free.at(x, h), frame, need, w, v0, holds))

def DsN.ends(own9, x, fine, v, good, h, live, ws, holds, asks, o, names, n):
  TkQ.two(Ls.own(own9), h, Re.Tree.of(v), Re.Frames.tree(Nil{}), ws, ws => Goal(own9, x, v, n, Ss.Go.run(n, o, ws, SsQ.Here.state(Ls.own(own9), h), Ss.Fix.fs(x))), holds, +w => +v0 => hw => _ => call.goal(own9, x, fine, v, good, h, live, w, v0, hw, Unit{}, frame(own9, x, fine, h, live), o, names, n))
