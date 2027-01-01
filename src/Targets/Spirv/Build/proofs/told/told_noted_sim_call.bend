# sim_call.bend, for an engine that may refuse. Made by handover/inside/told_alone.py

import Base
import ./told_noted_sim_spec.bend as Ss9Q0Tz
import ./told_noted_sim_test.bend as St9Q0Tz
import ./told_noted_sim_end.bend as Sn9Q0Tz
import ../../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../shared/roles/proofs/closed.bend as Cl
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Native/proofs/logged.bend as Lg
import ../noted/proofs_leg_run.bend as Lr0
import ../../../../../Compiler/Native/impl.bend as Nt
import ../lane/since.bend as NwQ
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../lane_tops.bend as Tp
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Select/proofs/own/sim_end.bend as SnQ
import ../../../../../Compiler/Native/proofs/leg.bend as Leg
import ../../../../../Compiler/Select/proofs/leg_run.bend as Lr
import ../../../../../Compiler/Select/proofs/own/sim_call.bend as Own9Q
import ../../../../../Compiler/Select/proofs/sim_call.bend as Own9
import ../../../../../Compiler/Select/proofs/sim_end.bend as Sn
import ../../../../../Compiler/Select/proofs/sim_run.bend as Sr

def call.ret(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +x: Ss.Fix, -y: Nat, -k: Nat, +p: Nat, -t: Fl.Step, +u: Nat, +es: List<&2, Nt.Exp>, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +fs: List<&2, Nt.Fun>, +ws: List<&2, Nt.Wd>, +w: Nt.Wd, +i: Ss.Here,
  a: {Nt.State.exps(SsQ.Here.state(own9, h), es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, b: {Gc.Fn.run(p, Nt.Fn.rt{u}, ws, SsQ.Here.state(own9, h), fs) == Nt.Res.ret{w, SsQ.Here.state(own9, i)} : Nt.Res},
  since: NwQ.Since(own9, x, h, i), e: Ss9Q0Tz.Ends(own9, top9, gs, i, x, y, k, 1n+p, t, Lg.run(1n+p, d, Nt.Wds.snoc(ls, w), SsQ.Here.state(own9, i), fs)), +uq: {Ck.Among(Lg.Helpers(), u) == True{} : Bool}) -> Ss9Q0Tz.Ends(own9, top9, gs, h, x, y, k, 1n+p, t, Lg.run(1n+p, Nt.Ins.call{u, es, d}, ls, SsQ.Here.state(own9, h), fs)):
  St9Q0Tz.ends.same(own9, top9, gs, h, x, y, k, 1n+p, t, Lg.run(1n+p, Nt.Ins.call{u, es, d}, ls, SsQ.Here.state(own9, h), fs), Lg.run(1n+p, d, Nt.Wds.snoc(ls, w), SsQ.Here.state(own9, i), fs),
    Lr0.run.call(p, u, es, d, ls, SsQ.Here.state(own9, h), fs, ws, Nt.Res.ret{w, SsQ.Here.state(own9, i)}, a, b, uq), Sn9Q0Tz.ends.since(own9, top9, gs, h, i, x, y, k, 1n+p, t, Lg.run(1n+p, d, Nt.Wds.snoc(ls, w), SsQ.Here.state(own9, i), fs), since, e))

def fix.has(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), -x: Ss.Fix, -y: Nat, -k: Nat, +n: Nat, -t: Fl.Step, +o: Nt.Test, +ex: Nt.Exp, +u: Nat, +es: List<&2, Nt.Exp>, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +fs: List<&2, Nt.Fun>, +w: Nt.Wd,
  +g: {Nt.State.exp(SsQ.Here.state(own9, h), ex, ls) == Some{w} : Maybe<&2, Nt.Wd>}, q: {Nt.Test.run(o, w, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>},
  e: Ss9Q0Tz.Ends(own9, top9, gs, h, x, y, k, n, t, Lg.run(n, d, Nt.Wds.snoc(ls, w), SsQ.Here.state(own9, h), fs))) -> Ss9Q0Tz.Ends(own9, top9, gs, h, x, y, k, n, t, Lg.run(n, Nt.Ins.fix{o, ex, Sl.Exp.any(), ex, u, es, d}, ls, SsQ.Here.state(own9, h), fs)):
  St9Q0Tz.ends.same(own9, top9, gs, h, x, y, k, n, t, Lg.run(n, Nt.Ins.fix{o, ex, Sl.Exp.any(), ex, u, es, d}, ls, SsQ.Here.state(own9, h), fs), Lg.run(n, d, Nt.Wds.snoc(ls, w), SsQ.Here.state(own9, h), fs),
    Lr0.run.fix.has(n, o, ex, Sl.Exp.any(), ex, u, es, d, ls, SsQ.Here.state(own9, h), fs, w, SnQ.test.one(own9, h, o, ex, ls, w, True{}, g, q), g), e)

def fix.ret(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +x: Ss.Fix, -y: Nat, -k: Nat, +p: Nat, -t: Fl.Step, +o: Nt.Test, +ex: Nt.Exp, +u: Nat, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +fs: List<&2, Nt.Fun>, +w: Nt.Wd, +v: Nt.Wd, +i: Ss.Here,
  +g: {Nt.State.exp(SsQ.Here.state(own9, h), ex, ls) == Some{w} : Maybe<&2, Nt.Wd>}, q: {Nt.Test.run(o, w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>},
  b: {Gc.Fn.run(p, Nt.Fn.rt{u}, [w], SsQ.Here.state(own9, h), fs) == Nt.Res.ret{v, SsQ.Here.state(own9, i)} : Nt.Res}, s: {Nt.Test.run(Nt.Test.none{}, v, v) == Some{False{}} : Maybe<&2, Bool>},
  since: NwQ.Since(own9, x, h, i), e: Ss9Q0Tz.Ends(own9, top9, gs, i, x, y, k, 1n+p, t, Lg.run(1n+p, d, Nt.Wds.snoc(ls, v), SsQ.Here.state(own9, i), fs)), +uq: {Ck.Among(Lg.Helpers(), u) == True{} : Bool}) -> Ss9Q0Tz.Ends(own9, top9, gs, h, x, y, k, 1n+p, t, Lg.run(1n+p, Nt.Ins.fix{o, ex, Sl.Exp.any(), ex, u, [ex], d}, ls, SsQ.Here.state(own9, h), fs)):
  St9Q0Tz.ends.same(own9, top9, gs, h, x, y, k, 1n+p, t, Lg.run(1n+p, Nt.Ins.fix{o, ex, Sl.Exp.any(), ex, u, [ex], d}, ls, SsQ.Here.state(own9, h), fs), Lg.run(1n+p, d, Nt.Wds.snoc(ls, v), SsQ.Here.state(own9, i), fs),
    Equal.trans(Nt.Res, Lg.run(1n+p, Nt.Ins.fix{o, ex, Sl.Exp.any(), ex, u, [ex], d}, ls, SsQ.Here.state(own9, h), fs), Leg.need(Nt.Res.ret{v, SsQ.Here.state(own9, i)}, w => s2 => Lg.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)),
      Lg.run(1n+p, d, Nt.Wds.snoc(ls, v), SsQ.Here.state(own9, i), fs),
      Lr0.run.fix.call(p, o, ex, Sl.Exp.any(), ex, u, [ex], d, ls, SsQ.Here.state(own9, h), fs, [w], Nt.Res.ret{v, SsQ.Here.state(own9, i)}, SnQ.test.one(own9, h, o, ex, ls, w, False{}, g, q), Own9Q.exps.one(own9, h, ex, ls, w, g), b, uq),
      Lr.need.some(v, SsQ.Here.state(own9, i), w => s2 => Lg.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), s)), Sn9Q0Tz.ends.since(own9, top9, gs, h, i, x, y, k, 1n+p, t, Lg.run(1n+p, d, Nt.Wds.snoc(ls, v), SsQ.Here.state(own9, i), fs), since, e))

def fix.none(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), -x: Ss.Fix, -y: Nat, -k: Nat, +p: Nat, +o: Nt.Test, +ex: Nt.Exp, +u: Nat, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +fs: List<&2, Nt.Fun>, +w: Nt.Wd,
  +g: {Nt.State.exp(SsQ.Here.state(own9, h), ex, ls) == Some{w} : Maybe<&2, Nt.Wd>}, q: {Nt.Test.run(o, w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, b: Ss.Fails(Gc.Fn.run(p, Nt.Fn.rt{u}, [w], SsQ.Here.state(own9, h), fs)), +uq: {Ck.Among(Lg.Helpers(), u) == True{} : Bool}) ->
  Ss9Q0Tz.Ends(own9, top9, gs, h, x, y, k, 1n+p, Fl.Step.stuck{}, Lg.run(1n+p, Nt.Ins.fix{o, ex, Sl.Exp.any(), ex, u, [ex], d}, ls, SsQ.Here.state(own9, h), fs)):
  match b:
    case Tuple{+s, r}:
      Inr{Inl{((0n, {==}), Inl{(s,
        Lr0.run.fix.call(p, o, ex, Sl.Exp.any(), ex, u, [ex], d, ls, SsQ.Here.state(own9, h), fs, [w], Nt.Res.ret{Nt.Wd.none{}, s}, SnQ.test.one(own9, h, o, ex, ls, w, False{}, g, q), Own9Q.exps.one(own9, h, ex, ls, w, g), r, uq))})}}

def fix.more(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +x: Ss.Fix, -k: Nat, +p: Nat, -t: Fl.Step, +o: Nt.Test, +ex: Nt.Exp, +u: Nat, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +fs: List<&2, Nt.Fun>, +w: Nt.Wd,
  +g: {Nt.State.exp(SsQ.Here.state(own9, h), ex, ls) == Some{w} : Maybe<&2, Nt.Wd>}, q: {Nt.Test.run(o, w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>},
  b: Ss.Ends.more(Ss.Helper.steps(x), p, Gc.Fn.run(p, Nt.Fn.rt{u}, [w], SsQ.Here.state(own9, h), fs)), +uq: {Ck.Among(Lg.Helpers(), u) == True{} : Bool}) ->
  Ss9Q0Tz.Ends(own9, top9, gs, h, x, Sn.Code.steps(x), k, 1n+p, t, Lg.run(1n+p, Nt.Ins.fix{o, ex, Sl.Exp.any(), ex, u, [ex], d}, ls, SsQ.Here.state(own9, h), fs)):
  match b:
    case Tuple{r, l}:
      Sn9Q0Tz.ends.more(own9, top9, gs, h, x, Sn.Code.steps(x), k, 1n+p, t, Lg.run(1n+p, Nt.Ins.fix{o, ex, Sl.Exp.any(), ex, u, [ex], d}, ls, SsQ.Here.state(own9, h), fs),
        Lr0.run.fix.call(p, o, ex, Sl.Exp.any(), ex, u, [ex], d, ls, SsQ.Here.state(own9, h), fs, [w], Nt.Res.more{}, SnQ.test.one(own9, h, o, ex, ls, w, False{}, g, q), Own9Q.exps.one(own9, h, ex, ls, w, g), r, uq), Own9.short.lt(x, p, l))

def fix.zero(+own9: Ow.Own, +top9: Tp.Top, +gs: Cl.Funs(), +x: Ss.Fix, -k: Nat, -t: Fl.Step, +o: Nt.Test, +ex: Nt.Exp, +u: Nat, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +fs: List<&2, Nt.Fun>, +w: Nt.Wd,
  +g: {Nt.State.exp(SsQ.Here.state(own9, h), ex, ls) == Some{w} : Maybe<&2, Nt.Wd>}, q: {Nt.Test.run(o, w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}) ->
  Ss9Q0Tz.Ends(own9, top9, gs, h, x, Sn.Code.steps(x), k, 0n, t, Lg.run(0n, Nt.Ins.fix{o, ex, Sl.Exp.any(), ex, u, [ex], d}, ls, SsQ.Here.state(own9, h), fs)):
  Sn9Q0Tz.ends.more(own9, top9, gs, h, x, Sn.Code.steps(x), k, 0n, t, Lg.run(0n, Nt.Ins.fix{o, ex, Sl.Exp.any(), ex, u, [ex], d}, ls, SsQ.Here.state(own9, h), fs),
    Sr.res.fix(Nt.State.test(SsQ.Here.state(own9, h), o, ex, Sl.Exp.any(), ls), False{}, Nt.State.exp(SsQ.Here.state(own9, h), ex, ls), w => Lg.run(0n, d, Nt.Wds.snoc(ls, w), SsQ.Here.state(own9, h), fs), u => Nt.Res.more{},
      SnQ.test.one(own9, h, o, ex, ls, w, False{}, g, q)), {==})
