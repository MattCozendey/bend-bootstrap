# sim_call.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen.py

import Base
import ./plain_rt_kit.bend as Rk0
import ../../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9
import ./plain_gc_spec.bend as Gc0
import ./sim_spec.bend as Ss9Q0
import ./sim_test.bend as St9Q0
import ./plain_leg_run.bend as Lr0
import ./sim_end.bend as Sn9Q0
import ../../../../shared/roles/proofs/closed.bend as Cl
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Native/impl.bend as Nt
import ../lane/since.bend as NwQ
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ./own_sim_end.bend as SnQ0
import ../../../../../Compiler/Select/impl.bend as Sl
import ./own_sim_call.bend as Own9Q0
import ../../../../../Compiler/Native/proofs/leg.bend as Leg
import ../../../../../Compiler/Select/proofs/leg_run.bend as Lr
import ../../../../../Compiler/Select/proofs/sim_call.bend as Own9
import ../../../../../Compiler/Select/proofs/sim_end.bend as Sn
import ../../../../../Compiler/Select/proofs/sim_run.bend as Sr

def call.ret(+own9: Ow.Own, +gs: Cl.Funs(), +x: Ss.Fix, -y: Nat, -k: Nat, +p: Nat, -t: Fl.Step, +u: Nat, +es: List<&2, Nt.Exp>, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +fs: List<&2, Nt.Fun>, +ws: List<&2, Nt.Wd>, +w: Nt.Wd, +i: Ss.Here,
  a: {Gv9.State.exps(own9, SsQ.Here.state(own9, h), es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, b: {Gc0.Fn.run(own9, p, Nt.Fn.rt{u}, ws, SsQ.Here.state(own9, h), fs) == Nt.Res.ret{w, SsQ.Here.state(own9, i)} : Nt.Res},
  since: NwQ.Since(own9, x, h, i), e: Ss9Q0.Ends(own9, gs, i, x, y, k, 1n+p, t, Gv9.Leg.run(own9, 1n+p, d, Nt.Wds.snoc(ls, w), SsQ.Here.state(own9, i), fs))) -> Ss9Q0.Ends(own9, gs, h, x, y, k, 1n+p, t, Gv9.Leg.run(own9, 1n+p, Nt.Ins.call{u, es, d}, ls, SsQ.Here.state(own9, h), fs)):
  St9Q0.ends.same(own9, gs, h, x, y, k, 1n+p, t, Gv9.Leg.run(own9, 1n+p, Nt.Ins.call{u, es, d}, ls, SsQ.Here.state(own9, h), fs), Gv9.Leg.run(own9, 1n+p, d, Nt.Wds.snoc(ls, w), SsQ.Here.state(own9, i), fs),
    Lr0.run.call(own9, p, u, es, d, ls, SsQ.Here.state(own9, h), fs, ws, Nt.Res.ret{w, SsQ.Here.state(own9, i)}, a, b), Sn9Q0.ends.since(own9, gs, h, i, x, y, k, 1n+p, t, Gv9.Leg.run(own9, 1n+p, d, Nt.Wds.snoc(ls, w), SsQ.Here.state(own9, i), fs), since, e))

def fix.has(+own9: Ow.Own, +gs: Cl.Funs(), -x: Ss.Fix, -y: Nat, -k: Nat, +n: Nat, -t: Fl.Step, +o: Nt.Test, +ex: Nt.Exp, +u: Nat, +es: List<&2, Nt.Exp>, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +fs: List<&2, Nt.Fun>, +w: Nt.Wd,
  +g: {Gv9.State.exp(own9, SsQ.Here.state(own9, h), ex, ls) == Some{w} : Maybe<&2, Nt.Wd>}, q: {Nt.Test.run(o, w, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>},
  e: Ss9Q0.Ends(own9, gs, h, x, y, k, n, t, Gv9.Leg.run(own9, n, d, Nt.Wds.snoc(ls, w), SsQ.Here.state(own9, h), fs))) -> Ss9Q0.Ends(own9, gs, h, x, y, k, n, t, Gv9.Leg.run(own9, n, Nt.Ins.fix{o, ex, Sl.Exp.any(), ex, u, es, d}, ls, SsQ.Here.state(own9, h), fs)):
  St9Q0.ends.same(own9, gs, h, x, y, k, n, t, Gv9.Leg.run(own9, n, Nt.Ins.fix{o, ex, Sl.Exp.any(), ex, u, es, d}, ls, SsQ.Here.state(own9, h), fs), Gv9.Leg.run(own9, n, d, Nt.Wds.snoc(ls, w), SsQ.Here.state(own9, h), fs),
    Lr0.run.fix.has(own9, n, o, ex, Sl.Exp.any(), ex, u, es, d, ls, SsQ.Here.state(own9, h), fs, w, SnQ0.test.one(own9, h, o, ex, ls, w, True{}, g, q), g), e)

def fix.ret(+own9: Ow.Own, +gs: Cl.Funs(), +x: Ss.Fix, -y: Nat, -k: Nat, +p: Nat, -t: Fl.Step, +o: Nt.Test, +ex: Nt.Exp, +u: Nat, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +fs: List<&2, Nt.Fun>, +w: Nt.Wd, +v: Nt.Wd, +i: Ss.Here,
  +g: {Gv9.State.exp(own9, SsQ.Here.state(own9, h), ex, ls) == Some{w} : Maybe<&2, Nt.Wd>}, q: {Nt.Test.run(o, w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>},
  b: {Gc0.Fn.run(own9, p, Nt.Fn.rt{u}, [w], SsQ.Here.state(own9, h), fs) == Nt.Res.ret{v, SsQ.Here.state(own9, i)} : Nt.Res}, s: {Nt.Test.run(Nt.Test.none{}, v, v) == Some{False{}} : Maybe<&2, Bool>},
  since: NwQ.Since(own9, x, h, i), e: Ss9Q0.Ends(own9, gs, i, x, y, k, 1n+p, t, Gv9.Leg.run(own9, 1n+p, d, Nt.Wds.snoc(ls, v), SsQ.Here.state(own9, i), fs))) -> Ss9Q0.Ends(own9, gs, h, x, y, k, 1n+p, t, Gv9.Leg.run(own9, 1n+p, Nt.Ins.fix{o, ex, Sl.Exp.any(), ex, u, [ex], d}, ls, SsQ.Here.state(own9, h), fs)):
  St9Q0.ends.same(own9, gs, h, x, y, k, 1n+p, t, Gv9.Leg.run(own9, 1n+p, Nt.Ins.fix{o, ex, Sl.Exp.any(), ex, u, [ex], d}, ls, SsQ.Here.state(own9, h), fs), Gv9.Leg.run(own9, 1n+p, d, Nt.Wds.snoc(ls, v), SsQ.Here.state(own9, i), fs),
    Equal.trans(Nt.Res, Gv9.Leg.run(own9, 1n+p, Nt.Ins.fix{o, ex, Sl.Exp.any(), ex, u, [ex], d}, ls, SsQ.Here.state(own9, h), fs), Leg.need(Nt.Res.ret{v, SsQ.Here.state(own9, i)}, w => s2 => Gv9.Leg.run(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)),
      Gv9.Leg.run(own9, 1n+p, d, Nt.Wds.snoc(ls, v), SsQ.Here.state(own9, i), fs),
      Lr0.run.fix.call(own9, p, o, ex, Sl.Exp.any(), ex, u, [ex], d, ls, SsQ.Here.state(own9, h), fs, [w], Nt.Res.ret{v, SsQ.Here.state(own9, i)}, SnQ0.test.one(own9, h, o, ex, ls, w, False{}, g, q), Own9Q0.exps.one(own9, h, ex, ls, w, g), b),
      Lr.need.some(v, SsQ.Here.state(own9, i), w => s2 => Gv9.Leg.run(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), s)), Sn9Q0.ends.since(own9, gs, h, i, x, y, k, 1n+p, t, Gv9.Leg.run(own9, 1n+p, d, Nt.Wds.snoc(ls, v), SsQ.Here.state(own9, i), fs), since, e))

# the same for a function without a mark
def free.ret(+own9: Ow.Own, +gs: Cl.Funs(), +x: Ss.Fix, -y: Nat, -k: Nat, +p: Nat, -t: Fl.Step, +o: Nt.Test, +ex: Nt.Exp, +u: Nat, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +fs: List<&2, Nt.Fun>, +w: Nt.Wd, +v: Nt.Wd, +i: Ss.Here,
  +g: {Gv9.State.exp(own9, SsQ.Here.state(own9, h), ex, ls) == Some{w} : Maybe<&2, Nt.Wd>}, q: {Nt.Test.run(o, w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>},
  b: {Gc0.Fn.run(own9, p, Nt.Fn.rt{u}, [w], SsQ.Here.state(own9, h), fs) == Nt.Res.ret{v, SsQ.Here.state(own9, i)} : Nt.Res}, s: {Nt.Test.run(Nt.Test.none{}, v, v) == Some{False{}} : Maybe<&2, Bool>},
  since: NwQ.Since(own9, x, h, i), e: Ss9Q0.Ends(own9, gs, i, x, y, k, 1n+p, t, Gv9.Leg.run(own9, 1n+p, d, Nt.Wds.snoc(ls, v), SsQ.Here.state(own9, i), fs)), no: {Ck.Is.bulk(Nt.Fn.rt{u}) == False{} : Bool}) -> Ss9Q0.Ends(own9, gs, h, x, y, k, 1n+p, t, Gv9.Leg.run(own9, 1n+p, Nt.Ins.fix{o, ex, Sl.Exp.any(), ex, u, [ex], d}, ls, SsQ.Here.state(own9, h), fs)):
  St9Q0.ends.same(own9, gs, h, x, y, k, 1n+p, t, Gv9.Leg.run(own9, 1n+p, Nt.Ins.fix{o, ex, Sl.Exp.any(), ex, u, [ex], d}, ls, SsQ.Here.state(own9, h), fs), Gv9.Leg.run(own9, 1n+p, d, Nt.Wds.snoc(ls, v), SsQ.Here.state(own9, i), fs),
    Equal.trans(Nt.Res, Gv9.Leg.run(own9, 1n+p, Nt.Ins.fix{o, ex, Sl.Exp.any(), ex, u, [ex], d}, ls, SsQ.Here.state(own9, h), fs), Leg.need(Nt.Res.ret{v, SsQ.Here.state(own9, i)}, w => s2 => Gv9.Leg.run(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)),
      Gv9.Leg.run(own9, 1n+p, d, Nt.Wds.snoc(ls, v), SsQ.Here.state(own9, i), fs),
      Lr0.run.fix.call(own9, p, o, ex, Sl.Exp.any(), ex, u, [ex], d, ls, SsQ.Here.state(own9, h), fs, [w], Nt.Res.ret{v, SsQ.Here.state(own9, i)}, SnQ0.test.one(own9, h, o, ex, ls, w, False{}, g, q), Own9Q0.exps.one(own9, h, ex, ls, w, g), Equal.trans(Nt.Res, Gc0.Fn.at(own9, p, Nt.Fn.rt{u}, [w], SsQ.Here.state(own9, h), fs), Gc0.Fn.run(own9, p, Nt.Fn.rt{u}, [w], SsQ.Here.state(own9, h), fs), Nt.Res.ret{v, SsQ.Here.state(own9, i)}, Equal.sym(Nt.Res, Gc0.Fn.run(own9, p, Nt.Fn.rt{u}, [w], SsQ.Here.state(own9, h), fs), Gc0.Fn.at(own9, p, Nt.Fn.rt{u}, [w], SsQ.Here.state(own9, h), fs), Rk0.free.at(own9, p, Nt.Fn.rt{u}, [w], SsQ.Here.state(own9, h), fs, no)), b)),
      Lr.need.some(v, SsQ.Here.state(own9, i), w => s2 => Gv9.Leg.run(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), s)), Sn9Q0.ends.since(own9, gs, h, i, x, y, k, 1n+p, t, Gv9.Leg.run(own9, 1n+p, d, Nt.Wds.snoc(ls, v), SsQ.Here.state(own9, i), fs), since, e))

def fix.none(+own9: Ow.Own, +gs: Cl.Funs(), -x: Ss.Fix, -y: Nat, -k: Nat, +p: Nat, +o: Nt.Test, +ex: Nt.Exp, +u: Nat, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +fs: List<&2, Nt.Fun>, +w: Nt.Wd,
  +g: {Gv9.State.exp(own9, SsQ.Here.state(own9, h), ex, ls) == Some{w} : Maybe<&2, Nt.Wd>}, q: {Nt.Test.run(o, w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, b: Ss.Fails(Gc0.Fn.run(own9, p, Nt.Fn.rt{u}, [w], SsQ.Here.state(own9, h), fs))) ->
  Ss9Q0.Ends(own9, gs, h, x, y, k, 1n+p, Fl.Step.stuck{}, Gv9.Leg.run(own9, 1n+p, Nt.Ins.fix{o, ex, Sl.Exp.any(), ex, u, [ex], d}, ls, SsQ.Here.state(own9, h), fs)):
  match b:
    case Tuple{+s, r}:
      Inr{Inl{((0n, {==}), Inl{(s,
        Lr0.run.fix.call(own9, p, o, ex, Sl.Exp.any(), ex, u, [ex], d, ls, SsQ.Here.state(own9, h), fs, [w], Nt.Res.ret{Nt.Wd.none{}, s}, SnQ0.test.one(own9, h, o, ex, ls, w, False{}, g, q), Own9Q0.exps.one(own9, h, ex, ls, w, g), r))})}}

# the same for a function without a mark
def free.none(+own9: Ow.Own, +gs: Cl.Funs(), -x: Ss.Fix, -y: Nat, -k: Nat, +p: Nat, +o: Nt.Test, +ex: Nt.Exp, +u: Nat, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +fs: List<&2, Nt.Fun>, +w: Nt.Wd,
  +g: {Gv9.State.exp(own9, SsQ.Here.state(own9, h), ex, ls) == Some{w} : Maybe<&2, Nt.Wd>}, q: {Nt.Test.run(o, w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, b: Ss.Fails(Gc0.Fn.run(own9, p, Nt.Fn.rt{u}, [w], SsQ.Here.state(own9, h), fs)), no: {Ck.Is.bulk(Nt.Fn.rt{u}) == False{} : Bool}) ->
  Ss9Q0.Ends(own9, gs, h, x, y, k, 1n+p, Fl.Step.stuck{}, Gv9.Leg.run(own9, 1n+p, Nt.Ins.fix{o, ex, Sl.Exp.any(), ex, u, [ex], d}, ls, SsQ.Here.state(own9, h), fs)):
  match b:
    case Tuple{+s, r}:
      Inr{Inl{((0n, {==}), Inl{(s,
        Lr0.run.fix.call(own9, p, o, ex, Sl.Exp.any(), ex, u, [ex], d, ls, SsQ.Here.state(own9, h), fs, [w], Nt.Res.ret{Nt.Wd.none{}, s}, SnQ0.test.one(own9, h, o, ex, ls, w, False{}, g, q), Own9Q0.exps.one(own9, h, ex, ls, w, g), Equal.trans(Nt.Res, Gc0.Fn.at(own9, p, Nt.Fn.rt{u}, [w], SsQ.Here.state(own9, h), fs), Gc0.Fn.run(own9, p, Nt.Fn.rt{u}, [w], SsQ.Here.state(own9, h), fs), Nt.Res.ret{Nt.Wd.none{}, s}, Equal.sym(Nt.Res, Gc0.Fn.run(own9, p, Nt.Fn.rt{u}, [w], SsQ.Here.state(own9, h), fs), Gc0.Fn.at(own9, p, Nt.Fn.rt{u}, [w], SsQ.Here.state(own9, h), fs), Rk0.free.at(own9, p, Nt.Fn.rt{u}, [w], SsQ.Here.state(own9, h), fs, no)), r)))})}}

def fix.more(+own9: Ow.Own, +gs: Cl.Funs(), +x: Ss.Fix, -k: Nat, +p: Nat, -t: Fl.Step, +o: Nt.Test, +ex: Nt.Exp, +u: Nat, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +fs: List<&2, Nt.Fun>, +w: Nt.Wd,
  +g: {Gv9.State.exp(own9, SsQ.Here.state(own9, h), ex, ls) == Some{w} : Maybe<&2, Nt.Wd>}, q: {Nt.Test.run(o, w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>},
  b: Ss.Ends.more(Ss.Helper.steps(x), p, Gc0.Fn.run(own9, p, Nt.Fn.rt{u}, [w], SsQ.Here.state(own9, h), fs))) ->
  Ss9Q0.Ends(own9, gs, h, x, Sn.Code.steps(x), k, 1n+p, t, Gv9.Leg.run(own9, 1n+p, Nt.Ins.fix{o, ex, Sl.Exp.any(), ex, u, [ex], d}, ls, SsQ.Here.state(own9, h), fs)):
  match b:
    case Tuple{r, l}:
      Sn9Q0.ends.more(own9, gs, h, x, Sn.Code.steps(x), k, 1n+p, t, Gv9.Leg.run(own9, 1n+p, Nt.Ins.fix{o, ex, Sl.Exp.any(), ex, u, [ex], d}, ls, SsQ.Here.state(own9, h), fs),
        Lr0.run.fix.call(own9, p, o, ex, Sl.Exp.any(), ex, u, [ex], d, ls, SsQ.Here.state(own9, h), fs, [w], Nt.Res.more{}, SnQ0.test.one(own9, h, o, ex, ls, w, False{}, g, q), Own9Q0.exps.one(own9, h, ex, ls, w, g), r), Own9.short.lt(x, p, l))

# the same for a function without a mark
def free.more(+own9: Ow.Own, +gs: Cl.Funs(), +x: Ss.Fix, -k: Nat, +p: Nat, -t: Fl.Step, +o: Nt.Test, +ex: Nt.Exp, +u: Nat, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +fs: List<&2, Nt.Fun>, +w: Nt.Wd,
  +g: {Gv9.State.exp(own9, SsQ.Here.state(own9, h), ex, ls) == Some{w} : Maybe<&2, Nt.Wd>}, q: {Nt.Test.run(o, w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>},
  b: Ss.Ends.more(Ss.Helper.steps(x), p, Gc0.Fn.run(own9, p, Nt.Fn.rt{u}, [w], SsQ.Here.state(own9, h), fs)), no: {Ck.Is.bulk(Nt.Fn.rt{u}) == False{} : Bool}) ->
  Ss9Q0.Ends(own9, gs, h, x, Sn.Code.steps(x), k, 1n+p, t, Gv9.Leg.run(own9, 1n+p, Nt.Ins.fix{o, ex, Sl.Exp.any(), ex, u, [ex], d}, ls, SsQ.Here.state(own9, h), fs)):
  match b:
    case Tuple{r, l}:
      Sn9Q0.ends.more(own9, gs, h, x, Sn.Code.steps(x), k, 1n+p, t, Gv9.Leg.run(own9, 1n+p, Nt.Ins.fix{o, ex, Sl.Exp.any(), ex, u, [ex], d}, ls, SsQ.Here.state(own9, h), fs),
        Lr0.run.fix.call(own9, p, o, ex, Sl.Exp.any(), ex, u, [ex], d, ls, SsQ.Here.state(own9, h), fs, [w], Nt.Res.more{}, SnQ0.test.one(own9, h, o, ex, ls, w, False{}, g, q), Own9Q0.exps.one(own9, h, ex, ls, w, g), Equal.trans(Nt.Res, Gc0.Fn.at(own9, p, Nt.Fn.rt{u}, [w], SsQ.Here.state(own9, h), fs), Gc0.Fn.run(own9, p, Nt.Fn.rt{u}, [w], SsQ.Here.state(own9, h), fs), Nt.Res.more{}, Equal.sym(Nt.Res, Gc0.Fn.run(own9, p, Nt.Fn.rt{u}, [w], SsQ.Here.state(own9, h), fs), Gc0.Fn.at(own9, p, Nt.Fn.rt{u}, [w], SsQ.Here.state(own9, h), fs), Rk0.free.at(own9, p, Nt.Fn.rt{u}, [w], SsQ.Here.state(own9, h), fs, no)), r)), Own9.short.lt(x, p, l))

def fix.zero(+own9: Ow.Own, +gs: Cl.Funs(), +x: Ss.Fix, -k: Nat, -t: Fl.Step, +o: Nt.Test, +ex: Nt.Exp, +u: Nat, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +fs: List<&2, Nt.Fun>, +w: Nt.Wd,
  +g: {Gv9.State.exp(own9, SsQ.Here.state(own9, h), ex, ls) == Some{w} : Maybe<&2, Nt.Wd>}, q: {Nt.Test.run(o, w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}) ->
  Ss9Q0.Ends(own9, gs, h, x, Sn.Code.steps(x), k, 0n, t, Gv9.Leg.run(own9, 0n, Nt.Ins.fix{o, ex, Sl.Exp.any(), ex, u, [ex], d}, ls, SsQ.Here.state(own9, h), fs)):
  Sn9Q0.ends.more(own9, gs, h, x, Sn.Code.steps(x), k, 0n, t, Gv9.Leg.run(own9, 0n, Nt.Ins.fix{o, ex, Sl.Exp.any(), ex, u, [ex], d}, ls, SsQ.Here.state(own9, h), fs),
    Sr.res.fix(Gv9.State.test(own9, SsQ.Here.state(own9, h), o, ex, Sl.Exp.any(), ls), False{}, Gv9.State.exp(own9, SsQ.Here.state(own9, h), ex, ls), w => Gv9.Leg.run(own9, 0n, d, Nt.Wds.snoc(ls, w), SsQ.Here.state(own9, h), fs), u => Nt.Res.more{},
      SnQ0.test.one(own9, h, o, ex, ls, w, False{}, g, q)), {==})
