# sim_call.bend of Compiler/Select/proofs, for each list gs of functions that has those of fine.bend. Made by a script

import Base
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/sim_run.bend as Sr
import ../../../../../Compiler/Select/proofs/sim_end.bend as Sn
import ./sim_end.bend as Sn9
import ./sim_spec.bend as Ss9
import ./sim_test.bend as St9
import ../../../../../Compiler/Select/proofs/sim_call.bend as Own9
import ./since.bend as Nw
import ../closed.bend as Cl

def call.ret(+gs: Cl.Funs(), +x: Ss.Fix, -y: Nat, -k: Nat, +p: Nat, -t: Fl.Step, +u: Nat, +es: List<&2, Nt.Exp>, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +fs: List<&2, Nt.Fun>, +ws: List<&2, Nt.Wd>, +w: Nt.Wd, +i: Ss.Here,
  a: {Nt.State.exps(Ss.Here.state(h), es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, b: {Gc.Fn.run(p, Nt.Fn.rt{u}, ws, Ss.Here.state(h), fs) == Nt.Res.ret{w, Ss.Here.state(i)} : Nt.Res},
  since: Nw.Since(x, h, i), e: Ss9.Ends(gs, i, x, y, k, 1n+p, t, Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), Ss.Here.state(i), fs))) -> Ss9.Ends(gs, h, x, y, k, 1n+p, t, Nt.Ins.run(1n+p, Nt.Ins.call{u, es, d}, ls, Ss.Here.state(h), fs)):
  St9.ends.same(gs, h, x, y, k, 1n+p, t, Nt.Ins.run(1n+p, Nt.Ins.call{u, es, d}, ls, Ss.Here.state(h), fs), Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), Ss.Here.state(i), fs),
    Sr.run.call(p, u, es, d, ls, Ss.Here.state(h), fs, ws, Nt.Res.ret{w, Ss.Here.state(i)}, a, b), Sn9.ends.since(gs, h, i, x, y, k, 1n+p, t, Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), Ss.Here.state(i), fs), since, e))

def fix.has(+gs: Cl.Funs(), -x: Ss.Fix, -y: Nat, -k: Nat, +n: Nat, -t: Fl.Step, +o: Nt.Test, +ex: Nt.Exp, +u: Nat, +es: List<&2, Nt.Exp>, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +fs: List<&2, Nt.Fun>, +w: Nt.Wd,
  +g: {Nt.State.exp(Ss.Here.state(h), ex, ls) == Some{w} : Maybe<&2, Nt.Wd>}, q: {Nt.Test.run(o, w, Nt.Wd.none{}) == Some{True{}} : Maybe<&2, Bool>},
  e: Ss9.Ends(gs, h, x, y, k, n, t, Nt.Ins.run(n, d, Nt.Wds.snoc(ls, w), Ss.Here.state(h), fs))) -> Ss9.Ends(gs, h, x, y, k, n, t, Nt.Ins.run(n, Nt.Ins.fix{o, ex, Sl.Exp.any(), ex, u, es, d}, ls, Ss.Here.state(h), fs)):
  St9.ends.same(gs, h, x, y, k, n, t, Nt.Ins.run(n, Nt.Ins.fix{o, ex, Sl.Exp.any(), ex, u, es, d}, ls, Ss.Here.state(h), fs), Nt.Ins.run(n, d, Nt.Wds.snoc(ls, w), Ss.Here.state(h), fs),
    Sr.run.fix.has(n, o, ex, Sl.Exp.any(), ex, u, es, d, ls, Ss.Here.state(h), fs, w, Sn.test.one(h, o, ex, ls, w, True{}, g, q), g), e)

def fix.ret(+gs: Cl.Funs(), +x: Ss.Fix, -y: Nat, -k: Nat, +p: Nat, -t: Fl.Step, +o: Nt.Test, +ex: Nt.Exp, +u: Nat, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +fs: List<&2, Nt.Fun>, +w: Nt.Wd, +v: Nt.Wd, +i: Ss.Here,
  +g: {Nt.State.exp(Ss.Here.state(h), ex, ls) == Some{w} : Maybe<&2, Nt.Wd>}, q: {Nt.Test.run(o, w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>},
  b: {Gc.Fn.run(p, Nt.Fn.rt{u}, [w], Ss.Here.state(h), fs) == Nt.Res.ret{v, Ss.Here.state(i)} : Nt.Res}, s: {Nt.Test.run(Nt.Test.none{}, v, v) == Some{False{}} : Maybe<&2, Bool>},
  since: Nw.Since(x, h, i), e: Ss9.Ends(gs, i, x, y, k, 1n+p, t, Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, v), Ss.Here.state(i), fs))) -> Ss9.Ends(gs, h, x, y, k, 1n+p, t, Nt.Ins.run(1n+p, Nt.Ins.fix{o, ex, Sl.Exp.any(), ex, u, [ex], d}, ls, Ss.Here.state(h), fs)):
  St9.ends.same(gs, h, x, y, k, 1n+p, t, Nt.Ins.run(1n+p, Nt.Ins.fix{o, ex, Sl.Exp.any(), ex, u, [ex], d}, ls, Ss.Here.state(h), fs), Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, v), Ss.Here.state(i), fs),
    Equal.trans(Nt.Res, Nt.Ins.run(1n+p, Nt.Ins.fix{o, ex, Sl.Exp.any(), ex, u, [ex], d}, ls, Ss.Here.state(h), fs), Nt.Res.need(Nt.Res.ret{v, Ss.Here.state(i)}, w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)),
      Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, v), Ss.Here.state(i), fs),
      Sr.run.fix.call(p, o, ex, Sl.Exp.any(), ex, u, [ex], d, ls, Ss.Here.state(h), fs, [w], Nt.Res.ret{v, Ss.Here.state(i)}, Sn.test.one(h, o, ex, ls, w, False{}, g, q), Own9.exps.one(h, ex, ls, w, g), b),
      Sr.need.some(v, Ss.Here.state(i), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), s)), Sn9.ends.since(gs, h, i, x, y, k, 1n+p, t, Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, v), Ss.Here.state(i), fs), since, e))

def fix.none(+gs: Cl.Funs(), -x: Ss.Fix, -y: Nat, -k: Nat, +p: Nat, +o: Nt.Test, +ex: Nt.Exp, +u: Nat, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +fs: List<&2, Nt.Fun>, +w: Nt.Wd,
  +g: {Nt.State.exp(Ss.Here.state(h), ex, ls) == Some{w} : Maybe<&2, Nt.Wd>}, q: {Nt.Test.run(o, w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}, b: Ss.Fails(Gc.Fn.run(p, Nt.Fn.rt{u}, [w], Ss.Here.state(h), fs))) ->
  Ss9.Ends(gs, h, x, y, k, 1n+p, Fl.Step.stuck{}, Nt.Ins.run(1n+p, Nt.Ins.fix{o, ex, Sl.Exp.any(), ex, u, [ex], d}, ls, Ss.Here.state(h), fs)):
  match b:
    case Tuple{+s, r}:
      Inr{Inl{((0n, {==}), Inl{(s,
        Sr.run.fix.call(p, o, ex, Sl.Exp.any(), ex, u, [ex], d, ls, Ss.Here.state(h), fs, [w], Nt.Res.ret{Nt.Wd.none{}, s}, Sn.test.one(h, o, ex, ls, w, False{}, g, q), Own9.exps.one(h, ex, ls, w, g), r))})}}

def fix.more(+gs: Cl.Funs(), +x: Ss.Fix, -k: Nat, +p: Nat, -t: Fl.Step, +o: Nt.Test, +ex: Nt.Exp, +u: Nat, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +fs: List<&2, Nt.Fun>, +w: Nt.Wd,
  +g: {Nt.State.exp(Ss.Here.state(h), ex, ls) == Some{w} : Maybe<&2, Nt.Wd>}, q: {Nt.Test.run(o, w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>},
  b: Ss.Ends.more(Ss.Helper.steps(x), p, Gc.Fn.run(p, Nt.Fn.rt{u}, [w], Ss.Here.state(h), fs))) ->
  Ss9.Ends(gs, h, x, Sn.Code.steps(x), k, 1n+p, t, Nt.Ins.run(1n+p, Nt.Ins.fix{o, ex, Sl.Exp.any(), ex, u, [ex], d}, ls, Ss.Here.state(h), fs)):
  match b:
    case Tuple{r, l}:
      Sn9.ends.more(gs, h, x, Sn.Code.steps(x), k, 1n+p, t, Nt.Ins.run(1n+p, Nt.Ins.fix{o, ex, Sl.Exp.any(), ex, u, [ex], d}, ls, Ss.Here.state(h), fs),
        Sr.run.fix.call(p, o, ex, Sl.Exp.any(), ex, u, [ex], d, ls, Ss.Here.state(h), fs, [w], Nt.Res.more{}, Sn.test.one(h, o, ex, ls, w, False{}, g, q), Own9.exps.one(h, ex, ls, w, g), r), Own9.short.lt(x, p, l))

def fix.zero(+gs: Cl.Funs(), +x: Ss.Fix, -k: Nat, -t: Fl.Step, +o: Nt.Test, +ex: Nt.Exp, +u: Nat, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +fs: List<&2, Nt.Fun>, +w: Nt.Wd,
  +g: {Nt.State.exp(Ss.Here.state(h), ex, ls) == Some{w} : Maybe<&2, Nt.Wd>}, q: {Nt.Test.run(o, w, Nt.Wd.none{}) == Some{False{}} : Maybe<&2, Bool>}) ->
  Ss9.Ends(gs, h, x, Sn.Code.steps(x), k, 0n, t, Nt.Ins.run(0n, Nt.Ins.fix{o, ex, Sl.Exp.any(), ex, u, [ex], d}, ls, Ss.Here.state(h), fs)):
  Sn9.ends.more(gs, h, x, Sn.Code.steps(x), k, 0n, t, Nt.Ins.run(0n, Nt.Ins.fix{o, ex, Sl.Exp.any(), ex, u, [ex], d}, ls, Ss.Here.state(h), fs),
    Sr.res.fix(Nt.State.test(Ss.Here.state(h), o, ex, Sl.Exp.any(), ls), False{}, Nt.State.exp(Ss.Here.state(h), ex, ls), w => Nt.Ins.run(0n, d, Nt.Wds.snoc(ls, w), Ss.Here.state(h), fs), u => Nt.Res.more{},
      Sn.test.one(h, o, ex, ls, w, False{}, g, q)), {==})
