# leg_run.bend, for runs that touch only words from a place on (Compiler/Runtime/proofs/wide_seen.bend). Made by handover/inside/seen_col.py

import Base
import ../../../../../Compiler/Runtime/proofs/wide_seen.bend as Gv9
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Select/proofs/sim_run.bend as Sr
import ./plain_gc_spec.bend as Gc0
import ../../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../../Compiler/Native/proofs/leg.bend as Leg

def run.if(+own9: Gv9.Wide, n: Nat, b: Bool, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +h: Nt.Ins, +m: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>,
  e: {Gv9.State.test(own9, s, o, x, y, ls) == Some{b} : Maybe<&2, Bool>}) -> {Gv9.Leg.run(own9, n, Nt.Ins.if{o, x, y, h, m}, ls, s, fs) == Gv9.Leg.run(own9, n, Sr.Pick(b, h, m), ls, s, fs) : Nt.Res}:
  match n b:
    case 0n True{}:
      Sr.res.if(Gv9.State.test(own9, s, o, x, y, ls), True{}, u => Gv9.Leg.run(own9, 0n, h, ls, s, fs), u => Gv9.Leg.run(own9, 0n, m, ls, s, fs), e)
    case 0n False{}:
      Sr.res.if(Gv9.State.test(own9, s, o, x, y, ls), False{}, u => Gv9.Leg.run(own9, 0n, h, ls, s, fs), u => Gv9.Leg.run(own9, 0n, m, ls, s, fs), e)
    case 1n+(+p) True{}:
      Sr.res.if(Gv9.State.test(own9, s, o, x, y, ls), True{}, u => Gv9.Leg.run(own9, 1n+p, h, ls, s, fs), u => Gv9.Leg.run(own9, 1n+p, m, ls, s, fs), e)
    case 1n+(+p) False{}:
      Sr.res.if(Gv9.State.test(own9, s, o, x, y, ls), False{}, u => Gv9.Leg.run(own9, 1n+p, h, ls, s, fs), u => Gv9.Leg.run(own9, 1n+p, m, ls, s, fs), e)

def run.call(+own9: Gv9.Wide, +p: Nat, +u: Nat, +es: List<&2, Nt.Exp>, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ws: List<&2, Nt.Wd>, +r: Nt.Res,
  a: {Gv9.State.exps(own9, s, es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, b: {Gc0.Fn.run(own9, p, Nt.Fn.rt{u}, ws, s, fs) == r : Nt.Res}) ->
  {Gv9.Leg.run(own9, 1n+p, Nt.Ins.call{u, es, d}, ls, s, fs) == Nt.Res.then(r, w => s2 => Gv9.Leg.run(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)) : Nt.Res}:
  %b : {Gv9.Leg.run(own9, 1n+p, Nt.Ins.call{u, es, d}, ls, s, fs) == Nt.Res.then(_, w => s2 => Gv9.Leg.run(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)) : Nt.Res}
  Equal.trans(Nt.Res, Gv9.Leg.run(own9, 1n+p, Nt.Ins.call{u, es, d}, ls, s, fs),
    Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), Nv.Wds.length(ws)), +b => Nt.Res.then(Gv9.Go(own9, p, Nt.Fn.rt{u}, b, ws, s, fs), w => s2 => Gv9.Leg.run(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))),
    Nt.Res.then(Gc0.Fn.run(own9, p, Nt.Fn.rt{u}, ws, s, fs), w => s2 => Gv9.Leg.run(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)),
    Sr.res.words(Gv9.State.exps(own9, s, es, ls), ws, +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), Nv.Wds.length(ws)),
      +b => Nt.Res.then(Gv9.Go(own9, p, Nt.Fn.rt{u}, b, ws, s, fs), w => s2 => Gv9.Leg.run(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), a),
    Sr.code.then(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), Nv.Wds.length(ws)), +b => Gv9.Go(own9, p, Nt.Fn.rt{u}, b, ws, s, fs), w => s2 => Gv9.Leg.run(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))

def run.goto(+own9: Gv9.Wide, +p: Nat, +i: Nt.Exp, +es: List<&2, Nt.Exp>, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ws: List<&2, Nt.Wd>, +w: Nt.Wd,
  a: {Gv9.State.exps(own9, s, es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, b: {Gv9.State.exp(own9, s, i, ls) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  {Gv9.Leg.run(own9, 1n+p, Nt.Ins.goto{i, es}, ls, s, fs) == Leg.goto(p, w, ws, s) : Nt.Res}:
  Equal.trans(Nt.Res, Gv9.Leg.run(own9, 1n+p, Nt.Ins.goto{i, es}, ls, s, fs),
    Nt.Res.word(Gv9.State.exp(own9, s, i, ls), x => Leg.goto(p, x, ws, s)), Leg.goto(p, w, ws, s),
    Sr.res.words(Gv9.State.exps(own9, s, es, ls), ws, +ws => Nt.Res.word(Gv9.State.exp(own9, s, i, ls), x => Leg.goto(p, x, ws, s)), a),
    Sr.res.word(Gv9.State.exp(own9, s, i, ls), w, x => Leg.goto(p, x, ws, s), b))
