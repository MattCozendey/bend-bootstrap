# leg_run.bend, for the run that notes the frames that it makes (Compiler/Native/proofs/logged.bend). Made by handover/inside/noted.py

import Base
import ../../../../../Compiler/Native/proofs/logged.bend as Lg
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Select/proofs/sim_run.bend as Sr
import ../../../../../Compiler/Native/proofs/leg.bend as Leg
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../../Compiler/Select/proofs/leg_run.bend as Me0
import ../../../../../Compiler/Native/proofs/checked.bend as Ck

def run.let(n: Nat, +e: Nt.Exp, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +w: Nt.Wd, h: {Nt.State.exp(s, e, ls) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  {Lg.run(n, Nt.Ins.let{e, d}, ls, s, fs) == Lg.run(n, d, Nt.Wds.snoc(ls, w), s, fs) : Nt.Res}:
  match n:
    case 0n:
      Sr.res.word(Nt.State.exp(s, e, ls), w, w => Lg.run(0n, d, Nt.Wds.snoc(ls, w), s, fs), h)
    case 1n+(+p):
      Sr.res.word(Nt.State.exp(s, e, ls), w, w => Lg.run(1n+p, d, Nt.Wds.snoc(ls, w), s, fs), h)

def run.if(n: Nat, b: Bool, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +h: Nt.Ins, +m: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>,
  e: {Nt.State.test(s, o, x, y, ls) == Some{b} : Maybe<&2, Bool>}) -> {Lg.run(n, Nt.Ins.if{o, x, y, h, m}, ls, s, fs) == Lg.run(n, Sr.Pick(b, h, m), ls, s, fs) : Nt.Res}:
  match n b:
    case 0n True{}:
      Sr.res.if(Nt.State.test(s, o, x, y, ls), True{}, u => Lg.run(0n, h, ls, s, fs), u => Lg.run(0n, m, ls, s, fs), e)
    case 0n False{}:
      Sr.res.if(Nt.State.test(s, o, x, y, ls), False{}, u => Lg.run(0n, h, ls, s, fs), u => Lg.run(0n, m, ls, s, fs), e)
    case 1n+(+p) True{}:
      Sr.res.if(Nt.State.test(s, o, x, y, ls), True{}, u => Lg.run(1n+p, h, ls, s, fs), u => Lg.run(1n+p, m, ls, s, fs), e)
    case 1n+(+p) False{}:
      Sr.res.if(Nt.State.test(s, o, x, y, ls), False{}, u => Lg.run(1n+p, h, ls, s, fs), u => Lg.run(1n+p, m, ls, s, fs), e)

def run.cell(n: Nat, +t: Nt.Cell, +es: List<&2, Nt.Exp>, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ws: List<&2, Nt.Wd>, +w: Nt.Wd, +k: Nt.State,
  a: {Nt.State.exps(s, es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, b: {Nt.State.cell(s, t, ws) == Nt.Made{w, k} : Nt.Made}) ->
  {Lg.run(n, Nt.Ins.cell{t, es, d}, ls, s, fs) == Lg.Log(t, w, Lg.run(n, d, Nt.Wds.snoc(ls, w), k, fs)) : Nt.Res}:
  match n:
    case 0n:
      Sr.res.cell(Nt.State.exps(s, es, ls), ws, t, s, w, k, +w => s2 => Lg.Log(t, w, Lg.run(0n, d, Nt.Wds.snoc(ls, w), s2, fs)), a, b)
    case 1n+(+p):
      Sr.res.cell(Nt.State.exps(s, es, ls), ws, t, s, w, k, +w => s2 => Lg.Log(t, w, Lg.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), a, b)

def run.ret(n: Nat, +e: Nt.Exp, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +w: Nt.Wd, h: {Nt.State.exp(s, e, ls) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  {Lg.run(n, Nt.Ins.ret{e}, ls, s, fs) == Leg.done(w, s) : Nt.Res}:
  match n:
    case 0n:
      Sr.res.word(Nt.State.exp(s, e, ls), w, w => Leg.done(w, s), h)
    case 1n+_:
      Sr.res.word(Nt.State.exp(s, e, ls), w, w => Leg.done(w, s), h)

def run.call(+p: Nat, +u: Nat, +es: List<&2, Nt.Exp>, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ws: List<&2, Nt.Wd>, +r: Nt.Res,
  a: {Nt.State.exps(s, es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, b: {Gc.Fn.run(p, Nt.Fn.rt{u}, ws, s, fs) == r : Nt.Res}, +uq: {Ck.Among(Lg.Helpers(), u) == True{} : Bool}) ->
  {Lg.run(1n+p, Nt.Ins.call{u, es, d}, ls, s, fs) == Nt.Res.then(r, w => s2 => Lg.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)) : Nt.Res}:
  %b : {Lg.run(1n+p, Nt.Ins.call{u, es, d}, ls, s, fs) == Nt.Res.then(_, w => s2 => Lg.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)) : Nt.Res}
  Equal.trans(Nt.Res, Lg.run(1n+p, Nt.Ins.call{u, es, d}, ls, s, fs), Nt.Res.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), Nv.Wds.length(ws)), b => Nt.Res.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Lg.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))), Nt.Res.then(Gc.Fn.run(p, Nt.Fn.rt{u}, ws, s, fs), w => s2 => Lg.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), Lg.guard.yes(u, Nt.Res.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), Nv.Wds.length(ws)), b => Nt.Res.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Lg.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))), uq), Equal.trans(Nt.Res, Nt.Res.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), Nv.Wds.length(ws)), b => Nt.Res.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Lg.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))),
    Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), Nv.Wds.length(ws)), b => Nt.Res.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Lg.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))),
    Nt.Res.then(Gc.Fn.run(p, Nt.Fn.rt{u}, ws, s, fs), w => s2 => Lg.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)),
    Sr.res.words(Nt.State.exps(s, es, ls), ws, +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), Nv.Wds.length(ws)),
      b => Nt.Res.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Lg.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), a),
    Sr.code.then(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), Nv.Wds.length(ws)), b => Nt.Ins.run(p, b, ws, s, fs), w => s2 => Lg.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))))

def run.fix.has(n: Nat, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +a: Nt.Exp, +u: Nat, +es: List<&2, Nt.Exp>, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +w: Nt.Wd,
  e: {Nt.State.test(s, o, x, y, ls) == Some{True{}} : Maybe<&2, Bool>}, h: {Nt.State.exp(s, a, ls) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  {Lg.run(n, Nt.Ins.fix{o, x, y, a, u, es, d}, ls, s, fs) == Lg.run(n, d, Nt.Wds.snoc(ls, w), s, fs) : Nt.Res}:
  match n:
    case 0n:
      Equal.trans(Nt.Res, Lg.run(0n, Nt.Ins.fix{o, x, y, a, u, es, d}, ls, s, fs), Nt.Res.word(Nt.State.exp(s, a, ls), w => Lg.run(0n, d, Nt.Wds.snoc(ls, w), s, fs)), Lg.run(0n, d, Nt.Wds.snoc(ls, w), s, fs),
        Sr.res.fix(Nt.State.test(s, o, x, y, ls), True{}, Nt.State.exp(s, a, ls), w => Lg.run(0n, d, Nt.Wds.snoc(ls, w), s, fs), u => Nt.Res.more{}, e),
        Sr.res.word(Nt.State.exp(s, a, ls), w, w => Lg.run(0n, d, Nt.Wds.snoc(ls, w), s, fs), h))
    case 1n+(+p):
      Equal.trans(Nt.Res, Lg.run(1n+p, Nt.Ins.fix{o, x, y, a, u, es, d}, ls, s, fs), Nt.Res.word(Nt.State.exp(s, a, ls), w => Lg.run(1n+p, d, Nt.Wds.snoc(ls, w), s, fs)), Lg.run(1n+p, d, Nt.Wds.snoc(ls, w), s, fs),
        Sr.res.fix(Nt.State.test(s, o, x, y, ls), True{}, Nt.State.exp(s, a, ls), w => Lg.run(1n+p, d, Nt.Wds.snoc(ls, w), s, fs),
          v => Lg.Guard(u, Nt.Res.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), Nv.Wds.length(ws)), b => Leg.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Lg.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))))), e),
        Sr.res.word(Nt.State.exp(s, a, ls), w, w => Lg.run(1n+p, d, Nt.Wds.snoc(ls, w), s, fs), h))

def run.fix.call(+p: Nat, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +a: Nt.Exp, +u: Nat, +es: List<&2, Nt.Exp>, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ws: List<&2, Nt.Wd>, +r: Nt.Res,
  e: {Nt.State.test(s, o, x, y, ls) == Some{False{}} : Maybe<&2, Bool>}, h: {Nt.State.exps(s, es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, b: {Gc.Fn.run(p, Nt.Fn.rt{u}, ws, s, fs) == r : Nt.Res}, +uq: {Ck.Among(Lg.Helpers(), u) == True{} : Bool}) ->
  {Lg.run(1n+p, Nt.Ins.fix{o, x, y, a, u, es, d}, ls, s, fs) == Leg.need(r, w => s2 => Lg.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)) : Nt.Res}:
  %b : {Lg.run(1n+p, Nt.Ins.fix{o, x, y, a, u, es, d}, ls, s, fs) == Leg.need(_, w => s2 => Lg.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)) : Nt.Res}
  Equal.trans(Nt.Res, Lg.run(1n+p, Nt.Ins.fix{o, x, y, a, u, es, d}, ls, s, fs),
    Lg.Guard(u, Nt.Res.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), Nv.Wds.length(ws)), b => Leg.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Lg.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))))),
    Leg.need(Gc.Fn.run(p, Nt.Fn.rt{u}, ws, s, fs), w => s2 => Lg.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)),
    Sr.res.fix(Nt.State.test(s, o, x, y, ls), False{}, Nt.State.exp(s, a, ls), w => Lg.run(1n+p, d, Nt.Wds.snoc(ls, w), s, fs),
      v => Lg.Guard(u, Nt.Res.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), Nv.Wds.length(ws)), b => Leg.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Lg.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))))), e),
    Equal.trans(Nt.Res, Lg.Guard(u, Nt.Res.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), Nv.Wds.length(ws)), b => Leg.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Lg.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))))), Nt.Res.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), Nv.Wds.length(ws)), b => Leg.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Lg.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))), Leg.need(Gc.Fn.run(p, Nt.Fn.rt{u}, ws, s, fs), w => s2 => Lg.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), Lg.guard.yes(u, Nt.Res.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), Nv.Wds.length(ws)), b => Leg.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Lg.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))), uq), Equal.trans(Nt.Res, Nt.Res.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), Nv.Wds.length(ws)), b => Leg.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Lg.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))),
      Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), Nv.Wds.length(ws)), b => Leg.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Lg.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))),
      Leg.need(Gc.Fn.run(p, Nt.Fn.rt{u}, ws, s, fs), w => s2 => Lg.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)),
      Sr.res.words(Nt.State.exps(s, es, ls), ws, +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), Nv.Wds.length(ws)), b => Leg.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Lg.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), h),
      Me0.code.need(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), Nv.Wds.length(ws)), b => Nt.Ins.run(p, b, ws, s, fs), w => s2 => Lg.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))))

def run.jump(+p: Nat, +f: Nt.Fn, +es: List<&2, Nt.Exp>, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ws: List<&2, Nt.Wd>, a: {Nt.State.exps(s, es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}) ->
  {Lg.run(1n+p, Nt.Ins.jump{f, es}, ls, s, fs) == Leg.jump(p, f, ws, s) : Nt.Res}:
  Sr.res.words(Nt.State.exps(s, es, ls), ws, +ws => Leg.jump(p, f, ws, s), a)

def run.goto(+p: Nat, +i: Nt.Exp, +es: List<&2, Nt.Exp>, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ws: List<&2, Nt.Wd>, +w: Nt.Wd,
  a: {Nt.State.exps(s, es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, b: {Nt.State.exp(s, i, ls) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  {Lg.run(1n+p, Nt.Ins.goto{i, es}, ls, s, fs) == Leg.goto(p, w, ws, s) : Nt.Res}:
  Equal.trans(Nt.Res, Lg.run(1n+p, Nt.Ins.goto{i, es}, ls, s, fs),
    Nt.Res.word(Nt.State.exp(s, i, ls), x => Leg.goto(p, x, ws, s)), Leg.goto(p, w, ws, s),
    Sr.res.words(Nt.State.exps(s, es, ls), ws, +ws => Nt.Res.word(Nt.State.exp(s, i, ls), x => Leg.goto(p, x, ws, s)), a),
    Sr.res.word(Nt.State.exp(s, i, ls), w, x => Leg.goto(p, x, ws, s), b))
