# sim_run.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen.py

import Base
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9
import ../../../../../Compiler/Select/proofs/sim_run.bend as Me0
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ./plain_gc_spec.bend as Gc0
import ../../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../../Compiler/Native/proofs/checked.bend as Ck

def run.let(+own9: Ow.Own, n: Nat, +e: Nt.Exp, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +w: Nt.Wd, h: {Gv9.State.exp(own9, s, e, ls) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  {Gv9.Ins.run(own9, n, Nt.Ins.let{e, d}, ls, s, fs) == Gv9.Ins.run(own9, n, d, Nt.Wds.snoc(ls, w), s, fs) : Nt.Res}:
  match n:
    case 0n:
      Me0.res.word(Gv9.State.exp(own9, s, e, ls), w, w => Gv9.Ins.run(own9, 0n, d, Nt.Wds.snoc(ls, w), s, fs), h)
    case 1n+(+p):
      Me0.res.word(Gv9.State.exp(own9, s, e, ls), w, w => Gv9.Ins.run(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs), h)

def run.if(+own9: Ow.Own, n: Nat, b: Bool, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +h: Nt.Ins, +m: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>,
  e: {Gv9.State.test(own9, s, o, x, y, ls) == Some{b} : Maybe<&2, Bool>}) -> {Gv9.Ins.run(own9, n, Nt.Ins.if{o, x, y, h, m}, ls, s, fs) == Gv9.Ins.run(own9, n, Me0.Pick(b, h, m), ls, s, fs) : Nt.Res}:
  match n b:
    case 0n True{}:
      Me0.res.if(Gv9.State.test(own9, s, o, x, y, ls), True{}, u => Gv9.Ins.run(own9, 0n, h, ls, s, fs), u => Gv9.Ins.run(own9, 0n, m, ls, s, fs), e)
    case 0n False{}:
      Me0.res.if(Gv9.State.test(own9, s, o, x, y, ls), False{}, u => Gv9.Ins.run(own9, 0n, h, ls, s, fs), u => Gv9.Ins.run(own9, 0n, m, ls, s, fs), e)
    case 1n+(+p) True{}:
      Me0.res.if(Gv9.State.test(own9, s, o, x, y, ls), True{}, u => Gv9.Ins.run(own9, 1n+p, h, ls, s, fs), u => Gv9.Ins.run(own9, 1n+p, m, ls, s, fs), e)
    case 1n+(+p) False{}:
      Me0.res.if(Gv9.State.test(own9, s, o, x, y, ls), False{}, u => Gv9.Ins.run(own9, 1n+p, h, ls, s, fs), u => Gv9.Ins.run(own9, 1n+p, m, ls, s, fs), e)

def res.cell(+own9: Ow.Own, -ws: Maybe<&2, List<&2, Nt.Wd>>, -xs: List<&2, Nt.Wd>, -t: Nt.Cell, -s: Nt.State, -w: Nt.Wd, -k: Nt.State, -f: Nt.Wd -> Nt.State -> Nt.Res,
  a: {ws == Some{xs} : Maybe<&2, List<&2, Nt.Wd>>}, b: {Gv9.State.cell(own9, s, t, xs) == Nt.Made{w, k} : Nt.Made}) ->
  {Nt.Res.words(ws, ys => Nt.Res.made(Gv9.State.cell(own9, s, t, ys), f)) == f(w, k) : Nt.Res}:
  %Equal.sym(Maybe<&2, List<&2, Nt.Wd>>, ws, Some{xs}, a) : {Nt.Res.words(_, ys => Nt.Res.made(Gv9.State.cell(own9, s, t, ys), f)) == f(w, k) : Nt.Res}
  %Equal.sym(Nt.Made, Gv9.State.cell(own9, s, t, xs), Nt.Made{w, k}, b) : {Nt.Res.made(_, f) == f(w, k) : Nt.Res}
  {==}

def run.cell(+own9: Ow.Own, n: Nat, +t: Nt.Cell, +es: List<&2, Nt.Exp>, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ws: List<&2, Nt.Wd>, +w: Nt.Wd, +k: Nt.State,
  a: {Gv9.State.exps(own9, s, es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, b: {Gv9.State.cell(own9, s, t, ws) == Nt.Made{w, k} : Nt.Made}) ->
  {Gv9.Ins.run(own9, n, Nt.Ins.cell{t, es, d}, ls, s, fs) == Gv9.Ins.run(own9, n, d, Nt.Wds.snoc(ls, w), k, fs) : Nt.Res}:
  match n:
    case 0n:
      res.cell(own9, Gv9.State.exps(own9, s, es, ls), ws, t, s, w, k, w => s2 => Gv9.Ins.run(own9, 0n, d, Nt.Wds.snoc(ls, w), s2, fs), a, b)
    case 1n+(+p):
      res.cell(own9, Gv9.State.exps(own9, s, es, ls), ws, t, s, w, k, w => s2 => Gv9.Ins.run(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), a, b)

def run.ret(+own9: Ow.Own, n: Nat, +e: Nt.Exp, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +w: Nt.Wd, h: {Gv9.State.exp(own9, s, e, ls) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  {Gv9.Ins.run(own9, n, Nt.Ins.ret{e}, ls, s, fs) == Nt.Res.ret{w, s} : Nt.Res}:
  match n:
    case 0n:
      Me0.res.word(Gv9.State.exp(own9, s, e, ls), w, w => Nt.Res.ret{w, s}, h)
    case 1n+_:
      Me0.res.word(Gv9.State.exp(own9, s, e, ls), w, w => Nt.Res.ret{w, s}, h)

def run.call(+own9: Ow.Own, +p: Nat, +u: Nat, +es: List<&2, Nt.Exp>, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ws: List<&2, Nt.Wd>, +r: Nt.Res,
  a: {Gv9.State.exps(own9, s, es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, b: {Gc0.Fn.run(own9, p, Nt.Fn.rt{u}, ws, s, fs) == r : Nt.Res}) ->
  {Gv9.Ins.run(own9, 1n+p, Nt.Ins.call{u, es, d}, ls, s, fs) == Nt.Res.then(r, w => s2 => Gv9.Ins.run(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)) : Nt.Res}:
  %b : {Gv9.Ins.run(own9, 1n+p, Nt.Ins.call{u, es, d}, ls, s, fs) == Nt.Res.then(_, w => s2 => Gv9.Ins.run(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)) : Nt.Res}
  Equal.trans(Nt.Res, Gv9.Ins.run(own9, 1n+p, Nt.Ins.call{u, es, d}, ls, s, fs),
    Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), Nv.Wds.length(ws)), +b => Nt.Res.then(Gv9.Go(own9, p, Nt.Fn.rt{u}, b, ws, s, fs), w => s2 => Gv9.Ins.run(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))),
    Nt.Res.then(Gc0.Fn.run(own9, p, Nt.Fn.rt{u}, ws, s, fs), w => s2 => Gv9.Ins.run(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)),
    Me0.res.words(Gv9.State.exps(own9, s, es, ls), ws, +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), Nv.Wds.length(ws)),
      +b => Nt.Res.then(Gv9.Go(own9, p, Nt.Fn.rt{u}, b, ws, s, fs), w => s2 => Gv9.Ins.run(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), a),
    Me0.code.then(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), Nv.Wds.length(ws)), +b => Gv9.Go(own9, p, Nt.Fn.rt{u}, b, ws, s, fs), w => s2 => Gv9.Ins.run(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))

def run.fix.has(+own9: Ow.Own, n: Nat, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +a: Nt.Exp, +u: Nat, +es: List<&2, Nt.Exp>, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +w: Nt.Wd,
  e: {Gv9.State.test(own9, s, o, x, y, ls) == Some{True{}} : Maybe<&2, Bool>}, h: {Gv9.State.exp(own9, s, a, ls) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  {Gv9.Ins.run(own9, n, Nt.Ins.fix{o, x, y, a, u, es, d}, ls, s, fs) == Gv9.Ins.run(own9, n, d, Nt.Wds.snoc(ls, w), s, fs) : Nt.Res}:
  match n:
    case 0n:
      Equal.trans(Nt.Res, Gv9.Ins.run(own9, 0n, Nt.Ins.fix{o, x, y, a, u, es, d}, ls, s, fs), Nt.Res.word(Gv9.State.exp(own9, s, a, ls), w => Gv9.Ins.run(own9, 0n, d, Nt.Wds.snoc(ls, w), s, fs)), Gv9.Ins.run(own9, 0n, d, Nt.Wds.snoc(ls, w), s, fs),
        Me0.res.fix(Gv9.State.test(own9, s, o, x, y, ls), True{}, Gv9.State.exp(own9, s, a, ls), w => Gv9.Ins.run(own9, 0n, d, Nt.Wds.snoc(ls, w), s, fs), u => Nt.Res.more{}, e),
        Me0.res.word(Gv9.State.exp(own9, s, a, ls), w, w => Gv9.Ins.run(own9, 0n, d, Nt.Wds.snoc(ls, w), s, fs), h))
    case 1n+(+p):
      Equal.trans(Nt.Res, Gv9.Ins.run(own9, 1n+p, Nt.Ins.fix{o, x, y, a, u, es, d}, ls, s, fs), Nt.Res.word(Gv9.State.exp(own9, s, a, ls), w => Gv9.Ins.run(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs)), Gv9.Ins.run(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs),
        Me0.res.fix(Gv9.State.test(own9, s, o, x, y, ls), True{}, Gv9.State.exp(own9, s, a, ls), w => Gv9.Ins.run(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs),
          v => Nt.Res.words(Gv9.State.exps(own9, s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(Gv9.rule(own9), fs, Nt.Fn.rt{u}), Nv.Wds.length(ws)), b => Nt.Res.need(Gv9.Ins.run(own9, p, b, ws, s, fs), w => s2 => Gv9.Ins.run(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))), e),
        Me0.res.word(Gv9.State.exp(own9, s, a, ls), w, w => Gv9.Ins.run(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs), h))

def run.fix.call(+own9: Ow.Own, +p: Nat, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +a: Nt.Exp, +u: Nat, +es: List<&2, Nt.Exp>, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ws: List<&2, Nt.Wd>, +r: Nt.Res,
  e: {Gv9.State.test(own9, s, o, x, y, ls) == Some{False{}} : Maybe<&2, Bool>}, h: {Gv9.State.exps(own9, s, es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, b: {Gc0.Fn.at(own9, p, Nt.Fn.rt{u}, ws, s, fs) == r : Nt.Res}) ->
  {Gv9.Ins.run(own9, 1n+p, Nt.Ins.fix{o, x, y, a, u, es, d}, ls, s, fs) == Nt.Res.need(r, w => s2 => Gv9.Ins.run(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)) : Nt.Res}:
  %Gc0.at.to(own9, p, Nt.Fn.rt{u}, ws, s, fs, r, b) : {Gv9.Ins.run(own9, 1n+p, Nt.Ins.fix{o, x, y, a, u, es, d}, ls, s, fs) == Nt.Res.need(_, w => s2 => Gv9.Ins.run(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)) : Nt.Res}
  Equal.trans(Nt.Res, Gv9.Ins.run(own9, 1n+p, Nt.Ins.fix{o, x, y, a, u, es, d}, ls, s, fs),
    Nt.Res.words(Gv9.State.exps(own9, s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(Gv9.rule(own9), fs, Nt.Fn.rt{u}), Nv.Wds.length(ws)), b => Nt.Res.need(Gv9.Ins.run(own9, p, b, ws, s, fs), w => s2 => Gv9.Ins.run(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))),
    Nt.Res.need(Gc0.Fn.plain(own9, p, Nt.Fn.rt{u}, ws, s, fs), w => s2 => Gv9.Ins.run(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)),
    Me0.res.fix(Gv9.State.test(own9, s, o, x, y, ls), False{}, Gv9.State.exp(own9, s, a, ls), w => Gv9.Ins.run(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s, fs),
      v => Nt.Res.words(Gv9.State.exps(own9, s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(Gv9.rule(own9), fs, Nt.Fn.rt{u}), Nv.Wds.length(ws)), b => Nt.Res.need(Gv9.Ins.run(own9, p, b, ws, s, fs), w => s2 => Gv9.Ins.run(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))), e),
    Equal.trans(Nt.Res, Nt.Res.words(Gv9.State.exps(own9, s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(Gv9.rule(own9), fs, Nt.Fn.rt{u}), Nv.Wds.length(ws)), b => Nt.Res.need(Gv9.Ins.run(own9, p, b, ws, s, fs), w => s2 => Gv9.Ins.run(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))),
      Nt.Res.code(Nt.Fun.code(Ck.Plain.find(Gv9.rule(own9), fs, Nt.Fn.rt{u}), Nv.Wds.length(ws)), b => Nt.Res.need(Gv9.Ins.run(own9, p, b, ws, s, fs), w => s2 => Gv9.Ins.run(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))),
      Nt.Res.need(Gc0.Fn.plain(own9, p, Nt.Fn.rt{u}, ws, s, fs), w => s2 => Gv9.Ins.run(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)),
      Me0.res.words(Gv9.State.exps(own9, s, es, ls), ws, +ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(Gv9.rule(own9), fs, Nt.Fn.rt{u}), Nv.Wds.length(ws)), b => Nt.Res.need(Gv9.Ins.run(own9, p, b, ws, s, fs), w => s2 => Gv9.Ins.run(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), h),
      Me0.code.need(Nt.Fun.code(Ck.Plain.find(Gv9.rule(own9), fs, Nt.Fn.rt{u}), Nv.Wds.length(ws)), b => Gv9.Ins.run(own9, p, b, ws, s, fs), w => s2 => Gv9.Ins.run(own9, 1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))))

def run.jump(+own9: Ow.Own, +p: Nat, +f: Nt.Fn, +es: List<&2, Nt.Exp>, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ws: List<&2, Nt.Wd>, a: {Gv9.State.exps(own9, s, es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}) ->
  {Gv9.Ins.run(own9, 1n+p, Nt.Ins.jump{f, es}, ls, s, fs) == Gc0.Fn.at(own9, p, f, ws, s, fs) : Nt.Res}:
  Equal.trans(Nt.Res, Gv9.Ins.run(own9, 1n+p, Nt.Ins.jump{f, es}, ls, s, fs), Gc0.Fn.plain(own9, p, f, ws, s, fs), Gc0.Fn.at(own9, p, f, ws, s, fs), Me0.res.words(Gv9.State.exps(own9, s, es, ls), ws, +ws => Nt.Res.code(Nt.Fun.code(Ck.Plain.find(Gv9.rule(own9), fs, f), Nv.Wds.length(ws)), b => Gv9.Ins.run(own9, p, b, ws, s, fs)), a), Gc0.at.is(own9, p, f, ws, s, fs))
