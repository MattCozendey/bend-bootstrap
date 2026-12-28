# selection: one instruction of a run
# ===================================
#
# What the run of a code is after its first instruction, for any number of steps n.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Runtime/proofs/gc_spec.bend as Gc

# Instructions with no call
# -------------------------

def res.word(-w: Maybe<&2, Nt.Wd>, -v: Nt.Wd, -f: Nt.Wd -> Nt.Res, e: {w == Some{v} : Maybe<&2, Nt.Wd>}) -> {Nt.Res.word(w, f) == f(v) : Nt.Res}:
  %Equal.sym(Maybe<&2, Nt.Wd>, w, Some{v}, e) : {Nt.Res.word(_, f) == f(v) : Nt.Res}
  {==}

def res.words(-w: Maybe<&2, List<&2, Nt.Wd>>, -v: List<&2, Nt.Wd>, -f: List<&2, Nt.Wd> -> Nt.Res, e: {w == Some{v} : Maybe<&2, List<&2, Nt.Wd>>}) -> {Nt.Res.words(w, f) == f(v) : Nt.Res}:
  %Equal.sym(Maybe<&2, List<&2, Nt.Wd>>, w, Some{v}, e) : {Nt.Res.words(_, f) == f(v) : Nt.Res}
  {==}

def run.let(n: Nat, +e: Nt.Exp, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +w: Nt.Wd, h: {Nt.State.exp(s, e, ls) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  {Nt.Ins.run(n, Nt.Ins.let{e, d}, ls, s, fs) == Nt.Ins.run(n, d, Nt.Wds.snoc(ls, w), s, fs) : Nt.Res}:
  match n:
    case 0n:
      res.word(Nt.State.exp(s, e, ls), w, w => Nt.Ins.run(0n, d, Nt.Wds.snoc(ls, w), s, fs), h)
    case 1n+(+p):
      res.word(Nt.State.exp(s, e, ls), w, w => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s, fs), h)

def res.if(-w: Maybe<&2, Bool>, b: Bool, -f: Unit -> Nt.Res, -g: Unit -> Nt.Res, e: {w == Some{b} : Maybe<&2, Bool>}) -> {Nt.Res.if(w, f, g) == Bool.pick(Nt.Res, b, f(Unit{}), g(Unit{})) : Nt.Res}:
  match b:
    case True{}:
      %Equal.sym(Maybe<&2, Bool>, w, Some{True{}}, e) : {Nt.Res.if(_, f, g) == f(Unit{}) : Nt.Res}
      {==}
    case False{}:
      %Equal.sym(Maybe<&2, Bool>, w, Some{False{}}, e) : {Nt.Res.if(_, f, g) == g(Unit{}) : Nt.Res}
      {==}

# the branch that a test takes
def Pick(b: Bool, h: Nt.Ins, m: Nt.Ins) -> Nt.Ins:
  match b:
    case True{}:
      h
    case False{}:
      m

def run.if(n: Nat, b: Bool, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +h: Nt.Ins, +m: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>,
  e: {Nt.State.test(s, o, x, y, ls) == Some{b} : Maybe<&2, Bool>}) -> {Nt.Ins.run(n, Nt.Ins.if{o, x, y, h, m}, ls, s, fs) == Nt.Ins.run(n, Pick(b, h, m), ls, s, fs) : Nt.Res}:
  match n b:
    case 0n True{}:
      res.if(Nt.State.test(s, o, x, y, ls), True{}, u => Nt.Ins.run(0n, h, ls, s, fs), u => Nt.Ins.run(0n, m, ls, s, fs), e)
    case 0n False{}:
      res.if(Nt.State.test(s, o, x, y, ls), False{}, u => Nt.Ins.run(0n, h, ls, s, fs), u => Nt.Ins.run(0n, m, ls, s, fs), e)
    case 1n+(+p) True{}:
      res.if(Nt.State.test(s, o, x, y, ls), True{}, u => Nt.Ins.run(1n+p, h, ls, s, fs), u => Nt.Ins.run(1n+p, m, ls, s, fs), e)
    case 1n+(+p) False{}:
      res.if(Nt.State.test(s, o, x, y, ls), False{}, u => Nt.Ins.run(1n+p, h, ls, s, fs), u => Nt.Ins.run(1n+p, m, ls, s, fs), e)

def res.cell(-ws: Maybe<&2, List<&2, Nt.Wd>>, -xs: List<&2, Nt.Wd>, -t: Nt.Cell, -s: Nt.State, -w: Nt.Wd, -k: Nt.State, -f: Nt.Wd -> Nt.State -> Nt.Res,
  a: {ws == Some{xs} : Maybe<&2, List<&2, Nt.Wd>>}, b: {Nt.State.cell(s, t, xs) == Nt.Made{w, k} : Nt.Made}) ->
  {Nt.Res.words(ws, ys => Nt.Res.made(Nt.State.cell(s, t, ys), f)) == f(w, k) : Nt.Res}:
  %Equal.sym(Maybe<&2, List<&2, Nt.Wd>>, ws, Some{xs}, a) : {Nt.Res.words(_, ys => Nt.Res.made(Nt.State.cell(s, t, ys), f)) == f(w, k) : Nt.Res}
  %Equal.sym(Nt.Made, Nt.State.cell(s, t, xs), Nt.Made{w, k}, b) : {Nt.Res.made(_, f) == f(w, k) : Nt.Res}
  {==}

def run.cell(n: Nat, +t: Nt.Cell, +es: List<&2, Nt.Exp>, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ws: List<&2, Nt.Wd>, +w: Nt.Wd, +k: Nt.State,
  a: {Nt.State.exps(s, es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, b: {Nt.State.cell(s, t, ws) == Nt.Made{w, k} : Nt.Made}) ->
  {Nt.Ins.run(n, Nt.Ins.cell{t, es, d}, ls, s, fs) == Nt.Ins.run(n, d, Nt.Wds.snoc(ls, w), k, fs) : Nt.Res}:
  match n:
    case 0n:
      res.cell(Nt.State.exps(s, es, ls), ws, t, s, w, k, w => s2 => Nt.Ins.run(0n, d, Nt.Wds.snoc(ls, w), s2, fs), a, b)
    case 1n+(+p):
      res.cell(Nt.State.exps(s, es, ls), ws, t, s, w, k, w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), a, b)

def run.ret(n: Nat, +e: Nt.Exp, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +w: Nt.Wd, h: {Nt.State.exp(s, e, ls) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  {Nt.Ins.run(n, Nt.Ins.ret{e}, ls, s, fs) == Nt.Res.ret{w, s} : Nt.Res}:
  match n:
    case 0n:
      res.word(Nt.State.exp(s, e, ls), w, w => Nt.Res.ret{w, s}, h)
    case 1n+_:
      res.word(Nt.State.exp(s, e, ls), w, w => Nt.Res.ret{w, s}, h)

# Calls that come back
# --------------------

def is_ret(r: Nt.Res) -> Bool:
  match r:
    case Nt.Res.ret{_, _}:
      True{}
    case _:
      False{}

def code.then(m: Maybe<&2, Nt.Ins>, -g: Nt.Ins -> Nt.Res, -f: Nt.Wd -> Nt.State -> Nt.Res) -> {Nt.Res.code(m, b => Nt.Res.then(g(b), f)) == Nt.Res.then(Nt.Res.code(m, g), f) : Nt.Res}:
  match m:
    case Some{_}:
      {==}
    case None{}:
      {==}

def code.need(m: Maybe<&2, Nt.Ins>, -g: Nt.Ins -> Nt.Res, -f: Nt.Wd -> Nt.State -> Nt.Res) -> {Nt.Res.code(m, b => Nt.Res.need(g(b), f)) == Nt.Res.need(Nt.Res.code(m, g), f) : Nt.Res}:
  match m:
    case Some{_}:
      {==}
    case None{}:
      {==}

# a call, by what its function gives
def run.call(+p: Nat, +u: Nat, +es: List<&2, Nt.Exp>, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ws: List<&2, Nt.Wd>, +r: Nt.Res,
  a: {Nt.State.exps(s, es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, b: {Gc.Fn.run(p, Nt.Fn.rt{u}, ws, s, fs) == r : Nt.Res}) ->
  {Nt.Ins.run(1n+p, Nt.Ins.call{u, es, d}, ls, s, fs) == Nt.Res.then(r, w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)) : Nt.Res}:
  %b : {Nt.Ins.run(1n+p, Nt.Ins.call{u, es, d}, ls, s, fs) == Nt.Res.then(_, w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)) : Nt.Res}
  Equal.trans(Nt.Res, Nt.Ins.run(1n+p, Nt.Ins.call{u, es, d}, ls, s, fs),
    Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))),
    Nt.Res.then(Gc.Fn.run(p, Nt.Fn.rt{u}, ws, s, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)),
    res.words(Nt.State.exps(s, es, ls), ws, +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)),
      b => Nt.Res.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), a),
    code.then(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Nt.Ins.run(p, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))

def res.fix(-w: Maybe<&2, Bool>, b: Bool, -a: Maybe<&2, Nt.Wd>, -f: Nt.Wd -> Nt.Res, -g: Unit -> Nt.Res, e: {w == Some{b} : Maybe<&2, Bool>}) ->
  {Nt.Res.fix(w, a, f, g) == Bool.pick(Nt.Res, b, Nt.Res.word(a, f), g(Unit{})) : Nt.Res}:
  match b:
    case True{}:
      %Equal.sym(Maybe<&2, Bool>, w, Some{True{}}, e) : {Nt.Res.fix(_, a, f, g) == Nt.Res.word(a, f) : Nt.Res}
      {==}
    case False{}:
      %Equal.sym(Maybe<&2, Bool>, w, Some{False{}}, e) : {Nt.Res.fix(_, a, f, g) == g(Unit{}) : Nt.Res}
      {==}

# a word that needs no call
def run.fix.has(n: Nat, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +a: Nt.Exp, +u: Nat, +es: List<&2, Nt.Exp>, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +w: Nt.Wd,
  e: {Nt.State.test(s, o, x, y, ls) == Some{True{}} : Maybe<&2, Bool>}, h: {Nt.State.exp(s, a, ls) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  {Nt.Ins.run(n, Nt.Ins.fix{o, x, y, a, u, es, d}, ls, s, fs) == Nt.Ins.run(n, d, Nt.Wds.snoc(ls, w), s, fs) : Nt.Res}:
  match n:
    case 0n:
      Equal.trans(Nt.Res, Nt.Ins.run(0n, Nt.Ins.fix{o, x, y, a, u, es, d}, ls, s, fs), Nt.Res.word(Nt.State.exp(s, a, ls), w => Nt.Ins.run(0n, d, Nt.Wds.snoc(ls, w), s, fs)), Nt.Ins.run(0n, d, Nt.Wds.snoc(ls, w), s, fs),
        res.fix(Nt.State.test(s, o, x, y, ls), True{}, Nt.State.exp(s, a, ls), w => Nt.Ins.run(0n, d, Nt.Wds.snoc(ls, w), s, fs), u => Nt.Res.more{}, e),
        res.word(Nt.State.exp(s, a, ls), w, w => Nt.Ins.run(0n, d, Nt.Wds.snoc(ls, w), s, fs), h))
    case 1n+(+p):
      Equal.trans(Nt.Res, Nt.Ins.run(1n+p, Nt.Ins.fix{o, x, y, a, u, es, d}, ls, s, fs), Nt.Res.word(Nt.State.exp(s, a, ls), w => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s, fs)), Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s, fs),
        res.fix(Nt.State.test(s, o, x, y, ls), True{}, Nt.State.exp(s, a, ls), w => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s, fs),
          v => Nt.Res.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))), e),
        res.word(Nt.State.exp(s, a, ls), w, w => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s, fs), h))

# one that does, by what the function gives
def run.fix.call(+p: Nat, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +a: Nt.Exp, +u: Nat, +es: List<&2, Nt.Exp>, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ws: List<&2, Nt.Wd>, +r: Nt.Res,
  e: {Nt.State.test(s, o, x, y, ls) == Some{False{}} : Maybe<&2, Bool>}, h: {Nt.State.exps(s, es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, b: {Gc.Fn.run(p, Nt.Fn.rt{u}, ws, s, fs) == r : Nt.Res}) ->
  {Nt.Ins.run(1n+p, Nt.Ins.fix{o, x, y, a, u, es, d}, ls, s, fs) == Nt.Res.need(r, w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)) : Nt.Res}:
  %b : {Nt.Ins.run(1n+p, Nt.Ins.fix{o, x, y, a, u, es, d}, ls, s, fs) == Nt.Res.need(_, w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)) : Nt.Res}
  Equal.trans(Nt.Res, Nt.Ins.run(1n+p, Nt.Ins.fix{o, x, y, a, u, es, d}, ls, s, fs),
    Nt.Res.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))),
    Nt.Res.need(Gc.Fn.run(p, Nt.Fn.rt{u}, ws, s, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)),
    res.fix(Nt.State.test(s, o, x, y, ls), False{}, Nt.State.exp(s, a, ls), w => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s, fs),
      v => Nt.Res.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))), e),
    Equal.trans(Nt.Res, Nt.Res.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))),
      Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))),
      Nt.Res.need(Gc.Fn.run(p, Nt.Fn.rt{u}, ws, s, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)),
      res.words(Nt.State.exps(s, es, ls), ws, +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), h),
      code.need(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{u}), List.length(&2, Nt.Wd, ws)), b => Nt.Ins.run(p, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))))

# a word that is not none goes on
def need.some(-w: Nt.Wd, -s: Nt.State, -f: Nt.Wd -> Nt.State -> Nt.Res, e: {Nt.Test.run(Nt.Test.none{}, w, w) == Some{False{}} : Maybe<&2, Bool>}) -> {Nt.Res.need(Nt.Res.ret{w, s}, f) == f(w, s) : Nt.Res}:
  %Equal.sym(Maybe<&2, Bool>, Nt.Test.run(Nt.Test.none{}, w, w), Some{False{}}, e) : {Nt.Res.need.if(_, w, s, f) == f(w, s) : Nt.Res}
  {==}

# Calls that do not
# -----------------

def run.jump(+p: Nat, +f: Nt.Fn, +es: List<&2, Nt.Exp>, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ws: List<&2, Nt.Wd>, a: {Nt.State.exps(s, es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}) ->
  {Nt.Ins.run(1n+p, Nt.Ins.jump{f, es}, ls, s, fs) == Gc.Fn.run(p, f, ws, s, fs) : Nt.Res}:
  res.words(Nt.State.exps(s, es, ls), ws, +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)), b => Nt.Ins.run(p, b, ws, s, fs)), a)

def run.goto(+p: Nat, +i: Nt.Exp, +es: List<&2, Nt.Exp>, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ws: List<&2, Nt.Wd>, +w: Nt.Wd,
  a: {Nt.State.exps(s, es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, b: {Nt.State.exp(s, i, ls) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  {Nt.Ins.run(1n+p, Nt.Ins.goto{i, es}, ls, s, fs) == Gc.Wd.run(p, w, ws, s, fs) : Nt.Res}:
  Equal.trans(Nt.Res, Nt.Ins.run(1n+p, Nt.Ins.goto{i, es}, ls, s, fs),
    Nt.Res.word(Nt.State.exp(s, i, ls), x => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Nt.Ins.run(p, b, ws, s, fs))), Gc.Wd.run(p, w, ws, s, fs),
    res.words(Nt.State.exps(s, es, ls), ws, +ws => Nt.Res.word(Nt.State.exp(s, i, ls), x => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Nt.Ins.run(p, b, ws, s, fs))), a),
    res.word(Nt.State.exp(s, i, ls), w, x => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Nt.Ins.run(p, b, ws, s, fs)), b))
