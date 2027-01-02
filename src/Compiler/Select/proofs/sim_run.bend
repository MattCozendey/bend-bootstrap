# selection: one instruction of a run
# ===================================
#
# What the run of a code is after its first instruction, for any number of steps n.

import Base
import ../../Native/impl.bend as Nt
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../../Shared/proofs/split.bend as By
import ../../Runtime/proofs/terms.bend as Te
import ../../Wasm/Link/proofs/terms.bend as Te2
import ../../Spirv/Link/proofs/terms.bend as Te3

# Instructions with no call
# -------------------------

def res.word(-w: Maybe<&2, Nt.Wd>, -v: Nt.Wd, -f: Nt.Wd -> Nt.Res, e: {w == Some{v} : Maybe<&2, Nt.Wd>}) -> {Nt.Res.word(w, f) == f(v) : Nt.Res}:
  %Equal.sym(Maybe<&2, Nt.Wd>, w, Some{v}, e) : {Nt.Res.word(_, f) == f(v) : Nt.Res}
  {==}

def res.words(-w: Maybe<&2, List<&2, Nt.Wd>>, -v: List<&2, Nt.Wd>, -f: List<&2, Nt.Wd> -> Nt.Res, e: {w == Some{v} : Maybe<&2, List<&2, Nt.Wd>>}) -> {Nt.Res.words(w, f) == f(v) : Nt.Res}:
  %Equal.sym(Maybe<&2, List<&2, Nt.Wd>>, w, Some{v}, e) : {Nt.Res.words(_, f) == f(v) : Nt.Res}
  {==}

def run.let(n: Nat, +e: Nt.Exp, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +w: Nt.Wd, h: {Nt.State.exp(s, e, ls) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  {Nt.Ins.run(n, Nt.Ins.let{e, d}, ls, s, fs) == Te3.run.snoc(n, d, ls, w, s, fs) : Nt.Res}:
  match n:
    case 0n:
      res.word(Nt.State.exp(s, e, ls), w, w => Nt.Ins.run(0n, d, Nt.Wds.snoc(ls, w), s, fs), h)
    case 1n+(+p):
      res.word(Nt.State.exp(s, e, ls), w, w => Te.run.snoc(p, d, ls, w, s, fs), h)

def res.if(-w: Maybe<&2, Bool>, b: Bool, -f: Unit -> Nt.Res, -g: Unit -> Nt.Res, e: {w == Some{b} : Maybe<&2, Bool>}) -> {Nt.Res.if(w, f, g) == Bool.pick(Nt.Res, b, f(Unit{}), g(Unit{})) : Nt.Res}:
  match b:
    case True{}:
      %Equal.sym(Maybe<&2, Bool>, w, Some{b}, e) : {Nt.Res.if(_, f, g) == f(Unit{}) : Nt.Res}
      {==}
    case False{}:
      %Equal.sym(Maybe<&2, Bool>, w, Some{b}, e) : {Nt.Res.if(_, f, g) == g(Unit{}) : Nt.Res}
      {==}

def run.set(n: Nat, +i: Nat, +e: Nt.Exp, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +w: Nt.Wd, h: {Nt.State.exp(s, e, ls) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  {Nt.Ins.run(n, Nt.Ins.set{i, e, d}, ls, s, fs) == Nt.Ins.run(n, d, ls, Nt.State.set(s, i, w), fs) : Nt.Res}:
  match n:
    case 0n:
      res.word(Nt.State.exp(s, e, ls), w, w => Nt.Ins.run(0n, d, ls, Nt.State.set(s, i, w), fs), h)
    case 1n+(+p):
      res.word(Nt.State.exp(s, e, ls), w, w => Nt.Ins.run(1n+p, d, ls, Nt.State.set(s, i, w), fs), h)

def res.store(-m: Maybe<&2, Nat>, -b: Nat, -v: Maybe<&2, Nt.Wd>, -w: Nt.Wd, -s: Nt.State, -t: Nt.State, -f: Nt.State -> Nt.Res, ha: {m == Some{b} : Maybe<&2, Nat>}, he: {v == Some{w} : Maybe<&2, Nt.Wd>}, hs: {Nt.State.store(s, b, w) == Some{t} : Maybe<&2, Nt.State>}) ->
  {Nt.Res.adr(m, b => Nt.Res.word(v, w => Nt.Res.state(Nt.State.store(s, b, w), f))) == f(t) : Nt.Res}:
  %Equal.sym(Maybe<&2, Nat>, m, Some{b}, ha) : {Nt.Res.adr(_, b => Nt.Res.word(v, w => Nt.Res.state(Nt.State.store(s, b, w), f))) == f(t) : Nt.Res}
  %Equal.sym(Maybe<&2, Nt.Wd>, v, Some{w}, he) : {Nt.Res.word(_, w => Nt.Res.state(Nt.State.store(s, b, w), f)) == f(t) : Nt.Res}
  %Equal.sym(Maybe<&2, Nt.State>, Nt.State.store(s, b, w), Some{t}, hs) : {Nt.Res.state(_, f) == f(t) : Nt.Res}
  {==}

def run.store(n: Nat, +a: Nt.Exp, +i: Nat, +e: Nt.Exp, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +b: Nat, +w: Nt.Wd, +t: Nt.State, ha: {Nt.Wd.plus(Nt.State.exp(s, a, ls), i) == Some{b} : Maybe<&2, Nat>}, he: {Nt.State.exp(s, e, ls) == Some{w} : Maybe<&2, Nt.Wd>},
  hs: {Nt.State.store(s, b, w) == Some{t} : Maybe<&2, Nt.State>}) -> {Nt.Ins.run(n, Nt.Ins.store{a, i, e, d}, ls, s, fs) == Nt.Ins.run(n, d, ls, t, fs) : Nt.Res}:
  match n:
    case 0n:
      res.store(Nt.Wd.plus(Nt.State.exp(s, a, ls), i), b, Nt.State.exp(s, e, ls), w, s, t, s2 => Nt.Ins.run(0n, d, ls, s2, fs), ha, he, hs)
    case 1n+(+p):
      res.store(Nt.Wd.plus(Nt.State.exp(s, a, ls), i), b, Nt.State.exp(s, e, ls), w, s, t, s2 => Nt.Ins.run(1n+p, d, ls, s2, fs), ha, he, hs)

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
      res.if(Nt.State.test(s, o, x, y, ls), b, u => Nt.Ins.run(0n, h, ls, s, fs), u => Nt.Ins.run(0n, m, ls, s, fs), e)
    case 0n False{}:
      res.if(Nt.State.test(s, o, x, y, ls), b, u => Nt.Ins.run(0n, h, ls, s, fs), u => Nt.Ins.run(0n, m, ls, s, fs), e)
    case 1n+(+p) True{}:
      res.if(Nt.State.test(s, o, x, y, ls), b, u => Nt.Ins.run(1n+p, h, ls, s, fs), u => Nt.Ins.run(1n+p, m, ls, s, fs), e)
    case 1n+(+p) False{}:
      res.if(Nt.State.test(s, o, x, y, ls), b, u => Nt.Ins.run(1n+p, h, ls, s, fs), u => Nt.Ins.run(1n+p, m, ls, s, fs), e)

def res.cell(-ws: Maybe<&2, List<&2, Nt.Wd>>, -xs: List<&2, Nt.Wd>, -t: Nt.Cell, -s: Nt.State, -w: Nt.Wd, -k: Nt.State, -f: Nt.Wd -> Nt.State -> Nt.Res,
  a: {ws == Some{xs} : Maybe<&2, List<&2, Nt.Wd>>}, b: {Nt.State.cell(s, t, xs) == Nt.Made{w, k} : Nt.Made}) ->
  {Nt.Res.words(ws, ys => Nt.Res.made(Nt.State.cell(s, t, ys), f)) == f(w, k) : Nt.Res}:
  %Equal.sym(Maybe<&2, List<&2, Nt.Wd>>, ws, Some{xs}, a) : {Nt.Res.words(_, ys => Nt.Res.made(Nt.State.cell(s, t, ys), f)) == f(w, k) : Nt.Res}
  %Equal.sym(Nt.Made, Nt.State.cell(s, t, xs), Nt.Made{w, k}, b) : {Nt.Res.made(_, f) == f(w, k) : Nt.Res}
  {==}

def run.cell(n: Nat, +t: Nt.Cell, +es: List<&2, Nt.Exp>, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ws: List<&2, Nt.Wd>, +w: Nt.Wd, +k: Nt.State,
  a: {Nt.State.exps(s, es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, b: {Nt.State.cell(s, t, ws) == Nt.Made{w, k} : Nt.Made}) ->
  {Nt.Ins.run(n, Nt.Ins.cell{t, es, d}, ls, s, fs) == Te3.run.snoc(n, d, ls, w, k, fs) : Nt.Res}:
  match n:
    case 0n:
      res.cell(Nt.State.exps(s, es, ls), ws, t, s, w, k, w => s2 => Nt.Ins.run(0n, d, Nt.Wds.snoc(ls, w), s2, fs), a, b)
    case 1n+(+p):
      res.cell(Nt.State.exps(s, es, ls), ws, t, s, w, k, w => s2 => Te.run.snoc(p, d, ls, w, s2, fs), a, b)

def run.ret(n: Nat, +e: Nt.Exp, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +w: Nt.Wd, h: {Nt.State.exp(s, e, ls) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  {Nt.Ins.run(n, Nt.Ins.ret{e}, ls, s, fs) == Nt.Res.ret{w, s} : Nt.Res}:
  match n:
    case 0n:
      res.word(Nt.State.exp(s, e, ls), w, w => Nt.Res.ret{w, s}, h)
    case 1n+_:
      res.word(Nt.State.exp(s, e, ls), w, w => Nt.Res.ret{w, s}, h)

# a call, by what its function gives
def run.call(+p: Nat, +u: Nat, +es: List<&2, Nt.Exp>, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ws: List<&2, Nt.Wd>, +r: Nt.Res,
  a: {Nt.State.exps(s, es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, +b: {Gc.Fn.run(p, Nt.Fn.rt{u}, ws, s, fs) == r : Nt.Res}) ->
  {Nt.Ins.run(1n+p, Nt.Ins.call{u, es, d}, ls, s, fs) == Nt.Res.then(r, w => s2 => Te.run.snoc(p, d, ls, w, s2, fs)) : Nt.Res}:
  -t1 = Nt.Ins.run(1n+p, Nt.Ins.call{u, es, d}, ls, s, fs)
  %b : {t1 == Nt.Res.then(_, w => s2 => Te.run.snoc(p, d, ls, w, s2, fs)) : Nt.Res}
  %By.maybe(Nt.Ins, Te.code.find(fs, u, ws), m => {Nt.Res.code(m, b2 => Nt.Res.then(Nt.Ins.run(p, b2, ws, s, fs), w => s2 => Te.run.snoc(p, d, ls, w, s2, fs))) == Nt.Res.then(Nt.Res.code(m, b => Nt.Ins.run(p, b, ws, s, fs)), w => s2 => Te.run.snoc(p, d, ls, w, s2, fs)) : Nt.Res}, {==}, _ => {==}) : {t1 == _ : Nt.Res}
  res.words(Nt.State.exps(s, es, ls), ws, +ws => Nt.Res.code(Te.code.find(fs, u, ws),
      b => Nt.Res.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Te.run.snoc(p, d, ls, w, s2, fs))), a)

def res.fix(-w: Maybe<&2, Bool>, b: Bool, -a: Maybe<&2, Nt.Wd>, -f: Nt.Wd -> Nt.Res, -g: Unit -> Nt.Res, e: {w == Some{b} : Maybe<&2, Bool>}) ->
  {Nt.Res.fix(w, a, f, g) == Bool.pick(Nt.Res, b, Nt.Res.word(a, f), g(Unit{})) : Nt.Res}:
  match b:
    case True{}:
      %Equal.sym(Maybe<&2, Bool>, w, Some{b}, e) : {Nt.Res.fix(_, a, f, g) == Nt.Res.word(a, f) : Nt.Res}
      {==}
    case False{}:
      %Equal.sym(Maybe<&2, Bool>, w, Some{b}, e) : {Nt.Res.fix(_, a, f, g) == g(Unit{}) : Nt.Res}
      {==}

# a word that needs no call
def run.fix.has(n: Nat, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +a: Nt.Exp, +u: Nat, +es: List<&2, Nt.Exp>, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +w: Nt.Wd,
  e: {Nt.State.test(s, o, x, y, ls) == Some{True{}} : Maybe<&2, Bool>}, h: {Nt.State.exp(s, a, ls) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  {Nt.Ins.run(n, Nt.Ins.fix{o, x, y, a, u, es, d}, ls, s, fs) == Te3.run.snoc(n, d, ls, w, s, fs) : Nt.Res}:
  match n:
    case 0n:
      %res.word(Nt.State.exp(s, a, ls), w, w => Nt.Ins.run(0n, d, Nt.Wds.snoc(ls, w), s, fs), h) : {Nt.Ins.run(0n, Nt.Ins.fix{o, x, y, a, u, es, d}, ls, s, fs) == _ : Nt.Res}
      res.fix(Nt.State.test(s, o, x, y, ls), True{}, Nt.State.exp(s, a, ls), w => Nt.Ins.run(0n, d, Nt.Wds.snoc(ls, w), s, fs), u => Nt.Res.more{}, e)
    case 1n+(+p):
      %res.word(Nt.State.exp(s, a, ls), w, w => Te.run.snoc(p, d, ls, w, s, fs), h) : {Nt.Ins.run(1n+p, Nt.Ins.fix{o, x, y, a, u, es, d}, ls, s, fs) == _ : Nt.Res}
      res.fix(Nt.State.test(s, o, x, y, ls), True{}, Nt.State.exp(s, a, ls), w => Te.run.snoc(p, d, ls, w, s, fs),
          v => Nt.Res.words(Nt.State.exps(s, es, ls), ws => Te.code.need(fs, u, ws, p, s, d, ls)), e)

# one that does, by what the function gives
def run.fix.call(+p: Nat, +o: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +a: Nt.Exp, +u: Nat, +es: List<&2, Nt.Exp>, +d: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ws: List<&2, Nt.Wd>, +r: Nt.Res,
  e: {Nt.State.test(s, o, x, y, ls) == Some{False{}} : Maybe<&2, Bool>}, h: {Nt.State.exps(s, es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, +b: {Gc.Fn.run(p, Nt.Fn.rt{u}, ws, s, fs) == r : Nt.Res}) ->
  {Nt.Ins.run(1n+p, Nt.Ins.fix{o, x, y, a, u, es, d}, ls, s, fs) == Nt.Res.need(r, w => s2 => Te.run.snoc(p, d, ls, w, s2, fs)) : Nt.Res}:
  -t1 = Nt.Ins.run(1n+p, Nt.Ins.fix{o, x, y, a, u, es, d}, ls, s, fs)
  %b : {t1 == Nt.Res.need(_, w => s2 => Te.run.snoc(p, d, ls, w, s2, fs)) : Nt.Res}
  %By.maybe(Nt.Ins, Te.code.find(fs, u, ws), m => {Nt.Res.code(m, b2 => Nt.Res.need(Nt.Ins.run(p, b2, ws, s, fs), w => s2 => Te.run.snoc(p, d, ls, w, s2, fs))) == Nt.Res.need(Nt.Res.code(m, b => Nt.Ins.run(p, b, ws, s, fs)), w => s2 => Te.run.snoc(p, d, ls, w, s2, fs)) : Nt.Res}, {==}, _ => {==}) : {t1 == _ : Nt.Res}
  %res.words(Nt.State.exps(s, es, ls), ws, ws => Te.code.need(fs, u, ws, p, s, d, ls), h) : {t1 == _ : Nt.Res}
  res.fix(Nt.State.test(s, o, x, y, ls), False{}, Nt.State.exp(s, a, ls), w => Te.run.snoc(p, d, ls, w, s, fs),
      v => Nt.Res.words(Nt.State.exps(s, es, ls), ws => Te.code.need(fs, u, ws, p, s, d, ls)), e)

# a word that is not none goes on
def need.some(-w: Nt.Wd, -s: Nt.State, -f: Nt.Wd -> Nt.State -> Nt.Res, e: {Nt.Test.run(Nt.Test.none{}, w, w) == Some{False{}} : Maybe<&2, Bool>}) -> {Nt.Res.need(Nt.Res.ret{w, s}, f) == f(w, s) : Nt.Res}:
  %Equal.sym(Maybe<&2, Bool>, Nt.Test.run(Nt.Test.none{}, w, w), Some{False{}}, e) : {Nt.Res.need.if(_, w, s, f) == f(w, s) : Nt.Res}
  {==}

# Calls that do not
# -----------------

def run.jump(+p: Nat, +f: Nt.Fn, +es: List<&2, Nt.Exp>, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ws: List<&2, Nt.Wd>, a: {Nt.State.exps(s, es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}) ->
  {Nt.Ins.run(1n+p, Nt.Ins.jump{f, es}, ls, s, fs) == Gc.Fn.run(p, f, ws, s, fs) : Nt.Res}:
  res.words(Nt.State.exps(s, es, ls), ws, +ws => Nt.Res.code(Te2.code.find(fs, f, ws), b => Nt.Ins.run(p, b, ws, s, fs)), a)

def run.goto(+p: Nat, +i: Nt.Exp, +es: List<&2, Nt.Exp>, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, +ws: List<&2, Nt.Wd>, +w: Nt.Wd,
  a: {Nt.State.exps(s, es, ls) == Some{ws} : Maybe<&2, List<&2, Nt.Wd>>}, b: {Nt.State.exp(s, i, ls) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  {Nt.Ins.run(1n+p, Nt.Ins.goto{i, es}, ls, s, fs) == Gc.Wd.run(p, w, ws, s, fs) : Nt.Res}:
  %res.word(Nt.State.exp(s, i, ls), w, x => Te.goto.named(fs, x, ws, p, s), b) : {Nt.Ins.run(1n+p, Nt.Ins.goto{i, es}, ls, s, fs) == _ : Nt.Res}
  res.words(Nt.State.exps(s, es, ls), ws, ws => Nt.Res.word(Nt.State.exp(s, i, ls), x => Te.goto.named(fs, x, ws, p, s)), a)

# a function f of as many words as it gets runs its code
def fn.run(+n: Nat, +f: Nt.Fn, +k: Nat, +c: Nt.Ins, +ws: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, found: {Nt.Fun.find(fs, f) == Some{Nt.Fun{f, k, c}} : Maybe<&2, Nt.Fun>}, len: {Nat.is_eq(k, List.length(&2, Nt.Wd, ws)) == True{} : Bool}) ->
  {Gc.Fn.run(n, f, ws, s, fs) == Nt.Ins.run(n, c, ws, s, fs) : Nt.Res}:
  -t1 = List.length(&2, Nt.Wd, ws)
  %Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(fs, f), Some{Nt.Fun{f, k, c}}, found) : {Nt.Res.code(Nt.Fun.code(_, t1), d => Nt.Ins.run(n, d, ws, s, fs)) == Nt.Ins.run(n, c, ws, s, fs) : Nt.Res}
  %Equal.sym(Maybe<&2, Nt.Ins>, Nt.Fun.code.if(Nat.is_eq(k, t1), c), Some{c}, (%Equal.sym(Bool, Nat.is_eq(k, t1), True{}, len) : {Nt.Fun.code.if(_, c) == Some{c} : Maybe<&2, Nt.Ins>}; {==})) : {Nt.Res.code(_, d => Nt.Ins.run(n, d, ws, s, fs)) == Nt.Ins.run(n, c, ws, s, fs) : Nt.Res}
  {==}
