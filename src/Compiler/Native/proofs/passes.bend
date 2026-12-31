# A run comes to a function
# =========================
#
# That two runs have the same result does not say that the one comes to the other. Passes says it: on its way the run goes on with the function f, the words ws and the memory s, with j steps left
# (Stop). It follows Ins.run, but into no function that is called and comes back. FACT run: then both have the same result.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../impl.bend as Nt

def Wds() -> Data:
  List<&2, Nt.Wd>

def Fs() -> Data:
  List<&2, Nt.Fun>

# where a run goes on with a function
type Stop is Data:
  Stop{j: Nat, f: Nt.Fn, ws: Wds(), s: Nt.State}

def And(-A: Data, -B: Data) -> Data:
  Sigma<&2, &2, A, _ => B>

def Pick(b: Bool, A: Data, B: Data) -> Data:
  match b:
    case True{}:
      A
    case False{}:
      B

def Alt(-A: Data, -B: Data) -> Data:
  Sigma<&2, &2, Bool, b => Pick(b, A, B)>

# The function
# ------------

def Fn.run(+p: Nat, f: Nt.Fn, +ws: Wds(), +s: Nt.State, +fs: Fs()) -> Nt.Res:
  Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)), c => Nt.Ins.run(p, c, ws, s, fs))

def Stop.run(g: Stop, +fs: Fs()) -> Nt.Res:
  match g:
    case Stop{+j, f, +ws, +s}:
      Fn.run(j, f, ws, s, fs)

# Steps
# -----
#
# As Res.word and the others of ../impl.bend: what comes next, when there is a next step

def In.word(w: Maybe<&2, Nt.Wd>, f: Nt.Wd -> Data) -> Data:
  match w:
    case Some{x}:
      f(x)
    case None{}:
      Empty

def in.word(w: Maybe<&2, Nt.Wd>, -f: Nt.Wd -> Nt.Res, -g: Nt.Wd -> Data, -P: Nt.Res -> Data, h: In.word(w, g), next: @+x0: Nt.Wd -> g(x0) -> P(f(x0))) -> P(Nt.Res.word(w, f)):
  match w:
    case Some{+x}:
      next(x)(h)
    case None{}:
      Empty.absurd(P(Nt.Res.word(None{}, f)), h)

def In.words(ws: Maybe<&2, List<&2, Nt.Wd>>, f: List<&2, Nt.Wd> -> Data) -> Data:
  match ws:
    case Some{xs}:
      f(xs)
    case None{}:
      Empty

def in.words(ws: Maybe<&2, List<&2, Nt.Wd>>, -f: List<&2, Nt.Wd> -> Nt.Res, -g: List<&2, Nt.Wd> -> Data, -P: Nt.Res -> Data, h: In.words(ws, g), next: @+x0: List<&2, Nt.Wd> -> g(x0) -> P(f(x0))) -> P(Nt.Res.words(ws, f)):
  match ws:
    case Some{+xs}:
      next(xs)(h)
    case None{}:
      Empty.absurd(P(Nt.Res.words(None{}, f)), h)

def In.made(r: Nt.Made, f: Nt.Wd -> Nt.State -> Data) -> Data:
  match r:
    case Nt.Made{w, s}:
      f(w)(s)
    case Nt.Made.wrong{}:
      Empty

def in.made(r: Nt.Made, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Data, -P: Nt.Res -> Data, h: In.made(r, g), next: @+x0: Nt.Wd -> @+x1: Nt.State -> g(x0)(x1) -> P(f(x0)(x1))) -> P(Nt.Res.made(r, f)):
  match r:
    case Nt.Made{+w, +s}:
      next(w)(s)(h)
    case Nt.Made.wrong{}:
      Empty.absurd(P(Nt.Res.made(Nt.Made.wrong{}, f)), h)

def In.state(s: Maybe<&2, Nt.State>, f: Nt.State -> Data) -> Data:
  match s:
    case Some{t}:
      f(t)
    case None{}:
      Empty

def in.state(s: Maybe<&2, Nt.State>, -f: Nt.State -> Nt.Res, -g: Nt.State -> Data, -P: Nt.Res -> Data, h: In.state(s, g), next: @+x0: Nt.State -> g(x0) -> P(f(x0))) -> P(Nt.Res.state(s, f)):
  match s:
    case Some{+t}:
      next(t)(h)
    case None{}:
      Empty.absurd(P(Nt.Res.state(None{}, f)), h)

def In.then(r: Nt.Res, f: Nt.Wd -> Nt.State -> Data) -> Data:
  match r:
    case Nt.Res.ret{w, s}:
      f(w)(s)
    case Nt.Res.trap{}:
      Empty
    case Nt.Res.wrong{}:
      Empty
    case Nt.Res.more{}:
      Empty

def in.then(r: Nt.Res, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Data, -P: Nt.Res -> Data, h: In.then(r, g), next: @+x0: Nt.Wd -> @+x1: Nt.State -> g(x0)(x1) -> P(f(x0)(x1))) -> P(Nt.Res.then(r, f)):
  match r:
    case Nt.Res.ret{+w, +s}:
      next(w)(s)(h)
    case Nt.Res.trap{}:
      Empty.absurd(P(Nt.Res.then(Nt.Res.trap{}, f)), h)
    case Nt.Res.wrong{}:
      Empty.absurd(P(Nt.Res.then(Nt.Res.wrong{}, f)), h)
    case Nt.Res.more{}:
      Empty.absurd(P(Nt.Res.then(Nt.Res.more{}, f)), h)

def In.code(c: Maybe<&2, Nt.Ins>, f: Nt.Ins -> Data) -> Data:
  match c:
    case Some{x}:
      f(x)
    case None{}:
      Empty

def in.code(c: Maybe<&2, Nt.Ins>, -f: Nt.Ins -> Nt.Res, -g: Nt.Ins -> Data, -P: Nt.Res -> Data, h: In.code(c, g), next: @+x0: Nt.Ins -> g(x0) -> P(f(x0))) -> P(Nt.Res.code(c, f)):
  match c:
    case Some{+x}:
      next(x)(h)
    case None{}:
      Empty.absurd(P(Nt.Res.code(None{}, f)), h)

def In.place(p: Maybe<&2, Nt.Place>, f: Nt.Place -> Data) -> Data:
  match p:
    case Some{x}:
      f(x)
    case None{}:
      Empty

def in.place(p: Maybe<&2, Nt.Place>, -f: Nt.Place -> Nt.Res, -g: Nt.Place -> Data, -P: Nt.Res -> Data, h: In.place(p, g), next: @+x0: Nt.Place -> g(x0) -> P(f(x0))) -> P(Nt.Res.place(p, f)):
  match p:
    case Some{+x}:
      next(x)(h)
    case None{}:
      Empty.absurd(P(Nt.Res.place(None{}, f)), h)

def In.adr(a: Maybe<&2, Nat>, f: Nat -> Data) -> Data:
  match a:
    case Some{x}:
      f(x)
    case None{}:
      Empty

def in.adr(a: Maybe<&2, Nat>, -f: Nat -> Nt.Res, -g: Nat -> Data, -P: Nt.Res -> Data, h: In.adr(a, g), next: @+x0: Nat -> g(x0) -> P(f(x0))) -> P(Nt.Res.adr(a, f)):
  match a:
    case Some{+x}:
      next(x)(h)
    case None{}:
      Empty.absurd(P(Nt.Res.adr(None{}, f)), h)

def In.if(b: Maybe<&2, Bool>, f: Unit -> Data, g: Unit -> Data) -> Data:
  match b:
    case Some{True{}}:
      f(Unit{})
    case Some{False{}}:
      g(Unit{})
    case None{}:
      Empty

def in.if(b: Maybe<&2, Bool>, -f: Unit -> Nt.Res, -g: Unit -> Nt.Res, -F: Unit -> Data, -G: Unit -> Data, -P: Nt.Res -> Data, h: In.if(b, F, G), yes: F(Unit{}) -> P(f(Unit{})), no: G(Unit{}) -> P(g(Unit{}))) -> P(Nt.Res.if(b, f, g)):
  match b:
    case Some{True{}}:
      yes(h)
    case Some{False{}}:
      no(h)
    case None{}:
      Empty.absurd(P(Nt.Res.if(None{}, f, g)), h)

# a word that is a byte, and one that is a number
def Byte.of(w: Maybe<&2, Nt.Wd>, b: Word(8n)) -> Data:
  {w == Some{Nt.Wd.word{8n, b}} : Maybe<&2, Nt.Wd>}

def In.byte(w: Maybe<&2, Nt.Wd>, -f: Word(8n) -> Data) -> Data:
  Sigma<&2, &2, Word(8n), b => And(Byte.of(w, b), f(b))>

def in.byte(+w: Maybe<&2, Nt.Wd>, -f: Word(8n) -> Nt.Res, -g: Word(8n) -> Data, -P: Nt.Res -> Data, h: In.byte(w, g), next: @+x: Word(8n) -> g(x) -> P(f(x))) -> P(Nt.Res.byte(w, f)):
  (+b, (a, i)) = h
  %Equal.sym(Maybe<&2, Nt.Wd>, w, Some{Nt.Wd.word{8n, b}}, a) : P(Nt.Res.byte(_, f))
  next(b)(i)

def In.num(w: Maybe<&2, Nt.Wd>, -f: Nat -> Data) -> Data:
  Sigma<&2, &2, Nat, n => And({w == Some{Nt.Wd.num{n}} : Maybe<&2, Nt.Wd>}, f(n))>

def in.num(+w: Maybe<&2, Nt.Wd>, -f: Nat -> Nt.Res, -g: Nat -> Data, -P: Nt.Res -> Data, h: In.num(w, g), next: @+x: Nat -> g(x) -> P(f(x))) -> P(Nt.Res.num(w, f)):
  (+n, (a, i)) = h
  %Equal.sym(Maybe<&2, Nt.Wd>, w, Some{Nt.Wd.num{n}}, a) : P(Nt.Res.num(_, f))
  next(n)(i)

def In.need(r: Nt.Res, -f: Nt.Wd -> Nt.State -> Data) -> Data:
  Sigma<&2, &2, Nt.Wd, w => Sigma<&2, &2, Nt.State, s => And({r == Nt.Res.ret{w, s} : Nt.Res}, And({Nt.Test.run(Nt.Test.none{}, w, w) == Some{False{}} : Maybe<&2, Bool>}, f(w)(s)))>>

def in.need(+r: Nt.Res, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Data, -P: Nt.Res -> Data, h: In.need(r, g), next: @+w: Nt.Wd -> @+s: Nt.State -> g(w)(s) -> P(f(w)(s))) -> P(Nt.Res.need(r, f)):
  (+w, (+s, (a, (b, i)))) = h
  %Equal.sym(Nt.Res, r, Nt.Res.ret{w, s}, a) : P(Nt.Res.need(_, f))
  %Equal.sym(Maybe<&2, Bool>, Nt.Test.run(Nt.Test.none{}, w, w), Some{False{}}, b) : P(Nt.Res.need.if(_, w, s, f))
  next(w)(s)(i)

def In.fix(b: Maybe<&2, Bool>, w: Maybe<&2, Nt.Wd>, f: Nt.Wd -> Data, g: Unit -> Data) -> Data:
  match b:
    case Some{True{}}:
      In.word(w, f)
    case Some{False{}}:
      g(Unit{})
    case None{}:
      Empty

def in.fix(b: Maybe<&2, Bool>, +w: Maybe<&2, Nt.Wd>, -f: Nt.Wd -> Nt.Res, -g: Unit -> Nt.Res, -F: Nt.Wd -> Data, -G: Unit -> Data, -P: Nt.Res -> Data, h: In.fix(b, w, F, G), yes: @+x: Nt.Wd -> F(x) -> P(f(x)), no: G(Unit{}) -> P(g(Unit{}))) -> P(Nt.Res.fix(b, w, f, g)):
  match b:
    case Some{True{}}:
      in.word(w, f, F, P, h, yes)
    case Some{False{}}:
      no(h)
    case None{}:
      Empty.absurd(P(Nt.Res.fix(None{}, w, f, g)), h)


# The run
# -------

# the function f has a code b for the words ws, and the run goes on there: this is the stop g, or it comes later (P)
def Enter(+p: Nat, +f: Nt.Fn, +ws: Wds(), +s: Nt.State, +fs: Fs(), +g: Stop, -P: Nt.Ins -> Data) -> Data:
  Sigma<&2, &2, Nt.Ins, b => And({Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)) == Some{b} : Maybe<&2, Nt.Ins>}, Alt({Stop{p, f, ws, s} == g : Stop}, P(b)))>

def Passes(n: Nat, c: Nt.Ins, +ls: Wds(), +s: Nt.State, +fs: Fs(), +g: Stop) -> Data:
  match n c:
    case +n0 Nt.Ins.let{e, d}:
      In.word(Nt.State.exp(s, e, ls), w => Passes(n0, d, Nt.Wds.snoc(ls, w), s, fs, g))
    case +n0 Nt.Ins.if{o, x, y, h, m}:
      In.if(Nt.State.test(s, o, x, y, ls), u => Passes(n0, h, ls, s, fs, g), u => Passes(n0, m, ls, s, fs, g))
    case +n0 Nt.Ins.cell{t, es, d}:
      In.words(Nt.State.exps(s, es, ls), ws => In.made(Nt.State.cell(s, t, ws), w => s2 => Passes(n0, d, Nt.Wds.snoc(ls, w), s2, fs, g)))
    case +n0 Nt.Ins.store{a, i, e, d}:
      In.adr(Nt.Wd.plus(Nt.State.exp(s, a, ls), i), b => In.word(Nt.State.exp(s, e, ls), w => In.state(Nt.State.store(s, b, w), s2 => Passes(n0, d, ls, s2, fs, g))))
    case +n0 Nt.Ins.set{i, e, d}:
      In.word(Nt.State.exp(s, e, ls), w => Passes(n0, d, ls, Nt.State.set(s, i, w), fs, g))
    case +n0 Nt.Ins.put{a, x, e, d}:
      In.place(Nt.Wd.place(Nt.State.exp(s, a, ls), Nt.State.exp(s, x, ls)), q => In.byte(Nt.State.exp(s, e, ls), b => In.state(Nt.State.put(s, q, b), s2 => Passes(n0, d, ls, s2, fs, g))))
    case +n0 Nt.Ins.grow{e, d}:
      In.num(Nt.State.exp(s, e, ls), k => In.made(Nt.State.grow(s, k), w => s2 => Passes(n0, d, Nt.Wds.snoc(ls, w), s2, fs, g)))
    case +n0 Nt.Ins.flat_get{e, d}:
      In.word(Nt.Flat.get(Nt.State.flat(s), Nt.State.exp(s, e, ls)), w => Passes(n0, d, Nt.Wds.snoc(ls, w), s, fs, g))
    case +n0 Nt.Ins.flat_set{a, e, d}:
      In.word(Nt.State.exp(s, e, ls), w => In.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), s2 => Passes(n0, d, ls, s2, fs, g)))
    case +n0 Nt.Ins.flat_grow{e, d}:
      In.num(Nt.State.exp(s, e, ls), k => In.made(Nt.State.flat.grow(s, k), w => s2 => Passes(n0, d, Nt.Wds.snoc(ls, w), s2, fs, g)))
    case 0n Nt.Ins.call{_, _, _}:
      Empty
    case 1n+(+p) Nt.Ins.call{f, es, +d}:
      In.words(Nt.State.exps(s, es, ls), +ws => In.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => In.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Passes(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g))))
    case 0n Nt.Ins.fix{o, x, y, a, _, _, d}:
      In.fix(Nt.State.test(s, o, x, y, ls), Nt.State.exp(s, a, ls), w => Passes(0n, d, Nt.Wds.snoc(ls, w), s, fs, g), u => Empty)
    case 1n+(+p) Nt.Ins.fix{o, x, y, a, f, es, +d}:
      In.fix(Nt.State.test(s, o, x, y, ls), Nt.State.exp(s, a, ls), w => Passes(1n+p, d, Nt.Wds.snoc(ls, w), s, fs, g), u =>
        In.words(Nt.State.exps(s, es, ls), +ws => In.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => In.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Passes(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g)))))
    case 0n Nt.Ins.jump{_, _}:
      Empty
    case 1n+(+p) Nt.Ins.jump{+f, es}:
      In.words(Nt.State.exps(s, es, ls), +ws => Enter(p, f, ws, s, fs, g, b => Passes(p, b, ws, s, fs, g)))
    case 0n Nt.Ins.goto{_, _}:
      Empty
    case 1n+(+p) Nt.Ins.goto{i, es}:
      In.words(Nt.State.exps(s, es, ls), +ws => In.word(Nt.State.exp(s, i, ls), x => Sigma<&2, &2, Nt.Fn, f => And({Nt.Wd.fn(x) == Some{f} : Maybe<&2, Nt.Fn>}, Enter(p, f, ws, s, fs, g, b => Passes(p, b, ws, s, fs, g)))>))
    case _ Nt.Ins.ret{_}:
      Empty
    case _ Nt.Ins.trap{}:
      Empty

def enter.if(b: Bool, +p: Nat, +f: Nt.Fn, +ws: Wds(), +s: Nt.State, +fs: Fs(), +g: Stop, +c: Nt.Ins, -P: Data, +e: {Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)) == Some{c} : Maybe<&2, Nt.Ins>}, h: Pick(b, {Stop{p, f, ws, s} == g : Stop}, P), next: P -> {Nt.Ins.run(p, c, ws, s, fs) == Stop.run(g, fs) : Nt.Res}) ->
  {Fn.run(p, f, ws, s, fs) == Stop.run(g, fs) : Nt.Res}:
  match b:
    case True{}:
      %h : {Fn.run(p, f, ws, s, fs) == Stop.run(_, fs) : Nt.Res}
      {==}
    case False{}:
      %Equal.sym(Maybe<&2, Nt.Ins>, Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)), Some{c}, e) : {Nt.Res.code(_, d => Nt.Ins.run(p, d, ws, s, fs)) == Stop.run(g, fs) : Nt.Res}
      next(h)

def enter(+p: Nat, +f: Nt.Fn, +ws: Wds(), +s: Nt.State, +fs: Fs(), +g: Stop, -P: Nt.Ins -> Data, h: Enter(p, f, ws, s, fs, g, P), next: @+c: Nt.Ins -> P(c) -> {Nt.Ins.run(p, c, ws, s, fs) == Stop.run(g, fs) : Nt.Res}) -> {Fn.run(p, f, ws, s, fs) == Stop.run(g, fs) : Nt.Res}:
  (+c, (+e, (+b, i))) = h
  enter.if(b, p, f, ws, s, fs, g, c, P(c), e, i, next(c))

def goto.if(ok: Bool, +c: Nt.Ins, -k: Nt.Ins -> Nt.Res, -b: Nt.Ins, h: {Nt.Fun.code.if(ok, c) == Some{b} : Maybe<&2, Nt.Ins>}) -> {Nt.Res.goto.if(ok, c, k) == Nt.Res.code(Nt.Fun.code.if(ok, c), k) : Nt.Res}:
  match ok:
    case True{}:
      {==}
    case False{}:
      K.none.some(Nt.Ins, {Nt.Res.goto.if(False{}, c, k) == Nt.Res.code(None{}, k) : Nt.Res}, b, h)

# where the code is there, a jump to the word of a function is one to the function
def goto(d: Maybe<&2, Nt.Fun>, +n: Nat, -k: Nt.Ins -> Nt.Res, -b: Nt.Ins, h: {Nt.Fun.code(d, n) == Some{b} : Maybe<&2, Nt.Ins>}) -> {Nt.Res.goto(d, n, k) == Nt.Res.code(Nt.Fun.code(d, n), k) : Nt.Res}:
  match d:
    case Some{Nt.Fun{_, +m, +c}}:
      goto.if(Nat.is_eq(m, n), c, k, b, h)
    case None{}:
      {==}

def named(+p: Nat, +x: Nt.Wd, +ws: Wds(), +s: Nt.State, +fs: Fs(), +g: Stop, -P: Nt.Ins -> Data, h: Sigma<&2, &2, Nt.Fn, f => And({Nt.Wd.fn(x) == Some{f} : Maybe<&2, Nt.Fn>}, Enter(p, f, ws, s, fs, g, P))>, next: @+c: Nt.Ins -> P(c) -> {Nt.Ins.run(p, c, ws, s, fs) == Stop.run(g, fs) : Nt.Res}) ->
  {Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Nt.Ins.run(p, b, ws, s, fs)) == Stop.run(g, fs) : Nt.Res}:
  (+f, (a, (+c, (+e, i)))) = h
  %Equal.sym(Maybe<&2, Nt.Fn>, Nt.Wd.fn(x), Some{f}, a) : {Nt.Res.goto(Nt.Fun.named(fs, _), List.length(&2, Nt.Wd, ws), b => Nt.Ins.run(p, b, ws, s, fs)) == Stop.run(g, fs) : Nt.Res}
  Equal.trans(Nt.Res, Nt.Res.goto(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws), b => Nt.Ins.run(p, b, ws, s, fs)), Fn.run(p, f, ws, s, fs), Stop.run(g, fs), goto(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws), b => Nt.Ins.run(p, b, ws, s, fs), c, e), enter(p, f, ws, s, fs, g, P, (c, (e, i)), next))

# FACT: a run that comes to a function has the result that it has from there on
def run(n: Nat, c: Nt.Ins, +ls: Wds(), +s: Nt.State, +fs: Fs(), +g: Stop, h: Passes(n, c, ls, s, fs, g)) -> {Nt.Ins.run(n, c, ls, s, fs) == Stop.run(g, fs) : Nt.Res}:
  match n c:
    case +n0 Nt.Ins.let{+e, +d}:
      in.word(Nt.State.exp(s, e, ls), w => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s, fs), w => Passes(n0, d, Nt.Wds.snoc(ls, w), s, fs, g), r => {r == Stop.run(g, fs) : Nt.Res}, h, +w => k => run(n0, d, Nt.Wds.snoc(ls, w), s, fs, g, k))
    case +n0 Nt.Ins.if{+o, +x, +y, +a, +b}:
      in.if(Nt.State.test(s, o, x, y, ls), u => Nt.Ins.run(n0, a, ls, s, fs), u => Nt.Ins.run(n0, b, ls, s, fs), u => Passes(n0, a, ls, s, fs, g), u => Passes(n0, b, ls, s, fs, g), r => {r == Stop.run(g, fs) : Nt.Res}, h, k => run(n0, a, ls, s, fs, g, k), k => run(n0, b, ls, s, fs, g, k))
    case +n0 Nt.Ins.cell{+t, +es, +d}:
      in.words(Nt.State.exps(s, es, ls), ws => Nt.Res.made(Nt.State.cell(s, t, ws), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)), ws => In.made(Nt.State.cell(s, t, ws), w => s2 => Passes(n0, d, Nt.Wds.snoc(ls, w), s2, fs, g)), r => {r == Stop.run(g, fs) : Nt.Res}, h, +ws => k =>
        in.made(Nt.State.cell(s, t, ws), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Passes(n0, d, Nt.Wds.snoc(ls, w), s2, fs, g), r => {r == Stop.run(g, fs) : Nt.Res}, k, +w => +s2 => l => run(n0, d, Nt.Wds.snoc(ls, w), s2, fs, g, l)))
    case +n0 Nt.Ins.store{+a, +i, +e, +d}:
      in.adr(Nt.Wd.plus(Nt.State.exp(s, a, ls), i), b => Nt.Res.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.store(s, b, w), s2 => Nt.Ins.run(n0, d, ls, s2, fs))), b => In.word(Nt.State.exp(s, e, ls), w => In.state(Nt.State.store(s, b, w), s2 => Passes(n0, d, ls, s2, fs, g))), r => {r == Stop.run(g, fs) : Nt.Res}, h, +b => k =>
        in.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.store(s, b, w), s2 => Nt.Ins.run(n0, d, ls, s2, fs)), w => In.state(Nt.State.store(s, b, w), s2 => Passes(n0, d, ls, s2, fs, g)), r => {r == Stop.run(g, fs) : Nt.Res}, k, +w => l =>
          in.state(Nt.State.store(s, b, w), s2 => Nt.Ins.run(n0, d, ls, s2, fs), s2 => Passes(n0, d, ls, s2, fs, g), r => {r == Stop.run(g, fs) : Nt.Res}, l, +s2 => m => run(n0, d, ls, s2, fs, g, m))))
    case +n0 Nt.Ins.set{+i, +e, +d}:
      in.word(Nt.State.exp(s, e, ls), w => Nt.Ins.run(n0, d, ls, Nt.State.set(s, i, w), fs), w => Passes(n0, d, ls, Nt.State.set(s, i, w), fs, g), r => {r == Stop.run(g, fs) : Nt.Res}, h, +w => k => run(n0, d, ls, Nt.State.set(s, i, w), fs, g, k))
    case +n0 Nt.Ins.put{+a, +x, +e, +d}:
      in.place(Nt.Wd.place(Nt.State.exp(s, a, ls), Nt.State.exp(s, x, ls)), q => Nt.Res.byte(Nt.State.exp(s, e, ls), b => Nt.Res.state(Nt.State.put(s, q, b), s2 => Nt.Ins.run(n0, d, ls, s2, fs))), q => In.byte(Nt.State.exp(s, e, ls), b => In.state(Nt.State.put(s, q, b), s2 => Passes(n0, d, ls, s2, fs, g))), r => {r == Stop.run(g, fs) : Nt.Res}, h, +q => k =>
        in.byte(Nt.State.exp(s, e, ls), b => Nt.Res.state(Nt.State.put(s, q, b), s2 => Nt.Ins.run(n0, d, ls, s2, fs)), b => In.state(Nt.State.put(s, q, b), s2 => Passes(n0, d, ls, s2, fs, g)), r => {r == Stop.run(g, fs) : Nt.Res}, k, +b => l =>
          in.state(Nt.State.put(s, q, b), s2 => Nt.Ins.run(n0, d, ls, s2, fs), s2 => Passes(n0, d, ls, s2, fs, g), r => {r == Stop.run(g, fs) : Nt.Res}, l, +s2 => m => run(n0, d, ls, s2, fs, g, m))))
    case +n0 Nt.Ins.grow{+e, +d}:
      in.num(Nt.State.exp(s, e, ls), k0 => Nt.Res.made(Nt.State.grow(s, k0), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)), k0 => In.made(Nt.State.grow(s, k0), w => s2 => Passes(n0, d, Nt.Wds.snoc(ls, w), s2, fs, g)), r => {r == Stop.run(g, fs) : Nt.Res}, h, +k0 => k =>
        in.made(Nt.State.grow(s, k0), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Passes(n0, d, Nt.Wds.snoc(ls, w), s2, fs, g), r => {r == Stop.run(g, fs) : Nt.Res}, k, +w => +s2 => l => run(n0, d, Nt.Wds.snoc(ls, w), s2, fs, g, l)))
    case +n0 Nt.Ins.flat_grow{+e, +d}:
      in.num(Nt.State.exp(s, e, ls), k0 => Nt.Res.made(Nt.State.flat.grow(s, k0), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)), k0 => In.made(Nt.State.flat.grow(s, k0), w => s2 => Passes(n0, d, Nt.Wds.snoc(ls, w), s2, fs, g)), r => {r == Stop.run(g, fs) : Nt.Res}, h, +k0 => k =>
        in.made(Nt.State.flat.grow(s, k0), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Passes(n0, d, Nt.Wds.snoc(ls, w), s2, fs, g), r => {r == Stop.run(g, fs) : Nt.Res}, k, +w => +s2 => l => run(n0, d, Nt.Wds.snoc(ls, w), s2, fs, g, l)))
    case +n0 Nt.Ins.flat_get{+e, +d}:
      in.word(Nt.Flat.get(Nt.State.flat(s), Nt.State.exp(s, e, ls)), w => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s, fs), w => Passes(n0, d, Nt.Wds.snoc(ls, w), s, fs, g), r => {r == Stop.run(g, fs) : Nt.Res}, h, +w => k => run(n0, d, Nt.Wds.snoc(ls, w), s, fs, g, k))
    case +n0 Nt.Ins.flat_set{+a, +e, +d}:
      in.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), s2 => Nt.Ins.run(n0, d, ls, s2, fs)), w => In.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), s2 => Passes(n0, d, ls, s2, fs, g)), r => {r == Stop.run(g, fs) : Nt.Res}, h, +w => k =>
        in.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), s2 => Nt.Ins.run(n0, d, ls, s2, fs), s2 => Passes(n0, d, ls, s2, fs, g), r => {r == Stop.run(g, fs) : Nt.Res}, k, +s2 => l => run(n0, d, ls, s2, fs, g, l)))
    case 0n Nt.Ins.call{+f, +es, +d}:
      Empty.absurd({Nt.Ins.run(0n, Nt.Ins.call{f, es, d}, ls, s, fs) == Stop.run(g, fs) : Nt.Res}, h)
    case 1n+(+p) Nt.Ins.call{+f, +es, +d}:
      in.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), +ws => In.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => In.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Passes(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g))), r => {r == Stop.run(g, fs) : Nt.Res}, h, +ws => k =>
        in.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), b => In.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Passes(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g)), r => {r == Stop.run(g, fs) : Nt.Res}, k, +b => l =>
          in.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Passes(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g), r => {r == Stop.run(g, fs) : Nt.Res}, l, +w => +s2 => m => run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g, m))))
    case 0n Nt.Ins.fix{+o, +x, +y, +a, +f, +es, +d}:
      in.fix(Nt.State.test(s, o, x, y, ls), Nt.State.exp(s, a, ls), w => Nt.Ins.run(0n, d, Nt.Wds.snoc(ls, w), s, fs), u => Nt.Res.more{}, w => Passes(0n, d, Nt.Wds.snoc(ls, w), s, fs, g), u => Empty, r => {r == Stop.run(g, fs) : Nt.Res}, h, +w => k => run(0n, d, Nt.Wds.snoc(ls, w), s, fs, g, k), k => Empty.absurd({Nt.Res.more{} == Stop.run(g, fs) : Nt.Res}, k))
    case 1n+(+p) Nt.Ins.fix{+o, +x, +y, +a, +f, +es, +d}:
      in.fix(Nt.State.test(s, o, x, y, ls), Nt.State.exp(s, a, ls), w => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s, fs),
        u => Nt.Res.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))), w => Passes(1n+p, d, Nt.Wds.snoc(ls, w), s, fs, g),
        u => In.words(Nt.State.exps(s, es, ls), +ws => In.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => In.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Passes(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g)))), r => {r == Stop.run(g, fs) : Nt.Res}, h, +w => k => run(1n+p, d, Nt.Wds.snoc(ls, w), s, fs, g, k), k0 =>
        in.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), +ws => In.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => In.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Passes(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g))), r => {r == Stop.run(g, fs) : Nt.Res}, k0, +ws => k =>
          in.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), b => In.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Passes(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g)), r => {r == Stop.run(g, fs) : Nt.Res}, k, +b => l =>
            in.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => Passes(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g), r => {r == Stop.run(g, fs) : Nt.Res}, l, +w => +s2 => m => run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g, m)))))
    case 0n Nt.Ins.jump{+f, +es}:
      Empty.absurd({Nt.Ins.run(0n, Nt.Ins.jump{f, es}, ls, s, fs) == Stop.run(g, fs) : Nt.Res}, h)
    case 1n+(+p) Nt.Ins.jump{+f, +es}:
      in.words(Nt.State.exps(s, es, ls), +ws => Fn.run(p, f, ws, s, fs), +ws => Enter(p, f, ws, s, fs, g, b => Passes(p, b, ws, s, fs, g)), r => {r == Stop.run(g, fs) : Nt.Res}, h, +ws => k => enter(p, f, ws, s, fs, g, b => Passes(p, b, ws, s, fs, g), k, +b => l => run(p, b, ws, s, fs, g, l)))
    case 0n Nt.Ins.goto{+i, +es}:
      Empty.absurd({Nt.Ins.run(0n, Nt.Ins.goto{i, es}, ls, s, fs) == Stop.run(g, fs) : Nt.Res}, h)
    case 1n+(+p) Nt.Ins.goto{+i, +es}:
      in.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.word(Nt.State.exp(s, i, ls), x => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Nt.Ins.run(p, b, ws, s, fs))), +ws => In.word(Nt.State.exp(s, i, ls), x => Sigma<&2, &2, Nt.Fn, f => And({Nt.Wd.fn(x) == Some{f} : Maybe<&2, Nt.Fn>}, Enter(p, f, ws, s, fs, g, b => Passes(p, b, ws, s, fs, g)))>), r => {r == Stop.run(g, fs) : Nt.Res}, h, +ws => k =>
        in.word(Nt.State.exp(s, i, ls), x => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Nt.Ins.run(p, b, ws, s, fs)), x => Sigma<&2, &2, Nt.Fn, f => And({Nt.Wd.fn(x) == Some{f} : Maybe<&2, Nt.Fn>}, Enter(p, f, ws, s, fs, g, b => Passes(p, b, ws, s, fs, g)))>, r => {r == Stop.run(g, fs) : Nt.Res}, k, +x => l => named(p, x, ws, s, fs, g, b => Passes(p, b, ws, s, fs, g), l, +b => m => run(p, b, ws, s, fs, g, m))))
    case 0n Nt.Ins.ret{+e}:
      Empty.absurd({Nt.Ins.run(0n, Nt.Ins.ret{e}, ls, s, fs) == Stop.run(g, fs) : Nt.Res}, h)
    case 1n+(+p) Nt.Ins.ret{+e}:
      Empty.absurd({Nt.Ins.run(1n+p, Nt.Ins.ret{e}, ls, s, fs) == Stop.run(g, fs) : Nt.Res}, h)
    case 0n Nt.Ins.trap{}:
      Empty.absurd({Nt.Ins.run(0n, Nt.Ins.trap{}, ls, s, fs) == Stop.run(g, fs) : Nt.Res}, h)
    case 1n+(+p) Nt.Ins.trap{}:
      Empty.absurd({Nt.Ins.run(1n+p, Nt.Ins.trap{}, ls, s, fs) == Stop.run(g, fs) : Nt.Res}, h)
