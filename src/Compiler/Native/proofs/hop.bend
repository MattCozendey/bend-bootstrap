# A run up to the first function that it goes on with
# ====================================================
#
# run is Ins.run of ../impl.bend, but it does not go into the function of a jump: its result says which function comes, with which words and steps (tail), or what the word at the end is (done). Both are written as a word of Nt.Res, so
# what is known of the parts of Ins.run holds for these runs too. FACT comes: a run that passes a function (./passes.bend) goes there from the first one that comes. FACT last: Ins.run is this run, and then the function that comes.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../impl.bend as Nt
import ./passes.bend as P

def done(w: Nt.Wd, s: Nt.State) -> Nt.Res:
  Nt.Res.ret{Nt.Wd.flat{Con{w, Nil{}}, 0n}, s}

# the function f comes, with the words ws, and p steps are left
def tail(p: Nat, f: Nt.Fn, ws: P.Wds(), s: Nt.State) -> Nt.Res:
  Nt.Res.ret{Nt.Wd.flat{Con{Nt.Wd.fun{f}, ws}, 1n+p}, s}

def Name(f: Maybe<&2, Nt.Fn>) -> Nt.Fn:
  match f:
    case Some{g}:
      g
    case None{}:
      Nt.Fn.rt{0n}

# as Res.need, with the result of these runs
def need.if(none: Maybe<&2, Bool>, w: Nt.Wd, s: Nt.State, f: Nt.Wd -> Nt.State -> Nt.Res) -> Nt.Res:
  match none:
    case Some{True{}}:
      done(Nt.Status.none(), s)
    case Some{False{}}:
      f(w, s)
    case None{}:
      Nt.Res.wrong{}

def need(r: Nt.Res, f: Nt.Wd -> Nt.State -> Nt.Res) -> Nt.Res:
  match r:
    case Nt.Res.ret{+w, s}:
      need.if(Nt.Test.run(Nt.Test.none{}, w, w), w, s, f)
    case r0:
      r0

def run(n: Nat, c: Nt.Ins, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  match n c:
    case +n0 Nt.Ins.let{e, d}:
      Nt.Res.word(Nt.State.exp(s, e, ls), w => run(n0, d, Nt.Wds.snoc(ls, w), s, fs))
    case +n0 Nt.Ins.if{o, x, y, h, m}:
      Nt.Res.if(Nt.State.test(s, o, x, y, ls), u => run(n0, h, ls, s, fs), u => run(n0, m, ls, s, fs))
    case +n0 Nt.Ins.cell{t, es, d}:
      Nt.Res.words(Nt.State.exps(s, es, ls), ws => Nt.Res.made(Nt.State.cell(s, t, ws), w => s2 => run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)))
    case +n0 Nt.Ins.store{a, i, e, d}:
      Nt.Res.adr(Nt.Wd.plus(Nt.State.exp(s, a, ls), i), b => Nt.Res.word(Nt.State.exp(s, e, ls), w =>
        Nt.Res.state(Nt.State.store(s, b, w), s2 => run(n0, d, ls, s2, fs))))
    case +n0 Nt.Ins.set{i, e, d}:
      Nt.Res.word(Nt.State.exp(s, e, ls), w => run(n0, d, ls, Nt.State.set(s, i, w), fs))
    case +n0 Nt.Ins.put{a, x, e, d}:
      Nt.Res.place(Nt.Wd.place(Nt.State.exp(s, a, ls), Nt.State.exp(s, x, ls)), p => Nt.Res.byte(Nt.State.exp(s, e, ls), b =>
        Nt.Res.state(Nt.State.put(s, p, b), s2 => run(n0, d, ls, s2, fs))))
    case +n0 Nt.Ins.grow{e, d}:
      Nt.Res.num(Nt.State.exp(s, e, ls), k => Nt.Res.made(Nt.State.grow(s, k), w => s2 => run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)))
    case +n0 Nt.Ins.flat_get{e, d}:
      Nt.Res.word(Nt.Flat.get(Nt.State.flat(s), Nt.State.exp(s, e, ls)), w => run(n0, d, Nt.Wds.snoc(ls, w), s, fs))
    case +n0 Nt.Ins.flat_set{a, e, d}:
      Nt.Res.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), s2 => run(n0, d, ls, s2, fs)))
    case +n0 Nt.Ins.flat_grow{e, d}:
      Nt.Res.num(Nt.State.exp(s, e, ls), k => Nt.Res.made(Nt.State.flat.grow(s, k), w => s2 => run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)))
    case 0n Nt.Ins.call{_, _, _}:
      Nt.Res.more{}
    case 1n+(+p) Nt.Ins.call{f, es, +d}:
      Nt.Res.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b =>
        Nt.Res.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))))
    case 0n Nt.Ins.fix{o, x, y, a, _, _, d}:
      Nt.Res.fix(Nt.State.test(s, o, x, y, ls), Nt.State.exp(s, a, ls), w => run(0n, d, Nt.Wds.snoc(ls, w), s, fs), u => Nt.Res.more{})
    case 1n+(+p) Nt.Ins.fix{o, x, y, a, f, es, +d}:
      Nt.Res.fix(Nt.State.test(s, o, x, y, ls), Nt.State.exp(s, a, ls), w => run(1n+p, d, Nt.Wds.snoc(ls, w), s, fs), u =>
        Nt.Res.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b =>
          need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))))
    case 0n Nt.Ins.jump{_, _}:
      Nt.Res.more{}
    case 1n+(+p) Nt.Ins.jump{+f, es}:
      Nt.Res.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)), _ => tail(p, f, ws, s)))
    case 0n Nt.Ins.goto{_, _}:
      Nt.Res.more{}
    case 1n+(+p) Nt.Ins.goto{i, es}:
      Nt.Res.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.word(Nt.State.exp(s, i, ls), +x =>
        Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), _ => tail(p, Name(Nt.Wd.fn(x)), ws, s))))
    case _ Nt.Ins.ret{e}:
      Nt.Res.word(Nt.State.exp(s, e, ls), w => done(w, s))
    case _ Nt.Ins.trap{}:
      Nt.Res.trap{}

# The function that comes
# -----------------------

def Enter(+p: Nat, +f: Nt.Fn, +ws: P.Wds(), +s: Nt.State, +fs: P.Fs(), +g: P.Stop) -> Data:
  P.Enter(p, f, ws, s, fs, g, b => P.Passes(p, b, ws, s, fs, g))

def Named(+p: Nat, x: Nt.Wd, +ws: P.Wds(), +s: Nt.State, +fs: P.Fs(), +g: P.Stop) -> Data:
  Sigma<&2, &2, Nt.Fn, f => P.And({Nt.Wd.fn(x) == Some{f} : Maybe<&2, Nt.Fn>}, Enter(p, f, ws, s, fs, g))>

# the run goes on with a function: this is the stop g, or it comes later
def Goes(r: Nt.Res, +fs: P.Fs(), +g: P.Stop) -> Data:
  match r:
    case Nt.Res.ret{Nt.Wd.flat{Con{Nt.Wd.fun{+f}, +ws}, 1n+(+p)}, +s}:
      Enter(p, f, ws, s, fs, g)
    case _:
      Empty

def entered(+p: Nat, +f: Nt.Fn, +ws: P.Wds(), +s: Nt.State, +fs: P.Fs(), +g: P.Stop, +h: Enter(p, f, ws, s, fs, g)) -> Goes(Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)), _ => tail(p, f, ws, s)), fs, g):
  (+b, (e, _)) = h
  %Equal.sym(Maybe<&2, Nt.Ins>, Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)), Some{b}, e) : Goes(Nt.Res.code(_, _ => tail(p, f, ws, s)), fs, g)
  h

def goto.at(+p: Nat, +f: Nt.Fn, +ws: P.Wds(), +s: Nt.State, +fs: P.Fs(), +g: P.Stop, +h: Enter(p, f, ws, s, fs, g)) -> Goes(Nt.Res.goto(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws), _ => tail(p, f, ws, s)), fs, g):
  (+b, (+e, _)) = h
  %Equal.sym(Nt.Res, Nt.Res.goto(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws), _ => tail(p, f, ws, s)), Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)), _ => tail(p, f, ws, s)), P.goto(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws), _ => tail(p, f, ws, s), b, e)) : Goes(_, fs, g)
  entered(p, f, ws, s, fs, g, h)

def named(+p: Nat, +x: Nt.Wd, +ws: P.Wds(), +s: Nt.State, +fs: P.Fs(), +g: P.Stop, h: Named(p, x, ws, s, fs, g)) -> Goes(Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), _ => tail(p, Name(Nt.Wd.fn(x)), ws, s)), fs, g):
  (+f, (a, +k)) = h
  %Equal.sym(Maybe<&2, Nt.Fn>, Nt.Wd.fn(x), Some{f}, a) : Goes(Nt.Res.goto(Nt.Fun.named(fs, _), List.length(&2, Nt.Wd, ws), y => tail(p, Name(_), ws, s)), fs, g)
  goto.at(p, f, ws, s, fs, g, k)

def in.need(+r: Nt.Res, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Data, -P: Nt.Res -> Data, h: P.In.need(r, g), next: @+w: Nt.Wd -> @+s: Nt.State -> g(w)(s) -> P(f(w)(s))) -> P(need(r, f)):
  (+w, (+s, (a, (b, i)))) = h
  %Equal.sym(Nt.Res, r, Nt.Res.ret{w, s}, a) : P(need(_, f))
  %Equal.sym(Maybe<&2, Bool>, Nt.Test.run(Nt.Test.none{}, w, w), Some{False{}}, b) : P(need.if(_, w, s, f))
  next(w)(s)(i)

# FACT: a run that passes g goes there from the first function that comes
def comes(n: Nat, c: Nt.Ins, +ls: P.Wds(), +s: Nt.State, +fs: P.Fs(), +g: P.Stop, h: P.Passes(n, c, ls, s, fs, g)) -> Goes(run(n, c, ls, s, fs), fs, g):
  match n c:
    case +n0 Nt.Ins.let{+e, +d}:
      P.in.word(Nt.State.exp(s, e, ls), w => run(n0, d, Nt.Wds.snoc(ls, w), s, fs), w => P.Passes(n0, d, Nt.Wds.snoc(ls, w), s, fs, g), r => Goes(r, fs, g), h, +w => k => comes(n0, d, Nt.Wds.snoc(ls, w), s, fs, g, k))
    case +n0 Nt.Ins.if{+o, +x, +y, +a, +b}:
      P.in.if(Nt.State.test(s, o, x, y, ls), u => run(n0, a, ls, s, fs), u => run(n0, b, ls, s, fs), u => P.Passes(n0, a, ls, s, fs, g), u => P.Passes(n0, b, ls, s, fs, g), r => Goes(r, fs, g), h, k => comes(n0, a, ls, s, fs, g, k), k => comes(n0, b, ls, s, fs, g, k))
    case +n0 Nt.Ins.cell{+t, +es, +d}:
      P.in.words(Nt.State.exps(s, es, ls), ws => Nt.Res.made(Nt.State.cell(s, t, ws), w => s2 => run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)), ws => P.In.made(Nt.State.cell(s, t, ws), w => s2 => P.Passes(n0, d, Nt.Wds.snoc(ls, w), s2, fs, g)), r => Goes(r, fs, g), h, +ws => k =>
        P.in.made(Nt.State.cell(s, t, ws), w => s2 => run(n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => P.Passes(n0, d, Nt.Wds.snoc(ls, w), s2, fs, g), r => Goes(r, fs, g), k, +w => +s2 => l => comes(n0, d, Nt.Wds.snoc(ls, w), s2, fs, g, l)))
    case +n0 Nt.Ins.store{+a, +i, +e, +d}:
      P.in.adr(Nt.Wd.plus(Nt.State.exp(s, a, ls), i), b => Nt.Res.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.store(s, b, w), s2 => run(n0, d, ls, s2, fs))), b => P.In.word(Nt.State.exp(s, e, ls), w => P.In.state(Nt.State.store(s, b, w), s2 => P.Passes(n0, d, ls, s2, fs, g))), r => Goes(r, fs, g), h, +b => k =>
        P.in.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.store(s, b, w), s2 => run(n0, d, ls, s2, fs)), w => P.In.state(Nt.State.store(s, b, w), s2 => P.Passes(n0, d, ls, s2, fs, g)), r => Goes(r, fs, g), k, +w => l =>
          P.in.state(Nt.State.store(s, b, w), s2 => run(n0, d, ls, s2, fs), s2 => P.Passes(n0, d, ls, s2, fs, g), r => Goes(r, fs, g), l, +s2 => m => comes(n0, d, ls, s2, fs, g, m))))
    case +n0 Nt.Ins.set{+i, +e, +d}:
      P.in.word(Nt.State.exp(s, e, ls), w => run(n0, d, ls, Nt.State.set(s, i, w), fs), w => P.Passes(n0, d, ls, Nt.State.set(s, i, w), fs, g), r => Goes(r, fs, g), h, +w => k => comes(n0, d, ls, Nt.State.set(s, i, w), fs, g, k))
    case +n0 Nt.Ins.put{+a, +x, +e, +d}:
      P.in.place(Nt.Wd.place(Nt.State.exp(s, a, ls), Nt.State.exp(s, x, ls)), q => Nt.Res.byte(Nt.State.exp(s, e, ls), b => Nt.Res.state(Nt.State.put(s, q, b), s2 => run(n0, d, ls, s2, fs))), q => P.In.byte(Nt.State.exp(s, e, ls), b => P.In.state(Nt.State.put(s, q, b), s2 => P.Passes(n0, d, ls, s2, fs, g))), r => Goes(r, fs, g), h, +q => k =>
        P.in.byte(Nt.State.exp(s, e, ls), b => Nt.Res.state(Nt.State.put(s, q, b), s2 => run(n0, d, ls, s2, fs)), b => P.In.state(Nt.State.put(s, q, b), s2 => P.Passes(n0, d, ls, s2, fs, g)), r => Goes(r, fs, g), k, +b => l =>
          P.in.state(Nt.State.put(s, q, b), s2 => run(n0, d, ls, s2, fs), s2 => P.Passes(n0, d, ls, s2, fs, g), r => Goes(r, fs, g), l, +s2 => m => comes(n0, d, ls, s2, fs, g, m))))
    case +n0 Nt.Ins.grow{+e, +d}:
      P.in.num(Nt.State.exp(s, e, ls), k0 => Nt.Res.made(Nt.State.grow(s, k0), w => s2 => run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)), k0 => P.In.made(Nt.State.grow(s, k0), w => s2 => P.Passes(n0, d, Nt.Wds.snoc(ls, w), s2, fs, g)), r => Goes(r, fs, g), h, +k0 => k =>
        P.in.made(Nt.State.grow(s, k0), w => s2 => run(n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => P.Passes(n0, d, Nt.Wds.snoc(ls, w), s2, fs, g), r => Goes(r, fs, g), k, +w => +s2 => l => comes(n0, d, Nt.Wds.snoc(ls, w), s2, fs, g, l)))
    case +n0 Nt.Ins.flat_grow{+e, +d}:
      P.in.num(Nt.State.exp(s, e, ls), k0 => Nt.Res.made(Nt.State.flat.grow(s, k0), w => s2 => run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)), k0 => P.In.made(Nt.State.flat.grow(s, k0), w => s2 => P.Passes(n0, d, Nt.Wds.snoc(ls, w), s2, fs, g)), r => Goes(r, fs, g), h, +k0 => k =>
        P.in.made(Nt.State.flat.grow(s, k0), w => s2 => run(n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => P.Passes(n0, d, Nt.Wds.snoc(ls, w), s2, fs, g), r => Goes(r, fs, g), k, +w => +s2 => l => comes(n0, d, Nt.Wds.snoc(ls, w), s2, fs, g, l)))
    case +n0 Nt.Ins.flat_get{+e, +d}:
      P.in.word(Nt.Flat.get(Nt.State.flat(s), Nt.State.exp(s, e, ls)), w => run(n0, d, Nt.Wds.snoc(ls, w), s, fs), w => P.Passes(n0, d, Nt.Wds.snoc(ls, w), s, fs, g), r => Goes(r, fs, g), h, +w => k => comes(n0, d, Nt.Wds.snoc(ls, w), s, fs, g, k))
    case +n0 Nt.Ins.flat_set{+a, +e, +d}:
      P.in.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), s2 => run(n0, d, ls, s2, fs)), w => P.In.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), s2 => P.Passes(n0, d, ls, s2, fs, g)), r => Goes(r, fs, g), h, +w => k =>
        P.in.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), s2 => run(n0, d, ls, s2, fs), s2 => P.Passes(n0, d, ls, s2, fs, g), r => Goes(r, fs, g), k, +s2 => l => comes(n0, d, ls, s2, fs, g, l)))
    case 0n Nt.Ins.call{+f, +es, +d}:
      Empty.absurd(Goes(run(0n, Nt.Ins.call{f, es, d}, ls, s, fs), fs, g), h)
    case 1n+(+p) Nt.Ins.call{+f, +es, +d}:
      P.in.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), +ws => P.In.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => P.In.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => P.Passes(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g))), r => Goes(r, fs, g), h, +ws => k =>
        P.in.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), b => P.In.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => P.Passes(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g)), r => Goes(r, fs, g), k, +b => l =>
          P.in.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => P.Passes(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g), r => Goes(r, fs, g), l, +w => +s2 => m => comes(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g, m))))
    case 0n Nt.Ins.fix{+o, +x, +y, +a, +f, +es, +d}:
      P.in.fix(Nt.State.test(s, o, x, y, ls), Nt.State.exp(s, a, ls), w => run(0n, d, Nt.Wds.snoc(ls, w), s, fs), u => Nt.Res.more{}, w => P.Passes(0n, d, Nt.Wds.snoc(ls, w), s, fs, g), u => Empty, r => Goes(r, fs, g), h, +w => k => comes(0n, d, Nt.Wds.snoc(ls, w), s, fs, g, k), k => Empty.absurd(Goes(Nt.Res.more{}, fs, g), k))
    case 1n+(+p) Nt.Ins.fix{+o, +x, +y, +a, +f, +es, +d}:
      P.in.fix(Nt.State.test(s, o, x, y, ls), Nt.State.exp(s, a, ls), w => run(1n+p, d, Nt.Wds.snoc(ls, w), s, fs),
        u => Nt.Res.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))), w => P.Passes(1n+p, d, Nt.Wds.snoc(ls, w), s, fs, g),
        u => P.In.words(Nt.State.exps(s, es, ls), +ws => P.In.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => P.In.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => P.Passes(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g)))), r => Goes(r, fs, g), h, +w => k => comes(1n+p, d, Nt.Wds.snoc(ls, w), s, fs, g, k), k0 =>
        P.in.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), +ws => P.In.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => P.In.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => P.Passes(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g))), r => Goes(r, fs, g), k0, +ws => k =>
          P.in.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), b => P.In.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => P.Passes(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g)), r => Goes(r, fs, g), k, +b => l =>
            in.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => P.Passes(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g), r => Goes(r, fs, g), l, +w => +s2 => m => comes(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs, g, m)))))
    case 0n Nt.Ins.jump{+f, +es}:
      Empty.absurd(Goes(run(0n, Nt.Ins.jump{f, es}, ls, s, fs), fs, g), h)
    case 1n+(+p) Nt.Ins.jump{+f, +es}:
      P.in.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)), _ => tail(p, f, ws, s)), +ws => Enter(p, f, ws, s, fs, g), r => Goes(r, fs, g), h, +ws => k => entered(p, f, ws, s, fs, g, k))
    case 0n Nt.Ins.goto{+i, +es}:
      Empty.absurd(Goes(run(0n, Nt.Ins.goto{i, es}, ls, s, fs), fs, g), h)
    case 1n+(+p) Nt.Ins.goto{+i, +es}:
      P.in.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.word(Nt.State.exp(s, i, ls), +x => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), _ => tail(p, Name(Nt.Wd.fn(x)), ws, s))), +ws => P.In.word(Nt.State.exp(s, i, ls), x => Named(p, x, ws, s, fs, g)), r => Goes(r, fs, g), h, +ws => k =>
        P.in.word(Nt.State.exp(s, i, ls), +x => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), _ => tail(p, Name(Nt.Wd.fn(x)), ws, s)), x => Named(p, x, ws, s, fs, g), r => Goes(r, fs, g), k, +x => l => named(p, x, ws, s, fs, g, l)))
    case 0n Nt.Ins.ret{+e}:
      Empty.absurd(Goes(run(0n, Nt.Ins.ret{e}, ls, s, fs), fs, g), h)
    case 1n+(+p) Nt.Ins.ret{+e}:
      Empty.absurd(Goes(run(1n+p, Nt.Ins.ret{e}, ls, s, fs), fs, g), h)
    case 0n Nt.Ins.trap{}:
      Empty.absurd(Goes(run(0n, Nt.Ins.trap{}, ls, s, fs), fs, g), h)
    case 1n+(+p) Nt.Ins.trap{}:
      Empty.absurd(Goes(run(1n+p, Nt.Ins.trap{}, ls, s, fs), fs, g), h)

# The result of the whole run
# ---------------------------

# what the function that comes gives, or what is there already
def Last.fun(+p: Nat, ws: P.Wds(), +s: Nt.State, +fs: P.Fs()) -> Nt.Res:
  match ws:
    case Con{Nt.Wd.fun{+f}, +us}:
      P.Fn.run(p, f, us, s, fs)
    case _:
      Nt.Res.wrong{}

def Last.word(ws: P.Wds(), s: Nt.State) -> Nt.Res:
  match ws:
    case Con{w, _}:
      Nt.Res.ret{w, s}
    case Nil{}:
      Nt.Res.wrong{}

def Last.at(n: Nat, ws: P.Wds(), +s: Nt.State, +fs: P.Fs()) -> Nt.Res:
  match n:
    case 0n:
      Last.word(ws, s)
    case 1n+(+p):
      Last.fun(p, ws, s, fs)

def Last(r: Nt.Res, +fs: P.Fs()) -> Nt.Res:
  match r:
    case Nt.Res.ret{Nt.Wd.flat{ws, n}, +s}:
      Last.at(n, ws, s, fs)
    case Nt.Res.trap{}:
      Nt.Res.trap{}
    case Nt.Res.more{}:
      Nt.Res.more{}
    case _:
      Nt.Res.wrong{}

# a is the whole run, r the one up to the first function
def Ends(+fs: P.Fs(), a: Nt.Res, r: Nt.Res) -> Data:
  {a == Last(r, fs) : Nt.Res}

def two.word(w: Maybe<&2, Nt.Wd>, -f: Nt.Wd -> Nt.Res, -g: Nt.Wd -> Nt.Res, +fs: P.Fs(), next: @+x: Nt.Wd -> Ends(fs, f(x), g(x))) -> Ends(fs, Nt.Res.word(w, f), Nt.Res.word(w, g)):
  match w:
    case Some{+x}:
      next(x)
    case None{}:
      {==}

def two.words(w: Maybe<&2, List<&2, Nt.Wd>>, -f: List<&2, Nt.Wd> -> Nt.Res, -g: List<&2, Nt.Wd> -> Nt.Res, +fs: P.Fs(), next: @+x: List<&2, Nt.Wd> -> Ends(fs, f(x), g(x))) -> Ends(fs, Nt.Res.words(w, f), Nt.Res.words(w, g)):
  match w:
    case Some{+x}:
      next(x)
    case None{}:
      {==}

def two.state(w: Maybe<&2, Nt.State>, -f: Nt.State -> Nt.Res, -g: Nt.State -> Nt.Res, +fs: P.Fs(), next: @+x: Nt.State -> Ends(fs, f(x), g(x))) -> Ends(fs, Nt.Res.state(w, f), Nt.Res.state(w, g)):
  match w:
    case Some{+x}:
      next(x)
    case None{}:
      {==}

def two.place(w: Maybe<&2, Nt.Place>, -f: Nt.Place -> Nt.Res, -g: Nt.Place -> Nt.Res, +fs: P.Fs(), next: @+x: Nt.Place -> Ends(fs, f(x), g(x))) -> Ends(fs, Nt.Res.place(w, f), Nt.Res.place(w, g)):
  match w:
    case Some{+x}:
      next(x)
    case None{}:
      {==}

def two.adr(w: Maybe<&2, Nat>, -f: Nat -> Nt.Res, -g: Nat -> Nt.Res, +fs: P.Fs(), next: @+x: Nat -> Ends(fs, f(x), g(x))) -> Ends(fs, Nt.Res.adr(w, f), Nt.Res.adr(w, g)):
  match w:
    case Some{+x}:
      next(x)
    case None{}:
      {==}

def two.code(w: Maybe<&2, Nt.Ins>, -f: Nt.Ins -> Nt.Res, -g: Nt.Ins -> Nt.Res, +fs: P.Fs(), next: @+x: Nt.Ins -> Ends(fs, f(x), g(x))) -> Ends(fs, Nt.Res.code(w, f), Nt.Res.code(w, g)):
  match w:
    case Some{+x}:
      next(x)
    case None{}:
      {==}

def two.made(r: Nt.Made, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, +fs: P.Fs(), next: @+w: Nt.Wd -> @+s: Nt.State -> Ends(fs, f(w)(s), g(w)(s))) -> Ends(fs, Nt.Res.made(r, f), Nt.Res.made(r, g)):
  match r:
    case Nt.Made{+w, +s}:
      next(w)(s)
    case Nt.Made.wrong{}:
      {==}

def two.then(r: Nt.Res, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, +fs: P.Fs(), next: @+w: Nt.Wd -> @+s: Nt.State -> Ends(fs, f(w)(s), g(w)(s))) -> Ends(fs, Nt.Res.then(r, f), Nt.Res.then(r, g)):
  match r:
    case Nt.Res.ret{+w, +s}:
      next(w)(s)
    case Nt.Res.trap{}:
      {==}
    case Nt.Res.wrong{}:
      {==}
    case Nt.Res.more{}:
      {==}

def two.need.if(b: Maybe<&2, Bool>, +w: Nt.Wd, +s: Nt.State, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, +fs: P.Fs(), next: Ends(fs, f(w)(s), g(w)(s))) -> Ends(fs, Nt.Res.need.if(b, w, s, f), need.if(b, w, s, g)):
  match b:
    case Some{True{}}:
      {==}
    case Some{False{}}:
      next
    case None{}:
      {==}

def two.need(r: Nt.Res, -f: Nt.Wd -> Nt.State -> Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, +fs: P.Fs(), next: @+w: Nt.Wd -> @+s: Nt.State -> Ends(fs, f(w)(s), g(w)(s))) -> Ends(fs, Nt.Res.need(r, f), need(r, g)):
  match r:
    case Nt.Res.ret{+w, +s}:
      two.need.if(Nt.Test.run(Nt.Test.none{}, w, w), w, s, f, g, fs, next(w)(s))
    case Nt.Res.trap{}:
      {==}
    case Nt.Res.wrong{}:
      {==}
    case Nt.Res.more{}:
      {==}

def two.if(b: Maybe<&2, Bool>, -f: Unit -> Nt.Res, -g: Unit -> Nt.Res, -F: Unit -> Nt.Res, -G: Unit -> Nt.Res, +fs: P.Fs(), yes: Ends(fs, f(Unit{}), F(Unit{})), no: Ends(fs, g(Unit{}), G(Unit{}))) -> Ends(fs, Nt.Res.if(b, f, g), Nt.Res.if(b, F, G)):
  match b:
    case Some{True{}}:
      yes
    case Some{False{}}:
      no
    case None{}:
      {==}

def two.fix(b: Maybe<&2, Bool>, w: Maybe<&2, Nt.Wd>, -f: Nt.Wd -> Nt.Res, -g: Unit -> Nt.Res, -F: Nt.Wd -> Nt.Res, -G: Unit -> Nt.Res, +fs: P.Fs(), yes: @+x: Nt.Wd -> Ends(fs, f(x), F(x)), no: Ends(fs, g(Unit{}), G(Unit{}))) -> Ends(fs, Nt.Res.fix(b, w, f, g), Nt.Res.fix(b, w, F, G)):
  match b:
    case Some{True{}}:
      two.word(w, f, F, fs, yes)
    case Some{False{}}:
      no
    case None{}:
      {==}

def two.num(w: Maybe<&2, Nt.Wd>, -f: Nat -> Nt.Res, -g: Nat -> Nt.Res, +fs: P.Fs(), next: @+x: Nat -> Ends(fs, f(x), g(x))) -> Ends(fs, Nt.Res.num(w, f), Nt.Res.num(w, g)):
  match w:
    case Some{Nt.Wd.num{+x}}:
      next(x)
    case Some{Nt.Wd.ptr{_, _, _, _}}:
      {==}
    case Some{Nt.Wd.ctor{_}}:
      {==}
    case Some{Nt.Wd.odd{_}}:
      {==}
    case Some{Nt.Wd.lab{_}}:
      {==}
    case Some{Nt.Wd.rfl{}}:
      {==}
    case Some{Nt.Wd.opq{}}:
      {==}
    case Some{Nt.Wd.nil{}}:
      {==}
    case Some{Nt.Wd.nat{_}}:
      {==}
    case Some{Nt.Wd.word{_, _}}:
      {==}
    case Some{Nt.Wd.u32{_}}:
      {==}
    case Some{Nt.Wd.fun{_}}:
      {==}
    case Some{Nt.Wd.exp{_}}:
      {==}
    case Some{Nt.Wd.none{}}:
      {==}
    case Some{Nt.Wd.hdr{_, _}}:
      {==}
    case Some{Nt.Wd.fwd{_}}:
      {==}
    case Some{Nt.Wd.adr{_}}:
      {==}
    case Some{Nt.Wd.arr{_, _, _, _}}:
      {==}
    case Some{Nt.Wd.flat{_, _}}:
      {==}
    case Some{Nt.Wd.slot{_, _}}:
      {==}
    case Some{Nt.Wd.raw{_}}:
      {==}
    case None{}:
      {==}

def two.byte.n(n: Nat, +b: Word(n), -f: Word(8n) -> Nt.Res, -g: Word(8n) -> Nt.Res, +fs: P.Fs(), next: @+x: Word(8n) -> Ends(fs, f(x), g(x))) -> Ends(fs, Nt.Res.byte(Some{Nt.Wd.word{n, b}}, f), Nt.Res.byte(Some{Nt.Wd.word{n, b}}, g)):
  match n b:
    case 0n _:
      {==}
    case 1n _:
      {==}
    case 2n _:
      {==}
    case 3n _:
      {==}
    case 4n _:
      {==}
    case 5n _:
      {==}
    case 6n _:
      {==}
    case 7n _:
      {==}
    case 8n +b0:
      next(b0)
    case 9n+_ _:
      {==}

def two.byte(w: Maybe<&2, Nt.Wd>, -f: Word(8n) -> Nt.Res, -g: Word(8n) -> Nt.Res, +fs: P.Fs(), next: @+x: Word(8n) -> Ends(fs, f(x), g(x))) -> Ends(fs, Nt.Res.byte(w, f), Nt.Res.byte(w, g)):
  match w:
    case Some{Nt.Wd.word{+n, +b}}:
      two.byte.n(n, b, f, g, fs, next)
    case Some{Nt.Wd.ptr{_, _, _, _}}:
      {==}
    case Some{Nt.Wd.ctor{_}}:
      {==}
    case Some{Nt.Wd.odd{_}}:
      {==}
    case Some{Nt.Wd.lab{_}}:
      {==}
    case Some{Nt.Wd.rfl{}}:
      {==}
    case Some{Nt.Wd.opq{}}:
      {==}
    case Some{Nt.Wd.nil{}}:
      {==}
    case Some{Nt.Wd.nat{_}}:
      {==}
    case Some{Nt.Wd.u32{_}}:
      {==}
    case Some{Nt.Wd.fun{_}}:
      {==}
    case Some{Nt.Wd.exp{_}}:
      {==}
    case Some{Nt.Wd.none{}}:
      {==}
    case Some{Nt.Wd.hdr{_, _}}:
      {==}
    case Some{Nt.Wd.fwd{_}}:
      {==}
    case Some{Nt.Wd.adr{_}}:
      {==}
    case Some{Nt.Wd.num{_}}:
      {==}
    case Some{Nt.Wd.arr{_, _, _, _}}:
      {==}
    case Some{Nt.Wd.flat{_, _}}:
      {==}
    case Some{Nt.Wd.slot{_, _}}:
      {==}
    case Some{Nt.Wd.raw{_}}:
      {==}
    case None{}:
      {==}

def last.goto.if(ok: Bool, +c: Nt.Ins, +p: Nat, +f: Nt.Fn, +ws: P.Wds(), +s: Nt.State, +fs: P.Fs(), +e: {Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)) == Nt.Fun.code.if(ok, c) : Maybe<&2, Nt.Ins>}) -> Ends(fs, Nt.Res.goto.if(ok, c, b => Nt.Ins.run(p, b, ws, s, fs)), Nt.Res.goto.if(ok, c, _ => tail(p, f, ws, s))):
  match ok:
    case True{}:
      %Equal.sym(Maybe<&2, Nt.Ins>, Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)), Some{c}, e) : {Nt.Ins.run(p, c, ws, s, fs) == Nt.Res.code(_, b => Nt.Ins.run(p, b, ws, s, fs)) : Nt.Res}
      {==}
    case False{}:
      {==}

def last.goto.at(d: Maybe<&2, Nt.Fun>, +p: Nat, +f: Nt.Fn, +ws: P.Wds(), +s: Nt.State, +fs: P.Fs(), +e: {Nt.Fun.find(fs, f) == d : Maybe<&2, Nt.Fun>}) -> Ends(fs, Nt.Res.goto(d, List.length(&2, Nt.Wd, ws), b => Nt.Ins.run(p, b, ws, s, fs)), Nt.Res.goto(d, List.length(&2, Nt.Wd, ws), _ => tail(p, f, ws, s))):
  match d:
    case Some{Nt.Fun{+n, +m, +c}}:
      last.goto.if(Nat.is_eq(m, List.length(&2, Nt.Wd, ws)), c, p, f, ws, s, fs, Equal.cong(Maybe<&2, Nt.Fun>, Maybe<&2, Nt.Ins>, x => Nt.Fun.code(x, List.length(&2, Nt.Wd, ws)), Nt.Fun.find(fs, f), Some{Nt.Fun{n, m, c}}, e))
    case None{}:
      {==}

def last.goto(x: Maybe<&2, Nt.Fn>, +p: Nat, +ws: P.Wds(), +s: Nt.State, +fs: P.Fs()) -> Ends(fs, Nt.Res.goto(Nt.Fun.named(fs, x), List.length(&2, Nt.Wd, ws), b => Nt.Ins.run(p, b, ws, s, fs)), Nt.Res.goto(Nt.Fun.named(fs, x), List.length(&2, Nt.Wd, ws), _ => tail(p, Name(x), ws, s))):
  match x:
    case Some{+f}:
      last.goto.at(Nt.Fun.find(fs, f), p, f, ws, s, fs, {==})
    case None{}:
      {==}

def last.jump(c: Maybe<&2, Nt.Ins>, +p: Nat, +f: Nt.Fn, +ws: P.Wds(), +s: Nt.State, +fs: P.Fs(), +e: {Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)) == c : Maybe<&2, Nt.Ins>}) -> Ends(fs, Nt.Res.code(c, b => Nt.Ins.run(p, b, ws, s, fs)), Nt.Res.code(c, _ => tail(p, f, ws, s))):
  match c:
    case Some{+b}:
      %Equal.sym(Maybe<&2, Nt.Ins>, Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)), Some{b}, e) : {Nt.Ins.run(p, b, ws, s, fs) == Nt.Res.code(_, y => Nt.Ins.run(p, y, ws, s, fs)) : Nt.Res}
      {==}
    case None{}:
      {==}

# FACT: a run is the one up to the first function that comes, and then this function
def last(n: Nat, c: Nt.Ins, +ls: P.Wds(), +s: Nt.State, +fs: P.Fs()) -> Ends(fs, Nt.Ins.run(n, c, ls, s, fs), run(n, c, ls, s, fs)):
  match n c:
    case +n0 Nt.Ins.let{+e, +d}:
      two.word(Nt.State.exp(s, e, ls), w => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s, fs), w => run(n0, d, Nt.Wds.snoc(ls, w), s, fs), fs, +w => last(n0, d, Nt.Wds.snoc(ls, w), s, fs))
    case +n0 Nt.Ins.if{+o, +x, +y, +a, +b}:
      two.if(Nt.State.test(s, o, x, y, ls), _ => Nt.Ins.run(n0, a, ls, s, fs), _ => Nt.Ins.run(n0, b, ls, s, fs), _ => run(n0, a, ls, s, fs), _ => run(n0, b, ls, s, fs), fs, last(n0, a, ls, s, fs), last(n0, b, ls, s, fs))
    case +n0 Nt.Ins.cell{+t, +es, +d}:
      two.words(Nt.State.exps(s, es, ls), ws => Nt.Res.made(Nt.State.cell(s, t, ws), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)), ws => Nt.Res.made(Nt.State.cell(s, t, ws), w => s2 => run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)), fs, +ws => two.made(Nt.State.cell(s, t, ws), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => run(n0, d, Nt.Wds.snoc(ls, w), s2, fs), fs, +w => +s2 => last(n0, d, Nt.Wds.snoc(ls, w), s2, fs)))
    case +n0 Nt.Ins.store{+a, +i, +e, +d}:
      two.adr(Nt.Wd.plus(Nt.State.exp(s, a, ls), i), b => Nt.Res.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.store(s, b, w), s2 => Nt.Ins.run(n0, d, ls, s2, fs))), b => Nt.Res.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.store(s, b, w), s2 => run(n0, d, ls, s2, fs))), fs, +b => two.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.store(s, b, w), s2 => Nt.Ins.run(n0, d, ls, s2, fs)), w => Nt.Res.state(Nt.State.store(s, b, w), s2 => run(n0, d, ls, s2, fs)), fs, +w => two.state(Nt.State.store(s, b, w), s2 => Nt.Ins.run(n0, d, ls, s2, fs), s2 => run(n0, d, ls, s2, fs), fs, +s2 => last(n0, d, ls, s2, fs))))
    case +n0 Nt.Ins.set{+i, +e, +d}:
      two.word(Nt.State.exp(s, e, ls), w => Nt.Ins.run(n0, d, ls, Nt.State.set(s, i, w), fs), w => run(n0, d, ls, Nt.State.set(s, i, w), fs), fs, +w => last(n0, d, ls, Nt.State.set(s, i, w), fs))
    case +n0 Nt.Ins.put{+a, +x, +e, +d}:
      two.place(Nt.Wd.place(Nt.State.exp(s, a, ls), Nt.State.exp(s, x, ls)), q => Nt.Res.byte(Nt.State.exp(s, e, ls), b => Nt.Res.state(Nt.State.put(s, q, b), s2 => Nt.Ins.run(n0, d, ls, s2, fs))), q => Nt.Res.byte(Nt.State.exp(s, e, ls), b => Nt.Res.state(Nt.State.put(s, q, b), s2 => run(n0, d, ls, s2, fs))), fs, +q => two.byte(Nt.State.exp(s, e, ls), b => Nt.Res.state(Nt.State.put(s, q, b), s2 => Nt.Ins.run(n0, d, ls, s2, fs)), b => Nt.Res.state(Nt.State.put(s, q, b), s2 => run(n0, d, ls, s2, fs)), fs, +b => two.state(Nt.State.put(s, q, b), s2 => Nt.Ins.run(n0, d, ls, s2, fs), s2 => run(n0, d, ls, s2, fs), fs, +s2 => last(n0, d, ls, s2, fs))))
    case +n0 Nt.Ins.grow{+e, +d}:
      two.num(Nt.State.exp(s, e, ls), k => Nt.Res.made(Nt.State.grow(s, k), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)), k => Nt.Res.made(Nt.State.grow(s, k), w => s2 => run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)), fs, +k => two.made(Nt.State.grow(s, k), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => run(n0, d, Nt.Wds.snoc(ls, w), s2, fs), fs, +w => +s2 => last(n0, d, Nt.Wds.snoc(ls, w), s2, fs)))
    case +n0 Nt.Ins.flat_grow{+e, +d}:
      two.num(Nt.State.exp(s, e, ls), k => Nt.Res.made(Nt.State.flat.grow(s, k), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)), k => Nt.Res.made(Nt.State.flat.grow(s, k), w => s2 => run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)), fs, +k => two.made(Nt.State.flat.grow(s, k), w => s2 => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => run(n0, d, Nt.Wds.snoc(ls, w), s2, fs), fs, +w => +s2 => last(n0, d, Nt.Wds.snoc(ls, w), s2, fs)))
    case +n0 Nt.Ins.flat_get{+e, +d}:
      two.word(Nt.Flat.get(Nt.State.flat(s), Nt.State.exp(s, e, ls)), w => Nt.Ins.run(n0, d, Nt.Wds.snoc(ls, w), s, fs), w => run(n0, d, Nt.Wds.snoc(ls, w), s, fs), fs, +w => last(n0, d, Nt.Wds.snoc(ls, w), s, fs))
    case +n0 Nt.Ins.flat_set{+a, +e, +d}:
      two.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), s2 => Nt.Ins.run(n0, d, ls, s2, fs)), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), s2 => run(n0, d, ls, s2, fs)), fs, +w => two.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), s2 => Nt.Ins.run(n0, d, ls, s2, fs), s2 => run(n0, d, ls, s2, fs), fs, +s2 => last(n0, d, ls, s2, fs)))
    case 0n Nt.Ins.call{+f, +es, +d}:
      {==}
    case 1n+(+p) Nt.Ins.call{+f, +es, +d}:
      two.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), fs, +ws => two.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), b => Nt.Res.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), fs, +b => two.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), fs, +w => +s2 => last(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))))
    case 0n Nt.Ins.fix{+o, +x, +y, +a, +f, +es, +d}:
      two.fix(Nt.State.test(s, o, x, y, ls), Nt.State.exp(s, a, ls), w => Nt.Ins.run(0n, d, Nt.Wds.snoc(ls, w), s, fs), _ => Nt.Res.more{}, w => run(0n, d, Nt.Wds.snoc(ls, w), s, fs), _ => Nt.Res.more{}, fs, +w => last(0n, d, Nt.Wds.snoc(ls, w), s, fs), {==})
    case 1n+(+p) Nt.Ins.fix{+o, +x, +y, +a, +f, +es, +d}:
      two.fix(Nt.State.test(s, o, x, y, ls), Nt.State.exp(s, a, ls), w => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s, fs), _ => Nt.Res.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))), w => run(1n+p, d, Nt.Wds.snoc(ls, w), s, fs), _ => Nt.Res.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))), fs, +w => last(1n+p, d, Nt.Wds.snoc(ls, w), s, fs), two.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), fs, +ws => two.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), b => need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), fs, +b => two.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => Nt.Ins.run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), w => s2 => run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), fs, +w => +s2 => last(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))))
    case 0n Nt.Ins.jump{+f, +es}:
      {==}
    case 1n+(+p) Nt.Ins.jump{+f, +es}:
      two.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)), b => Nt.Ins.run(p, b, ws, s, fs)), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)), _ => tail(p, f, ws, s)), fs, +ws => last.jump(Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)), p, f, ws, s, fs, {==}))
    case 0n Nt.Ins.goto{+i, +es}:
      {==}
    case 1n+(+p) Nt.Ins.goto{+i, +es}:
      two.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.word(Nt.State.exp(s, i, ls), +x => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Nt.Ins.run(p, b, ws, s, fs))), +ws => Nt.Res.word(Nt.State.exp(s, i, ls), +x => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), _ => tail(p, Name(Nt.Wd.fn(x)), ws, s))), fs, +ws => two.word(Nt.State.exp(s, i, ls), +x => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), b => Nt.Ins.run(p, b, ws, s, fs)), +x => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), _ => tail(p, Name(Nt.Wd.fn(x)), ws, s)), fs, +x => last.goto(Nt.Wd.fn(x), p, ws, s, fs)))
    case 0n Nt.Ins.ret{+e}:
      two.word(Nt.State.exp(s, e, ls), w => Nt.Res.ret{w, s}, w => done(w, s), fs, +w => {==})
    case 0n Nt.Ins.trap{}:
      {==}
    case 1n+_ Nt.Ins.ret{+e}:
      two.word(Nt.State.exp(s, e, ls), w => Nt.Res.ret{w, s}, w => done(w, s), fs, +w => {==})
    case 1n+_ Nt.Ins.trap{}:
      {==}

# The steps that are left
# -----------------------

# a run of n steps goes on with a function: then this took one step
def Left.at(m: Nat, +n: Nat) -> Data:
  match m:
    case 0n:
      Unit
    case 1n+(+p):
      {n == 1n+p : Nat}

def Left(+n: Nat, r: Nt.Res) -> Data:
  match r:
    case Nt.Res.ret{Nt.Wd.flat{_, m}, _}:
      Left.at(m, n)
    case _:
      Unit

def all.word(w: Maybe<&2, Nt.Wd>, -g: Nt.Wd -> Nt.Res, +n: Nat, next: @+x: Nt.Wd -> Left(n, g(x))) -> Left(n, Nt.Res.word(w, g)):
  match w:
    case Some{+x}:
      next(x)
    case None{}:
      Unit{}

def all.words(w: Maybe<&2, List<&2, Nt.Wd>>, -g: List<&2, Nt.Wd> -> Nt.Res, +n: Nat, next: @+x: List<&2, Nt.Wd> -> Left(n, g(x))) -> Left(n, Nt.Res.words(w, g)):
  match w:
    case Some{+x}:
      next(x)
    case None{}:
      Unit{}

def all.state(w: Maybe<&2, Nt.State>, -g: Nt.State -> Nt.Res, +n: Nat, next: @+x: Nt.State -> Left(n, g(x))) -> Left(n, Nt.Res.state(w, g)):
  match w:
    case Some{+x}:
      next(x)
    case None{}:
      Unit{}

def all.place(w: Maybe<&2, Nt.Place>, -g: Nt.Place -> Nt.Res, +n: Nat, next: @+x: Nt.Place -> Left(n, g(x))) -> Left(n, Nt.Res.place(w, g)):
  match w:
    case Some{+x}:
      next(x)
    case None{}:
      Unit{}

def all.adr(w: Maybe<&2, Nat>, -g: Nat -> Nt.Res, +n: Nat, next: @+x: Nat -> Left(n, g(x))) -> Left(n, Nt.Res.adr(w, g)):
  match w:
    case Some{+x}:
      next(x)
    case None{}:
      Unit{}

def all.code(w: Maybe<&2, Nt.Ins>, -g: Nt.Ins -> Nt.Res, +n: Nat, next: @+x: Nt.Ins -> Left(n, g(x))) -> Left(n, Nt.Res.code(w, g)):
  match w:
    case Some{+x}:
      next(x)
    case None{}:
      Unit{}

def all.made(r: Nt.Made, -g: Nt.Wd -> Nt.State -> Nt.Res, +n: Nat, next: @+w: Nt.Wd -> @+s: Nt.State -> Left(n, g(w)(s))) -> Left(n, Nt.Res.made(r, g)):
  match r:
    case Nt.Made{+w, +s}:
      next(w)(s)
    case Nt.Made.wrong{}:
      Unit{}

def all.then(r: Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, +n: Nat, next: @+w: Nt.Wd -> @+s: Nt.State -> Left(n, g(w)(s))) -> Left(n, Nt.Res.then(r, g)):
  match r:
    case Nt.Res.ret{+w, +s}:
      next(w)(s)
    case Nt.Res.trap{}:
      Unit{}
    case Nt.Res.wrong{}:
      Unit{}
    case Nt.Res.more{}:
      Unit{}

def all.need.if(b: Maybe<&2, Bool>, +w: Nt.Wd, +s: Nt.State, -g: Nt.Wd -> Nt.State -> Nt.Res, +n: Nat, next: Left(n, g(w)(s))) -> Left(n, need.if(b, w, s, g)):
  match b:
    case Some{True{}}:
      Unit{}
    case Some{False{}}:
      next
    case None{}:
      Unit{}

def all.need(r: Nt.Res, -g: Nt.Wd -> Nt.State -> Nt.Res, +n: Nat, next: @+w: Nt.Wd -> @+s: Nt.State -> Left(n, g(w)(s))) -> Left(n, need(r, g)):
  match r:
    case Nt.Res.ret{+w, +s}:
      all.need.if(Nt.Test.run(Nt.Test.none{}, w, w), w, s, g, n, next(w)(s))
    case Nt.Res.trap{}:
      Unit{}
    case Nt.Res.wrong{}:
      Unit{}
    case Nt.Res.more{}:
      Unit{}

def all.if(b: Maybe<&2, Bool>, -F: Unit -> Nt.Res, -G: Unit -> Nt.Res, +n: Nat, yes: Left(n, F(Unit{})), no: Left(n, G(Unit{}))) -> Left(n, Nt.Res.if(b, F, G)):
  match b:
    case Some{True{}}:
      yes
    case Some{False{}}:
      no
    case None{}:
      Unit{}

def all.fix(b: Maybe<&2, Bool>, w: Maybe<&2, Nt.Wd>, -F: Nt.Wd -> Nt.Res, -G: Unit -> Nt.Res, +n: Nat, yes: @+x: Nt.Wd -> Left(n, F(x)), no: Left(n, G(Unit{}))) -> Left(n, Nt.Res.fix(b, w, F, G)):
  match b:
    case Some{True{}}:
      all.word(w, F, n, yes)
    case Some{False{}}:
      no
    case None{}:
      Unit{}

def all.num(w: Maybe<&2, Nt.Wd>, -g: Nat -> Nt.Res, +n: Nat, next: @+x: Nat -> Left(n, g(x))) -> Left(n, Nt.Res.num(w, g)):
  match w:
    case Some{Nt.Wd.num{+x}}:
      next(x)
    case Some{Nt.Wd.ptr{_, _, _, _}}:
      Unit{}
    case Some{Nt.Wd.ctor{_}}:
      Unit{}
    case Some{Nt.Wd.odd{_}}:
      Unit{}
    case Some{Nt.Wd.lab{_}}:
      Unit{}
    case Some{Nt.Wd.rfl{}}:
      Unit{}
    case Some{Nt.Wd.opq{}}:
      Unit{}
    case Some{Nt.Wd.nil{}}:
      Unit{}
    case Some{Nt.Wd.nat{_}}:
      Unit{}
    case Some{Nt.Wd.word{_, _}}:
      Unit{}
    case Some{Nt.Wd.u32{_}}:
      Unit{}
    case Some{Nt.Wd.fun{_}}:
      Unit{}
    case Some{Nt.Wd.exp{_}}:
      Unit{}
    case Some{Nt.Wd.none{}}:
      Unit{}
    case Some{Nt.Wd.hdr{_, _}}:
      Unit{}
    case Some{Nt.Wd.fwd{_}}:
      Unit{}
    case Some{Nt.Wd.adr{_}}:
      Unit{}
    case Some{Nt.Wd.arr{_, _, _, _}}:
      Unit{}
    case Some{Nt.Wd.flat{_, _}}:
      Unit{}
    case Some{Nt.Wd.slot{_, _}}:
      Unit{}
    case Some{Nt.Wd.raw{_}}:
      Unit{}
    case None{}:
      Unit{}

def all.byte.n(n: Nat, +b: Word(n), -g: Word(8n) -> Nt.Res, +n0: Nat, next: @+x: Word(8n) -> Left(n0, g(x))) -> Left(n0, Nt.Res.byte(Some{Nt.Wd.word{n, b}}, g)):
  match n b:
    case 0n _:
      Unit{}
    case 1n _:
      Unit{}
    case 2n _:
      Unit{}
    case 3n _:
      Unit{}
    case 4n _:
      Unit{}
    case 5n _:
      Unit{}
    case 6n _:
      Unit{}
    case 7n _:
      Unit{}
    case 8n +b0:
      next(b0)
    case 9n+_ _:
      Unit{}

def all.byte(w: Maybe<&2, Nt.Wd>, -g: Word(8n) -> Nt.Res, +n: Nat, next: @+x: Word(8n) -> Left(n, g(x))) -> Left(n, Nt.Res.byte(w, g)):
  match w:
    case Some{Nt.Wd.word{+k, +b}}:
      all.byte.n(k, b, g, n, next)
    case Some{Nt.Wd.ptr{_, _, _, _}}:
      Unit{}
    case Some{Nt.Wd.ctor{_}}:
      Unit{}
    case Some{Nt.Wd.odd{_}}:
      Unit{}
    case Some{Nt.Wd.lab{_}}:
      Unit{}
    case Some{Nt.Wd.rfl{}}:
      Unit{}
    case Some{Nt.Wd.opq{}}:
      Unit{}
    case Some{Nt.Wd.nil{}}:
      Unit{}
    case Some{Nt.Wd.nat{_}}:
      Unit{}
    case Some{Nt.Wd.u32{_}}:
      Unit{}
    case Some{Nt.Wd.fun{_}}:
      Unit{}
    case Some{Nt.Wd.exp{_}}:
      Unit{}
    case Some{Nt.Wd.none{}}:
      Unit{}
    case Some{Nt.Wd.hdr{_, _}}:
      Unit{}
    case Some{Nt.Wd.fwd{_}}:
      Unit{}
    case Some{Nt.Wd.adr{_}}:
      Unit{}
    case Some{Nt.Wd.num{_}}:
      Unit{}
    case Some{Nt.Wd.arr{_, _, _, _}}:
      Unit{}
    case Some{Nt.Wd.flat{_, _}}:
      Unit{}
    case Some{Nt.Wd.slot{_, _}}:
      Unit{}
    case Some{Nt.Wd.raw{_}}:
      Unit{}
    case None{}:
      Unit{}

def left.jump(c: Maybe<&2, Nt.Ins>, +p: Nat, +f: Nt.Fn, +ws: P.Wds(), +s: Nt.State) -> Left(1n+p, Nt.Res.code(c, _ => tail(p, f, ws, s))):
  match c:
    case Some{_}:
      {==}
    case None{}:
      Unit{}

def left.goto.if(ok: Bool, +c: Nt.Ins, +p: Nat, +f: Nt.Fn, +ws: P.Wds(), +s: Nt.State) -> Left(1n+p, Nt.Res.goto.if(ok, c, _ => tail(p, f, ws, s))):
  match ok:
    case True{}:
      {==}
    case False{}:
      Unit{}

def left.goto(d: Maybe<&2, Nt.Fun>, +k: Nat, +p: Nat, +f: Nt.Fn, +ws: P.Wds(), +s: Nt.State) -> Left(1n+p, Nt.Res.goto(d, k, _ => tail(p, f, ws, s))):
  match d:
    case Some{Nt.Fun{_, +m, +c}}:
      left.goto.if(Nat.is_eq(m, k), c, p, f, ws, s)
    case None{}:
      Unit{}

# FACT: the function that comes has all steps but one
def left(n: Nat, c: Nt.Ins, +ls: P.Wds(), +s: Nt.State, +fs: P.Fs()) -> Left(n, run(n, c, ls, s, fs)):
  match n c:
    case +n0 Nt.Ins.let{+e, +d}:
      all.word(Nt.State.exp(s, e, ls), w => run(n0, d, Nt.Wds.snoc(ls, w), s, fs), n0, +w => left(n0, d, Nt.Wds.snoc(ls, w), s, fs))
    case +n0 Nt.Ins.if{+o, +x, +y, +a, +b}:
      all.if(Nt.State.test(s, o, x, y, ls), _ => run(n0, a, ls, s, fs), _ => run(n0, b, ls, s, fs), n0, left(n0, a, ls, s, fs), left(n0, b, ls, s, fs))
    case +n0 Nt.Ins.cell{+t, +es, +d}:
      all.words(Nt.State.exps(s, es, ls), ws => Nt.Res.made(Nt.State.cell(s, t, ws), w => s2 => run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)), n0, +ws => all.made(Nt.State.cell(s, t, ws), w => s2 => run(n0, d, Nt.Wds.snoc(ls, w), s2, fs), n0, +w => +s2 => left(n0, d, Nt.Wds.snoc(ls, w), s2, fs)))
    case +n0 Nt.Ins.store{+a, +i, +e, +d}:
      all.adr(Nt.Wd.plus(Nt.State.exp(s, a, ls), i), b => Nt.Res.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.store(s, b, w), s2 => run(n0, d, ls, s2, fs))), n0, +b => all.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.store(s, b, w), s2 => run(n0, d, ls, s2, fs)), n0, +w => all.state(Nt.State.store(s, b, w), s2 => run(n0, d, ls, s2, fs), n0, +s2 => left(n0, d, ls, s2, fs))))
    case +n0 Nt.Ins.set{+i, +e, +d}:
      all.word(Nt.State.exp(s, e, ls), w => run(n0, d, ls, Nt.State.set(s, i, w), fs), n0, +w => left(n0, d, ls, Nt.State.set(s, i, w), fs))
    case +n0 Nt.Ins.put{+a, +x, +e, +d}:
      all.place(Nt.Wd.place(Nt.State.exp(s, a, ls), Nt.State.exp(s, x, ls)), q => Nt.Res.byte(Nt.State.exp(s, e, ls), b => Nt.Res.state(Nt.State.put(s, q, b), s2 => run(n0, d, ls, s2, fs))), n0, +q => all.byte(Nt.State.exp(s, e, ls), b => Nt.Res.state(Nt.State.put(s, q, b), s2 => run(n0, d, ls, s2, fs)), n0, +b => all.state(Nt.State.put(s, q, b), s2 => run(n0, d, ls, s2, fs), n0, +s2 => left(n0, d, ls, s2, fs))))
    case +n0 Nt.Ins.grow{+e, +d}:
      all.num(Nt.State.exp(s, e, ls), k => Nt.Res.made(Nt.State.grow(s, k), w => s2 => run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)), n0, +k => all.made(Nt.State.grow(s, k), w => s2 => run(n0, d, Nt.Wds.snoc(ls, w), s2, fs), n0, +w => +s2 => left(n0, d, Nt.Wds.snoc(ls, w), s2, fs)))
    case +n0 Nt.Ins.flat_grow{+e, +d}:
      all.num(Nt.State.exp(s, e, ls), k => Nt.Res.made(Nt.State.flat.grow(s, k), w => s2 => run(n0, d, Nt.Wds.snoc(ls, w), s2, fs)), n0, +k => all.made(Nt.State.flat.grow(s, k), w => s2 => run(n0, d, Nt.Wds.snoc(ls, w), s2, fs), n0, +w => +s2 => left(n0, d, Nt.Wds.snoc(ls, w), s2, fs)))
    case +n0 Nt.Ins.flat_get{+e, +d}:
      all.word(Nt.Flat.get(Nt.State.flat(s), Nt.State.exp(s, e, ls)), w => run(n0, d, Nt.Wds.snoc(ls, w), s, fs), n0, +w => left(n0, d, Nt.Wds.snoc(ls, w), s, fs))
    case +n0 Nt.Ins.flat_set{+a, +e, +d}:
      all.word(Nt.State.exp(s, e, ls), w => Nt.Res.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), s2 => run(n0, d, ls, s2, fs)), n0, +w => all.state(Nt.State.flat.of(Nt.Flat.set(Nt.State.flat(s), Nt.State.exp(s, a, ls), w), s), s2 => run(n0, d, ls, s2, fs), n0, +s2 => left(n0, d, ls, s2, fs)))
    case 0n Nt.Ins.call{+f, +es, +d}:
      Unit{}
    case 1n+(+p) Nt.Ins.call{+f, +es, +d}:
      all.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), 1n+p, +ws => all.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => Nt.Res.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), 1n+p, +b => all.then(Nt.Ins.run(p, b, ws, s, fs), w => s2 => run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), 1n+p, +w => +s2 => left(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))))
    case 0n Nt.Ins.fix{+o, +x, +y, +a, +f, +es, +d}:
      all.fix(Nt.State.test(s, o, x, y, ls), Nt.State.exp(s, a, ls), w => run(0n, d, Nt.Wds.snoc(ls, w), s, fs), _ => Nt.Res.more{}, 0n, +w => left(0n, d, Nt.Wds.snoc(ls, w), s, fs), Unit{})
    case 1n+(+p) Nt.Ins.fix{+o, +x, +y, +a, +f, +es, +d}:
      all.fix(Nt.State.test(s, o, x, y, ls), Nt.State.exp(s, a, ls), w => run(1n+p, d, Nt.Wds.snoc(ls, w), s, fs), _ => Nt.Res.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))), 1n+p, +w => left(1n+p, d, Nt.Wds.snoc(ls, w), s, fs), all.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs))), 1n+p, +ws => all.code(Nt.Fun.code(Nt.Fun.find(fs, Nt.Fn.rt{f}), List.length(&2, Nt.Wd, ws)), b => need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)), 1n+p, +b => all.need(Nt.Ins.run(p, b, ws, s, fs), w => s2 => run(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs), 1n+p, +w => +s2 => left(1n+p, d, Nt.Wds.snoc(ls, w), s2, fs)))))
    case 0n Nt.Ins.jump{+f, +es}:
      Unit{}
    case 1n+(+p) Nt.Ins.jump{+f, +es}:
      all.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.code(Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)), _ => tail(p, f, ws, s)), 1n+p, +ws => left.jump(Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)), p, f, ws, s))
    case 0n Nt.Ins.goto{+i, +es}:
      Unit{}
    case 1n+(+p) Nt.Ins.goto{+i, +es}:
      all.words(Nt.State.exps(s, es, ls), +ws => Nt.Res.word(Nt.State.exp(s, i, ls), +x => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), _ => tail(p, Name(Nt.Wd.fn(x)), ws, s))), 1n+p, +ws => all.word(Nt.State.exp(s, i, ls), +x => Nt.Res.goto(Nt.Fun.named(fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), _ => tail(p, Name(Nt.Wd.fn(x)), ws, s)), 1n+p, +x => left.goto(Nt.Fun.named(fs, Nt.Wd.fn(x)), List.length(&2, Nt.Wd, ws), p, Name(Nt.Wd.fn(x)), ws, s)))
    case 0n Nt.Ins.ret{+e}:
      all.word(Nt.State.exp(s, e, ls), w => done(w, s), 0n, +w => Unit{})
    case 0n Nt.Ins.trap{}:
      Unit{}
    case 1n+(+q) Nt.Ins.ret{+e}:
      all.word(Nt.State.exp(s, e, ls), w => done(w, s), 1n+q, +w => Unit{})
    case 1n+(+q) Nt.Ins.trap{}:
      Unit{}
