# roles: what a function of a role needs
# ======================================
#
# The test of Native for a code (Nt.Ins.is_valid) in three parts: what one sees in the code alone, the functions that it goes on with,
# and its numbers. The functions of a role have numbers from b on, so they come from a table, by hints.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/head.bend as Nh
import ../../../../Compiler/Select/proofs/valid.bend as V
import ../../../../Compiler/Select/proofs/valid_lax.bend as X

def Funs() -> Data:
  List<&2, Nt.Fun>

def Nats() -> Data:
  List<&2, Nat>

# Asks
# ----

# a code calls the function u of the runtime with m words, or goes on with it, or with a function f of a home
type Ask is Data:
  Ask.call{u: Nat, m: Nat}
  Ask.jump{u: Nat, m: Nat}
  Ask.def{f: Nt.Fn, m: Nat}
  Ask.none{}

def Asks() -> Data:
  List<&2, Ask>

def Cat(as: Asks(), bs: Asks()) -> Asks():
  List.append(&2, Ask, as, bs)

# the most words of a function that a word names
def Goto.most() -> Nat:
  42n

def Fn.ask(f: Nt.Fn, m: Nat) -> Ask:
  match f:
    case Nt.Fn.rt{u}:
      Ask.jump{u, m}
    case Nt.Fn.def{s, k, i}:
      Ask.def{Nt.Fn.def{s, k, i}, m}

def Ins.asks(c: Nt.Ins) -> Asks():
  match c:
    case Nt.Ins.let{_, d}:
      Ins.asks(d)
    case Nt.Ins.if{_, _, _, h, m}:
      Cat(Ins.asks(h), Ins.asks(m))
    case Nt.Ins.cell{_, _, d}:
      Ins.asks(d)
    case Nt.Ins.call{u, es, d}:
      Con{Ask.call{u, List.length(&2, Nt.Exp, es)}, Ins.asks(d)}
    case Nt.Ins.fix{_, _, _, _, u, es, d}:
      Con{Ask.call{u, List.length(&2, Nt.Exp, es)}, Ins.asks(d)}
    case Nt.Ins.store{_, _, _, d}:
      Ins.asks(d)
    case Nt.Ins.set{_, _, d}:
      Ins.asks(d)
    case Nt.Ins.put{_, _, _, d}:
      Ins.asks(d)
    case Nt.Ins.grow{_, d}:
      Ins.asks(d)
    case Nt.Ins.flat_get{_, d}:
      Ins.asks(d)
    case Nt.Ins.flat_set{_, _, d}:
      Ins.asks(d)
    case Nt.Ins.flat_grow{_, d}:
      Ins.asks(d)
    case Nt.Ins.jump{f, es}:
      [Fn.ask(f, List.length(&2, Nt.Exp, es))]
    case Nt.Ins.goto{_, _}:
      Nil{}
    case Nt.Ins.ret{_}:
      Nil{}
    case Nt.Ins.trap{}:
      Nil{}

# X.Ins.lax but for the functions
def Ins.bare(c: Nt.Ins, +n: Nat, +d: Nat) -> Bool:
  match c:
    case Nt.Ins.let{e, c}:
      X.Exp.lax(e, n) && Ins.bare(c, 1n+n, d)
    case Nt.Ins.if{o, x, y, u, v}:
      Nt.Test.is_valid(o) && X.Exp.lax(x, n) && X.Exp.lax(y, n) && Ins.bare(u, n, d) && Ins.bare(v, n, d)
    case Nt.Ins.cell{_, es, c}:
      X.Exps.lax(es, n) && Ins.bare(c, 1n+n, d)
    case Nt.Ins.call{_, es, c}:
      X.Exps.lax(es, n) && Ins.bare(c, 1n+n, d)
    case Nt.Ins.fix{o, x, y, a, _, es, c}:
      Nt.Test.is_valid(o) && X.Exp.lax(x, n) && X.Exp.lax(y, n) && X.Exp.lax(a, n) && X.Exps.lax(es, n) && Ins.bare(c, 1n+n, d)
    case Nt.Ins.store{a, _, e, c}:
      X.Exp.lax(a, n) && X.Exp.lax(e, n) && Ins.bare(c, n, d)
    case Nt.Ins.set{i, e, c}:
      Nat.is_lt(i, 8n) && X.Exp.lax(e, n) && Ins.bare(c, n, d)
    case Nt.Ins.put{a, x, e, c}:
      X.Exp.lax(a, n) && X.Exp.lax(x, n) && X.Exp.lax(e, n) && Ins.bare(c, n, d)
    case Nt.Ins.grow{e, c}:
      X.Exp.lax(e, n) && Ins.bare(c, 1n+n, d)
    case Nt.Ins.flat_get{e, c}:
      X.Exp.lax(e, n) && Ins.bare(c, 1n+n, d)
    case Nt.Ins.flat_set{a, e, c}:
      X.Exp.lax(a, n) && X.Exp.lax(e, n) && Ins.bare(c, n, d)
    case Nt.Ins.flat_grow{e, c}:
      X.Exp.lax(e, n) && Ins.bare(c, 1n+n, d)
    case Nt.Ins.jump{_, es}:
      X.Exps.lax(es, n)
    case Nt.Ins.goto{e, +es}:
      X.Exp.lax(e, n) && X.Exps.lax(es, n) && Nat.is_le(List.length(&2, Nt.Exp, es), Goto.most()) && Nat.is_le(Nt.Call.limit(), d)
    case Nt.Ins.ret{e}:
      X.Exp.lax(e, n)
    case Nt.Ins.trap{}:
      True{}

def Ask.ok(a: Ask, +fs: Funs(), +ds: Nats(), +d: Nat) -> Data:
  match a:
    case Ask.call{+u, +m}:
      V.T(Nt.Call.is_valid(u, m, fs, ds, d))
    case Ask.jump{+u, +m}:
      K.P2(V.T(Nt.Fun.is_in(fs, Nt.Fn.rt{u}, m)), V.T(Nat.is_le(Nt.Fn.depth(Nt.Fn.rt{u}, ds), d)))
    case Ask.def{+f, +m}:
      K.P2(V.T(Nt.Fun.is_in(fs, f, m)), V.T(Nat.is_le(Nt.Fn.depth(f, ds), d)))
    case Ask.none{}:
      Empty

def Asks.ok(as: Asks(), +fs: Funs(), +ds: Nats(), +d: Nat) -> Data:
  match as:
    case Nil{}:
      Unit
    case Con{a, rest}:
      K.P2(Ask.ok(a, fs, ds, d), Asks.ok(rest, fs, ds, d))

def asks.app(as: Asks(), +bs: Asks(), +fs: Funs(), +ds: Nats(), +d: Nat, a: Asks.ok(as, fs, ds, d), b: Asks.ok(bs, fs, ds, d)) -> Asks.ok(Cat(as, bs), fs, ds, d):
  match as a:
    case Nil{} _:
      b
    case Con{+x, +rest} Tuple{h, r}:
      (h, asks.app(rest, bs, fs, ds, d, r, b))

def asks.fst(as: Asks(), -bs: Asks(), -fs: Funs(), -ds: Nats(), -d: Nat, h: Asks.ok(Cat(as, bs), fs, ds, d)) -> Asks.ok(as, fs, ds, d):
  match as h:
    case Nil{} _:
      Unit{}
    case Con{_, rest} Tuple{x, r}:
      (x, asks.fst(rest, bs, fs, ds, d, r))

def asks.snd(as: Asks(), -bs: Asks(), -fs: Funs(), -ds: Nats(), -d: Nat, h: Asks.ok(Cat(as, bs), fs, ds, d)) -> Asks.ok(bs, fs, ds, d):
  match as h:
    case Nil{} h:
      h
    case Con{_, rest} Tuple{_, r}:
      asks.snd(rest, bs, fs, ds, d, r)

# From the parts to the test
# --------------------------

def Many(+fs: Funs()) -> Data:
  V.T(Nt.Fun.any_takes(fs, Goto.most()))

def or.take(a: Bool, -b: Bool, +c: Bool, +d: Bool, f: V.T(a) -> V.T(c), g: V.T(b) -> V.T(d), h: V.T(Bool.or(a, b))) -> V.T(Bool.or(c, d)):
  match a:
    case True{}:
      %Equal.sym(Bool, c, True{}, f({==})) : V.T(Bool.or(_, d))
      {==}
    case False{}:
      %Equal.sym(Bool, d, True{}, g(h)) : V.T(Bool.or(c, _))
      K.or.t(c)

def takes.less(fs: Funs(), +n: Nat, +m: Nat, +le: V.Le(n, m), h: V.T(Nt.Fun.any_takes(fs, m))) -> V.T(Nt.Fun.any_takes(fs, n)):
  match fs:
    case Nil{}:
      h
    case Con{Nt.Fun{_, +k, _}, +rest}:
      or.take(Nat.is_le(m, k), Nt.Fun.any_takes(rest, m), Nat.is_le(n, k), Nt.Fun.any_takes(rest, n), x => K.le.trans(n, m, k, le, x), x => takes.less(rest, n, m, le, x), h)

# the code after what comes first
def Step(+p: Bool, +a: Bool, +b: Bool) -> Type:
  V.T(p && a) -> V.T(p && b)

def step(+p: Bool, +a: Bool, +b: Bool, f: V.T(a) -> V.T(b), +h: V.T(p && a)) -> V.T(p && b):
  K.and.i(p, b, K.and.l(p, a, h), f(K.and.r(p, a, h)))

def step.if(+p: Bool, +a: Bool, +b: Bool, +c: Bool, +d: Bool, f: V.T(a) -> V.T(b), g: V.T(c) -> V.T(d), +h: V.T(p && a && c)) -> V.T(p && b && d):
  K.and.i(p && b, d, step(p, a, b, f, K.and.l(p && a, c, h)), g(K.and.r(p && a, c, h)))

def step.call(+p: Bool, +u: Bool, +a: Bool, +b: Bool, hu: V.T(u), f: V.T(a) -> V.T(b), +h: V.T(p && a)) -> V.T(p && u && b):
  K.and.i(p && u, b, K.and.i(p, u, K.and.l(p, a, h), hu), f(K.and.r(p, a, h)))

def jump.lax(f: Nt.Fn, +p: Bool, +m: Nat, +fs: Funs(), +ds: Nats(), +d: Nat, +h: V.T(p), g: Asks.ok([Fn.ask(f, m)], fs, ds, d)) -> V.T(p && Nt.Fun.is_in(fs, f, m) && Nat.is_le(Nt.Fn.depth(f, ds), d)):
  match f g:
    case Nt.Fn.rt{+u} Tuple{Tuple{a, b}, _}:
      +i = Nt.Fun.is_in(fs, Nt.Fn.rt{u}, m)
      K.and.i(p && i, Nat.is_le(Nt.Fn.depth(Nt.Fn.rt{u}, ds), d), K.and.i(p, i, h, a), b)
    case Nt.Fn.def{+s, +k, +i} Tuple{Tuple{a, b}, _}:
      +f = {Nt.Fn.def{s, k, i} : Nt.Fn}
      +z = Nt.Fun.is_in(fs, f, m)
      K.and.i(p && z, Nat.is_le(Nt.Fn.depth(f, ds), d), K.and.i(p, z, h, a), b)

def goto.lax(+p: Bool, +m: Nat, +fs: Funs(), +d: Nat, +many: Many(fs), +h: V.T(p && Nat.is_le(m, Goto.most()) && Nat.is_le(Nt.Call.limit(), d))) -> V.T(p && Nt.Fun.any_takes(fs, m) && Nat.is_le(Nt.Call.limit(), d)):
  +q = Nat.is_le(m, Goto.most())
  +l = Nat.is_le(Nt.Call.limit(), d)
  +t = Nt.Fun.any_takes(fs, m)
  +pq = {K.and.l(p && q, l, h) : V.T(p && q)}
  K.and.i(p && t, l, K.and.i(p, t, K.and.l(p, q, pq), takes.less(fs, m, Goto.most(), K.and.r(p, q, pq), many)), K.and.r(p && q, l, h))

def Lax(+c: Nt.Ins, +n: Nat, +fs: Funs(), +ds: Nats(), +d: Nat) -> Data:
  V.T(X.Ins.lax(c, n, fs, ds, d))

def lax(c: Nt.Ins, +n: Nat, +fs: Funs(), +ds: Nats(), +d: Nat, +many: Many(fs), +h: V.T(Ins.bare(c, n, d)), g: Asks.ok(Ins.asks(c), fs, ds, d)) -> V.T(X.Ins.lax(c, n, fs, ds, d)):
  match c g:
    case Nt.Ins.let{+e, +c2} +g:
      step(X.Exp.lax(e, n), Ins.bare(c2, 1n+n, d), X.Ins.lax(c2, 1n+n, fs, ds, d), z => lax(c2, 1n+n, fs, ds, d, many, z, g), h)
    case Nt.Ins.cell{_, +e, +c2} +g:
      step(X.Exps.lax(e, n), Ins.bare(c2, 1n+n, d), X.Ins.lax(c2, 1n+n, fs, ds, d), z => lax(c2, 1n+n, fs, ds, d, many, z, g), h)
    case Nt.Ins.store{+a, _, +e, +c2} +g:
      step(X.Exp.lax(a, n) && X.Exp.lax(e, n), Ins.bare(c2, n, d), X.Ins.lax(c2, n, fs, ds, d), z => lax(c2, n, fs, ds, d, many, z, g), h)
    case Nt.Ins.set{+i, +e, +c2} +g:
      step(Nat.is_lt(i, 8n) && X.Exp.lax(e, n), Ins.bare(c2, n, d), X.Ins.lax(c2, n, fs, ds, d), z => lax(c2, n, fs, ds, d, many, z, g), h)
    case Nt.Ins.put{+a, +x, +e, +c2} +g:
      step(X.Exp.lax(a, n) && X.Exp.lax(x, n) && X.Exp.lax(e, n), Ins.bare(c2, n, d), X.Ins.lax(c2, n, fs, ds, d), z => lax(c2, n, fs, ds, d, many, z, g), h)
    case Nt.Ins.grow{+e, +c2} +g:
      step(X.Exp.lax(e, n), Ins.bare(c2, 1n+n, d), X.Ins.lax(c2, 1n+n, fs, ds, d), z => lax(c2, 1n+n, fs, ds, d, many, z, g), h)
    case Nt.Ins.flat_get{+e, +c2} +g:
      step(X.Exp.lax(e, n), Ins.bare(c2, 1n+n, d), X.Ins.lax(c2, 1n+n, fs, ds, d), z => lax(c2, 1n+n, fs, ds, d, many, z, g), h)
    case Nt.Ins.flat_set{+a, +e, +c2} +g:
      step(X.Exp.lax(a, n) && X.Exp.lax(e, n), Ins.bare(c2, n, d), X.Ins.lax(c2, n, fs, ds, d), z => lax(c2, n, fs, ds, d, many, z, g), h)
    case Nt.Ins.flat_grow{+e, +c2} +g:
      step(X.Exp.lax(e, n), Ins.bare(c2, 1n+n, d), X.Ins.lax(c2, 1n+n, fs, ds, d), z => lax(c2, 1n+n, fs, ds, d, many, z, g), h)
    case Nt.Ins.if{+o, +x, +y, +a, +b} +g:
      step.if(Nt.Test.is_valid(o) && X.Exp.lax(x, n) && X.Exp.lax(y, n), Ins.bare(a, n, d), X.Ins.lax(a, n, fs, ds, d), Ins.bare(b, n, d), X.Ins.lax(b, n, fs, ds, d),
        z => lax(a, n, fs, ds, d, many, z, asks.fst(Ins.asks(a), Ins.asks(b), fs, ds, d, g)), z => lax(b, n, fs, ds, d, many, z, asks.snd(Ins.asks(a), Ins.asks(b), fs, ds, d, g)), h)
    case Nt.Ins.call{+v, +xs, +c2} Tuple{+g1, +g2}:
      step.call(X.Exps.lax(xs, n), Nt.Call.is_valid(v, List.length(&2, Nt.Exp, xs), fs, ds, d), Ins.bare(c2, 1n+n, d), X.Ins.lax(c2, 1n+n, fs, ds, d), g1, z => lax(c2, 1n+n, fs, ds, d, many, z, g2), h)
    case Nt.Ins.fix{+o, +x, +y, +a, +v, +xs, +c2} Tuple{+g1, +g2}:
      step.call(Nt.Test.is_valid(o) && X.Exp.lax(x, n) && X.Exp.lax(y, n) && X.Exp.lax(a, n) && X.Exps.lax(xs, n), Nt.Call.is_valid(v, List.length(&2, Nt.Exp, xs), fs, ds, d), Ins.bare(c2, 1n+n, d), X.Ins.lax(c2, 1n+n, fs, ds, d),
        g1, z => lax(c2, 1n+n, fs, ds, d, many, z, g2), h)
    case Nt.Ins.jump{+f, +xs} g:
      jump.lax(f, X.Exps.lax(xs, n), List.length(&2, Nt.Exp, xs), fs, ds, d, h, g)
    case Nt.Ins.goto{+e, +xs} _:
      goto.lax(X.Exp.lax(e, n) && X.Exps.lax(xs, n), List.length(&2, Nt.Exp, xs), fs, d, many, h)
    case Nt.Ins.ret{_} _:
      h
    case Nt.Ins.trap{} _:
      {==}

# Tables
# ------

# the function u takes m words and has the bound e; f is one of a home, and has the largest bound
type Sig is Data:
  Sig{u: Nat, m: Nat, e: Nat}
  Def{f: Nt.Fn, m: Nat}

def Sigs() -> Data:
  List<&2, Sig>

def Sig.ok(s: Sig, +fs: Funs(), +ds: Nats()) -> Data:
  match s:
    case Sig{+u, m, e}:
      K.P2(V.T(Nt.Fun.is_in(fs, Nt.Fn.rt{u}, m)), {Nt.Fn.depth(Nt.Fn.rt{u}, ds) == e : Nat})
    case Def{+f, m}:
      K.P2(V.T(Nt.Fun.is_in(fs, f, m)), {Nt.Fn.depth(f, ds) == 14n : Nat})

def Sigs.ok(ts: Sigs(), +fs: Funs(), +ds: Nats()) -> Data:
  match ts:
    case Nil{}:
      Unit
    case Con{t, rest}:
      K.P2(Sig.ok(t, fs, ds), Sigs.ok(rest, fs, ds))

def sigs.app(as: Sigs(), +bs: Sigs(), +fs: Funs(), +ds: Nats(), a: Sigs.ok(as, fs, ds), b: Sigs.ok(bs, fs, ds)) -> Sigs.ok(List.append(&2, Sig, as, bs), fs, ds):
  match as a:
    case Nil{} _:
      b
    case Con{_, +rest} Tuple{h, r}:
      (h, sigs.app(rest, bs, fs, ds, r, b))

# the call, or the jump, of the row i of the table
type Hint is Data:
  C{i: Nat}
  J{i: Nat}

def Hints() -> Data:
  List<&2, Hint>

def Pick.call(s: Maybe<&2, Sig>) -> Ask:
  match s:
    case Some{Sig{u, m, _}}:
      Ask.call{u, m}
    case Some{Def{f, m}}:
      Ask.def{f, m}
    case None{}:
      Ask.none{}

def Pick.jump(s: Maybe<&2, Sig>) -> Ask:
  match s:
    case Some{Sig{u, m, _}}:
      Ask.jump{u, m}
    case Some{Def{f, m}}:
      Ask.def{f, m}
    case None{}:
      Ask.none{}

def Pick(h: Hint, ts: Sigs()) -> Ask:
  match h:
    case C{i}:
      Pick.call(List.get(&2, Sig, ts, i))
    case J{i}:
      Pick.jump(List.get(&2, Sig, ts, i))

def Picks(hs: Hints(), +ts: Sigs()) -> Asks():
  match hs:
    case Nil{}:
      Nil{}
    case Con{h, rest}:
      Con{Pick(h, ts), Picks(rest, ts)}

def Deep.call(s: Maybe<&2, Sig>, d: Nat) -> Bool:
  match s:
    case Some{Sig{_, _, e}}:
      Nat.is_lt(e, d)
    case Some{Def{_, _}}:
      False{}
    case None{}:
      False{}

def Deep.jump(s: Maybe<&2, Sig>, d: Nat) -> Bool:
  match s:
    case Some{Sig{_, _, e}}:
      Nat.is_le(e, d)
    case Some{Def{_, _}}:
      Nat.is_le(14n, d)
    case None{}:
      False{}

def Deep(h: Hint, ts: Sigs(), d: Nat) -> Bool:
  match h:
    case C{i}:
      Deep.call(List.get(&2, Sig, ts, i), d)
    case J{i}:
      Deep.jump(List.get(&2, Sig, ts, i), d)

def Deeps(hs: Hints(), +ts: Sigs(), +d: Nat) -> Bool:
  match hs:
    case Nil{}:
      True{}
    case Con{h, rest}:
      Deep(h, ts, d) && Deeps(rest, ts, d)

def Got(s: Maybe<&2, Sig>, +fs: Funs(), +ds: Nats()) -> Data:
  match s:
    case Some{t}:
      Sig.ok(t, fs, ds)
    case None{}:
      Unit

def got(ts: Sigs(), i: Nat, -fs: Funs(), -ds: Nats(), h: Sigs.ok(ts, fs, ds)) -> Got(List.get(&2, Sig, ts, i), fs, ds):
  match ts i h:
    case Nil{} 0n _:
      Unit{}
    case Nil{} 1n+_ _:
      Unit{}
    case Con{_, _} 0n Tuple{x, _}:
      x
    case Con{_, rest} 1n+p Tuple{_, r}:
      got(rest, p, fs, ds, r)

def call.ok(s: Maybe<&2, Sig>, +fs: Funs(), +ds: Nats(), +d: Nat, g: Got(s, fs, ds), h: V.T(Deep.call(s, d))) -> Ask.ok(Pick.call(s), fs, ds, d):
  match s g:
    case Some{Sig{+u, +m, +e}} Tuple{a, b}:
      K.and.i(Nt.Fun.is_in(fs, Nt.Fn.rt{u}, m), Nat.is_lt(Nt.Fn.depth(Nt.Fn.rt{u}, ds), d), a, (%Equal.sym(Nat, Nt.Fn.depth(Nt.Fn.rt{u}, ds), e, b) : V.T(Nat.is_lt(_, d)); h))
    case Some{Def{+f, +m}} _:
      K.ff(Ask.ok(Ask.def{f, m}, fs, ds, d), h)
    case None{} _:
      K.ff(Empty, h)

def jump.ok(s: Maybe<&2, Sig>, +fs: Funs(), +ds: Nats(), +d: Nat, g: Got(s, fs, ds), h: V.T(Deep.jump(s, d))) -> Ask.ok(Pick.jump(s), fs, ds, d):
  match s g:
    case Some{Sig{+u, +m, +e}} Tuple{a, b}:
      (a, (%Equal.sym(Nat, Nt.Fn.depth(Nt.Fn.rt{u}, ds), e, b) : V.T(Nat.is_le(_, d)); h))
    case Some{Def{+f, +m}} Tuple{a, b}:
      (a, (%Equal.sym(Nat, Nt.Fn.depth(f, ds), 14n, b) : V.T(Nat.is_le(_, d)); h))
    case None{} _:
      K.ff(Empty, h)

def pick.ok(h: Hint, +ts: Sigs(), +fs: Funs(), +ds: Nats(), +d: Nat, +t: Sigs.ok(ts, fs, ds), p: V.T(Deep(h, ts, d))) -> Ask.ok(Pick(h, ts), fs, ds, d):
  match h:
    case C{+i}:
      call.ok(List.get(&2, Sig, ts, i), fs, ds, d, got(ts, i, fs, ds, t), p)
    case J{+i}:
      jump.ok(List.get(&2, Sig, ts, i), fs, ds, d, got(ts, i, fs, ds, t), p)

def picks.ok(hs: Hints(), +ts: Sigs(), +fs: Funs(), +ds: Nats(), +d: Nat, +t: Sigs.ok(ts, fs, ds), +p: V.T(Deeps(hs, ts, d))) -> Asks.ok(Picks(hs, ts), fs, ds, d):
  match hs:
    case Nil{}:
      Unit{}
    case Con{+h, +rest}:
      (pick.ok(h, ts, fs, ds, d, t, K.and.l(Deep(h, ts, d), Deeps(rest, ts, d), p)), picks.ok(rest, ts, fs, ds, d, t, K.and.r(Deep(h, ts, d), Deeps(rest, ts, d), p)))

# Functions
# ---------

# what the program fs with the bounds ds has: the rows of ts, and a function that takes many words
def Know(+ts: Sigs(), +fs: Funs(), +ds: Nats()) -> Data:
  K.P2(Sigs.ok(ts, fs, ds), Many(fs))

def Code.fits(c: Nt.Ins) -> Data:
  X.Nums.fit(X.Ins.nums(c))

def code(+c: Nt.Ins, +n: Nat, +d: Nat, +hs: Hints(), +ts: Sigs(), +fs: Funs(), +ds: Nats(), know: Know(ts, fs, ds), +bare: V.T(Ins.bare(c, n, d)), asks: {Picks(hs, ts) == Ins.asks(c) : Asks()}, deep: V.T(Deeps(hs, ts, d)), +nums: Code.fits(c)) -> V.T(Nt.Ins.is_valid(c, n, fs, ds, d)):
  match know:
    case Tuple{+t, +many}:
      X.ins.strict(c, n, fs, ds, d, lax(c, n, fs, ds, d, many, bare, (%asks : Asks.ok(_, fs, ds, d); picks.ok(hs, ts, fs, ds, d, t, deep))), nums)

# the function u with the bound d is valid
def Is(f: Nt.Fun, +d: Nat, +fs: Funs(), +ds: Nats()) -> Data:
  match f:
    case Nt.Fun{_, +n, c}:
      K.P2(V.T(Nat.is_lt(n, Nt.Fun.limit())), V.T(Nt.Ins.is_valid(c, n, fs, ds, d)))

# the functions gs, with the bounds es
def Are(gs: Funs(), es: Nats(), +fs: Funs(), +ds: Nats()) -> Data:
  match gs es:
    case Nil{} Nil{}:
      Unit
    case Con{+g, rest} Con{+e, es}:
      K.P2(Is(g, e, fs, ds), Are(rest, es, fs, ds))
    case _ _:
      Empty

def are.app(as: Funs(), ds: Nats(), +bs: Funs(), +es: Nats(), +fs: Funs(), +xs: Nats(), a: Are(as, ds, fs, xs), b: Are(bs, es, fs, xs)) -> Are(List.append(&2, Nt.Fun, as, bs), List.append(&2, Nat, ds, es), fs, xs):
  match as ds a:
    case Nil{} Nil{} _:
      b
    case Con{+g, +rest} Con{+e, +ds2} Tuple{h, r}:
      (h, are.app(rest, ds2, bs, es, fs, xs, r, b))
    case Nil{} Con{+e, +ds2} a:
      Empty.absurd(Are(List.append(&2, Nt.Fun, Nil{}, bs), List.append(&2, Nat, Con{e, ds2}, es), fs, xs), a)
    case Con{+g, +rest} Nil{} a:
      Empty.absurd(Are(List.append(&2, Nt.Fun, Con{g, rest}, bs), List.append(&2, Nat, Nil{}, es), fs, xs), a)

# the functions gs have the bounds es in ds
def Bounds(gs: Funs(), es: Nats(), +ds: Nats()) -> Data:
  match gs es:
    case Nil{} Nil{}:
      Unit
    case Con{Nt.Fun{f, _, _}, rest} Con{+e, es}:
      K.P2({Nt.Fn.depth(f, ds) == e : Nat}, Bounds(rest, es, ds))
    case _ _:
      Empty

def all.valid(gs: Funs(), es: Nats(), +fs: Funs(), +ds: Nats(), b: Bounds(gs, es, ds), a: Are(gs, es, fs, ds)) -> V.T(Nt.Fun.all_valid(gs, fs, ds)):
  match gs es b a:
    case Nil{} Nil{} _ _:
      {==}
    case Con{Nt.Fun{+f, +n, +c}, +rest} Con{+e, +es2} Tuple{+eq, b2} Tuple{Tuple{s, h}, r}:
      +p = Nat.is_lt(n, Nt.Fun.limit())
      +q = Nt.Ins.is_valid(c, n, fs, ds, Nt.Fn.depth(f, ds))
      %Equal.sym(Bool, Nt.Fun.all_valid(Con{Nt.Fun{f, n, c}, rest}, fs, ds), p && q && Nt.Fun.all_valid(rest, fs, ds), Nh.all.con(f, n, c, rest, fs, ds)) : V.T(_)
      K.and.i(p && q, Nt.Fun.all_valid(rest, fs, ds), K.and.i(p, q, s, (%Equal.sym(Nat, Nt.Fn.depth(f, ds), e, eq) : V.T(Nt.Ins.is_valid(c, n, fs, ds, _)); h)), all.valid(rest, es2, fs, ds, b2, r))
    case Nil{} Con{+e, +es2} b _:
      Empty.absurd(V.T(Nt.Fun.all_valid(Nil{}, fs, ds)), b)
    case Con{+g, +rest} Nil{} b _:
      Empty.absurd(V.T(Nt.Fun.all_valid(Con{g, rest}, fs, ds)), b)
