# roles: valid code in a program with more functions
# ==================================================
#
# A role changes some functions of a program and adds others, in each of its homes. Code that was valid stays valid when each function
# of the old program is in the new one with as many words, and when its bounds come first.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/same.bend as Same
import ../../../../Compiler/Select/proofs/valid.bend as V
import ./valid_more.bend as M
import ./valid_need.bend as N

def Funs() -> Data:
  List<&2, Nt.Fun>

def Nats() -> Data:
  List<&2, Nat>

def Cat(xs: Funs(), ys: Funs()) -> Funs():
  List.append(&2, Nt.Fun, xs, ys)

def Join(xs: Nats(), ys: Nats()) -> Nats():
  List.append(&2, Nat, xs, ys)

def In(fs: Funs(), f: Nt.Fn, n: Nat) -> Data:
  V.T(Nt.Fun.is_in(fs, f, n))

# each function of fs is in gs with as many words
def Sub(fs: Funs(), +gs: Funs()) -> Data:
  match fs:
    case Nil{}:
      Unit
    case Con{Nt.Fun{+f, +n, _}, rest}:
      K.P2(In(gs, f, n), Sub(rest, gs))

# Finding
# -------

def code.if(b: Bool, c: Nt.Ins, h: V.T(Maybe.is_some(&2, Nt.Ins, Nt.Fun.code.if(b, c)))) -> V.T(b):
  match b:
    case True{}:
      {==}
    case False{}:
      h

def in.if(b: Bool, +g: Nt.Fn, +m: Nat, +c: Nt.Ins, +rest: Funs(), +gs: Funs(), +f: Nt.Fn, +n: Nat, +e: {Nt.Fn.is_eq(g, f) == b : Bool}, here: In(gs, g, m), next: In(rest, f, n) -> In(gs, f, n),
  h: V.T(Maybe.is_some(&2, Nt.Ins, Nt.Fun.code(Nt.Fun.find.if(b, Nt.Fun{g, m, c}, u => Nt.Fun.find(rest, f)), n)))) -> In(gs, f, n):
  match b:
    case True{}:
      %Same.fn.eq(g, f, e) : In(gs, _, n)
      %K.eq.nat(m, n, code.if(Nat.is_eq(m, n), c, h)) : In(gs, g, _)
      here
    case False{}:
      next(h)

def sub.in(fs: Funs(), +gs: Funs(), +f: Nt.Fn, +n: Nat, s: Sub(fs, gs), h: In(fs, f, n)) -> In(gs, f, n):
  match fs s:
    case Nil{} _:
      K.ff(In(gs, f, n), h)
    case Con{Nt.Fun{+g, +m, +c}, +rest} Tuple{here, r}:
      in.if(Nt.Fn.is_eq(g, f), g, m, c, rest, gs, f, n, {==}, here, x => sub.in(rest, gs, f, n, r, x), h)

# some function takes the words of one that is there
def code.takes(+b: Bool, +k: Nat, +m: Nat, +c: Nt.Ins, +rest: Funs(), +f: Nt.Fn, next: In(rest, f, m) -> V.T(Nt.Fun.any_takes(rest, m)), +g: Nt.Fn,
  h: V.T(Maybe.is_some(&2, Nt.Ins, Nt.Fun.code(Nt.Fun.find.if(b, Nt.Fun{g, k, c}, u => Nt.Fun.find(rest, f)), m)))) -> V.T(Bool.or(Nat.is_le(m, k), Nt.Fun.any_takes(rest, m))):
  match b:
    case True{}:
      %K.eq.nat(k, m, code.if(Nat.is_eq(k, m), c, h)) : V.T(Bool.or(Nat.is_le(_, k), Nt.Fun.any_takes(rest, _)))
      %Equal.sym(Bool, Nat.is_le(k, k), True{}, K.le.refl(k)) : V.T(Bool.or(_, Nt.Fun.any_takes(rest, k)))
      {==}
    case False{}:
      %Equal.sym(Bool, Nt.Fun.any_takes(rest, m), True{}, next(h)) : V.T(Bool.or(Nat.is_le(m, k), _))
      K.or.t(Nat.is_le(m, k))

def in.takes(gs: Funs(), +f: Nt.Fn, +m: Nat, h: In(gs, f, m)) -> V.T(Nt.Fun.any_takes(gs, m)):
  match gs:
    case Nil{}:
      h
    case Con{Nt.Fun{+g, +k, +c}, +rest}:
      code.takes(Nt.Fn.is_eq(g, f), k, m, c, rest, f, x => in.takes(rest, f, m, x), g, h)

def or.cases(a: Bool, +b: Bool, -G: Data, f: V.T(a) -> G, g: V.T(b) -> G, h: V.T(Bool.or(a, b))) -> G:
  match a:
    case True{}:
      f({==})
    case False{}:
      g(h)

def sub.takes(fs: Funs(), +gs: Funs(), +n: Nat, +s: Sub(fs, gs), h: V.T(Nt.Fun.any_takes(fs, n))) -> V.T(Nt.Fun.any_takes(gs, n)):
  match fs s:
    case Nil{} _:
      K.ff(V.T(Nt.Fun.any_takes(gs, n)), h)
    case Con{Nt.Fun{+g, +m, _}, +rest} Tuple{+here, +r}:
      or.cases(Nat.is_le(n, m), Nt.Fun.any_takes(rest, n), V.T(Nt.Fun.any_takes(gs, n)), x => N.takes.less(gs, n, m, x, in.takes(gs, g, m, here)), x => sub.takes(rest, gs, n, r, x), h)

# Code
# ----

def call.sub(+v: Nat, +m: Nat, +fs: Funs(), +gs: Funs(), +ds: Nats(), +es: Nats(), +d: Nat, s: Sub(fs, gs), +h: V.T(Nt.Call.is_valid(v, m, fs, ds, d))) -> V.T(Nt.Call.is_valid(v, m, gs, Join(ds, es), d)):
  +f = {Nt.Fn.rt{v} : Nt.Fn}
  +i = Nt.Fun.is_in(fs, f, m)
  +t = Nat.is_lt(Nt.Fn.depth(f, ds), d)
  K.and.i(Nt.Fun.is_in(gs, f, m), Nat.is_lt(Nt.Fn.depth(f, Join(ds, es)), d), sub.in(fs, gs, f, m, s, K.and.l(i, t, h)),
    K.le.lt.lt(Nt.Fn.depth(f, Join(ds, es)), Nt.Fn.depth(f, ds), d, M.depth.le(f, ds, es), K.and.r(i, t, h)))

def Old(c: Nt.Ins, n: Nat, +fs: Funs(), +ds: Nats(), +d: Nat) -> Data:
  V.T(Nt.Ins.is_valid(c, n, fs, ds, d))

def ins.sub(c: Nt.Ins, +n: Nat, +fs: Funs(), +gs: Funs(), +ds: Nats(), +es: Nats(), +d: Nat, +s: Sub(fs, gs), +h: Old(c, n, fs, ds, d)) -> Old(c, n, gs, Join(ds, es), d):
  match c h:
    case Nt.Ins.let{+e, +c2} +h:
      M.and.more(Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c2, 1n+n, fs, ds, d), Nt.Ins.is_valid(c2, 1n+n, gs, Join(ds, es), d), z => ins.sub(c2, 1n+n, fs, gs, ds, es, d, s, z), h)
    case Nt.Ins.cell{_, +e, +c2} +h:
      M.and.more(Nt.Exp.all_valid(e, n), Nt.Ins.is_valid(c2, 1n+n, fs, ds, d), Nt.Ins.is_valid(c2, 1n+n, gs, Join(ds, es), d), z => ins.sub(c2, 1n+n, fs, gs, ds, es, d, s, z), h)
    case Nt.Ins.store{+a, _, +e, +c2} +h:
      M.and.more(Nt.Exp.is_valid(a, n) && Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c2, n, fs, ds, d), Nt.Ins.is_valid(c2, n, gs, Join(ds, es), d), z => ins.sub(c2, n, fs, gs, ds, es, d, s, z), h)
    case Nt.Ins.set{+i, +e, +c2} +h:
      M.and.more(Nat.is_lt(i, 8n) && Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c2, n, fs, ds, d), Nt.Ins.is_valid(c2, n, gs, Join(ds, es), d), z => ins.sub(c2, n, fs, gs, ds, es, d, s, z), h)
    case Nt.Ins.put{+a, +x, +e, +c2} +h:
      M.and.more(Nt.Exp.is_valid(a, n) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c2, n, fs, ds, d), Nt.Ins.is_valid(c2, n, gs, Join(ds, es), d), z => ins.sub(c2, n, fs, gs, ds, es, d, s, z), h)
    case Nt.Ins.grow{+e, +c2} +h:
      M.and.more(Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c2, 1n+n, fs, ds, d), Nt.Ins.is_valid(c2, 1n+n, gs, Join(ds, es), d), z => ins.sub(c2, 1n+n, fs, gs, ds, es, d, s, z), h)
    case Nt.Ins.flat_get{+e, +c2} +h:
      M.and.more(Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c2, 1n+n, fs, ds, d), Nt.Ins.is_valid(c2, 1n+n, gs, Join(ds, es), d), z => ins.sub(c2, 1n+n, fs, gs, ds, es, d, s, z), h)
    case Nt.Ins.flat_set{+a, +e, +c2} +h:
      M.and.more(Nt.Exp.is_valid(a, n) && Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c2, n, fs, ds, d), Nt.Ins.is_valid(c2, n, gs, Join(ds, es), d), z => ins.sub(c2, n, fs, gs, ds, es, d, s, z), h)
    case Nt.Ins.flat_grow{+e, +c2} +h:
      M.and.more(Nt.Exp.is_valid(e, n), Nt.Ins.is_valid(c2, 1n+n, fs, ds, d), Nt.Ins.is_valid(c2, 1n+n, gs, Join(ds, es), d), z => ins.sub(c2, 1n+n, fs, gs, ds, es, d, s, z), h)
    case Nt.Ins.if{+o, +x, +y, +a, +b} +h:
      M.and.both(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n), Nt.Ins.is_valid(a, n, fs, ds, d), Nt.Ins.is_valid(a, n, gs, Join(ds, es), d), Nt.Ins.is_valid(b, n, fs, ds, d), Nt.Ins.is_valid(b, n, gs, Join(ds, es), d),
        z => ins.sub(a, n, fs, gs, ds, es, d, s, z), z => ins.sub(b, n, fs, gs, ds, es, d, s, z), h)
    case Nt.Ins.call{+v, +xs, +c2} +h:
      +m = List.length(&2, Nt.Exp, xs)
      M.and.both(Nt.Exp.all_valid(xs, n), Nt.Call.is_valid(v, m, fs, ds, d), Nt.Call.is_valid(v, m, gs, Join(ds, es), d), Nt.Ins.is_valid(c2, 1n+n, fs, ds, d), Nt.Ins.is_valid(c2, 1n+n, gs, Join(ds, es), d),
        z => call.sub(v, m, fs, gs, ds, es, d, s, z), z => ins.sub(c2, 1n+n, fs, gs, ds, es, d, s, z), h)
    case Nt.Ins.fix{+o, +x, +y, +a, +v, +xs, +c2} +h:
      +m = List.length(&2, Nt.Exp, xs)
      M.and.both(Nt.Test.is_valid(o) && Nt.Exp.is_valid(x, n) && Nt.Exp.is_valid(y, n) && Nt.Exp.is_valid(a, n) && Nt.Exp.all_valid(xs, n), Nt.Call.is_valid(v, m, fs, ds, d), Nt.Call.is_valid(v, m, gs, Join(ds, es), d), Nt.Ins.is_valid(c2, 1n+n, fs, ds, d), Nt.Ins.is_valid(c2, 1n+n, gs, Join(ds, es), d),
        z => call.sub(v, m, fs, gs, ds, es, d, s, z), z => ins.sub(c2, 1n+n, fs, gs, ds, es, d, s, z), h)
    case Nt.Ins.jump{+f, +xs} +h:
      +m = List.length(&2, Nt.Exp, xs)
      M.and.both(Nt.Exp.all_valid(xs, n), Nt.Fun.is_in(fs, f, m), Nt.Fun.is_in(gs, f, m), Nat.is_le(Nt.Fn.depth(f, ds), d), Nat.is_le(Nt.Fn.depth(f, Join(ds, es)), d),
        z => sub.in(fs, gs, f, m, s, z), z => K.le.trans(Nt.Fn.depth(f, Join(ds, es)), Nt.Fn.depth(f, ds), d, M.depth.le(f, ds, es), z), h)
    case Nt.Ins.goto{+e, +xs} +h:
      +m = List.length(&2, Nt.Exp, xs)
      M.and.both(Nt.Exp.is_valid(e, n) && Nt.Exp.all_valid(xs, n), Nt.Fun.any_takes(fs, m), Nt.Fun.any_takes(gs, m), Nat.is_le(Nt.Call.limit(), d), Nat.is_le(Nt.Call.limit(), d),
        z => sub.takes(fs, gs, m, s, z), z => z, h)
    case Nt.Ins.ret{_} +h:
      h
    case Nt.Ins.trap{} _:
      {==}

# Functions
# ---------

def is.sub(g: Nt.Fun, +fs: Funs(), +gs: Funs(), +ds: Nats(), +es: Nats(), +d: Nat, s: Sub(fs, gs), h: N.Is(g, d, fs, ds)) -> N.Is(g, d, gs, Join(ds, es)):
  match g h:
    case Nt.Fun{_, +n, +c} Tuple{a, b}:
      (a, ins.sub(c, n, fs, gs, ds, es, d, s, b))

def are.sub(as: Funs(), xs: Nats(), +fs: Funs(), +gs: Funs(), +ds: Nats(), +es: Nats(), +s: Sub(fs, gs), h: N.Are(as, xs, fs, ds)) -> N.Are(as, xs, gs, Join(ds, es)):
  match as xs h:
    case Nil{} Nil{} _:
      Unit{}
    case Con{+g, +rest} Con{+x, +ys} Tuple{a, b}:
      (is.sub(g, fs, gs, ds, es, x, s, a), are.sub(rest, ys, fs, gs, ds, es, s, b))
    case Nil{} Con{+x, +ys} h:
      Empty.absurd(N.Are(Nil{}, Con{x, ys}, gs, Join(ds, es)), h)
    case Con{+g, +rest} Nil{} h:
      Empty.absurd(N.Are(Con{g, rest}, Nil{}, gs, Join(ds, es)), h)

# Programs
# --------

def Fn.home(f: Nt.Fn) -> Nt.Home:
  match f:
    case Nt.Fn.rt{_}:
      Nt.Home.rt{}
    case Nt.Fn.def{s, k, _}:
      Nt.Home.def{s, k}

# the functions of tl are of other homes than h, those of gs are of h
def Off(tl: Funs(), +h: Nt.Home) -> Data:
  match tl:
    case Nil{}:
      Unit
    case Con{Nt.Fun{f, _, _}, rest}:
      K.P2({Nt.Home.is_eq(Fn.home(f), h) == False{} : Bool}, Off(rest, h))

def On(gs: Funs(), +h: Nt.Home) -> Data:
  match gs:
    case Nil{}:
      Unit
    case Con{Nt.Fun{f, _, _}, rest}:
      K.P2({Fn.home(f) == h : Nt.Home}, On(rest, h))
