# Code that is valid in a program is valid in one with more functions
# ===================================================================
#
# is_valid of ./valid.bend asks of the program only that the functions that a code names are there, with as many words, and that some function takes the words of a goto.
# So it is enough that each function of fs is in hs (Cover).

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/same.bend as Same
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ./valid.bend as Va

def T(b: Bool) -> Data:
  {b == True{} : Bool}

def Fs() -> Data:
  List<&2, Nt.Fun>

# each function of fs is found in hs by its name, with as many words
def Cover(fs: Fs(), +hs: Fs()) -> Bool:
  match fs:
    case Nil{}:
      True{}
    case Con{Nt.Fun{f, n, _}, rest}:
      Nt.Fun.is_in(hs, f, n) && Cover(rest, hs)

# Finding
# -------

def some.if(q: Bool, +c: Nt.Ins, h: T(Maybe.is_some(&2, Nt.Ins, Nt.Fun.code.if(q, c)))) -> T(q):
  match q:
    case True{}:
      {==}
    case False{}:
      h

def in.if(q: Bool, +g: Nt.Fn, +m: Nat, +c: Nt.Ins, +rest: Fs(), +hs: Fs(), +f: Nt.Fn, +n: Nat, +e: {Nt.Fn.is_eq(g, f) == q : Bool}, +a: T(Nt.Fun.is_in(hs, g, m)),
  h: T(Maybe.is_some(&2, Nt.Ins, Nt.Fun.code(Nt.Fun.find.if(q, Nt.Fun{g, m, c}, u => Nt.Fun.find(rest, f)), n))), next: T(Nt.Fun.is_in(rest, f, n)) -> T(Nt.Fun.is_in(hs, f, n))) -> T(Nt.Fun.is_in(hs, f, n)):
  match q:
    case True{}:
      %Same.fn.eq(g, f, e) : T(Nt.Fun.is_in(hs, _, n))
      %K.eq.nat(m, n, some.if(Nat.is_eq(m, n), c, h)) : T(Nt.Fun.is_in(hs, g, _))
      a
    case False{}:
      next(h)

# LEMMA
def cover.in(fs: Fs(), +hs: Fs(), +f: Nt.Fn, +n: Nat, +k: T(Cover(fs, hs)), h: T(Nt.Fun.is_in(fs, f, n))) -> T(Nt.Fun.is_in(hs, f, n)):
  match fs:
    case Nil{}:
      K.ff(T(Nt.Fun.is_in(hs, f, n)), h)
    case Con{Nt.Fun{+g, +m, +c}, +rest}:
      in.if(Nt.Fn.is_eq(g, f), g, m, c, rest, hs, f, n, {==}, K.and.l(Nt.Fun.is_in(hs, g, m), Cover(rest, hs), k), h, x => cover.in(rest, hs, f, n, K.and.r(Nt.Fun.is_in(hs, g, m), Cover(rest, hs), k), x))

def any.if(q: Bool, +g: Nt.Fn, +k: Nat, +c: Nt.Ins, +rest: Fs(), +f: Nt.Fn, +m: Nat, +n: Nat, +l: T(Nat.is_le(n, m)),
  h: T(Maybe.is_some(&2, Nt.Ins, Nt.Fun.code(Nt.Fun.find.if(q, Nt.Fun{g, k, c}, u => Nt.Fun.find(rest, f)), m))), next: T(Nt.Fun.is_in(rest, f, m)) -> T(Nt.Fun.any_takes(rest, n))) -> T(Bool.or(Nat.is_le(n, k), Nt.Fun.any_takes(rest, n))):
  match q:
    case True{}:
      %Equal.sym(Nat, k, m, K.eq.nat(k, m, some.if(Nat.is_eq(k, m), c, h))) : T(Bool.or(Nat.is_le(n, _), Nt.Fun.any_takes(rest, n)))
      %Equal.sym(Bool, Nat.is_le(n, m), True{}, l) : T(Bool.or(_, Nt.Fun.any_takes(rest, n)))
      {==}
    case False{}:
      %Equal.sym(Bool, Nt.Fun.any_takes(rest, n), True{}, next(h)) : T(Bool.or(Nat.is_le(n, k), _))
      K.or.t(Nat.is_le(n, k))

def in.any(hs: Fs(), +f: Nt.Fn, +m: Nat, +n: Nat, +l: T(Nat.is_le(n, m)), h: T(Nt.Fun.is_in(hs, f, m))) -> T(Nt.Fun.any_takes(hs, n)):
  match hs:
    case Nil{}:
      K.ff(T(Nt.Fun.any_takes(Nil{}, n)), h)
    case Con{Nt.Fun{+g, +k, +c}, +rest}:
      any.if(Nt.Fn.is_eq(g, f), g, k, c, rest, f, m, n, l, h, x => in.any(rest, f, m, n, l, x))

def takes.if(q: Bool, +g: Nt.Fn, +m: Nat, +hs: Fs(), +n: Nat, -r: Bool, +e: {Nat.is_le(n, m) == q : Bool}, a: T(Nt.Fun.is_in(hs, g, m)), h: T(Bool.or(q, r)), next: T(r) -> T(Nt.Fun.any_takes(hs, n))) -> T(Nt.Fun.any_takes(hs, n)):
  match q:
    case True{}:
      in.any(hs, g, m, n, e, a)
    case False{}:
      next(h)

# LEMMA
def cover.any(fs: Fs(), +hs: Fs(), +n: Nat, +k: T(Cover(fs, hs)), h: T(Nt.Fun.any_takes(fs, n))) -> T(Nt.Fun.any_takes(hs, n)):
  match fs:
    case Nil{}:
      K.ff(T(Nt.Fun.any_takes(hs, n)), h)
    case Con{Nt.Fun{+g, +m, +c}, +rest}:
      takes.if(Nat.is_le(n, m), g, m, hs, n, Nt.Fun.any_takes(rest, n), {==}, K.and.l(Nt.Fun.is_in(hs, g, m), Cover(rest, hs), k), h, x => cover.any(rest, hs, n, K.and.r(Nt.Fun.is_in(hs, g, m), Cover(rest, hs), k), x))

# Code
# ----

# the last part of a test becomes another
def up(a: Bool, -b: Bool, -c: Bool, h: T(a && b), k: T(b) -> T(c)) -> T(a && c):
  match a:
    case True{}:
      k(h)
    case False{}:
      h

def two(+a: Bool, -b: Bool, +c: Bool, -d: Bool, +h: T(a && b), f: T(a) -> T(c), g: T(b) -> T(d)) -> T(c && d):
  K.and.i(c, d, f(K.and.l(a, b, h)), g(K.and.r(a, b, h)))

def call(+u: Nat, +n: Nat, +fs: Fs(), +hs: Fs(), +ds: List<&2, Nat>, +d: Nat, +k: T(Cover(fs, hs)), +h: T(Nt.Call.is_valid(u, n, fs, ds, d))) -> T(Nt.Call.is_valid(u, n, hs, ds, d)):
  +l = Nat.is_lt(Nt.Fn.depth(Nt.Fn.rt{u}, ds), d)
  K.and.i(Nt.Fun.is_in(hs, Nt.Fn.rt{u}, n), l, cover.in(fs, hs, Nt.Fn.rt{u}, n, k, K.and.l(Nt.Fun.is_in(fs, Nt.Fn.rt{u}, n), l, h)), K.and.r(Nt.Fun.is_in(fs, Nt.Fn.rt{u}, n), l, h))

# LEMMA
def ins(c: Nt.Ins, +w: Bool, +n: Nat, +fs: Fs(), +hs: Fs(), +ds: List<&2, Nat>, +d: Nat, +k: T(Cover(fs, hs)), +h: T(Va.Ins.is_valid(w, c, n, fs, ds, d))) -> T(Va.Ins.is_valid(w, c, n, hs, ds, d)):
  match c:
    case Nt.Ins.let{+e, +c2}:
      up(Va.Exp.is_valid(e, n), Va.Ins.is_valid(w, c2, 1n+n, fs, ds, d), Va.Ins.is_valid(w, c2, 1n+n, hs, ds, d), h, x => ins(c2, w, 1n+n, fs, hs, ds, d, k, x))
    case Nt.Ins.if{+o, +x1, +y1, +h1, +m1}:
      two(Nt.Test.is_valid(o) && Va.Exp.is_valid(x1, n) && Va.Exp.is_valid(y1, n) && Va.Ins.is_valid(w, h1, n, fs, ds, d), Va.Ins.is_valid(w, m1, n, fs, ds, d), Nt.Test.is_valid(o) && Va.Exp.is_valid(x1, n) && Va.Exp.is_valid(y1, n) && Va.Ins.is_valid(w, h1, n, hs, ds, d), Va.Ins.is_valid(w, m1, n, hs, ds, d), h, z => up(Nt.Test.is_valid(o) && Va.Exp.is_valid(x1, n) && Va.Exp.is_valid(y1, n), Va.Ins.is_valid(w, h1, n, fs, ds, d), Va.Ins.is_valid(w, h1, n, hs, ds, d), z, x => ins(h1, w, n, fs, hs, ds, d, k, x)), x => ins(m1, w, n, fs, hs, ds, d, k, x))
    case Nt.Ins.cell{+q, +es, +c2}:
      up(Va.Exp.all_valid(es, n), Va.Ins.is_valid(w, c2, 1n+n, fs, ds, d), Va.Ins.is_valid(w, c2, 1n+n, hs, ds, d), h, x => ins(c2, w, 1n+n, fs, hs, ds, d, k, x))
    case Nt.Ins.call{+u, +es, +c2}:
      two(Va.Exp.all_valid(es, n) && Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d), Va.Ins.is_valid(w, c2, 1n+n, fs, ds, d), Va.Exp.all_valid(es, n) && Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), hs, ds, d), Va.Ins.is_valid(w, c2, 1n+n, hs, ds, d), h, z => up(Va.Exp.all_valid(es, n), Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d), Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), hs, ds, d), z, x => call(u, List.length(&2, Nt.Exp, es), fs, hs, ds, d, k, x)), x => ins(c2, w, 1n+n, fs, hs, ds, d, k, x))
    case Nt.Ins.fix{+o, +x1, +y1, +a, +u, +es, +c2}:
      two(Nt.Test.is_valid(o) && Va.Exp.is_valid(x1, n) && Va.Exp.is_valid(y1, n) && Va.Exp.is_valid(a, n) && Va.Exp.all_valid(es, n) && Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d), Va.Ins.is_valid(w, c2, 1n+n, fs, ds, d), Nt.Test.is_valid(o) && Va.Exp.is_valid(x1, n) && Va.Exp.is_valid(y1, n) && Va.Exp.is_valid(a, n) && Va.Exp.all_valid(es, n) && Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), hs, ds, d), Va.Ins.is_valid(w, c2, 1n+n, hs, ds, d), h, z => up(Nt.Test.is_valid(o) && Va.Exp.is_valid(x1, n) && Va.Exp.is_valid(y1, n) && Va.Exp.is_valid(a, n) && Va.Exp.all_valid(es, n), Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), fs, ds, d), Nt.Call.is_valid(u, List.length(&2, Nt.Exp, es), hs, ds, d), z, x => call(u, List.length(&2, Nt.Exp, es), fs, hs, ds, d, k, x)), x => ins(c2, w, 1n+n, fs, hs, ds, d, k, x))
    case Nt.Ins.store{+a, +q, +e, +c2}:
      up(Va.Exp.is_valid(a, n) && Va.Exp.is_valid(e, n), Va.Ins.is_valid(w, c2, n, fs, ds, d), Va.Ins.is_valid(w, c2, n, hs, ds, d), h, x => ins(c2, w, n, fs, hs, ds, d, k, x))
    case Nt.Ins.set{+i, +e, +c2}:
      up(Va.Reg.is_valid(i) && Va.Exp.is_valid(e, n), Va.Ins.is_valid(w, c2, n, fs, ds, d), Va.Ins.is_valid(w, c2, n, hs, ds, d), h, x => ins(c2, w, n, fs, hs, ds, d, k, x))
    case Nt.Ins.put{+a, +x1, +e, +c2}:
      up(Va.Exp.is_valid(a, n) && Va.Exp.is_valid(x1, n) && Va.Exp.is_valid(e, n), Va.Ins.is_valid(w, c2, n, fs, ds, d), Va.Ins.is_valid(w, c2, n, hs, ds, d), h, x => ins(c2, w, n, fs, hs, ds, d, k, x))
    case Nt.Ins.grow{+e, +c2}:
      up(Va.Exp.is_valid(e, n) && Va.Exp.is_asked(w, e), Va.Ins.is_valid(w, c2, 1n+n, fs, ds, d), Va.Ins.is_valid(w, c2, 1n+n, hs, ds, d), h, x => ins(c2, w, 1n+n, fs, hs, ds, d, k, x))
    case Nt.Ins.flat_get{+e, +c2}:
      up(Va.Exp.is_valid(e, n), Va.Ins.is_valid(w, c2, 1n+n, fs, ds, d), Va.Ins.is_valid(w, c2, 1n+n, hs, ds, d), h, x => ins(c2, w, 1n+n, fs, hs, ds, d, k, x))
    case Nt.Ins.flat_set{+a, +e, +c2}:
      up(Va.Exp.is_valid(a, n) && Va.Exp.is_valid(e, n), Va.Ins.is_valid(w, c2, n, fs, ds, d), Va.Ins.is_valid(w, c2, n, hs, ds, d), h, x => ins(c2, w, n, fs, hs, ds, d, k, x))
    case Nt.Ins.flat_grow{+e, +c2}:
      up(Va.Exp.is_valid(e, n) && Va.Exp.is_asked(w, e), Va.Ins.is_valid(w, c2, 1n+n, fs, ds, d), Va.Ins.is_valid(w, c2, 1n+n, hs, ds, d), h, x => ins(c2, w, 1n+n, fs, hs, ds, d, k, x))
    case Nt.Ins.jump{+f, +es}:
      two(Va.Exp.all_valid(es, n) && Nt.Fun.is_in(fs, f, List.length(&2, Nt.Exp, es)), Nat.is_le(Nt.Fn.depth(f, ds), d), Va.Exp.all_valid(es, n) && Nt.Fun.is_in(hs, f, List.length(&2, Nt.Exp, es)), Nat.is_le(Nt.Fn.depth(f, ds), d), h, z => up(Va.Exp.all_valid(es, n), Nt.Fun.is_in(fs, f, List.length(&2, Nt.Exp, es)), Nt.Fun.is_in(hs, f, List.length(&2, Nt.Exp, es)), z, x => cover.in(fs, hs, f, List.length(&2, Nt.Exp, es), k, x)), x => x)
    case Nt.Ins.goto{+e, +es}:
      two(Va.Exp.is_valid(e, n) && Va.Exp.all_valid(es, n) && Nt.Fun.any_takes(fs, List.length(&2, Nt.Exp, es)), Nat.is_le(Nt.Call.limit(), d), Va.Exp.is_valid(e, n) && Va.Exp.all_valid(es, n) && Nt.Fun.any_takes(hs, List.length(&2, Nt.Exp, es)), Nat.is_le(Nt.Call.limit(), d), h, z => up(Va.Exp.is_valid(e, n) && Va.Exp.all_valid(es, n), Nt.Fun.any_takes(fs, List.length(&2, Nt.Exp, es)), Nt.Fun.any_takes(hs, List.length(&2, Nt.Exp, es)), z, x => cover.any(fs, hs, List.length(&2, Nt.Exp, es), k, x)), x => x)
    case Nt.Ins.ret{+e}:
      h
    case Nt.Ins.trap{}:
      h

# LEMMA
def funs(gs: Fs(), +w: Bool, +fs: Fs(), +hs: Fs(), +ds: List<&2, Nat>, +k: T(Cover(fs, hs)), +h: T(Va.Fun.all_valid(w, gs, fs, ds))) -> T(Va.Fun.all_valid(w, gs, hs, ds)):
  match gs:
    case Nil{}:
      {==}
    case Con{Nt.Fun{+f, +n, +c}, +rest}:
      +a = Nat.is_lt(n, Nt.Fun.limit())
      +d = Nt.Fn.depth(f, ds)
      two(a && Va.Ins.is_valid(w, c, n, fs, ds, d), Va.Fun.all_valid(w, rest, fs, ds), a && Va.Ins.is_valid(w, c, n, hs, ds, d), Va.Fun.all_valid(w, rest, hs, ds), h,
        x => up(a, Va.Ins.is_valid(w, c, n, fs, ds, d), Va.Ins.is_valid(w, c, n, hs, ds, d), x, y => ins(c, w, n, fs, hs, ds, d, k, y)), x => funs(rest, w, fs, hs, ds, k, x))
