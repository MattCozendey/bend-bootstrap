# roles: the bounds of the new program
# ====================================
#
# A program of a role has a list of bounds: those of the runtime, one for each function that starts the source program, and those of
# the functions of the role.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/same.bend as Same
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/valid.bend as V
import ./valid_block_spec.bend as Bs
import ./valid_grow.bend as G
import ./valid_more.bend as M
import ./valid_need.bend as N
import ./valid_site.bend as Si
import ./valid_sub.bend as S

def Funs() -> Data:
  List<&2, Nt.Fun>

def Nats() -> Data:
  List<&2, Nat>

def Join(xs: Nats(), ys: Nats()) -> Nats():
  List.append(&2, Nat, xs, ys)

# Lists of numbers
# ----------------

def Drop(k: Nat, xs: Nats()) -> Nats():
  match k xs:
    case 0n xs:
      xs
    case 1n+_ Nil{}:
      Nil{}
    case 1n+p Con{_, rest}:
      Drop(p, rest)

def Rest(xs: Nats()) -> Nats():
  match xs:
    case Nil{}:
      Nil{}
    case Con{_, rest}:
      rest

def drop.next(k: Nat, xs: Nats()) -> {Rest(Drop(k, xs)) == Drop(1n+k, xs) : Nats()}:
  match k xs:
    case 0n Nil{}:
      {==}
    case 0n Con{_, _}:
      {==}
    case 1n+_ Nil{}:
      {==}
    case 1n+(+p) Con{_, +rest}:
      drop.next(p, rest)

def drop.tail(k: Nat, +w: Nats(), +s: Nats(), e: {Drop(k, w) == s : Nats()}) -> {Drop(1n+k, w) == Rest(s) : Nats()}:
  %drop.next(k, w) : {_ == Rest(s) : Nats()}
  Equal.cong(Nats(), Nats(), r => Rest(r), Drop(k, w), s, e)

def Head(xs: Nats()) -> Maybe<&2, Nat>:
  match xs:
    case Nil{}:
      None{}
    case Con{x, _}:
      Some{x}

def head.get(xs: Nats(), k: Nat) -> {Head(Drop(k, xs)) == List.get(&2, Nat, xs, k) : Maybe<&2, Nat>}:
  match xs k:
    case Nil{} 0n:
      {==}
    case Nil{} 1n+_:
      {==}
    case Con{_, _} 0n:
      {==}
    case Con{_, +rest} 1n+(+p):
      head.get(rest, p)

def get.at(+xs: Nats(), +k: Nat, +s: Nats(), e: {Drop(k, xs) == s : Nats()}) -> {List.get(&2, Nat, xs, k) == Head(s) : Maybe<&2, Nat>}:
  %head.get(xs, k) : {_ == Head(s) : Maybe<&2, Nat>}
  Equal.cong(Nats(), Maybe<&2, Nat>, r => Head(r), Drop(k, xs), s, e)

# Bounds
# ------

def Small(+x: Nat) -> Data:
  {Nat.min(x, Nt.Call.limit()) == x : Nat}

def Smalls(es: Nats()) -> Data:
  match es:
    case Nil{}:
      Unit
    case Con{x, rest}:
      K.P2(Small(x), Smalls(rest))

def depth.at(+u: Nat, +x: Nat, +s: Nats(), +ds: Nats(), e: {Drop(u, ds) == Con{x, s} : Nats()}, small: Small(x)) -> {Nt.Fn.depth(Nt.Fn.rt{u}, ds) == x : Nat}:
  %Equal.sym(Maybe<&2, Nat>, List.get(&2, Nat, ds, u), Some{x}, get.at(ds, u, Con{x, s}, e)) : {Nat.min(Maybe.default(&2, Nat, _, Nt.Call.limit()), Nt.Call.limit()) == x : Nat}
  small

def depth.none(+u: Nat, +ds: Nats(), e: {Drop(u, ds) == Nil{} : Nats()}) -> {Nt.Fn.depth(Nt.Fn.rt{u}, ds) == 14n : Nat}:
  %Equal.sym(Maybe<&2, Nat>, List.get(&2, Nat, ds, u), None{}, get.at(ds, u, Nil{}, e)) : {Nat.min(Maybe.default(&2, Nat, _, Nt.Call.limit()), Nt.Call.limit()) == 14n : Nat}
  {==}

# the bounds es from the place u on, before more
def depths.at(es: Nats(), +more: Nats(), +u: Nat, +ds: Nats(), +e: {Drop(u, ds) == Join(es, more) : Nats()}, small: Smalls(es)) -> Bs.Depths.at(es, u, ds):
  match es e small:
    case Nil{} _ _:
      Unit{}
    case Con{+x, +rest} +e Tuple{sx, sr}:
      (depth.at(u, x, Join(rest, more), ds, e, sx), depths.at(rest, more, 1n+u, ds, drop.tail(u, ds, Con{x, Join(rest, more)}, e), sr))

# as many bounds as functions
def Pairs(gs: Funs(), es: Nats()) -> Data:
  match gs es:
    case Nil{} Nil{}:
      Unit
    case Con{_, r} Con{_, s}:
      Pairs(r, s)
    case _ _:
      Empty

def bounds.of(gs: Funs(), es: Nats(), +u: Nat, +ds: Nats(), +n: G.Named(gs, Nt.Home.rt{}, u), p: Pairs(gs, es), d: Bs.Depths.at(es, u, ds)) -> N.Bounds(gs, es, ds):
  match gs es n p d:
    case Nil{} Nil{} _ _ _:
      Unit{}
    case Con{Nt.Fun{+f, _, _}, +r} Con{+x, +s} +n p Tuple{d, ds2}:
      +a = Nt.Fn.is_eq(f, Nt.Fn.rt{u})
      +b = Nt.Fun.are_of(r, Nt.Home.rt{}, 1n+u)
      ((%Equal.sym(Nt.Fn, f, Nt.Fn.rt{u}, Same.fn.eq(f, Nt.Fn.rt{u}, K.and.l(a, b, n))) : {Nt.Fn.depth(_, ds) == x : Nat}; d), bounds.of(r, s, 1n+u, ds, K.and.r(a, b, n), p, ds2))
    case Nil{} Con{_, _} _ p _:
      Empty.absurd(N.Bounds(gs, es, ds), p)
    case Con{_, _} Nil{} _ p _:
      Empty.absurd(N.Bounds(gs, es, ds), p)

def bounds.app(as: Funs(), xs: Nats(), +bs: Funs(), +ys: Nats(), +ds: Nats(), a: N.Bounds(as, xs, ds), b: N.Bounds(bs, ys, ds)) -> N.Bounds(G.Cat(as, bs), Join(xs, ys), ds):
  match as xs a:
    case Nil{} Nil{} _:
      b
    case Con{Nt.Fun{_, _, _}, +r} Con{_, +s} Tuple{e, a}:
      (e, bounds.app(r, s, bs, ys, ds, a, b))
    case Nil{} Con{+x, +s} a:
      Empty.absurd(N.Bounds(G.Cat(Nil{}, bs), Join(Con{x, s}, ys), ds), a)
    case Con{Nt.Fun{+f, +n, +c}, +r} Nil{} a:
      Empty.absurd(N.Bounds(G.Cat(Con{Nt.Fun{f, n, c}, r}, bs), Join(Nil{}, ys), ds), a)

# The largest bound
# -----------------

def ends.small(gs: Funs()) -> Smalls(Si.ends(gs)):
  match gs:
    case Nil{}:
      Unit{}
    case Con{_, +r}:
      ({==}, ends.small(r))

def ends.pairs(gs: Funs()) -> Pairs(gs, Si.ends(gs)):
  match gs:
    case Nil{}:
      Unit{}
    case Con{_, +r}:
      ends.pairs(r)

# the functions of a home that is not the one of the runtime
def ends.def(gs: Funs(), +s: Nt.Side, +k: List<&2, Word(8n)>, +u: Nat, +ds: Nats(), +n: G.Named(gs, Nt.Home.def{s, k}, u)) -> N.Bounds(gs, Si.ends(gs), ds):
  match gs n:
    case Nil{} _:
      Unit{}
    case Con{Nt.Fun{+f, _, _}, +r} +n:
      +a = Nt.Fn.is_eq(f, Nt.Fn.def{s, k, u})
      +b = Nt.Fun.are_of(r, Nt.Home.def{s, k}, 1n+u)
      ((%Equal.sym(Nt.Fn, f, Nt.Fn.def{s, k, u}, Same.fn.eq(f, Nt.Fn.def{s, k, u}, K.and.l(a, b, n))) : {Nt.Fn.depth(_, ds) == 14n : Nat}; {==}), ends.def(r, s, k, 1n+u, ds, K.and.r(a, b, n)))

# those of the runtime past the last one that has a bound
def ends.past(gs: Funs(), +u: Nat, +ds: Nats(), +n: G.Named(gs, Nt.Home.rt{}, u), +e: {Drop(u, ds) == Nil{} : Nats()}) -> N.Bounds(gs, Si.ends(gs), ds):
  match gs n:
    case Nil{} _:
      Unit{}
    case Con{Nt.Fun{+f, _, _}, +r} +n:
      +a = Nt.Fn.is_eq(f, Nt.Fn.rt{u})
      +b = Nt.Fun.are_of(r, Nt.Home.rt{}, 1n+u)
      ((%Equal.sym(Nt.Fn, f, Nt.Fn.rt{u}, Same.fn.eq(f, Nt.Fn.rt{u}, K.and.l(a, b, n))) : {Nt.Fn.depth(_, ds) == 14n : Nat}; depth.none(u, ds, e)), ends.past(r, 1n+u, ds, K.and.r(a, b, n), drop.tail(u, ds, Nil{}, e)))

# Places
# ------

def drop.app(xs: Nats(), +ys: Nats(), +k: Nat) -> {Drop(Nat.add(List.length(&2, Nat, xs), k), Join(xs, ys)) == Drop(k, ys) : Nats()}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      drop.app(rest, ys, k)

def fun.app(xs: Funs(), +ys: Funs(), +k: Nat) -> {G.Drop(Nat.add(List.length(&2, Nt.Fun, xs), k), G.Cat(xs, ys)) == G.Drop(k, ys) : Funs()}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      fun.app(rest, ys, k)

def drop.add(k: Nat, +i: Nat, +xs: Nats()) -> {Drop(k, Drop(i, xs)) == Drop(Nat.add(k, i), xs) : Nats()}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      %drop.next(p, Drop(i, xs)) : {_ == Drop(1n+Nat.add(p, i), xs) : Nats()}
      %Equal.sym(Nats(), Drop(p, Drop(i, xs)), Drop(Nat.add(p, i), xs), drop.add(p, i, xs)) : {Rest(_) == Drop(1n+Nat.add(p, i), xs) : Nats()}
      drop.next(Nat.add(p, i), xs)

def fun.add(k: Nat, +i: Nat, +xs: Funs()) -> {G.Drop(k, G.Drop(i, xs)) == G.Drop(Nat.add(k, i), xs) : Funs()}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      %G.drop.next(p, G.Drop(i, xs)) : {_ == G.Drop(1n+Nat.add(p, i), xs) : Funs()}
      %Equal.sym(Funs(), G.Drop(p, G.Drop(i, xs)), G.Drop(Nat.add(p, i), xs), fun.add(p, i, xs)) : {G.Rest(_) == G.Drop(1n+Nat.add(p, i), xs) : Funs()}
      G.drop.next(Nat.add(p, i), xs)

def ends.len(gs: Funs()) -> {List.length(&2, Nat, Si.ends(gs)) == List.length(&2, Nt.Fun, gs) : Nat}:
  match gs:
    case Nil{}:
      {==}
    case Con{_, +r}:
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, Nat, Si.ends(r)), List.length(&2, Nt.Fun, r), ends.len(r))

# as a test, for a list that Bend can count
# -----------------------------------------

def are.these(gs: Funs(), es: Nats(), +ds: Nats()) -> Bool:
  match gs es:
    case Nil{} Nil{}:
      True{}
    case Con{Nt.Fun{f, _, _}, r} Con{e, s}:
      Nat.is_eq(Nt.Fn.depth(f, ds), e) && are.these(r, s, ds)
    case _ _:
      False{}

def these.bounds(gs: Funs(), es: Nats(), +ds: Nats(), +h: V.T(are.these(gs, es, ds))) -> N.Bounds(gs, es, ds):
  match gs es h:
    case Nil{} Nil{} _:
      Unit{}
    case Con{Nt.Fun{+f, _, _}, +r} Con{+e, +s} +h:
      +a = Nat.is_eq(Nt.Fn.depth(f, ds), e)
      (K.eq.nat(Nt.Fn.depth(f, ds), e, K.and.l(a, are.these(r, s, ds), h)), these.bounds(r, s, ds, K.and.r(a, are.these(r, s, ds), h)))
    case Nil{} Con{_, _} h:
      K.ff(N.Bounds(gs, es, ds), h)
    case Con{Nt.Fun{_, _, _}, _} Nil{} h:
      K.ff(N.Bounds(gs, es, ds), h)

# From a test to the parts of it
# ------------------------------

def are.of(gs: Funs(), es: Nats(), +fs: Funs(), +ds: Nats(), b: N.Bounds(gs, es, ds), +h: M.Valid(gs, fs, ds)) -> N.Are(gs, es, fs, ds):
  match gs es b h:
    case Nil{} Nil{} _ _:
      Unit{}
    case Con{Nt.Fun{+f, +n, +c}, +r} Con{+x, +s} Tuple{e, b} +h:
      ((M.valid.small(f, n, c, r, fs, ds, h), (%e : V.T(Nt.Ins.is_valid(c, n, fs, ds, _)); M.valid.code(f, n, c, r, fs, ds, h))), are.of(r, s, fs, ds, b, M.valid.rest(f, n, c, r, fs, ds, h)))
    case Nil{} Con{_, _} b _:
      Empty.absurd(N.Are(gs, es, fs, ds), b)
    case Con{Nt.Fun{_, _, _}, _} Nil{} b _:
      Empty.absurd(N.Are(gs, es, fs, ds), b)

# all functions gs in the program fs, with bounds in ds, are valid in a larger program
def moved(+gs: Funs(), +es: Nats(), +fs: Funs(), +hs: Funs(), +ds: Nats(), +xs: Nats(), s: S.Sub(fs, hs), b: N.Bounds(gs, es, ds), h: M.Valid(gs, fs, ds)) -> N.Are(gs, es, hs, Join(ds, xs)):
  S.are.sub(gs, es, fs, hs, ds, xs, s, are.of(gs, es, fs, ds, b, h))
