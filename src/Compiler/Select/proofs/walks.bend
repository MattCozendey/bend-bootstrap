# Select: the functions of a home
# ===============================
#
# funs.are: each function of a home is the code of its block; or the block is Array.new, and the
# function tries to make a flat array first.

import Base
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../../Shared/proofs/kit.bend as K
import ../impl.bend as Sl
import ./same.bend as Sm
import ../../Native/proofs/same.bend as Sam
import ../../../Shared/proofs/split.bend as By

# Blocks
# ------

def way.eq(a: Fl.Way, b: Fl.Way, h: {Fl.Way.is_eq(a, b) == True{} : Bool}) -> {a == b : Fl.Way}:
  match a b:
    case Fl.Way.run{} Fl.Way.run{}:
      {==}
    case Fl.Way.run{} Fl.Way.fun{_}:
      K.ff({a == b : Fl.Way}, h)
    case Fl.Way.run{} Fl.Way.exp{}:
      K.ff({a == b : Fl.Way}, h)
    case Fl.Way.run{} Fl.Way.frame{}:
      K.ff({a == b : Fl.Way}, h)
    case Fl.Way.fun{_} Fl.Way.run{}:
      K.ff({a == b : Fl.Way}, h)
    case Fl.Way.fun{True{}} Fl.Way.fun{True{}}:
      {==}
    case Fl.Way.fun{True{}} Fl.Way.fun{False{}}:
      K.ff({a == b : Fl.Way}, h)
    case Fl.Way.fun{False{}} Fl.Way.fun{True{}}:
      K.ff({a == b : Fl.Way}, h)
    case Fl.Way.fun{False{}} Fl.Way.fun{False{}}:
      {==}
    case Fl.Way.fun{_} Fl.Way.exp{}:
      K.ff({a == b : Fl.Way}, h)
    case Fl.Way.fun{_} Fl.Way.frame{}:
      K.ff({a == b : Fl.Way}, h)
    case Fl.Way.exp{} Fl.Way.run{}:
      K.ff({a == b : Fl.Way}, h)
    case Fl.Way.exp{} Fl.Way.fun{_}:
      K.ff({a == b : Fl.Way}, h)
    case Fl.Way.exp{} Fl.Way.exp{}:
      {==}
    case Fl.Way.exp{} Fl.Way.frame{}:
      K.ff({a == b : Fl.Way}, h)
    case Fl.Way.frame{} Fl.Way.run{}:
      K.ff({a == b : Fl.Way}, h)
    case Fl.Way.frame{} Fl.Way.fun{_}:
      K.ff({a == b : Fl.Way}, h)
    case Fl.Way.frame{} Fl.Way.exp{}:
      K.ff({a == b : Fl.Way}, h)
    case Fl.Way.frame{} Fl.Way.frame{}:
      {==}

def block.eq(b: Fl.Block, +f: Nt.Fn, +w: Fl.Way, +n: Nat, +c: Fl.Code, +h: {Sl.Block.same(b, f, w, n, c) == True{} : Bool}) -> {b == Fl.Block{f, w, n, c} : Fl.Block}:
  match b:
    case Fl.Block{+g, +v, +m, +d}:
      %Equal.sym(Nt.Fn, f, g, Sam.fn.eq(f, g, K.and.l(Nt.Fn.is_eq(f, g), Fl.Way.is_eq(v, w) && (Nat.is_eq(m, n) && Sl.Code.same(d, c)), h))) : {b == Fl.Block{_, w, n, c} : Fl.Block}
      %way.eq(v, w, K.and.l(Fl.Way.is_eq(v, w), Nat.is_eq(m, n) && Sl.Code.same(d, c), K.and.r(Nt.Fn.is_eq(f, g), Fl.Way.is_eq(v, w) && (Nat.is_eq(m, n) && Sl.Code.same(d, c)), h))) : {b == Fl.Block{g, _, n, c} : Fl.Block}
      %Sm.nat(m, n, K.and.l(Nat.is_eq(m, n), Sl.Code.same(d, c), K.and.r(Fl.Way.is_eq(v, w), Nat.is_eq(m, n) && Sl.Code.same(d, c), K.and.r(Nt.Fn.is_eq(f, g), Fl.Way.is_eq(v, w) && (Nat.is_eq(m, n) && Sl.Code.same(d, c)), h)))) : {b == Fl.Block{g, v, _, c} : Fl.Block}
      %Sm.code(d, c, K.and.r(Nat.is_eq(m, n), Sl.Code.same(d, c), K.and.r(Fl.Way.is_eq(v, w), Nat.is_eq(m, n) && Sl.Code.same(d, c), K.and.r(Nt.Fn.is_eq(f, g), Fl.Way.is_eq(v, w) && (Nat.is_eq(m, n) && Sl.Code.same(d, c)), h)))) : {b == Fl.Block{g, v, m, _} : Fl.Block}
      {==}

def has.eq(b: Maybe<&2, Fl.Block>, +f: Nt.Fn, +w: Fl.Way, +n: Nat, +c: Fl.Code, +h: {Sl.Block.has(b, f, w, n, c) == True{} : Bool}) -> {b == Some{Fl.Block{f, w, n, c}} : Maybe<&2, Fl.Block>}:
  match b:
    case None{}:
      K.ff({b == Some{Fl.Block{f, w, n, c}} : Maybe<&2, Fl.Block>}, h)
    case Some{+b0}:
      Equal.cong(Fl.Block, Maybe<&2, Fl.Block>, x => Some{x}, b0, Fl.Block{f, w, n, c}, block.eq(b0, f, w, n, c, h))

# Array.new as three blocks of the home h: the block f, and the numbers of its two frames
type New is Data:
  New{h: Nt.Home, f: Nt.Fn, u: Nat, v: Nat}

def Start(t: New) -> Fl.Block:
  match t:
    case New{h, +f, u, _}:
      Fl.Block{f, Fl.Way.run{}, 3n, Sl.Code.new(f, Nt.Home.fn(h, u))}

def First(t: New) -> Fl.Block:
  match t:
    case New{+h, f, u, v}:
      Fl.Block{Nt.Home.fn(h, u), Fl.Way.frame{}, 4n, Fl.Code.push{Nt.Home.fn(h, v), [Sl.Loc(0n)], Fl.Code.jump{f, [Sl.Loc(3n), Sl.Loc(2n), Sl.Loc(1n)]}}}

def Second(t: New) -> Fl.Block:
  match t:
    case New{h, _, _, v}:
      Fl.Block{Nt.Home.fn(h, v), Fl.Way.frame{}, 2n, Fl.Code.op{Fl.Op.ctor{Sl.Name.node(), [Sl.Loc(1n), Sl.Loc(0n)]}, Fl.Code.ret{Sl.Loc(2n)}}}

def At(bs: List<&2, Fl.Block>, u: Nat, b: Fl.Block) -> Data:
  {List.get(&2, Fl.Block, bs, u) == Some{b} : Maybe<&2, Fl.Block>}

# the two frames are in bs, in their places
def Has(t: New, +bs: List<&2, Fl.Block>) -> Data:
  match t:
    case New{+h, +f, +u, +v}:
      K.P2(At(bs, u, First(t)), At(bs, v, Second(t)))

# b is Array.new in the home h
def Is.new(+h: Nt.Home, +all: List<&2, Fl.Block>, +b: Fl.Block) -> Data:
  Sigma<&2, &2, Nt.Fn, +f => Sigma<&2, &2, Nat, +u => Sigma<&2, &2, Nat, +v => K.P2(Has(New{h, f, u, v}, all), {b == Start(New{h, f, u, v}) : Fl.Block})>>>

# f is a function of the block b of the home h, whose blocks are all
def Made(+h: Nt.Home, +all: List<&2, Fl.Block>, +b: Fl.Block, +f: Nt.Fun) -> Data:
  Either<&2, &2, {f == Sl.Block.fun(b) : Nt.Fun}, K.P2(Is.new(h, all, b), {f == Sl.Fun.fast(b) : Nt.Fun})>

def block.made(+b: Fl.Block, +h: Nt.Home, +all: List<&2, Fl.Block>) -> Made(h, all, b, Sl.Fun.walk(Sl.Walk.of(h, all, b), b)):
  match b:
    case Fl.Block{+f, +w, +n, +c}:
      +t = Sl.Walk.guess(n, Sl.Code.frames(Sl.Walk.depth(), c, Nil{}), all)
      By.bool.of(Sl.Walk.is(t, h, all, b), z => Made(h, all, b, Sl.Fun.walk(Sl.Walk.if(z, t), b)), +e => {\{Sl.Walk.new: +u => +v => +e4 => Inr{({\{Fl.Block: +f2 => +w2 => +n2 => +c2 => +e3 => (+a = Sl.Block.same(Fl.Block{f2, w2, n2, c2}, f2, Fl.Way.run{}, 3n, Sl.Code.new(f2, Nt.Home.fn(h, u))); +b1 = Sl.Blocks.has(all, u, Nt.Home.fn(h, u), Fl.Way.frame{}, 4n, Fl.Code.push{Nt.Home.fn(h, v), [Sl.Loc(0n)], Fl.Code.jump{f2, [Sl.Loc(3n), Sl.Loc(2n), Sl.Loc(1n)]}}); +b2 = Sl.Blocks.has(all, v, Nt.Home.fn(h, v), Fl.Way.frame{}, 2n, Fl.Code.op{Fl.Op.ctor{Sl.Name.node(), [Sl.Loc(1n), Sl.Loc(0n)]}, Fl.Code.ret{Sl.Loc(2n)}}); +e2 = {K.and.r(a, b1 && b2, e3) : {(b1 && b2) == True{} : Bool}}; (f2, (u, (v, ((has.eq(List.get(&2, Fl.Block, all, u), Nt.Home.fn(h, u), Fl.Way.frame{}, 4n, Fl.Code.push{Nt.Home.fn(h, v), [Sl.Loc(0n)], Fl.Code.jump{f2, [Sl.Loc(3n), Sl.Loc(2n), Sl.Loc(1n)]}}, K.and.l(b1, b2, e2)), has.eq(List.get(&2, Fl.Block, all, v), Nt.Home.fn(h, v), Fl.Way.frame{}, 2n, Fl.Code.op{Fl.Op.ctor{Sl.Name.node(), [Sl.Loc(1n), Sl.Loc(0n)]}, Fl.Code.ret{Sl.Loc(2n)}}, K.and.r(b1, b2, e2))), block.eq(Fl.Block{f2, w2, n2, c2}, f2, Fl.Way.run{}, 3n, Sl.Code.new(f2, Nt.Home.fn(h, u)), K.and.l(a, b1 && b2, e3))))))); \{}} : @b3: Fl.Block -> @+e3: {Sl.Walk.is(Sl.Walk.new{u, v}, h, all, b3) == True{} : Bool} -> Is.new(h, all, b3)}(b, e4), {==})}; \{Sl.Walk.size: _ => _ => +e4 => Inl{{==}}; \{Sl.Walk.get: _ => _ => +e4 => Inl{{==}}; \{Sl.Walk.set: _ => _ => +e4 => Inl{{==}}; \{Sl.Walk.none: +e4 => Inl{{==}}; \{}}}}}} : @t2: Sl.Walk -> @+e4: {Sl.Walk.is(t2, h, all, b) == True{} : Bool} -> Made(h, all, b, Sl.Fun.walk(t2, b))}(t, e), +e => Inl{{==}})

def Each(+h: Nt.Home, +all: List<&2, Fl.Block>, bs: List<&2, Fl.Block>, fs: List<&2, Nt.Fun>) -> Data:
  match bs fs:
    case Nil{} Nil{}:
      Unit
    case Con{b, r} Con{f, g}:
      K.P2(Made(h, all, b, f), Each(h, all, r, g))
    case _ _:
      Empty

def each.are(bs: List<&2, Fl.Block>, +h: Nt.Home, +all: List<&2, Fl.Block>) -> Each(h, all, bs, Sl.Blocks.each(bs)):
  match bs:
    case Nil{}:
      Unit{}
    case Con{_, +r}:
      (Inl{{==}}, each.are(r, h, all))

def walk.are(bs: List<&2, Fl.Block>, +h: Nt.Home, +all: List<&2, Fl.Block>) -> Each(h, all, bs, Sl.Funs.walk(bs, h, all)):
  match bs:
    case Nil{}:
      Unit{}
    case Con{+b, +r}:
      (block.made(b, h, all), walk.are(r, h, all))

# FACT
def funs.are(+bs: List<&2, Fl.Block>) -> Each(Sl.Blocks.home(bs), bs, bs, Sl.Blocks.sel(bs)):
  By.bool(Sl.Blocks.are_open(bs), z => Each(Sl.Blocks.home(bs), bs, bs, Sl.Funs.if(z, bs)), walk.are(bs, Sl.Blocks.home(bs), bs), each.are(bs, Sl.Blocks.home(bs), bs))
