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

# Blocks
# ------

def way.eq(a: Fl.Way, b: Fl.Way, h: {Fl.Way.is_eq(a, b) == True{} : Bool}) -> {a == b : Fl.Way}:
  match a b:
    case Fl.Way.run{} Fl.Way.run{}:
      {==}
    case Fl.Way.run{} Fl.Way.fun{+d2}:
      K.ff({Fl.Way.run{} == Fl.Way.fun{d2} : Fl.Way}, h)
    case Fl.Way.run{} Fl.Way.exp{}:
      K.ff({Fl.Way.run{} == Fl.Way.exp{} : Fl.Way}, h)
    case Fl.Way.run{} Fl.Way.frame{}:
      K.ff({Fl.Way.run{} == Fl.Way.frame{} : Fl.Way}, h)
    case Fl.Way.fun{+d1} Fl.Way.run{}:
      K.ff({Fl.Way.fun{d1} == Fl.Way.run{} : Fl.Way}, h)
    case Fl.Way.fun{True{}} Fl.Way.fun{True{}}:
      {==}
    case Fl.Way.fun{True{}} Fl.Way.fun{False{}}:
      K.ff({Fl.Way.fun{True{}} == Fl.Way.fun{False{}} : Fl.Way}, h)
    case Fl.Way.fun{False{}} Fl.Way.fun{True{}}:
      K.ff({Fl.Way.fun{False{}} == Fl.Way.fun{True{}} : Fl.Way}, h)
    case Fl.Way.fun{False{}} Fl.Way.fun{False{}}:
      {==}
    case Fl.Way.fun{+d1} Fl.Way.exp{}:
      K.ff({Fl.Way.fun{d1} == Fl.Way.exp{} : Fl.Way}, h)
    case Fl.Way.fun{+d1} Fl.Way.frame{}:
      K.ff({Fl.Way.fun{d1} == Fl.Way.frame{} : Fl.Way}, h)
    case Fl.Way.exp{} Fl.Way.run{}:
      K.ff({Fl.Way.exp{} == Fl.Way.run{} : Fl.Way}, h)
    case Fl.Way.exp{} Fl.Way.fun{+d2}:
      K.ff({Fl.Way.exp{} == Fl.Way.fun{d2} : Fl.Way}, h)
    case Fl.Way.exp{} Fl.Way.exp{}:
      {==}
    case Fl.Way.exp{} Fl.Way.frame{}:
      K.ff({Fl.Way.exp{} == Fl.Way.frame{} : Fl.Way}, h)
    case Fl.Way.frame{} Fl.Way.run{}:
      K.ff({Fl.Way.frame{} == Fl.Way.run{} : Fl.Way}, h)
    case Fl.Way.frame{} Fl.Way.fun{+d2}:
      K.ff({Fl.Way.frame{} == Fl.Way.fun{d2} : Fl.Way}, h)
    case Fl.Way.frame{} Fl.Way.exp{}:
      K.ff({Fl.Way.frame{} == Fl.Way.exp{} : Fl.Way}, h)
    case Fl.Way.frame{} Fl.Way.frame{}:
      {==}

def block.eq(b: Fl.Block, +f: Nt.Fn, +w: Fl.Way, +n: Nat, +c: Fl.Code, +h: {Sl.Block.same(b, f, w, n, c) == True{} : Bool}) -> {b == Fl.Block{f, w, n, c} : Fl.Block}:
  match b:
    case Fl.Block{+g, +v, +m, +d}:
      %Equal.sym(Nt.Fn, f, g, Sam.fn.eq(f, g, K.and.l(Nt.Fn.is_eq(f, g), Fl.Way.is_eq(v, w) && (Nat.is_eq(m, n) && Sl.Code.same(d, c)), h))) : {Fl.Block{g, v, m, d} == Fl.Block{_, w, n, c} : Fl.Block}
      %way.eq(v, w, K.and.l(Fl.Way.is_eq(v, w), Nat.is_eq(m, n) && Sl.Code.same(d, c), K.and.r(Nt.Fn.is_eq(f, g), Fl.Way.is_eq(v, w) && (Nat.is_eq(m, n) && Sl.Code.same(d, c)), h))) : {Fl.Block{g, v, m, d} == Fl.Block{g, _, n, c} : Fl.Block}
      %Sm.nat(m, n, K.and.l(Nat.is_eq(m, n), Sl.Code.same(d, c), K.and.r(Fl.Way.is_eq(v, w), Nat.is_eq(m, n) && Sl.Code.same(d, c), K.and.r(Nt.Fn.is_eq(f, g), Fl.Way.is_eq(v, w) && (Nat.is_eq(m, n) && Sl.Code.same(d, c)), h)))) : {Fl.Block{g, v, m, d} == Fl.Block{g, v, _, c} : Fl.Block}
      %Sm.code(d, c, K.and.r(Nat.is_eq(m, n), Sl.Code.same(d, c), K.and.r(Fl.Way.is_eq(v, w), Nat.is_eq(m, n) && Sl.Code.same(d, c), K.and.r(Nt.Fn.is_eq(f, g), Fl.Way.is_eq(v, w) && (Nat.is_eq(m, n) && Sl.Code.same(d, c)), h)))) : {Fl.Block{g, v, m, d} == Fl.Block{g, v, m, _} : Fl.Block}
      {==}

def has.eq(b: Maybe<&2, Fl.Block>, +f: Nt.Fn, +w: Fl.Way, +n: Nat, +c: Fl.Code, +h: {Sl.Block.has(b, f, w, n, c) == True{} : Bool}) -> {b == Some{Fl.Block{f, w, n, c}} : Maybe<&2, Fl.Block>}:
  match b:
    case None{}:
      K.ff({None{} == Some{Fl.Block{f, w, n, c}} : Maybe<&2, Fl.Block>}, h)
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
      K.P2(At(bs, u, First(New{h, f, u, v})), At(bs, v, Second(New{h, f, u, v})))

# b is Array.new in the home h
def Is.new(+h: Nt.Home, +all: List<&2, Fl.Block>, +b: Fl.Block) -> Data:
  Sigma<&2, &2, Nt.Fn, +f => Sigma<&2, &2, Nat, +u => Sigma<&2, &2, Nat, +v => K.P2(Has(New{h, f, u, v}, all), {b == Start(New{h, f, u, v}) : Fl.Block})>>>

# f is a function of the block b of the home h, whose blocks are all
def Made(+h: Nt.Home, +all: List<&2, Fl.Block>, +b: Fl.Block, +f: Nt.Fun) -> Data:
  Either<&2, &2, {f == Sl.Block.fun(b) : Nt.Fun}, K.P2(Is.new(h, all, b), {f == Sl.Fun.fast(b) : Nt.Fun})>

def new.is(b: Fl.Block, +h: Nt.Home, +all: List<&2, Fl.Block>, +u: Nat, +v: Nat, +e: {Sl.Walk.is(Sl.Walk.new{u, v}, h, all, b) == True{} : Bool}) -> Is.new(h, all, b):
  match b:
    case Fl.Block{+f, +w, +n, +c}:
      +a = Sl.Block.same(Fl.Block{f, w, n, c}, f, Fl.Way.run{}, 3n, Sl.Code.new(f, Nt.Home.fn(h, u)))
      +b1 = Sl.Blocks.has(all, u, Nt.Home.fn(h, u), Fl.Way.frame{}, 4n, Fl.Code.push{Nt.Home.fn(h, v), [Sl.Loc(0n)], Fl.Code.jump{f, [Sl.Loc(3n), Sl.Loc(2n), Sl.Loc(1n)]}})
      +b2 = Sl.Blocks.has(all, v, Nt.Home.fn(h, v), Fl.Way.frame{}, 2n, Fl.Code.op{Fl.Op.ctor{Sl.Name.node(), [Sl.Loc(1n), Sl.Loc(0n)]}, Fl.Code.ret{Sl.Loc(2n)}})
      +e2 = {K.and.r(a, b1 && b2, e) : {(b1 && b2) == True{} : Bool}}
      (f, (u, (v, ((has.eq(List.get(&2, Fl.Block, all, u), Nt.Home.fn(h, u), Fl.Way.frame{}, 4n, Fl.Code.push{Nt.Home.fn(h, v), [Sl.Loc(0n)], Fl.Code.jump{f, [Sl.Loc(3n), Sl.Loc(2n), Sl.Loc(1n)]}}, K.and.l(b1, b2, e2)),
        has.eq(List.get(&2, Fl.Block, all, v), Nt.Home.fn(h, v), Fl.Way.frame{}, 2n, Fl.Code.op{Fl.Op.ctor{Sl.Name.node(), [Sl.Loc(1n), Sl.Loc(0n)]}, Fl.Code.ret{Sl.Loc(2n)}}, K.and.r(b1, b2, e2))),
        block.eq(Fl.Block{f, w, n, c}, f, Fl.Way.run{}, 3n, Sl.Code.new(f, Nt.Home.fn(h, u)), K.and.l(a, b1 && b2, e))))))

def walk.made(t: Sl.Walk, +h: Nt.Home, +all: List<&2, Fl.Block>, +b: Fl.Block, +e: {Sl.Walk.is(t, h, all, b) == True{} : Bool}) -> Made(h, all, b, Sl.Fun.walk(t, b)):
  match t:
    case Sl.Walk.new{+u, +v}:
      Inr{(new.is(b, h, all, u, v, e), {==})}
    case Sl.Walk.size{_, _}:
      Inl{{==}}
    case Sl.Walk.get{_, _}:
      Inl{{==}}
    case Sl.Walk.set{_, _}:
      Inl{{==}}
    case Sl.Walk.none{}:
      Inl{{==}}

def sure.made(z: Bool, +t: Sl.Walk, +h: Nt.Home, +all: List<&2, Fl.Block>, +b: Fl.Block, +e: {Sl.Walk.is(t, h, all, b) == z : Bool}) -> Made(h, all, b, Sl.Fun.walk(Sl.Walk.if(z, t), b)):
  match z:
    case True{}:
      walk.made(t, h, all, b, e)
    case False{}:
      Inl{{==}}

def block.made(b: Fl.Block, +h: Nt.Home, +all: List<&2, Fl.Block>) -> Made(h, all, b, Sl.Fun.walk(Sl.Walk.of(h, all, b), b)):
  match b:
    case Fl.Block{+f, +w, +n, +c}:
      +t = Sl.Walk.guess(n, Sl.Code.frames(Sl.Walk.depth(), c, Nil{}), all)
      sure.made(Sl.Walk.is(t, h, all, Fl.Block{f, w, n, c}), t, h, all, Fl.Block{f, w, n, c}, {==})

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
    case Con{+b, +r}:
      (Inl{{==}}, each.are(r, h, all))

def walk.are(bs: List<&2, Fl.Block>, +h: Nt.Home, +all: List<&2, Fl.Block>) -> Each(h, all, bs, Sl.Funs.walk(bs, h, all)):
  match bs:
    case Nil{}:
      Unit{}
    case Con{+b, +r}:
      (block.made(b, h, all), walk.are(r, h, all))

def if.are(z: Bool, +bs: List<&2, Fl.Block>) -> Each(Sl.Blocks.home(bs), bs, bs, Sl.Funs.if(z, bs)):
  match z:
    case True{}:
      walk.are(bs, Sl.Blocks.home(bs), bs)
    case False{}:
      each.are(bs, Sl.Blocks.home(bs), bs)

# FACT
def funs.are(+bs: List<&2, Fl.Block>) -> Each(Sl.Blocks.home(bs), bs, bs, Sl.Blocks.sel(bs)):
  if.are(Sl.Blocks.are_open(bs), bs)
