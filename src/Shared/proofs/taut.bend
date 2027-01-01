# Formulas that always hold
# =========================
#
# A formula over some Bools holds for all of them when it holds for each choice, and this is computed. A choice stops as soon as the
# formula has a value, so the first Bools should be the ones that decide most.

import Base
import ./kit.bend as K

type F is Data:
  F.v{i: Nat}
  F.t{}
  F.not{a: F}
  F.and{a: F, b: F}
  F.or{a: F, b: F}
  # b when a, else True
  F.so{a: F, b: F}
  # a and b are one
  F.same{a: F, b: F}
  # x when c, else y
  F.if{c: F, x: F, y: F}

def Env() -> Data:
  List<&2, Bool>

def nth(i: Nat, bs: Env()) -> Bool:
  match i bs:
    case _ Nil{}:
      False{}
    case 0n Con{b, _}:
      b
    case 1n+j Con{_, rest}:
      nth(j, rest)

def so(a: Bool, b: Bool) -> Bool:
  match a:
    case True{}:
      b
    case False{}:
      True{}

def same(a: Bool, b: Bool) -> Bool:
  match a:
    case True{}:
      b
    case False{}:
      Bool.not(b)

def pick(c: Bool, x: Bool, y: Bool) -> Bool:
  match c:
    case True{}:
      x
    case False{}:
      y

def Val(f: F, +bs: Env()) -> Bool:
  match f:
    case F.v{i}:
      nth(i, bs)
    case F.t{}:
      True{}
    case F.not{a}:
      Bool.not(Val(a, bs))
    case F.and{a, b}:
      Bool.and(Val(a, bs), Val(b, bs))
    case F.or{a, b}:
      Bool.or(Val(a, bs), Val(b, bs))
    case F.so{a, b}:
      so(Val(a, bs), Val(b, bs))
    case F.same{a, b}:
      same(Val(a, bs), Val(b, bs))
    case F.if{c, x, y}:
      pick(Val(c, bs), Val(x, bs), Val(y, bs))

# A value that may not be known yet
# ---------------------------------

type T is Data:
  T.y{}
  T.n{}
  T.u{}

def T.of(b: Bool) -> T:
  match b:
    case True{}:
      T.y{}
    case False{}:
      T.n{}

def T.not(a: T) -> T:
  match a:
    case T.y{}:
      T.n{}
    case T.n{}:
      T.y{}
    case T.u{}:
      T.u{}

def T.and(a: T, b: T) -> T:
  match a b:
    case T.y{} b:
      b
    case T.n{} _:
      T.n{}
    case T.u{} T.n{}:
      T.n{}
    case T.u{} T.y{}:
      T.u{}
    case T.u{} T.u{}:
      T.u{}

def T.same(a: T, b: T) -> T:
  match a:
    case T.y{}:
      b
    case T.n{}:
      T.not(b)
    case T.u{}:
      T.u{}

def T.if(c: T, x: T, y: T) -> T:
  match c:
    case T.y{}:
      x
    case T.n{}:
      y
    case T.u{}:
      T.u{}

def T.nth(i: Nat, bs: Env()) -> T:
  match i bs:
    case _ Nil{}:
      T.u{}
    case 0n Con{b, _}:
      T.of(b)
    case 1n+j Con{_, rest}:
      T.nth(j, rest)

def Try(f: F, +bs: Env()) -> T:
  match f:
    case F.v{i}:
      T.nth(i, bs)
    case F.t{}:
      T.y{}
    case F.not{a}:
      T.not(Try(a, bs))
    case F.and{a, b}:
      T.and(Try(a, bs), Try(b, bs))
    case F.or{a, b}:
      T.not(T.and(T.not(Try(a, bs)), T.not(Try(b, bs))))
    case F.so{a, b}:
      T.not(T.and(Try(a, bs), T.not(Try(b, bs))))
    case F.same{a, b}:
      T.same(Try(a, bs), Try(b, bs))
    case F.if{c, x, y}:
      T.if(Try(c, bs), Try(x, bs), Try(y, bs))

# x is the value b, when it is known
def Fits(x: T, b: Bool) -> Data:
  match x:
    case T.y{}:
      {b == True{} : Bool}
    case T.n{}:
      {b == False{} : Bool}
    case T.u{}:
      Unit

def fits.of(b: Bool) -> Fits(T.of(b), b):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def fits.not(x: T, -b: Bool, h: Fits(x, b)) -> Fits(T.not(x), Bool.not(b)):
  match x:
    case T.y{}:
      Equal.cong(Bool, Bool, z => Bool.not(z), b, True{}, h)
    case T.n{}:
      Equal.cong(Bool, Bool, z => Bool.not(z), b, False{}, h)
    case T.u{}:
      Unit{}

def and.n(a: Bool, -b: Bool, h: {b == False{} : Bool}) -> {Bool.and(a, b) == False{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      {==}

def fits.is(x: T, -a: Bool, -b: Bool, e: {a == b : Bool}, h: Fits(x, a)) -> Fits(x, b):
  %e : Fits(x, _)
  h

def fits.and(x: T, y: T, +a: Bool, -b: Bool, +h: Fits(x, a), g: Fits(y, b)) -> Fits(T.and(x, y), Bool.and(a, b)):
  match x y:
    case T.y{} +y:
      %Equal.sym(Bool, a, True{}, h) : Fits(y, Bool.and(_, b))
      g
    case T.n{} _:
      %Equal.sym(Bool, a, False{}, h) : {Bool.and(_, b) == False{} : Bool}
      {==}
    case T.u{} T.n{}:
      and.n(a, b, g)
    case T.u{} T.y{}:
      Unit{}
    case T.u{} T.u{}:
      Unit{}

def fits.same(x: T, +y: T, -a: Bool, -b: Bool, h: Fits(x, a), g: Fits(y, b)) -> Fits(T.same(x, y), same(a, b)):
  match x:
    case T.y{}:
      %Equal.sym(Bool, a, True{}, h) : Fits(y, same(_, b))
      g
    case T.n{}:
      %Equal.sym(Bool, a, False{}, h) : Fits(T.not(y), same(_, b))
      fits.not(y, b, g)
    case T.u{}:
      Unit{}

def fits.if(x: T, +y: T, +z: T, -c: Bool, -a: Bool, -b: Bool, h: Fits(x, c), g: Fits(y, a), k: Fits(z, b)) -> Fits(T.if(x, y, z), pick(c, a, b)):
  match x:
    case T.y{}:
      %Equal.sym(Bool, c, True{}, h) : Fits(y, pick(_, a, b))
      g
    case T.n{}:
      %Equal.sym(Bool, c, False{}, h) : Fits(z, pick(_, a, b))
      k
    case T.u{}:
      Unit{}

def or.is(a: Bool, b: Bool) -> {Bool.not(Bool.and(Bool.not(a), Bool.not(b))) == Bool.or(a, b) : Bool}:
  match a b:
    case True{} _:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def so.is(a: Bool, b: Bool) -> {Bool.not(Bool.and(a, Bool.not(b))) == so(a, b) : Bool}:
  match a b:
    case False{} _:
      {==}
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}

def nth.fits(i: Nat, bs: Env(), +cs: Env()) -> Fits(T.nth(i, bs), nth(i, List.append(&2, Bool, bs, cs))):
  match i bs:
    case _ Nil{}:
      Unit{}
    case 0n Con{b, _}:
      fits.of(b)
    case 1n+j Con{_, rest}:
      nth.fits(j, rest, cs)

def try.fits(f: F, +bs: Env(), +cs: Env()) -> Fits(Try(f, bs), Val(f, List.append(&2, Bool, bs, cs))):
  match f:
    case F.v{i}:
      nth.fits(i, bs, cs)
    case F.t{}:
      {==}
    case F.not{+a}:
      fits.not(Try(a, bs), Val(a, List.append(&2, Bool, bs, cs)), try.fits(a, bs, cs))
    case F.and{+a, +b}:
      fits.and(Try(a, bs), Try(b, bs), Val(a, List.append(&2, Bool, bs, cs)), Val(b, List.append(&2, Bool, bs, cs)), try.fits(a, bs, cs), try.fits(b, bs, cs))
    case F.or{+a, +b}:
      +x = {Val(a, List.append(&2, Bool, bs, cs)) : Bool}
      +y = {Val(b, List.append(&2, Bool, bs, cs)) : Bool}
      fits.is(T.not(T.and(T.not(Try(a, bs)), T.not(Try(b, bs)))), Bool.not(Bool.and(Bool.not(x), Bool.not(y))), Bool.or(x, y), or.is(x, y),
        fits.not(T.and(T.not(Try(a, bs)), T.not(Try(b, bs))), Bool.and(Bool.not(x), Bool.not(y)),
          fits.and(T.not(Try(a, bs)), T.not(Try(b, bs)), Bool.not(x), Bool.not(y), fits.not(Try(a, bs), x, try.fits(a, bs, cs)), fits.not(Try(b, bs), y, try.fits(b, bs, cs)))))
    case F.so{+a, +b}:
      +x = {Val(a, List.append(&2, Bool, bs, cs)) : Bool}
      +y = {Val(b, List.append(&2, Bool, bs, cs)) : Bool}
      fits.is(T.not(T.and(Try(a, bs), T.not(Try(b, bs)))), Bool.not(Bool.and(x, Bool.not(y))), so(x, y), so.is(x, y),
        fits.not(T.and(Try(a, bs), T.not(Try(b, bs))), Bool.and(x, Bool.not(y)), fits.and(Try(a, bs), T.not(Try(b, bs)), x, Bool.not(y), try.fits(a, bs, cs), fits.not(Try(b, bs), y, try.fits(b, bs, cs)))))
    case F.same{+a, +b}:
      fits.same(Try(a, bs), Try(b, bs), Val(a, List.append(&2, Bool, bs, cs)), Val(b, List.append(&2, Bool, bs, cs)), try.fits(a, bs, cs), try.fits(b, bs, cs))
    case F.if{+c, +a, +b}:
      fits.if(Try(c, bs), Try(a, bs), Try(b, bs), Val(c, List.append(&2, Bool, bs, cs)), Val(a, List.append(&2, Bool, bs, cs)), Val(b, List.append(&2, Bool, bs, cs)),
        try.fits(c, bs, cs), try.fits(a, bs, cs), try.fits(b, bs, cs))

# All choices
# -----------

def All.if(x: T, more: Unit -> Bool) -> Bool:
  match x:
    case T.y{}:
      True{}
    case T.n{}:
      False{}
    case T.u{}:
      more(Unit{})

def push(bs: Env(), b: Bool) -> Env():
  List.append(&2, Bool, bs, [b])

# k of a list that is written out. A checker leaves an argument as it is, so without this each look at the list would make all of its
# pushes again
def back(xs: Env(), r: Env(), k: @+z: Env() -> Bool) -> Bool:
  match xs:
    case Nil{}:
      k(r)
    case Con{x, rest}:
      back(rest, Con{x, r}, k)

def turned(xs: Env(), r: Env(), k: @+z: Env() -> Bool) -> Bool:
  match xs:
    case Nil{}:
      back(r, Nil{}, k)
    case Con{x, rest}:
      turned(rest, Con{x, r}, k)

def turned.is(xs: Env(), +r: Env(), -k: @+z: Env() -> Bool) -> {turned(xs, r, k) == back(r, xs, k) : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      turned.is(rest, Con{x, r}, k)

# n: how many are not chosen yet
def All(n: Nat, +f: F, +bs: Env()) -> Bool:
  match n:
    case 0n:
      All.if(Try(f, bs), u => False{})
    case 1n++m:
      All.if(Try(f, bs), u => Bool.and(turned(push(bs, True{}), Nil{}, +z => All(m, f, z)), turned(push(bs, False{}), Nil{}, +z => All(m, f, z))))

def push.is(bs: Env(), -b: Bool, -cs: Env()) -> {List.append(&2, Bool, push(bs, b), cs) == List.append(&2, Bool, bs, Con{b, cs}) : Env()}:
  match bs:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      Equal.cong(Env(), Env(), z => Con{a, z}, List.append(&2, Bool, push(rest, b), cs), List.append(&2, Bool, rest, Con{b, cs}), push.is(rest, b, cs))

def all.if(x: T, -more: Unit -> Bool, -v: Bool, h: {All.if(x, more) == True{} : Bool}, f: Fits(x, v), g: {more(Unit{}) == True{} : Bool} -> {v == True{} : Bool}) -> {v == True{} : Bool}:
  match x:
    case T.y{}:
      f
    case T.n{}:
      K.ff({v == True{} : Bool}, h)
    case T.u{}:
      g(h)

def Len(n: Nat, cs: Env()) -> Data:
  match n cs:
    case 0n Nil{}:
      Unit
    case 1n+m Con{_, rest}:
      Len(m, rest)
    case 0n Con{_, _}:
      Empty
    case 1n+_ Nil{}:
      Empty

def all.is(n: Nat, +f: F, +bs: Env(), cs: Env(), l: Len(n, cs), +h: {All(n, f, bs) == True{} : Bool}) -> {Val(f, List.append(&2, Bool, bs, cs)) == True{} : Bool}:
  match n cs:
    case 0n +cs:
      all.if(Try(f, bs), u => False{}, Val(f, List.append(&2, Bool, bs, cs)), h, try.fits(f, bs, cs), e => K.ff({Val(f, List.append(&2, Bool, bs, cs)) == True{} : Bool}, e))
    case 1n++m Nil{}:
      Empty.absurd({Val(f, List.append(&2, Bool, bs, Nil{})) == True{} : Bool}, l)
    case 1n++m Con{True{}, +rest}:
      all.if(Try(f, bs), u => Bool.and(turned(push(bs, True{}), Nil{}, +z => All(m, f, z)), turned(push(bs, False{}), Nil{}, +z => All(m, f, z))), Val(f, List.append(&2, Bool, bs, Con{True{}, rest})), h, try.fits(f, bs, Con{True{}, rest}),
        e => (%push.is(bs, True{}, rest) : {Val(f, _) == True{} : Bool}; all.is(m, f, push(bs, True{}), rest, l, (%turned.is(push(bs, True{}), Nil{}, +z => All(m, f, z)) : {_ == True{} : Bool}; K.and.l(turned(push(bs, True{}), Nil{}, +z => All(m, f, z)), turned(push(bs, False{}), Nil{}, +z => All(m, f, z)), e)))))
    case 1n++m Con{False{}, +rest}:
      all.if(Try(f, bs), u => Bool.and(turned(push(bs, True{}), Nil{}, +z => All(m, f, z)), turned(push(bs, False{}), Nil{}, +z => All(m, f, z))), Val(f, List.append(&2, Bool, bs, Con{False{}, rest})), h, try.fits(f, bs, Con{False{}, rest}),
        e => (%push.is(bs, False{}, rest) : {Val(f, _) == True{} : Bool}; all.is(m, f, push(bs, False{}), rest, l, (%turned.is(push(bs, False{}), Nil{}, +z => All(m, f, z)) : {_ == True{} : Bool}; K.and.r(turned(push(bs, True{}), Nil{}, +z => All(m, f, z)), turned(push(bs, False{}), Nil{}, +z => All(m, f, z)), e)))))

# From facts to a fact
# --------------------

def Facts(fs: List<&2, F>, +bs: Env()) -> Data:
  match fs:
    case Nil{}:
      Unit
    case Con{f, rest}:
      K.P2({Val(f, bs) == True{} : Bool}, Facts(rest, bs))

def Goal(fs: List<&2, F>, g: F) -> F:
  match fs:
    case Nil{}:
      g
    case Con{f, rest}:
      F.so{f, Goal(rest, g)}

def so.get(a: Bool, -b: Bool, e: {a == True{} : Bool}, h: {so(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      K.ff({b == True{} : Bool}, e)

def facts.get(fs: List<&2, F>, +g: F, +bs: Env(), hs: Facts(fs, bs), h: {Val(Goal(fs, g), bs) == True{} : Bool}) -> {Val(g, bs) == True{} : Bool}:
  match fs hs:
    case Nil{} _:
      h
    case Con{+f, +rest} Tuple{e, hs}:
      facts.get(rest, g, bs, hs, so.get(Val(f, bs), Val(Goal(rest, g), bs), e, h))

# LAW: what holds for all choices holds. n: how many Bools there are
def by(+n: Nat, +fs: List<&2, F>, +g: F, +bs: Env(), hs: Facts(fs, bs), l: Len(n, bs), h: {All(n, Goal(fs, g), Nil{}) == True{} : Bool}) -> {Val(g, bs) == True{} : Bool}:
  facts.get(fs, g, bs, hs, all.is(n, Goal(fs, g), Nil{}, bs, l, h))

# A use, so that our solver checks how fast this is
def real(+a: Bool, +b: Bool, +c: Bool, h: {so(a, b) == True{} : Bool}, g: {so(b, c) == True{} : Bool}) -> {so(a, c) == True{} : Bool}:
  by(3n, [F.so{F.v{0n}, F.v{1n}}, F.so{F.v{1n}, F.v{2n}}], F.so{F.v{0n}, F.v{2n}}, [a, b, c], Tuple{h, Tuple{g, Unit{}}}, Unit{}, {==})
