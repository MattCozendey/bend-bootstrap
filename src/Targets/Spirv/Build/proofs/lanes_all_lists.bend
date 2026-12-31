# Lists of numbers that have each one once, and lists of offers
# =============================================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ./lanes_state.bend as T
import ./lanes_all.bend as S

def Nums() -> Data:
  List<&2, Nat>

def On(xs: Nums(), ys: Nums()) -> Nums():
  List.append(&2, Nat, xs, ys)

def on.on(xs: Nums(), +ys: Nums(), +zs: Nums()) -> {On(On(xs, ys), zs) == On(xs, On(ys, zs)) : Nums()}:
  K.app.assoc(Nat, xs, ys, zs)

def Once(+xs: Nums()) -> Data:
  {T.Nats.once(xs) == True{} : Bool}

# How often
# ---------

def Bit(b: Bool) -> Nat:
  Bool.pick(Nat, b, 1n, 0n)

def count.app(xs: Nums(), +ys: Nums(), +x: Nat) -> {S.Count(On(xs, ys), x) == Nat.add(S.Count(xs, x), S.Count(ys, x)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+y, +rest}:
      Equal.trans(Nat, Nat.add(Bit(Nat.is_eq(x, y)), S.Count(On(rest, ys), x)), Nat.add(Bit(Nat.is_eq(x, y)), Nat.add(S.Count(rest, x), S.Count(ys, x))), Nat.add(Nat.add(Bit(Nat.is_eq(x, y)), S.Count(rest, x)), S.Count(ys, x)),
        Equal.cong(Nat, Nat, z => Nat.add(Bit(Nat.is_eq(x, y)), z), S.Count(On(rest, ys), x), Nat.add(S.Count(rest, x), S.Count(ys, x)), count.app(rest, ys, x)),
        Equal.sym(Nat, Nat.add(Nat.add(Bit(Nat.is_eq(x, y)), S.Count(rest, x)), S.Count(ys, x)), Nat.add(Bit(Nat.is_eq(x, y)), Nat.add(S.Count(rest, x), S.Count(ys, x))), K.add.assoc(Bit(Nat.is_eq(x, y)), S.Count(rest, x), S.Count(ys, x))))

def none.if(b: Bool, +n: Nat, +r: Bool, h: {Bool.or(b, r) == False{} : Bool}, ih: {r == False{} : Bool} -> {n == 0n : Nat}) -> {Nat.add(Bit(b), n) == 0n : Nat}:
  match b:
    case True{}:
      K.ft({1n+n == 0n : Nat}, h)
    case False{}:
      ih(h)

def has.none(xs: Nums(), +x: Nat, h: {T.Nats.has(xs, x) == False{} : Bool}) -> {S.Count(xs, x) == 0n : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+y, +rest}:
      none.if(Nat.is_eq(x, y), S.Count(rest, x), T.Nats.has(rest, x), h, k => has.none(rest, x, k))

def has.if(b: Bool, +n: Nat, +r: Bool, h: {Nat.add(Bit(b), n) == 0n : Nat}, ih: {n == 0n : Nat} -> {r == False{} : Bool}) -> {Bool.or(b, r) == False{} : Bool}:
  match b:
    case True{}:
      K.ft({True{} == False{} : Bool}, Equal.sym(Bool, False{}, True{}, Equal.cong(Nat, Bool, z => Nat.is_eq(z, 0n), 1n+n, 0n, h)))
    case False{}:
      ih(h)

def none.has(xs: Nums(), +x: Nat, h: {S.Count(xs, x) == 0n : Nat}) -> {T.Nats.has(xs, x) == False{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+y, +rest}:
      has.if(Nat.is_eq(x, y), S.Count(rest, x), T.Nats.has(rest, x), h, k => none.has(rest, x, k))

def one.if(b: Bool, +x: Nat, +y: Nat, +rest: Nums(), +e: {Nat.is_eq(x, y) == b : Bool}, h: {T.Nats.has(rest, y) == False{} : Bool}, ih: Gc.Le(S.Count(rest, x), 1n)) -> Gc.Le(Nat.add(Bit(b), S.Count(rest, x)), 1n):
  match b:
    case True{}:
      %Equal.sym(Nat, S.Count(rest, x), 0n, (%Equal.sym(Nat, x, y, K.eq.nat(x, y, e)) : {S.Count(rest, _) == 0n : Nat}; has.none(rest, y, h))) : Gc.Le(1n+_, 1n)
      {==}
    case False{}:
      ih

# a number is there at most once
def once.count(xs: Nums(), +x: Nat, +h: Once(xs)) -> Gc.Le(S.Count(xs, x), 1n):
  match xs:
    case Nil{}:
      {==}
    case Con{+y, +rest}:
      one.if(Nat.is_eq(x, y), x, y, rest, {==}, K.not.t(T.Nats.has(rest, y), K.and.l(Bool.not(T.Nats.has(rest, y)), T.Nats.once(rest), h)), once.count(rest, x, K.and.r(Bool.not(T.Nats.has(rest, y)), T.Nats.once(rest), h)))

# each number of zs is at most once in xs
def Each.one(zs: Nums(), +xs: Nums()) -> Bool:
  match zs:
    case Nil{}:
      True{}
    case Con{+z, rest}:
      Nat.is_le(S.Count(xs, z), 1n) && Each.one(rest, xs)

def each.down(zs: Nums(), +y: Nat, +xs: Nums(), +h: {Each.one(zs, Con{y, xs}) == True{} : Bool}) -> {Each.one(zs, xs) == True{} : Bool}:
  match zs:
    case Nil{}:
      {==}
    case Con{+z, +rest}:
      K.and.i(Nat.is_le(S.Count(xs, z), 1n), Each.one(rest, xs), K.le.trans(S.Count(xs, z), S.Count(Con{y, xs}, z), 1n, K.le.right(Bit(Nat.is_eq(z, y)), S.Count(xs, z)), K.and.l(Nat.is_le(S.Count(Con{y, xs}, z), 1n), Each.one(rest, Con{y, xs}), h)),
        each.down(rest, y, xs, K.and.r(Nat.is_le(S.Count(Con{y, xs}, z), 1n), Each.one(rest, Con{y, xs}), h)))

def not.has(+rest: Nums(), +y: Nat, h: Gc.Le(Nat.add(Bit(Nat.is_eq(y, y)), S.Count(rest, y)), 1n)) -> {Bool.not(T.Nats.has(rest, y)) == True{} : Bool}:
  +a = {(%K.eq.refl(y) : Gc.Le(Nat.add(Bit(_), S.Count(rest, y)), 1n); h) : Gc.Le(1n+S.Count(rest, y), 1n)}
  %Equal.sym(Bool, T.Nats.has(rest, y), False{}, none.has(rest, y, K.le.zero(S.Count(rest, y), a))) : {Bool.not(_) == True{} : Bool}
  {==}

def each.once(xs: Nums(), +h: {Each.one(xs, xs) == True{} : Bool}) -> Once(xs):
  match xs:
    case Nil{}:
      {==}
    case Con{+y, +rest}:
      K.and.i(Bool.not(T.Nats.has(rest, y)), T.Nats.once(rest), not.has(rest, y, K.and.l(Nat.is_le(S.Count(Con{y, rest}, y), 1n), Each.one(rest, Con{y, rest}), h)),
        each.once(rest, each.down(rest, y, rest, K.and.r(Nat.is_le(S.Count(Con{y, rest}, y), 1n), Each.one(rest, Con{y, rest}), h))))

def few.each(zs: Nums(), +xs: Nums(), +ys: Nums(), +f: {S.Each.few(zs, xs, ys) == True{} : Bool}, +h: Once(ys)) -> {Each.one(zs, xs) == True{} : Bool}:
  match zs:
    case Nil{}:
      {==}
    case Con{+z, +rest}:
      K.and.i(Nat.is_le(S.Count(xs, z), 1n), Each.one(rest, xs), K.le.trans(S.Count(xs, z), S.Count(ys, z), 1n, K.and.l(Nat.is_le(S.Count(xs, z), S.Count(ys, z)), S.Each.few(rest, xs, ys), f), once.count(ys, z, h)),
        few.each(rest, xs, ys, K.and.r(Nat.is_le(S.Count(xs, z), S.Count(ys, z)), S.Each.few(rest, xs, ys), f), h))

# FEWER ARE THERE ONCE TOO
def few.once(+xs: Nums(), +ys: Nums(), +f: S.Few(xs, ys), +h: Once(ys)) -> Once(xs):
  each.once(xs, few.each(xs, xs, ys, f, h))

def at.if(b: Bool, +x: Nat, +z: Nat, +n: Nat, +xs: Nums(), +ys: Nums(), +e: {Nat.is_eq(x, z) == b : Bool}, a: Gc.Le(S.Count(xs, z), S.Count(ys, z)), ih: Gc.Alt({n == 0n : Nat}, Gc.Le(S.Count(xs, x), S.Count(ys, x)))) -> Gc.Alt({Nat.add(Bit(b), n) == 0n : Nat}, Gc.Le(S.Count(xs, x), S.Count(ys, x))):
  match b:
    case True{}:
      Inr{(%Equal.sym(Nat, x, z, K.eq.nat(x, z, e)) : Gc.Le(S.Count(xs, _), S.Count(ys, _)); a)}
    case False{}:
      ih

def each.at(zs: Nums(), +xs: Nums(), +ys: Nums(), +x: Nat, +f: {S.Each.few(zs, xs, ys) == True{} : Bool}) -> Gc.Alt({S.Count(zs, x) == 0n : Nat}, Gc.Le(S.Count(xs, x), S.Count(ys, x))):
  match zs:
    case Nil{}:
      Inl{{==}}
    case Con{+z, +rest}:
      at.if(Nat.is_eq(x, z), x, z, S.Count(rest, x), xs, ys, {==}, K.and.l(Nat.is_le(S.Count(xs, z), S.Count(ys, z)), S.Each.few(rest, xs, ys), f), each.at(rest, xs, ys, x, K.and.r(Nat.is_le(S.Count(xs, z), S.Count(ys, z)), S.Each.few(rest, xs, ys), f)))

def few.or(+xs: Nums(), +ys: Nums(), +x: Nat, o: Gc.Alt({S.Count(xs, x) == 0n : Nat}, Gc.Le(S.Count(xs, x), S.Count(ys, x)))) -> Gc.Le(S.Count(xs, x), S.Count(ys, x)):
  match o:
    case Inl{e}:
      %Equal.sym(Nat, S.Count(xs, x), 0n, e) : Gc.Le(_, S.Count(ys, x))
      K.le.of_zero(S.Count(ys, x))
    case Inr{l}:
      l

def few.at(+xs: Nums(), +ys: Nums(), +x: Nat, +f: S.Few(xs, ys)) -> Gc.Le(S.Count(xs, x), S.Count(ys, x)):
  few.or(xs, ys, x, each.at(xs, xs, ys, x, f))

# A part of a list
# ----------------

def le.frame(+a: Nat, +b: Nat, +u: Nat, +t: Nat, h: Gc.Le(u, t)) -> Gc.Le(Nat.add(a, Nat.add(u, b)), Nat.add(a, Nat.add(t, b))):
  %K.add.comm(b, u) : Gc.Le(Nat.add(a, _), Nat.add(a, Nat.add(t, b)))
  %K.add.comm(b, t) : Gc.Le(Nat.add(a, Nat.add(b, u)), Nat.add(a, _))
  K.le.mono(a, Nat.add(b, u), Nat.add(b, t), K.le.mono(b, u, t, h))

def count.three(+a: Nums(), +u: Nums(), +b: Nums(), +x: Nat) -> {S.Count(On(a, On(u, b)), x) == Nat.add(S.Count(a, x), Nat.add(S.Count(u, x), S.Count(b, x))) : Nat}:
  Equal.trans(Nat, S.Count(On(a, On(u, b)), x), Nat.add(S.Count(a, x), S.Count(On(u, b), x)), Nat.add(S.Count(a, x), Nat.add(S.Count(u, x), S.Count(b, x))), count.app(a, On(u, b), x),
    Equal.cong(Nat, Nat, z => Nat.add(S.Count(a, x), z), S.Count(On(u, b), x), Nat.add(S.Count(u, x), S.Count(b, x)), count.app(u, b, x)))

def part.at(+a: Nums(), +u: Nums(), +t: Nums(), +b: Nums(), +x: Nat, +f: S.Few(u, t)) -> Gc.Le(S.Count(On(a, On(u, b)), x), S.Count(On(a, On(t, b)), x)):
  %Equal.sym(Nat, S.Count(On(a, On(u, b)), x), Nat.add(S.Count(a, x), Nat.add(S.Count(u, x), S.Count(b, x))), count.three(a, u, b, x)) : Gc.Le(_, S.Count(On(a, On(t, b)), x))
  %Equal.sym(Nat, S.Count(On(a, On(t, b)), x), Nat.add(S.Count(a, x), Nat.add(S.Count(t, x), S.Count(b, x))), count.three(a, t, b, x)) : Gc.Le(Nat.add(S.Count(a, x), Nat.add(S.Count(u, x), S.Count(b, x))), _)
  le.frame(S.Count(a, x), S.Count(b, x), S.Count(u, x), S.Count(t, x), few.at(u, t, x, f))

def part.each(zs: Nums(), +a: Nums(), +u: Nums(), +t: Nums(), +b: Nums(), +f: S.Few(u, t)) -> {S.Each.few(zs, On(a, On(u, b)), On(a, On(t, b))) == True{} : Bool}:
  match zs:
    case Nil{}:
      {==}
    case Con{+z, +rest}:
      K.and.i(Nat.is_le(S.Count(On(a, On(u, b)), z), S.Count(On(a, On(t, b)), z)), S.Each.few(rest, On(a, On(u, b)), On(a, On(t, b))), part.at(a, u, t, b, z, f), part.each(rest, a, u, t, b, f))

# fewer in the middle
def part.once(+a: Nums(), +u: Nums(), +t: Nums(), +b: Nums(), +f: S.Few(u, t), +h: Once(On(a, On(t, b)))) -> Once(On(a, On(u, b))):
  few.once(On(a, On(u, b)), On(a, On(t, b)), part.each(On(a, On(u, b)), a, u, t, b, f), h)

# One more, and one less
# ----------------------

def le.none(+n: Nat, h: Gc.Le(1n+n, 1n)) -> {n == 0n : Nat}:
  K.le.zero(n, h)

# a number that is there once is nowhere else
def rest.none(+a: Nums(), +x: Nat, +b: Nums(), +h: Once(On(a, Con{x, b}))) -> {S.Count(On(a, b), x) == 0n : Nat}:
  %Equal.sym(Nat, S.Count(On(a, b), x), Nat.add(S.Count(a, x), S.Count(b, x)), count.app(a, b, x)) : {_ == 0n : Nat}
  le.none(Nat.add(S.Count(a, x), S.Count(b, x)), (%K.add.succ(S.Count(a, x), S.Count(b, x)) : Gc.Le(_, 1n);
    (%K.eq.refl(x) : Gc.Le(Nat.add(S.Count(a, x), Nat.add(Bit(_), S.Count(b, x))), 1n); %count.app(a, Con{x, b}, x) : Gc.Le(_, 1n); once.count(On(a, Con{x, b}), x, h))))

def less.once(+a: Nums(), +x: Nat, +b: Nums(), +h: Once(On(a, Con{x, b}))) -> Once(On(a, b)):
  part.once(a, Nil{}, [x], b, {==}, h)

def more.if(c: Bool, +a: Nums(), +x: Nat, +b: Nums(), +z: Nat, +e: {Nat.is_eq(z, x) == c : Bool}, +n: {S.Count(On(a, b), x) == 0n : Nat}, +h: Once(On(a, b))) -> Gc.Le(Nat.add(S.Count(a, z), Nat.add(Bit(c), S.Count(b, z))), 1n):
  match c:
    case True{}:
      %Equal.sym(Nat, Nat.add(S.Count(a, z), 1n+S.Count(b, z)), 1n+Nat.add(S.Count(a, z), S.Count(b, z)), K.add.succ(S.Count(a, z), S.Count(b, z))) : Gc.Le(_, 1n)
      %count.app(a, b, z) : Gc.Le(1n+_, 1n)
      %Equal.sym(Nat, S.Count(On(a, b), z), 0n, (%Equal.sym(Nat, z, x, K.eq.nat(z, x, e)) : {S.Count(On(a, b), _) == 0n : Nat}; n)) : Gc.Le(1n+_, 1n)
      {==}
    case False{}:
      %count.app(a, b, z) : Gc.Le(_, 1n)
      once.count(On(a, b), z, h)

def more.each(zs: Nums(), +a: Nums(), +x: Nat, +b: Nums(), +n: {S.Count(On(a, b), x) == 0n : Nat}, +h: Once(On(a, b))) -> {Each.one(zs, On(a, Con{x, b})) == True{} : Bool}:
  match zs:
    case Nil{}:
      {==}
    case Con{+z, +rest}:
      K.and.i(Nat.is_le(S.Count(On(a, Con{x, b}), z), 1n), Each.one(rest, On(a, Con{x, b})), (%Equal.sym(Nat, S.Count(On(a, Con{x, b}), z), Nat.add(S.Count(a, z), S.Count(Con{x, b}, z)), count.app(a, Con{x, b}, z)) : Gc.Le(_, 1n); more.if(Nat.is_eq(z, x), a, x, b, z, {==}, n, h)), more.each(rest, a, x, b, n, h))

def more.once(+a: Nums(), +x: Nat, +b: Nums(), +n: {S.Count(On(a, b), x) == 0n : Nat}, +h: Once(On(a, b))) -> Once(On(a, Con{x, b})):
  each.once(On(a, Con{x, b}), more.each(On(a, Con{x, b}), a, x, b, n, h))

# Offers
# ------

def Names() -> Data:
  S.Names()

def Join(xs: Names(), ys: Names()) -> Names():
  List.append(&2, S.Name, xs, ys)

def has.r(xs: Names(), +ys: Names(), +n: S.Name, h: S.Has(ys, n)) -> S.Has(Join(xs, ys), n):
  match xs:
    case Nil{}:
      h
    case Con{_, +rest}:
      Inr{has.r(rest, ys, n, h)}

def has.l.or(+x: S.Name, +rest: Names(), +ys: Names(), +n: S.Name, h: Gc.Alt({x == n : S.Name}, S.Has(rest, n)), ih: S.Has(rest, n) -> S.Has(Join(rest, ys), n)) -> S.Has(Join(Con{x, rest}, ys), n):
  match h:
    case Inl{e}:
      Inl{e}
    case Inr{k}:
      Inr{ih(k)}

def has.l(xs: Names(), +ys: Names(), +n: S.Name, h: S.Has(xs, n)) -> S.Has(Join(xs, ys), n):
  match xs:
    case Nil{}:
      Empty.absurd(S.Has(ys, n), h)
    case Con{+x, +rest}:
      has.l.or(x, rest, ys, n, h, k => has.l(rest, ys, n, k))

def all.weak(xs: Names(), +y: S.Name, +ys: Names(), h: S.All.has(xs, ys)) -> S.All.has(xs, Con{y, ys}):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+x, +rest}:
      (a, b) = h
      (Inr{a}, all.weak(rest, y, ys, b))

def all.refl(xs: Names()) -> S.All.has(xs, xs):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+x, +rest}:
      (Inl{{==}}, all.weak(rest, x, rest, all.refl(rest)))

def all.at.or(+x: S.Name, +rest: Names(), +ys: Names(), +n: S.Name, b: S.Has(ys, x), h: Gc.Alt({x == n : S.Name}, S.Has(rest, n)), ih: S.Has(rest, n) -> S.Has(ys, n)) -> S.Has(ys, n):
  match h:
    case Inl{e}:
      %e : S.Has(ys, _)
      b
    case Inr{k}:
      ih(k)

def all.at(xs: Names(), +ys: Names(), +n: S.Name, a: S.All.has(xs, ys), h: S.Has(xs, n)) -> S.Has(ys, n):
  match xs:
    case Nil{}:
      Empty.absurd(S.Has(ys, n), h)
    case Con{+x, +rest}:
      (b, c) = a
      all.at.or(x, rest, ys, n, b, h, k => all.at(rest, ys, n, c, k))

def all.join(xs: Names(), +ys: Names(), +zs: Names(), a: S.All.has(xs, zs), b: S.All.has(ys, zs)) -> S.All.has(Join(xs, ys), zs):
  match xs:
    case Nil{}:
      b
    case Con{+x, +rest}:
      (c, d) = a
      (c, all.join(rest, ys, zs, d, b))

def all.trans(xs: Names(), +ys: Names(), +zs: Names(), a: S.All.has(xs, ys), +b: S.All.has(ys, zs)) -> S.All.has(xs, zs):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+x, +rest}:
      (c, d) = a
      (all.at(ys, zs, x, b, c), all.trans(rest, ys, zs, d, b))

def all.r(xs: Names(), +ys: Names()) -> S.All.has(ys, Join(xs, ys)):
  match xs:
    case Nil{}:
      all.refl(ys)
    case Con{+x, +rest}:
      all.weak(ys, x, Join(rest, ys), all.r(rest, ys))

def all.l(xs: Names(), +ys: Names()) -> S.All.has(xs, Join(xs, ys)):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+x, +rest}:
      (Inl{{==}}, all.weak(rest, x, Join(rest, ys), all.l(rest, ys)))

# the middle part may be another one, when all of it is there
def all.part(+a: Names(), +u: Names(), +t: Names(), +b: Names(), h: S.All.has(u, t)) -> S.All.has(Join(a, Join(u, b)), Join(a, Join(t, b))):
  all.join(a, Join(u, b), Join(a, Join(t, b)), all.l(a, Join(t, b)), all.trans(Join(u, b), Join(t, b), Join(a, Join(t, b)), all.join(u, b, Join(t, b), all.trans(u, t, Join(t, b), h, all.l(t, b)), all.r(t, b)), all.r(a, Join(t, b))))

def one.sub(+xs: Names(), +ys: Names(), +a: S.All.has(xs, ys), o: S.One(ys)) -> S.One(xs):
  +id => +p => +q => h => k => o(id, p, q, all.at(xs, ys, S.Name{id, p}, a, h), all.at(xs, ys, S.Name{id, q}, a, k))

def name.id(n: S.Name) -> Nat:
  match n:
    case S.Name{id, _}:
      id

def name.offer(n: S.Name) -> T.Offer:
  match n:
    case S.Name{_, o}:
      o

# an offer that is named has a number that is there
def not.none(-G: Type, +n: Nat, h: {1n+n == 0n : Nat}) -> G:
  K.ft(G, Equal.sym(Bool, False{}, True{}, Equal.cong(Nat, Bool, z => Nat.is_eq(z, 0n), 1n+n, 0n, h)))

def add.none(a: Nat, +b: Nat, h: {Nat.add(a, b) == 0n : Nat}) -> {b == 0n : Nat}:
  match a:
    case 0n:
      h
    case 1n+(+p):
      not.none({b == 0n : Nat}, Nat.add(p, b), h)

def fresh.or(-G: Type, +id: Nat, +o: T.Offer, +j: Nat, +q: T.Offer, +rest: Names(), +n: {Nat.add(Bit(Nat.is_eq(id, j)), S.Count(S.Names.ids(rest), id)) == 0n : Nat}, h: Gc.Alt({S.Name{j, q} == S.Name{id, o} : S.Name}, S.Has(rest, S.Name{id, o})),
  ih: {S.Count(S.Names.ids(rest), id) == 0n : Nat} -> S.Has(rest, S.Name{id, o}) -> G) -> G:
  match h:
    case Inl{+e}:
      not.none(G, S.Count(S.Names.ids(rest), id), (%K.eq.refl(id) : {Nat.add(Bit(_), S.Count(S.Names.ids(rest), id)) == 0n : Nat}; %Equal.cong(S.Name, Nat, z => name.id(z), S.Name{j, q}, S.Name{id, o}, e) : {Nat.add(Bit(Nat.is_eq(id, _)), S.Count(S.Names.ids(rest), id)) == 0n : Nat}; n))
    case Inr{k}:
      ih(add.none(Bit(Nat.is_eq(id, j)), S.Count(S.Names.ids(rest), id), n), k)

def fresh.not(xs: Names(), -G: Type, +id: Nat, +o: T.Offer, +n: {S.Count(S.Names.ids(xs), id) == 0n : Nat}, h: S.Has(xs, S.Name{id, o})) -> G:
  match xs:
    case Nil{}:
      Empty.absurd(G, h)
    case Con{S.Name{+j, +q}, +rest}:
      fresh.or(G, id, o, j, q, rest, n, h, m => k => fresh.not(rest, G, id, o, m, k))

def one.more.or(+xs: Names(), +id: Nat, +o: T.Offer, +n: {S.Count(S.Names.ids(xs), id) == 0n : Nat}, h: S.One(xs), +j: Nat, +p: T.Offer, +q: T.Offer, a: Gc.Alt({S.Name{id, o} == S.Name{j, p} : S.Name}, S.Has(xs, S.Name{j, p})), b: Gc.Alt({S.Name{id, o} == S.Name{j, q} : S.Name}, S.Has(xs, S.Name{j, q}))) -> {p == q : T.Offer}:
  match a b:
    case Inl{+e} Inl{+f}:
      Equal.trans(T.Offer, p, o, q, Equal.sym(T.Offer, o, p, Equal.cong(S.Name, T.Offer, z => name.offer(z), S.Name{id, o}, S.Name{j, p}, e)), Equal.cong(S.Name, T.Offer, z => name.offer(z), S.Name{id, o}, S.Name{j, q}, f))
    case Inl{+e} Inr{k}:
      fresh.not(xs, {p == q : T.Offer}, id, q, n, (%Equal.sym(Nat, id, j, Equal.cong(S.Name, Nat, z => name.id(z), S.Name{id, o}, S.Name{j, p}, e)) : S.Has(xs, S.Name{_, q}); k))
    case Inr{k} Inl{+f}:
      fresh.not(xs, {p == q : T.Offer}, id, p, n, (%Equal.sym(Nat, id, j, Equal.cong(S.Name, Nat, z => name.id(z), S.Name{id, o}, S.Name{j, q}, f)) : S.Has(xs, S.Name{_, p}); k))
    case Inr{k} Inr{l}:
      h(j, p, q, k, l)

def one.more(+xs: Names(), +id: Nat, +o: T.Offer, +n: {S.Count(S.Names.ids(xs), id) == 0n : Nat}, h: S.One(xs)) -> S.One(Con{S.Name{id, o}, xs}):
  +j => +p => +q => a => b => one.more.or(xs, id, o, n, h, j, p, q, a, b)
