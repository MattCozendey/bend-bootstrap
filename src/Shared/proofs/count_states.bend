# How many states there are
# =========================
#
# LEMMA inj: lists with as many digits, each below the base, are the same when their numbers are. LEMMA small: the number of n digits is below base^n. LEMMA pigeon: numbers below n, none two times, are at most n.

import Base
import ./kit.bend as K
import ./bits.bend as B

def Ns() -> Data:
  List<&2, Nat>

def Le(-a: Nat, -b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

def Len(xs: Ns()) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{_, r}:
      1n+Len(r)

def Pow(+b: Nat, n: Nat) -> Nat:
  match n:
    case 0n:
      1n
    case 1n+m:
      Nat.mul(Pow(b, m), b)

def Code(ds: Ns(), +b: Nat) -> Nat:
  match ds:
    case Nil{}:
      0n
    case Con{d, r}:
      Nat.add(d, Nat.mul(Code(r, b), b))

def Digits(ds: Ns(), +b: Nat) -> Data:
  match ds:
    case Nil{}:
      Unit
    case Con{d, r}:
      K.P2(Le(1n+d, b), Digits(r, b))

def mul.le(p: Nat, q: Nat, +b: Nat, h: Le(p, q)) -> Le(Nat.mul(p, b), Nat.mul(q, b)):
  match p q:
    case 0n +q0:
      K.le.of_zero(Nat.mul(q0, b))
    case 1n+(+p0) 1n+(+q0):
      K.le.mono(b, Nat.mul(p0, b), Nat.mul(q0, b), mul.le(p0, q0, b, h))
    case 1n+(+p0) 0n:
      K.ff(Le(Nat.mul(1n+p0, b), Nat.mul(0n, b)), h)

def right(y: Nat, +m: Nat) -> Le(m, Nat.add(y, m)):
  match y:
    case 0n:
      K.le.refl(m)
    case 1n+(+y0):
      K.le.succ(m, Nat.add(y0, m), right(y0, m))

# a digit below the base does not reach the next multiple
def up(+x: Nat, +y: Nat, +p: Nat, +q: Nat, +b: Nat, h: Le(1n+p, q), l: Le(1n+x, b)) -> Le(1n+Nat.add(x, Nat.mul(p, b)), Nat.add(y, Nat.mul(q, b))):
  +m = Nat.mul(q, b)
  K.le.trans(1n+Nat.add(x, Nat.mul(p, b)), Nat.add(b, Nat.mul(p, b)), Nat.add(y, m), B.le.add2(1n+x, Nat.mul(p, b), b, Nat.mul(p, b), l, K.le.refl(Nat.mul(p, b))),
    K.le.trans(Nat.add(b, Nat.mul(p, b)), m, Nat.add(y, m), mul.le(1n+p, q, b, h), right(y, m)))

# LEMMA
def small(ds: Ns(), +b: Nat, h: Digits(ds, b)) -> Le(1n+Code(ds, b), Pow(b, Len(ds))):
  match ds:
    case Nil{}:
      {==}
    case Con{+d, +r}:
      (l, k) = h
      up(d, 0n, Code(r, b), Pow(b, Len(r)), b, small(r, b, k), l)

def no.less(-G: Type, a: Nat, h: Le(1n+a, a)) -> G:
  match a:
    case 0n:
      K.ff(G, h)
    case 1n+(+p):
      no.less(G, p, h)

# the number of the rest
def same.of(p: Nat, q: Nat, a: Le(p, q), b: Le(q, p)) -> {p == q : Nat}:
  match p q:
    case 0n 0n:
      {==}
    case 1n+(+m) 1n+(+n):
      Equal.cong(Nat, Nat, z => 1n+z, m, n, same.of(m, n, a, b))
    case 0n 1n+(+n):
      K.ff({0n == 1n+n : Nat}, b)
    case 1n+(+m) 0n:
      K.ff({1n+m == 0n : Nat}, a)

def rest.if(c: Bool, e: Bool, +x: Nat, +y: Nat, +p: Nat, +q: Nat, +b: Nat, +lx: Le(1n+x, b), +ly: Le(1n+y, b), h: {Nat.add(x, Nat.mul(p, b)) == Nat.add(y, Nat.mul(q, b)) : Nat}, qc: {Nat.is_lt(p, q) == c : Bool}, qe: {Nat.is_lt(q, p) == e : Bool}) -> {p == q : Nat}:
  match c e:
    case True{} _:
      no.less({p == q : Nat}, Nat.add(x, Nat.mul(p, b)), (%Equal.sym(Nat, Nat.add(x, Nat.mul(p, b)), Nat.add(y, Nat.mul(q, b)), h) : Le(1n+Nat.add(x, Nat.mul(p, b)), _); up(x, y, p, q, b, K.lt.le(p, q, qc), lx)))
    case False{} True{}:
      no.less({p == q : Nat}, Nat.add(y, Nat.mul(q, b)), (%h : Le(1n+Nat.add(y, Nat.mul(q, b)), _); up(y, x, q, p, b, K.lt.le(q, p, qe), ly)))
    case False{} False{}:
      same.of(p, q, K.lt.not(q, p, qe), K.lt.not(p, q, qc))

def add.left(x: Nat, y: Nat, +m: Nat, h: {Nat.add(x, m) == Nat.add(y, m) : Nat}) -> {x == y : Nat}:
  match x y:
    case 0n 0n:
      {==}
    case 1n+(+p) 1n+(+q):
      Equal.cong(Nat, Nat, z => 1n+z, p, q, add.left(p, q, m, K.succ.inj(Nat.add(p, m), Nat.add(q, m), h)))
    case 0n 1n+(+q):
      no.less({0n == 1n+q : Nat}, m, (%Equal.sym(Nat, m, 1n+Nat.add(q, m), h) : Le(1n+m, _); right(q, m)))
    case 1n+(+p) 0n:
      no.less({1n+p == 0n : Nat}, m, (%h : Le(1n+m, _); right(p, m)))

def pair.of(+x: Nat, +y: Nat, +p: Nat, +q: Nat, +b: Nat, +h: {Nat.add(x, Nat.mul(p, b)) == Nat.add(y, Nat.mul(q, b)) : Nat}, +e: {p == q : Nat}) -> K.P2({x == y : Nat}, {p == q : Nat}):
  (add.left(x, y, Nat.mul(q, b), (%e : {Nat.add(x, Nat.mul(_, b)) == Nat.add(y, Nat.mul(q, b)) : Nat}; h)), e)

def pair(+x: Nat, +y: Nat, +p: Nat, +q: Nat, +b: Nat, +lx: Le(1n+x, b), +ly: Le(1n+y, b), +h: {Nat.add(x, Nat.mul(p, b)) == Nat.add(y, Nat.mul(q, b)) : Nat}) -> K.P2({x == y : Nat}, {p == q : Nat}):
  pair.of(x, y, p, q, b, h, rest.if(Nat.is_lt(p, q), Nat.is_lt(q, p), x, y, p, q, b, lx, ly, h, {==}, {==}))

def con.of(+x: Nat, +y: Nat, +r: Ns(), +q: Ns(), e: {x == y : Nat}, d: {r == q : Ns()}) -> {Con{x, r} == Con{y, q} : Ns()}:
  %e : {Con{x, r} == Con{_, q} : Ns()}
  Equal.cong(Ns(), Ns(), l => Con{x, l}, r, q, d)

def inj.con(+x: Nat, +y: Nat, +r: Ns(), +q: Ns(), -b: Nat, w: K.P2({x == y : Nat}, {Code(r, b) == Code(q, b) : Nat}), ih: {Code(r, b) == Code(q, b) : Nat} -> {r == q : Ns()}) -> {Con{x, r} == Con{y, q} : Ns()}:
  (e, d) = w
  con.of(x, y, r, q, e, ih(d))

# LEMMA
def inj(xs: Ns(), ys: Ns(), +b: Nat, l: {Len(xs) == Len(ys) : Nat}, hx: Digits(xs, b), hy: Digits(ys, b), +h: {Code(xs, b) == Code(ys, b) : Nat}) -> {xs == ys : Ns()}:
  match xs ys:
    case Nil{} Nil{}:
      {==}
    case Con{+x, +r} Con{+y, +q}:
      (+a, c) = hx
      (+d, e) = hy
      inj.con(x, y, r, q, b, pair(x, y, Code(r, b), Code(q, b), b, a, d, h), g => inj(r, q, b, K.succ.inj(Len(r), Len(q), l), c, e, g))
    case Nil{} Con{+y, +q}:
      K.zero.succ({Nil{} == Con{y, q} : Ns()}, Len(q), l)
    case Con{+x, +r} Nil{}:
      K.zero.succ({Con{x, r} == Nil{} : Ns()}, Len(r), Equal.sym(Nat, 1n+Len(r), 0n, l))

# Numbers with none two times
# ---------------------------

def Has(xs: Ns(), +i: Nat) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{x, r}:
      Bool.or(Nat.is_eq(i, x), Has(r, i))

def Once(xs: Ns()) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{+x, +r}:
      K.P2({Has(r, x) == False{} : Bool}, Once(r))

# without m
def Less(xs: Ns(), +m: Nat) -> Ns():
  match xs:
    case Nil{}:
      Nil{}
    case Con{+x, +r}:
      Bool.pick(Ns(), Nat.is_eq(m, x), r, Con{x, Less(r, m)})

def len.if(b: Bool, +x: Nat, +r: Ns(), +l: Ns(), h: Le(Len(r), 1n+Len(l))) -> Le(1n+Len(r), 1n+Len(Bool.pick(Ns(), b, r, Con{x, l}))):
  match b:
    case True{}:
      K.le.refl(Len(r))
    case False{}:
      h

def less.len(xs: Ns(), +m: Nat) -> Le(Len(xs), 1n+Len(Less(xs, m))):
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +r}:
      len.if(Nat.is_eq(m, x), x, r, Less(r, m), less.len(r, m))

def or.no(a: Bool, +b: Bool, h: {Bool.or(a, b) == False{} : Bool}) -> K.P2({a == False{} : Bool}, {b == False{} : Bool}):
  match a:
    case True{}:
      K.ft(K.P2({True{} == False{} : Bool}, {b == False{} : Bool}), h)
    case False{}:
      ({==}, h)

def no.or(a: Bool, -b: Bool, h: K.P2({a == False{} : Bool}, {b == False{} : Bool})) -> {Bool.or(a, b) == False{} : Bool}:
  match a:
    case True{}:
      (x, _) = h
      K.ft({Bool.or(True{}, b) == False{} : Bool}, x)
    case False{}:
      (_, y) = h
      y

def no.if(b: Bool, +x: Nat, +r: Ns(), +l: Ns(), +i: Nat, h: K.P2({Nat.is_eq(i, x) == False{} : Bool}, {Has(r, i) == False{} : Bool}), ih: {Has(r, i) == False{} : Bool} -> {Has(l, i) == False{} : Bool}) -> {Has(Bool.pick(Ns(), b, r, Con{x, l}), i) == False{} : Bool}:
  match b:
    case True{}:
      (_, y) = h
      y
    case False{}:
      (x0, y) = h
      no.or(Nat.is_eq(i, x), Has(l, i), (x0, ih(y)))

def less.no(xs: Ns(), +m: Nat, +i: Nat, h: {Has(xs, i) == False{} : Bool}) -> {Has(Less(xs, m), i) == False{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +r}:
      no.if(Nat.is_eq(m, x), x, r, Less(r, m), i, or.no(Nat.is_eq(i, x), Has(r, i), h), g => less.no(r, m, i, g))

# all below n, and m is the last number below 1 + m
def bring(+x: Nat, +m: Nat, a: Le(1n+x, 1n+m), ne: {Nat.is_eq(x, m) == False{} : Bool}) -> Le(1n+x, m):
  K.lt.le(x, m, K.lt.before(x, m, K.le.lt(x, 1n+m, a), ne))

def eq.back(a: Nat, b: Nat) -> {Nat.is_eq(a, b) == Nat.is_eq(b, a) : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+q:
      eq.back(p, q)

# m is none of xs: all are below m
def below.con(+x: Nat, +r: Ns(), +m: Nat, a: Le(1n+x, 1n+m), b: Digits(r, 1n+m), n: K.P2({Nat.is_eq(m, x) == False{} : Bool}, {Has(r, m) == False{} : Bool}), ih: Digits(r, 1n+m) -> {Has(r, m) == False{} : Bool} -> Digits(r, m)) -> Digits(Con{x, r}, m):
  (p, q) = n
  (bring(x, m, a, (%eq.back(m, x) : {_ == False{} : Bool}; p)), ih(b)(q))

def below.all(xs: Ns(), +m: Nat, h: Digits(xs, 1n+m), n: {Has(xs, m) == False{} : Bool}) -> Digits(xs, m):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+x, +r}:
      (a, b) = h
      below.con(x, r, m, a, b, or.no(Nat.is_eq(m, x), Has(r, m), n), c => d => below.all(r, m, c, d))

def less.below.if(b: Bool, +x: Nat, +r: Ns(), +m: Nat, +q: {Nat.is_eq(m, x) == b : Bool}, +a: Le(1n+x, 1n+m), +h: Digits(r, 1n+m), +n: {Has(r, x) == False{} : Bool}, ih: Digits(Less(r, m), m)) -> Digits(Bool.pick(Ns(), b, r, Con{x, Less(r, m)}), m):
  match b:
    case True{}:
      below.all(r, m, h, (%Equal.sym(Nat, m, x, K.eq.nat(m, x, q)) : {Has(r, _) == False{} : Bool}; n))
    case False{}:
      (bring(x, m, a, (%eq.back(m, x) : {_ == False{} : Bool}; q)), ih)

def less.below(xs: Ns(), +m: Nat, h: Digits(xs, 1n+m), o: Once(xs)) -> Digits(Less(xs, m), m):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+x, +r}:
      (+a, +b) = h
      (n, +c) = o
      less.below.if(Nat.is_eq(m, x), x, r, m, {==}, a, b, n, less.below(r, m, b, c))

def once.if(b: Bool, +x: Nat, +r: Ns(), +m: Nat, +n: {Has(r, x) == False{} : Bool}, +o: Once(r), ih: Once(Less(r, m))) -> Once(Bool.pick(Ns(), b, r, Con{x, Less(r, m)})):
  match b:
    case True{}:
      o
    case False{}:
      (less.no(r, m, x, n), ih)

def less.once(xs: Ns(), +m: Nat, o: Once(xs)) -> Once(Less(xs, m)):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+x, +r}:
      (+n, +c) = o
      once.if(Nat.is_eq(m, x), x, r, m, n, c, less.once(r, m, c))

# LEMMA
def pigeon.none(xs: Ns(), h: Digits(xs, 0n)) -> Le(Len(xs), 0n):
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +r}:
      (a, _) = h
      K.ff(Le(1n+Len(r), 0n), a)

def pigeon(n: Nat, +xs: Ns(), +h: Digits(xs, n), +o: Once(xs)) -> Le(Len(xs), n):
  match n:
    case 0n:
      pigeon.none(xs, h)
    case 1n+(+m):
      K.le.trans(Len(xs), 1n+Len(Less(xs, m)), 1n+m, less.len(xs, m), pigeon(m, Less(xs, m), less.below(xs, m, h, o), less.once(xs, m, o)))
