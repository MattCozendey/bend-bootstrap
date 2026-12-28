# collector: sums and their order
# ===============================
#
# lin proves a <= b, for sums a and b, from facts p <= q: when the sum of a and
# of all q has at most as much of each summand as the sum of b and of all p. So
# a proof names the facts, and Bend compares the numbers of summands.

import Base
import ../../../Shared/proofs/kit.bend as K
import ./gc_spec.bend as Sp

def fst(-A: Data, -B: Data, p: Sp.And(A, B)) -> A:
  (a, _) = p
  a

def snd(-A: Data, -B: Data, p: Sp.And(A, B)) -> B:
  (_, b) = p
  b

# Sums
# ----

type E is Data:
  # the number i of the list env
  V{i: Nat}
  # a small number
  C{n: Nat}
  P{a: E, b: E}

def E.at(env: List<&2, Nat>, i: Nat) -> Nat:
  match env i:
    case Nil{} _:
      0n
    case Con{x, _} 0n:
      x
    case Con{_, rest} 1n+p:
      E.at(rest, p)

def E.val(e: E, +env: List<&2, Nat>) -> Nat:
  match e:
    case V{i}:
      E.at(env, i)
    case C{n}:
      n
    case P{a, b}:
      Nat.add(E.val(a, env), E.val(b, env))

# how often each number of env is in a sum
def Row.val(v: List<&2, Nat>, env: List<&2, Nat>) -> Nat:
  match v env:
    case Con{c, v2} Con{+x, env2}:
      Nat.add(Nat.mul(c, x), Row.val(v2, env2))
    case _ _:
      0n

def Row.one(i: Nat) -> List<&2, Nat>:
  match i:
    case 0n:
      [1n]
    case 1n+p:
      Con{0n, Row.one(p)}

def Row.add(v: List<&2, Nat>, w: List<&2, Nat>) -> List<&2, Nat>:
  match v w:
    case Nil{} w0:
      w0
    case Con{c, v2} Nil{}:
      Con{c, v2}
    case Con{c, v2} Con{d, w2}:
      Con{Nat.add(c, d), Row.add(v2, w2)}

def Row.is_le(v: List<&2, Nat>, w: List<&2, Nat>) -> Bool:
  match v w:
    case Nil{} _:
      True{}
    case Con{0n, v2} Nil{}:
      Row.is_le(v2, Nil{})
    case Con{1n+_, _} Nil{}:
      False{}
    case Con{c, v2} Con{d, w2}:
      Nat.is_le(c, d) && Row.is_le(v2, w2)

def E.num(e: E) -> Nat:
  match e:
    case V{_}:
      0n
    case C{n}:
      n
    case P{a, b}:
      Nat.add(E.num(a), E.num(b))

def E.row(e: E) -> List<&2, Nat>:
  match e:
    case V{i}:
      Row.one(i)
    case C{_}:
      Nil{}
    case P{a, b}:
      Row.add(E.row(a), E.row(b))

# Facts on numbers
# ----------------

def swap4(+a: Nat, +b: Nat, +c: Nat, +d: Nat) -> {Nat.add(Nat.add(a, b), Nat.add(c, d)) == Nat.add(Nat.add(a, c), Nat.add(b, d)) : Nat}:
  %Equal.sym(Nat, Nat.add(Nat.add(a, b), Nat.add(c, d)), Nat.add(a, Nat.add(b, Nat.add(c, d))), K.add.assoc(a, b, Nat.add(c, d))) :
    {_ == Nat.add(Nat.add(a, c), Nat.add(b, d)) : Nat}
  %Equal.sym(Nat, Nat.add(Nat.add(a, c), Nat.add(b, d)), Nat.add(a, Nat.add(c, Nat.add(b, d))), K.add.assoc(a, c, Nat.add(b, d))) :
    {Nat.add(a, Nat.add(b, Nat.add(c, d))) == _ : Nat}
  Equal.cong(Nat, Nat, n => Nat.add(a, n), Nat.add(b, Nat.add(c, d)), Nat.add(c, Nat.add(b, d)), K.add.swap(c, b, d))

def mul.add(c: Nat, +d: Nat, +x: Nat) -> {Nat.mul(Nat.add(c, d), x) == Nat.add(Nat.mul(c, x), Nat.mul(d, x)) : Nat}:
  match c:
    case 0n:
      {==}
    case 1n+(+p):
      %Equal.sym(Nat, Nat.mul(Nat.add(p, d), x), Nat.add(Nat.mul(p, x), Nat.mul(d, x)), mul.add(p, d, x)) :
        {Nat.add(x, _) == Nat.add(Nat.add(x, Nat.mul(p, x)), Nat.mul(d, x)) : Nat}
      Equal.sym(Nat, Nat.add(Nat.add(x, Nat.mul(p, x)), Nat.mul(d, x)), Nat.add(x, Nat.add(Nat.mul(p, x), Nat.mul(d, x))), K.add.assoc(x, Nat.mul(p, x), Nat.mul(d, x)))

def le.up(b: Nat, +c: Nat) -> Sp.Le(c, Nat.add(b, c)):
  match b:
    case 0n:
      K.le.refl(c)
    case 1n+(+p):
      K.le.succ(c, Nat.add(p, c), le.up(p, c))

# stated with Sp.Le, so that Bend compares no large number by counting
def tr(+a: Nat, +b: Nat, +c: Nat, h: Sp.Le(a, b), g: Sp.Le(b, c)) -> Sp.Le(a, c):
  K.le.trans(a, b, c, h, g)

def le.right(a: Nat, b: Nat, +c: Nat, h: Sp.Le(a, b)) -> Sp.Le(Nat.add(a, c), Nat.add(b, c)):
  match a b:
    case 0n +b0:
      le.up(b0, c)
    case 1n+(+p) 0n:
      K.ff(Sp.Le(Nat.add(1n+p, c), c), h)
    case 1n+p 1n+q:
      le.right(p, q, c, h)

def le.both(+a: Nat, +b: Nat, +c: Nat, +d: Nat, h: Sp.Le(a, b), g: Sp.Le(c, d)) -> Sp.Le(Nat.add(a, c), Nat.add(b, d)):
  K.le.trans(Nat.add(a, c), Nat.add(b, c), Nat.add(b, d), le.right(a, b, c, h), K.le.mono(b, c, d, g))

def le.mul(c: Nat, d: Nat, +x: Nat, h: Sp.Le(c, d)) -> Sp.Le(Nat.mul(c, x), Nat.mul(d, x)):
  match c d:
    case 0n +d0:
      K.le.of_zero(Nat.mul(d0, x))
    case 1n+(+p) 0n:
      K.ff(Sp.Le(Nat.mul(1n+p, x), 0n), h)
    case 1n+(+p) 1n+(+q):
      K.le.mono(x, Nat.mul(p, x), Nat.mul(q, x), le.mul(p, q, x, h))

# what both sides have besides may go
def le.less(a: Nat, +b: Nat, +c: Nat, h: Sp.Le(Nat.add(a, b), Nat.add(a, c))) -> Sp.Le(b, c):
  match a:
    case 0n:
      h
    case 1n+p:
      le.less(p, b, c, h)

def le.eq(+a: Nat, -b: Nat, e: {a == b : Nat}) -> Sp.Le(a, b):
  %e : {Nat.is_le(a, _) == True{} : Bool}
  K.le.refl(a)

def eq.le(+b: Nat, -a: Nat, e: {a == b : Nat}) -> Sp.Le(b, a):
  %Equal.sym(Nat, a, b, e) : {Nat.is_le(b, _) == True{} : Bool}
  K.le.refl(b)

def le.anti(a: Nat, b: Nat, h: Sp.Le(a, b), g: Sp.Le(b, a)) -> {a == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+(+q):
      K.ff({0n == 1n+q : Nat}, g)
    case 1n+(+p) 0n:
      K.ff({1n+p == 0n : Nat}, h)
    case 1n+(+p) 1n+(+q):
      Equal.cong(Nat, Nat, n => 1n+n, p, q, le.anti(p, q, h, g))

# Rows
# ----

def row.nil(env: List<&2, Nat>) -> {Row.val(Nil{}, env) == 0n : Nat}:
  match env:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def row.none(v: List<&2, Nat>) -> {Row.val(v, Nil{}) == 0n : Nat}:
  match v:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def row.one(i: Nat, env: List<&2, Nat>) -> {Row.val(Row.one(i), env) == E.at(env, i) : Nat}:
  match i env:
    case 0n Nil{}:
      {==}
    case 1n+_ Nil{}:
      {==}
    case 0n Con{+x, +rest}:
      %Equal.sym(Nat, Row.val(Nil{}, rest), 0n, row.nil(rest)) : {Nat.add(Nat.add(x, 0n), _) == x : Nat}
      Equal.trans(Nat, Nat.add(Nat.add(x, 0n), 0n), Nat.add(x, 0n), x, K.add.zero(Nat.add(x, 0n)), K.add.zero(x))
    case 1n+p Con{_, rest}:
      row.one(p, rest)

def row.add(v: List<&2, Nat>, w: List<&2, Nat>, env: List<&2, Nat>) -> {Row.val(Row.add(v, w), env) == Nat.add(Row.val(v, env), Row.val(w, env)) : Nat}:
  match v w env:
    case Nil{} +w0 +env0:
      %Equal.sym(Nat, Row.val(Nil{}, env0), 0n, row.nil(env0)) : {Row.val(w0, env0) == Nat.add(_, Row.val(w0, env0)) : Nat}
      {==}
    case Con{+c, +v2} Nil{} +env0:
      %Equal.sym(Nat, Row.val(Nil{}, env0), 0n, row.nil(env0)) : {Row.val(Con{c, v2}, env0) == Nat.add(Row.val(Con{c, v2}, env0), _) : Nat}
      Equal.sym(Nat, Nat.add(Row.val(Con{c, v2}, env0), 0n), Row.val(Con{c, v2}, env0), K.add.zero(Row.val(Con{c, v2}, env0)))
    case Con{_, _} Con{_, _} Nil{}:
      {==}
    case Con{+c, +v2} Con{+d, +w2} Con{+x, +rest}:
      %Equal.sym(Nat, Row.val(Row.add(v2, w2), rest), Nat.add(Row.val(v2, rest), Row.val(w2, rest)), row.add(v2, w2, rest)) :
        {Nat.add(Nat.mul(Nat.add(c, d), x), _) == Nat.add(Nat.add(Nat.mul(c, x), Row.val(v2, rest)), Nat.add(Nat.mul(d, x), Row.val(w2, rest))) : Nat}
      %Equal.sym(Nat, Nat.mul(Nat.add(c, d), x), Nat.add(Nat.mul(c, x), Nat.mul(d, x)), mul.add(c, d, x)) :
        {Nat.add(_, Nat.add(Row.val(v2, rest), Row.val(w2, rest))) == Nat.add(Nat.add(Nat.mul(c, x), Row.val(v2, rest)), Nat.add(Nat.mul(d, x), Row.val(w2, rest))) : Nat}
      swap4(Nat.mul(c, x), Nat.mul(d, x), Row.val(v2, rest), Row.val(w2, rest))

def row.le(v: List<&2, Nat>, w: List<&2, Nat>, env: List<&2, Nat>, +h: {Row.is_le(v, w) == True{} : Bool}) -> Sp.Le(Row.val(v, env), Row.val(w, env)):
  match v w env:
    case Nil{} +w0 +env0:
      %Equal.sym(Nat, Row.val(Nil{}, env0), 0n, row.nil(env0)) : {Nat.is_le(_, Row.val(w0, env0)) == True{} : Bool}
      K.le.of_zero(Row.val(w0, env0))
    case +v0 +w0 Nil{}:
      %Equal.sym(Nat, Row.val(v0, Nil{}), 0n, row.none(v0)) : {Nat.is_le(_, Row.val(w0, Nil{})) == True{} : Bool}
      K.le.of_zero(Row.val(w0, Nil{}))
    case Con{0n, v2} Nil{} Con{_, +rest}:
      %row.nil(rest) : {Nat.is_le(Row.val(v2, rest), _) == True{} : Bool}
      row.le(v2, Nil{}, rest, h)
    case Con{1n+(+c), +v2} Nil{} Con{+x, +rest}:
      K.ff(Sp.Le(Row.val(Con{1n+c, v2}, Con{x, rest}), 0n), h)
    case Con{+c, +v2} Con{+d, +w2} Con{+x, +rest}:
      le.both(Nat.mul(c, x), Nat.mul(d, x), Row.val(v2, rest), Row.val(w2, rest),
        le.mul(c, d, x, K.and.l(Nat.is_le(c, d), Row.is_le(v2, w2), h)), row.le(v2, w2, rest, K.and.r(Nat.is_le(c, d), Row.is_le(v2, w2), h)))

# a sum is its small number and its row
def split(e: E, +env: List<&2, Nat>) -> {E.val(e, env) == Nat.add(E.num(e), Row.val(E.row(e), env)) : Nat}:
  match e:
    case V{+i}:
      Equal.sym(Nat, Row.val(Row.one(i), env), E.at(env, i), row.one(i, env))
    case C{+n}:
      %Equal.sym(Nat, Row.val(Nil{}, env), 0n, row.nil(env)) : {n == Nat.add(n, _) : Nat}
      Equal.sym(Nat, Nat.add(n, 0n), n, K.add.zero(n))
    case P{+a, +b}:
      %Equal.sym(Nat, E.val(a, env), Nat.add(E.num(a), Row.val(E.row(a), env)), split(a, env)) :
        {Nat.add(_, E.val(b, env)) == Nat.add(Nat.add(E.num(a), E.num(b)), Row.val(Row.add(E.row(a), E.row(b)), env)) : Nat}
      %Equal.sym(Nat, E.val(b, env), Nat.add(E.num(b), Row.val(E.row(b), env)), split(b, env)) :
        {Nat.add(Nat.add(E.num(a), Row.val(E.row(a), env)), _) == Nat.add(Nat.add(E.num(a), E.num(b)), Row.val(Row.add(E.row(a), E.row(b)), env)) : Nat}
      %Equal.sym(Nat, Row.val(Row.add(E.row(a), E.row(b)), env), Nat.add(Row.val(E.row(a), env), Row.val(E.row(b), env)), row.add(E.row(a), E.row(b), env)) :
        {Nat.add(Nat.add(E.num(a), Row.val(E.row(a), env)), Nat.add(E.num(b), Row.val(E.row(b), env))) == Nat.add(Nat.add(E.num(a), E.num(b)), _) : Nat}
      swap4(E.num(a), Row.val(E.row(a), env), E.num(b), Row.val(E.row(b), env))

# the sum b has as much as a
def E.is_le(+a: E, +b: E) -> Bool:
  Nat.is_le(E.num(a), E.num(b)) && Row.is_le(E.row(a), E.row(b))

def is_le(+a: E, +b: E, +env: List<&2, Nat>, +h: {E.is_le(a, b) == True{} : Bool}) -> Sp.Le(E.val(a, env), E.val(b, env)):
  %Equal.sym(Nat, E.val(a, env), Nat.add(E.num(a), Row.val(E.row(a), env)), split(a, env)) : {Nat.is_le(_, E.val(b, env)) == True{} : Bool}
  %Equal.sym(Nat, E.val(b, env), Nat.add(E.num(b), Row.val(E.row(b), env)), split(b, env)) : {Nat.is_le(Nat.add(E.num(a), Row.val(E.row(a), env)), _) == True{} : Bool}
  le.both(E.num(a), E.num(b), Row.val(E.row(a), env), Row.val(E.row(b), env), K.and.l(Nat.is_le(E.num(a), E.num(b)), Row.is_le(E.row(a), E.row(b)), h),
    row.le(E.row(a), E.row(b), env, K.and.r(Nat.is_le(E.num(a), E.num(b)), Row.is_le(E.row(a), E.row(b)), h)))

# Facts
# -----

# p <= q
type F is Data:
  F{p: E, q: E}

def Facts(fs: List<&2, F>, +env: List<&2, Nat>) -> Data:
  match fs:
    case Nil{}:
      Unit
    case Con{F{+p, +q}, rest}:
      Sp.And(Sp.Le(E.val(p, env), E.val(q, env)), Facts(rest, env))

# the sum of all p; of all q
def Facts.low(fs: List<&2, F>) -> E:
  match fs:
    case Nil{}:
      C{0n}
    case Con{F{p, _}, rest}:
      P{p, Facts.low(rest)}

def Facts.high(fs: List<&2, F>) -> E:
  match fs:
    case Nil{}:
      C{0n}
    case Con{F{_, q}, rest}:
      P{q, Facts.high(rest)}

def facts.le(fs: List<&2, F>, +env: List<&2, Nat>, h: Facts(fs, env)) -> Sp.Le(E.val(Facts.low(fs), env), E.val(Facts.high(fs), env)):
  match fs:
    case Nil{}:
      {==}
    case Con{F{+p, +q}, +rest}:
      (a, b) = h
      le.both(E.val(p, env), E.val(q, env), E.val(Facts.low(rest), env), E.val(Facts.high(rest), env), a, facts.le(rest, env, b))

# a <= b from the facts fs
def lin(+env: List<&2, Nat>, +a: E, +b: E, +fs: List<&2, F>, h: Facts(fs, env), +ok: {E.is_le(P{Facts.high(fs), a}, P{Facts.low(fs), b}) == True{} : Bool}) ->
  Sp.Le(E.val(a, env), E.val(b, env)):
  +low = E.val(Facts.low(fs), env)
  +high = E.val(Facts.high(fs), env)
  +x = E.val(a, env)
  +z = E.val(b, env)
  le.less(high, x, z, K.le.trans(Nat.add(high, x), Nat.add(low, z), Nat.add(high, z),
    is_le(P{Facts.high(fs), a}, P{Facts.low(fs), b}, env, ok), le.right(low, high, z, facts.le(fs, env, h))))

# a and b have the same summands
def ring(+env: List<&2, Nat>, +a: E, +b: E, g: {E.is_le(a, b) == True{} : Bool}, h: {E.is_le(b, a) == True{} : Bool}) -> {E.val(a, env) == E.val(b, env) : Nat}:
  le.anti(E.val(a, env), E.val(b, env), is_le(a, b, env, g), is_le(b, a, env, h))
