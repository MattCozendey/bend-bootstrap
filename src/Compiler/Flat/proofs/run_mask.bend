# flat: the environment list of a term
# ====================================
#
# It has a value for each variable of the term's mask. It is the constant nil for the empty
# mask, and else it has a value at least, since no mask ends with False{}.

import Base
import ../../Naive/impl.bend as Nv
import ../../Drive/proofs/tab_kit.bend as B
import ../../Drive/proofs/tab_nat.bend as W
import ./run_kind.bend as K
import ./run_less.bend as L

def Mask() -> Data:
  List<&2, Bool>

# how many variables m has
def count(m: List<&2, Bool>) -> Nat:
  match m:
    case Nil{}:
      0n
    case Con{True{}, rest}:
      1n+count(rest)
    case Con{False{}, rest}:
      count(rest)

# m does not end with False{}
def good(m: List<&2, Bool>) -> Bool:
  match m:
    case Nil{}:
      True{}
    case Con{b, Nil{}}:
      b
    case Con{_, Con{c, rest}}:
      good(Con{c, rest})

# what is known of the list of the variables m
def Wk(m: List<&2, Bool>) -> K.Sh:
  match m:
    case Nil{}:
      K.Sh.nil{}
    case Con{b, rest}:
      K.Sh.list{count(Con{b, rest})}

# Unions
# ------

def or.nil(a: List<&2, Bool>) -> {Nv.Mask.or(a, Nil{}) == a : List<&2, Bool>}:
  match a:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def bool.comm(x: Bool, y: Bool) -> {Bool.or(x, y) == Bool.or(y, x) : Bool}:
  match x y:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def or.comm(a: List<&2, Bool>, b: List<&2, Bool>) -> {Nv.Mask.or(a, b) == Nv.Mask.or(b, a) : List<&2, Bool>}:
  match a b:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{_, _}:
      {==}
    case Con{_, _} Nil{}:
      {==}
    case Con{+x, +xs} Con{+y, +ys}:
      %Equal.sym(Bool, Bool.or(x, y), Bool.or(y, x), bool.comm(x, y)) : {Con{_, Nv.Mask.or(xs, ys)} == Con{Bool.or(y, x), Nv.Mask.or(ys, xs)} : List<&2, Bool>}
      Equal.cong(List<&2, Bool>, List<&2, Bool>, m => Con{Bool.or(y, x), m}, Nv.Mask.or(xs, ys), Nv.Mask.or(ys, xs), or.comm(xs, ys))

# a union has the variables of its first part
def count.or(a: List<&2, Bool>, b: List<&2, Bool>) -> W.Le(count(a), count(Nv.Mask.or(a, b))):
  match a b:
    case Nil{} +b0:
      W.le.zero(count(b0))
    case Con{+x, +xs} Nil{}:
      W.le.refl(count(Con{x, xs}))
    case Con{True{}, xs} Con{_, ys}:
      count.or(xs, ys)
    case Con{False{}, +xs} Con{True{}, +ys}:
      W.le.s(count(xs), count(Nv.Mask.or(xs, ys)), count.or(xs, ys))
    case Con{False{}, xs} Con{False{}, ys}:
      count.or(xs, ys)

def good.con(x: Bool, m: List<&2, Bool>, h: K.True(good(m)), n: @e: {m == Nil{} : List<&2, Bool>} -> K.True(x)) -> K.True(good(Con{x, m})):
  match m:
    case Nil{}:
      n({==})
    case Con{_, _}:
      h

def true.or.l(x: Bool, -y: Bool, h: K.True(x)) -> K.True(Bool.or(x, y)):
  match x:
    case True{}:
      {==}
    case False{}:
      B.ff(K.True(Bool.or(False{}, y)), h)

def true.or.r(x: Bool, -y: Bool, h: K.True(y)) -> K.True(Bool.or(x, y)):
  match x:
    case True{}:
      {==}
    case False{}:
      h

def or.good(a: List<&2, Bool>, b: List<&2, Bool>, h: K.True(good(a)), g: K.True(good(b))) -> K.True(good(Nv.Mask.or(a, b))):
  match a b:
    case Nil{} _:
      g
    case Con{_, _} Nil{}:
      h
    case Con{+x, Nil{}} Con{+y, Nil{}}:
      true.or.l(x, y, h)
    case Con{_, Nil{}} Con{_, Con{_, _}}:
      g
    case Con{_, Con{_, _}} Con{_, Nil{}}:
      h
    case Con{_, Con{+x, +xs}} Con{_, Con{+y, +ys}}:
      or.good(Con{x, xs}, Con{y, ys}, h, g)

def tail.good(a: List<&2, Bool>, h: K.True(good(a))) -> K.True(good(Nv.Mask.tail(a))):
  match a:
    case Nil{}:
      {==}
    case Con{_, Nil{}}:
      {==}
    case Con{_, Con{_, _}}:
      h

def one.good(i: Nat) -> K.True(good(Nv.Mask.one(i))):
  match i:
    case 0n:
      {==}
    case 1n+0n:
      {==}
    case 1n+(1n+p):
      one.good(1n+p)

def one.count(i: Nat) -> {count(Nv.Mask.one(i)) == 1n : Nat}:
  match i:
    case 0n:
      {==}
    case 1n+p:
      one.count(p)

# Shapes
# ------

def NotEmpty(m: List<&2, Bool>) -> Data:
  match m:
    case Nil{}:
      Empty
    case Con{_, _}:
      Unit

# a mask that is not empty has a variable
def count.some(m: List<&2, Bool>, h: K.True(good(m)), n: NotEmpty(m)) -> W.Le(1n, count(m)):
  match m:
    case Nil{}:
      Empty.absurd(W.Le(1n, 0n), n)
    case Con{True{}, +rest}:
      W.le.zero(count(rest))
    case Con{False{}, Nil{}}:
      B.ff(W.Le(1n, 0n), h)
    case Con{False{}, Con{c, rest}}:
      count.some(Con{c, rest}, h, Unit{})

# what a block knows of the list, once it captured it
def Held(-m: List<&2, Bool>, -s: Maybe<&2, K.Sh>) -> Data:
  Sigma<&2, &2, K.Sh, h => K.P2({K.Sh.held(s) == Some{h} : Maybe<&2, K.Sh>}, L.Le(Wk(m), h))>

def held.of(s: Maybe<&2, K.Sh>, -m: Nat, h: L.MLe(Some{K.Sh.list{1n+m}}, s)) -> Sigma<&2, &2, K.Sh, h => K.P2({s == Some{h} : Maybe<&2, K.Sh>}, L.Le(K.Sh.list{1n+m}, h))>:
  match s:
    case Some{+x}:
      (x, ({==}, h))
    case None{}:
      Empty.absurd(Sigma<&2, &2, K.Sh, h => K.P2({None{} == Some{h} : Maybe<&2, K.Sh>}, L.Le(K.Sh.list{1n+m}, h))>, h)

def held.some(n: Nat, +s: K.Sh, +p: W.Le(1n, n), h: L.Le(K.Sh.list{n}, s)) -> Sigma<&2, &2, K.Sh, h => K.P2({K.Sh.held(Some{s}) == Some{h} : Maybe<&2, K.Sh>}, L.Le(K.Sh.list{n}, h))>:
  match n:
    case 0n:
      B.ff(Sigma<&2, &2, K.Sh, h => K.P2({K.Sh.held(Some{s}) == Some{h} : Maybe<&2, K.Sh>}, L.Le(K.Sh.list{0n}, h))>, p)
    case 1n+(+m):
      held.of(K.Sh.held(Some{s}), m, L.held.one(Some{K.Sh.list{1n+m}}, Some{s}, h))

def nil.only(s: K.Sh, h: L.Le(K.Sh.nil{}, s)) -> Held(Nil{}, Some{s}):
  match s:
    case K.Sh.nil{}:
      (K.Sh.nil{}, ({==}, Unit{}))
    case K.Sh.term{}:
      Empty.absurd(Held(Nil{}, Some{K.Sh.term{}}), h)
    case K.Sh.lab{+k}:
      Empty.absurd(Held(Nil{}, Some{K.Sh.lab{k}}), h)
    case K.Sh.bad{}:
      Empty.absurd(Held(Nil{}, Some{K.Sh.bad{}}), h)
    case K.Sh.list{+n}:
      Empty.absurd(Held(Nil{}, Some{K.Sh.list{n}}), h)
    case K.Sh.con{+a, +b}:
      Empty.absurd(Held(Nil{}, Some{K.Sh.con{a, b}}), h)

def held.wk(m: List<&2, Bool>, +s: K.Sh, g: K.True(good(m)), h: L.Le(Wk(m), s)) -> Held(m, Some{s}):
  match m:
    case Nil{}:
      nil.only(s, h)
    case Con{+b, +rest}:
      held.some(count(Con{b, rest}), s, count.some(Con{b, rest}, g, Unit{}), h)
