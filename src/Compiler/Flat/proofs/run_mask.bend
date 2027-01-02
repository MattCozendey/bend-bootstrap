# flat: the environment list of a term
# ====================================
#
# It has a value for each variable of the term's mask. It is the constant nil for the empty
# mask, and else it has a value at least, since no mask ends with False{}.

import Base
import ../../Naive/impl.bend as Nv
import ../../Drive/proofs/tab_nat.bend as W
import ./run_kind.bend as K
import ./run_less.bend as L
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as K1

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
    case Con{_, _}:
      K.Sh.list{count(m)}

# Unions
# ------

def or.nil(a: List<&2, Bool>) -> {Nv.Mask.or(a, Nil{}) == a : List<&2, Bool>}:
  match a:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def or.comm(a: List<&2, Bool>, b: List<&2, Bool>) -> {Nv.Mask.or(a, b) == Nv.Mask.or(b, a) : List<&2, Bool>}:
  match a b:
    case _ Nil{}:
      {==}
    case Nil{} Con{_, _}:
      {==}
    case Con{+x, +xs} Con{+y, +ys}:
      %Equal.sym(Bool, Bool.or(x, y), Bool.or(y, x), By.bool(x, x2 => {Bool.or(x2, y) == Bool.or(y, x2) : Bool}, By.bool(y, y2 => {Bool.or(True{}, y2) == Bool.or(y2, True{}) : Bool}, {==}, {==}), By.bool(y, y2 => {Bool.or(False{}, y2) == Bool.or(y2, False{}) : Bool}, {==}, {==}))) : {Con{_, Nv.Mask.or(xs, ys)} == Con{Bool.or(y, x), Nv.Mask.or(ys, xs)} : List<&2, Bool>}
      %or.comm(xs, ys) : {Con{Bool.or(y, x), Nv.Mask.or(xs, ys)} == Con{Bool.or(y, x), _} : List<&2, Bool>}
      {==}

# a union has the variables of its first part
def count.or(a: List<&2, Bool>, b: List<&2, Bool>) -> W.Le(count(a), count(Nv.Mask.or(a, b))):
  match a b:
    case Nil{} +b0:
      K1.le.of_zero(count(b0))
    case Con{+x, +xs} Nil{}:
      K1.le.refl(count(a))
    case Con{True{}, xs} Con{_, ys}:
      count.or(xs, ys)
    case Con{False{}, +xs} Con{True{}, +ys}:
      K1.le.succ(count(xs), count(Nv.Mask.or(xs, ys)), count.or(xs, ys))
    case Con{False{}, xs} Con{False{}, ys}:
      count.or(xs, ys)

def or.good(a: List<&2, Bool>, b: List<&2, Bool>, h: K1.Yes(good(a)), g: K1.Yes(good(b))) -> K1.Yes(good(Nv.Mask.or(a, b))):
  match a b:
    case Nil{} _:
      g
    case Con{_, _} Nil{}:
      h
    case Con{+x, Nil{}} Con{+y, Nil{}}:
      By.bool(x, x2 => @h2: K1.Yes(x2) -> K1.Yes(Bool.or(x2, y)), h2 => {==}, h2 => K1.ff(K1.Yes(Bool.or(False{}, y)), h2))(h)
    case Con{_, Nil{}} Con{_, Con{_, _}}:
      g
    case Con{_, Con{_, _}} Con{_, Nil{}}:
      h
    case Con{_, Con{+x, +xs}} Con{_, Con{+y, +ys}}:
      or.good(Con{x, xs}, Con{y, ys}, h, g)

def tail.good(a: List<&2, Bool>, h: K1.Yes(good(a))) -> K1.Yes(good(Nv.Mask.tail(a))):
  match a:
    case Nil{}:
      {==}
    case Con{_, Nil{}}:
      {==}
    case Con{_, Con{_, _}}:
      h

def one.good(i: Nat) -> K1.Yes(good(Nv.Mask.one(i))):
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
def count.some(m: List<&2, Bool>, h: K1.Yes(good(m)), n: NotEmpty(m)) -> W.Le(1n, count(m)):
  match m:
    case Nil{}:
      Empty.absurd(W.Le(1n, 0n), n)
    case Con{True{}, +rest}:
      K1.le.of_zero(count(rest))
    case Con{False{}, Nil{}}:
      K1.ff(W.Le(1n, 0n), h)
    case Con{False{}, Con{c, rest}}:
      count.some(Con{c, rest}, h, Unit{})

# what a block knows of the list, once it captured it
def Held(-m: List<&2, Bool>, -s: Maybe<&2, K.Sh>) -> Data:
  Sigma<&2, &2, K.Sh, h => K1.P2({K.Sh.held(s) == Some{h} : Maybe<&2, K.Sh>}, L.Le(Wk(m), h))>

def held.of(s: Maybe<&2, K.Sh>, -m: Nat, h: L.MLe(Some{K.Sh.list{1n+m}}, s)) -> Sigma<&2, &2, K.Sh, h => K1.P2({s == Some{h} : Maybe<&2, K.Sh>}, L.Le(K.Sh.list{1n+m}, h))>:
  match s:
    case Some{+x}:
      (x, ({==}, h))
    case None{}:
      Empty.absurd(Sigma<&2, &2, K.Sh, h => K1.P2({s == Some{h} : Maybe<&2, K.Sh>}, L.Le(K.Sh.list{1n+m}, h))>, h)

def held.some(n: Nat, +s: K.Sh, +p: W.Le(1n, n), h: L.Le(K.Sh.list{n}, s)) -> Sigma<&2, &2, K.Sh, h => K1.P2({K.Sh.held(Some{s}) == Some{h} : Maybe<&2, K.Sh>}, L.Le(K.Sh.list{n}, h))>:
  match n:
    case 0n:
      K1.ff(Sigma<&2, &2, K.Sh, h => K1.P2({K.Sh.held(Some{s}) == Some{h} : Maybe<&2, K.Sh>}, L.Le(K.Sh.list{0n}, h))>, p)
    case 1n+(+m):
      held.of(K.Sh.held(Some{s}), m, L.held.one(Some{K.Sh.list{1n+m}}, Some{s}, h))

def held.wk(m: List<&2, Bool>, +s: K.Sh, g: K1.Yes(good(m)), h: L.Le(Wk(m), s)) -> Held(m, Some{s}):
  match m:
    case Nil{}:
      match s:
        case K.Sh.nil{}:
          (s, ({==}, Unit{}))
        case K.Sh.term{}:
          Empty.absurd(Held(Nil{}, Some{s}), h)
        case K.Sh.lab{_}:
          Empty.absurd(Held(Nil{}, Some{s}), h)
        case K.Sh.bad{}:
          Empty.absurd(Held(Nil{}, Some{s}), h)
        case K.Sh.list{_}:
          Empty.absurd(Held(Nil{}, Some{s}), h)
        case K.Sh.con{_, _}:
          Empty.absurd(Held(Nil{}, Some{s}), h)
    case Con{+b, +rest}:
      held.some(count(m), s, count.some(m, g, Unit{}), h)
