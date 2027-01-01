# The values of a tree, one by one
# ================================
#
# Us.map(Tree.keys(t), t) has each value of t once. So the sum over the keys of a side is the count of the list that is lost when the side ends.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/tree_all.bend as Ta
import ../../link.bend as L
import ./inv.bend as I
import ./keys.bend as Ks

def Es() -> Data:
  List<&2, Ta.Entry<U32>>

def join(xs: Es(), ys: Es()) -> Es():
  List.append(&2, Ta.Entry<U32>, xs, ys)

# each row is what t has there
def Hold(es: Es(), -t: L.Dict(U32)) -> Data:
  match es:
    case Nil{}:
      Unit
    case Con{Ta.Entry{+k, v}, rest}:
      K.P2({Tr.Tree.get(~U32, t, k) == Some{v} : Maybe<&2, U32>}, Hold(rest, t))

def join.one(xs: Es(), +e: Ta.Entry<U32>, +ys: Es()) -> {join(join(xs, [e]), ys) == join(xs, Con{e, ys}) : Es()}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Equal.cong(Es(), Es(), z => Con{x, z}, join(join(rest, [e]), ys), join(rest, Con{e, ys}), join.one(rest, e, ys))

def hold.from(es: Es(), +pre: Es(), +t: L.Dict(U32), +h: {join(pre, es) == Ta.Tab.entries(U32, t, Nil{}) : Es()}) -> Hold(es, t):
  match es:
    case Nil{}:
      Unit{}
    case Con{Ta.Entry{+k, +v}, +rest}:
      Tuple{Ta.tab.entries.out(~U32, t, k, v, (%h : Ta.In(Ta.Entry<U32>, Ta.Entry{k, v}, _); Ta.in.append.r(Ta.Entry<U32>, Ta.Entry{k, v}, pre, Con{Ta.Entry{k, v}, rest}, Inl{{==}}))),
        hold.from(rest, join(pre, [Ta.Entry{k, v}]), t, Equal.trans(Es(), join(join(pre, [Ta.Entry{k, v}]), rest), join(pre, Con{Ta.Entry{k, v}, rest}), Ta.Tab.entries(U32, t, Nil{}), join.one(pre, Ta.Entry{k, v}, rest), h))}

def hold.all(+t: L.Dict(U32)) -> Hold(Ta.Tab.entries(U32, t, Nil{}), t):
  hold.from(Ta.Tab.entries(U32, t, Nil{}), Nil{}, t, {==})

def hold.l(xs: Es(), -ys: Es(), -t: L.Dict(U32), h: Hold(join(xs, ys), t)) -> Hold(xs, t):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{Ta.Entry{_, _}, rest} Tuple{a, b}:
      Tuple{a, hold.l(rest, ys, t, b)}

def hold.r(xs: Es(), -ys: Es(), -t: L.Dict(U32), h: Hold(join(xs, ys), t)) -> Hold(ys, t):
  match xs h:
    case Nil{} h:
      h
    case Con{Ta.Entry{_, _}, rest} Tuple{_, b}:
      hold.r(rest, ys, t, b)

def value(t: L.Dict(U32), k: U32) -> U32:
  Maybe.default(&2, U32, Tr.Tree.get(~U32, t, k), 0)

def total(t: L.Dict(U32), +n: U32) -> Nat:
  I.sum(~U32, ~I.key.uses, t, n)

def count(ks: L.Us(), +t: L.Dict(U32), +n: U32) -> Nat:
  I.times(L.Us.map(ks, t), n)

def two(+s: Nat, +lo: Nat, +hi: Nat, +acc: Nat, +a: Nat, +b: Nat, e: {a == Nat.add(hi, acc) : Nat}, f: {b == Nat.add(lo, a) : Nat}) -> {Nat.add(s, b) == Nat.add(Nat.add(s, Nat.add(lo, hi)), acc) : Nat}:
  Li.eq([s, lo, hi, acc, a, b], [Li.Two{Li.E.v{4n}, Li.E.a{Li.E.v{2n}, Li.E.v{3n}}}, Li.Two{Li.E.v{5n}, Li.E.a{Li.E.v{1n}, Li.E.v{4n}}}],
    Li.E.a{Li.E.v{0n}, Li.E.v{5n}}, Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}}, Li.E.v{3n}}, Tuple{e, Tuple{f, Unit{}}}, {==}, {==})

# x: what is at this place. mk: its number
def here(x: Maybe<&2, U32>, mk: Maybe<&2, U32>, +lo: L.Dict(U32), +hi: L.Dict(U32), +p: Ks.Way(), +acc: L.Us(), +t: L.Dict(U32), +n: U32, em: {Ta.Path.key(p, 0) == mk : Maybe<&2, U32>}, low: Ks.Low(U32, x, mk),
  h: Hold(Ta.Maybe.entry(U32, x, mk), t), a: {count(Ks.go(~U32, hi, Con{True{}, p}, acc), t, n) == Nat.add(total(hi, n), count(acc, t, n)) : Nat},
  b: {count(Ks.go(~U32, lo, Con{False{}, p}, Ks.go(~U32, hi, Con{True{}, p}, acc)), t, n) == Nat.add(total(lo, n), count(Ks.go(~U32, hi, Con{True{}, p}, acc), t, n)) : Nat}) ->
  {count(Ks.go(~U32, Tr.Tree.node{x, lo, hi}, p, acc), t, n) == Nat.add(total(Tr.Tree.node{x, lo, hi}, n), count(acc, t, n)) : Nat}:
  match x mk h:
    case None{} _ _:
      two(0n, total(lo, n), total(hi, n), count(acc, t, n), count(Ks.go(~U32, hi, Con{True{}, p}, acc), t, n), count(Ks.go(~U32, lo, Con{False{}, p}, Ks.go(~U32, hi, Con{True{}, p}, acc)), t, n), a, b)
    case Some{+v} None{} _:
      K.ff({count(Ks.go(~U32, Tr.Tree.node{Some{v}, lo, hi}, p, acc), t, n) == Nat.add(total(Tr.Tree.node{Some{v}, lo, hi}, n), count(acc, t, n)) : Nat}, low)
    case Some{+v} Some{+k} Tuple{hv, _}:
      %Equal.sym(U32, Ks.at(p), k, Ks.key.here(p, k, em)) :
        {Nat.add(I.one_if(U32.is_eq(value(t, _), n)), count(Ks.go(~U32, lo, Con{False{}, p}, Ks.go(~U32, hi, Con{True{}, p}, acc)), t, n)) == Nat.add(Nat.add(I.one_if(U32.is_eq(v, n)), Nat.add(total(lo, n), total(hi, n))), count(acc, t, n)) : Nat}
      %Equal.sym(Maybe<&2, U32>, Tr.Tree.get(~U32, t, k), Some{v}, hv) :
        {Nat.add(I.one_if(U32.is_eq(Maybe.default(&2, U32, _, 0), n)), count(Ks.go(~U32, lo, Con{False{}, p}, Ks.go(~U32, hi, Con{True{}, p}, acc)), t, n)) == Nat.add(Nat.add(I.one_if(U32.is_eq(v, n)), Nat.add(total(lo, n), total(hi, n))), count(acc, t, n)) : Nat}
      two(I.one_if(U32.is_eq(v, n)), total(lo, n), total(hi, n), count(acc, t, n), count(Ks.go(~U32, hi, Con{True{}, p}, acc), t, n), count(Ks.go(~U32, lo, Con{False{}, p}, Ks.go(~U32, hi, Con{True{}, p}, acc)), t, n), a, b)

def under(s: L.Dict(U32), +p: Ks.Way(), +acc: L.Us(), +t: L.Dict(U32), +n: U32, f: Ks.Fit.at(U32, s, p), +h: Hold(Ta.Tab.entries(U32, s, p), t)) -> {count(Ks.go(~U32, s, p, acc), t, n) == Nat.add(total(s, n), count(acc, t, n)) : Nat}:
  match s f:
    case Tr.Tree.none{} _:
      {==}
    case Tr.Tree.node{+x, +lo, +hi} Tuple{low, Tuple{fl, fh}}:
      +es = {Ta.Maybe.entry(U32, x, Ta.Path.key(p, 0)) : Es()}
      +el = {Ta.Tab.entries(U32, lo, Con{False{}, p}) : Es()}
      +eh = {Ta.Tab.entries(U32, hi, Con{True{}, p}) : Es()}
      +hs = {hold.r(es, join(el, eh), t, h) : Hold(join(el, eh), t)}
      here(x, Ta.Path.key(p, 0), lo, hi, p, acc, t, n, {==}, low, hold.l(es, join(el, eh), t, h), under(hi, Con{True{}, p}, acc, t, n, fh, hold.r(el, eh, t, hs)),
        under(lo, Con{False{}, p}, Ks.go(~U32, hi, Con{True{}, p}, acc), t, n, fl, hold.l(el, eh, t, hs)))

# the sum over a tree is the count of its values
def values(+t: L.Dict(U32), +n: U32, f: Ks.Fit(U32, t)) -> {I.times(L.Us.map(Tr.Tree.keys(~U32, t), t), n) == total(t, n) : Nat}:
  Equal.trans(Nat, count(Tr.Tree.keys(~U32, t), t, n), Nat.add(total(t, n), 0n), total(t, n), under(t, Nil{}, Nil{}, t, n, f, hold.all(t)), K.add.zero(total(t, n)))
