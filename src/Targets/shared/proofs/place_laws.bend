import Base
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Names/proof.bend as Np
import ../../../Shared/shared.bend as Sd
import ../../../Shared/proofs/kit.bend as K
import ../../Spirv/Machine/proofs/floats/group.bend as Gr
import ../place.bend as Pl

# The laws of places
# ==================
#
# A tree of sizes stands for the list of them, in their order. The place of a part is the sum of the sizes before it,
# after any sizes that were added and any that were changed.

def Xs() -> Data:
  List<&2, U32>

# the sizes that t has
def Flat(t: Pl.Sums) -> Xs():
  match t:
    case Pl.Sums.none{}:
      Nil{}
    case Pl.Sums.leaf{n}:
      [n]
    case Pl.Sums.node{_, _, lo, hi}:
      K.app(U32, Flat(lo), Flat(hi))

def Sum(xs: Xs()) -> U32:
  match xs:
    case Nil{}:
      0
    case Con{x, rest}:
      U32.add(x, Sum(rest))

# the sum of the first i
def Upto(xs: Xs(), i: Nat) -> U32:
  match xs i:
    case Nil{} _:
      0
    case Con{_, _} 0n:
      0
    case Con{x, rest} 1n+p:
      U32.add(x, Upto(rest, p))

# xs with n at the place i
def Put(xs: Xs(), i: Nat, n: U32) -> Xs():
  match xs i:
    case Nil{} _:
      Nil{}
    case Con{_, rest} 0n:
      Con{n, rest}
    case Con{x, rest} 1n+p:
      Con{x, Put(rest, p, n)}

# what each node says of the parts below it holds
def Ok(t: Pl.Sums) -> Data:
  match t:
    case Pl.Sums.node{c, n, +lo, +hi}:
      K.P2({c == Nat.add(Pl.Sums.count(lo), Pl.Sums.count(hi)) : Nat}, K.P2({n == U32.add(Pl.Sums.total(lo), Pl.Sums.total(hi)) : U32}, K.P2(Ok(lo), Ok(hi))))
    case _:
      Unit

# Lists of sizes
# --------------

def add.assoc(+a: U32, +b: U32, +c: U32) -> {U32.add(U32.add(a, b), c) == U32.add(a, U32.add(b, c)) : U32}:
  Gr.eq(Nil{}, [a, b, c], Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.v{1n}}, Gr.G.v{2n}}, Gr.G.a{Gr.G.v{0n}, Gr.G.a{Gr.G.v{1n}, Gr.G.v{2n}}}, {==})

def sum.app(xs: Xs(), +ys: Xs()) -> {Sum(K.app(U32, xs, ys)) == U32.add(Sum(xs), Sum(ys)) : U32}:
  match xs:
    case Nil{}:
      Equal.sym(U32, U32.add(0, Sum(ys)), Sum(ys), Gr.zero.l(Sum(ys)))
    case Con{+x, +rest}:
      %Equal.sym(U32, U32.add(U32.add(x, Sum(rest)), Sum(ys)), U32.add(x, U32.add(Sum(rest), Sum(ys))), add.assoc(x, Sum(rest), Sum(ys))) : {U32.add(x, Sum(K.app(U32, rest, ys))) == _ : U32}
      Equal.cong(U32, U32, s => U32.add(x, s), Sum(K.app(U32, rest, ys)), U32.add(Sum(rest), Sum(ys)), sum.app(rest, ys))

def upto.lo(xs: Xs(), +ys: Xs(), i: Nat, h: {Nat.is_lt(i, K.len(U32, xs)) == True{} : Bool}) -> {Upto(K.app(U32, xs, ys), i) == Upto(xs, i) : U32}:
  match xs i:
    case Nil{} +i0:
      K.lt.zero({Upto(ys, i0) == 0 : U32}, i0, h)
    case Con{_, _} 0n:
      {==}
    case Con{+x, +rest} 1n++p:
      Equal.cong(U32, U32, s => U32.add(x, s), Upto(K.app(U32, rest, ys), p), Upto(rest, p), upto.lo(rest, ys, p, h))

def upto.hi(xs: Xs(), +ys: Xs(), i: Nat, h: {Nat.is_lt(i, K.len(U32, xs)) == False{} : Bool}) -> {Upto(K.app(U32, xs, ys), i) == U32.add(Sum(xs), Upto(ys, Nat.sub(i, K.len(U32, xs)))) : U32}:
  match xs i:
    case Nil{} +i0:
      %Equal.sym(Nat, Nat.sub(i0, 0n), i0, K.sub.zero(i0)) : {Upto(ys, i0) == U32.add(0, Upto(ys, _)) : U32}
      Equal.sym(U32, U32.add(0, Upto(ys, i0)), Upto(ys, i0), Gr.zero.l(Upto(ys, i0)))
    case Con{+x, +rest} 0n:
      K.ft({0 == U32.add(U32.add(x, Sum(rest)), Upto(ys, 0n)) : U32}, h)
    case Con{+x, +rest} 1n++p:
      +q = Upto(ys, Nat.sub(p, K.len(U32, rest)))
      %Equal.sym(U32, U32.add(U32.add(x, Sum(rest)), q), U32.add(x, U32.add(Sum(rest), q)), add.assoc(x, Sum(rest), q)) : {U32.add(x, Upto(K.app(U32, rest, ys), p)) == _ : U32}
      Equal.cong(U32, U32, s => U32.add(x, s), Upto(K.app(U32, rest, ys), p), U32.add(Sum(rest), q), upto.hi(rest, ys, p, h))

def put.lo(xs: Xs(), +ys: Xs(), i: Nat, +n: U32, h: {Nat.is_lt(i, K.len(U32, xs)) == True{} : Bool}) -> {Put(K.app(U32, xs, ys), i, n) == K.app(U32, Put(xs, i, n), ys) : Xs()}:
  match xs i:
    case Nil{} +i0:
      K.lt.zero({Put(ys, i0, n) == ys : Xs()}, i0, h)
    case Con{_, _} 0n:
      {==}
    case Con{+x, +rest} 1n++p:
      Equal.cong(Xs(), Xs(), s => Con{x, s}, Put(K.app(U32, rest, ys), p, n), K.app(U32, Put(rest, p, n), ys), put.lo(rest, ys, p, n, h))

def put.hi(xs: Xs(), +ys: Xs(), i: Nat, +n: U32, h: {Nat.is_lt(i, K.len(U32, xs)) == False{} : Bool}) -> {Put(K.app(U32, xs, ys), i, n) == K.app(U32, xs, Put(ys, Nat.sub(i, K.len(U32, xs)), n)) : Xs()}:
  match xs i:
    case Nil{} +i0:
      Equal.cong(Nat, Xs(), j => Put(ys, j, n), i0, Nat.sub(i0, 0n), Equal.sym(Nat, Nat.sub(i0, 0n), i0, K.sub.zero(i0)))
    case Con{+x, +rest} 0n:
      K.ft({Con{n, K.app(U32, rest, ys)} == Con{x, K.app(U32, rest, Put(ys, 0n, n))} : Xs()}, h)
    case Con{+x, +rest} 1n++p:
      Equal.cong(Xs(), Xs(), s => Con{x, s}, Put(K.app(U32, rest, ys), p, n), K.app(U32, rest, Put(ys, Nat.sub(p, K.len(U32, rest)), n)), put.hi(rest, ys, p, n, h))

# Trees
# -----

def count.is(t: Pl.Sums, h: Ok(t)) -> {Pl.Sums.count(t) == K.len(U32, Flat(t)) : Nat}:
  match t h:
    case Pl.Sums.none{} _:
      {==}
    case Pl.Sums.leaf{_} _:
      {==}
    case Pl.Sums.node{+c, _, +lo, +hi} Tuple{ec, Tuple{_, Tuple{hl, hh}}}:
      %Equal.sym(Nat, K.len(U32, K.app(U32, Flat(lo), Flat(hi))), Nat.add(K.len(U32, Flat(lo)), K.len(U32, Flat(hi))), K.len.app(U32, Flat(lo), Flat(hi))) : {c == _ : Nat}
      %count.is(lo, hl) : {c == Nat.add(_, K.len(U32, Flat(hi))) : Nat}
      %count.is(hi, hh) : {c == Nat.add(Pl.Sums.count(lo), _) : Nat}
      ec

def total.is(t: Pl.Sums, h: Ok(t)) -> {Pl.Sums.total(t) == Sum(Flat(t)) : U32}:
  match t h:
    case Pl.Sums.none{} _:
      {==}
    case Pl.Sums.leaf{+n} _:
      Equal.sym(U32, U32.add(n, 0), n, Gr.zero(n))
    case Pl.Sums.node{_, +n, +lo, +hi} Tuple{_, Tuple{en, Tuple{hl, hh}}}:
      %Equal.sym(U32, Sum(K.app(U32, Flat(lo), Flat(hi))), U32.add(Sum(Flat(lo)), Sum(Flat(hi))), sum.app(Flat(lo), Flat(hi))) : {n == _ : U32}
      %total.is(lo, hl) : {n == U32.add(_, Sum(Flat(hi))) : U32}
      %total.is(hi, hh) : {n == U32.add(Pl.Sums.total(lo), _) : U32}
      en

def ok.join(+lo: Pl.Sums, +hi: Pl.Sums, hl: Ok(lo), hh: Ok(hi)) -> Ok(Pl.Sums.join(lo, hi)):
  ({==}, ({==}, (hl, hh)))

def ok.add.if(b: Bool, +c: Nat, +m: U32, +lo: Pl.Sums, +hi: Pl.Sums, +n: U32, +h: Ok(Pl.Sums.node{c, m, lo, hi}), hl: Ok(lo), ih: Ok(Pl.Sums.add(hi, n))) ->
  Ok(Pl.Sums.if(Pl.Sums, b, u => Pl.Sums.join(Pl.Sums.node{c, m, lo, hi}, Pl.Sums.leaf{n}), u => Pl.Sums.join(lo, Pl.Sums.add(hi, n)))):
  match b:
    case True{}:
      ok.join(Pl.Sums.node{c, m, lo, hi}, Pl.Sums.leaf{n}, h, Unit{})
    case False{}:
      ok.join(lo, Pl.Sums.add(hi, n), hl, ih)

def ok.add(t: Pl.Sums, +n: U32, +h: Ok(t)) -> Ok(Pl.Sums.add(t, n)):
  match t h:
    case Pl.Sums.none{} _:
      Unit{}
    case Pl.Sums.leaf{+m} _:
      ok.join(Pl.Sums.leaf{m}, Pl.Sums.leaf{n}, Unit{}, Unit{})
    case Pl.Sums.node{+c, +m, +lo, +hi} Tuple{+ec, Tuple{+en, Tuple{+hl, +hh}}}:
      ok.add.if(Nat.is_eq(Pl.Sums.count(lo), Pl.Sums.count(hi)), c, m, lo, hi, n, (ec, (en, (hl, hh))), hl, ok.add(hi, n, hh))

def flat.add.if(b: Bool, +c: Nat, +m: U32, +lo: Pl.Sums, +hi: Pl.Sums, +n: U32, ih: {Flat(Pl.Sums.add(hi, n)) == K.app(U32, Flat(hi), [n]) : Xs()}) ->
  {Flat(Pl.Sums.if(Pl.Sums, b, u => Pl.Sums.join(Pl.Sums.node{c, m, lo, hi}, Pl.Sums.leaf{n}), u => Pl.Sums.join(lo, Pl.Sums.add(hi, n)))) == K.app(U32, K.app(U32, Flat(lo), Flat(hi)), [n]) : Xs()}:
  match b:
    case True{}:
      {==}
    case False{}:
      %Equal.sym(Xs(), Flat(Pl.Sums.add(hi, n)), K.app(U32, Flat(hi), [n]), ih) : {K.app(U32, Flat(lo), _) == K.app(U32, K.app(U32, Flat(lo), Flat(hi)), [n]) : Xs()}
      Equal.sym(Xs(), K.app(U32, K.app(U32, Flat(lo), Flat(hi)), [n]), K.app(U32, Flat(lo), K.app(U32, Flat(hi), [n])), K.app.assoc(U32, Flat(lo), Flat(hi), [n]))

# LAW: a part that is added comes last
def flat.add(t: Pl.Sums, +n: U32) -> {Flat(Pl.Sums.add(t, n)) == K.app(U32, Flat(t), [n]) : Xs()}:
  match t:
    case Pl.Sums.none{}:
      {==}
    case Pl.Sums.leaf{_}:
      {==}
    case Pl.Sums.node{+c, +m, +lo, +hi}:
      flat.add.if(Nat.is_eq(Pl.Sums.count(lo), Pl.Sums.count(hi)), c, m, lo, hi, n, flat.add(hi, n))

def at.leaf(i: Nat, +n: U32) -> {Pl.Sums.at(Pl.Sums.leaf{n}, i) == Upto([n], i) : U32}:
  match i:
    case 0n:
      {==}
    case 1n+_:
      Equal.sym(U32, U32.add(n, 0), n, Gr.zero(n))

def at.if(b: Bool, +lo: Pl.Sums, +hi: Pl.Sums, +i: Nat, +hl: Ok(lo), e: {Nat.is_lt(i, Pl.Sums.count(lo)) == b : Bool},
  il: {Pl.Sums.at(lo, i) == Upto(Flat(lo), i) : U32}, ih: {Pl.Sums.at(hi, Nat.sub(i, Pl.Sums.count(lo))) == Upto(Flat(hi), Nat.sub(i, Pl.Sums.count(lo))) : U32}) ->
  {Pl.Sums.if(U32, b, u => Pl.Sums.at(lo, i), u => U32.add(Pl.Sums.total(lo), Pl.Sums.at(hi, Nat.sub(i, Pl.Sums.count(lo))))) == Upto(K.app(U32, Flat(lo), Flat(hi)), i) : U32}:
  match b:
    case True{}:
      +e1 : {Nat.is_lt(i, K.len(U32, Flat(lo))) == True{} : Bool} = (%count.is(lo, hl) : {Nat.is_lt(i, _) == True{} : Bool}; e)
      Equal.trans(U32, Pl.Sums.at(lo, i), Upto(Flat(lo), i), Upto(K.app(U32, Flat(lo), Flat(hi)), i), il,
        Equal.sym(U32, Upto(K.app(U32, Flat(lo), Flat(hi)), i), Upto(Flat(lo), i), upto.lo(Flat(lo), Flat(hi), i, e1)))
    case False{}:
      +e1 : {Nat.is_lt(i, K.len(U32, Flat(lo))) == False{} : Bool} = (%count.is(lo, hl) : {Nat.is_lt(i, _) == False{} : Bool}; e)
      %Equal.sym(U32, Upto(K.app(U32, Flat(lo), Flat(hi)), i), U32.add(Sum(Flat(lo)), Upto(Flat(hi), Nat.sub(i, K.len(U32, Flat(lo))))), upto.hi(Flat(lo), Flat(hi), i, e1)) :
        {U32.add(Pl.Sums.total(lo), Pl.Sums.at(hi, Nat.sub(i, Pl.Sums.count(lo)))) == _ : U32}
      %count.is(lo, hl) : {U32.add(Pl.Sums.total(lo), Pl.Sums.at(hi, Nat.sub(i, Pl.Sums.count(lo)))) == U32.add(Sum(Flat(lo)), Upto(Flat(hi), Nat.sub(i, _))) : U32}
      %total.is(lo, hl) : {U32.add(Pl.Sums.total(lo), Pl.Sums.at(hi, Nat.sub(i, Pl.Sums.count(lo)))) == U32.add(_, Upto(Flat(hi), Nat.sub(i, Pl.Sums.count(lo)))) : U32}
      Equal.cong(U32, U32, s => U32.add(Pl.Sums.total(lo), s), Pl.Sums.at(hi, Nat.sub(i, Pl.Sums.count(lo))), Upto(Flat(hi), Nat.sub(i, Pl.Sums.count(lo))), ih)

# LAW: the place of the part i is the sum of the sizes before it
def at.is(t: Pl.Sums, +i: Nat, +h: Ok(t)) -> {Pl.Sums.at(t, i) == Upto(Flat(t), i) : U32}:
  match t h:
    case Pl.Sums.none{} _:
      {==}
    case Pl.Sums.leaf{+n} _:
      at.leaf(i, n)
    case Pl.Sums.node{_, _, +lo, +hi} Tuple{+ec, Tuple{+en, Tuple{+hl, +hh}}}:
      at.if(Nat.is_lt(i, Pl.Sums.count(lo)), lo, hi, i, hl, {==}, at.is(lo, i, hl), at.is(hi, Nat.sub(i, Pl.Sums.count(lo)), hh))

def set.leaf(i: Nat, +m: U32, +n: U32) -> {Flat(Pl.Sums.set(Pl.Sums.leaf{m}, i, n)) == Put([m], i, n) : Xs()}:
  match i:
    case 0n:
      {==}
    case 1n+_:
      {==}

def ok.set.if(b: Bool, +lo: Pl.Sums, +hi: Pl.Sums, +i: Nat, +j: Nat, +n: U32, hl: Ok(lo), hh: Ok(hi), il: Ok(Pl.Sums.set(lo, i, n)), ih: Ok(Pl.Sums.set(hi, j, n))) ->
  Ok(Pl.Sums.if(Pl.Sums, b, u => Pl.Sums.join(Pl.Sums.set(lo, i, n), hi), u => Pl.Sums.join(lo, Pl.Sums.set(hi, j, n)))):
  match b:
    case True{}:
      ok.join(Pl.Sums.set(lo, i, n), hi, il, hh)
    case False{}:
      ok.join(lo, Pl.Sums.set(hi, j, n), hl, ih)

def ok.set(t: Pl.Sums, +i: Nat, +n: U32, +h: Ok(t)) -> Ok(Pl.Sums.set(t, i, n)):
  match t h:
    case Pl.Sums.none{} _:
      Unit{}
    case Pl.Sums.leaf{_} _:
      Unit{}
    case Pl.Sums.node{_, _, +lo, +hi} Tuple{+ec, Tuple{+en, Tuple{+hl, +hh}}}:
      +j = Nat.sub(i, Pl.Sums.count(lo))
      ok.set.if(Nat.is_lt(i, Pl.Sums.count(lo)), lo, hi, i, j, n, hl, hh, ok.set(lo, i, n, hl), ok.set(hi, j, n, hh))

def set.if(b: Bool, +lo: Pl.Sums, +hi: Pl.Sums, +i: Nat, +n: U32, +hl: Ok(lo), e: {Nat.is_lt(i, Pl.Sums.count(lo)) == b : Bool},
  il: {Flat(Pl.Sums.set(lo, i, n)) == Put(Flat(lo), i, n) : Xs()}, ih: {Flat(Pl.Sums.set(hi, Nat.sub(i, Pl.Sums.count(lo)), n)) == Put(Flat(hi), Nat.sub(i, Pl.Sums.count(lo)), n) : Xs()}) ->
  {Flat(Pl.Sums.if(Pl.Sums, b, u => Pl.Sums.join(Pl.Sums.set(lo, i, n), hi), u => Pl.Sums.join(lo, Pl.Sums.set(hi, Nat.sub(i, Pl.Sums.count(lo)), n)))) == Put(K.app(U32, Flat(lo), Flat(hi)), i, n) : Xs()}:
  match b:
    case True{}:
      +e1 : {Nat.is_lt(i, K.len(U32, Flat(lo))) == True{} : Bool} = (%count.is(lo, hl) : {Nat.is_lt(i, _) == True{} : Bool}; e)
      %Equal.sym(Xs(), Put(K.app(U32, Flat(lo), Flat(hi)), i, n), K.app(U32, Put(Flat(lo), i, n), Flat(hi)), put.lo(Flat(lo), Flat(hi), i, n, e1)) : {K.app(U32, Flat(Pl.Sums.set(lo, i, n)), Flat(hi)) == _ : Xs()}
      Equal.cong(Xs(), Xs(), s => K.app(U32, s, Flat(hi)), Flat(Pl.Sums.set(lo, i, n)), Put(Flat(lo), i, n), il)
    case False{}:
      +j = Nat.sub(i, Pl.Sums.count(lo))
      +e1 : {Nat.is_lt(i, K.len(U32, Flat(lo))) == False{} : Bool} = (%count.is(lo, hl) : {Nat.is_lt(i, _) == False{} : Bool}; e)
      %Equal.sym(Xs(), Put(K.app(U32, Flat(lo), Flat(hi)), i, n), K.app(U32, Flat(lo), Put(Flat(hi), Nat.sub(i, K.len(U32, Flat(lo))), n)), put.hi(Flat(lo), Flat(hi), i, n, e1)) :
        {K.app(U32, Flat(lo), Flat(Pl.Sums.set(hi, j, n))) == _ : Xs()}
      %count.is(lo, hl) : {K.app(U32, Flat(lo), Flat(Pl.Sums.set(hi, j, n))) == K.app(U32, Flat(lo), Put(Flat(hi), Nat.sub(i, _), n)) : Xs()}
      Equal.cong(Xs(), Xs(), s => K.app(U32, Flat(lo), s), Flat(Pl.Sums.set(hi, j, n)), Put(Flat(hi), j, n), ih)

# LAW: a new size of the part i changes that size and no other
def set.is(t: Pl.Sums, +i: Nat, +n: U32, +h: Ok(t)) -> {Flat(Pl.Sums.set(t, i, n)) == Put(Flat(t), i, n) : Xs()}:
  match t h:
    case Pl.Sums.none{} _:
      {==}
    case Pl.Sums.leaf{+m} _:
      set.leaf(i, m, n)
    case Pl.Sums.node{_, _, +lo, +hi} Tuple{+ec, Tuple{+en, Tuple{+hl, +hh}}}:
      set.if(Nat.is_lt(i, Pl.Sums.count(lo)), lo, hi, i, n, hl, {==}, set.is(lo, i, n, hl), set.is(hi, Nat.sub(i, Pl.Sums.count(lo)), n, hh))
