# Who has a free word
# ===================
#
# For the touches of a lane (./lanes_stay_mine.bend). A word in no place goes to the lane whose piece it is in (Pl.Free.who). The pieces do not overlap (LEMMA behind), so a free word of the piece of the lane 1 + i is its own (LEMMA mine), and one
# that is in no piece is the first lane's (LEMMA first): one behind all pieces, or one before them.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_touch_own.bend as Ow
import ./lanes_stay_places.bend as Pl

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# the page where the piece i starts
def Page(+i: Nat, +p: Nat, +n: Nat) -> Nat:
  Nat.add(p, Nat.mul(i, n))

def At(+i: Nat, +p: U32, +c: U32) -> Nat:
  Nat.mul(Page(i, U32.to_nat(p), N.Piece.pages(c)), N.Page.words())

def Size(+c: U32) -> Nat:
  Nat.mul(N.Piece.pages(c), N.Page.words())

def mul.le(+a: Nat, +b: Nat, +x: Nat, h: Gc.Le(a, b)) -> Gc.Le(Nat.mul(a, x), Nat.mul(b, x)):
  Li.le.of(Nat.mul(a, x), Nat.mul(b, x), Li.d.mul(a, b, x, Li.d.of(a, b, h)))

def page.next(+i: Nat, +j: Nat, +p: Nat, +n: Nat, h: Gc.Le(1n+i, j)) -> Gc.Le(Nat.add(n, Page(i, p, n)), Page(j, p, n)):
  %K.add.swap(n, p, Nat.mul(i, n)) : Gc.Le(_, Page(j, p, n))
  K.le.mono(p, Nat.mul(1n+i, n), Nat.mul(j, n), mul.le(1n+i, j, n, h))

# LEMMA
def behind(+i: Nat, +j: Nat, +p: U32, +c: U32, +h: Gc.Le(1n+i, j)) -> Gc.Le(Nat.add(Size(c), At(i, p, c)), At(j, p, c)):
  %Li.mul.add.l(N.Piece.pages(c), Page(i, U32.to_nat(p), N.Piece.pages(c)), N.Page.words()) : Gc.Le(_, At(j, p, c))
  mul.le(Nat.add(N.Piece.pages(c), Page(i, U32.to_nat(p), N.Piece.pages(c))), Page(j, U32.to_nat(p), N.Piece.pages(c)), N.Page.words(), page.next(i, j, U32.to_nat(p), N.Piece.pages(c), h))

# the word is in the piece i
def In(+i: Nat, +p: U32, +c: U32, +w: Nat) -> Data:
  Gc.And(Gc.Le(At(i, p, c), w), Gc.Le(1n+w, Nat.add(Size(c), At(i, p, c))))

def no.next(w: Nat) -> {Nat.is_le(1n+w, w) == False{} : Bool}:
  match w:
    case 0n:
      {==}
    case 1n+v:
      no.next(v)

def not.le(b: Bool, +a: Nat, +w: Nat, +e: {Nat.is_le(a, w) == b : Bool}, +h: Gc.Le(1n+w, a)) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      K.ft({True{} == False{} : Bool}, Equal.trans(Bool, True{}, Nat.is_le(1n+w, w), False{}, Equal.sym(Bool, Nat.is_le(1n+w, w), True{}, K.le.trans(1n+w, a, w, h, e)), no.next(w)))

def not.lt(b: Bool, +w: Nat, +a: Nat, +e: {Nat.is_lt(w, a) == b : Bool}, +h: Gc.Le(a, w)) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      K.ft({True{} == False{} : Bool}, Equal.trans(Bool, True{}, Nat.is_le(1n+w, w), False{}, Equal.sym(Bool, Nat.is_le(1n+w, w), True{}, K.le.trans(1n+w, a, w, K.lt.le(w, a, e), h)), no.next(w)))

# a word before the piece i, or behind it, is not in it
def Out(+i: Nat, +p: U32, +c: U32, +w: Nat) -> Data:
  Gc.Alt(Gc.Le(1n+w, At(i, p, c)), Gc.Le(Nat.add(Size(c), At(i, p, c)), w))

def and.false(a: Bool) -> {Bool.and(a, False{}) == False{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def out(+i: Nat, +p: U32, +c: U32, +w: Nat, h: Out(i, p, c, w)) -> {Pl.Spot.has(N.Piece.spot(i, p, c), w) == False{} : Bool}:
  match h:
    case Inl{+l}:
      %Equal.sym(Bool, Nat.is_le(At(i, p, c), w), False{}, not.le(Nat.is_le(At(i, p, c), w), At(i, p, c), w, {==}, l)) : {Bool.and(_, Nat.is_lt(w, Nat.add(Size(c), At(i, p, c)))) == False{} : Bool}
      {==}
    case Inr{+l}:
      %Equal.sym(Bool, Nat.is_lt(w, Nat.add(Size(c), At(i, p, c))), False{}, not.lt(Nat.is_lt(w, Nat.add(Size(c), At(i, p, c))), w, Nat.add(Size(c), At(i, p, c)), {==}, l)) : {Bool.and(Nat.is_le(At(i, p, c), w), _) == False{} : Bool}
      and.false(Nat.is_le(At(i, p, c), w))

def inside(+i: Nat, +p: U32, +c: U32, +w: Nat, h: In(i, p, c, w)) -> Yes(Pl.Spot.has(N.Piece.spot(i, p, c), w)):
  match h:
    case Tuple{+a, +b}:
      K.and.i(Nat.is_le(At(i, p, c), w), Nat.is_lt(w, Nat.add(Size(c), At(i, p, c))), a, K.le.lt(w, Nat.add(Size(c), At(i, p, c)), b))

# a word of the piece i is before each later one
def before(+i: Nat, +j: Nat, +p: U32, +c: U32, +w: Nat, +h: Gc.Le(1n+i, j), q: In(i, p, c, w)) -> Out(j, p, c, w):
  match q:
    case Tuple{_, b}:
      Inl{K.le.trans(1n+w, Nat.add(Size(c), At(i, p, c)), At(j, p, c), b, behind(i, j, p, c, h))}

def skip(+j: Nat, +p: U32, +c: U32, +w: Nat, +x: Nat, o: Out(j, p, c, w), h: {Pl.Free.who(j, p, c, w) == x : Nat}) -> {Pl.Free.who(1n+j, p, c, w) == x : Nat}:
  %Equal.sym(Bool, Pl.Spot.has(N.Piece.spot(j, p, c), w), False{}, out(j, p, c, w, o)) : {Bool.pick(Nat, _, 2n+j, Pl.Free.who(j, p, c, w)) == x : Nat}
  h

def here(+i: Nat, +p: U32, +c: U32, +w: Nat, q: In(i, p, c, w)) -> {Pl.Free.who(1n+i, p, c, w) == 2n+i : Nat}:
  %Equal.sym(Bool, Pl.Spot.has(N.Piece.spot(i, p, c), w), True{}, inside(i, p, c, w, q)) : {Bool.pick(Nat, _, 2n+i, Pl.Free.who(i, p, c, w)) == 2n+i : Nat}
  {==}

def mine.at(b: Bool, +i: Nat, +j: Nat, +p: U32, +c: U32, +w: Nat, +e: {Nat.is_eq(i, j) == b : Bool}, +h: Yes(Nat.is_lt(i, 1n+j)), +q: In(i, p, c, w), go: @g: Yes(Nat.is_lt(i, j)) -> {Pl.Free.who(j, p, c, w) == 2n+i : Nat}) -> {Pl.Free.who(1n+j, p, c, w) == 2n+i : Nat}:
  match b:
    case True{}:
      %K.eq.nat(i, j, e) : {Pl.Free.who(1n+_, p, c, w) == 2n+i : Nat}
      here(i, p, c, w, q)
    case False{}:
      +l = K.lt.before(i, j, h, e)
      skip(j, p, c, w, 2n+i, before(i, j, p, c, w, K.lt.le(i, j, l), q), go(l))

# LEMMA
def mine(k: Nat, +i: Nat, +p: U32, +c: U32, +w: Nat, +h: Yes(Nat.is_lt(i, k)), +q: In(i, p, c, w)) -> {Pl.Free.who(k, p, c, w) == 2n+i : Nat}:
  match k:
    case 0n:
      K.lt.zero({1n == 2n+i : Nat}, i, h)
    case 1n++j:
      mine.at(Nat.is_eq(i, j), i, j, p, c, w, {==}, h, q, g => mine(j, i, p, c, w, g, q))

# the word is in none of the first k pieces
def Outs(k: Nat, +p: U32, +c: U32, +w: Nat) -> Data:
  match k:
    case 0n:
      Unit
    case 1n++i:
      Gc.And(Out(i, p, c, w), Outs(i, p, c, w))

# LEMMA
def first(k: Nat, +p: U32, +c: U32, +w: Nat, h: Outs(k, p, c, w)) -> {Pl.Free.who(k, p, c, w) == 1n : Nat}:
  match k h:
    case 0n _:
      {==}
    case 1n++j Tuple{o, t}:
      skip(j, p, c, w, 1n, o, first(j, p, c, w, t))

def outs.high(k: Nat, +j: Nat, +p: U32, +c: U32, +w: Nat, +h: Gc.Le(k, j), +l: Gc.Le(At(j, p, c), w)) -> Outs(k, p, c, w):
  match k:
    case 0n:
      Unit{}
    case 1n++i:
      (Inr{K.le.trans(Nat.add(Size(c), At(i, p, c)), At(j, p, c), w, behind(i, j, p, c, h), l)}, outs.high(i, j, p, c, w, K.lt.weak(i, j, K.le.lt(i, j, h)), l))

# the pieces begin at the page p
def start(+i: Nat, +p: U32, +c: U32) -> Gc.Le(At(0n, p, c), At(i, p, c)):
  mul.le(Page(0n, U32.to_nat(p), N.Piece.pages(c)), Page(i, U32.to_nat(p), N.Piece.pages(c)), N.Page.words(), K.le.mono(U32.to_nat(p), 0n, Nat.mul(i, N.Piece.pages(c)), K.le.of_zero(Nat.mul(i, N.Piece.pages(c)))))

def outs.low(k: Nat, +p: U32, +c: U32, +w: Nat, +l: Gc.Le(1n+w, At(0n, p, c))) -> Outs(k, p, c, w):
  match k:
    case 0n:
      Unit{}
    case 1n++i:
      (Inl{K.le.trans(1n+w, At(0n, p, c), At(i, p, c), l, start(i, p, c))}, outs.low(i, p, c, w, l))

# THE WORDS OF THE DEAL
# ---------------------

# LEMMA: a word in no place, in the piece of the lane 1 + i
def helper(+n: Nat, +ps: Ow.Spots(), +k: Nat, +p: U32, +c: U32, +i: Nat, +w: Nat, +h: Yes(Nat.is_lt(w, n)), +m: Yes(S.Spots.miss(ps, Gc.Spot{w, 1n})), +l: Yes(Nat.is_lt(i, k)), +q: In(i, p, c, w)) -> Ow.Owned(Pl.Free(n, ps, k, p, c), 1n+i, w):
  Ow.free(n, ps, k, p, c, 1n+i, w, h, m, mine(k, i, p, c, w, l, q))

# LEMMA: a word in no place and in no piece
def alone(+n: Nat, +ps: Ow.Spots(), +k: Nat, +p: U32, +c: U32, +w: Nat, +h: Yes(Nat.is_lt(w, n)), +m: Yes(S.Spots.miss(ps, Gc.Spot{w, 1n})), q: Outs(k, p, c, w)) -> Ow.Owned(Pl.Free(n, ps, k, p, c), 0n, w):
  Ow.free(n, ps, k, p, c, 0n, w, h, m, first(k, p, c, w, q))
