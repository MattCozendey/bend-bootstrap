# Drive: the place of a block in the list of the blocks
# =====================================================
#
# The optimizer has the last block first; so a block's number is how many come after it in
# the list. Here is which template the block of a number was made for.

import Base
import ../../Naive/proofs/kit.bend as K
import ../../Flow/impl.bend as Fl
import ../../Flat/impl.bend as Fa
import ./rel.bend as R
import ./run.bend as N
import ./run_spec.bend as W
import ./code_kit.bend as Ki
import ./world_grows.bend as G
import ./world_fits.bend as F

# Numbers in a list
# -----------------

def at.if(hit: Bool, b: Fl.Block, rest: Unit -> Maybe<&2, Fl.Block>) -> Maybe<&2, Fl.Block>:
  match hit:
    case True{}:
      Some{b}
    case False{}:
      rest(Unit{})

# the block of the number u
def at(bs: List<&2, Fl.Block>, +u: Nat) -> Maybe<&2, Fl.Block>:
  match bs:
    case Nil{}:
      None{}
    case Con{b, +rest}:
      at.if(Nat.is_eq(List.length(&2, Fl.Block, rest), u), b, z => at(rest, u))

def less.if(hit: Bool, +m: Nat, +u: Nat, -b: Fl.Block, -c: Fl.Block, -r: Maybe<&2, Fl.Block>, q: {Nat.is_eq(m, u) == hit : Bool}, e: {at.if(hit, b, z => r) == Some{c} : Maybe<&2, Fl.Block>},
  ih: @e: {r == Some{c} : Maybe<&2, Fl.Block>} -> R.True(Nat.is_lt(u, m))) -> R.True(Nat.is_lt(u, 1n+m)):
  match hit:
    case True{}:
      %G.nat.eq(m, u, q) : R.True(Nat.is_lt(_, 1n+m))
      G.lt.self(m)
    case False{}:
      G.lt.up(u, m, ih(e))

def at.less(bs: List<&2, Fl.Block>, +u: Nat, +c: Fl.Block, e: {at(bs, u) == Some{c} : Maybe<&2, Fl.Block>}) -> R.True(Nat.is_lt(u, List.length(&2, Fl.Block, bs))):
  match bs:
    case Nil{}:
      Ki.none.some(Fl.Block, R.True(Nat.is_lt(u, 0n)), c, e)
    case Con{+b, +rest}:
      less.if(Nat.is_eq(List.length(&2, Fl.Block, rest), u), List.length(&2, Fl.Block, rest), u, b, c, at(rest, u), {==}, e, e2 => at.less(rest, u, c, e2))

# c is in the list bs, or it is one of the blocks r after these
def In(-bs: List<&2, Fl.Block>, -r: List<&2, Fl.Block>, -u: Nat, -c: Fl.Block) -> Data:
  N.Alt({at(bs, u) == Some{c} : Maybe<&2, Fl.Block>}, Sigma<&2, &2, Nat, i => R.P2({u == Nat.add(List.length(&2, Fl.Block, bs), i) : Nat}, {List.get(&2, Fl.Block, r, i) == Some{c} : Maybe<&2, Fl.Block>})>)

def in.split(+b: Fl.Block, +rest: List<&2, Fl.Block>, +r: List<&2, Fl.Block>, +u: Nat, +c: Fl.Block, h: In(rest, Con{b, r}, u, c)) -> In(Con{b, rest}, r, u, c):
  (left, +k) = h
  match left:
    case True{}:
      (left, (%Equal.sym(Bool, Nat.is_eq(List.length(&2, Fl.Block, rest), u), False{}, G.lt.not(u, List.length(&2, Fl.Block, rest), at.less(rest, u, c, k))) : {at.if(_, b, z => at(rest, u)) == Some{c} : Maybe<&2, Fl.Block>}; k))
    case False{}:
      (+i, q) = k
      (+e, g) = q
      {\{Zero: +e2 => g2 => (True{}, (%Equal.sym(Nat, u, List.length(&2, Fl.Block, rest), Equal.trans(Nat, u, Nat.add(List.length(&2, Fl.Block, rest), 0n), List.length(&2, Fl.Block, rest), e2, K.add_zero(List.length(&2, Fl.Block, rest)))) : {at.if(Nat.is_eq(List.length(&2, Fl.Block, rest), _), b, z2 => at(rest, _)) == Some{c} : Maybe<&2, Fl.Block>}; %Equal.sym(Bool, Nat.is_eq(List.length(&2, Fl.Block, rest), List.length(&2, Fl.Block, rest)), True{}, F.nat.same(List.length(&2, Fl.Block, rest))) : {at.if(_, b, z2 => at(rest, List.length(&2, Fl.Block, rest))) == Some{c} : Maybe<&2, Fl.Block>}; Equal.cong(Fl.Block, Maybe<&2, Fl.Block>, z2 => Some{z2}, b, c, Ki.some.inj(Fl.Block, b, c, g2)))); \{Succ: +j => +e2 => g2 => (False{}, (j, (Equal.trans(Nat, u, Nat.add(List.length(&2, Fl.Block, rest), 1n+j), 1n+Nat.add(List.length(&2, Fl.Block, rest), j), e2, K.add_succ(List.length(&2, Fl.Block, rest), j)), g2))); \{}}} : @i2: Nat -> @+e2: {u == Nat.add(List.length(&2, Fl.Block, rest), i2) : Nat} -> @g2: {List.get(&2, Fl.Block, Con{b, r}, i2) == Some{c} : Maybe<&2, Fl.Block>} -> In(Con{b, rest}, r, u, c)}(i, e, g)

def get.in(bs: List<&2, Fl.Block>, +r: List<&2, Fl.Block>, +u: Nat, +c: Fl.Block, e: {List.get(&2, Fl.Block, Fa.Blocks.rev(bs, r), u) == Some{c} : Maybe<&2, Fl.Block>}) -> In(bs, r, u, c):
  match bs:
    case Nil{}:
      (False{}, (u, ({==}, e)))
    case Con{+b, +rest}:
      in.split(b, rest, r, u, c, get.in(rest, Con{b, r}, u, c, e))

def in.none(-bs: List<&2, Fl.Block>, -u: Nat, +c: Fl.Block, h: In(bs, Nil{}, u, c)) -> {at(bs, u) == Some{c} : Maybe<&2, Fl.Block>}:
  (left, k) = h
  match left:
    case True{}:
      k
    case False{}:
      (i, q) = k
      (_, g) = q
      Ki.none.some(Fl.Block, {at(bs, u) == Some{c} : Maybe<&2, Fl.Block>}, c, g)

def get.at(+bs: List<&2, Fl.Block>, +u: Nat, +c: Fl.Block, e: W.Block.at(bs, u, c)) -> {at(bs, u) == Some{c} : Maybe<&2, Fl.Block>}:
  in.none(bs, u, c, get.in(bs, Nil{}, u, c, e))
