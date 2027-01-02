# Drive: the place of a block in the list of the blocks
# =====================================================
#
# The optimizer has the last block first; so a block's number is how many come after it in
# the list. Here is which template the block of a number was made for.

import Base
import ../../Flow/impl.bend as Fl
import ../../Flat/impl.bend as Fa
import ./rel.bend as R
import ./run_spec.bend as W
import ./world_grows.bend as G
import ../../../Shared/proofs/kit.bend as K1
import ../../../Shared/proofs/arith.bend as A
import ./terms.bend as Te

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
      at.if(Nat.is_eq(Te.length.of4(rest), u), b, z => at(rest, u))

def less.if(hit: Bool, +m: Nat, +u: Nat, -b: Fl.Block, -c: Fl.Block, -r: Maybe<&2, Fl.Block>, q: {Nat.is_eq(m, u) == hit : Bool}, e: {at.if(hit, b, z => r) == Some{c} : Maybe<&2, Fl.Block>},
  ih: @e: {r == Some{c} : Maybe<&2, Fl.Block>} -> K1.Yes(Nat.is_lt(u, m))) -> K1.Yes(Nat.is_lt(u, 1n+m)):
  match hit:
    case True{}:
      %K1.eq.nat(m, u, q) : K1.Yes(Nat.is_lt(_, 1n+m))
      A.lt.next(m)
    case False{}:
      K1.lt.succ(u, m, ih(e))

def at.less(bs: List<&2, Fl.Block>, +u: Nat, +c: Fl.Block, e: {at(bs, u) == Some{c} : Maybe<&2, Fl.Block>}) -> K1.Yes(Nat.is_lt(u, List.length(&2, Fl.Block, bs))):
  match bs:
    case Nil{}:
      K1.none.some(Fl.Block, K1.Yes(Nat.is_lt(u, 0n)), c, e)
    case Con{+b, +rest}:
      less.if(Nat.is_eq(Te.length.of4(rest), u), Te.length.of4(rest), u, b, c, at(rest, u), {==}, e, e2 => at.less(rest, u, c, e2))

# c is in the list bs, or it is one of the blocks r after these
def In(-bs: List<&2, Fl.Block>, -r: List<&2, Fl.Block>, -u: Nat, -c: Fl.Block) -> Data:
  K1.Alt({at(bs, u) == Some{c} : Maybe<&2, Fl.Block>}, Sigma<&2, &2, Nat, i => K1.P2({u == Nat.add(List.length(&2, Fl.Block, bs), i) : Nat}, {List.get(&2, Fl.Block, r, i) == Some{c} : Maybe<&2, Fl.Block>})>)

def in.split(+b: Fl.Block, +rest: List<&2, Fl.Block>, +r: List<&2, Fl.Block>, +u: Nat, +c: Fl.Block, h: In(rest, Con{b, r}, u, c)) -> In(Con{b, rest}, r, u, c):
  (left, +k) = h
  match left:
    case True{}:
      (left, (%Equal.sym(Bool, Nat.is_eq(Te.length.of4(rest), u), False{}, K1.not.back(u, Te.length.of4(rest), at.less(rest, u, c, k))) : {at.if(_, b, z => at(rest, u)) == Some{c} : Maybe<&2, Fl.Block>}; k))
    case False{}:
      (+i, q) = k
      (+e, g) = q
      {\{Zero: e2 => g2 => (True{}, (%Equal.sym(Nat, u, Te.length.of4(rest), (%K1.add.zero(Te.length.of4(rest)) : {u == _ : Nat}; e2)) : {at.if(Nat.is_eq(Te.length.of4(rest), _), b, z2 => at(rest, _)) == Some{c} : Maybe<&2, Fl.Block>}; %Equal.sym(Bool, Nat.is_eq(Te.length.of4(rest), Te.length.of4(rest)), True{}, K1.eq.refl(Te.length.of4(rest))) : {at.if(_, b, z2 => at(rest, Te.length.of4(rest))) == Some{c} : Maybe<&2, Fl.Block>}; (%K1.some.inj(Fl.Block, b, c, g2) : {Some{b} == Some{_} : Maybe<&2, Fl.Block>}; {==}))); \{Succ: +j => e2 => g2 => (False{}, (j, (Equal.trans(Nat, u, Nat.add(Te.length.of4(rest), 1n+j), 1n+Nat.add(Te.length.of4(rest), j), e2, K1.add.succ(Te.length.of4(rest), j)), g2))); \{}}} : @i2: Nat -> @+e2: {u == Nat.add(Te.length.of4(rest), i2) : Nat} -> @g2: {List.get(&2, Fl.Block, Con{b, r}, i2) == Some{c} : Maybe<&2, Fl.Block>} -> In(Con{b, rest}, r, u, c)}(i, e, g)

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
      K1.none.some(Fl.Block, {at(bs, u) == Some{c} : Maybe<&2, Fl.Block>}, c, g)
