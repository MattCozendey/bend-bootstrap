# Select: the functions of a home
# ===============================
#
# funs.are: each function of a home is the code of its block, or that of the block that starts
# an array function, with a step for flat arrays before it.

import Base
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../shared/wasm/kit.bend as K
import ../impl.bend as Sl
import ../../Link/proofs/fits.bend as Fi
import ./same.bend as Sm

# Blocks
# ------

def way.eq(a: Fl.Way, b: Fl.Way, h: {Fl.Way.is_eq(a, b) == True{} : Bool}) -> {a == b : Fl.Way}:
  match a b:
    case Fl.Way.run{} Fl.Way.run{}:
      {==}
    case Fl.Way.run{} Fl.Way.fun{+d2}:
      K.ff({Fl.Way.run{} == Fl.Way.fun{d2} : Fl.Way}, h)
    case Fl.Way.run{} Fl.Way.exp{}:
      K.ff({Fl.Way.run{} == Fl.Way.exp{} : Fl.Way}, h)
    case Fl.Way.run{} Fl.Way.frame{}:
      K.ff({Fl.Way.run{} == Fl.Way.frame{} : Fl.Way}, h)
    case Fl.Way.fun{+d1} Fl.Way.run{}:
      K.ff({Fl.Way.fun{d1} == Fl.Way.run{} : Fl.Way}, h)
    case Fl.Way.fun{True{}} Fl.Way.fun{True{}}:
      {==}
    case Fl.Way.fun{True{}} Fl.Way.fun{False{}}:
      K.ff({Fl.Way.fun{True{}} == Fl.Way.fun{False{}} : Fl.Way}, h)
    case Fl.Way.fun{False{}} Fl.Way.fun{True{}}:
      K.ff({Fl.Way.fun{False{}} == Fl.Way.fun{True{}} : Fl.Way}, h)
    case Fl.Way.fun{False{}} Fl.Way.fun{False{}}:
      {==}
    case Fl.Way.fun{+d1} Fl.Way.exp{}:
      K.ff({Fl.Way.fun{d1} == Fl.Way.exp{} : Fl.Way}, h)
    case Fl.Way.fun{+d1} Fl.Way.frame{}:
      K.ff({Fl.Way.fun{d1} == Fl.Way.frame{} : Fl.Way}, h)
    case Fl.Way.exp{} Fl.Way.run{}:
      K.ff({Fl.Way.exp{} == Fl.Way.run{} : Fl.Way}, h)
    case Fl.Way.exp{} Fl.Way.fun{+d2}:
      K.ff({Fl.Way.exp{} == Fl.Way.fun{d2} : Fl.Way}, h)
    case Fl.Way.exp{} Fl.Way.exp{}:
      {==}
    case Fl.Way.exp{} Fl.Way.frame{}:
      K.ff({Fl.Way.exp{} == Fl.Way.frame{} : Fl.Way}, h)
    case Fl.Way.frame{} Fl.Way.run{}:
      K.ff({Fl.Way.frame{} == Fl.Way.run{} : Fl.Way}, h)
    case Fl.Way.frame{} Fl.Way.fun{+d2}:
      K.ff({Fl.Way.frame{} == Fl.Way.fun{d2} : Fl.Way}, h)
    case Fl.Way.frame{} Fl.Way.exp{}:
      K.ff({Fl.Way.frame{} == Fl.Way.exp{} : Fl.Way}, h)
    case Fl.Way.frame{} Fl.Way.frame{}:
      {==}

def block.eq(b: Fl.Block, +f: Nt.Fn, +w: Fl.Way, +n: Nat, +c: Fl.Code, +h: {Sl.Block.same(b, f, w, n, c) == True{} : Bool}) -> {b == Fl.Block{f, w, n, c} : Fl.Block}:
  match b:
    case Fl.Block{+g, +v, +m, +d}:
      %Equal.sym(Nt.Fn, f, g, Fi.fn.eq(f, g, K.and.l(Nt.Fn.is_eq(f, g), Fl.Way.is_eq(v, w) && (Nat.is_eq(m, n) && Sl.Code.same(d, c)), h))) : {Fl.Block{g, v, m, d} == Fl.Block{_, w, n, c} : Fl.Block}
      %way.eq(v, w, K.and.l(Fl.Way.is_eq(v, w), Nat.is_eq(m, n) && Sl.Code.same(d, c), K.and.r(Nt.Fn.is_eq(f, g), Fl.Way.is_eq(v, w) && (Nat.is_eq(m, n) && Sl.Code.same(d, c)), h))) : {Fl.Block{g, v, m, d} == Fl.Block{g, _, n, c} : Fl.Block}
      %Sm.nat(m, n, K.and.l(Nat.is_eq(m, n), Sl.Code.same(d, c), K.and.r(Fl.Way.is_eq(v, w), Nat.is_eq(m, n) && Sl.Code.same(d, c), K.and.r(Nt.Fn.is_eq(f, g), Fl.Way.is_eq(v, w) && (Nat.is_eq(m, n) && Sl.Code.same(d, c)), h)))) : {Fl.Block{g, v, m, d} == Fl.Block{g, v, _, c} : Fl.Block}
      %Sm.code(d, c, K.and.r(Nat.is_eq(m, n), Sl.Code.same(d, c), K.and.r(Fl.Way.is_eq(v, w), Nat.is_eq(m, n) && Sl.Code.same(d, c), K.and.r(Nt.Fn.is_eq(f, g), Fl.Way.is_eq(v, w) && (Nat.is_eq(m, n) && Sl.Code.same(d, c)), h)))) : {Fl.Block{g, v, m, d} == Fl.Block{g, v, m, _} : Fl.Block}
      {==}

def has.eq(b: Maybe<&2, Fl.Block>, +f: Nt.Fn, +w: Fl.Way, +n: Nat, +c: Fl.Code, +h: {Sl.Block.has(b, f, w, n, c) == True{} : Bool}) -> {b == Some{Fl.Block{f, w, n, c}} : Maybe<&2, Fl.Block>}:
  match b:
    case None{}:
      K.ff({None{} == Some{Fl.Block{f, w, n, c}} : Maybe<&2, Fl.Block>}, h)
    case Some{+b0}:
      Equal.cong(Fl.Block, Maybe<&2, Fl.Block>, x => Some{x}, b0, Fl.Block{f, w, n, c}, block.eq(b0, f, w, n, c, h))

# the block that starts an array function
def Start(t: Sl.Walk, +h: Nt.Home) -> Fl.Block:
  match t:
    case Sl.Walk.size{}:
      Fl.Block{Nt.Home.fn(h, 0n), Fl.Way.run{}, 2n, Sl.Code.size(Nt.Home.fn(h, 0n), Nt.Home.fn(h, 1n))}
    case Sl.Walk.get{}:
      Fl.Block{Nt.Home.fn(h, 1n), Fl.Way.run{}, 5n, Sl.Code.get(Nt.Home.fn(h, 1n), Nt.Home.fn(h, 3n), Nt.Home.fn(h, 4n))}
    case Sl.Walk.set{}:
      Fl.Block{Nt.Home.fn(h, 1n), Fl.Way.run{}, 6n, Sl.Code.set(Nt.Home.fn(h, 1n), Nt.Home.fn(h, 3n), Nt.Home.fn(h, 4n))}
    case Sl.Walk.new{}:
      Fl.Block{Nt.Home.fn(h, 1n), Fl.Way.run{}, 3n, Sl.Code.new(Nt.Home.fn(h, 1n), Nt.Home.fn(h, 3n))}
    case Sl.Walk.none{}:
      Fl.Block{Nt.Home.fn(h, 1n), Fl.Way.run{}, 0n, Fl.Code.stuck{}}

def At(bs: List<&2, Fl.Block>, u: Nat, b: Fl.Block) -> Data:
  {List.get(&2, Fl.Block, bs, u) == Some{b} : Maybe<&2, Fl.Block>}

# the blocks of an array function
def Has(t: Sl.Walk, +h: Nt.Home, +bs: List<&2, Fl.Block>) -> Data:
  match t:
    case Sl.Walk.size{}:
      K.P2(At(bs, 0n, Fl.Block{Nt.Home.fn(h, 0n), Fl.Way.run{}, 2n, Sl.Code.size(Nt.Home.fn(h, 0n), Nt.Home.fn(h, 1n))}), At(bs, 1n, Fl.Block{Nt.Home.fn(h, 1n), Fl.Way.frame{}, 3n, Sl.Code.sized(Nt.Home.fn(h, 2n))}))
    case Sl.Walk.get{}:
      K.P2(At(bs, 1n, Fl.Block{Nt.Home.fn(h, 1n), Fl.Way.run{}, 5n, Sl.Code.get(Nt.Home.fn(h, 1n), Nt.Home.fn(h, 3n), Nt.Home.fn(h, 4n))}), K.P2(At(bs, 3n, Fl.Block{Nt.Home.fn(h, 3n), Fl.Way.frame{}, 3n, Sl.Code.back(True{})}), At(bs, 4n, Fl.Block{Nt.Home.fn(h, 4n), Fl.Way.frame{}, 3n, Sl.Code.back(False{})})))
    case Sl.Walk.set{}:
      K.P2(At(bs, 1n, Fl.Block{Nt.Home.fn(h, 1n), Fl.Way.run{}, 6n, Sl.Code.set(Nt.Home.fn(h, 1n), Nt.Home.fn(h, 3n), Nt.Home.fn(h, 4n))}), K.P2(At(bs, 3n, Fl.Block{Nt.Home.fn(h, 3n), Fl.Way.frame{}, 3n, Sl.Code.back(True{})}), At(bs, 4n, Fl.Block{Nt.Home.fn(h, 4n), Fl.Way.frame{}, 3n, Sl.Code.back(False{})})))
    case Sl.Walk.new{}:
      K.P2(At(bs, 1n, Fl.Block{Nt.Home.fn(h, 1n), Fl.Way.run{}, 3n, Sl.Code.new(Nt.Home.fn(h, 1n), Nt.Home.fn(h, 3n))}), K.P2(At(bs, 3n, Fl.Block{Nt.Home.fn(h, 3n), Fl.Way.frame{}, 4n, Fl.Code.push{Nt.Home.fn(h, 5n), [Sl.Loc(0n)], Fl.Code.jump{Nt.Home.fn(h, 1n), [Sl.Loc(3n), Sl.Loc(2n), Sl.Loc(1n)]}}}), At(bs, 5n, Fl.Block{Nt.Home.fn(h, 5n), Fl.Way.frame{}, 2n, Fl.Code.op{Fl.Op.ctor{Sl.Name.node(), [Sl.Loc(1n), Sl.Loc(0n)]}, Fl.Code.ret{Sl.Loc(2n)}}})))
    case Sl.Walk.none{}:
      Empty

def has(t: Sl.Walk, +h: Nt.Home, +bs: List<&2, Fl.Block>, +e: {Sl.Walk.is(t, h, bs) == True{} : Bool}) -> Has(t, h, bs):
  match t:
    case Sl.Walk.size{}:
      (has.eq(List.get(&2, Fl.Block, bs, 0n), Nt.Home.fn(h, 0n), Fl.Way.run{}, 2n, Sl.Code.size(Nt.Home.fn(h, 0n), Nt.Home.fn(h, 1n)), K.and.l(Sl.Blocks.has(bs, 0n, Nt.Home.fn(h, 0n), Fl.Way.run{}, 2n, Sl.Code.size(Nt.Home.fn(h, 0n), Nt.Home.fn(h, 1n))), Sl.Blocks.has(bs, 1n, Nt.Home.fn(h, 1n), Fl.Way.frame{}, 3n, Sl.Code.sized(Nt.Home.fn(h, 2n))), e)), has.eq(List.get(&2, Fl.Block, bs, 1n), Nt.Home.fn(h, 1n), Fl.Way.frame{}, 3n, Sl.Code.sized(Nt.Home.fn(h, 2n)), K.and.r(Sl.Blocks.has(bs, 0n, Nt.Home.fn(h, 0n), Fl.Way.run{}, 2n, Sl.Code.size(Nt.Home.fn(h, 0n), Nt.Home.fn(h, 1n))), Sl.Blocks.has(bs, 1n, Nt.Home.fn(h, 1n), Fl.Way.frame{}, 3n, Sl.Code.sized(Nt.Home.fn(h, 2n))), e)))
    case Sl.Walk.get{}:
      (has.eq(List.get(&2, Fl.Block, bs, 1n), Nt.Home.fn(h, 1n), Fl.Way.run{}, 5n, Sl.Code.get(Nt.Home.fn(h, 1n), Nt.Home.fn(h, 3n), Nt.Home.fn(h, 4n)), K.and.l(Sl.Blocks.has(bs, 1n, Nt.Home.fn(h, 1n), Fl.Way.run{}, 5n, Sl.Code.get(Nt.Home.fn(h, 1n), Nt.Home.fn(h, 3n), Nt.Home.fn(h, 4n))), Bool.and(Sl.Blocks.has(bs, 3n, Nt.Home.fn(h, 3n), Fl.Way.frame{}, 3n, Sl.Code.back(True{})), Sl.Blocks.has(bs, 4n, Nt.Home.fn(h, 4n), Fl.Way.frame{}, 3n, Sl.Code.back(False{}))), e)), (has.eq(List.get(&2, Fl.Block, bs, 3n), Nt.Home.fn(h, 3n), Fl.Way.frame{}, 3n, Sl.Code.back(True{}), K.and.l(Sl.Blocks.has(bs, 3n, Nt.Home.fn(h, 3n), Fl.Way.frame{}, 3n, Sl.Code.back(True{})), Sl.Blocks.has(bs, 4n, Nt.Home.fn(h, 4n), Fl.Way.frame{}, 3n, Sl.Code.back(False{})), K.and.r(Sl.Blocks.has(bs, 1n, Nt.Home.fn(h, 1n), Fl.Way.run{}, 5n, Sl.Code.get(Nt.Home.fn(h, 1n), Nt.Home.fn(h, 3n), Nt.Home.fn(h, 4n))), Bool.and(Sl.Blocks.has(bs, 3n, Nt.Home.fn(h, 3n), Fl.Way.frame{}, 3n, Sl.Code.back(True{})), Sl.Blocks.has(bs, 4n, Nt.Home.fn(h, 4n), Fl.Way.frame{}, 3n, Sl.Code.back(False{}))), e))), has.eq(List.get(&2, Fl.Block, bs, 4n), Nt.Home.fn(h, 4n), Fl.Way.frame{}, 3n, Sl.Code.back(False{}), K.and.r(Sl.Blocks.has(bs, 3n, Nt.Home.fn(h, 3n), Fl.Way.frame{}, 3n, Sl.Code.back(True{})), Sl.Blocks.has(bs, 4n, Nt.Home.fn(h, 4n), Fl.Way.frame{}, 3n, Sl.Code.back(False{})), K.and.r(Sl.Blocks.has(bs, 1n, Nt.Home.fn(h, 1n), Fl.Way.run{}, 5n, Sl.Code.get(Nt.Home.fn(h, 1n), Nt.Home.fn(h, 3n), Nt.Home.fn(h, 4n))), Bool.and(Sl.Blocks.has(bs, 3n, Nt.Home.fn(h, 3n), Fl.Way.frame{}, 3n, Sl.Code.back(True{})), Sl.Blocks.has(bs, 4n, Nt.Home.fn(h, 4n), Fl.Way.frame{}, 3n, Sl.Code.back(False{}))), e)))))
    case Sl.Walk.set{}:
      (has.eq(List.get(&2, Fl.Block, bs, 1n), Nt.Home.fn(h, 1n), Fl.Way.run{}, 6n, Sl.Code.set(Nt.Home.fn(h, 1n), Nt.Home.fn(h, 3n), Nt.Home.fn(h, 4n)), K.and.l(Sl.Blocks.has(bs, 1n, Nt.Home.fn(h, 1n), Fl.Way.run{}, 6n, Sl.Code.set(Nt.Home.fn(h, 1n), Nt.Home.fn(h, 3n), Nt.Home.fn(h, 4n))), Bool.and(Sl.Blocks.has(bs, 3n, Nt.Home.fn(h, 3n), Fl.Way.frame{}, 3n, Sl.Code.back(True{})), Sl.Blocks.has(bs, 4n, Nt.Home.fn(h, 4n), Fl.Way.frame{}, 3n, Sl.Code.back(False{}))), e)), (has.eq(List.get(&2, Fl.Block, bs, 3n), Nt.Home.fn(h, 3n), Fl.Way.frame{}, 3n, Sl.Code.back(True{}), K.and.l(Sl.Blocks.has(bs, 3n, Nt.Home.fn(h, 3n), Fl.Way.frame{}, 3n, Sl.Code.back(True{})), Sl.Blocks.has(bs, 4n, Nt.Home.fn(h, 4n), Fl.Way.frame{}, 3n, Sl.Code.back(False{})), K.and.r(Sl.Blocks.has(bs, 1n, Nt.Home.fn(h, 1n), Fl.Way.run{}, 6n, Sl.Code.set(Nt.Home.fn(h, 1n), Nt.Home.fn(h, 3n), Nt.Home.fn(h, 4n))), Bool.and(Sl.Blocks.has(bs, 3n, Nt.Home.fn(h, 3n), Fl.Way.frame{}, 3n, Sl.Code.back(True{})), Sl.Blocks.has(bs, 4n, Nt.Home.fn(h, 4n), Fl.Way.frame{}, 3n, Sl.Code.back(False{}))), e))), has.eq(List.get(&2, Fl.Block, bs, 4n), Nt.Home.fn(h, 4n), Fl.Way.frame{}, 3n, Sl.Code.back(False{}), K.and.r(Sl.Blocks.has(bs, 3n, Nt.Home.fn(h, 3n), Fl.Way.frame{}, 3n, Sl.Code.back(True{})), Sl.Blocks.has(bs, 4n, Nt.Home.fn(h, 4n), Fl.Way.frame{}, 3n, Sl.Code.back(False{})), K.and.r(Sl.Blocks.has(bs, 1n, Nt.Home.fn(h, 1n), Fl.Way.run{}, 6n, Sl.Code.set(Nt.Home.fn(h, 1n), Nt.Home.fn(h, 3n), Nt.Home.fn(h, 4n))), Bool.and(Sl.Blocks.has(bs, 3n, Nt.Home.fn(h, 3n), Fl.Way.frame{}, 3n, Sl.Code.back(True{})), Sl.Blocks.has(bs, 4n, Nt.Home.fn(h, 4n), Fl.Way.frame{}, 3n, Sl.Code.back(False{}))), e)))))
    case Sl.Walk.new{}:
      (has.eq(List.get(&2, Fl.Block, bs, 1n), Nt.Home.fn(h, 1n), Fl.Way.run{}, 3n, Sl.Code.new(Nt.Home.fn(h, 1n), Nt.Home.fn(h, 3n)), K.and.l(Sl.Blocks.has(bs, 1n, Nt.Home.fn(h, 1n), Fl.Way.run{}, 3n, Sl.Code.new(Nt.Home.fn(h, 1n), Nt.Home.fn(h, 3n))), Bool.and(Sl.Blocks.has(bs, 3n, Nt.Home.fn(h, 3n), Fl.Way.frame{}, 4n, Fl.Code.push{Nt.Home.fn(h, 5n), [Sl.Loc(0n)], Fl.Code.jump{Nt.Home.fn(h, 1n), [Sl.Loc(3n), Sl.Loc(2n), Sl.Loc(1n)]}}), Sl.Blocks.has(bs, 5n, Nt.Home.fn(h, 5n), Fl.Way.frame{}, 2n, Fl.Code.op{Fl.Op.ctor{Sl.Name.node(), [Sl.Loc(1n), Sl.Loc(0n)]}, Fl.Code.ret{Sl.Loc(2n)}})), e)), (has.eq(List.get(&2, Fl.Block, bs, 3n), Nt.Home.fn(h, 3n), Fl.Way.frame{}, 4n, Fl.Code.push{Nt.Home.fn(h, 5n), [Sl.Loc(0n)], Fl.Code.jump{Nt.Home.fn(h, 1n), [Sl.Loc(3n), Sl.Loc(2n), Sl.Loc(1n)]}}, K.and.l(Sl.Blocks.has(bs, 3n, Nt.Home.fn(h, 3n), Fl.Way.frame{}, 4n, Fl.Code.push{Nt.Home.fn(h, 5n), [Sl.Loc(0n)], Fl.Code.jump{Nt.Home.fn(h, 1n), [Sl.Loc(3n), Sl.Loc(2n), Sl.Loc(1n)]}}), Sl.Blocks.has(bs, 5n, Nt.Home.fn(h, 5n), Fl.Way.frame{}, 2n, Fl.Code.op{Fl.Op.ctor{Sl.Name.node(), [Sl.Loc(1n), Sl.Loc(0n)]}, Fl.Code.ret{Sl.Loc(2n)}}), K.and.r(Sl.Blocks.has(bs, 1n, Nt.Home.fn(h, 1n), Fl.Way.run{}, 3n, Sl.Code.new(Nt.Home.fn(h, 1n), Nt.Home.fn(h, 3n))), Bool.and(Sl.Blocks.has(bs, 3n, Nt.Home.fn(h, 3n), Fl.Way.frame{}, 4n, Fl.Code.push{Nt.Home.fn(h, 5n), [Sl.Loc(0n)], Fl.Code.jump{Nt.Home.fn(h, 1n), [Sl.Loc(3n), Sl.Loc(2n), Sl.Loc(1n)]}}), Sl.Blocks.has(bs, 5n, Nt.Home.fn(h, 5n), Fl.Way.frame{}, 2n, Fl.Code.op{Fl.Op.ctor{Sl.Name.node(), [Sl.Loc(1n), Sl.Loc(0n)]}, Fl.Code.ret{Sl.Loc(2n)}})), e))), has.eq(List.get(&2, Fl.Block, bs, 5n), Nt.Home.fn(h, 5n), Fl.Way.frame{}, 2n, Fl.Code.op{Fl.Op.ctor{Sl.Name.node(), [Sl.Loc(1n), Sl.Loc(0n)]}, Fl.Code.ret{Sl.Loc(2n)}}, K.and.r(Sl.Blocks.has(bs, 3n, Nt.Home.fn(h, 3n), Fl.Way.frame{}, 4n, Fl.Code.push{Nt.Home.fn(h, 5n), [Sl.Loc(0n)], Fl.Code.jump{Nt.Home.fn(h, 1n), [Sl.Loc(3n), Sl.Loc(2n), Sl.Loc(1n)]}}), Sl.Blocks.has(bs, 5n, Nt.Home.fn(h, 5n), Fl.Way.frame{}, 2n, Fl.Code.op{Fl.Op.ctor{Sl.Name.node(), [Sl.Loc(1n), Sl.Loc(0n)]}, Fl.Code.ret{Sl.Loc(2n)}}), K.and.r(Sl.Blocks.has(bs, 1n, Nt.Home.fn(h, 1n), Fl.Way.run{}, 3n, Sl.Code.new(Nt.Home.fn(h, 1n), Nt.Home.fn(h, 3n))), Bool.and(Sl.Blocks.has(bs, 3n, Nt.Home.fn(h, 3n), Fl.Way.frame{}, 4n, Fl.Code.push{Nt.Home.fn(h, 5n), [Sl.Loc(0n)], Fl.Code.jump{Nt.Home.fn(h, 1n), [Sl.Loc(3n), Sl.Loc(2n), Sl.Loc(1n)]}}), Sl.Blocks.has(bs, 5n, Nt.Home.fn(h, 5n), Fl.Way.frame{}, 2n, Fl.Code.op{Fl.Op.ctor{Sl.Name.node(), [Sl.Loc(1n), Sl.Loc(0n)]}, Fl.Code.ret{Sl.Loc(2n)}})), e)))))
    case Sl.Walk.none{}:
      K.ff(Empty, e)

def starts(t: Sl.Walk, +h: Nt.Home, +bs: List<&2, Fl.Block>, +e: {Sl.Walk.is(t, h, bs) == True{} : Bool}) -> At(bs, Sl.Walk.at(t), Start(t, h)):
  match t:
    case Sl.Walk.size{}:
      has.eq(List.get(&2, Fl.Block, bs, 0n), Nt.Home.fn(h, 0n), Fl.Way.run{}, 2n, Sl.Code.size(Nt.Home.fn(h, 0n), Nt.Home.fn(h, 1n)), K.and.l(Sl.Blocks.has(bs, 0n, Nt.Home.fn(h, 0n), Fl.Way.run{}, 2n, Sl.Code.size(Nt.Home.fn(h, 0n), Nt.Home.fn(h, 1n))), Sl.Blocks.has(bs, 1n, Nt.Home.fn(h, 1n), Fl.Way.frame{}, 3n, Sl.Code.sized(Nt.Home.fn(h, 2n))), e))
    case Sl.Walk.get{}:
      has.eq(List.get(&2, Fl.Block, bs, 1n), Nt.Home.fn(h, 1n), Fl.Way.run{}, 5n, Sl.Code.get(Nt.Home.fn(h, 1n), Nt.Home.fn(h, 3n), Nt.Home.fn(h, 4n)), K.and.l(Sl.Blocks.has(bs, 1n, Nt.Home.fn(h, 1n), Fl.Way.run{}, 5n, Sl.Code.get(Nt.Home.fn(h, 1n), Nt.Home.fn(h, 3n), Nt.Home.fn(h, 4n))), Bool.and(Sl.Blocks.has(bs, 3n, Nt.Home.fn(h, 3n), Fl.Way.frame{}, 3n, Sl.Code.back(True{})), Sl.Blocks.has(bs, 4n, Nt.Home.fn(h, 4n), Fl.Way.frame{}, 3n, Sl.Code.back(False{}))), e))
    case Sl.Walk.set{}:
      has.eq(List.get(&2, Fl.Block, bs, 1n), Nt.Home.fn(h, 1n), Fl.Way.run{}, 6n, Sl.Code.set(Nt.Home.fn(h, 1n), Nt.Home.fn(h, 3n), Nt.Home.fn(h, 4n)), K.and.l(Sl.Blocks.has(bs, 1n, Nt.Home.fn(h, 1n), Fl.Way.run{}, 6n, Sl.Code.set(Nt.Home.fn(h, 1n), Nt.Home.fn(h, 3n), Nt.Home.fn(h, 4n))), Bool.and(Sl.Blocks.has(bs, 3n, Nt.Home.fn(h, 3n), Fl.Way.frame{}, 3n, Sl.Code.back(True{})), Sl.Blocks.has(bs, 4n, Nt.Home.fn(h, 4n), Fl.Way.frame{}, 3n, Sl.Code.back(False{}))), e))
    case Sl.Walk.new{}:
      has.eq(List.get(&2, Fl.Block, bs, 1n), Nt.Home.fn(h, 1n), Fl.Way.run{}, 3n, Sl.Code.new(Nt.Home.fn(h, 1n), Nt.Home.fn(h, 3n)), K.and.l(Sl.Blocks.has(bs, 1n, Nt.Home.fn(h, 1n), Fl.Way.run{}, 3n, Sl.Code.new(Nt.Home.fn(h, 1n), Nt.Home.fn(h, 3n))), Bool.and(Sl.Blocks.has(bs, 3n, Nt.Home.fn(h, 3n), Fl.Way.frame{}, 4n, Fl.Code.push{Nt.Home.fn(h, 5n), [Sl.Loc(0n)], Fl.Code.jump{Nt.Home.fn(h, 1n), [Sl.Loc(3n), Sl.Loc(2n), Sl.Loc(1n)]}}), Sl.Blocks.has(bs, 5n, Nt.Home.fn(h, 5n), Fl.Way.frame{}, 2n, Fl.Code.op{Fl.Op.ctor{Sl.Name.node(), [Sl.Loc(1n), Sl.Loc(0n)]}, Fl.Code.ret{Sl.Loc(2n)}})), e))
    case Sl.Walk.none{}:
      K.ff(At(bs, 1n, Start(Sl.Walk.none{}, h)), e)

# Functions
# ---------

def Made(+t: Sl.Walk, +h: Nt.Home, +all: List<&2, Fl.Block>, +b: Fl.Block, +f: Nt.Fun) -> Data:
  Either<&2, &2, {f == Sl.Block.fun(b) : Nt.Fun}, K.P2({Sl.Walk.is(t, h, all) == True{} : Bool}, K.P2({b == Start(t, h) : Fl.Block}, {f == Sl.Fun.fast(t, b) : Nt.Fun}))>

def Each(+t: Sl.Walk, +h: Nt.Home, +all: List<&2, Fl.Block>, bs: List<&2, Fl.Block>, fs: List<&2, Nt.Fun>) -> Data:
  match bs fs:
    case Nil{} Nil{}:
      Unit
    case Con{b, r} Con{f, g}:
      K.P2(Made(t, h, all, b, f), Each(t, h, all, r, g))
    case _ _:
      Empty

def each.are(bs: List<&2, Fl.Block>, +t: Sl.Walk, +h: Nt.Home, +all: List<&2, Fl.Block>) -> Each(t, h, all, bs, Sl.Blocks.each(bs)):
  match bs:
    case Nil{}:
      Unit{}
    case Con{+b, +r}:
      (Inl{{==}}, each.are(r, t, h, all))

def set.are(bs: List<&2, Fl.Block>, u: Nat, +t: Sl.Walk, +h: Nt.Home, +all: List<&2, Fl.Block>, +ist: {Sl.Walk.is(t, h, all) == True{} : Bool}, e: At(bs, u, Start(t, h))) -> Each(t, h, all, bs, List.set(&2, Nt.Fun, Sl.Blocks.each(bs), u, Sl.Fun.fast(t, Start(t, h)))):
  match bs u:
    case Nil{} +v:
      K.none.some(Fl.Block, Each(t, h, all, Nil{}, Nil{}), Start(t, h), e)
    case Con{+b, +r} 0n:
      +q = K.some.inj(Fl.Block, b, Start(t, h), e)
      (Inr{(ist, (q, (%Equal.sym(Fl.Block, b, Start(t, h), q) : {Sl.Fun.fast(t, Start(t, h)) == Sl.Fun.fast(t, _) : Nt.Fun}; {==})))}, each.are(r, t, h, all))
    case Con{+b, +r} 1n+v:
      (Inl{{==}}, set.are(r, v, t, h, all, ist, e))

def of.are(b: Bool, +bs: List<&2, Fl.Block>, +t: Sl.Walk, +h: Nt.Home, +e: {Sl.Walk.is(t, h, bs) == b : Bool}) -> Each(t, h, bs, bs, Sl.Funs.of(b, t, bs)):
  match b:
    case True{}:
      +g = starts(t, h, bs, e)
      %Equal.sym(Maybe<&2, Fl.Block>, List.get(&2, Fl.Block, bs, Sl.Walk.at(t)), Some{Start(t, h)}, g) : Each(t, h, bs, bs, Sl.Funs.fast(t, _, Sl.Walk.at(t), Sl.Blocks.each(bs)))
      set.are(bs, Sl.Walk.at(t), t, h, bs, e, g)
    case False{}:
      each.are(bs, t, h, bs)

def both.are(b: Bool, c: Bool, +bs: List<&2, Fl.Block>, +t: Sl.Walk, +h: Nt.Home, +e: {Sl.Walk.is(t, h, bs) == b : Bool}) -> Each(t, h, bs, bs, Sl.Funs.of(b && c, t, bs)):
  match b c:
    case True{} True{}:
      of.are(True{}, bs, t, h, e)
    case True{} False{}:
      each.are(bs, t, h, bs)
    case False{} _:
      each.are(bs, t, h, bs)

# FACT
def funs.are(+bs: List<&2, Fl.Block>) -> Each(Sl.Home.walk(Sl.Blocks.home(bs)), Sl.Blocks.home(bs), bs, bs, Sl.Home.funs(bs)):
  +h = Sl.Blocks.home(bs)
  +t = Sl.Home.walk(h)
  both.are(Sl.Walk.is(t, h, bs), Sl.Blocks.are_called(bs), bs, t, h, {==})
