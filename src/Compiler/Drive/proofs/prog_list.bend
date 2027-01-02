# Programs: lists of blocks
# =========================
#
# The optimizer writes the blocks of an object from the last one to the first one, and
# turns the list at the end. Each block has its own number, so the turned list has the same
# block for each name.

import Base
import ../../../Shared/shared.bend as Sd
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Flow/proof.bend as Fp
import ../../Flat/impl.bend as Fa
import ../impl.bend as Dr
import ./rel.bend as R
import ./name_eq.bend as E
import ./code_kit.bend as Ki
import ./prog_find.bend as P
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as K1
import ../../../Shared/proofs/bools.bend as Bo
import ./terms.bend as Te

# Numbers
# -------

def eq.less(v: Nat, u: Nat, h: Ki.Le(1n+v, u)) -> K1.No(Nat.is_eq(v, u)):
  match v u:
    case 0n 0n:
      K1.ff(K1.No(True{}), h)
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      {==}
    case 1n+(+p) 1n+(+q):
      eq.less(p, q, h)

# two functions of a home with other numbers
def home.other(h: Nt.Home, +v: Nat, +u: Nat, e: K1.No(Nat.is_eq(v, u))) -> K1.No(Nt.Fn.is_eq(Nt.Home.fn(h, v), Nt.Home.fn(h, u))):
  match h:
    case Nt.Home.def{+s, +k}:
      Bo.and.fr(Bool.and(Nt.Side.is_eq(s, s), Sd.Name.is_eq(k, k)), Nat.is_eq(v, u), e)
    case Nt.Home.rt{}:
      e

# Blocks from the last one to the first one
# -----------------------------------------

# the blocks bs of the home h have the numbers from m down to 0, without m
def Down(bs: List<&2, Fl.Block>, -h: Nt.Home, m: Nat) -> Data:
  match bs m:
    case Nil{} 0n:
      Unit
    case Con{b, rest} 1n+v:
      K1.P2(K1.Yes(Te.is_at.fn(b, h, v)), Down(rest, h, v))
    case Nil{} 1n+_:
      Empty
    case Con{_, _} 0n:
      Empty

# no block has the number m, or a larger one
def down.none(bs: List<&2, Fl.Block>, +h: Nt.Home, m: Nat, +u: Nat, d: Down(bs, h, m), +l: Ki.Le(m, u)) -> {Te.find.fn(bs, h, u) == None{} : Maybe<&2, Fl.Block>}:
  match bs m:
    case Nil{} 0n:
      {==}
    case Con{+b, +rest} 1n+(+v):
      (a, c) = d
      P.none.if(Te.is_at.fn(b, h, u), b, Te.find.fn(rest, h, u),
        (%home.other(h, v, u, eq.less(v, u, l)) : {Te.is_at.fn(b, h, u) == _ : Bool}; P.at.name(b, Nt.Home.fn(h, v), Nt.Home.fn(h, u), a)),
        down.none(rest, h, v, u, c, K1.trans.succ(v, u, l)))
    case Nil{} 1n+_:
      Empty.absurd({None{} == None{} : Maybe<&2, Fl.Block>}, d)
    case Con{_, _} 0n:
      Empty.absurd({Te.find.fn(bs, h, u) == None{} : Maybe<&2, Fl.Block>}, d)

# Turned lists
# ------------

# a block has one name
def same.name(b: Fl.Block, +f: Nt.Fn, +g: Nt.Fn, h: K1.Yes(Fl.Block.is_at(b, f)), k: K1.Yes(Fl.Block.is_at(b, g))) -> {f == g : Nt.Fn}:
  match b:
    case Fl.Block{+j, _, _, _}:
      %E.fn.eq(j, f, h) : {_ == g : Nt.Fn}
      E.fn.eq(j, g, k)

# the turned list has the names of its places
def rev.names(bs: List<&2, Fl.Block>, +r: List<&2, Fl.Block>, +h: Nt.Home, m: Nat, d: Down(bs, h, m), g: K1.Yes(Fs.Blocks.are_of(r, h, m))) -> K1.Yes(Fs.Blocks.are_of(Fa.Blocks.rev(bs, r), h, 0n)):
  match bs m:
    case Nil{} 0n:
      g
    case Con{+b, +rest} 1n+(+v):
      (a, c) = d
      rev.names(rest, Con{b, r}, h, v, c, K1.and.i(Te.is_at.fn(b, h, v), Fs.Blocks.are_of(r, h, 1n+v), a, g))
    case Nil{} 1n+(_):
      Empty.absurd(K1.Yes(Fs.Blocks.are_of(Fa.Blocks.rev(bs, r), h, 0n)), d)
    case Con{+b, _} 0n:
      Empty.absurd(K1.Yes(Fs.Blocks.are_of(Fa.Blocks.rev(bs, r), h, 0n)), d)

# the turned list has the same block for each name
def rev.find(bs: List<&2, Fl.Block>, +r: List<&2, Fl.Block>, +h: Nt.Home, m: Nat, +f: Nt.Fn, +d: Down(bs, h, m)) -> {Fl.Block.find(Fa.Blocks.rev(bs, r), f) == P.Find.or(Fl.Block.find(bs, f), Fl.Block.find(r, f)) : Maybe<&2, Fl.Block>}:
  match bs m:
    case Nil{} 0n:
      {==}
    case Con{+b, +rest} 1n+(+v):
      -t1 = Fl.Block.find(Fa.Blocks.rev(rest, Con{b, r}), f)
      K1.both(K1.Yes(Te.is_at.fn(b, h, v)), Down(rest, h, v), {t1 == P.Find.or(Fl.Block.find(Con{b, rest}, f), Fl.Block.find(r, f)) : Maybe<&2, Fl.Block>}, d, a => c2 => (%By.bool.of(Fl.Block.is_at(b, f), hit => {P.Find.or(Fl.Block.find(rest, f), Fl.Block.find.if(hit, b, u => Fl.Block.find(r, f))) == P.Find.or(Fl.Block.find.if(hit, b, u => Fl.Block.find(rest, f)), Fl.Block.find(r, f)) : Maybe<&2, Fl.Block>}, e => (%same.name(b, Nt.Home.fn(h, v), f, a, e) : {P.Find.or(Fl.Block.find(rest, _), Some{b}) == Some{b} : Maybe<&2, Fl.Block>}; %Equal.sym(Maybe<&2, Fl.Block>, Te.find.fn(rest, h, v), None{}, down.none(rest, h, v, v, c2, K1.le.refl(v))) : {P.Find.or(_, Some{b}) == Some{b} : Maybe<&2, Fl.Block>}; {==}), e => {==}) : {t1 == _ : Maybe<&2, Fl.Block>}; rev.find(rest, Con{b, r}, h, v, f, c2)))
    case Nil{} 1n+(_):
      Empty.absurd({Fl.Block.find(r, f) == Fl.Block.find(r, f) : Maybe<&2, Fl.Block>}, d)
    case Con{_, _} 0n:
      Empty.absurd({Fl.Block.find(Fa.Blocks.rev(bs, r), f) == P.Find.or(Fl.Block.find(bs, f), Fl.Block.find(r, f)) : Maybe<&2, Fl.Block>}, d)

def rev.same(+bs: List<&2, Fl.Block>, +h: Nt.Home, +m: Nat, +f: Nt.Fn, d: Down(bs, h, m)) -> {Fl.Block.find(Fa.Blocks.rev(bs, Nil{}), f) == Fl.Block.find(bs, f) : Maybe<&2, Fl.Block>}:
  %P.or.none(Fl.Block.find(bs, f)) : {Fl.Block.find(Fa.Blocks.rev(bs, Nil{}), f) == _ : Maybe<&2, Fl.Block>}
  rev.find(bs, Nil{}, h, m, f, d)
