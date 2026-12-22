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
import ../../Flat/proofs/plain.bend as Pl
import ../impl.bend as Dr
import ./rel.bend as R
import ./val_kit.bend as K
import ./name_eq.bend as E
import ./code_kit.bend as Ki
import ./prog_find.bend as P

# Numbers
# -------

def eq.less(v: Nat, u: Nat, h: Ki.Le(1n+v, u)) -> {Nat.is_eq(v, u) == False{} : Bool}:
  match v u:
    case 0n 0n:
      K.ff({True{} == False{} : Bool}, h)
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      {==}
    case 1n+(+p) 1n+(+q):
      eq.less(p, q, h)

def and.false(a: Bool, b: Bool, h: {b == False{} : Bool}) -> {Bool.and(a, b) == False{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      {==}

# two functions of a home with other numbers
def home.other(h: Nt.Home, +v: Nat, +u: Nat, e: {Nat.is_eq(v, u) == False{} : Bool}) -> {Nt.Fn.is_eq(Nt.Home.fn(h, v), Nt.Home.fn(h, u)) == False{} : Bool}:
  match h:
    case Nt.Home.def{+s, +k}:
      and.false(Bool.and(Nt.Side.is_eq(s, s), Sd.Name.is_eq(k, k)), Nat.is_eq(v, u), e)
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
      R.P2(R.True(Fl.Block.is_at(b, Nt.Home.fn(h, v))), Down(rest, h, v))
    case Nil{} 1n+_:
      Empty
    case Con{_, _} 0n:
      Empty

# no block has the number m, or a larger one
def down.none(bs: List<&2, Fl.Block>, +h: Nt.Home, m: Nat, +u: Nat, d: Down(bs, h, m), +l: Ki.Le(m, u)) -> {Fl.Block.find(bs, Nt.Home.fn(h, u)) == None{} : Maybe<&2, Fl.Block>}:
  match bs m:
    case Nil{} 0n:
      {==}
    case Con{+b, +rest} 1n+(+v):
      (a, c) = d
      P.none.if(Fl.Block.is_at(b, Nt.Home.fn(h, u)), b, Fl.Block.find(rest, Nt.Home.fn(h, u)),
        Equal.trans(Bool, Fl.Block.is_at(b, Nt.Home.fn(h, u)), Nt.Fn.is_eq(Nt.Home.fn(h, v), Nt.Home.fn(h, u)), False{}, P.at.name(b, Nt.Home.fn(h, v), Nt.Home.fn(h, u), a), home.other(h, v, u, eq.less(v, u, l))),
        down.none(rest, h, v, u, c, Ki.le.trans(v, 1n+v, u, Ki.le.up(v, v, Ki.le.refl(v)), l)))
    case Nil{} 1n+_:
      Empty.absurd({None{} == None{} : Maybe<&2, Fl.Block>}, d)
    case Con{+b, +rest} 0n:
      Empty.absurd({Fl.Block.find(Con{b, rest}, Nt.Home.fn(h, u)) == None{} : Maybe<&2, Fl.Block>}, d)

# Turned lists
# ------------

# a block has one name
def same.name(b: Fl.Block, +f: Nt.Fn, +g: Nt.Fn, h: R.True(Fl.Block.is_at(b, f)), k: R.True(Fl.Block.is_at(b, g))) -> {f == g : Nt.Fn}:
  match b:
    case Fl.Block{+j, _, _, _}:
      Equal.trans(Nt.Fn, f, j, g, Equal.sym(Nt.Fn, j, f, E.fn.eq(j, f, h)), E.fn.eq(j, g, k))

# the turned list has the names of its places
def rev.names(bs: List<&2, Fl.Block>, +r: List<&2, Fl.Block>, +h: Nt.Home, m: Nat, d: Down(bs, h, m), g: R.True(Fs.Blocks.are_of(r, h, m))) -> R.True(Fs.Blocks.are_of(Fa.Blocks.rev(bs, r), h, 0n)):
  match bs m:
    case Nil{} 0n:
      g
    case Con{+b, +rest} 1n+(+v):
      (a, c) = d
      rev.names(rest, Con{b, r}, h, v, c, K.and.i(Fl.Block.is_at(b, Nt.Home.fn(h, v)), Fs.Blocks.are_of(r, h, 1n+v), a, g))
    case Nil{} 1n+(+v):
      Empty.absurd(R.True(Fs.Blocks.are_of(Fa.Blocks.rev(Nil{}, r), h, 0n)), d)
    case Con{+b, +rest} 0n:
      Empty.absurd(R.True(Fs.Blocks.are_of(Fa.Blocks.rev(Con{b, rest}, r), h, 0n)), d)

# the block b has the name fn(h, v), and perhaps (hit) the name f
def swap(hit: Bool, +b: Fl.Block, +rest: List<&2, Fl.Block>, -r: Maybe<&2, Fl.Block>, +h: Nt.Home, +v: Nat, +f: Nt.Fn, e: {Fl.Block.is_at(b, f) == hit : Bool}, a: R.True(Fl.Block.is_at(b, Nt.Home.fn(h, v))), c: Down(rest, h, v)) ->
  {P.Find.or(Fl.Block.find(rest, f), Fl.Block.find.if(hit, b, u => r)) == P.Find.or(Fl.Block.find.if(hit, b, u => Fl.Block.find(rest, f)), r) : Maybe<&2, Fl.Block>}:
  match hit:
    case True{}:
      %same.name(b, Nt.Home.fn(h, v), f, a, e) : {P.Find.or(Fl.Block.find(rest, _), Some{b}) == Some{b} : Maybe<&2, Fl.Block>}
      %Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(rest, Nt.Home.fn(h, v)), None{}, down.none(rest, h, v, v, c, Ki.le.refl(v))) : {P.Find.or(_, Some{b}) == Some{b} : Maybe<&2, Fl.Block>}
      {==}
    case False{}:
      {==}

def find.con(+b: Fl.Block, +rest: List<&2, Fl.Block>, +r: List<&2, Fl.Block>, +h: Nt.Home, +v: Nat, +f: Nt.Fn, d: R.P2(R.True(Fl.Block.is_at(b, Nt.Home.fn(h, v))), Down(rest, h, v)),
  k: Down(rest, h, v) -> {Fl.Block.find(Fa.Blocks.rev(rest, Con{b, r}), f) == P.Find.or(Fl.Block.find(rest, f), Fl.Block.find(Con{b, r}, f)) : Maybe<&2, Fl.Block>}) ->
  {Fl.Block.find(Fa.Blocks.rev(rest, Con{b, r}), f) == P.Find.or(Fl.Block.find(Con{b, rest}, f), Fl.Block.find(r, f)) : Maybe<&2, Fl.Block>}:
  Ki.p2.use(R.True(Fl.Block.is_at(b, Nt.Home.fn(h, v))), Down(rest, h, v), {Fl.Block.find(Fa.Blocks.rev(rest, Con{b, r}), f) == P.Find.or(Fl.Block.find(Con{b, rest}, f), Fl.Block.find(r, f)) : Maybe<&2, Fl.Block>}, d,
    a => c => Equal.trans(Maybe<&2, Fl.Block>, Fl.Block.find(Fa.Blocks.rev(rest, Con{b, r}), f), P.Find.or(Fl.Block.find(rest, f), Fl.Block.find(Con{b, r}, f)), P.Find.or(Fl.Block.find(Con{b, rest}, f), Fl.Block.find(r, f)),
      k(c), swap(Fl.Block.is_at(b, f), b, rest, Fl.Block.find(r, f), h, v, f, {==}, a, c)))

# the turned list has the same block for each name
def rev.find(bs: List<&2, Fl.Block>, +r: List<&2, Fl.Block>, +h: Nt.Home, m: Nat, +f: Nt.Fn, +d: Down(bs, h, m)) -> {Fl.Block.find(Fa.Blocks.rev(bs, r), f) == P.Find.or(Fl.Block.find(bs, f), Fl.Block.find(r, f)) : Maybe<&2, Fl.Block>}:
  match bs m:
    case Nil{} 0n:
      {==}
    case Con{+b, +rest} 1n+(+v):
      find.con(b, rest, r, h, v, f, d, c => rev.find(rest, Con{b, r}, h, v, f, c))
    case Nil{} 1n+(+v):
      Empty.absurd({Fl.Block.find(r, f) == Fl.Block.find(r, f) : Maybe<&2, Fl.Block>}, d)
    case Con{+b, +rest} 0n:
      Empty.absurd({Fl.Block.find(Fa.Blocks.rev(Con{b, rest}, r), f) == P.Find.or(Fl.Block.find(Con{b, rest}, f), Fl.Block.find(r, f)) : Maybe<&2, Fl.Block>}, d)

def rev.same(+bs: List<&2, Fl.Block>, +h: Nt.Home, +m: Nat, +f: Nt.Fn, d: Down(bs, h, m)) -> {Fl.Block.find(Fa.Blocks.rev(bs, Nil{}), f) == Fl.Block.find(bs, f) : Maybe<&2, Fl.Block>}:
  Equal.trans(Maybe<&2, Fl.Block>, Fl.Block.find(Fa.Blocks.rev(bs, Nil{}), f), P.Find.or(Fl.Block.find(bs, f), None{}), Fl.Block.find(bs, f), rev.find(bs, Nil{}, h, m, f, d), P.or.none(Fl.Block.find(bs, f)))
