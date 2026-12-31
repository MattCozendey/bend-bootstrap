# frames in time: the block of a name, in both programs
# =====================================================
#
# The other program has each block of p under its name, and for a block with a new one also this one, under the name Fn.early.

import Base
import ../../../../Shared/bittree.bend as Bt
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/shared.bend as Sd
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/same.bend as Same
import ../../../../Compiler/Drive/proofs/prog_find.bend as P
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/join_blocks.bend as Jb
import ../../../../Compiler/Select/proofs/join_spec.bend as J
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../group.bend as Gb
import ./hoist_spec.bend as H
import ./hoist_table.bend as Ta
import ./hoist_stay.bend as Sy

def Tr(b: Bool) -> Data:
  {b == True{} : Bool}

def Bls() -> Data:
  List<&2, Fl.Block>

def Pts() -> Data:
  List<&2, Fs.Part>

def May() -> Data:
  Maybe<&2, Fl.Block>

def Hm() -> Data:
  Maybe<&2, Gb.Hoist>

# Places
# ------

# x is the block f of p
def Twin(ps: Pts(), +f: Nt.Fn, +x: Fl.Block) -> Data:
  Either<&2, &2,
    Sigma<&2, &2, Bls(), +all => K.P2(Tr(H.Block.is_framed(x, Nt.Home.rt{}, all)), Tr(H.Fn.is_rt(f)))>,
    Sigma<&2, &2, Nt.Home, +h => Sigma<&2, &2, Bls(), +all => K.P2(J.Among(ps, h, all), K.P2(Tr(H.Block.is_framed(x, h, all)), {Fl.Block.find(all, f) == Some{x} : May()}))>>>

# a: what p has for f; b: what the other one has. When p has a block, the other one has the same
def Twins(+ps: Pts(), +f: Nt.Fn, a: May(), +b: May()) -> Data:
  match a:
    case None{}:
      Unit
    case Some{+x}:
      K.P2({b == Some{x} : May()}, Twin(ps, f, x))

def pair.up(+q: Fs.Part, +ps: Pts(), +f: Nt.Fn, +x: Fl.Block, h: Twin(ps, f, x)) -> Twin(Con{q, ps}, f, x):
  match q h:
    case Fs.Part{_, _} Inl{z}:
      Inl{z}
    case Fs.Part{_, _} Inr{z}:
      (+g, z1) = z
      (+all, z2) = z1
      (i, z3) = z2
      Inr{(g, (all, (Inr{i}, z3)))}

# In a home
# ---------

def framed.if(z: Bool, +c: Fl.Block, +rest: Bls(), +h: Nt.Home, +all: Bls(), +f: Nt.Fn, +x: Fl.Block, +o: Tr(H.Blocks.are_framed(Con{c, rest}, h, all)), e: {Fl.Block.find.if(z, c, u => Fl.Block.find(rest, f)) == Some{x} : May()}, ih: @e: {Fl.Block.find(rest, f) == Some{x} : May()} -> Tr(H.Block.is_framed(x, h, all))) -> Tr(H.Block.is_framed(x, h, all)):
  match z:
    case False{}:
      ih(e)
    case True{}:
      %K.some.inj(Fl.Block, c, x, e) : Tr(H.Block.is_framed(_, h, all))
      K.and.l(H.Block.is_framed(c, h, all), H.Blocks.are_framed(rest, h, all), o)

def find.framed(cs: Bls(), +h: Nt.Home, +all: Bls(), +f: Nt.Fn, +x: Fl.Block, +o: Tr(H.Blocks.are_framed(cs, h, all)), +e: {Fl.Block.find(cs, f) == Some{x} : May()}) -> Tr(H.Block.is_framed(x, h, all)):
  match cs:
    case Nil{}:
      K.none.some(Fl.Block, Tr(H.Block.is_framed(x, h, all)), x, e)
    case Con{+c, +rest}:
      framed.if(Fl.Block.is_at(c, f), c, rest, h, all, f, x, o, e, e2 => find.framed(rest, h, all, f, x, K.and.r(H.Block.is_framed(c, h, all), H.Blocks.are_framed(rest, h, all), o), e2))

# The new names
# -------------

def Big() -> Nat:
  U32.to_nat(1048576)

def lt.ne(a: Nat, b: Nat, h: Tr(Nat.is_le(1n+a, b))) -> {Nat.is_eq(a, b) == False{} : Bool}:
  match a b:
    case 0n 0n:
      K.ff({Nat.is_eq(0n, 0n) == False{} : Bool}, h)
    case 1n+(+p) 0n:
      {==}
    case 0n 1n+(+q):
      {==}
    case 1n+(+p) 1n+(+q):
      lt.ne(p, q, h)

def and.no(a: Bool, h: {False{} == False{} : Bool}) -> {Bool.and(a, False{}) == False{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def fn.ne(h: Nt.Home, +a: Nat, +b: Nat, +e: {Nat.is_eq(a, b) == False{} : Bool}) -> {Nt.Fn.is_eq(Nt.Home.fn(h, a), Nt.Home.fn(h, b)) == False{} : Bool}:
  match h:
    case Nt.Home.rt{}:
      e
    case Nt.Home.def{+s, +k}:
      %Equal.sym(Bool, Nat.is_eq(a, b), False{}, e) : {Bool.and(Bool.and(Nt.Side.is_eq(s, s), Sd.Name.is_eq(k, k)), _) == False{} : Bool}
      and.no(Bool.and(Nt.Side.is_eq(s, s), Sd.Name.is_eq(k, k)), {==})

def early.fn(h: Nt.Home, +u: Nat, r: Tr(Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{})))) -> {Gb.Fn.early(Nt.Home.fn(h, u)) == Nt.Home.fn(h, Nat.add(Big(), u)) : Nt.Fn}:
  match h:
    case Nt.Home.def{+s, +k}:
      {==}
    case Nt.Home.rt{}:
      K.ff({Gb.Fn.early(Nt.Home.fn(Nt.Home.rt{}, u)) == Nt.Home.fn(Nt.Home.rt{}, Nat.add(Big(), u)) : Nt.Fn}, r)

def add.eq(k: Nat, +a: Nat, +b: Nat) -> {Nat.is_eq(Nat.add(k, a), Nat.add(k, b)) == Nat.is_eq(a, b) : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      add.eq(p, a, b)

# two new names are the same when the old ones are
def early.eq(a: Nt.Fn, f: Nt.Fn) -> {Nt.Fn.is_eq(Gb.Fn.early(a), Gb.Fn.early(f)) == Nt.Fn.is_eq(a, f) : Bool}:
  match a f:
    case Nt.Fn.def{+s, +k, +i} Nt.Fn.def{+t, +h, +j}:
      Equal.cong(Bool, Bool, z => Bool.and(Bool.and(Nt.Side.is_eq(s, t), Sd.Name.is_eq(k, h)), z), Nat.is_eq(Nat.add(Big(), i), Nat.add(Big(), j)), Nat.is_eq(i, j), add.eq(Big(), i, j))
    case Nt.Fn.rt{+i} Nt.Fn.rt{+j}:
      {==}
    case Nt.Fn.def{+s, +k, +i} Nt.Fn.rt{+j}:
      {==}
    case Nt.Fn.rt{+i} Nt.Fn.def{+t, +h, +j}:
      {==}

def miss(z: Bool, +c: Fl.Block, +m: May(), +q: {z == False{} : Bool}) -> {Fl.Block.find.if(z, c, u => m) == m : May()}:
  match z:
    case True{}:
      K.ft({Fl.Block.find.if(True{}, c, u => m) == m : May()}, q)
    case False{}:
      {==}

def at.is(+c: Fl.Block, +a: Nt.Fn, +f: Nt.Fn, +n: {Jb.Name.of(c) == a : Nt.Fn}, +e: {Nt.Fn.is_eq(a, f) == False{} : Bool}) -> {Fl.Block.is_at(c, f) == False{} : Bool}:
  Equal.trans(Bool, Fl.Block.is_at(c, f), Nt.Fn.is_eq(Jb.Name.of(c), f), False{}, Jb.is.name(c, f), (%Equal.sym(Nt.Fn, Jb.Name.of(c), a, n) : {Nt.Fn.is_eq(_, f) == False{} : Bool}; e))

# a home has no block with a number past its end
def find.past(cs: Bls(), +h: Nt.Home, +i: Nat, +v: Nat, +o: Tr(Fs.Blocks.are_of(cs, h, i)), +l: Tr(Nat.is_le(Nat.add(List.length(&2, Fl.Block, cs), i), v))) -> {Fl.Block.find(cs, Nt.Home.fn(h, v)) == None{} : May()}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      +n = List.length(&2, Fl.Block, rest)
      +f = Nt.Home.fn(h, v)
      +oc = K.and.l(Fl.Block.is_at(c, Nt.Home.fn(h, i)), Fs.Blocks.are_of(rest, h, 1n+i), o)
      +or = K.and.r(Fl.Block.is_at(c, Nt.Home.fn(h, i)), Fs.Blocks.are_of(rest, h, 1n+i), o)
      +lt = K.le.trans(1n+i, 1n+Nat.add(n, i), v, K.le.right(n, i), l)
      Equal.trans(May(), Fl.Block.find.if(Fl.Block.is_at(c, f), c, u => Fl.Block.find(rest, f)), Fl.Block.find(rest, f), None{},
        miss(Fl.Block.is_at(c, f), c, Fl.Block.find(rest, f), at.is(c, Nt.Home.fn(h, i), f, Jb.at.name(c, Nt.Home.fn(h, i), oc), fn.ne(h, i, v, lt.ne(i, v, lt)))),
        find.past(rest, h, 1n+i, v, or, (%Equal.sym(Nat, Nat.add(n, 1n+i), 1n+Nat.add(n, i), K.add.succ(n, i)) : Tr(Nat.is_le(_, v)); l)))

# The new blocks of a home
# ------------------------

def Has(e: Gb.Early) -> Bool:
  match e:
    case Gb.Early.none{}:
      False{}
    case Gb.Early.frame{}:
      True{}
    case Gb.Early.block{}:
      True{}

def hoist.name(b: Fl.Block, +t: Gb.Hoists()) -> {Jb.Name.of(Gb.Block.hoist(b, t)) == Gb.Fn.early(Jb.Name.of(b)) : Nt.Fn}:
  match b:
    case Fl.Block{_, _, _, _}:
      {==}

def hoist.at(+b: Fl.Block, +t: Gb.Hoists(), +f: Nt.Fn) -> {Fl.Block.is_at(Gb.Block.hoist(b, t), f) == Nt.Fn.is_eq(Gb.Fn.early(Jb.Name.of(b)), f) : Bool}:
  Equal.trans(Bool, Fl.Block.is_at(Gb.Block.hoist(b, t), f), Nt.Fn.is_eq(Jb.Name.of(Gb.Block.hoist(b, t)), f), Nt.Fn.is_eq(Gb.Fn.early(Jb.Name.of(b)), f), Jb.is.name(Gb.Block.hoist(b, t), f), Equal.cong(Nt.Fn, Bool, z => Nt.Fn.is_eq(z, f), Jb.Name.of(Gb.Block.hoist(b, t)), Gb.Fn.early(Jb.Name.of(b)), hoist.name(b, t)))

def hoist.early(+b: Fl.Block, +t: Gb.Hoists(), +f: Nt.Fn) -> {Fl.Block.is_at(Gb.Block.hoist(b, t), Gb.Fn.early(f)) == Fl.Block.is_at(b, f) : Bool}:
  K.trans3(Bool, Fl.Block.is_at(Gb.Block.hoist(b, t), Gb.Fn.early(f)), Nt.Fn.is_eq(Gb.Fn.early(Jb.Name.of(b)), Gb.Fn.early(f)), Nt.Fn.is_eq(Jb.Name.of(b), f), Fl.Block.is_at(b, f), hoist.at(b, t, Gb.Fn.early(f)), early.eq(Jb.Name.of(b), f), Equal.sym(Bool, Fl.Block.is_at(b, f), Nt.Fn.is_eq(Jb.Name.of(b), f), Jb.is.name(b, f)))

# c is not the block of f
