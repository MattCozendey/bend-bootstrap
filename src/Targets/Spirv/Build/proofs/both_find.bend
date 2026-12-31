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
def add.miss(e: Gb.Early, +c: Fl.Block, +t: Gb.Hoists(), +r: Bls(), +f: Nt.Fn, +q: {Fl.Block.is_at(Gb.Block.hoist(c, t), f) == False{} : Bool}) -> {Fl.Block.find(Gb.Blocks.add(e, c, t, r), f) == Fl.Block.find(r, f) : May()}:
  match e:
    case Gb.Early.none{}:
      {==}
    case Gb.Early.frame{}:
      miss(Fl.Block.is_at(Gb.Block.hoist(c, t), f), Gb.Block.hoist(c, t), Fl.Block.find(r, f), q)
    case Gb.Early.block{}:
      miss(Fl.Block.is_at(Gb.Block.hoist(c, t), f), Gb.Block.hoist(c, t), Fl.Block.find(r, f), q)

def add.hit(e: Gb.Early, +c: Fl.Block, +t: Gb.Hoists(), +r: Bls(), +f: Nt.Fn, +q: Tr(Fl.Block.is_at(Gb.Block.hoist(c, t), f)), +h: Tr(Has(e))) -> {Fl.Block.find(Gb.Blocks.add(e, c, t, r), f) == Some{Gb.Block.hoist(c, t)} : May()}:
  match e:
    case Gb.Early.none{}:
      K.ff({Fl.Block.find(r, f) == Some{Gb.Block.hoist(c, t)} : May()}, h)
    case Gb.Early.frame{}:
      %Equal.sym(Bool, Fl.Block.is_at(Gb.Block.hoist(c, t), f), True{}, q) : {Fl.Block.find.if(_, Gb.Block.hoist(c, t), u => Fl.Block.find(r, f)) == Some{Gb.Block.hoist(c, t)} : May()}
      {==}
    case Gb.Early.block{}:
      %Equal.sym(Bool, Fl.Block.is_at(Gb.Block.hoist(c, t), f), True{}, q) : {Fl.Block.find.if(_, Gb.Block.hoist(c, t), u => Fl.Block.find(r, f)) == Some{Gb.Block.hoist(c, t)} : May()}
      {==}

def early.if(z: Bool, +c: Fl.Block, +rest: Bls(), +t: Gb.Hoists(), +f: Nt.Fn, +b: Fl.Block, +q: {Fl.Block.is_at(c, f) == z : Bool}, +e: {Fl.Block.find.if(z, c, u => Fl.Block.find(rest, f)) == Some{b} : May()}, +h: Tr(Has(Gb.Block.early(b, t))),
  ih: @e: {Fl.Block.find(rest, f) == Some{b} : May()} -> {Fl.Block.find(Gb.Blocks.early(rest, t), Gb.Fn.early(f)) == Some{Gb.Block.hoist(b, t)} : May()}) -> {Fl.Block.find(Gb.Blocks.add(Gb.Block.early(c, t), c, t, Gb.Blocks.early(rest, t)), Gb.Fn.early(f)) == Some{Gb.Block.hoist(b, t)} : May()}:
  match z:
    case True{}:
      +n = K.some.inj(Fl.Block, c, b, e)
      %n : {Fl.Block.find(Gb.Blocks.add(Gb.Block.early(c, t), c, t, Gb.Blocks.early(rest, t)), Gb.Fn.early(f)) == Some{Gb.Block.hoist(_, t)} : May()}
      add.hit(Gb.Block.early(c, t), c, t, Gb.Blocks.early(rest, t), Gb.Fn.early(f), Equal.trans(Bool, Fl.Block.is_at(Gb.Block.hoist(c, t), Gb.Fn.early(f)), Fl.Block.is_at(c, f), True{}, hoist.early(c, t, f), q), (%Equal.sym(Fl.Block, c, b, n) : Tr(Has(Gb.Block.early(_, t))); h))
    case False{}:
      Equal.trans(May(), Fl.Block.find(Gb.Blocks.add(Gb.Block.early(c, t), c, t, Gb.Blocks.early(rest, t)), Gb.Fn.early(f)), Fl.Block.find(Gb.Blocks.early(rest, t), Gb.Fn.early(f)), Some{Gb.Block.hoist(b, t)},
        add.miss(Gb.Block.early(c, t), c, t, Gb.Blocks.early(rest, t), Gb.Fn.early(f), Equal.trans(Bool, Fl.Block.is_at(Gb.Block.hoist(c, t), Gb.Fn.early(f)), Fl.Block.is_at(c, f), False{}, hoist.early(c, t, f), q)), ih(e))

# the new block of f is there under its new name
def early.find(cs: Bls(), +t: Gb.Hoists(), +f: Nt.Fn, +b: Fl.Block, +e: {Fl.Block.find(cs, f) == Some{b} : May()}, +h: Tr(Has(Gb.Block.early(b, t)))) -> {Fl.Block.find(Gb.Blocks.early(cs, t), Gb.Fn.early(f)) == Some{Gb.Block.hoist(b, t)} : May()}:
  match cs:
    case Nil{}:
      K.none.some(Fl.Block, {Fl.Block.find(Gb.Blocks.early(Nil{}, t), Gb.Fn.early(f)) == Some{Gb.Block.hoist(b, t)} : May()}, b, e)
    case Con{+c, +rest}:
      early.if(Fl.Block.is_at(c, f), c, rest, t, f, b, {==}, e, h, e2 => early.find(rest, t, f, b, e2, h))

# the new blocks of a home have no name of another one
def early.other(cs: Bls(), +t: Gb.Hoists(), +g: Nt.Home, +i: Nat, +h: Nt.Home, +v: Nat, +o: Tr(Fs.Blocks.are_of(cs, g, i)), +r: Tr(Bool.not(Nt.Home.is_eq(g, Nt.Home.rt{}))), +e: {Nt.Home.is_eq(g, h) == False{} : Bool}) -> {Fl.Block.find(Gb.Blocks.early(cs, t), Nt.Home.fn(h, v)) == None{} : May()}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      +f = Nt.Home.fn(h, v)
      +a = Nt.Home.fn(g, i)
      +n = Jb.at.name(c, a, K.and.l(Fl.Block.is_at(c, a), Fs.Blocks.are_of(rest, g, 1n+i), o))
      Equal.trans(May(), Fl.Block.find(Gb.Blocks.add(Gb.Block.early(c, t), c, t, Gb.Blocks.early(rest, t)), f), Fl.Block.find(Gb.Blocks.early(rest, t), f), None{},
        add.miss(Gb.Block.early(c, t), c, t, Gb.Blocks.early(rest, t), f, Equal.trans(Bool, Fl.Block.is_at(Gb.Block.hoist(c, t), f), Nt.Fn.is_eq(Gb.Fn.early(Jb.Name.of(c)), f), False{}, hoist.at(c, t, f),
          (%Equal.sym(Nt.Fn, Jb.Name.of(c), a, n) : {Nt.Fn.is_eq(Gb.Fn.early(_), f) == False{} : Bool}; (%Equal.sym(Nt.Fn, Gb.Fn.early(a), Nt.Home.fn(g, Nat.add(Big(), i)), early.fn(g, i, r)) : {Nt.Fn.is_eq(_, f) == False{} : Bool}; P.home.other(g, h, Nat.add(Big(), i), v, e))))),
        early.other(rest, t, g, 1n+i, h, v, K.and.r(Fl.Block.is_at(c, a), Fs.Blocks.are_of(rest, g, 1n+i), o), r, e))

# All homes
# ---------

def or.no(a: Bool, b: Bool, h: {Bool.or(a, b) == False{} : Bool}) -> K.P2({a == False{} : Bool}, {b == False{} : Bool}):
  match a:
    case True{}:
      K.ft(K.P2({True{} == False{} : Bool}, {b == False{} : Bool}), h)
    case False{}:
      ({==}, h)

# the blocks of a home, and its new ones
def Both(+all: Bls()) -> Bls():
  List.append(&2, Fl.Block, all, Gb.Blocks.early(all, H.Home.hoists(all)))

def or.two(m: May(), n: May(), +a: {m == None{} : May()}, +b: {n == None{} : May()}) -> {P.Find.or(m, n) == None{} : May()}:
  %Equal.sym(May(), m, None{}, a) : {P.Find.or(_, n) == None{} : May()}
  b

# a home that is not h has no block of h, old or new
def both.other(+bs: Bls(), +g: Nt.Home, +h: Nt.Home, +v: Nat, +o: Tr(Fs.Blocks.are_of(bs, g, 0n)), +r: Tr(Bool.not(Nt.Home.is_eq(g, Nt.Home.rt{}))), +e: {Nt.Home.is_eq(g, h) == False{} : Bool}) -> {Fl.Block.find(Both(bs), Nt.Home.fn(h, v)) == None{} : May()}:
  +t = H.Home.hoists(bs)
  +f = Nt.Home.fn(h, v)
  Equal.trans(May(), Fl.Block.find(Both(bs), f), P.Find.or(Fl.Block.find(bs, f), Fl.Block.find(Gb.Blocks.early(bs, t), f)), None{}, P.find.append(bs, Gb.Blocks.early(bs, t), f),
    or.two(Fl.Block.find(bs, f), Fl.Block.find(Gb.Blocks.early(bs, t), f), P.find.other(bs, g, 0n, h, v, e, o), early.other(bs, t, g, 0n, h, v, o, r, e)))

# no home of ps is g
def parts.none(ps: Pts(), +g: Nt.Home, +v: Nat, +e: {Fs.Parts.has(ps, g) == False{} : Bool}, +n: Tr(Fs.Parts.are_named(ps))) -> {Fl.Block.find(Fs.Parts.blocks(H.Parts.hoist(ps)), Nt.Home.fn(g, v)) == None{} : May()}:
  match ps:
    case Nil{}:
      {==}
    case Con{Fs.Part{+k, +bs}, +rest}:
      +f = Nt.Home.fn(g, v)
      +d = or.no(Nt.Home.is_eq(k, g), Fs.Parts.has(rest, g), e)
      Equal.trans(May(), Fl.Block.find(List.append(&2, Fl.Block, Both(bs), Fs.Parts.blocks(H.Parts.hoist(rest))), f), P.Find.or(Fl.Block.find(Both(bs), f), Fl.Block.find(Fs.Parts.blocks(H.Parts.hoist(rest)), f)), None{}, P.find.append(Both(bs), Fs.Parts.blocks(H.Parts.hoist(rest)), f),
        or.two(Fl.Block.find(Both(bs), f), Fl.Block.find(Fs.Parts.blocks(H.Parts.hoist(rest)), f), both.other(bs, k, g, v, Jb.named.of(k, bs, rest, n), Jb.named.rt(k, bs, rest, n), K.p2.fst({Nt.Home.is_eq(k, g) == False{} : Bool}, {Fs.Parts.has(rest, g) == False{} : Bool}, d)),
          parts.none(rest, g, v, K.p2.snd({Nt.Home.is_eq(k, g) == False{} : Bool}, {Fs.Parts.has(rest, g) == False{} : Bool}, d), Jb.named.rest(k, bs, rest, n))))

# what the other program has for a name of the home h
def among.find(ps: Pts(), +h: Nt.Home, +all: Bls(), +u: Nat, i: J.Among(ps, h, all), +n: Tr(Fs.Parts.are_named(ps))) -> {Fl.Block.find(Fs.Parts.blocks(H.Parts.hoist(ps)), Nt.Home.fn(h, u)) == Fl.Block.find(Both(all), Nt.Home.fn(h, u)) : May()}:
  match ps:
    case Nil{}:
      Empty.absurd({Fl.Block.find(Fs.Parts.blocks(H.Parts.hoist(Nil{})), Nt.Home.fn(h, u)) == Fl.Block.find(Both(all), Nt.Home.fn(h, u)) : May()}, i)
    case Con{Fs.Part{+g, +bs}, +rest}:
      match i:
        case Inl{x}:
          (e, q) = x
          %q : {Fl.Block.find(List.append(&2, Fl.Block, Both(bs), Fs.Parts.blocks(H.Parts.hoist(rest))), Nt.Home.fn(h, u)) == Fl.Block.find(Both(_), Nt.Home.fn(h, u)) : May()}
          %e : {Fl.Block.find(List.append(&2, Fl.Block, Both(bs), Fs.Parts.blocks(H.Parts.hoist(rest))), Nt.Home.fn(_, u)) == Fl.Block.find(Both(bs), Nt.Home.fn(_, u)) : May()}
          P.find.first(Both(bs), Fs.Parts.blocks(H.Parts.hoist(rest)), Nt.Home.fn(g, u), parts.none(rest, g, u, Jb.named.new(g, bs, rest, n), Jb.named.rest(g, bs, rest, n)))
        case Inr{+j}:
          Equal.trans(May(), Fl.Block.find(List.append(&2, Fl.Block, Both(bs), Fs.Parts.blocks(H.Parts.hoist(rest))), Nt.Home.fn(h, u)), Fl.Block.find(Fs.Parts.blocks(H.Parts.hoist(rest)), Nt.Home.fn(h, u)), Fl.Block.find(Both(all), Nt.Home.fn(h, u)),
            P.find.skip(Both(bs), Fs.Parts.blocks(H.Parts.hoist(rest)), Nt.Home.fn(h, u), both.other(bs, g, h, u, Jb.named.of(g, bs, rest, n), Jb.named.rt(g, bs, rest, n), Jb.other.go(Nt.Home.is_eq(g, h), g, h, rest, {==}, Jb.named.new(g, bs, rest, n), Jb.among.has(rest, h, all, j)))),
            among.find(rest, h, all, u, j, Jb.named.rest(g, bs, rest, n)))

# where p has a block that is in a home
def Homed(+ps: Pts(), +f: Nt.Fn, +x: Fl.Block) -> Data:
  Sigma<&2, &2, Nt.Home, +h => Sigma<&2, &2, Bls(), +all => K.P2(J.Among(ps, h, all), {Fl.Block.find(all, f) == Some{x} : May()})>>

def homed.up(+g: Nt.Home, +bs: Bls(), +ps: Pts(), +f: Nt.Fn, +x: Fl.Block, r: Homed(ps, f, x)) -> Homed(Con{Fs.Part{g, bs}, ps}, f, x):
  (+k, r1) = r
  (+all, r2) = r1
  (i, q) = r2
  (k, (all, (Inr{i}, q)))

def homed.or(m: May(), +g: Nt.Home, +bs: Bls(), +ps: Pts(), +f: Nt.Fn, +x: Fl.Block, +e: {Fl.Block.find(bs, f) == m : May()}, h: {P.Find.or(m, Fl.Block.find(Fs.Parts.blocks(ps), f)) == Some{x} : May()}, ih: @h: {Fl.Block.find(Fs.Parts.blocks(ps), f) == Some{x} : May()} -> Homed(ps, f, x)) -> Homed(Con{Fs.Part{g, bs}, ps}, f, x):
  match m:
    case Some{+b}:
      (g, (bs, (Inl{({==}, {==})}, Equal.trans(May(), Fl.Block.find(bs, f), Some{b}, Some{x}, e, h))))
    case None{}:
      homed.up(g, bs, ps, f, x, ih(h))

def homed(ps: Pts(), +f: Nt.Fn, +x: Fl.Block, +e: {Fl.Block.find(Fs.Parts.blocks(ps), f) == Some{x} : May()}) -> Homed(ps, f, x):
  match ps:
    case Nil{}:
      K.none.some(Fl.Block, Homed(Nil{}, f, x), x, e)
    case Con{Fs.Part{+g, +bs}, +rest}:
      homed.or(Fl.Block.find(bs, f), g, bs, rest, f, x, {==}, Equal.trans(May(), P.Find.or(Fl.Block.find(bs, f), Fl.Block.find(Fs.Parts.blocks(rest), f)), Fl.Block.find(List.append(&2, Fl.Block, bs, Fs.Parts.blocks(rest)), f), Some{x},
        Equal.sym(May(), Fl.Block.find(List.append(&2, Fl.Block, bs, Fs.Parts.blocks(rest)), f), P.Find.or(Fl.Block.find(bs, f), Fl.Block.find(Fs.Parts.blocks(rest), f)), P.find.append(bs, Fs.Parts.blocks(rest), f)), e), h => homed(rest, f, x, h))
