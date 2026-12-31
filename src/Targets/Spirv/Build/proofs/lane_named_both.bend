# The homes of a program for lanes have such names
# ================================================
#
# A home of the ordinary compiler has the numbers of its places, and a new block has that of its old one and 2^20 (../group.bend, Fn.early). A home has fewer blocks than that. So no name comes twice (./lane_named.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/same.bend as Sam
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/find.bend as F
import ../group.bend as Gb
import ./both_find.bend as Bf
import ./lanes_names.bend as On
import ./lane_named.bend as Ld

def Bs() -> Data:
  List<&2, Fl.Block>

def Own(+h: Nt.Home) -> Data:
  F.T(Bool.not(Nt.Home.is_eq(h, Nt.Home.rt{})))

def next(+k: Nat, +i: Nat) -> Gc.Le(1n+Nat.add(k, i), Nat.add(k, 1n+i)):
  %Equal.sym(Nat, Nat.add(k, 1n+i), 1n+Nat.add(k, i), Equal.sym(Nat, 1n+Nat.add(k, i), Nat.add(k, 1n+i), Equal.sym(Nat, Nat.add(k, 1n+i), 1n+Nat.add(k, i), K.add.succ(k, i)))) : Gc.Le(1n+Nat.add(k, i), _)
  K.le.refl(1n+Nat.add(k, i))

def up(+k: Nat, +i: Nat) -> Gc.Le(Nat.add(k, i), Nat.add(k, 1n+i)):
  K.lt.weak(Nat.add(k, i), Nat.add(k, 1n+i), K.le.lt(Nat.add(k, i), Nat.add(k, 1n+i), next(k, i)))

# The new blocks of a home
# ------------------------

# the new block of the one with the number i
def new.at(+c: Fl.Block, +t: Gb.Hoists(), +h: Nt.Home, +i: Nat, +a: F.T(Fl.Block.is_at(c, Nt.Home.fn(h, i))), +r: Own(h)) -> F.T(Fl.Block.is_at(Gb.Block.hoist(c, t), Nt.Home.fn(h, Nat.add(Bf.Big(), i)))):
  %Bf.early.fn(h, i, r) : F.T(Fl.Block.is_at(Gb.Block.hoist(c, t), _))
  Equal.trans(Bool, Fl.Block.is_at(Gb.Block.hoist(c, t), Gb.Fn.early(Nt.Home.fn(h, i))), Fl.Block.is_at(c, Nt.Home.fn(h, i)), True{}, Bf.hoist.early(c, t, Nt.Home.fn(h, i)), a)

def add.ofs(e: Gb.Early, +c: Fl.Block, +t: Gb.Hoists(), +l: Bs(), +h: Nt.Home, +a: F.T(Ld.Of(Gb.Block.hoist(c, t), h)), +b: F.T(Ld.Ofs(l, h))) -> F.T(Ld.Ofs(Gb.Blocks.add(e, c, t, l), h)):
  match e:
    case Gb.Early.none{}:
      b
    case Gb.Early.frame{}:
      K.and.i(Ld.Of(Gb.Block.hoist(c, t), h), Ld.Ofs(l, h), a, b)
    case Gb.Early.block{}:
      K.and.i(Ld.Of(Gb.Block.hoist(c, t), h), Ld.Ofs(l, h), a, b)

def news.ofs(cs: Bs(), +t: Gb.Hoists(), +h: Nt.Home, +i: Nat, +o: F.T(Fs.Blocks.are_of(cs, h, i)), +r: Own(h)) -> F.T(Ld.Ofs(Gb.Blocks.early(cs, t), h)):
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      +one = Fl.Block.is_at(c, Nt.Home.fn(h, i))
      +two = Fs.Blocks.are_of(rest, h, 1n+i)
      add.ofs(Gb.Block.early(c, t), c, t, Gb.Blocks.early(rest, t), h, Ld.of.home(Gb.Block.hoist(c, t), h, Nat.add(Bf.Big(), i), new.at(c, t, h, i, K.and.l(one, two, o), r)), news.ofs(rest, t, h, 1n+i, K.and.r(one, two, o), r))

def add.lacks(e: Gb.Early, +c: Fl.Block, +t: Gb.Hoists(), +l: Bs(), +f: Nt.Fn, +a: F.T(Bool.not(Fl.Block.is_at(Gb.Block.hoist(c, t), f))), +b: F.T(On.Lacks(l, f))) -> F.T(On.Lacks(Gb.Blocks.add(e, c, t, l), f)):
  match e:
    case Gb.Early.none{}:
      b
    case Gb.Early.frame{}:
      K.and.i(Bool.not(Fl.Block.is_at(Gb.Block.hoist(c, t), f)), On.Lacks(l, f), a, b)
    case Gb.Early.block{}:
      K.and.i(Bool.not(Fl.Block.is_at(Gb.Block.hoist(c, t), f)), On.Lacks(l, f), a, b)

# the new ones from the number i on have only names of 2^20 + i and more
def news.lack(cs: Bs(), +t: Gb.Hoists(), +h: Nt.Home, +i: Nat, +v: Nat, +o: F.T(Fs.Blocks.are_of(cs, h, i)), +r: Own(h), +l: Gc.Le(1n+v, Nat.add(Bf.Big(), i))) -> F.T(On.Lacks(Gb.Blocks.early(cs, t), Nt.Home.fn(h, v))):
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      +one = Fl.Block.is_at(c, Nt.Home.fn(h, i))
      +two = Fs.Blocks.are_of(rest, h, 1n+i)
      +j = Nat.add(Bf.Big(), i)
      add.lacks(Gb.Block.early(c, t), c, t, Gb.Blocks.early(rest, t), Nt.Home.fn(h, v), On.named.not(Gb.Block.hoist(c, t), Nt.Home.fn(h, v), Nt.Home.fn(h, j), new.at(c, t, h, i, K.and.l(one, two, o), r), Bf.fn.ne(h, j, v, On.less.not(v, j, l))),
        news.lack(rest, t, h, 1n+i, v, K.and.r(one, two, o), r, K.le.trans(1n+v, j, Nat.add(Bf.Big(), 1n+i), l, up(Bf.Big(), i))))

def add.apart(e: Gb.Early, +c: Fl.Block, +t: Gb.Hoists(), +l: Bs(), +a: F.T(On.Lacks(l, F.Name.of(Gb.Block.hoist(c, t)))), +b: F.T(On.Apart(l))) -> F.T(On.Apart(Gb.Blocks.add(e, c, t, l))):
  match e:
    case Gb.Early.none{}:
      b
    case Gb.Early.frame{}:
      K.and.i(On.Lacks(l, F.Name.of(Gb.Block.hoist(c, t))), On.Apart(l), a, b)
    case Gb.Early.block{}:
      K.and.i(On.Lacks(l, F.Name.of(Gb.Block.hoist(c, t))), On.Apart(l), a, b)

def news.apart(cs: Bs(), +t: Gb.Hoists(), +h: Nt.Home, +i: Nat, +o: F.T(Fs.Blocks.are_of(cs, h, i)), +r: Own(h)) -> F.T(On.Apart(Gb.Blocks.early(cs, t))):
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      +one = Fl.Block.is_at(c, Nt.Home.fn(h, i))
      +two = Fs.Blocks.are_of(rest, h, 1n+i)
      +j = Nat.add(Bf.Big(), i)
      +ro = K.and.r(one, two, o)
      add.apart(Gb.Block.early(c, t), c, t, Gb.Blocks.early(rest, t),
        (%Equal.sym(Nt.Fn, F.Name.of(Gb.Block.hoist(c, t)), Nt.Home.fn(h, j), F.at.name(Gb.Block.hoist(c, t), Nt.Home.fn(h, j), new.at(c, t, h, i, K.and.l(one, two, o), r))) : F.T(On.Lacks(Gb.Blocks.early(rest, t), _)); news.lack(rest, t, h, 1n+i, j, ro, r, next(Bf.Big(), i))),
        news.apart(rest, t, h, 1n+i, ro, r))

# The old ones and the new ones
# -----------------------------

def ofs.on(xs: Bs(), +ys: Bs(), +h: Nt.Home, +a: F.T(Ld.Ofs(xs, h)), +b: F.T(Ld.Ofs(ys, h))) -> F.T(Ld.Ofs(On.On(xs, ys), h)):
  match xs:
    case Nil{}:
      b
    case Con{+x, +rest}:
      K.and.i(Ld.Of(x, h), Ld.Ofs(On.On(rest, ys), h), K.and.l(Ld.Of(x, h), Ld.Ofs(rest, h), a), ofs.on(rest, ys, h, K.and.r(Ld.Of(x, h), Ld.Ofs(rest, h), a), b))

def cross(xs: Bs(), +all: Bs(), +t: Gb.Hoists(), +h: Nt.Home, +i: Nat, +o: F.T(Fs.Blocks.are_of(xs, h, i)), +a: F.T(Fs.Blocks.are_of(all, h, 0n)), +r: Own(h), +l: Gc.Le(Nat.add(i, List.length(&2, Fl.Block, xs)), Bf.Big())) -> F.T(On.Cross(xs, Gb.Blocks.early(all, t))):
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      +one = Fl.Block.is_at(x, Nt.Home.fn(h, i))
      +two = Fs.Blocks.are_of(rest, h, 1n+i)
      +n = List.length(&2, Fl.Block, rest)
      +l2 = {(%K.add.succ(i, n) : Gc.Le(_, Bf.Big()); l) : Gc.Le(Nat.add(1n+i, n), Bf.Big())}
      +li = {(%Equal.sym(Nat, Nat.add(Bf.Big(), 0n), Bf.Big(), K.add.zero(Bf.Big())) : Gc.Le(1n+i, _); K.le.trans(1n+i, Nat.add(1n+i, n), Bf.Big(), K.le.add(1n+i, n), l2)) : Gc.Le(1n+i, Nat.add(Bf.Big(), 0n))}
      K.and.i(On.Lacks(Gb.Blocks.early(all, t), F.Name.of(x)), On.Cross(rest, Gb.Blocks.early(all, t)),
        (%Equal.sym(Nt.Fn, F.Name.of(x), Nt.Home.fn(h, i), F.at.name(x, Nt.Home.fn(h, i), K.and.l(one, two, o))) : F.T(On.Lacks(Gb.Blocks.early(all, t), _)); news.lack(all, t, h, 0n, i, a, r, li)), cross(rest, all, t, h, 1n+i, K.and.r(one, two, o), a, r, l2))

# LEMMA: a home and its new blocks, for any table of them
def held(+all: Bs(), +t: Gb.Hoists(), +h: Nt.Home, +a: F.T(Fs.Blocks.are_of(all, h, 0n)), +r: Own(h), +l: Gc.Le(List.length(&2, Fl.Block, all), Bf.Big())) -> F.T(Ld.Held(On.On(all, Gb.Blocks.early(all, t)), h)):
  +ns = Gb.Blocks.early(all, t)
  K.and.i(Ld.Ofs(On.On(all, ns), h), On.Apart(On.On(all, ns)), ofs.on(all, ns, h, Ld.ofs.home(all, h, 0n, a), news.ofs(all, t, h, 0n, a, r)),
    On.apart.on(all, ns, On.home.apart(all, h, 0n, a), news.apart(all, t, h, 0n, a, r), cross(all, all, t, h, 0n, a, a, r, l)))
