# The halves of a word that a scan looks at
# =========================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Code/impl.bend as Cd
import ./rel.bend as Re
import ./tests.bend as Te
import ./slide_word.bend as Sw
import ./slide_means.bend as Sm


# the machine tells pointers from other words
def flag(+n: Re.Nums, +w: Nt.Wd, +l: U32, +h: U32, +b: Bool, hw: Re.Is(n, w, l, h), +run: {Nt.Test.run(Nt.Test.ptr{}, w, Nt.Wd.none{}) == Some{b} : Maybe<&2, Bool>}) -> {U32.is_ne(U32.and(h, 32), 0) == b : Bool}:
  Equal.trans(Bool, U32.is_ne(U32.and(h, 32), 0), U32.is_eq(U32.and(h, 32), 32), b, Sw.bit5(h), Te.sound.flag(Te.FlagOp.ptr{}, n, w, Nt.Wd.none{}, l, h, b, hw, run))

def below(+a: Nat, +end: Nat, +q: Nat, +fq: Sm.Pages(q), +room: Li.Le(end, Q.times2(13n, q)), h: Li.Le(1n+a, end)) -> Sw.Fit(a):
  Sm.fit.in(a, q, fq, K.le.trans(a, 1n+a, Q.times2(13n, q), K.le.succ(a, a, K.le.refl(a)), K.le.trans(1n+a, end, Q.times2(13n, q), h, room)))

# a pointer to a cell that moves; hw: its halves
def Ptr(+n: Re.Nums, +t: Nt.Cell, +d: Bool, +b: Nat, +o: Bool, +l: U32, +h: U32) -> Data:
  Re.Whole(n, Nt.Wd.ptr{t, d, b, o}, l, h)

def out.if(+b: Nat, +lo: Nat, +hi: Nat, h: Either<&2, &2, Li.Le(1n+b, lo), Li.Le(hi, b)>) -> {Bool.and(Bool.not(Nat.is_lt(b, lo)), Nat.is_lt(b, hi)) == False{} : Bool}:
  match h:
    case Inl{e}:
      %Equal.sym(Bool, Nat.is_lt(b, lo), True{}, K.le.lt(b, lo, e)) : {Bool.and(Bool.not(_), Nat.is_lt(b, hi)) == False{} : Bool}
      {==}
    case Inr{e}:
      %Equal.sym(Bool, Nat.is_lt(b, hi), False{}, Sm.lt.no(b, hi, e)) : {Bool.and(Bool.not(Nat.is_lt(b, lo)), _) == False{} : Bool}
      K.and.f(Bool.not(Nat.is_lt(b, lo)))

def ptr.to(+n: Re.Nums, +t: Nt.Cell, +d: Bool, +b: Nat, +o: Bool, +l: U32, +h: U32, +c: Nat, +fl: U32, +hw: Ptr(n, t, d, b, o, l, h), +fc: Sw.Fit(c), +e: {fl == Cd.Low8(c) : U32}) -> Re.Is(n, Nt.Wd.ptr{t, d, c, o}, fl, h):
  %Equal.sym(U32, fl, Cd.Low8(c), e) : Re.Is(n, Nt.Wd.ptr{t, d, c, o}, _, h)
  Sw.ptr.move(n, t, d, b, o, l, h, c, hw, fc)

def ptr.of(+n: Re.Nums, +w: Nt.Wd, +t: Nt.Cell, +d: Bool, +b: Nat, +o: Bool, +l: U32, +h: U32, +e: {w == Nt.Wd.ptr{t, d, b, o} : Nt.Wd}, hw: Re.Is(n, w, l, h)) -> Ptr(n, t, d, b, o, l, h):
  %e : Re.Is(n, _, l, h)
  hw
