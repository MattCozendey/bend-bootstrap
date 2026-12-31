# What the host leaves of the memory
# ==================================
#
# Between two slices the memory does not get shorter, stays a number of whole pages, and keeps each word with a byte that is not safe to write. Here: that relation, and
# the write of an input, which the guard asks for as one range.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/divide.bend as Dv
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/sums.bend as Su
import ../../../../Shared/proofs/u32.bend as U
import ../../../../Shared/proofs/word.bend as W
import ../../../Pair/Model/host.bend as H
import ../../../Pair/proofs/parts.bend as Pt
import ../host.bend as Sh
import ../impl.bend as S
import ../shared/lane.bend as Ln
import ../shared/memory.bend as Mm
import ./keep.bend as Kp

def MB() -> Data:
  Maybe<&2, Mm.Buffer>

def Bs() -> Data:
  List<&2, Word(8n)>

# Whole pages
# -----------

# u words are whole pages, fewer than 65536 of them
def Paged(+u: U32) -> Data:
  K.P2({U32.is_lt(U32.div(u, 16384), 65536) == True{} : Bool}, {U32.mul(U32.div(u, 16384), 16384) == u : U32})

def Longer(-b: Mm.Buffer, -d: Mm.Buffer) -> Data:
  {Nat.is_le(U32.to_nat(Mm.Buffer.size(b)), U32.to_nat(Mm.Buffer.size(d))) == True{} : Bool}

# when b has whole pages, so has d, and d is b after some good steps
def Up(-live: H.Live, -b: Mm.Buffer, -d: Mm.Buffer) -> Type:
  Paged(Mm.Buffer.size(b)) -> K.P2(Longer(b, d), Paged(Mm.Buffer.size(d))) & Kp.Same(live, 0n, 0n, b, d)

def up.join(-live: H.Live, +a: Mm.Buffer, +b: Mm.Buffer, +c: Mm.Buffer, +e: Longer(a, b), k: Kp.Same(live, 0n, 0n, a, b), g: K.P2(Longer(b, c), Paged(Mm.Buffer.size(c))) & Kp.Same(live, 0n, 0n, b, c)) ->
  K.P2(Longer(a, c), Paged(Mm.Buffer.size(c))) & Kp.Same(live, 0n, 0n, a, c):
  (+d, h) = g
  ((K.le.trans(U32.to_nat(Mm.Buffer.size(a)), U32.to_nat(Mm.Buffer.size(b)), U32.to_nat(Mm.Buffer.size(c)), e, K.p2.fst(Longer(b, c), Paged(Mm.Buffer.size(c)), d)), K.p2.snd(Longer(b, c), Paged(Mm.Buffer.size(c)), d)),
    +w => +no => Equal.trans(Word(32n), Mm.Buffer.word(c, w), Mm.Buffer.word(b, w), Mm.Buffer.word(a, w), h(w)(no), k(w)(no)))

def up.then(-live: H.Live, +a: Mm.Buffer, +b: Mm.Buffer, +c: Mm.Buffer, f: K.P2(Longer(a, b), Paged(Mm.Buffer.size(b))) & Kp.Same(live, 0n, 0n, a, b), g: Up(live, b, c)) ->
  K.P2(Longer(a, c), Paged(Mm.Buffer.size(c))) & Kp.Same(live, 0n, 0n, a, c):
  (+d, k) = f
  up.join(live, a, b, c, K.p2.fst(Longer(a, b), Paged(Mm.Buffer.size(b)), d), k, g(K.p2.snd(Longer(a, b), Paged(Mm.Buffer.size(b)), d)))

def up.trans(-live: H.Live, +a: Mm.Buffer, +b: Mm.Buffer, +c: Mm.Buffer, f: Up(live, a, b), g: Up(live, b, c)) -> Up(live, a, c):
  p => up.then(live, a, b, c, f(p), g)

def or.true(a: Bool) -> {Bool.or(a, True{}) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

# with no window, only the bytes count
def open.safe(+live: H.Live, +at: Nat, +n: Nat, h: {H.Live.safe(live, Nat.mul(4n, at), Nat.mul(4n, n)) == True{} : Bool}) -> Kp.Open(live, 0n, 0n, at, n):
  %Equal.sym(Bool, H.Live.safe(live, Nat.mul(4n, at), Nat.mul(4n, n)), True{}, h) : {Bool.and(_, Bool.or(Nat.is_le(Nat.add(at, n), 0n), Nat.is_le(0n, at))) == True{} : Bool}
  %Equal.sym(Bool, Nat.is_le(0n, at), True{}, K.le.of_zero(at)) : {Bool.or(Nat.is_le(Nat.add(at, n), 0n), _) == True{} : Bool}
  or.true(Nat.is_le(Nat.add(at, n), 0n))

# a word that is protected without a window is protected with each window
def shut.any.of(b: Bool, +live: H.Live, +lo: Nat, +hi: Nat, +w: U32, +no: Kp.Shut(live, 0n, 0n, w), +e: {Sh.Spirv.outside(live, lo, hi, U32.to_nat(w), 1n) == b : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      Equal.trans(Bool, True{}, Sh.Spirv.outside(live, 0n, 0n, U32.to_nat(w), 1n), False{},
        Equal.sym(Bool, Sh.Spirv.outside(live, 0n, 0n, U32.to_nat(w), 1n), True{},
          open.safe(live, U32.to_nat(w), 1n, K.and.l(H.Live.safe(live, Nat.mul(4n, U32.to_nat(w)), 4n), Bool.or(Nat.is_le(Nat.add(U32.to_nat(w), 1n), lo), Nat.is_le(hi, U32.to_nat(w))), e))), no)

def shut.any(+live: H.Live, +lo: Nat, +hi: Nat, +w: U32, +no: Kp.Shut(live, 0n, 0n, w)) -> Kp.Shut(live, lo, hi, w):
  shut.any.of(Sh.Spirv.outside(live, lo, hi, U32.to_nat(w), 1n), live, lo, hi, w, no, {==})

def stay.up.of(+live: H.Live, +lo: Nat, +hi: Nat, +b: Mm.Buffer, +d: Mm.Buffer, h: Kp.Stay(live, lo, hi, b, d), p: Paged(Mm.Buffer.size(b))) -> K.P2(Longer(b, d), Paged(Mm.Buffer.size(d))) & Kp.Same(live, 0n, 0n, b, d):
  (+e, k) = h
  (((%Equal.sym(U32, Mm.Buffer.size(d), Mm.Buffer.size(b), e) : {Nat.is_le(U32.to_nat(Mm.Buffer.size(b)), U32.to_nat(_)) == True{} : Bool}; K.le.refl(U32.to_nat(Mm.Buffer.size(b)))),
     (%Equal.sym(U32, Mm.Buffer.size(d), Mm.Buffer.size(b), e) : Paged(_); p)), +w => +no => k(w)(shut.any(live, lo, hi, w, no)))

def stay.up(+live: H.Live, +lo: Nat, +hi: Nat, +b: Mm.Buffer, +d: Mm.Buffer, h: Kp.Stay(live, lo, hi, b, d)) -> Up(live, b, d):
  p => stay.up.of(live, lo, hi, b, d, h, p)

# The buffer 1 of two lists of buffers
# ------------------------------------

def Ups(-live: H.Live, m: MB(), m2: MB()) -> Type:
  match m m2:
    case None{} None{}:
      Unit
    case Some{b} Some{d}:
      Up(live, b, d)
    case _ _:
      Empty

def ups.refl(+live: H.Live, m: MB()) -> Ups(live, m, m):
  match m:
    case None{}:
      Unit{}
    case Some{+b}:
      stay.up(live, 0n, 0n, b, b, Kp.stay.refl(live, 0n, 0n, b))

def ups.eq(+live: H.Live, +m: MB(), +m2: MB(), e: {m2 == m : MB()}) -> Ups(live, m, m2):
  %Equal.sym(MB(), m2, m, e) : Ups(live, m, _)
  ups.refl(live, m)

def ups.trans(-live: H.Live, a: MB(), b: MB(), c: MB(), f: Ups(live, a, b), g: Ups(live, b, c)) -> Ups(live, a, c):
  match a b c:
    case None{} None{} None{}:
      Unit{}
    case None{} None{} Some{_}:
      g
    case None{} Some{_} None{}:
      Unit{}
    case None{} Some{_} Some{_}:
      f
    case Some{_} None{} None{}:
      f
    case Some{x} None{} Some{z}:
      Empty.absurd(Up(live, x, z), f)
    case Some{_} Some{_} None{}:
      g
    case Some{+x} Some{+y} Some{+z}:
      up.trans(live, x, y, z, f, g)

def stays.ups(+live: H.Live, +lo: Nat, +hi: Nat, m: MB(), m2: MB(), h: Kp.Stays(live, lo, hi, m, m2)) -> Ups(live, m, m2):
  match m m2:
    case None{} None{}:
      Unit{}
    case None{} Some{_}:
      h
    case Some{_} None{}:
      h
    case Some{+b} Some{+d}:
      stay.up(live, lo, hi, b, d, h)

def with.if(s: Bool, +live: H.Live, +bs: Mm.Buffers, +i: U32, +c: Mm.Buffer, +d: Mm.Buffer, +s1: {U32.is_eq(i, 1) == s : Bool}, +e: {Mm.Buffers.at(bs, i) == Some{c} : MB()}, f: Up(live, c, d)) ->
  Ups(live, Mm.Buffers.at(bs, 1), Mm.Buffers.at(Mm.Buffers.with(bs, i, d), 1)):
  match s:
    case False{}:
      ups.eq(live, Mm.Buffers.at(bs, 1), Mm.Buffers.at(Mm.Buffers.with(bs, i, d), 1), Kp.at.other(bs, 1, i, d, Q.eq.sym(i, 1, False{}, s1)))
    case True{}:
      %Q.eq.of(i, 1, s1) : Ups(live, Mm.Buffers.at(bs, _), Mm.Buffers.at(Mm.Buffers.with(bs, i, d), _))
      %Equal.sym(MB(), Mm.Buffers.at(bs, i), Some{c}, e) : Ups(live, _, Mm.Buffers.at(Mm.Buffers.with(bs, i, d), i))
      %Equal.sym(MB(), Mm.Buffers.at(Mm.Buffers.with(bs, i, d), i), Some{d}, Kp.at.with(bs, i, d)) : Ups(live, Some{c}, _)
      f

def with(+live: H.Live, +bs: Mm.Buffers, +i: U32, +c: Mm.Buffer, +d: Mm.Buffer, +e: {Mm.Buffers.at(bs, i) == Some{c} : MB()}, f: Up(live, c, d)) -> Ups(live, Mm.Buffers.at(bs, 1), Mm.Buffers.at(Mm.Buffers.with(bs, i, d), 1)):
  with.if(U32.is_eq(i, 1), live, bs, i, c, d, {==}, e, f)

# Numbers
# -------

# how many words some bytes take
def Cells(xs: Bs()) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{_, Nil{}}:
      1n
    case Con{_, Con{_, Nil{}}}:
      1n
    case Con{_, Con{_, Con{_, Nil{}}}}:
      1n
    case Con{_, Con{_, Con{_, Con{_, rest}}}}:
      1n+Cells(rest)

def div.next.of(+n: Nat, +q: Nat, +r: Nat, i: Dv.Is(3n+n, q, 3n, r)) -> {Nat.div(7n+n, 4n) == 1n+q : Nat}:
  (+e, +h) = i
  K.p2.fst({Nat.div(7n+n, 4n) == 1n+q : Nat}, {Nat.mod(7n+n, 4n) == r : Nat},
    Dv.divmod.of(7n+n, 1n+q, 3n, r, (Equal.cong(Nat, Nat, z => 4n+z, 3n+n, Nat.add(Nat.mul(q, 4n), r), e), h)))

def div.next(+n: Nat) -> {Nat.div(7n+n, 4n) == 1n+Nat.div(3n+n, 4n) : Nat}:
  div.next.of(n, Nat.div(3n+n, 4n), Nat.mod(3n+n, 4n), Dv.divmod.is(3n+n, 3n))

def cells.div(xs: Bs()) -> {Cells(xs) == Nat.div(3n+List.length(&2, Word(8n), xs), 4n) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, Nil{}}:
      {==}
    case Con{_, Con{_, Nil{}}}:
      {==}
    case Con{_, Con{_, Con{_, Nil{}}}}:
      {==}
    case Con{_, Con{_, Con{_, Con{_, +rest}}}}:
      Equal.trans(Nat, 1n+Cells(rest), 1n+Nat.div(3n+List.length(&2, Word(8n), rest), 4n), Nat.div(7n+List.length(&2, Word(8n), rest), 4n),
        Equal.cong(Nat, Nat, z => 1n+z, Cells(rest), Nat.div(3n+List.length(&2, Word(8n), rest), 4n), cells.div(rest)),
        Equal.sym(Nat, Nat.div(7n+List.length(&2, Word(8n), rest), 4n), 1n+Nat.div(3n+List.length(&2, Word(8n), rest), 4n), div.next(List.length(&2, Word(8n), rest))))

def cells.clear(xs: Bs()) -> {Cells(H.InputImage.clear(xs)) == Cells(xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, Nil{}}:
      {==}
    case Con{_, Con{_, Nil{}}}:
      {==}
    case Con{_, Con{_, Con{_, Nil{}}}}:
      {==}
    case Con{_, Con{_, Con{_, Con{_, rest}}}}:
      Equal.cong(Nat, Nat, z => 1n+z, Cells(H.InputImage.clear(rest)), Cells(rest), cells.clear(rest))

def inc.nat(+a: U32, h: {N.fits(Nu.n32(), 1n+U32.to_nat(a)) == True{} : Bool}) -> {U32.to_nat(U32.inc(a)) == 1n+U32.to_nat(a) : Nat}:
  %Na.from.to(a) : {U32.to_nat(U32.inc(_)) == 1n+U32.to_nat(a) : Nat}
  U.to.from(1n+U32.to_nat(a), h)

# LEMMA: the write of some bytes from the word at on
def write(xs: Bs(), +live: H.Live, +at: U32, +b: Mm.Buffer, +hf: {N.fits(Nu.n32(), Nat.add(U32.to_nat(at), Cells(xs))) == True{} : Bool}, +hs: Kp.Open(live, 0n, 0n, U32.to_nat(at), Cells(xs))) ->
  Kp.Stay(live, 0n, 0n, b, S.Spirv.write(xs, at, b)):
  match xs:
    case Nil{}:
      Kp.stay.refl(live, 0n, 0n, b)
    case Con{+x, Nil{}}:
      Kp.put(live, 0n, 0n, b, at, Sd.Word.pad(8n, 24n, x), hs)
    case Con{+x, Con{+y, Nil{}}}:
      Kp.put(live, 0n, 0n, b, at, Sd.Word.pad(16n, 16n, Sd.Word.cat(8n, 8n, x, y)), hs)
    case Con{+x, Con{+y, Con{+z, Nil{}}}}:
      Kp.put(live, 0n, 0n, b, at, Sd.Word.pad(24n, 8n, Sd.Word.cat(8n, 16n, x, Sd.Word.cat(8n, 8n, y, z))), hs)
    case Con{+x, Con{+y, Con{+z, Con{+t, +rest}}}}:
      +d = Mm.Buffer.with_word(b, at, Sd.Word.cat(8n, 24n, x, Sd.Word.cat(8n, 16n, y, Sd.Word.cat(8n, 8n, z, t))))
      +n = U32.to_nat(at)
      +g = {(%K.add.succ(n, Cells(rest)) : {N.fits(Nu.n32(), _) == True{} : Bool}; hf) : {N.fits(Nu.n32(), Nat.add(1n+n, Cells(rest))) == True{} : Bool}}
      +e = inc.nat(at, N.fits.add(Nu.n32(), 1n+n, Cells(rest), g))
      Kp.stay.trans(live, 0n, 0n, b, d, S.Spirv.write(rest, U32.inc(at), d),
        Kp.put(live, 0n, 0n, b, at, Sd.Word.cat(8n, 24n, x, Sd.Word.cat(8n, 16n, y, Sd.Word.cat(8n, 8n, z, t))), Kp.open.first(live, 0n, 0n, n, Cells(rest), hs)),
        write(rest, live, U32.inc(at), d,
          (%Equal.sym(Nat, U32.to_nat(U32.inc(at)), 1n+n, e) : {N.fits(Nu.n32(), Nat.add(_, Cells(rest))) == True{} : Bool}; g),
          (%Equal.sym(Nat, U32.to_nat(U32.inc(at)), 1n+n, e) : Kp.Open(live, 0n, 0n, _, Cells(rest)); Kp.open.rest(live, 0n, 0n, n, Cells(rest), hs))))
