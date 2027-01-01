# What a turn reads in control, from the words that it may touch
# ==============================================================
#
# may.bend and the files beside it say which words of control a turn may touch. LEMMAS pages, arrays, answer and loose: so it reads none but the registers, the calls and the frames (Reads.own of ./lanes_walk_reads.bend), and the words of an
# answer only when one waits.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Link/proofs/writes.bend as Wr
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/cells.bend as Ce
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/may_loose.bend as Ls
import ../../Machine/proofs/may_pages.bend as Pg
import ../../Machine/proofs/may_arrays.bend as Ay
import ../../Machine/proofs/may_answer.bend as An
import ../../../shared/proofs/build.bend as Bd
import ./lanes_lists.bend as Ll
import ./lanes_walk_reads.bend as Wr2

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Fits(+two: Nat) -> Data:
  {N.fits(Nms.n32(), two) == True{} : Bool}

# Below the links
# ---------------

def end(+two: Nat, +f: Fits(two)) -> {Ls.End(Gr.U(two)) == Gr.U(Sl.Slice.links(two)) : U32}:
  +m = {(%N.u32.from(two) : {U32.mul(_, 32) == Gr.U(Nat.mul(two, 32n)) : U32}; Wr.u32.mul.nat(two, 32n, f)) : {U32.mul(Gr.U(two), 32) == Gr.U(Nat.mul(two, 32n)) : U32}}
  %Equal.sym(U32, U32.mul(Gr.U(two), 32), Gr.U(Nat.mul(two, 32n)), m) : {U32.add(128, _) == Gr.U(Sl.Slice.links(two)) : U32}
  %Equal.sym(Nat, Nat.mul(two, 32n), Nat.mul(32n, two), Li.mul.flip(two, 32n)) : {U32.add(128, Gr.U(_)) == Gr.U(Sl.Slice.links(two)) : U32}
  Equal.sym(U32, Gr.U(Nat.add(128n, Nat.mul(32n, two))), U32.add(128, Gr.U(Nat.mul(32n, two))), Gr.nat(128n, Nat.mul(32n, two)))

def under.of(a: Bool, +two: Nat, +i: U32, +f: Fits(two), +e: {U32.is_lt(i, 128) == a : Bool}, h: Yes(Bool.or(a, U32.is_lt(i, Ls.End(Gr.U(two)))))) -> Yes(Nat.is_le(1n+U32.to_nat(i), Sl.Slice.links(two))):
  match a e h:
    case True{} e _:
      K.le.trans(1n+U32.to_nat(i), 128n, Sl.Slice.links(two), Ce.below(i, e), Li.le([Nat.mul(32n, two)], [], Li.E.k{128n}, Li.E.a{Li.E.k{128n}, Li.E.v{0n}}, Unit{}, {==}))
    case False{} _ h:
      Bd.size.over(i, Gr.U(Sl.Slice.links(two)), Sl.Slice.links(two), Sl.Slice.links(two), (%end(two, f) : Yes(U32.is_lt(i, _)); h), Ll.number.le(Sl.Slice.links(two)), K.le.refl(Sl.Slice.links(two)))

def under(+two: Nat, +i: U32, +f: Fits(two), h: Yes(Ls.Under(Gr.U(two), i))) -> Yes(Nat.is_le(1n+U32.to_nat(i), Sl.Slice.links(two))):
  under.of(U32.is_lt(i, 128), two, i, f, {==}, h)

# One touch
# ---------

def or.in(a: Bool, +b: Bool, h: Gc.Alt(Yes(a), Yes(b))) -> Yes(Bool.or(a, b)):
  match a h:
    case True{} _:
      {==}
    case False{} Inl{e}:
      K.ff(Yes(b), e)
    case False{} Inr{e}:
      e

# what does not come from the buffer 0 is asked nothing
def or.to(a: Bool, +b: Bool, +c: Bool, h: Yes(Bool.or(a, b)), go: Yes(b) -> Yes(c)) -> Yes(Bool.or(a, c)):
  match a h:
    case True{} _:
      {==}
    case False{} h:
      go(h)

# From the registers on
# ---------------------

def Far(+x: Nat) -> Bool:
  Nat.is_le(16n, x)

def Answer(+i: U32) -> Bool:
  Bool.or(U32.is_eq(i, 4), U32.is_eq(i, 5))

def far.pages(x: Nat, h: Yes(Pg.Reads(Gr.U(x)))) -> Yes(Far(x)):
  match x h:
    case 0n h:
      K.ff(Yes(Far(0n)), h)
    case 1n h:
      K.ff(Yes(Far(1n)), h)
    case 2n h:
      K.ff(Yes(Far(2n)), h)
    case 3n h:
      K.ff(Yes(Far(3n)), h)
    case 4n h:
      K.ff(Yes(Far(4n)), h)
    case 5n h:
      K.ff(Yes(Far(5n)), h)
    case 6n h:
      K.ff(Yes(Far(6n)), h)
    case 7n h:
      K.ff(Yes(Far(7n)), h)
    case 8n h:
      K.ff(Yes(Far(8n)), h)
    case 9n h:
      K.ff(Yes(Far(9n)), h)
    case 10n h:
      K.ff(Yes(Far(10n)), h)
    case 11n h:
      K.ff(Yes(Far(11n)), h)
    case 12n h:
      K.ff(Yes(Far(12n)), h)
    case 13n h:
      K.ff(Yes(Far(13n)), h)
    case 14n h:
      K.ff(Yes(Far(14n)), h)
    case 15n h:
      K.ff(Yes(Far(15n)), h)
    case 16n+p _:
      K.le.of_zero(p)

def far.arrays(x: Nat, h: Yes(Ay.Reads(Gr.U(x)))) -> Yes(Far(x)):
  match x h:
    case 0n h:
      K.ff(Yes(Far(0n)), h)
    case 1n h:
      K.ff(Yes(Far(1n)), h)
    case 2n h:
      K.ff(Yes(Far(2n)), h)
    case 3n h:
      K.ff(Yes(Far(3n)), h)
    case 4n h:
      K.ff(Yes(Far(4n)), h)
    case 5n h:
      K.ff(Yes(Far(5n)), h)
    case 6n h:
      K.ff(Yes(Far(6n)), h)
    case 7n h:
      K.ff(Yes(Far(7n)), h)
    case 8n h:
      K.ff(Yes(Far(8n)), h)
    case 9n h:
      K.ff(Yes(Far(9n)), h)
    case 10n h:
      K.ff(Yes(Far(10n)), h)
    case 11n h:
      K.ff(Yes(Far(11n)), h)
    case 12n h:
      K.ff(Yes(Far(12n)), h)
    case 13n h:
      K.ff(Yes(Far(13n)), h)
    case 14n h:
      K.ff(Yes(Far(14n)), h)
    case 15n h:
      K.ff(Yes(Far(15n)), h)
    case 16n+p _:
      K.le.of_zero(p)

def far.loose(x: Nat, h: Yes(Ls.Reads(Gr.U(x)))) -> Yes(Bool.or(Far(x), Answer(Gr.U(x)))):
  match x h:
    case 0n h:
      K.ff(Yes(Bool.or(Far(0n), Answer(Gr.U(0n)))), h)
    case 1n h:
      K.ff(Yes(Bool.or(Far(1n), Answer(Gr.U(1n)))), h)
    case 2n h:
      K.ff(Yes(Bool.or(Far(2n), Answer(Gr.U(2n)))), h)
    case 3n h:
      K.ff(Yes(Bool.or(Far(3n), Answer(Gr.U(3n)))), h)
    case 4n h:
      {==}
    case 5n h:
      {==}
    case 6n h:
      K.ff(Yes(Bool.or(Far(6n), Answer(Gr.U(6n)))), h)
    case 7n h:
      K.ff(Yes(Bool.or(Far(7n), Answer(Gr.U(7n)))), h)
    case 8n h:
      K.ff(Yes(Bool.or(Far(8n), Answer(Gr.U(8n)))), h)
    case 9n h:
      K.ff(Yes(Bool.or(Far(9n), Answer(Gr.U(9n)))), h)
    case 10n h:
      K.ff(Yes(Bool.or(Far(10n), Answer(Gr.U(10n)))), h)
    case 11n h:
      K.ff(Yes(Bool.or(Far(11n), Answer(Gr.U(11n)))), h)
    case 12n h:
      K.ff(Yes(Bool.or(Far(12n), Answer(Gr.U(12n)))), h)
    case 13n h:
      K.ff(Yes(Bool.or(Far(13n), Answer(Gr.U(13n)))), h)
    case 14n h:
      K.ff(Yes(Bool.or(Far(14n), Answer(Gr.U(14n)))), h)
    case 15n h:
      K.ff(Yes(Bool.or(Far(15n), Answer(Gr.U(15n)))), h)
    case 16n+(+p) _:
      or.in(Far(16n+p), Answer(Gr.U(16n+p)), Inl{K.le.of_zero(p)})


# a turn that reads how many pages the memory has, and no answer
def pages.read(+two: Nat, +waits: Bool, +i: U32, +f: Fits(two), +h: Yes(Pg.Reads.in(Gr.U(two), i))) -> Yes(Wr2.Read.own(two, waits, i)):
  +b = {under(two, i, f, K.and.r(Pg.Reads(i), Pg.Under(Gr.U(two), i), h)) : Yes(Nat.is_le(1n+U32.to_nat(i), Sl.Slice.links(two)))}
  or.in(Bool.and(Nat.is_le(16n, U32.to_nat(i)), Nat.is_le(1n+U32.to_nat(i), Sl.Slice.links(two))), Bool.and(waits, Answer(i)), Inl{K.and.i(Nat.is_le(16n, U32.to_nat(i)), Nat.is_le(1n+U32.to_nat(i), Sl.Slice.links(two)), far.pages(U32.to_nat(i), (%Equal.sym(U32, Gr.U(U32.to_nat(i)), i, Ar.as.nat(i)) : Yes(Pg.Reads(_)); K.and.l(Pg.Reads(i), Pg.Under(Gr.U(two), i), h))), b)})

def pages.touch(+two: Nat, +waits: Bool, t: T.Touch, +f: Fits(two), h: Yes(Pg.Touch.may(Gr.U(two), t))) -> Yes(Wr2.Touch.reads(t, two, waits)):
  match t h:
    case T.Touch{False{}, +b, +i} h:
      or.to(Bool.not(U32.is_eq(b, 0)), Pg.Reads.in(Gr.U(two), i), Wr2.Read.own(two, waits, i), h, g => pages.read(two, waits, i, f, g))
    case T.Touch{True{}, _, _} _:
      {==}

# LEMMA
def pages(ts: T.Touches(), +two: Nat, +waits: Bool, +f: Fits(two), h: Yes(Pg.Touches.may(Gr.U(two), ts))) -> Yes(Wr2.Reads.own(ts, two, waits)):
  match ts h:
    case Nil{} _:
      {==}
    case Con{+t, +rest} +h:
      K.and.i(Wr2.Touch.reads(t, two, waits), Wr2.Reads.own(rest, two, waits), pages.touch(two, waits, t, f, K.and.l(Pg.Touch.may(Gr.U(two), t), Pg.Touches.may(Gr.U(two), rest), h)), pages(rest, two, waits, f, K.and.r(Pg.Touch.may(Gr.U(two), t), Pg.Touches.may(Gr.U(two), rest), h)))

# the same for the pages of the arrays
def arrays.read(+two: Nat, +waits: Bool, +i: U32, +f: Fits(two), +h: Yes(Ay.Reads.in(Gr.U(two), i))) -> Yes(Wr2.Read.own(two, waits, i)):
  +b = {under(two, i, f, K.and.r(Ay.Reads(i), Ay.Under(Gr.U(two), i), h)) : Yes(Nat.is_le(1n+U32.to_nat(i), Sl.Slice.links(two)))}
  or.in(Bool.and(Nat.is_le(16n, U32.to_nat(i)), Nat.is_le(1n+U32.to_nat(i), Sl.Slice.links(two))), Bool.and(waits, Answer(i)), Inl{K.and.i(Nat.is_le(16n, U32.to_nat(i)), Nat.is_le(1n+U32.to_nat(i), Sl.Slice.links(two)), far.arrays(U32.to_nat(i), (%Equal.sym(U32, Gr.U(U32.to_nat(i)), i, Ar.as.nat(i)) : Yes(Ay.Reads(_)); K.and.l(Ay.Reads(i), Ay.Under(Gr.U(two), i), h))), b)})

def arrays.touch(+two: Nat, +waits: Bool, t: T.Touch, +f: Fits(two), h: Yes(Ay.Touch.may(Gr.U(two), t))) -> Yes(Wr2.Touch.reads(t, two, waits)):
  match t h:
    case T.Touch{False{}, +b, +i} h:
      or.to(Bool.not(U32.is_eq(b, 0)), Ay.Reads.in(Gr.U(two), i), Wr2.Read.own(two, waits, i), h, g => arrays.read(two, waits, i, f, g))
    case T.Touch{True{}, _, _} _:
      {==}

# LEMMA
def arrays(ts: T.Touches(), +two: Nat, +waits: Bool, +f: Fits(two), h: Yes(Ay.Touches.may(Gr.U(two), ts))) -> Yes(Wr2.Reads.own(ts, two, waits)):
  match ts h:
    case Nil{} _:
      {==}
    case Con{+t, +rest} +h:
      K.and.i(Wr2.Touch.reads(t, two, waits), Wr2.Reads.own(rest, two, waits), arrays.touch(two, waits, t, f, K.and.l(Ay.Touch.may(Gr.U(two), t), Ay.Touches.may(Gr.U(two), rest), h)), arrays(rest, two, waits, f, K.and.r(Ay.Touch.may(Gr.U(two), t), Ay.Touches.may(Gr.U(two), rest), h)))

def loose.read.of(a: Bool, +b: Bool, +c: Bool, h: Yes(Bool.or(a, c)), hb: Yes(b)) -> Yes(Bool.or(Bool.and(a, b), Bool.and(True{}, c))):
  match a h:
    case True{} _:
      or.in(b, c, Inl{hb})
    case False{} h:
      h

# any turn, when an answer waits
def loose.read(+two: Nat, +i: U32, +f: Fits(two), +h: Yes(Ls.Reads.in(Gr.U(two), i))) -> Yes(Wr2.Read.own(two, True{}, i)):
  +b = {under(two, i, f, K.and.r(Ls.Reads(i), Ls.Under(Gr.U(two), i), h)) : Yes(Nat.is_le(1n+U32.to_nat(i), Sl.Slice.links(two)))}
  +a = {(%Ar.as.nat(i) : Yes(Bool.or(Nat.is_le(16n, U32.to_nat(i)), Answer(_))); far.loose(U32.to_nat(i), (%Equal.sym(U32, Gr.U(U32.to_nat(i)), i, Ar.as.nat(i)) : Yes(Ls.Reads(_)); K.and.l(Ls.Reads(i), Ls.Under(Gr.U(two), i), h)))) : Yes(Bool.or(Nat.is_le(16n, U32.to_nat(i)), Answer(i)))}
  loose.read.of(Nat.is_le(16n, U32.to_nat(i)), Nat.is_le(1n+U32.to_nat(i), Sl.Slice.links(two)), Answer(i), a, b)

def loose.touch(+two: Nat, t: T.Touch, +f: Fits(two), h: Yes(Ls.Touch.may(Gr.U(two), t))) -> Yes(Wr2.Touch.reads(t, two, True{})):
  match t h:
    case T.Touch{False{}, +b, +i} h:
      or.to(Bool.not(U32.is_eq(b, 0)), Ls.Reads.in(Gr.U(two), i), Wr2.Read.own(two, True{}, i), h, g => loose.read(two, i, f, g))
    case T.Touch{True{}, _, _} _:
      {==}

# LEMMA
def loose(ts: T.Touches(), +two: Nat, +f: Fits(two), h: Yes(Ls.Touches.may(Gr.U(two), ts))) -> Yes(Wr2.Reads.own(ts, two, True{})):
  match ts h:
    case Nil{} _:
      {==}
    case Con{+t, +rest} +h:
      K.and.i(Wr2.Touch.reads(t, two, True{}), Wr2.Reads.own(rest, two, True{}), loose.touch(two, t, f, K.and.l(Ls.Touch.may(Gr.U(two), t), Ls.Touches.may(Gr.U(two), rest), h)), loose(rest, two, f, K.and.r(Ls.Touch.may(Gr.U(two), t), Ls.Touches.may(Gr.U(two), rest), h)))

# LEMMA
def answer(+ts: T.Touches(), +two: Nat, +f: Fits(two), h: Yes(An.Touches.may(Gr.U(two), ts))) -> Yes(Wr2.Reads.own(ts, two, True{})):
  loose(ts, two, f, An.loose(ts, Gr.U(two), h))
