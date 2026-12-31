# The buffer reaches the record of each offer
# ===========================================
#
# Kept of ./lanes_jumps.bend, a premise of Back.pops, from the state of ./lanes_now.bend: the record of an offer is one of the notes (S.Records.at), and all notes are in the memory of the module (N.Cells.real).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/double.bend as D0
import ../../../../Shared/proofs/u32.bend as Uw
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/floats/numbers.bend as Fn
import ../../Link/proofs/frames.bend as Pg
import ./lanes_state.bend as S
import ./lanes_holds.bend as H
import ./lanes_apart.bend as A
import ./lanes_now.bend as Nw
import ./lanes_jumps.bend as J
import ./lanes_steps.bend as T
import ./lanes_watch.bend as Wa

# How many words of 64 bits q pages have
def half(+q: Nat) -> {Q.half(Q.times2(14n, q)) == Q.times2(13n, q) : Nat}:
  %Q.times2.out(13n, q) : {Q.half(_) == Q.times2(13n, q) : Nat}
  T.half.double(Q.times2(13n, q))

def shifted(+n: Nat, +f: {N.fits(Nu.n32(), n) == True{} : Bool}) -> {U32.shrn(Gr.U(n), 1n) == Gr.U(Q.half(n)) : U32}:
  %N.u32.from(n) : {U32.shrn(_, 1n) == Gr.U(Q.half(n)) : U32}
  %N.u32.from(Q.half(n)) : {U32.shrn(U32.from_nat(n), 1n) == _ : U32}
  Uw.shrn(1n, n, f)

def words(+q: Nat, +fq: Wa.Fits16(q)) -> {U32.shrn(U32.mul(U32.from_nat(q), 16384), 1n) == Gr.U(Q.half(Q.times2(14n, q))) : U32}:
  %Equal.sym(U32, U32.mul(U32.from_nat(q), 16384), Gr.U(Q.times2(14n, q)), Pg.u32.mul.page(q, fq)) : {U32.shrn(_, 1n) == Gr.U(Q.half(Q.times2(14n, q))) : U32}
  shifted(Q.times2(14n, q), Fn.small(Nu.n30(), Q.times2(14n, q), {==}, D0.fits.times2(14n, Nu.n16(), q, fq)))

def pages(+q: Nat, +fq: Wa.Fits16(q)) -> {U32.to_nat(U32.shrn(U32.mul(U32.from_nat(q), 16384), 1n)) == Q.times2(13n, q) : Nat}:
  +p = Q.times2(13n, q)
  %Equal.sym(U32, U32.shrn(U32.mul(U32.from_nat(q), 16384), 1n), Gr.U(Q.half(Q.times2(14n, q))), words(q, fq)) : {U32.to_nat(_) == p : Nat}
  %Equal.sym(Nat, Q.half(Q.times2(14n, q)), p, half(q)) : {U32.to_nat(Gr.U(_)) == p : Nat}
  Fn.to(p, Fn.small(Nu.n29(), p, {==}, D0.fits.times2(13n, Nu.n16(), q, fq)))

# A place of a list
# -----------------

def left(xs: H.Spots(), +ys: H.Spots(), +lo: Nat, +hi: Nat, h: A.Within(A.app(xs, ys), lo, hi)) -> A.Within(xs, lo, hi):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, +rest} Tuple{x, more}:
      (x, left(rest, ys, lo, hi, more))

def right(xs: H.Spots(), +ys: H.Spots(), +lo: Nat, +hi: Nat, h: A.Within(A.app(xs, ys), lo, hi)) -> A.Within(ys, lo, hi):
  match xs h:
    case Nil{} g:
      g
    case Con{Gc.Spot{+a, +n}, +rest} Tuple{_, more}:
      right(rest, ys, lo, hi, more)

def inside(ps: H.Spots(), +id: Nat, +n: Nat, +hi: Nat, w: A.Within(ps, 0n, hi), h: Gc.Spots.has(ps, id, n)) -> Gc.Le(Nat.add(n, id), hi):
  match ps w h:
    case Nil{} _ e:
      Empty.absurd(Gc.Le(Nat.add(n, id), hi), e)
    case Con{Gc.Spot{+a, +k}, +rest} Tuple{Tuple{_, +l}, _} Inl{Tuple{+e, +f}}:
      %e : Gc.Le(Nat.add(n, _), hi)
      %f : Gc.Le(Nat.add(_, a), hi)
      l
    case Con{Gc.Spot{+a, +k}, +rest} Tuple{_, more} Inr{g}:
      inside(rest, id, n, hi, more, g)

# The records
# -----------

def kept.of(es: List<&2, S.Entry>, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +v: Mm.Buffers, +q: Nat, +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +w: A.Within(notes, 0n, Q.times2(13n, q)), h: S.Records.at(es, S.Cells{m, shown, notes, ss})) -> J.Kept(es, notes, v):
  match es h:
    case Nil{} _:
      Unit{}
    case Con{S.Entry.closed{_, _}, +rest} more:
      (Unit{}, kept.of(rest, m, shown, notes, ss, v, q, fq, pg, w, more))
    case Con{S.Entry{+id, _, _, _}, +rest} Tuple{Tuple{+has, _}, more}:
      ((has, (q, (fq, (pg, inside(notes, id, 6n, Q.times2(13n, q), w, has))))), kept.of(rest, m, shown, notes, ss, v, q, fq, pg, w, more))

def size.same(+bs: Mm.Buffers, +v: Mm.Buffers, e: Sc.Buffer.same(v, bs, 1)) -> {W.Size(v, 1) == W.Size(bs, 1) : Maybe<&2, U32>}:
  Equal.cong(Maybe<&2, Mm.Buffer>, Maybe<&2, U32>, z => W.Size.of(z), Mm.Buffers.at(v, 1), Mm.Buffers.at(bs, 1), e)

def notes.of(+shown: H.Spots(), +notes: H.Spots(), +all: H.Spots(), +bs: Mm.Buffers, +v: Mm.Buffers, +q: Nat, +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +e: Sc.Buffer.same(v, bs, 1), h: Hp.Ex(U32, n => Gc.And({W.Size(bs, 1) == Some{n} : Maybe<&2, U32>}, A.Within(A.app(shown, A.app(notes, all)), 0n, U32.to_nat(U32.shrn(n, 1n)))))) ->
  A.Within(notes, 0n, Q.times2(13n, q)):
  (+n, (+z, w)) = h
  +c = U32.mul(U32.from_nat(q), 16384)
  +en = {K.some.inj(U32, c, n, Equal.trans(Maybe<&2, U32>, Some{c}, W.Size(v, 1), Some{n}, Equal.sym(Maybe<&2, U32>, W.Size(v, 1), Some{c}, pg), Equal.trans(Maybe<&2, U32>, W.Size(v, 1), W.Size(bs, 1), Some{n}, size.same(bs, v, e), z))) : {c == n : U32}}
  %pages(q, fq) : A.Within(notes, 0n, _)
  %Equal.sym(U32, c, n, en) : A.Within(notes, 0n, U32.to_nat(U32.shrn(_, 1n)))
  left(notes, all, 0n, U32.to_nat(U32.shrn(n, 1n)), right(shown, A.app(notes, all), 0n, U32.to_nat(U32.shrn(n, 1n)), w))

# LEMMA: v is what the lane sees of bs, and q is how many pages its cells have
def kept(+es: List<&2, S.Entry>, cs: S.Cells, +y: Rt.Layout, +bs: Mm.Buffers, +v: Mm.Buffers, +q: Nat, +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +e: Sc.Buffer.same(v, bs, 1), h: S.Records.at(es, cs), c: Nw.Cells.real(y, bs, cs)) -> J.Kept.in(es, cs, v):
  match cs h c:
    case S.Cells{+m, +shown, +notes, +ss} r Tuple{_, w}:
      kept.of(es, m, shown, notes, ss, v, q, fq, pg, notes.of(shown, notes, S.Spaces.spans(ss, y), bs, v, q, fq, pg, e, w), r)
