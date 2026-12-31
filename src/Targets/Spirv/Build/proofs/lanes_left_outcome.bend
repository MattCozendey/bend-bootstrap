import Base
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/leave_end_text.bend as Lt
import ../../Machine/proofs/left_goes.bend as Lg
import ../../Machine/proofs/left_rests.bend as Lr
import ../../Link/proofs/rel.bend as Re
import ./lanes_kept_same.bend as Ks
import ./lanes_left_facts.bend as Fa
import ./lanes_left_pass.bend as Lp
import ./lanes_left_reads.bend as Ld
import ./lanes_left_watch.bend as Wa
import ./lanes_main.bend as M
import ./lanes_noted_left.bend as Nd
import ./lanes_now.bend as N
import ./lanes_state.bend as S

# Which outcome a lane that leaves has
# ====================================
#
# The record that it waits for says nothing, or that there is a value, or that there never will be one. In the last two cases the record of its own work says whether anybody still needs it. For each of them ./lanes_left_reads.bend has
# what the lane reads.

def Xs() -> Data:
  List<&2, U32>

# what the record says in the bank b, and in the other one
def Heard(+cs: Mm.Buffers, +id: Nat, +b: Bool) -> Data:
  Gc.And(Hp.Ex(Lt.Heard, z => S.Note.is(cs, id, U32.add(2, Me.Bit(b)), Lt.Heard.word(z))), Hp.Ex(U32, y => S.Note.is(cs, id, U32.add(2, Me.Bit(Bool.not(b))), y)))

# THE OWN WORK: its record, and the memory of the lane. n: the numbers of the program
def Owned(+k: Nat, +two: Nat, +id: Nat, +own: Nat, +v: Mm.Buffers, +cl: S.Cells, +n: Re.Nums, +s: S.Space) -> Data:
  Gc.And(S.Link.is(v, two, 102, S.Bytes(own)), Gc.And(Gc.Spots.has(N.Cells.notes(cl), own, S.Record.words()), Gc.And({Nat.is_eq(own, id) == False{} : Bool}, Gc.And({S.Spaces.of(N.Cells.lanes(cl), 1n+k) == Some{s} : Maybe<&2, S.Space>}, Wa.Regs(n, v, s)))))

def waits(hd: Lt.Heard, +x: U32, h: {U32.is_ne(x, 0) == True{} : Bool}) -> Lr.Waits(hd, x):
  match hd:
    case Lt.Heard.none{}:
      Unit{}
    case Lt.Heard.value{}:
      h
    case Lt.Heard.never{}:
      h
'''

# whether somebody needs it
def needed(q: Bool, +k: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +f: U32, +w: U32, +j: Nat, +id: Nat, +bw: U32, +e: U32, +xs: Xs(), +lf: Bool, +t: U32, +y: U32, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +v: Mm.Buffers, +ly: Rt.Layout, +cl: S.Cells, +own: Nat, +n: Re.Nums, +s: S.Space, +ks: Ks.Same(bs, cs), +d: Fa.Decided(k, two, tn, b, vs, bs), +fs: Fa.First(two, b, cs, p, f, w), +bo: Lp.Board(two, 1n+k, b, bw, e, xs, vs, bs), +st: Ld.Stands(k, two, j, id, cs, v, ly, cl), +hd: Lt.Heard, +nw: Lg.Now(hd), +x: U32, +hz: S.Note.is(cs, id, U32.add(2, Me.Bit(b)), Lt.Heard.word(hd)), +hy: S.Note.is(cs, id, U32.add(2, Me.Bit(Bool.not(b))), y), +hl: S.Note.is(cs, id, U32.add(6, Me.Bit(b)), Me.Bit(lf)), +ht: S.Note.is(cs, id, U32.add(6, Me.Bit(Bool.not(b))), t), +hx: S.Note.is(cs, own, U32.add(9, Me.Bit(b)), x), +eq: {U32.is_ne(x, 0) == q : Bool}, o: Owned(k, two, id, own, v, cl, n, s), r: Wa.Reads(k, two, j, cs, v)) -> Ld.Some.reads(k, vs, bs):
  match q o r:
    case True{} Tuple{+ho, Tuple{+so, Tuple{+ne, _}}} Tuple{+sa, Tuple{_, Tuple{+hs, _}}}:
      Ld.rests(k, two, tn, b, p, f, w, j, id, bw, e, xs, sa, lf, t, y, vs, bs, cs, v, ly, cl, ks, d, fs, bo, hs, st, hd, x, own, (hz, (hy, (hl, ht))), ho, hx, so, ne, waits(hd, x, eq))
    case False{} Tuple{+ho, Tuple{+so, Tuple{+ne, _}}} Tuple{+sa, Tuple{+i, Tuple{+hs, +tp}}}:
      Ld.works(k, two, tn, b, p, f, w, j, id, bw, e, xs, sa, lf, t, y, vs, bs, cs, v, ly, cl, ks, d, fs, bo, hs, st, hd, x, own, (hz, (hy, (hl, ht))), ho, hx, so, ne, nw, eq, i, tp)

# There is none
# -------------

def none(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +f: U32, +w: U32, +j: Nat, +id: Nat, +bw: U32, +e: U32, +xs: Xs(), +lf: Bool, +t: U32, +y: U32, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +v: Mm.Buffers, +ly: Rt.Layout, +cl: S.Cells, +ks: Ks.Same(bs, cs), +d: Fa.Decided(k, two, tn, b, vs, bs), +fs: Fa.First(two, b, cs, p, f, w), +bo: Lp.Board(two, 1n+k, b, bw, e, xs, vs, bs), +st: Ld.Stands(k, two, j, id, cs, v, ly, cl), +hz: S.Note.is(cs, id, U32.add(2, Me.Bit(b)), 0), +hy: S.Note.is(cs, id, U32.add(2, Me.Bit(Bool.not(b))), y), +hl: S.Note.is(cs, id, U32.add(6, Me.Bit(b)), Me.Bit(lf)), +ht: S.Note.is(cs, id, U32.add(6, Me.Bit(Bool.not(b))), t), h: Fa.First.word(v)) -> Ld.Some.reads(k, vs, bs):
  match h:
    case Tuple{+sa, +hs}:
      Ld.waits(k, two, tn, b, p, f, w, j, id, bw, e, xs, sa, lf, t, y, vs, bs, cs, v, ly, cl, ks, d, fs, bo, hs, st, (hz, (hy, (hl, ht))))

def word(+cs: Mm.Buffers, +cl: S.Cells, +ly: Rt.Layout, +own: Nat, b: Bool, +so: Gc.Spots.has(N.Cells.notes(cl), own, S.Record.words()), +re: N.Cells.real(ly, cs, cl), +wh: M.Whole(cs, 1)) -> Hp.Ex(U32, x => S.Note.is(cs, own, U32.add(9, Me.Bit(b)), x)):
  match b:
    case True{}:
      Nd.read(ly, cl, cs, own, 6n, 10n, re, wh, so, {==})
    case False{}:
      Nd.read(ly, cl, cs, own, 6n, 9n, re, wh, so, {==})

# There is one
# ------------

def with.word(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +f: U32, +w: U32, +j: Nat, +id: Nat, +bw: U32, +e: U32, +xs: Xs(), +lf: Bool, +t: U32, +y: U32, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +v: Mm.Buffers, +ly: Rt.Layout, +cl: S.Cells, +own: Nat, +n: Re.Nums, +s: S.Space, +ks: Ks.Same(bs, cs), +d: Fa.Decided(k, two, tn, b, vs, bs), +fs: Fa.First(two, b, cs, p, f, w), +bo: Lp.Board(two, 1n+k, b, bw, e, xs, vs, bs), +st: Ld.Stands(k, two, j, id, cs, v, ly, cl), +hd: Lt.Heard, +nw: Lg.Now(hd), +hz: S.Note.is(cs, id, U32.add(2, Me.Bit(b)), Lt.Heard.word(hd)), +hy: S.Note.is(cs, id, U32.add(2, Me.Bit(Bool.not(b))), y), +hl: S.Note.is(cs, id, U32.add(6, Me.Bit(b)), Me.Bit(lf)), +ht: S.Note.is(cs, id, U32.add(6, Me.Bit(Bool.not(b))), t), +o: Owned(k, two, id, own, v, cl, n, s), r: Wa.Reads(k, two, j, cs, v), h: Hp.Ex(U32, x => S.Note.is(cs, own, U32.add(9, Me.Bit(b)), x))) -> Ld.Some.reads(k, vs, bs):
  match h:
    case Tuple{+x, +hx}:
      needed(U32.is_ne(x, 0), k, two, tn, b, p, f, w, j, id, bw, e, xs, lf, t, y, vs, bs, cs, v, ly, cl, own, n, s, ks, d, fs, bo, st, hd, nw, x, hz, hy, hl, ht, hx, {==}, o, r)

def with.result(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +f: U32, +w: U32, +j: Nat, +id: Nat, +bw: U32, +e: U32, +xs: Xs(), +lf: Bool, +t: U32, +y: U32, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +v: Mm.Buffers, +ly: Rt.Layout, +cl: S.Cells, +own: Nat, +n: Re.Nums, +s: S.Space, +ks: Ks.Same(bs, cs), +d: Fa.Decided(k, two, tn, b, vs, bs), +fs: Fa.First(two, b, cs, p, f, w), +bo: Lp.Board(two, 1n+k, b, bw, e, xs, vs, bs), +st: Ld.Stands(k, two, j, id, cs, v, ly, cl), +hd: Lt.Heard, +nw: Lg.Now(hd), +hz: S.Note.is(cs, id, U32.add(2, Me.Bit(b)), Lt.Heard.word(hd)), +hy: S.Note.is(cs, id, U32.add(2, Me.Bit(Bool.not(b))), y), +hl: S.Note.is(cs, id, U32.add(6, Me.Bit(b)), Me.Bit(lf)), +ht: S.Note.is(cs, id, U32.add(6, Me.Bit(Bool.not(b))), t), +o: Owned(k, two, id, own, v, cl, n, s)) -> Ld.Some.reads(k, vs, bs):
  match d st o:
    case Tuple{Tuple{_, Tuple{_, +sm}}, _} Tuple{+vw, Tuple{Tuple{Tuple{+h8, _}, _}, Tuple{+re, Tuple{+wh, _}}}} Tuple{_, Tuple{+so, Tuple{_, Tuple{+es, +rg}}}}:
      with.word(k, two, tn, b, p, f, w, j, id, bw, e, xs, lf, t, y, vs, bs, cs, v, ly, cl, own, n, s, ks, d, fs, bo, st, hd, nw, hz, hy, hl, ht, o, Wa.reads(ly, cl, k, two, j, s, n, cs, v, sm, vw, h8, re, wh, es, rg), word(cs, cl, ly, own, b, so, re, wh))

def pick(hd: Lt.Heard, +k: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +f: U32, +w: U32, +j: Nat, +id: Nat, +bw: U32, +e: U32, +xs: Xs(), +lf: Bool, +t: U32, +y: U32, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +v: Mm.Buffers, +ly: Rt.Layout, +cl: S.Cells, +own: Nat, +n: Re.Nums, +s: S.Space, +ks: Ks.Same(bs, cs), +d: Fa.Decided(k, two, tn, b, vs, bs), +fs: Fa.First(two, b, cs, p, f, w), +bo: Lp.Board(two, 1n+k, b, bw, e, xs, vs, bs), +st: Ld.Stands(k, two, j, id, cs, v, ly, cl), +hz: S.Note.is(cs, id, U32.add(2, Me.Bit(b)), Lt.Heard.word(hd)), +hy: S.Note.is(cs, id, U32.add(2, Me.Bit(Bool.not(b))), y), +hl: S.Note.is(cs, id, U32.add(6, Me.Bit(b)), Me.Bit(lf)), +ht: S.Note.is(cs, id, U32.add(6, Me.Bit(Bool.not(b))), t), +o: Owned(k, two, id, own, v, cl, n, s), +sw: Fa.First.word(v)) -> Ld.Some.reads(k, vs, bs):
  match hd hz:
    case Lt.Heard.none{} +hz:
      none(k, two, tn, b, p, f, w, j, id, bw, e, xs, lf, t, y, vs, bs, cs, v, ly, cl, ks, d, fs, bo, st, hz, hy, hl, ht, sw)
    case Lt.Heard.value{} +hz:
      with.result(k, two, tn, b, p, f, w, j, id, bw, e, xs, lf, t, y, vs, bs, cs, v, ly, cl, own, n, s, ks, d, fs, bo, st, Lt.Heard.value{}, Unit{}, hz, hy, hl, ht, o)
    case Lt.Heard.never{} +hz:
      with.result(k, two, tn, b, p, f, w, j, id, bw, e, xs, lf, t, y, vs, bs, cs, v, ly, cl, own, n, s, ks, d, fs, bo, st, Lt.Heard.never{}, Unit{}, hz, hy, hl, ht, o)

def all(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +f: U32, +w: U32, +j: Nat, +id: Nat, +bw: U32, +e: U32, +xs: Xs(), +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +v: Mm.Buffers, +ly: Rt.Layout, +cl: S.Cells, +own: Nat, +n: Re.Nums, +s: S.Space, +ks: Ks.Same(bs, cs), +d: Fa.Decided(k, two, tn, b, vs, bs), +fs: Fa.First(two, b, cs, p, f, w), +bo: Lp.Board(two, 1n+k, b, bw, e, xs, vs, bs), +st: Ld.Stands(k, two, j, id, cs, v, ly, cl), +o: Owned(k, two, id, own, v, cl, n, s), h: Heard(cs, id, b), g: Ld.Flags(cs, id, b)) -> Ld.Some.reads(k, vs, bs):
  match d st h g:
    case Tuple{Tuple{_, Tuple{_, +sm}}, _} Tuple{+vw, _} Tuple{Tuple{+hd, +hz}, Tuple{+y, +hy}} Tuple{+lf, Tuple{+t, Tuple{+hl, +ht}}}:
      pick(hd, k, two, tn, b, p, f, w, j, id, bw, e, xs, lf, t, y, vs, bs, cs, v, ly, cl, own, n, s, ks, d, fs, bo, st, hz, hy, hl, ht, o, Fa.word(two, 1n+k, cs, v, sm, vw))

# LEMMA. The task is there: the lane has its own work
def works(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +f: U32, +w: U32, +j: Nat, +id: Nat, +bw: U32, +e: U32, +xs: Xs(), +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +v: Mm.Buffers, +ly: Rt.Layout, +cl: S.Cells, +own: Nat, +n: Re.Nums, +s: S.Space, +ks: Ks.Same(bs, cs), +d: Fa.Decided(k, two, tn, b, vs, bs), +fs: Fa.First(two, b, cs, p, f, w), +bo: Lp.Board(two, 1n+k, b, bw, e, xs, vs, bs), +st: Ld.Stands(k, two, j, id, cs, v, ly, cl), +o: Owned(k, two, id, own, v, cl, n, s), h: Heard(cs, id, b)) -> Ld.Some.reads(k, vs, bs):
  match st:
    case Tuple{+vw, Tuple{+le, +more}}:
      all(k, two, tn, b, p, f, w, j, id, bw, e, xs, vs, bs, cs, v, ly, cl, own, n, s, ks, d, fs, bo, (vw, (le, more)), o, h, Ld.flags(two, cs, v, N.Cells.notes(cl), j, id, b, le))

def both(b: Bool, +cs: Mm.Buffers, +id: Nat, h2: S.Note.is(cs, id, 2, 0), h3: S.Note.is(cs, id, 3, 0)) -> Gc.And(S.Note.is(cs, id, U32.add(2, Me.Bit(b)), 0), S.Note.is(cs, id, U32.add(2, Me.Bit(Bool.not(b))), 0)):
  match b:
    case True{}:
      (h3, h2)
    case False{}:
      (h2, h3)

def gone.all(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +f: U32, +w: U32, +j: Nat, +id: Nat, +bw: U32, +e: U32, +xs: Xs(), +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +v: Mm.Buffers, +ly: Rt.Layout, +cl: S.Cells, +ks: Ks.Same(bs, cs), +d: Fa.Decided(k, two, tn, b, vs, bs), +fs: Fa.First(two, b, cs, p, f, w), +bo: Lp.Board(two, 1n+k, b, bw, e, xs, vs, bs), +st: Ld.Stands(k, two, j, id, cs, v, ly, cl), h: Gc.And(S.Note.is(cs, id, U32.add(2, Me.Bit(b)), 0), S.Note.is(cs, id, U32.add(2, Me.Bit(Bool.not(b))), 0)), g: Ld.Flags(cs, id, b)) -> Ld.Some.reads(k, vs, bs):
  match d st h g:
    case Tuple{Tuple{_, Tuple{_, +sm}}, _} Tuple{+vw, _} Tuple{+hz, +hy} Tuple{+lf, Tuple{+t, Tuple{+hl, +ht}}}:
      none(k, two, tn, b, p, f, w, j, id, bw, e, xs, lf, t, 0, vs, bs, cs, v, ly, cl, ks, d, fs, bo, st, hz, hy, hl, ht, Fa.word(two, 1n+k, cs, v, sm, vw))

# LEMMA. The task is not there any more: then there is nothing in the record
def gone(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +f: U32, +w: U32, +j: Nat, +id: Nat, +bw: U32, +e: U32, +xs: Xs(), +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +v: Mm.Buffers, +ly: Rt.Layout, +cl: S.Cells, +ks: Ks.Same(bs, cs), +d: Fa.Decided(k, two, tn, b, vs, bs), +fs: Fa.First(two, b, cs, p, f, w), +bo: Lp.Board(two, 1n+k, b, bw, e, xs, vs, bs), +st: Ld.Stands(k, two, j, id, cs, v, ly, cl), +h2: S.Note.is(cs, id, 2, 0), +h3: S.Note.is(cs, id, 3, 0)) -> Ld.Some.reads(k, vs, bs):
  match st:
    case Tuple{+vw, Tuple{+le, +more}}:
      gone.all(k, two, tn, b, p, f, w, j, id, bw, e, xs, vs, bs, cs, v, ly, cl, ks, d, fs, bo, (vw, (le, more)), both(b, cs, id, h2, h3), Ld.flags(two, cs, v, N.Cells.notes(cl), j, id, b, le))
