# What stays when a lane writes in its control
# ============================================
#
# A list cs of writes to buffer 0, each at a place outside of the words lo to hi: Out(cs, lo, hi). Then all words from lo on and before hi are as they were, and all cells. So the registers of the lane (the words
# before 64), its offers and its own work (words of its links), and what its cells hold are the same after them.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/floats/numbers.bend as Fn
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ./lanes_state.bend as S
import ./lanes_words.bend as Lw
import ./lanes_jumps.bend as J
import ./lanes_watch.bend as Wa
import ./lanes_atop.bend as At

# The cells
# ---------

def Same1(+v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  {Mm.Buffers.at(u, 1) == Mm.Buffers.at(v, 1) : Maybe<&2, Mm.Buffer>}

# no write is to the cells
def None1(cs: St.Stores()) -> Bool:
  match cs:
    case Nil{}:
      True{}
    case Con{St.Store{b, _, _}, rest}:
      Bool.and(Bool.not(U32.is_eq(1, b)), None1(rest))

def same1.one(+v: Mm.Buffers, +b: U32, +i: U32, +x: U32, +u: Mm.Buffers, ne: {U32.is_eq(1, b) == False{} : Bool}, h: W.Changed(v, b, i, x, u)) -> Same1(v, u):
  (+d, (_, (_, +e))) = h
  %e : {Mm.Buffers.at(_, 1) == Mm.Buffers.at(v, 1) : Maybe<&2, Mm.Buffer>}
  W.with.other(v, b, Mm.Buffer.with_word(d, i, Me.Word.of(x)), 1, ne)

def same1(cs: St.Stores(), +v: Mm.Buffers, t: St.There(cs, v), +h: S.Yes(None1(cs))) -> Same1(v, St.After(cs, v)):
  match cs t:
    case Nil{} _:
      {==}
    case Con{St.Store{+b, +i, +x}, +rest} Tuple{+p, +more}:
      +u = St.After(rest, v)
      +w = St.After(Con{St.Store{b, i, x}, rest}, v)
      Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(w, 1), Mm.Buffers.at(u, 1), Mm.Buffers.at(v, 1),
        same1.one(u, b, i, x, w, St.not.false(U32.is_eq(1, b), K.and.l(Bool.not(U32.is_eq(1, b)), None1(rest), h)), W.changed(u, b, i, x, w, St.write(rest, v, b, i, x, more, p))),
        same1(rest, v, more, K.and.r(Bool.not(U32.is_eq(1, b)), None1(rest), h)))

def read1(+v: Mm.Buffers, +u: Mm.Buffers, e: Same1(v, u), +i: U32) -> {Me.Read(u, 1, i) == Me.Read(v, 1, i) : Maybe<&2, U32>}:
  Equal.cong(Maybe<&2, Mm.Buffer>, Maybe<&2, U32>, a => W.Read.at(a, i), Mm.Buffers.at(u, 1), Mm.Buffers.at(v, 1), e)

def has1(+v: Mm.Buffers, +u: Mm.Buffers, +e: Same1(v, u), +n: Lr.Nums, +w: Nt.Wd, +i: Nat, h: Ls.Has(n, w, v, 1, i)) -> Ls.Has(n, w, u, 1, i):
  (+lo, (+hi, (r, (a, b)))) = h
  (lo, (hi, (r, (Equal.trans(Maybe<&2, U32>, Me.Read(u, 1, Ls.At(i)), Me.Read(v, 1, Ls.At(i)), Some{lo}, read1(v, u, e, Ls.At(i)), a),
    Equal.trans(Maybe<&2, U32>, Me.Read(u, 1, U32.add(Ls.At(i), 1)), Me.Read(v, 1, U32.add(Ls.At(i), 1)), Some{hi}, read1(v, u, e, U32.add(Ls.At(i), 1)), b)))))

def words1(ws: List<&2, Nt.Wd>, +v: Mm.Buffers, +u: Mm.Buffers, +e: Same1(v, u), +n: Lr.Nums, +i: Nat, h: Ls.Words(ws, n, v, 1, i)) -> Ls.Words(ws, n, u, 1, i):
  match ws h:
    case Nil{} _:
      Unit{}
    case Con{+w, +rest} Tuple{x, more}:
      (has1(v, u, e, n, w, i, x), words1(rest, v, u, e, n, 1n+i, more))

# LEMMA
def cells(+m: List<&2, Nt.Wd>, +v: Mm.Buffers, +u: Mm.Buffers, +e: Same1(v, u), n: Lr.Nums, +ms: Lw.Marks(), h: Lw.Words(m, n, ms, v, 1, 0n)) -> Lw.Words(m, n, ms, u, 1, 0n):
  words1(m, v, u, e, Lw.Marked(n, ms), 0n, h)

# The words of control
# --------------------

def Fits(+x: Nat) -> Data:
  {N.fits(Nu.n32(), x) == True{} : Bool}

def Out(cs: St.Stores(), +lo: Nat, +hi: Nat) -> Data:
  match cs:
    case Nil{}:
      Unit
    case Con{St.Store{_, +i, _}, rest}:
      Gc.And(Hp.Ex(Nat, x => Gc.And({i == Gr.U(x) : U32}, Gc.And(Fits(x), Gc.Alt(Gc.Le(1n+x, lo), Gc.Le(hi, x))))), Out(rest, lo, hi))

def apart(+x: Nat, +y: Nat, +lo: Nat, +hi: Nat, +fx: Fits(x), +fy: Fits(y), +a: Gc.Le(lo, y), +b: Gc.Le(1n+y, hi), h: Gc.Alt(Gc.Le(1n+x, lo), Gc.Le(hi, x))) -> {U32.is_eq(Gr.U(x), Gr.U(y)) == False{} : Bool}:
  match h:
    case Inl{+c}:
      Equal.trans(Bool, U32.is_eq(Gr.U(x), Gr.U(y)), Nat.is_eq(x, y), False{}, Fn.eq(x, y, fx, fy), K.lt.ne(x, y, K.le.lt(x, y, K.le.trans(1n+x, lo, y, c, a))))
    case Inr{+c}:
      Equal.trans(Bool, U32.is_eq(Gr.U(x), Gr.U(y)), Nat.is_eq(x, y), False{}, Fn.eq(x, y, fx, fy), Wa.ne.above(y, x, K.le.trans(1n+y, hi, x, b, c)))

def and.no(a: Bool) -> {Bool.not(Bool.and(a, False{})) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def not.at(cs: St.Stores(), +y: Nat, +lo: Nat, +hi: Nat, +fy: Fits(y), +a: Gc.Le(lo, y), +b: Gc.Le(1n+y, hi), h: Out(cs, lo, hi)) -> {St.Not(cs, 0, Gr.U(y)) == True{} : Bool}:
  match cs h:
    case Nil{} _:
      {==}
    case Con{St.Store{+c, +i, _}, +rest} Tuple{Tuple{+x, Tuple{+e, Tuple{+fx, o}}}, more}:
      K.and.i(Bool.not(St.Same(c, i, 0, Gr.U(y))), St.Not(rest, 0, Gr.U(y)),
        (%Equal.sym(U32, i, Gr.U(x), e) : {Bool.not(St.Same(c, _, 0, Gr.U(y))) == True{} : Bool}; %Equal.sym(Bool, U32.is_eq(Gr.U(x), Gr.U(y)), False{}, apart(x, y, lo, hi, fx, fy, a, b, o)) : {Bool.not(Bool.and(U32.is_eq(c, 0), _)) == True{} : Bool}; and.no(U32.is_eq(c, 0))),
        not.at(rest, y, lo, hi, fy, a, b, more))

# LEMMA: a word between lo and hi stays
def word(+cs: St.Stores(), +v: Mm.Buffers, +y: Nat, +lo: Nat, +hi: Nat, +x: U32, +t: St.There(cs, v), +o: Out(cs, lo, hi), +fh: Fits(hi), +a: Gc.Le(lo, y), +b: Gc.Le(1n+y, hi), h: {Me.Read(v, 0, Gr.U(y)) == Some{x} : Maybe<&2, U32>}) -> {Me.Read(St.After(cs, v), 0, Gr.U(y)) == Some{x} : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Me.Read(St.After(cs, v), 0, Gr.U(y)), Me.Read(v, 0, Gr.U(y)), Some{x},
    St.kept(cs, v, 0, Gr.U(y), t, not.at(cs, y, lo, hi, N.fits.le(Nu.n32(), y, hi, Wa.before(y, hi, b), fh), a, b, o)), h)

# The links
# ---------

def link.at(+two: Nat, +i: Nat) -> {J.Link.word(two, Gr.U(i)) == Gr.U(Nat.add(Sl.Slice.links(two), i)) : U32}:
  Gr.eq([Sl.Slice.links(two), i], [], Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.n{Li.E.v{1n}}}, Gr.G.n{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, {==})

def link(+cs: St.Stores(), +v: Mm.Buffers, +two: Nat, +i: Nat, +lo: Nat, +hi: Nat, +x: U32, +t: St.There(cs, v), +o: Out(cs, lo, hi), +fh: Fits(hi), +a: Gc.Le(lo, Nat.add(Sl.Slice.links(two), i)), +b: Gc.Le(1n+Nat.add(Sl.Slice.links(two), i), hi), h: S.Link.is(v, two, Gr.U(i), x)) -> S.Link.is(St.After(cs, v), two, Gr.U(i), x):
  %Equal.sym(U32, J.Link.word(two, Gr.U(i)), Gr.U(Nat.add(Sl.Slice.links(two), i)), link.at(two, i)) : {Me.Read(St.After(cs, v), 0, _) == Some{x} : Maybe<&2, U32>}
  word(cs, v, Nat.add(Sl.Slice.links(two), i), lo, hi, x, t, o, fh, a, b, (%link.at(two, i) : {Me.Read(v, 0, _) == Some{x} : Maybe<&2, U32>}; h))

def low(+two: Nat, +i: Nat, +lo: Nat, a: Gc.Le(lo, Nat.add(Sl.Slice.links(two), Nat.add(64n, Nat.double(i))))) -> Gc.Le(lo, Nat.add(Sl.Slice.links(two), Nat.add(64n, Nat.double(1n+i)))):
  K.le.trans(lo, Nat.add(Sl.Slice.links(two), Nat.add(64n, Nat.double(i))), Nat.add(Sl.Slice.links(two), Nat.add(64n, Nat.double(1n+i))), a, Li.le([Sl.Slice.links(two), i], [], Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{64n}, Li.E.d{Li.E.v{1n}}}}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{64n}, Li.E.d{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}}}}, Unit{}, {==}))

def high(+two: Nat, +i: Nat, +c: Nat, +hi: Nat, b: Gc.Le(Nat.add(Sl.Slice.links(two), Nat.add(64n, Nat.double(Nat.add(i, 1n+c)))), hi)) -> Gc.Le(Nat.add(Sl.Slice.links(two), Nat.add(64n, Nat.double(Nat.add(1n+i, c)))), hi):
  %K.add.succ(i, c) : Gc.Le(Nat.add(Sl.Slice.links(two), Nat.add(64n, Nat.double(_))), hi)
  b

def offers.next(+rest: List<&2, S.Entry>, +i: Nat, +u: Mm.Buffers, +two: Nat, h: S.Offers.at(rest, u, two, Gr.U(Nat.add(64n, Nat.double(1n+i))))) -> S.Offers.at(rest, u, two, U32.add(Gr.U(Nat.add(64n, Nat.double(i))), 2)):
  %Equal.sym(U32, U32.add(Gr.U(Nat.add(64n, Nat.double(i))), 2), Gr.U(Nat.add(64n, Nat.double(1n+i))), At.word.next(i)) : S.Offers.at(rest, u, two, _)
  h

def offers.back(+rest: List<&2, S.Entry>, +i: Nat, +u: Mm.Buffers, +two: Nat, h: S.Offers.at(rest, u, two, U32.add(Gr.U(Nat.add(64n, Nat.double(i))), 2))) -> S.Offers.at(rest, u, two, Gr.U(Nat.add(64n, Nat.double(1n+i)))):
  %At.word.next(i) : S.Offers.at(rest, u, two, _)
  h

# the two words of the offer i, with c offers behind it
def two.words(+cs: St.Stores(), +v: Mm.Buffers, +two: Nat, +i: Nat, +c: Nat, +lo: Nat, +hi: Nat, +x: U32, +z: U32, +t: St.There(cs, v), +o: Out(cs, lo, hi), +fh: Fits(hi), +a: Gc.Le(lo, Nat.add(Sl.Slice.links(two), Nat.add(64n, Nat.double(i)))), +b: Gc.Le(Nat.add(Sl.Slice.links(two), Nat.add(64n, Nat.double(Nat.add(i, 1n+c)))), hi),
  hx: S.Link.is(v, two, Gr.U(Nat.add(64n, Nat.double(i))), x), hz: S.Link.is(v, two, U32.inc(Gr.U(Nat.add(64n, Nat.double(i)))), z)) -> Gc.And(S.Link.is(St.After(cs, v), two, Gr.U(Nat.add(64n, Nat.double(i))), x), S.Link.is(St.After(cs, v), two, U32.inc(Gr.U(Nat.add(64n, Nat.double(i)))), z)):
  +e = At.word.first(i)
  +l = Sl.Slice.links(two)
  (link(cs, v, two, Nat.add(64n, Nat.double(i)), lo, hi, x, t, o, fh, a, K.le.trans(1n+Nat.add(l, Nat.add(64n, Nat.double(i))), Nat.add(l, Nat.add(64n, Nat.double(Nat.add(i, 1n+c)))), hi, Li.le([l, i, c], [], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{64n}, Li.E.d{Li.E.v{1n}}}}}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{64n}, Li.E.d{Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.k{1n}, Li.E.v{2n}}}}}}, Unit{}, {==}), b), hx),
    (%Equal.sym(U32, U32.inc(Gr.U(Nat.add(64n, Nat.double(i)))), Gr.U(Nat.add(65n, Nat.double(Nat.add(i, 0n)))), e) : S.Link.is(St.After(cs, v), two, _, z);
      link(cs, v, two, Nat.add(65n, Nat.double(Nat.add(i, 0n))), lo, hi, z, t, o, fh,
        K.le.trans(lo, Nat.add(l, Nat.add(64n, Nat.double(i))), Nat.add(l, Nat.add(65n, Nat.double(Nat.add(i, 0n)))), a, Li.le([l, i], [], Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{64n}, Li.E.d{Li.E.v{1n}}}}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{65n}, Li.E.d{Li.E.a{Li.E.v{1n}, Li.E.k{0n}}}}}, Unit{}, {==})),
        K.le.trans(1n+Nat.add(l, Nat.add(65n, Nat.double(Nat.add(i, 0n)))), Nat.add(l, Nat.add(64n, Nat.double(Nat.add(i, 1n+c)))), hi, Li.le([l, i, c], [], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{65n}, Li.E.d{Li.E.a{Li.E.v{1n}, Li.E.k{0n}}}}}}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{64n}, Li.E.d{Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.k{1n}, Li.E.v{2n}}}}}}, Unit{}, {==}), b),
        (%e : S.Link.is(v, two, _, z); hz))))

# the offers from the number i on
def offers(es: List<&2, S.Entry>, +cs: St.Stores(), +v: Mm.Buffers, +two: Nat, +i: Nat, +lo: Nat, +hi: Nat, +t: St.There(cs, v), +o: Out(cs, lo, hi), +fh: Fits(hi), +a: Gc.Le(lo, Nat.add(Sl.Slice.links(two), Nat.add(64n, Nat.double(i)))), +b: Gc.Le(Nat.add(Sl.Slice.links(two), Nat.add(64n, Nat.double(Nat.add(i, List.length(&2, S.Entry, es))))), hi),
  h: S.Offers.at(es, v, two, Gr.U(Nat.add(64n, Nat.double(i))))) -> S.Offers.at(es, St.After(cs, v), two, Gr.U(Nat.add(64n, Nat.double(i)))):
  match es b h:
    case Nil{} _ _:
      Unit{}
    case Con{S.Entry.closed{_, _}, +rest} +b0 Tuple{Tuple{x, z}, more}:
      (two.words(cs, v, two, i, List.length(&2, S.Entry, rest), lo, hi, 0, 4, t, o, fh, a, b0, x, z), offers.next(rest, i, St.After(cs, v), two, offers(rest, cs, v, two, 1n+i, lo, hi, t, o, fh, low(two, i, lo, a), high(two, i, List.length(&2, S.Entry, rest), hi, b0), offers.back(rest, i, v, two, more))))
    case Con{S.Entry{+id, _, +p, _}, +rest} +b0 Tuple{Tuple{x, z}, more}:
      (two.words(cs, v, two, i, List.length(&2, S.Entry, rest), lo, hi, S.Bytes(id), S.Phase.number(p), t, o, fh, a, b0, x, z), offers.next(rest, i, St.After(cs, v), two, offers(rest, cs, v, two, 1n+i, lo, hi, t, o, fh, low(two, i, lo, a), high(two, i, List.length(&2, S.Entry, rest), hi, b0), offers.back(rest, i, v, two, more))))

# The registers
# -------------

def twice(+i: Nat, +m: Nat, +h: Gc.Le(1n+i, m)) -> Gc.Le(2n+Nat.double(i), Nat.double(m)):
  Li.le([i, m], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{2n}, Li.E.d{Li.E.v{0n}}}, Li.E.d{Li.E.v{1n}}, (h, (h, Unit{})), {==})

def low.has(+cs: St.Stores(), +v: Mm.Buffers, +n: Lr.Nums, +w: Nt.Wd, +i: Nat, +t: St.There(cs, v), +o: Out(cs, 0n, 64n), +hi: Gc.Le(1n+i, 32n), h: Ls.Has(n, w, v, 0, i)) -> Ls.Has(n, w, St.After(cs, v), 0, i):
  (+lo, (+hx, (r, (a, b)))) = h
  +e1 = {Equal.trans(U32, U32.add(Ls.At(i), 1), U32.add(Gr.U(Nat.double(i)), 1), Gr.U(1n+Nat.double(i)), Equal.cong(U32, U32, z => U32.add(z, 1), Ls.At(i), Gr.U(Nat.double(i)), Ls.at.u(i)), Gr.eq([i], [], Gr.G.a{Gr.G.n{Li.E.d{Li.E.v{0n}}}, Gr.G.k{1}}, Gr.G.n{Li.E.a{Li.E.k{1n}, Li.E.d{Li.E.v{0n}}}}, {==})) : {U32.add(Ls.At(i), 1) == Gr.U(1n+Nat.double(i)) : U32}}
  (lo, (hx, (r, (
    (%Equal.sym(U32, Ls.At(i), Gr.U(Nat.double(i)), Ls.at.u(i)) : {Me.Read(St.After(cs, v), 0, _) == Some{lo} : Maybe<&2, U32>};
      word(cs, v, Nat.double(i), 0n, 64n, lo, t, o, {==}, K.le.of_zero(Nat.double(i)), Wa.before(1n+Nat.double(i), 64n, twice(i, 32n, hi)), (%Ls.at.u(i) : {Me.Read(v, 0, _) == Some{lo} : Maybe<&2, U32>}; a))),
    (%Equal.sym(U32, U32.add(Ls.At(i), 1), Gr.U(1n+Nat.double(i)), e1) : {Me.Read(St.After(cs, v), 0, _) == Some{hx} : Maybe<&2, U32>};
      word(cs, v, 1n+Nat.double(i), 0n, 64n, hx, t, o, {==}, K.le.of_zero(1n+Nat.double(i)), twice(i, 32n, hi), (%e1 : {Me.Read(v, 0, _) == Some{hx} : Maybe<&2, U32>}; b)))))))

def low.words(ws: List<&2, Nt.Wd>, +cs: St.Stores(), +v: Mm.Buffers, +n: Lr.Nums, +i: Nat, +t: St.There(cs, v), +o: Out(cs, 0n, 64n), +hi: Gc.Le(Nat.add(List.length(&2, Nt.Wd, ws), i), 32n), h: Ls.Words(ws, n, v, 0, i)) -> Ls.Words(ws, n, St.After(cs, v), 0, i):
  match ws hi h:
    case Nil{} _ _:
      Unit{}
    case Con{+w, +rest} +hi0 Tuple{x, more}:
      +c = List.length(&2, Nt.Wd, rest)
      (low.has(cs, v, n, w, i, t, o, K.le.trans(1n+i, 1n+Nat.add(c, i), 32n, K.le.right(c, i), hi0), x), low.words(rest, cs, v, n, 1n+i, t, o, (%Equal.sym(Nat, Nat.add(c, 1n+i), 1n+Nat.add(c, i), K.add.succ(c, i)) : Gc.Le(_, 32n); hi0), more))

def regs(r: Gc.Regs, +cs: St.Stores(), +v: Mm.Buffers, +n: Lr.Nums, +t: St.There(cs, v), +o: Out(cs, 0n, 64n), h: Ls.Words(Gc.Regs.words(r), n, v, 0, 8n)) -> Ls.Words(Gc.Regs.words(r), n, St.After(cs, v), 0, 8n):
  match r h:
    case Gc.Regs{+a1, +a2, +a3, +a4, +a5, +a6, +a7, +a8} h0:
      low.words(Gc.Regs.words(Gc.Regs{a1, a2, a3, a4, a5, a6, a7, a8}), cs, v, n, 8n, t, o, {==}, h0)

# LEMMA
def space(+cs: St.Stores(), +v: Mm.Buffers, +n: Lr.Nums, s: S.Space, +t: St.There(cs, v), +o: Out(cs, 0n, 64n), h: S.Space.at(n, v, s)) -> S.Space.at(n, St.After(cs, v), s):
  match s h:
    case S.Space{+start, +lim, +base, +old, +r, _} Tuple{a, Tuple{b, Tuple{c, Tuple{d, Tuple{f, g}}}}}:
      (regs(r, cs, v, n, t, o, a), (low.has(cs, v, n, Nt.Wd.adr{start}, 20n, t, o, {==}, b), (low.has(cs, v, n, Nt.Wd.adr{old}, 21n, t, o, {==}, c), (low.has(cs, v, n, Nt.Wd.num{0n}, 22n, t, o, {==}, d), (low.has(cs, v, n, Nt.Wd.adr{lim}, 25n, t, o, {==}, f), low.has(cs, v, n, Nt.Wd.adr{base}, 27n, t, o, {==}, g))))))
