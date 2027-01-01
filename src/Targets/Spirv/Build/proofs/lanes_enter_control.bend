# The words of control that Enter does not touch
# ==============================================
#
# A place in control is a number of 32 bits. Writes that are all outside of the numbers from lo on, before hi, change no word there, and none of another buffer.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/floats/numbers.bend as Fn
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/frames.bend as Fr
import ./lanes_state.bend as S
import ./lanes_words.bend as Lw
import ./lanes_watch.bend as Wa

def Fits(+n: Nat) -> Data:
  {N.fits(Nu.n32(), n) == True{} : Bool}

# Outside
# -------

# i is a place outside of the numbers from lo on, before hi
def Place(+i: U32, +lo: Nat, +hi: Nat) -> Data:
  Hp.Ex(Nat, j => Gc.And({i == Gr.U(j) : U32}, Gc.And(Fits(j), Gc.Alt(Gc.Le(hi, j), Gc.Le(1n+j, lo)))))

def Out(cs: St.Stores(), +lo: Nat, +hi: Nat) -> Data:
  match cs:
    case Nil{}:
      Unit
    case Con{St.Store{b, i, _}, rest}:
      Gc.And(Gc.And({b == 0 : U32}, Place(i, lo, hi)), Out(rest, lo, hi))

def place.ne(+i: U32, +lo: Nat, +hi: Nat, +k: Nat, +fk: Fits(k), +a: Gc.Le(lo, k), +b: Gc.Le(1n+k, hi), h: Place(i, lo, hi)) -> {U32.is_eq(i, Gr.U(k)) == False{} : Bool}:
  match h:
    case Tuple{+j, Tuple{e, Tuple{f, Inl{c}}}}:
      %Equal.sym(U32, i, Gr.U(j), e) : {U32.is_eq(_, Gr.U(k)) == False{} : Bool}
      Equal.trans(Bool, U32.is_eq(Gr.U(j), Gr.U(k)), Nat.is_eq(j, k), False{}, Fn.eq(j, k, f, fk), Wa.ne.above(k, j, K.le.trans(1n+k, hi, j, b, c)))
    case Tuple{+j, Tuple{e, Tuple{f, Inr{c}}}}:
      %Equal.sym(U32, i, Gr.U(j), e) : {U32.is_eq(_, Gr.U(k)) == False{} : Bool}
      Equal.trans(Bool, U32.is_eq(Gr.U(j), Gr.U(k)), Nat.is_eq(j, k), False{}, Fn.eq(j, k, f, fk), K.lt.ne(j, k, K.le.lt(j, k, K.le.trans(1n+j, lo, k, c, a))))

def not.one(q: Bool, +p: Bool, +m: Bool, h: {q == False{} : Bool}, g: {m == True{} : Bool}) -> {Bool.and(Bool.not(Bool.and(p, q)), m) == True{} : Bool}:
  match q:
    case True{}:
      K.ft({Bool.and(Bool.not(Bool.and(p, True{})), m) == True{} : Bool}, h)
    case False{}:
      %Equal.sym(Bool, Bool.and(p, False{}), False{}, Wa.and.no(p)) : {Bool.and(Bool.not(_), m) == True{} : Bool}
      g

def not(cs: St.Stores(), +lo: Nat, +hi: Nat, +c: U32, +k: Nat, +fk: Fits(k), +a: Gc.Le(lo, k), +b: Gc.Le(1n+k, hi), h: Out(cs, lo, hi)) -> {St.Not(cs, c, Gr.U(k)) == True{} : Bool}:
  match cs h:
    case Nil{} _:
      {==}
    case Con{St.Store{+d, +i, _}, +rest} Tuple{Tuple{_, p}, more}:
      not.one(U32.is_eq(i, Gr.U(k)), U32.is_eq(d, c), St.Not(rest, c, Gr.U(k)), place.ne(i, lo, hi, k, fk, a, b, p), not(rest, lo, hi, c, k, fk, a, b, more))

def read(+cs: St.Stores(), +v: Mm.Buffers, +lo: Nat, +hi: Nat, +k: Nat, +fk: Fits(k), +a: Gc.Le(lo, k), +b: Gc.Le(1n+k, hi), h: Out(cs, lo, hi), t: St.There(cs, v)) -> {Me.Read(St.After(cs, v), 0, Gr.U(k)) == Me.Read(v, 0, Gr.U(k)) : Maybe<&2, U32>}:
  St.kept(cs, v, 0, Gr.U(k), t, not(cs, lo, hi, 0, k, fk, a, b, h))

# The other buffers
# -----------------

def zero.one(c: U32, +i: U32, +j: U32, +m: Bool, h: {U32.is_eq(0, c) == False{} : Bool}, g: {m == True{} : Bool}) -> {Bool.and(Bool.not(Bool.and(U32.is_eq(0, c), U32.is_eq(i, j))), m) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(0, c), False{}, h) : {Bool.and(Bool.not(Bool.and(_, U32.is_eq(i, j))), m) == True{} : Bool}
  g

def zero.not(cs: St.Stores(), +lo: Nat, +hi: Nat, +c: U32, +k: U32, +ne: {U32.is_eq(0, c) == False{} : Bool}, h: Out(cs, lo, hi)) -> {St.Not(cs, c, k) == True{} : Bool}:
  match cs h:
    case Nil{} _:
      {==}
    case Con{St.Store{+d, +i, _}, +rest} Tuple{Tuple{e, _}, more}:
      %Equal.sym(U32, d, 0, e) : {Bool.and(Bool.not(Bool.and(U32.is_eq(_, c), U32.is_eq(i, k))), St.Not(rest, c, k)) == True{} : Bool}
      zero.one(c, i, k, St.Not(rest, c, k), ne, zero.not(rest, lo, hi, c, k, ne, more))

def cell(+cs: St.Stores(), +v: Mm.Buffers, +lo: Nat, +hi: Nat, +k: U32, h: Out(cs, lo, hi), t: St.There(cs, v)) -> {Me.Read(St.After(cs, v), 1, k) == Me.Read(v, 1, k) : Maybe<&2, U32>}:
  St.kept(cs, v, 1, k, t, zero.not(cs, lo, hi, 1, k, {==}, h))

# LEMMA: the memory is the same after writes to control
def cells(ws: List<&2, Nt.Wd>, +n: Lr.Nums, +ms: Lw.Marks(), +cs: St.Stores(), +v: Mm.Buffers, +lo: Nat, +hi: Nat, +i: Nat, +o: Out(cs, lo, hi), +t: St.There(cs, v), h: Lw.Words(ws, n, ms, v, 1, i)) -> Lw.Words(ws, n, ms, St.After(cs, v), 1, i):
  match ws h:
    case Nil{} _:
      Unit{}
    case Con{_, +rest} Tuple{Tuple{+x, Tuple{+y, Tuple{r, Tuple{a, b}}}}, more}:
      ((x, (y, (r, (Equal.trans(Maybe<&2, U32>, Me.Read(St.After(cs, v), 1, Ls.At(i)), Me.Read(v, 1, Ls.At(i)), Some{x}, cell(cs, v, lo, hi, Ls.At(i), o, t), a),
        Equal.trans(Maybe<&2, U32>, Me.Read(St.After(cs, v), 1, U32.add(Ls.At(i), 1)), Me.Read(v, 1, U32.add(Ls.At(i), 1)), Some{y}, cell(cs, v, lo, hi, U32.add(Ls.At(i), 1), o, t), b))))),
        cells(rest, n, ms, cs, v, lo, hi, 1n+i, o, t, more))

def pages(+cs: St.Stores(), +v: Mm.Buffers, +q: Nat, t: St.There(cs, v), h: Wa.Pages(v, q)) -> Wa.Pages(St.After(cs, v), q):
  Equal.trans(Maybe<&2, U32>, W.Size(St.After(cs, v), 1), W.Size(v, 1), Some{U32.mul(U32.from_nat(q), 16384)}, St.after.size(cs, v, 1, t), h)

# The registers of the lane
# -------------------------

def fits64(+k: Nat, h: Gc.Le(k, 64n)) -> Fits(k):
  N.fits.le(Nu.n32(), k, 64n, h, {==})

def one(+i: Nat) -> {U32.add(Ls.At(i), 1) == Gr.U(1n+Nat.double(i)) : U32}:
  %Equal.sym(U32, Ls.At(i), Gr.U(Nat.double(i)), Ls.at.u(i)) : {U32.add(_, 1) == Gr.U(1n+Nat.double(i)) : U32}
  Gr.eq([i], [], Gr.G.a{Gr.G.n{Li.E.d{Li.E.v{0n}}}, Gr.G.k{1}}, Gr.G.n{Li.E.a{Li.E.k{1n}, Li.E.d{Li.E.v{0n}}}}, {==})

# two halves of a word before the word 32
def halves(+i: Nat, +le: Gc.Le(1n+i, 32n)) -> Gc.Le(2n+Nat.double(i), 64n):
  Li.le([i], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{32n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{32n}}], Li.E.a{Li.E.k{2n}, Li.E.d{Li.E.v{0n}}}, Li.E.k{64n}, (le, (le, Unit{})), {==})

def first.at(+cs: St.Stores(), +v: Mm.Buffers, +k: Nat, +l: Gc.Le(1n+k, 64n), +o: Out(cs, 0n, 64n), +t: St.There(cs, v)) -> {Me.Read(St.After(cs, v), 0, Gr.U(k)) == Me.Read(v, 0, Gr.U(k)) : Maybe<&2, U32>}:
  read(cs, v, 0n, 64n, k, fits64(k, Wa.before(k, 64n, l)), K.le.of_zero(k), l, o, t)

def first(+cs: St.Stores(), +v: Mm.Buffers, +i: Nat, +le: Gc.Le(1n+i, 32n), +o: Out(cs, 0n, 64n), +t: St.There(cs, v)) -> {Me.Read(St.After(cs, v), 0, Ls.At(i)) == Me.Read(v, 0, Ls.At(i)) : Maybe<&2, U32>}:
  %Equal.sym(U32, Ls.At(i), Gr.U(Nat.double(i)), Ls.at.u(i)) : {Me.Read(St.After(cs, v), 0, _) == Me.Read(v, 0, _) : Maybe<&2, U32>}
  first.at(cs, v, Nat.double(i), Wa.before(1n+Nat.double(i), 64n, halves(i, le)), o, t)

def second(+cs: St.Stores(), +v: Mm.Buffers, +i: Nat, +le: Gc.Le(1n+i, 32n), +o: Out(cs, 0n, 64n), +t: St.There(cs, v)) -> {Me.Read(St.After(cs, v), 0, U32.add(Ls.At(i), 1)) == Me.Read(v, 0, U32.add(Ls.At(i), 1)) : Maybe<&2, U32>}:
  %Equal.sym(U32, U32.add(Ls.At(i), 1), Gr.U(1n+Nat.double(i)), one(i)) : {Me.Read(St.After(cs, v), 0, _) == Me.Read(v, 0, _) : Maybe<&2, U32>}
  first.at(cs, v, 1n+Nat.double(i), halves(i, le), o, t)

def has(+n: Lr.Nums, +w: Nt.Wd, +cs: St.Stores(), +v: Mm.Buffers, +i: Nat, +le: Gc.Le(1n+i, 32n), +o: Out(cs, 0n, 64n), +t: St.There(cs, v), h: Ls.Has(n, w, v, 0, i)) -> Ls.Has(n, w, St.After(cs, v), 0, i):
  (+lo, (+hi, (r, (a, b)))) = h
  (lo, (hi, (r, (Equal.trans(Maybe<&2, U32>, Me.Read(St.After(cs, v), 0, Ls.At(i)), Me.Read(v, 0, Ls.At(i)), Some{lo}, first(cs, v, i, le, o, t), a),
    Equal.trans(Maybe<&2, U32>, Me.Read(St.After(cs, v), 0, U32.add(Ls.At(i), 1)), Me.Read(v, 0, U32.add(Ls.At(i), 1)), Some{hi}, second(cs, v, i, le, o, t), b)))))

def regs(+n: Lr.Nums, r: Gc.Regs, +cs: St.Stores(), +v: Mm.Buffers, +o: Out(cs, 0n, 64n), +t: St.There(cs, v), h: Ls.Words(Gc.Regs.words(r), n, v, 0, 8n)) -> Ls.Words(Gc.Regs.words(r), n, St.After(cs, v), 0, 8n):
  match r h:
    case Gc.Regs{+hp, +lim, +from, +to, +top, +full, +end, +next} Tuple{a, Tuple{b, Tuple{c, Tuple{d, Tuple{e, Tuple{f, Tuple{g, Tuple{i, _}}}}}}}}:
      (has(n, Nt.Wd.adr{hp}, cs, v, 8n, {==}, o, t, a), (has(n, Nt.Wd.adr{lim}, cs, v, 9n, {==}, o, t, b), (has(n, from, cs, v, 10n, {==}, o, t, c), (has(n, to, cs, v, 11n, {==}, o, t, d),
        (has(n, Nt.Wd.adr{top}, cs, v, 12n, {==}, o, t, e), (has(n, Nt.Wd.adr{full}, cs, v, 13n, {==}, o, t, f), (has(n, Nt.Wd.adr{end}, cs, v, 14n, {==}, o, t, g), (has(n, next, cs, v, 15n, {==}, o, t, i), Unit{}))))))))

# LEMMA: the memory of the lane is the same after writes behind the word 64
def space(+n: Lr.Nums, s: S.Space, +cs: St.Stores(), +v: Mm.Buffers, +o: Out(cs, 0n, 64n), +t: St.There(cs, v), h: S.Space.at(n, v, s)) -> S.Space.at(n, St.After(cs, v), s):
  match s h:
    case S.Space{+start, +lim, +base, +old, +r, _} Tuple{a, Tuple{b, Tuple{c, Tuple{d, Tuple{f, g}}}}}:
      (regs(n, r, cs, v, o, t, a), (has(n, Nt.Wd.adr{start}, cs, v, 20n, {==}, o, t, b), (has(n, Nt.Wd.adr{old}, cs, v, 21n, {==}, o, t, c), (has(n, Nt.Wd.num{0n}, cs, v, 22n, {==}, o, t, d),
        (has(n, Nt.Wd.adr{lim}, cs, v, 25n, {==}, o, t, f), has(n, Nt.Wd.adr{base}, cs, v, 27n, {==}, o, t, g))))))

# The slice
# ---------

# the control words are those of a slice with links from the word a on
def Size(+v: Mm.Buffers, +a: Nat) -> Data:
  Gc.And({N.fits(Nu.n30(), Nat.add(128n, a)) == True{} : Bool}, {W.Size(v, 0) == Some{Gr.U(Nat.add(128n, a))} : Maybe<&2, U32>})

def fits.in(+a: Nat, +j: Nat, le: Gc.Le(1n+j, Nat.add(128n, a)), +f: {N.fits(Nu.n30(), Nat.add(128n, a)) == True{} : Bool}) -> Fits(j):
  Fn.small(Nu.n30(), j, {==}, N.fits.le(Nu.n30(), j, Nat.add(128n, a), Wa.before(j, Nat.add(128n, a), le), f))

# LEMMA: a word before the end of the slice can be written
def in.slice(+v: Mm.Buffers, +a: Nat, +j: Nat, +le: Gc.Le(1n+j, Nat.add(128n, a)), h: Size(v, a)) -> W.In(v, 0, Gr.U(j)):
  (+f, +e) = h
  +z = Nat.add(128n, a)
  (Gr.U(z), (e, K.and.i(U32.is_lt(Gr.U(j), 1073741824), U32.is_lt(Gr.U(j), Gr.U(z)), Fr.lt.pow30(j, N.fits.le(Nu.n30(), j, z, Wa.before(j, z, le), f)), Fn.lt.yes(j, z, fits.in(a, j, le, f), Fn.small(Nu.n30(), z, {==}, f), le))))
