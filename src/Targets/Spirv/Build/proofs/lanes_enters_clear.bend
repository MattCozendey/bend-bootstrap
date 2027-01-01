import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../tuning.bend as Tune
import ../../Code/impl.bend as Cd
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/group.bend as Sl
import ../../Link/proofs/frames.bend as Fr
import ../../Link/proofs/state.bend as Ls
import ../../../../Shared/proofs/lin.bend as Li
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_jumps.bend as J
import ./lanes_steps.bend as T
import ./lanes_watch.bend as Wa
import ./lanes_topped.bend as Td2
import ./lanes_enter.bend as E
import ./lanes_enter_first.bend as Ef
import ./lanes_enter_numbers.bend as En
import ./lanes_enter_control.bend as Ec1
import ./lanes_enter_places.bend as Pl
import ./lanes_enter_begins.bend as Eb0
import ./lanes_enter_join.bend as Ej
import ./lanes_fresh_code.bend as Fc
import ./lanes_begin.bend as Be
import ./lanes_again.bend as Ag
import ./lanes_enters_made.bend as Md

# The clear words of a helper stay clear when it takes an offer
# =============================================================
#
# No write of the pass, from the start of its memory to the watched frames, is to a word of Md.Clear. They are to registers of the lane, to its links and to the frame of its call.

# the words of Md.Clear
def Ns() -> List<&2, Nat>:
  [57n, 64n, 65n, 32n, 33n, 34n, 35n, 36n, 37n, 38n, 39n]

def Off(ns: List<&2, Nat>, +j: U32) -> Bool:
  match ns:
    case Nil{}:
      True{}
    case Con{n, rest}:
      Bool.and(Bool.not(U32.is_eq(j, Gr.U(n))), Off(rest, j))

def Lows(ns: List<&2, Nat>) -> Bool:
  match ns:
    case Nil{}:
      True{}
    case Con{n, rest}:
      Bool.and(Nat.is_le(1n+n, 66n), Lows(rest))

def one(+j: Nat, +n: Nat, +f: Ec1.Fits(j), +h: Gc.Le(66n, j), +l: Gc.Le(1n+n, 66n)) -> {Bool.not(U32.is_eq(Gr.U(j), Gr.U(n))) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(Gr.U(j), Gr.U(n)), False{}, Ec1.place.ne(Gr.U(j), n, 1n+n, n, Nu.fits.le(Nm.n32(), n, 66n, K.le.trans(n, 1n+n, 66n, K.le.right(1n, n), l), {==}), K.le.refl(n), K.le.refl(1n+n), (j, ({==}, (f, Inl{K.le.trans(1n+n, 66n, j, l, h)}))))) : {Bool.not(_) == True{} : Bool}
  {==}

# a word behind them all
def far.of(ns: List<&2, Nat>, +j: Nat, +f: Ec1.Fits(j), +h: Gc.Le(66n, j), +l: {Lows(ns) == True{} : Bool}) -> {Off(ns, Gr.U(j)) == True{} : Bool}:
  match ns:
    case Nil{}:
      {==}
    case Con{+n, +rest}:
      K.and.i(Bool.not(U32.is_eq(Gr.U(j), Gr.U(n))), Off(rest, Gr.U(j)), one(j, n, f, h, K.and.l(Nat.is_le(1n+n, 66n), Lows(rest), l)), far.of(rest, j, f, h, K.and.r(Nat.is_le(1n+n, 66n), Lows(rest), l)))

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def far(+j: Nat, +f: Ec1.Fits(j), +h: Gc.Le(66n, j)) -> Yes(Off(Ns(), Gr.U(j))):
  far.of(Ns(), j, f, h, {==})

# a link of the slice
def link(+two: Nat, +i: Nat, +f30: {Nu.fits(Nm.n30(), Nat.add(128n, Sl.Slice.links(two))) == True{} : Bool}, +le: Gc.Le(1n+i, 128n)) -> Yes(Off(Ns(), U32.add(Gr.U(Sl.Slice.links(two)), Gr.U(i)))):
  +a = Sl.Slice.links(two)
  %Equal.sym(U32, U32.add(Gr.U(a), Gr.U(i)), Gr.U(Nat.add(a, i)), Pl.link(a, i)) : Yes(Off(Ns(), _))
  far(Nat.add(a, i), Pl.link.fits(a, i, le, f30), K.le.trans(66n, a, Nat.add(a, i), {==}, K.le.add(a, i)))

# a word of the frame of the call
def frame(+two: Nat, +top: Nat, +j: Nat, +h: Ej.Top(two, top), +lj: Gc.Le(1n+j, 4n), +f30: {Nu.fits(Nm.n30(), Nat.add(128n, Sl.Slice.links(two))) == True{} : Bool}) -> Yes(Off(Ns(), U32.add(Ls.At(Fr.Fp(1n, top, False{})), Gr.U(j)))):
  (+e, +ht) = h
  +d = Nat.double(Fr.Fp(1n, top, False{}))
  +x = Nat.add(d, j)
  +w = {(%Equal.sym(Nat, two, Nat.double(top), e) : Gc.Le(Nat.add(4n, d), Sl.Slice.links(_)); Pl.wide(top, ht)) : Gc.Le(Nat.add(4n, d), Sl.Slice.links(two))}
  +le = {Li.le([d, j, Sl.Slice.links(two)], [Li.Two{Li.E.a{Li.E.k{4n}, Li.E.v{0n}}, Li.E.v{2n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.k{4n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.a{Li.E.k{128n}, Li.E.v{2n}}, (w, (lj, Unit{})), {==}) : Gc.Le(1n+x, Nat.add(128n, Sl.Slice.links(two)))}
  %Equal.sym(U32, U32.add(Ls.At(Fr.Fp(1n, top, False{})), Gr.U(j)), Gr.U(x), Pl.local(Fr.Fp(1n, top, False{}), j)) : Yes(Off(Ns(), _))
  far(x, Ec1.fits.in(Sl.Slice.links(two), x, le, f30), {==})

# The lists of writes
# -------------------

def All(cs: St.Stores()) -> Data:
  match cs:
    case Nil{}:
      Unit
    case Con{St.Store{b, j, _}, rest}:
      Gc.And(Yes(Bool.or(Bool.not(U32.is_eq(b, 0)), Off(Ns(), j))), All(rest))

def Has(ns: List<&2, Nat>, +i: U32) -> Bool:
  match ns:
    case Nil{}:
      False{}
    case Con{n, rest}:
      Bool.or(U32.is_eq(Gr.U(n), i), Has(rest, i))

def not.eq(b: Bool, h: Yes(Bool.not(b))) -> {b == False{} : Bool}:
  match b:
    case True{}:
      K.ff({True{} == False{} : Bool}, h)
    case False{}:
      {==}

def off.if(q: Bool, +n: Nat, +rest: List<&2, Nat>, +j: U32, +i: U32, +e: {U32.is_eq(Gr.U(n), i) == q : Bool}, m: {Bool.or(q, Has(rest, i)) == True{} : Bool}, +h: Yes(Bool.and(Bool.not(U32.is_eq(j, Gr.U(n))), Off(rest, j))), ih: @_: {Has(rest, i) == True{} : Bool} -> {U32.is_eq(j, i) == False{} : Bool}) -> {U32.is_eq(j, i) == False{} : Bool}:
  match q:
    case True{}:
      %Q.eq.of(Gr.U(n), i, e) : {U32.is_eq(j, _) == False{} : Bool}
      not.eq(U32.is_eq(j, Gr.U(n)), K.and.l(Bool.not(U32.is_eq(j, Gr.U(n))), Off(rest, j), h))
    case False{}:
      ih(m)

def off(ns: List<&2, Nat>, +j: U32, +i: U32, m: {Has(ns, i) == True{} : Bool}, +h: Yes(Off(ns, j))) -> {U32.is_eq(j, i) == False{} : Bool}:
  match ns:
    case Nil{}:
      K.ff({U32.is_eq(j, i) == False{} : Bool}, m)
    case Con{+n, +rest}:
      off.if(U32.is_eq(Gr.U(n), i), n, rest, j, i, {==}, m, h, g => off(rest, j, i, g, K.and.r(Bool.not(U32.is_eq(j, Gr.U(n))), Off(rest, j), h)))

def same.if(q: Bool, +j: U32, +i: U32, h: Yes(Bool.or(Bool.not(q), Off(Ns(), j))), +m: {Has(Ns(), i) == True{} : Bool}) -> Yes(Bool.not(Bool.and(q, U32.is_eq(j, i)))):
  match q:
    case True{}:
      %Equal.sym(Bool, U32.is_eq(j, i), False{}, off(Ns(), j, i, m, h)) : Yes(Bool.not(_))
      {==}
    case False{}:
      {==}

def not(cs: St.Stores(), +i: U32, +m: {Has(Ns(), i) == True{} : Bool}, h: All(cs)) -> Yes(St.Not(cs, 0, i)):
  match cs h:
    case Nil{} _:
      {==}
    case Con{St.Store{+b, +j, _}, +rest} Tuple{a, more}:
      K.and.i(Bool.not(St.Same(b, j, 0, i)), St.Not(rest, 0, i), same.if(U32.is_eq(b, 0), j, i, a, m), not(rest, i, m, more))

def word(+cs: St.Stores(), +v: Mm.Buffers, +i: U32, +t: St.There(cs, v), +h: All(cs), +m: {Has(Ns(), i) == True{} : Bool}, c: S.Control.is(v, i, 0)) -> S.Control.is(St.After(cs, v), i, 0):
  Equal.trans(Maybe<&2, U32>, Me.Read(St.After(cs, v), 0, i), Me.Read(v, 0, i), Some{0}, St.kept(cs, v, 0, i, t, not(cs, i, m, h)), c)

# LEMMA
def after(+cs: St.Stores(), +v: Mm.Buffers, +t: St.There(cs, v), +h: All(cs), c: Md.Clear(v)) -> Md.Clear(St.After(cs, v)):
  (a, ((b0, b1), (((c2, c3), (c4, c5)), ((c6, c7), (c8, c9))))) = c
  (word(cs, v, 57, t, h, {==}, a), ((word(cs, v, 64, t, h, {==}, b0), word(cs, v, 65, t, h, {==}, b1)), (((word(cs, v, 32, t, h, {==}, c2), word(cs, v, 33, t, h, {==}, c3)), (word(cs, v, 34, t, h, {==}, c4), word(cs, v, 35, t, h, {==}, c5))),
    ((word(cs, v, 36, t, h, {==}, c6), word(cs, v, 37, t, h, {==}, c7)), (word(cs, v, 38, t, h, {==}, c8), word(cs, v, 39, t, h, {==}, c9))))))

# a list of words of control
def Each(js: List<&2, U32>) -> Data:
  match js:
    case Nil{}:
      Unit
    case Con{j, rest}:
      Gc.And(Yes(Off(Ns(), j)), Each(rest))

def each.in(js: List<&2, U32>, +i: U32, m: J.Word.in(js, i), h: Each(js)) -> Yes(Off(Ns(), i)):
  match js m h:
    case Nil{} e _:
      Empty.absurd(Yes(Off(Ns(), i)), e)
    case Con{+j, _} Inl{e} Tuple{a, _}:
      %Equal.sym(U32, i, j, e) : Yes(Off(Ns(), _))
      a
    case Con{_, +rest} Inr{e} Tuple{_, r}:
      each.in(rest, i, e, r)

def all.one(+b: U32, +i: U32, +js: List<&2, U32>, +ks: List<&2, U32>, h: Each(js), g: Gc.Alt(Gc.And({b == 0 : U32}, J.Word.in(js, i)), Gc.And({b == 1 : U32}, J.Word.in(ks, i)))) -> Yes(Bool.or(Bool.not(U32.is_eq(b, 0)), Off(Ns(), i))):
  match g:
    case Inl{Tuple{e, m}}:
      %Equal.sym(U32, b, 0, e) : Yes(Bool.or(Bool.not(U32.is_eq(_, 0)), Off(Ns(), i)))
      each.in(js, i, m, h)
    case Inr{Tuple{e, _}}:
      %Equal.sym(U32, b, 1, e) : Yes(Bool.or(Bool.not(U32.is_eq(_, 0)), Off(Ns(), i)))
      {==}

def all.of(cs: St.Stores(), +js: List<&2, U32>, +ks: List<&2, U32>, +h: Each(js), g: J.Stores.in(cs, js, ks)) -> All(cs):
  match cs g:
    case Nil{} _:
      Unit{}
    case Con{St.Store{+b, +i, _}, +rest} Tuple{a, more}:
      (all.one(b, i, js, ks, h, a), all.of(rest, js, ks, h, more))

# LEMMA: as J.Writes says it
def writes(+v: Mm.Buffers, +u: Mm.Buffers, +js: List<&2, U32>, +ks: List<&2, U32>, +h: Each(js), w: J.Writes(v, u, js, ks), c: Md.Clear(v)) -> Md.Clear(u):
  (+cs, (+e, (+t, g))) = w
  %Equal.sym(Mm.Buffers, u, St.After(cs, v), e) : Md.Clear(_)
  after(cs, v, t, all.of(cs, js, ks, h, g), c)

# The pass
# --------

def named(+v: Mm.Buffers, +two: Nat, +id: Nat, +sz: Eb0.Sized(v, two), c: Md.Clear(v)) -> Md.Clear(E.Named(v, two, id)):
  (+f, _) = sz
  writes(v, E.Named(v, two, id), [J.Link.word(two, G.At.own())], Nil{}, (link(two, 102n, f, {==}), Unit{}), Ej.own.writes(v, two, id, sz), c)

def cleaned(+two: Nat, +a: Nat, +b: Nat, +c: Nat, +f: {Nu.fits(Nm.n30(), Nat.add(128n, Sl.Slice.links(two))) == True{} : Bool}) -> All(Be.Cleaned(a, b, c, Eb0.Rel(two))):
  ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (link(two, 97n, f, {==}), (link(two, 96n, f, {==}), ({==}, ({==}, Unit{}))))))))))))

def again(+i: Nat, +p: U32, +c: U32, +two: Nat, +start: Nat, +lim: Nat, +old: Nat, +v: Mm.Buffers, +sz: Eb0.Sized(v, two), h: Md.Clear(v)) -> Md.Clear(Ej.Again(i, p, c, two, start, lim, old, v)):
  (+f, _) = sz
  +lo = Cd.Low8(En.Place(i, p, c))
  +pc = Gr.U(N.Piece.pages(c))
  +t = {Eb0.ended(v, two, lo, pc, sz) : St.There(Ag.Ended(lo, pc), v)}
  +v1 = St.After(Ag.Ended(lo, pc), v)
  after(Be.Cleaned(start, lim, old, Eb0.Rel(two)), v1, Eb0.cleaned(v1, two, start, lim, old, Eb0.sized(Ag.Ended(lo, pc), v, two, t, sz)), cleaned(two, start, lim, old, f), after(Ag.Ended(lo, pc), v, t, ({==}, Unit{}), h))

def fresh(+i: Nat, +p: U32, +c: U32, +two: Nat, +e: U32, +v: Mm.Buffers, +q: Nat, +sz: Eb0.Sized(v, two), +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +le: Td2.Long(Ef.Head(En.Place(i, p, c)), q), h: Md.Clear(v)) -> Md.Clear(Ej.Fresh(i, p, c, two, e, v)):
  (+f, _) = sz
  +y = Tune.layout()
  +b = En.Place(i, p, c)
  +pc = Gr.U(N.Piece.pages(c))
  +cs = Fc.Freshed(Cd.Low8(b), pc, Eb0.Rel(two), e)
  +t = {Eb0.freshed(v, two, b, pc, e, q, sz, fq, pg, le) : St.There(cs, v)}
  +v1 = Be.Placed(b, pc, Eb0.Rel(two), e, v)
  +a1 = Nat.add(Rt.Layout.start(y), b)
  +a2 = Nat.add(Eb0.Upto(), b)
  +a3 = Nat.add(Nat.add(Eb0.Nurs(), Rt.Layout.start(y)), b)
  after(Be.Cleaned(a1, a2, a3, Eb0.Rel(two)), v1, Eb0.cleaned(v1, two, a1, a2, a3, Eb0.sized(cs, v, two, t, sz)), cleaned(two, a1, a2, a3, f), after(cs, v, t, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (link(two, 86n, f, {==}), Unit{})))))))), h))

def rest(+two: Nat, +top: Nat, +h: Ej.Top(two, top), +f: {Nu.fits(Nm.n30(), Nat.add(128n, Sl.Slice.links(two))) == True{} : Bool}) -> Each(E.Rest.links(two, top)):
  +t = Ls.At(Fr.Fp(1n, top, False{}))
  (link(two, 17n, f, {==}), (link(two, 64n, f, {==}), (link(two, 65n, f, {==}), ((%Gr.zero(t) : Yes(Off(Ns(), _)); frame(two, top, 0n, h, {==}, f)), (frame(two, top, 1n, h, {==}, f), (frame(two, top, 2n, h, {==}, f), (frame(two, top, 3n, h, {==}, f), Unit{})))))))

# LEMMA: from the start of its memory to the end of the pass
def pass(+two: Nat, +top: Nat, +u1: Mm.Buffers, +u: Mm.Buffers, +y: Mm.Buffers, +s: S.Space, +sz: Eb0.Sized(u1, two), +h: Ej.Top(two, top), a: J.Writes(u1, u, E.Rest.links(two, top), [J.Root(s, 0n), U32.inc(J.Root(s, 0n))]), b: J.Writes(u, y, Nil{}, J.Top.words(s)), c: Md.Clear(u1)) -> Md.Clear(y):
  (+f, _) = sz
  writes(u, y, Nil{}, J.Top.words(s), Unit{}, b, writes(u1, u, E.Rest.links(two, top), [J.Root(s, 0n), U32.inc(J.Root(s, 0n))], rest(two, top, h, f), a, c))

# the same, from the clause of the state (Fc.Helper)
def of(+v: Mm.Buffers, c: Fc.Clear(v)) -> Md.Clear(v):
  (a, (b, (d, (k2, (k3, (k4, (k5, (k6, (k7, (k8, k9)))))))))) = c
  (a, ((b, d), (((k2, k3), (k4, k5)), ((k6, k7), (k8, k9)))))

def back(+v: Mm.Buffers, c: Md.Clear(v)) -> Fc.Clear(v):
  (a, ((b, d), (((k2, k3), (k4, k5)), ((k6, k7), (k8, k9))))) = c
  (a, (b, (d, (k2, (k3, (k4, (k5, (k6, (k7, (k8, k9))))))))))
