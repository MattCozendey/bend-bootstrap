# A lane enters: the words that nothing after Begin writes
# ========================================================
#
# The call of the lane asks for the status (the word 0), and for where the old space ends, which the word 28 of 64 bits says again (the words 56 and 57). Begin writes the words 42 and 56 with one value. LEMMA left: at the end of the pass they have it.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Link/proofs/rel.bend as Lr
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

import ../../Machine/proofs/writes.bend as W
import ./lanes_clean_code.bend as Cc
import ./lanes_enters_clear.bend as Le

def Mu() -> Data:
  Maybe<&2, U32>

# before Begin
def Before(+v: Mm.Buffers) -> Data:
  Gc.And(S.Control.is(v, 0, 0), S.Control.is(v, 43, 0))

def Left(+v: Mm.Buffers) -> Data:
  Gc.And(Before(v), Hp.Ex(U32, x => Gc.And(S.Control.is(v, 42, x), S.Control.is(v, 56, x))))

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# Begin
# -----

def stays(+cs: St.Stores(), +v: Mm.Buffers, +i: U32, +x: U32, +t: St.There(cs, v), +n: Yes(St.Not(cs, 0, i)), h: S.Control.is(v, i, x)) -> S.Control.is(St.After(cs, v), i, x):
  Equal.trans(Mu(), Me.Read(St.After(cs, v), 0, i), Me.Read(v, 0, i), Some{x}, St.kept(cs, v, 0, i, t, n), h)

def far(+v: Mm.Buffers, +two: Nat, +i: Nat, +sz: Eb0.Sized(v, two), +le: Gc.Le(1n+i, 128n)) -> {U32.is_le(64, U32.add(Eb0.Rel(two), Gr.U(i))) == True{} : Bool}:
  Eb0.far(v, two, i, sz, le)

def cleaned(+two: Nat, +a: Nat, +b: Nat, +c: Nat, +v: Mm.Buffers, +sz: Eb0.Sized(v, two), +t: St.There(Be.Cleaned(a, b, c, Eb0.Rel(two)), v), h: Before(v)) -> Left(St.After(Be.Cleaned(a, b, c, Eb0.Rel(two)), v)):
  (h0, h43) = h
  +cs = {Be.Cleaned(a, b, c, Eb0.Rel(two)) : St.Stores()}
  +f1 = {far(v, two, 97n, sz, {==}) : {U32.is_le(64, U32.add(Eb0.Rel(two), G.At.copy())) == True{} : Bool}}
  +f2 = {far(v, two, 96n, sz, {==}) : {U32.is_le(64, U32.add(Eb0.Rel(two), G.At.follow())) == True{} : Bool}}
  ((stays(cs, v, 0, 0, t, Cc.cleaned.not(Cd.Low8(a), Cd.Low8(b), Cd.Low8(c), Eb0.Rel(two), 0, f1, f2, {==}, {==}, {==}), h0),
    stays(cs, v, 43, 0, t, Cc.cleaned.not(Cd.Low8(a), Cd.Low8(b), Cd.Low8(c), Eb0.Rel(two), 43, f1, f2, {==}, {==}, {==}), h43)),
    (Cd.Low8(c), (Cc.now(cs, v, 42, Cd.Low8(c), t, {==}), Cc.now(cs, v, 56, Cd.Low8(c), t, {==}))))

def before(+cs: St.Stores(), +v: Mm.Buffers, +t: St.There(cs, v), +a: Yes(St.Not(cs, 0, 0)), +b: Yes(St.Not(cs, 0, 43)), h: Before(v)) -> Before(St.After(cs, v)):
  (h0, h43) = h
  (stays(cs, v, 0, 0, t, a, h0), stays(cs, v, 43, 0, t, b, h43))

def again(+i: Nat, +p: U32, +c: U32, +two: Nat, +start: Nat, +lim: Nat, +old: Nat, +v: Mm.Buffers, +sz: Eb0.Sized(v, two), h: Before(v)) -> Left(Ej.Again(i, p, c, two, start, lim, old, v)):
  +lo = Cd.Low8(En.Place(i, p, c))
  +pc = Gr.U(N.Piece.pages(c))
  +t = {Eb0.ended(v, two, lo, pc, sz) : St.There(Ag.Ended(lo, pc), v)}
  +v1 = St.After(Ag.Ended(lo, pc), v)
  +s1 = {Eb0.sized(Ag.Ended(lo, pc), v, two, t, sz) : Eb0.Sized(v1, two)}
  cleaned(two, start, lim, old, v1, s1, Eb0.cleaned(v1, two, start, lim, old, s1), before(Ag.Ended(lo, pc), v, t, {==}, {==}, h))

# a link is none of the first 66 words
def link.no(+two: Nat, +i: Nat, +k: Nat, +f30: {Nu.fits(Nm.n30(), Nat.add(128n, Sl.Slice.links(two))) == True{} : Bool}, +le: Gc.Le(1n+i, 128n), +l: Gc.Le(1n+k, 66n)) -> Yes(Bool.not(U32.is_eq(U32.add(Gr.U(Sl.Slice.links(two)), Gr.U(i)), Gr.U(k)))):
  +a = Sl.Slice.links(two)
  %Equal.sym(U32, U32.add(Gr.U(a), Gr.U(i)), Gr.U(Nat.add(a, i)), Pl.link(a, i)) : Yes(Bool.not(U32.is_eq(_, Gr.U(k))))
  Le.one(Nat.add(a, i), k, Pl.link.fits(a, i, le, f30), K.le.trans(66n, a, Nat.add(a, i), {==}, K.le.add(a, i)), l)

def one.more(+a: Bool, +b: Bool, h: Yes(a), k: Yes(b)) -> Yes(Bool.and(a, b)):
  K.and.i(a, b, h, k)

def freshed.not(+lo: U32, +pc: U32, +e: U32, +two: Nat, +k: Nat, +f30: {Nu.fits(Nm.n30(), Nat.add(128n, Sl.Slice.links(two))) == True{} : Bool}, +l: Gc.Le(1n+k, 66n), a: Yes(St.Not([St.Store{0, 28, 0}, St.Store{0, 50, 0}, St.Store{0, 42, 0}, St.Store{1, Fc.Bells.place(lo), 0}, St.Store{1, Fc.Count.place(lo), 0}, St.Store{0, 54, 0}, St.Store{0, 40, 0}], 0, Gr.U(k)))) ->
  Yes(St.Not(Fc.Freshed(lo, pc, Eb0.Rel(two), e), 0, Gr.U(k))):
  +q = {link.no(two, 86n, k, f30, {==}, l) : Yes(Bool.not(U32.is_eq(U32.add(Gr.U(Sl.Slice.links(two)), Gr.U(86n)), Gr.U(k))))}
  %Equal.sym(Bool, Bool.not(U32.is_eq(U32.add(Gr.U(Sl.Slice.links(two)), Gr.U(86n)), Gr.U(k))), True{}, q) :
    Yes(Bool.and(Bool.not(U32.is_eq(28, Gr.U(k))), Bool.and(Bool.not(U32.is_eq(50, Gr.U(k))), Bool.and(Bool.not(U32.is_eq(42, Gr.U(k))), Bool.and(Bool.not(False{}), Bool.and(Bool.not(False{}), Bool.and(Bool.not(U32.is_eq(54, Gr.U(k))), Bool.and(Bool.not(U32.is_eq(40, Gr.U(k))), Bool.and(_, True{})))))))))
  a

def fresh(+i: Nat, +p: U32, +c: U32, +two: Nat, +e: U32, +v: Mm.Buffers, +q: Nat, +sz: Eb0.Sized(v, two), +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +le: Td2.Long(Ef.Head(En.Place(i, p, c)), q), h: Before(v)) -> Left(Ej.Fresh(i, p, c, two, e, v)):
  (+f, +wf) = sz
  +y = Tune.layout()
  +b = En.Place(i, p, c)
  +pc = Gr.U(N.Piece.pages(c))
  +cs = {Fc.Freshed(Cd.Low8(b), pc, Eb0.Rel(two), e) : St.Stores()}
  +t = {Eb0.freshed(v, two, b, pc, e, q, (f, wf), fq, pg, le) : St.There(cs, v)}
  +v1 = Be.Placed(b, pc, Eb0.Rel(two), e, v)
  +a1 = Nat.add(Rt.Layout.start(y), b)
  +a2 = Nat.add(Eb0.Upto(), b)
  +a3 = Nat.add(Nat.add(Eb0.Nurs(), Rt.Layout.start(y)), b)
  +s1 = {Eb0.sized(cs, v, two, t, (f, wf)) : Eb0.Sized(v1, two)}
  cleaned(two, a1, a2, a3, v1, s1, Eb0.cleaned(v1, two, a1, a2, a3, s1), before(cs, v, t, freshed.not(Cd.Low8(b), pc, e, two, 0n, f, {==}, {==}), freshed.not(Cd.Low8(b), pc, e, two, 43n, f, {==}, {==}), h))

# The rest of the pass
# --------------------

def frame.no(+two: Nat, +top: Nat, +j: Nat, +k: Nat, +h: Ej.Top(two, top), +lj: Gc.Le(1n+j, 4n), +f30: {Nu.fits(Nm.n30(), Nat.add(128n, Sl.Slice.links(two))) == True{} : Bool}, +l: Gc.Le(1n+k, 66n)) -> Yes(Bool.not(U32.is_eq(U32.add(Ls.At(Fr.Fp(1n, top, False{})), Gr.U(j)), Gr.U(k)))):
  (+e, +ht) = h
  +d = Nat.double(Fr.Fp(1n, top, False{}))
  +x = Nat.add(d, j)
  +w = {(%Equal.sym(Nat, two, Nat.double(top), e) : Gc.Le(Nat.add(4n, d), Sl.Slice.links(_)); Pl.wide(top, ht)) : Gc.Le(Nat.add(4n, d), Sl.Slice.links(two))}
  +le = {Li.le([d, j, Sl.Slice.links(two)], [Li.Two{Li.E.a{Li.E.k{4n}, Li.E.v{0n}}, Li.E.v{2n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.k{4n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.a{Li.E.k{128n}, Li.E.v{2n}}, (w, (lj, Unit{})), {==}) : Gc.Le(1n+x, Nat.add(128n, Sl.Slice.links(two)))}
  %Equal.sym(U32, U32.add(Ls.At(Fr.Fp(1n, top, False{})), Gr.U(j)), Gr.U(x), Pl.local(Fr.Fp(1n, top, False{}), j)) : Yes(Bool.not(U32.is_eq(_, Gr.U(k))))
  Le.one(x, k, Ec1.fits.in(Sl.Slice.links(two), x, le, f30), {==}, l)

def miss(+two: Nat, +top: Nat, +k: Nat, +h: Ej.Top(two, top), +f: {Nu.fits(Nm.n30(), Nat.add(128n, Sl.Slice.links(two))) == True{} : Bool}, +l: Gc.Le(1n+k, 66n)) -> Yes(T.Miss(E.Rest.links(two, top), Gr.U(k))):
  +t = Ls.At(Fr.Fp(1n, top, False{}))
  +a = Gr.U(Sl.Slice.links(two))
  +n4 = Bool.not(U32.is_eq(t, Gr.U(k)))
  +n5 = Bool.not(U32.is_eq(U32.add(t, 1), Gr.U(k)))
  +n6 = Bool.not(U32.is_eq(U32.add(t, 2), Gr.U(k)))
  +n7 = Bool.not(U32.is_eq(U32.add(t, 3), Gr.U(k)))
  +r7 = {one.more(n7, True{}, frame.no(two, top, 3n, k, h, {==}, f, l), {==}) : Yes(Bool.and(n7, True{}))}
  +r6 = {one.more(n6, Bool.and(n7, True{}), frame.no(two, top, 2n, k, h, {==}, f, l), r7) : Yes(Bool.and(n6, Bool.and(n7, True{})))}
  +r5 = {one.more(n5, Bool.and(n6, Bool.and(n7, True{})), frame.no(two, top, 1n, k, h, {==}, f, l), r6) : Yes(Bool.and(n5, Bool.and(n6, Bool.and(n7, True{}))))}
  +r4 = {one.more(n4, Bool.and(n5, Bool.and(n6, Bool.and(n7, True{}))), (%Gr.zero(t) : Yes(Bool.not(U32.is_eq(_, Gr.U(k)))); frame.no(two, top, 0n, k, h, {==}, f, l)), r5) : Yes(Bool.and(n4, Bool.and(n5, Bool.and(n6, Bool.and(n7, True{})))))}
  +m3 = Bool.not(U32.is_eq(U32.add(a, Gr.U(65n)), Gr.U(k)))
  +m2 = Bool.not(U32.is_eq(U32.add(a, Gr.U(64n)), Gr.U(k)))
  +m1 = Bool.not(U32.is_eq(U32.add(a, Gr.U(17n)), Gr.U(k)))
  +q = Bool.and(n4, Bool.and(n5, Bool.and(n6, Bool.and(n7, True{}))))
  one.more(m1, Bool.and(m2, Bool.and(m3, q)), link.no(two, 17n, k, f, {==}, l), one.more(m2, Bool.and(m3, q), link.no(two, 64n, k, f, {==}, l), one.more(m3, q, link.no(two, 65n, k, f, {==}, l), r4)))

def word(+two: Nat, +top: Nat, +u1: Mm.Buffers, +u: Mm.Buffers, +y: Mm.Buffers, +s: S.Space, +f: {Nu.fits(Nm.n30(), Nat.add(128n, Sl.Slice.links(two))) == True{} : Bool}, +h: Ej.Top(two, top), +a: J.Writes(u1, u, E.Rest.links(two, top), [J.Root(s, 0n), U32.inc(J.Root(s, 0n))]), +b: J.Writes(u, y, Nil{}, J.Top.words(s)), +k: Nat, +l: Gc.Le(1n+k, 66n), +x: U32, c: S.Control.is(u1, Gr.U(k), x)) -> S.Control.is(y, Gr.U(k), x):
  K.trans3(Mu(), Me.Read(y, 0, Gr.U(k)), Me.Read(u, 0, Gr.U(k)), Me.Read(u1, 0, Gr.U(k)), Some{x}, T.stay(u, y, Nil{}, J.Top.words(s), 0, Gr.U(k), ({==}, {==}), b),
    T.stay(u1, u, E.Rest.links(two, top), [J.Root(s, 0n), U32.inc(J.Root(s, 0n))], 0, Gr.U(k), (miss(two, top, k, h, f, l), {==}), a), c)

# LEMMA
def left(+two: Nat, +top: Nat, +u1: Mm.Buffers, +u: Mm.Buffers, +y: Mm.Buffers, +s: S.Space, +sz: Eb0.Sized(u1, two), +h: Ej.Top(two, top), +a: J.Writes(u1, u, E.Rest.links(two, top), [J.Root(s, 0n), U32.inc(J.Root(s, 0n))]), +b: J.Writes(u, y, Nil{}, J.Top.words(s)), c: Left(u1)) -> Left(y):
  (+f, _) = sz
  ((c0, c43), (+x, (c42, c56))) = c
  ((word(two, top, u1, u, y, s, f, h, a, b, 0n, {==}, 0, c0), word(two, top, u1, u, y, s, f, h, a, b, 43n, {==}, 0, c43)), (x, (word(two, top, u1, u, y, s, f, h, a, b, 42n, {==}, x, c42), word(two, top, u1, u, y, s, f, h, a, b, 56n, {==}, x, c56))))

# Where the old space ends
# ------------------------

def old.of(+n: Lr.Nums, +w: Nt.Wd, +v: Mm.Buffers, +z: S.Control.is(v, 57, 0), c: Left(v), h: Ls.Has(n, w, v, 0, 21n)) -> Ls.Has(n, w, v, 0, 28n):
  ((_, c43), (+x, (c42, c56))) = c
  (+lo, (+hi, (r, (a, b)))) = h
  (lo, (hi, (r, (Equal.trans(Mu(), Me.Read(v, 0, 56), Some{x}, Some{lo}, c56, Equal.trans(Mu(), Some{x}, Me.Read(v, 0, 42), Some{lo}, Equal.sym(Mu(), Me.Read(v, 0, 42), Some{x}, c42), a)),
    Equal.trans(Mu(), Me.Read(v, 0, 57), Some{0}, Some{hi}, z, Equal.trans(Mu(), Some{0}, Me.Read(v, 0, 43), Some{hi}, Equal.sym(Mu(), Me.Read(v, 0, 43), Some{0}, c43), b))))))
