# The first lane's walk has the host's answer as one more step
# ===========================================================
#
# w is where the walk ended, and g = Ghost(x, t, w, d, e) of ./lanes_grow_ghost.bend has the answer: k pages of the buffer a. LAW puts: this is a break that a walk may have (Break.puts of ./lanes_now.bend), and LAW served: it is the first lane's host.
# d, e: the memory of w, and that of the first lane after the answer.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/u32.bend as Uu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/numop.bend as Qn
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/shared/tree.bend as Mt
import ../../Model/proofs/up.bend as Up
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Link/proofs/refs.bend as Rf
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_sees.bend as Se
import ./lanes_host.bend as H
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ./lanes_follow_hat.bend as Fh
import ./lanes_grow.bend as Q
import ./lanes_grow_over.bend as Ov
import ./lanes_grow_ghost.bend as Gh

def MB() -> Data:
  Maybe<&2, Mm.Buffer>

def Mu() -> Data:
  Maybe<&2, U32>

def Act(+a: U32, +k: U32) -> H.Act:
  H.Act.more{a, k}

def G(+a: U32, +k: U32, +t: Nat, +w: Mm.Buffers, +d: Mm.Buffer, +e: Mm.Buffer) -> Mm.Buffers:
  Gh.Ghost(Act(a, k), t, w, d, e)

# The words of control
# --------------------

def nat.of(+p: Nat, +fp: S.Yes(Nu.fits(Nm.n32(), p))) -> {U32.to_nat(Gr.U(p)) == p : Nat}:
  %Nu.u32.from(p) : {U32.to_nat(_) == p : Nat}
  Uu.to.from(p, fp)

def low(+p: Nat, +q: Nat, +n: U32, +fp: S.Yes(Nu.fits(Nm.n32(), p)), +fq: S.Yes(Nu.fits(Nm.n32(), q)), +le: Gc.Le(p, q), +h: S.Yes(U32.is_lt(Gr.U(q), n))) -> S.Yes(U32.is_lt(Gr.U(p), n)):
  +hq = {(%nat.of(q, fq) : S.Yes(Nat.is_lt(_, U32.to_nat(n))); %Na.lt.to(Gr.U(q), n) : S.Yes(_); h) : S.Yes(Nat.is_lt(q, U32.to_nat(n)))}
  %Equal.sym(Bool, U32.is_lt(Gr.U(p), n), Nat.is_lt(U32.to_nat(Gr.U(p)), U32.to_nat(n)), Na.lt.to(Gr.U(p), n)) : S.Yes(_)
  %Equal.sym(Nat, U32.to_nat(Gr.U(p)), p, nat.of(p, fp)) : S.Yes(Nat.is_lt(_, U32.to_nat(n)))
  K.le.lt.lt(p, q, U32.to_nat(n), le, hq)

# w has the word p, and so each word before it
def has.le(+v: Mm.Buffers, +p: Nat, +q: Nat, +fp: S.Yes(Nu.fits(Nm.n32(), p)), +fq: S.Yes(Nu.fits(Nm.n32(), q)), +le: Gc.Le(p, q), h: H.Has(v, Gr.U(q))) -> H.Has(v, Gr.U(p)):
  match h:
    case Tuple{+d, Tuple{+e, +y}}:
      +n = Mm.Buffer.size(d)
      +a = {K.and.l(U32.is_lt(Gr.U(q), 1073741824), U32.is_lt(Gr.U(q), n), y) : S.Yes(U32.is_lt(Gr.U(q), 1073741824))}
      +b = {K.and.r(U32.is_lt(Gr.U(q), 1073741824), U32.is_lt(Gr.U(q), n), y) : S.Yes(U32.is_lt(Gr.U(q), n))}
      (d, (e, K.and.i(U32.is_lt(Gr.U(p), 1073741824), U32.is_lt(Gr.U(p), n), low(p, q, 1073741824, fp, fq, le, a), low(p, q, n, fp, fq, le, b))))

def other(+a: U32, +k: U32, +t: Nat, +w: Mm.Buffers, +d: Mm.Buffer, +e: Mm.Buffer, +j: U32) -> {Me.Read(G(a, k, t, w, d, e), 0, j) == Me.Read(Gh.Five(Act(a, k), t, w), 0, j) : Mu()}:
  Equal.cong(MB(), Mu(), m => W.Read.at(m, j), Mm.Buffers.at(G(a, k, t, w, d, e), 0), Mm.Buffers.at(Gh.Five(Act(a, k), t, w), 0), Gh.at.five(Act(a, k), t, w, d, e, 0, {==}))

def upper(+a: U32, +k: U32, +t: Nat, +w: Mm.Buffers, +d: Mm.Buffer, +e: Mm.Buffer, +j: U32, +h5: H.No(U32.is_eq(j, 5))) -> {Me.Read(G(a, k, t, w, d, e), 0, j) == Me.Read(Gh.Up(Act(a, k), t, w), 0, j) : Mu()}:
  Equal.trans(Mu(), Me.Read(G(a, k, t, w, d, e), 0, j), Me.Read(Gh.Five(Act(a, k), t, w), 0, j), Me.Read(Gh.Up(Act(a, k), t, w), 0, j), other(a, k, t, w, d, e, j), H.put.other(Gh.Up(Act(a, k), t, w), 5, 0, j, h5))

def after(+a: U32, +k: U32, +t: Nat, +w: Mm.Buffers, +d: Mm.Buffer, +e: Mm.Buffer, +j: U32, +h5: H.No(U32.is_eq(j, 5)), +fj: Q.Free(j), +f: H.Fine(w, Act(a, k))) -> {Me.Read(G(a, k, t, w, d, e), 0, j) == Me.Read(H.To(w, Act(a, k), t), 0, j) : Mu()}:
  Equal.trans(Mu(), Me.Read(G(a, k, t, w, d, e), 0, j), Me.Read(Gh.Up(Act(a, k), t, w), 0, j), Me.Read(H.To(w, Act(a, k), t), 0, j), upper(a, k, t, w, d, e, j, h5), Q.say.word(Act(a, k), w, H.To(w, Act(a, k), t), j, f, fj))

# the host writes none of these
def Clear(+j: U32) -> Data:
  Gc.And(H.Far(j), Gc.And(H.No(U32.is_eq(j, 5)), Q.Free(j)))

# LEMMA: the other words stay
def stays(+a: U32, +k: U32, +t: Nat, +w: Mm.Buffers, +d: Mm.Buffer, +e: Mm.Buffer, +j: U32, c: Clear(j), +f: H.Fine(w, Act(a, k))) -> N.Word.stays(w, G(a, k, t, w, d, e), j):
  match c:
    case Tuple{+hj, Tuple{+h5, +fj}}:
      Equal.trans(Mu(), Me.Read(G(a, k, t, w, d, e), 0, j), Me.Read(H.To(w, Act(a, k), t), 0, j), Me.Read(w, 0, j), after(a, k, t, w, d, e, j, h5, fj, f), H.to.word(w, Act(a, k), t, j, hj, f))

def done.has(+a: U32, +k: U32, +w: Mm.Buffers, +j: U32, +f: H.Fine(w, Act(a, k)), h: H.Has(w, j)) -> H.Has(H.Done(w, Act(a, k)), j):
  H.done.has(w, Act(a, k), j, f, h)

def to.has(+a: U32, +k: U32, +t: Nat, +w: Mm.Buffers, +j: U32, +f: H.Fine(w, Act(a, k)), h: H.Has(w, j)) -> H.Has(H.To(w, Act(a, k), t), j):
  H.put.has(Sv.Spirv.with_control(H.Done(w, Act(a, k)), 0, 0), 2, U32.from_nat(t), j, H.put.has(H.Done(w, Act(a, k)), 0, 0, j, done.has(a, k, w, j, f, h)))

# LEMMA: nobody asks now
def zero(+a: U32, +k: U32, +t: Nat, +w: Mm.Buffers, +d: Mm.Buffer, +e: Mm.Buffer, +f: H.Fine(w, Act(a, k)), h: H.Has(w, 0)) -> S.Control.is(G(a, k, t, w, d, e), 0, 0):
  +c = {H.Done(w, Act(a, k)) : Mm.Buffers}
  Equal.trans(Mu(), Me.Read(G(a, k, t, w, d, e), 0, 0), Me.Read(H.To(w, Act(a, k), t), 0, 0), Some{0}, after(a, k, t, w, d, e, 0, {==}, ({==}, {==}), f),
    Equal.trans(Mu(), Me.Read(H.To(w, Act(a, k), t), 0, 0), Me.Read(Sv.Spirv.with_control(c, 0, 0), 0, 0), Some{0}, H.put.other(Sv.Spirv.with_control(c, 0, 0), 2, U32.from_nat(t), 0, {==}), H.put.there(c, 0, 0, done.has(a, k, w, 0, f, h))))

def to.four(+a: U32, +k: U32, +t: Nat, +w: Mm.Buffers, +pa: H.Place(a), h: H.Has(w, 4)) -> S.Control.is(H.To(w, Act(a, k), t), 4, k):
  Equal.trans(Mu(), Me.Read(H.To(w, Act(a, k), t), 0, 4), Me.Read(H.Done(w, Act(a, k)), 0, 4), Some{k}, Q.four.done(w, Act(a, k), t), H.put.there(H.Grown(w, a, k), 4, k, H.grown.has(w, a, k, pa, 4, h)))

# LEMMA: the word 4 has the answer
def four(+a: U32, +k: U32, +t: Nat, +w: Mm.Buffers, +d: Mm.Buffer, +e: Mm.Buffer, +pa: H.Place(a), +f: H.Fine(w, Act(a, k)), h: H.Has(w, 4)) -> S.Control.is(G(a, k, t, w, d, e), 4, k):
  Equal.trans(Mu(), Me.Read(G(a, k, t, w, d, e), 0, 4), Me.Read(H.To(w, Act(a, k), t), 0, 4), Some{k}, after(a, k, t, w, d, e, 4, {==}, ({==}, {==}), f), to.four(a, k, t, w, pa, h))

def up.has(+a: U32, +k: U32, +t: Nat, +w: Mm.Buffers, +j: U32, +f: H.Fine(w, Act(a, k)), h: H.Has(w, j)) -> H.Has(Gh.Up(Act(a, k), t, w), j):
  H.put.has(H.To(w, Act(a, k), t), N.Served.count(a), k, j, to.has(a, k, t, w, j, f, h))

def five(+a: U32, +k: U32, +t: Nat, +w: Mm.Buffers, +d: Mm.Buffer, +e: Mm.Buffer, +f: H.Fine(w, Act(a, k)), h: H.Has(w, 5)) -> S.Control.is(G(a, k, t, w, d, e), 5, 0):
  Equal.trans(Mu(), Me.Read(G(a, k, t, w, d, e), 0, 5), Me.Read(Gh.Five(Act(a, k), t, w), 0, 5), Some{0}, other(a, k, t, w, d, e, 5), H.put.there(Gh.Up(Act(a, k), t, w), 5, 0, up.has(a, k, t, w, 5, f, h)))

def count.five(+a: U32, pa: H.Place(a)) -> H.No(U32.is_eq(N.Served.count(a), 5)):
  match pa:
    case Inl{x}:
      %Equal.sym(U32, a, 1, x) : H.No(U32.is_eq(N.Served.count(_), 5))
      {==}
    case Inr{x}:
      %Equal.sym(U32, a, 2, x) : H.No(U32.is_eq(N.Served.count(_), 5))
      {==}

def count.has(+w: Mm.Buffers, +a: U32, pa: H.Place(a), +h: H.Has(w, 38)) -> H.Has(w, N.Served.count(a)):
  match pa:
    case Inl{x}:
      %Equal.sym(U32, a, 1, x) : H.Has(w, N.Served.count(_))
      has.le(w, 34n, 38n, {==}, {==}, {==}, h)
    case Inr{x}:
      %Equal.sym(U32, a, 2, x) : H.Has(w, N.Served.count(_))
      h

# LEMMA: the first lane wrote the count
def count(+a: U32, +k: U32, +t: Nat, +w: Mm.Buffers, +d: Mm.Buffer, +e: Mm.Buffer, +pa: H.Place(a), +f: H.Fine(w, Act(a, k)), h: H.Has(w, 38)) -> S.Control.is(G(a, k, t, w, d, e), N.Served.count(a), k):
  Equal.trans(Mu(), Me.Read(G(a, k, t, w, d, e), 0, N.Served.count(a)), Me.Read(Gh.Up(Act(a, k), t, w), 0, N.Served.count(a)), Some{k}, upper(a, k, t, w, d, e, N.Served.count(a), count.five(a, pa)),
    H.put.there(H.To(w, Act(a, k), t), N.Served.count(a), k, to.has(a, k, t, w, N.Served.count(a), f, count.has(w, a, pa, h))))

# and the other count stays
def memory.count(+k: U32, +t: Nat, +w: Mm.Buffers, +d: Mm.Buffer, +e: Mm.Buffer, +f: H.Fine(w, Act(2, k))) -> N.Word.stays(w, G(2, k, t, w, d, e), 34):
  Equal.trans(Mu(), Me.Read(G(2, k, t, w, d, e), 0, 34), Me.Read(Gh.Up(Act(2, k), t, w), 0, 34), Me.Read(w, 0, 34), upper(2, k, t, w, d, e, 34, {==}),
    Equal.trans(Mu(), Me.Read(Gh.Up(Act(2, k), t, w), 0, 34), Me.Read(H.To(w, Act(2, k), t), 0, 34), Me.Read(w, 0, 34), H.put.other(H.To(w, Act(2, k), t), 38, k, 34, {==}), H.to.word(w, Act(2, k), t, 34, ({==}, ({==}, {==})), f)))

def arrays.count(+k: U32, +t: Nat, +w: Mm.Buffers, +d: Mm.Buffer, +e: Mm.Buffer, +f: H.Fine(w, Act(1, k))) -> N.Word.stays(w, G(1, k, t, w, d, e), 38):
  Equal.trans(Mu(), Me.Read(G(1, k, t, w, d, e), 0, 38), Me.Read(Gh.Up(Act(1, k), t, w), 0, 38), Me.Read(w, 0, 38), upper(1, k, t, w, d, e, 38, {==}),
    Equal.trans(Mu(), Me.Read(Gh.Up(Act(1, k), t, w), 0, 38), Me.Read(H.To(w, Act(1, k), t), 0, 38), Me.Read(w, 0, 38), H.put.other(H.To(w, Act(1, k), t), 34, k, 38, {==}), H.to.word(w, Act(1, k), t, 38, ({==}, ({==}, {==})), f)))

def clear(+p: Nat, +fp: S.Yes(Nu.fits(Nm.n32(), p)), +lt: S.Yes(Nat.is_lt(5n, p)), +n4: {Nat.is_eq(p, 34n) == False{} : Bool}, +n8: {Nat.is_eq(p, 38n) == False{} : Bool}) -> Clear(Gr.U(p)):
  (H.far(p, fp, K.le.lt.lt(4n, 5n, p, {==}, lt)), (Q.eq.word(p, 5n, fp, {==}, M.ne.gt(p, 5n, K.lt.le(5n, p, lt))), (Q.eq.word(p, 34n, fp, {==}, n4), Q.eq.word(p, 38n, fp, {==}, n8))))

def words(n: Nat, +i: Nat, +a: U32, +k: U32, +t: Nat, +w: Mm.Buffers, +d: Mm.Buffer, +e: Mm.Buffer, +hi: S.Yes(Nat.is_lt(5n, i)), +fits: S.Yes(Nu.fits(Nm.n32(), Nat.add(i, n))), +o4: Se.Out(i, n, 34n), +o8: Se.Out(i, n, 38n), +f: H.Fine(w, Act(a, k))) -> S.Words.both(n, w, 0, i, G(a, k, t, w, d, e), 0, i):
  match n o4 o8:
    case 0n _ _:
      Unit{}
    case 1n++p +o4 +o8:
      +fp = {Nu.fits.le(Nm.n32(), Nat.add(i, p), Nat.add(i, 1n+p), K.le.mono(i, p, 1n+p, K.le.succ(p, p, K.le.refl(p))), fits) : S.Yes(Nu.fits(Nm.n32(), Nat.add(i, p)))}
      (Equal.sym(Mu(), Me.Read(G(a, k, t, w, d, e), 0, Gr.U(Nat.add(i, p))), Me.Read(w, 0, Gr.U(Nat.add(i, p))), stays(a, k, t, w, d, e, Gr.U(Nat.add(i, p)), clear(Nat.add(i, p), fp, K.lt.add(5n, i, p, hi), Se.out.ne(i, p, 34n, o4), Se.out.ne(i, p, 38n, o8)), f)),
        words(p, i, a, k, t, w, d, e, hi, fp, Se.out.less(i, p, 34n, o4), Se.out.less(i, p, 38n, o8), f))

# How long the buffers are
# ------------------------

# the answer for the buffer b is k pages
def Told(+g: Mm.Buffers, +b: U32, +k: U32) -> Data:
  Gc.And(S.Control.is(g, 4, k), {W.Size(g, b) == Some{U32.mul(k, 16384)} : Mu()})

def said(+g: Mm.Buffers, +b: U32, +k: U32, h: Told(g, b, k)) -> N.Pages.said(g, b):
  (k, h)

# LEMMA: the memory is as long as that of the lane
def size.one(+a: U32, +k: U32, +t: Nat, +w: Mm.Buffers, +d: Mm.Buffer, +e: Mm.Buffer) -> {W.Size(G(a, k, t, w, d, e), 1) == Some{Mm.Buffer.size(e)} : Mu()}:
  +n = {U32.to_nat(Mm.Buffer.size(d)) : Nat}
  Equal.trans(Mu(), W.Size(G(a, k, t, w, d, e), 1), Some{Mm.Buffer.size(Ov.Over(n, d, e))}, Some{Mm.Buffer.size(e)},
    Equal.cong(MB(), Mu(), m => W.Size.of(m), Mm.Buffers.at(G(a, k, t, w, d, e), 1), Some{Ov.Over(n, d, e)}, Gh.at.one(Act(a, k), t, w, d, e)),
    Equal.cong(U32, Mu(), z => Some{z}, Mm.Buffer.size(Ov.Over(n, d, e)), Mm.Buffer.size(e), Ov.size(n, d, e)))

def same.two(+a: U32, +k: U32, +t: Nat, +w: Mm.Buffers, +d: Mm.Buffer, +e: Mm.Buffer) -> {Mm.Buffers.at(G(a, k, t, w, d, e), 2) == Mm.Buffers.at(H.To(w, Act(a, k), t), 2) : MB()}:
  Equal.trans(MB(), Mm.Buffers.at(G(a, k, t, w, d, e), 2), Mm.Buffers.at(H.Done(w, Act(a, k)), 2), Mm.Buffers.at(H.To(w, Act(a, k), t), 2), Gh.at.other(Act(a, k), t, w, d, e, 2, {==}, {==}),
    Equal.sym(MB(), Mm.Buffers.at(H.To(w, Act(a, k), t), 2), Mm.Buffers.at(H.Done(w, Act(a, k)), 2), H.to.at(w, Act(a, k), t, 2, {==})))

def pages.of(+k: U32, +t: Nat, +w: Mm.Buffers, +c4: S.Control.is(H.To(w, Act(2, k), t), 4, k), h: N.Pages.said(H.To(w, Act(2, k), t), 2)) -> {W.Size(H.To(w, Act(2, k), t), 2) == Some{U32.mul(k, 16384)} : Mu()}:
  match h:
    case Tuple{+p, Tuple{+e4, +s}}:
      %H.one(H.To(w, Act(2, k), t), 4, p, k, e4, c4) : {W.Size(H.To(w, Act(2, k), t), 2) == Some{U32.mul(_, 16384)} : Mu()}
      s

# LEMMA: the arrays have the pages that were asked for them
def size.two(+k: U32, +t: Nat, +w: Mm.Buffers, +d: Mm.Buffer, +e: Mm.Buffer, +f: H.Fine(w, Act(2, k)), +h: H.Has(w, 4)) -> {W.Size(G(2, k, t, w, d, e), 2) == Some{U32.mul(k, 16384)} : Mu()}:
  Equal.trans(Mu(), W.Size(G(2, k, t, w, d, e), 2), W.Size(H.To(w, Act(2, k), t), 2), Some{U32.mul(k, 16384)}, Equal.cong(MB(), Mu(), m => W.Size.of(m), Mm.Buffers.at(G(2, k, t, w, d, e), 2), Mm.Buffers.at(H.To(w, Act(2, k), t), 2), same.two(2, k, t, w, d, e)),
    pages.of(k, t, w, to.four(2, k, t, w, Inr{{==}}, h), H.said(w, 2, k, t, f, h)))

# LEMMA: the arrays stay when the question was for the memory
def arrays.same(+k: U32, +t: Nat, +w: Mm.Buffers, +d: Mm.Buffer, +e: Mm.Buffer) -> {Mm.Buffers.at(G(1, k, t, w, d, e), 2) == Mm.Buffers.at(w, 2) : MB()}:
  Equal.trans(MB(), Mm.Buffers.at(G(1, k, t, w, d, e), 2), Mm.Buffers.at(H.Done(w, Act(1, k)), 2), Mm.Buffers.at(w, 2), Gh.at.other(Act(1, k), t, w, d, e, 2, {==}, {==}),
    Equal.trans(MB(), Mm.Buffers.at(H.Done(w, Act(1, k)), 2), Mm.Buffers.at(H.Grown(w, 1, k), 2), Mm.Buffers.at(w, 2), H.put.at(H.Grown(w, 1, k), 4, k, 2, {==}), H.grown.other(w, 1, k, 2, {==})))

# control is as long as before
def size.zero(+a: U32, +k: U32, +t: Nat, +w: Mm.Buffers, +d: Mm.Buffer, +e: Mm.Buffer, +f: H.Fine(w, Act(a, k)), h: Hp.Ex(U32, n => {W.Size(w, 0) == Some{n} : Mu()})) -> N.Size.stays(w, G(a, k, t, w, d, e), 0):
  match h:
    case Tuple{+n, +s}:
      +up = {Q.say.size(Act(a, k), H.To(w, Act(a, k), t), n, Q.size.zero(w, Act(a, k), t, n, f, s)) : {W.Size(Gh.Up(Act(a, k), t, w), 0) == Some{n} : Mu()}}
      Equal.trans(Mu(), W.Size(G(a, k, t, w, d, e), 0), Some{n}, W.Size(w, 0),
        Equal.trans(Mu(), W.Size(G(a, k, t, w, d, e), 0), W.Size(Gh.Five(Act(a, k), t, w), 0), Some{n}, Equal.cong(MB(), Mu(), m => W.Size.of(m), Mm.Buffers.at(G(a, k, t, w, d, e), 0), Mm.Buffers.at(Gh.Five(Act(a, k), t, w), 0), Gh.at.five(Act(a, k), t, w, d, e, 0, {==})),
          Q.put.size(Gh.Up(Act(a, k), t, w), 5, 0, n, up)), Equal.sym(Mu(), W.Size(w, 0), Some{n}, s))

# The memory
# ----------

def nat.back(u: U32) -> {Nu.to(Nm.n32(), Nu.from(Nm.n32(), U32.to_nat(u))) == U32.to_nat(u) : Nat}:
  match u:
    case U32{+x}:
      Equal.cong(Word(Nm.n32()), Nat, y => Nu.to(Nm.n32(), y), Nu.from(Nm.n32(), Nu.to(Nm.n32(), x)), x, Qn.inc.to(Nm.n32(), x))

def small(+u: U32) -> S.Yes(Nu.fits(Nm.n32(), U32.to_nat(u))):
  Nu.eq.fits(Nm.n32(), U32.to_nat(u), nat.back(u))

def inc.nat(+x: U32, h: S.Yes(U32.is_lt(x, 4294967295))) -> {U32.to_nat(U32.inc(x)) == 1n+U32.to_nat(x) : Nat}:
  +q = {U32.to_nat(x) : Nat}
  +f = {(%Qn.below.top(q, small(x)) : S.Yes(_); %Equal.sym(U32, U32.from_nat(q), x, Uu.back(x)) : S.Yes(U32.is_lt(_, 4294967295)); h) : S.Yes(Nu.fits(Nm.n32(), 1n+q))}
  %Uu.back(x) : {U32.to_nat(U32.inc(_)) == 1n+q : Nat}
  Uu.to.from(1n+q, f)

def below(+q: U32, l: S.Yes(U32.is_lt(q, 65536))) -> S.Yes(U32.is_le(q, 65535)):
  %Equal.sym(Bool, U32.is_le(q, 65535), Nat.is_le(U32.to_nat(q), U32.to_nat(65535)), Na.le.to(q, 65535)) : S.Yes(_)
  K.lt.le(U32.to_nat(q), 1n+U32.to_nat(65535), (%inc.nat(65535, {==}) : S.Yes(Nat.is_lt(U32.to_nat(q), _)); %Na.lt.to(q, 65536) : S.Yes(_); l))

def top(+n: U32, p: Up.Paged(n)) -> S.Yes(U32.is_le(n, 1073741824)):
  match p:
    case Tuple{+a, +b}:
      +m = {U32.mul(U32.div(n, 16384), 16384) : U32}
      +q = {Fh.pages.le(U32.div(n, 16384), 65535, a, {==}, below(U32.div(n, 16384), a)) : S.Yes(U32.is_le(m, 1073725440))}
      %Equal.sym(Bool, U32.is_le(n, 1073741824), Nat.is_le(U32.to_nat(n), U32.to_nat(1073741824)), Na.le.to(n, 1073741824)) : S.Yes(_)
      K.le.trans(U32.to_nat(n), U32.to_nat(1073725440), U32.to_nat(1073741824), (%b : S.Yes(Nat.is_le(U32.to_nat(_), U32.to_nat(1073725440))); %Na.le.to(m, 1073725440) : S.Yes(_); q), (%Na.le.to(1073725440, 1073741824) : S.Yes(_); {==}))

def fine.in(+d: Mm.Buffer, +p: Nat, +sh: Gh.Short(d), +lt: Gc.Le(1n+p, U32.to_nat(Mm.Buffer.size(d)))) -> S.Yes(Me.Has(d, Gr.U(p))):
  +n = {Mm.Buffer.size(d) : U32}
  +fp = {Nu.fits.le(Nm.n32(), p, U32.to_nat(n), K.lt.weak(p, U32.to_nat(n), K.le.lt(p, U32.to_nat(n), lt)), small(n)) : S.Yes(Nu.fits(Nm.n32(), p))}
  +a = {(%Equal.sym(Bool, U32.is_lt(Gr.U(p), n), Nat.is_lt(U32.to_nat(Gr.U(p)), U32.to_nat(n)), Na.lt.to(Gr.U(p), n)) : S.Yes(_); %Equal.sym(Nat, U32.to_nat(Gr.U(p)), p, nat.of(p, fp)) : S.Yes(Nat.is_lt(_, U32.to_nat(n))); K.le.lt(p, U32.to_nat(n), lt)) : S.Yes(U32.is_lt(Gr.U(p), n))}
  K.and.i(U32.is_lt(Gr.U(p), 1073741824), U32.is_lt(Gr.U(p), n), Qn.lt.le.trans(Gr.U(p), n, 1073741824, a, sh), a)

def keep(+d: Mm.Buffer, +e: Mm.Buffer, +i: U32, +sh: Gh.Short(d), +le: Gc.Le(U32.to_nat(Mm.Buffer.size(d)), U32.to_nat(Mm.Buffer.size(e))), +h: S.Yes(Me.Has(d, i))) -> {Me.Read.of(d, i) == Me.Read.of(Ov.Over(U32.to_nat(Mm.Buffer.size(d)), d, e), i) : Mu()}:
  +x = {U32{Mm.Buffer.word(d, i)} : U32}
  +r = {(%Equal.sym(Bool, Me.Has(d, i), True{}, h) : {Bool.pick(Mu(), _, Some{x}, None{}) == Some{x} : Mu()}; {==}) : {Me.Read.of(d, i) == Some{x} : Mu()}}
  +o = {Gh.over(d, e, i, sh, le) : {Me.Read.of(Ov.Over(U32.to_nat(Mm.Buffer.size(d)), d, e), i) == Gh.Else(Me.Read.of(d, i), Me.Read.of(e, i)) : Mu()}}
  Equal.trans(Mu(), Me.Read.of(d, i), Some{x}, Me.Read.of(Ov.Over(U32.to_nat(Mm.Buffer.size(d)), d, e), i), r,
    Equal.sym(Mu(), Me.Read.of(Ov.Over(U32.to_nat(Mm.Buffer.size(d)), d, e), i), Some{x}, (%r : {Me.Read.of(Ov.Over(U32.to_nat(Mm.Buffer.size(d)), d, e), i) == Gh.Else(_, Me.Read.of(e, i)) : Mu()}; o)))

def memory(n: Nat, +a: U32, +k: U32, +t: Nat, +w: Mm.Buffers, +d: Mm.Buffer, +e: Mm.Buffer, +dw: {Mm.Buffers.at(w, 1) == Some{d} : MB()}, +sh: Gh.Short(d), +le: Gc.Le(U32.to_nat(Mm.Buffer.size(d)), U32.to_nat(Mm.Buffer.size(e))), +hn: Gc.Le(n, U32.to_nat(Mm.Buffer.size(d)))) -> S.Words.both(n, w, 1, 0n, G(a, k, t, w, d, e), 1, 0n):
  match n hn:
    case 0n _:
      Unit{}
    case 1n++p +hn:
      +o = {Ov.Over(U32.to_nat(Mm.Buffer.size(d)), d, e) : Mm.Buffer}
      (Equal.trans(Mu(), Me.Read(w, 1, Gr.U(p)), Me.Read.of(d, Gr.U(p)), Me.Read(G(a, k, t, w, d, e), 1, Gr.U(p)), Equal.cong(MB(), Mu(), m => W.Read.at(m, Gr.U(p)), Mm.Buffers.at(w, 1), Some{d}, dw),
        Equal.trans(Mu(), Me.Read.of(d, Gr.U(p)), Me.Read.of(o, Gr.U(p)), Me.Read(G(a, k, t, w, d, e), 1, Gr.U(p)), keep(d, e, Gr.U(p), sh, le, fine.in(d, p, sh, hn)),
          Equal.sym(Mu(), Me.Read(G(a, k, t, w, d, e), 1, Gr.U(p)), Me.Read.of(o, Gr.U(p)), Equal.cong(MB(), Mu(), m => W.Read.at(m, Gr.U(p)), Mm.Buffers.at(G(a, k, t, w, d, e), 1), Some{o}, Gh.at.one(Act(a, k), t, w, d, e))))),
        memory(p, a, k, t, w, d, e, dw, sh, le, K.le.trans(p, 1n+p, U32.to_nat(Mm.Buffer.size(d)), K.le.succ(p, p, K.le.refl(p)), hn)))

def size.d(+w: Mm.Buffers, +d: Mm.Buffer, dw: {Mm.Buffers.at(w, 1) == Some{d} : MB()}) -> {W.Size(w, 1) == Some{Mm.Buffer.size(d)} : Mu()}:
  Equal.cong(MB(), Mu(), m => W.Size.of(m), Mm.Buffers.at(w, 1), Some{d}, dw)

def longer.one(+a: U32, +k: U32, +t: Nat, +w: Mm.Buffers, +d: Mm.Buffer, +e: Mm.Buffer, +dw: {Mm.Buffers.at(w, 1) == Some{d} : MB()}, +sh: Gh.Short(d), +le: Gc.Le(U32.to_nat(Mm.Buffer.size(d)), U32.to_nat(Mm.Buffer.size(e)))) -> N.Longer(w, G(a, k, t, w, d, e), 1):
  (Mm.Buffer.size(d), (size.d(w, d, dw), memory(U32.to_nat(Mm.Buffer.size(d)), a, k, t, w, d, e, dw, sh, le, K.le.refl(U32.to_nat(Mm.Buffer.size(d))))))

def longer(+v: Mm.Buffers, +u: Mm.Buffers, +b: U32, h: Q.Grows(v, u, b)) -> N.Longer(v, u, b):
  match h:
    case Tuple{l, _}:
      l

def longer.two(+a: U32, +k: U32, +t: Nat, +w: Mm.Buffers, +d: Mm.Buffer, +e: Mm.Buffer, +f: H.Fine(w, Act(a, k)), +h2: H.Whole(w, 2)) -> N.Longer(w, G(a, k, t, w, d, e), 2):
  longer(w, G(a, k, t, w, d, e), 2, Q.grows.move(w, H.To(w, Act(a, k), t), 2, w, G(a, k, t, w, d, e), {==}, same.two(a, k, t, w, d, e), Q.grows(w, Act(a, k), t, 2, Inr{{==}}, f, h2)))

def code(+a: U32, +k: U32, +t: Nat, +w: Mm.Buffers, +d: Mm.Buffer, +e: Mm.Buffer, +f: H.Fine(w, Act(a, k))) -> {Mm.Buffers.at(G(a, k, t, w, d, e), 3) == Mm.Buffers.at(w, 3) : MB()}:
  Gh.code(Act(a, k), t, w, d, e, f)

def all.two(+a: U32, +k: U32, +t: Nat, +w: Mm.Buffers, +d: Mm.Buffer, +e: Mm.Buffer, +f: H.Fine(w, Act(a, k))) -> N.Arrays.stay(w, G(a, k, t, w, d, e)):
  Equal.trans(Maybe<&2, Mt.Tree<Word(Nm.n32())>>, N.Buffer.all(Mm.Buffers.at(G(a, k, t, w, d, e), 2)), N.Buffer.all(Mm.Buffers.at(H.Done(w, Act(a, k)), 2)), N.Buffer.all(Mm.Buffers.at(w, 2)),
    Equal.cong(MB(), Maybe<&2, Mt.Tree<Word(Nm.n32())>>, m => N.Buffer.all(m), Mm.Buffers.at(G(a, k, t, w, d, e), 2), Mm.Buffers.at(H.Done(w, Act(a, k)), 2), Gh.at.other(Act(a, k), t, w, d, e, 2, {==}, {==})), H.done.all(w, Act(a, k), f))

# The break
# ---------

# what is known of the walk's buffers w, and of the two memories
def Here(+a: U32, +k: U32, +two: Nat, +w: Mm.Buffers, +d: Mm.Buffer, +e: Mm.Buffer) -> Data:
  Gc.And(Gc.And(H.Place(a), Gc.And(H.Fine(w, Act(a, k)), S.Yes(U32.is_lt(k, 65536)))), Gc.And(Gc.And(H.Whole(w, 2), Gc.And(H.Has(w, 38), Hp.Ex(U32, n => {W.Size(w, 0) == Some{n} : Mu()}))),
    Gc.And({Mm.Buffers.at(w, 1) == Some{d} : MB()}, Gc.And(Gh.Short(d), Gc.Le(U32.to_nat(Mm.Buffer.size(d)), U32.to_nat(Mm.Buffer.size(e)))))))

# the question of the walk. None: the first lane asked for itself
def Asked(+a: U32, +k: U32, +w: Mm.Buffers) -> Data:
  Gc.Alt(S.Control.is(w, 0, 0), Gc.And(S.Control.is(w, 0, 4), Gc.And(S.Control.is(w, 3, a), N.Pages.more(w, a, k))))

def open(+a: U32, +k: U32, +w: Mm.Buffers, h: Asked(a, k, w)) -> N.Status.open(w):
  match h:
    case Inl{x}:
      Inl{x}
    case Inr{Tuple{x, _}}:
      Inr{x}

def answer(+a: U32, +k: U32, +w: Mm.Buffers, +g: Mm.Buffers, +pa: H.Place(a), +lk: S.Yes(U32.is_lt(k, 65536)), +g5: S.Control.is(g, 5, 0), +td: Told(g, a, k), h: Asked(a, k, w)) -> N.Answer.puts(w, g):
  match td h:
    case _ Inl{x}:
      Inl{x}
    case Tuple{+g4, +sz} Inr{Tuple{_, Tuple{c, m}}}:
      Inr{(g5, Inl{(a, (c, (pa, ((k, (g4, sz)), (k, (g4, (lk, m)))))))})}

# LEMMA. kn, p4, p8: the counts of the pages
def puts.of(+a: U32, +k: U32, +t: Nat, +two: Nat, +w: Mm.Buffers, +d: Mm.Buffer, +e: Mm.Buffer, +fs: S.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), +h: Here(a, k, two, w, d, e), +as: Asked(a, k, w), +td: Told(G(a, k, t, w, d, e), a, k), +kn: N.Pages.known(w, G(a, k, t, w, d, e)), +p4: N.Page.puts(w, G(a, k, t, w, d, e), 34, 1), +p8: N.Page.puts(w, G(a, k, t, w, d, e), 38, 2)) -> N.Break.puts(w, G(a, k, t, w, d, e), two):
  match h:
    case Tuple{Tuple{+pa, Tuple{+f, +lk}}, Tuple{Tuple{+h2, Tuple{+hh, +hz}}, Tuple{+dw, Tuple{+sh, +le}}}}:
      +g = {G(a, k, t, w, d, e) : Mm.Buffers}
      +g5 = {five(a, k, t, w, d, e, f, has.le(w, 5n, 38n, {==}, {==}, {==}, hh)) : S.Control.is(g, 5, 0)}
      ((zero(a, k, t, w, d, e, f, has.le(w, 0n, 38n, {==}, {==}, {==}, hh)), (words(23n, 11n, a, k, t, w, d, e, {==}, {==}, Inl{{==}}, Inl{{==}}, f), ((answer(a, k, w, g, pa, lk, g5, td, as), kn),
        (open(a, k, w, as), (words(3n, 35n, a, k, t, w, d, e, {==}, {==}, Inr{{==}}, Inl{{==}}, f), (words(Nat.sub(Sl.Slice.size(two), 39n), 39n, a, k, t, w, d, e, {==}, fs, Inr{{==}}, Inr{{==}}, f), (p4, (p8, (longer.one(a, k, t, w, d, e, dw, sh, le), (longer.two(a, k, t, w, d, e, f, h2), code(a, k, t, w, d, e, f))))))))))),
        (all.two(a, k, t, w, d, e, f), size.zero(a, k, t, w, d, e, f, hz)))

# The memory has k pages
# ----------------------

def Step(+a: U32, +k: U32, +t: Nat, +two: Nat, +w: Mm.Buffers, +d: Mm.Buffer, +e: Mm.Buffer) -> Data:
  Gc.And(N.Break.puts(w, G(a, k, t, w, d, e), two), N.Served(0n, w, G(a, k, t, w, d, e)))

def both.words(+g: Mm.Buffers, +i: U32, +j: U32, +k: U32, h: S.Control.is(g, i, k), q: S.Control.is(g, j, k)) -> {Me.Read(g, 0, i) == Me.Read(g, 0, j) : Mu()}:
  Equal.trans(Mu(), Me.Read(g, 0, i), Some{k}, Me.Read(g, 0, j), h, Equal.sym(Mu(), Me.Read(g, 0, j), Some{k}, q))

def has.of(+a: U32, +k: U32, +two: Nat, +w: Mm.Buffers, +d: Mm.Buffer, +e: Mm.Buffer, h: Here(a, k, two, w, d, e)) -> Gc.And(H.Fine(w, Act(a, k)), Gc.And(S.Yes(U32.is_lt(k, 65536)), H.Has(w, 38))):
  match h:
    case Tuple{Tuple{_, Tuple{f, lk}}, Tuple{Tuple{_, Tuple{hh, _}}, _}}:
      (f, (lk, hh))

def told.one(+k: U32, +t: Nat, +w: Mm.Buffers, +d: Mm.Buffer, +e: Mm.Buffer, +f: H.Fine(w, Act(1, k)), +hh: H.Has(w, 38), +se: {Mm.Buffer.size(e) == U32.mul(k, 16384) : U32}) -> Told(G(1, k, t, w, d, e), 1, k):
  (four(1, k, t, w, d, e, Inl{{==}}, f, has.le(w, 4n, 38n, {==}, {==}, {==}, hh)), (%se : {W.Size(G(1, k, t, w, d, e), 1) == Some{_} : Mu()}; size.one(1, k, t, w, d, e)))

# the host writes no word 1, and puts 0 in the word 5
def served.low(+a: U32, +k: U32, +t: Nat, +w: Mm.Buffers, +d: Mm.Buffer, +e: Mm.Buffer, +f: H.Fine(w, Act(a, k)), +g5: S.Control.is(G(a, k, t, w, d, e), 5, 0)) -> N.Served.low(w, G(a, k, t, w, d, e)):
  (stays(a, k, t, w, d, e, 1, (({==}, ({==}, {==})), ({==}, ({==}, {==}))), f), g5)

# what the host served. p: the pages before
def served.pages(+a: U32, +k: U32, +w: Mm.Buffers, +g: Mm.Buffers, +pa: H.Place(a), +lk: S.Yes(U32.is_lt(k, 65536)), +g5: S.Control.is(g, 5, 0), +td: Told(g, a, k), +c: S.Control.is(g, N.Served.count(a), k), h: Asked(a, k, w)) -> Gc.Alt(S.Control.is(w, 0, 0), N.Served.pages(w, g)):
  match td h:
    case _ Inl{x}:
      Inl{x}
    case Tuple{+g4, +sz} Inr{Tuple{_, Tuple{c3, Tuple{+y, Tuple{+p, Tuple{c4, Tuple{pw, o}}}}}}}:
      Inr{(a, (y, (p, (k, ((pa, (c3, c4)), ((pw, (lk, sz)), ((g4, (g5, Inl{c})), o)))))))}

def one.of(+k: U32, +t: Nat, +two: Nat, +w: Mm.Buffers, +d: Mm.Buffer, +e: Mm.Buffer, +p: U32, +fs: S.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), +h: Here(1, k, two, w, d, e), +as: Asked(1, k, w), +se: {Mm.Buffer.size(e) == U32.mul(k, 16384) : U32}, +pw: N.Pages.are(w, 1, p), +lp: S.Yes(U32.is_le(p, k)), i: Gc.And(H.Fine(w, Act(1, k)), Gc.And(S.Yes(U32.is_lt(k, 65536)), H.Has(w, 38)))) -> Step(1, k, t, two, w, d, e):
  match i:
    case Tuple{+f, Tuple{+lk, +hh}}:
      +g = {G(1, k, t, w, d, e) : Mm.Buffers}
      +td = {told.one(k, t, w, d, e, f, hh, se) : Told(g, 1, k)}
      +g4 = {K.p2.fst(S.Control.is(g, 4, k), {W.Size(g, 1) == Some{U32.mul(k, 16384)} : Mu()}, td) : S.Control.is(g, 4, k)}
      +sz = {K.p2.snd(S.Control.is(g, 4, k), {W.Size(g, 1) == Some{U32.mul(k, 16384)} : Mu()}, td) : {W.Size(g, 1) == Some{U32.mul(k, 16384)} : Mu()}}
      +c = {count(1, k, t, w, d, e, Inl{{==}}, f, hh) : S.Control.is(g, 34, k)}
      +g5 = {five(1, k, t, w, d, e, f, has.le(w, 5n, 38n, {==}, {==}, {==}, hh)) : S.Control.is(g, 5, 0)}
      +s8 = {arrays.count(k, t, w, d, e, f) : N.Word.stays(w, g, 38)}
      +s2 = {Equal.cong(MB(), Mu(), m => W.Size.of(m), Mm.Buffers.at(g, 2), Mm.Buffers.at(w, 2), arrays.same(k, t, w, d, e)) : N.Size.stays(w, g, 2)}
      (puts.of(1, k, t, two, w, d, e, fs, h, as, td, (p, (k, ((pw, (lk, sz)), (lp, Inr{Inl{c}})))), Inr{(both.words(g, 34, 4, k, c, g4), said(g, 1, k, td))}, Inl{s8}),
        (served.low(1, k, t, w, d, e, f, g5), (served.pages(1, k, w, g, Inl{{==}}, lk, g5, td, c, as), (Inr{(s2, s8)}, (p, (k, ((pw, (lk, sz)), Inr{(lp, Inl{c})})))))))

# LAW: the walk had p pages of memory, and has k now
def one(+k: U32, +t: Nat, +two: Nat, +w: Mm.Buffers, +d: Mm.Buffer, +e: Mm.Buffer, +p: U32, +fs: S.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), +h: Here(1, k, two, w, d, e), +as: Asked(1, k, w), +se: {Mm.Buffer.size(e) == U32.mul(k, 16384) : U32}, +pw: N.Pages.are(w, 1, p), +lp: S.Yes(U32.is_le(p, k))) -> Step(1, k, t, two, w, d, e):
  one.of(k, t, two, w, d, e, p, fs, h, as, se, pw, lp, has.of(1, k, two, w, d, e, h))

# The arrays have k pages
# -----------------------

def memory.pages(+k: U32, +t: Nat, +w: Mm.Buffers, +d: Mm.Buffer, +e: Mm.Buffer, +p: U32, +dw: {Mm.Buffers.at(w, 1) == Some{d} : MB()}, +se: {Mm.Buffer.size(e) == Mm.Buffer.size(d) : U32}, h: N.Pages.are(w, 1, p)) -> N.Pages.are(G(2, k, t, w, d, e), 1, p):
  match h:
    case Tuple{l, +s}:
      (l, Equal.trans(Mu(), W.Size(G(2, k, t, w, d, e), 1), W.Size(w, 1), Some{U32.mul(p, 16384)}, Equal.trans(Mu(), W.Size(G(2, k, t, w, d, e), 1), Some{Mm.Buffer.size(d)}, W.Size(w, 1), (%se : {W.Size(G(2, k, t, w, d, e), 1) == Some{_} : Mu()}; size.one(2, k, t, w, d, e)), Equal.sym(Mu(), W.Size(w, 1), Some{Mm.Buffer.size(d)}, size.d(w, d, dw))), s))

def two.of(+k: U32, +t: Nat, +two: Nat, +w: Mm.Buffers, +d: Mm.Buffer, +e: Mm.Buffer, +p: U32, +fs: S.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), +h: Here(2, k, two, w, d, e), +as: Asked(2, k, w), +w0: S.Control.is(w, 0, 4), +w3: S.Control.is(w, 3, 2), +dw: {Mm.Buffers.at(w, 1) == Some{d} : MB()}, +se: {Mm.Buffer.size(e) == Mm.Buffer.size(d) : U32}, +pw: N.Pages.are(w, 1, p), i: Gc.And(H.Fine(w, Act(2, k)), Gc.And(S.Yes(U32.is_lt(k, 65536)), H.Has(w, 38)))) -> Step(2, k, t, two, w, d, e):
  match i:
    case Tuple{+f, Tuple{+lk, +hh}}:
      +g = {G(2, k, t, w, d, e) : Mm.Buffers}
      +h4 = {has.le(w, 4n, 38n, {==}, {==}, {==}, hh) : H.Has(w, 4)}
      +g4 = {four(2, k, t, w, d, e, Inr{{==}}, f, h4) : S.Control.is(g, 4, k)}
      +td = {(g4, size.two(k, t, w, d, e, f, h4)) : Told(g, 2, k)}
      +c = {count(2, k, t, w, d, e, Inr{{==}}, f, hh) : S.Control.is(g, 38, k)}
      +g5 = {five(2, k, t, w, d, e, f, has.le(w, 5n, 38n, {==}, {==}, {==}, hh)) : S.Control.is(g, 5, 0)}
      +s4 = {memory.count(k, t, w, d, e, f) : N.Word.stays(w, g, 34)}
      +pg = {memory.pages(k, t, w, d, e, p, dw, se, pw) : N.Pages.are(g, 1, p)}
      +rp = {(%Equal.sym(Bool, U32.is_le(p, p), Nat.is_le(U32.to_nat(p), U32.to_nat(p)), Na.le.to(p, p)) : S.Yes(_); K.le.refl(U32.to_nat(p))) : S.Yes(U32.is_le(p, p))}
      (puts.of(2, k, t, two, w, d, e, fs, h, as, td, (p, (p, ((pw, pg), (rp, Inl{{==}})))), Inl{s4}, Inr{(both.words(g, 38, 4, k, c, g4), said(g, 2, k, td))}),
        (served.low(2, k, t, w, d, e, f, g5), (served.pages(2, k, w, g, Inr{{==}}, lk, g5, td, c, as), (Inl{(w0, w3)}, (p, (p, ((pw, pg), Inl{({==}, Inl{s4})})))))))

# LAW: the program asked for pages of the arrays. The memory has p pages, as before
def two(+k: U32, +t: Nat, +two: Nat, +w: Mm.Buffers, +d: Mm.Buffer, +e: Mm.Buffer, +p: U32, +fs: S.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), +h: Here(2, k, two, w, d, e), +as: Asked(2, k, w), +w0: S.Control.is(w, 0, 4), +w3: S.Control.is(w, 3, 2), +dw: {Mm.Buffers.at(w, 1) == Some{d} : MB()}, +se: {Mm.Buffer.size(e) == Mm.Buffer.size(d) : U32}, +pw: N.Pages.are(w, 1, p)) -> Step(2, k, t, two, w, d, e):
  two.of(k, t, two, w, d, e, p, fs, h, as, w0, w3, dw, se, pw, has.of(2, k, two, w, d, e, h))

# What the walk knows of the answer behind the break
# --------------------------------------------------

def next.said(+waits: Bool, +w: Mm.Buffers, +g: Mm.Buffers, w0: S.Control.is(w, 0, 4)) -> N.Break.next(waits, w, g, True{}):
  Inl{(w0, {==})}

def next.more(+k: U32, +t: Nat, +w: Mm.Buffers, +d: Mm.Buffer, +e: Mm.Buffer, +p: U32, +w0: S.Control.is(w, 0, 0), +lk: S.Yes(U32.is_lt(k, 65536)), +se: {Mm.Buffer.size(e) == U32.mul(k, 16384) : U32}, pw: N.Pages.are(w, 1, p), lt: S.Yes(U32.is_lt(p, k))) -> N.Break.next(False{}, w, G(1, k, t, w, d, e), False{}):
  Inr{((w0, (p, (k, ((pw, (lk, (%se : {W.Size(G(1, k, t, w, d, e), 1) == Some{_} : Mu()}; size.one(1, k, t, w, d, e)))), lt)))), ({==}, Inl{{==}}))}
