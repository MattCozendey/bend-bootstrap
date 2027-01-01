# The first lane's walk goes one step on, with the host's answer
# ==============================================================
#
# Went: what there is behind the step. g: the buffers of the walk then; t2: g with the same notes; u: what the lane has. Of a question for more pages of the program (said), and for pages of the lane's own (more).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/numop.bend as Qn
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/note_code.bend as Nc
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/writes.bend as W
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_sees.bend as Se
import ./lanes_host.bend as H
import ./lanes_boots_host.bend as Bh
import ./lanes_own_view.bend as O
import ./lanes_own_notes.bend as On
import ./lanes_grow.bend as Q
import ./lanes_grow_lane.bend as L
import ./lanes_grow_ghost.bend as Gh
import ./lanes_grow_break.bend as B
import ./lanes_grow_walk.bend as Wk
import ../../Model/proofs/up.bend as Up
import ./lanes_grow_bond.bend as Bo

def MB() -> Data:
  Maybe<&2, Mm.Buffer>

def Mu() -> Data:
  Maybe<&2, U32>

def Act(+a: U32, +k: U32) -> H.Act:
  H.Act.more{a, k}

# the lane after the answer
def Up(+a: U32, +k: U32, +t: Nat, +v: Mm.Buffers) -> Mm.Buffers:
  Gh.Up(Act(a, k), t, v)

# One word of control
# -------------------

def up.same(+a: U32, +k: U32, +t: Nat, +w: Mm.Buffers, +v: Mm.Buffers, +j: U32, +hj: H.Far(j), +pa: H.Place(a), +f: H.Fine(w, Act(a, k)), +g: H.Fine(v, Act(a, k)), +hw: H.Has(w, 38), +hv: H.Has(v, 38), +e: {Me.Read(w, 0, j) == Me.Read(v, 0, j) : Mu()}) -> {Me.Read(Up(a, k, t, w), 0, j) == Me.Read(Up(a, k, t, v), 0, j) : Mu()}:
  +i = {N.Served.count(a) : U32}
  Q.put.same.if(U32.is_eq(j, i), H.To(w, Act(a, k), t), H.To(v, Act(a, k), t), i, k, j, {==}, B.to.has(a, k, t, w, i, f, B.count.has(w, a, pa, hw)), B.to.has(a, k, t, v, i, g, B.count.has(v, a, pa, hv)), Q.kept.word(w, v, Act(a, k), t, j, hj, e, f, g))

# LEMMA: a word that the walk and the lane shared, they share then
def word(+a: U32, +k: U32, +t: Nat, +w: Mm.Buffers, +v: Mm.Buffers, +d: Mm.Buffer, +e: Mm.Buffer, +j: U32, +hj: H.Far(j), +h5: H.No(U32.is_eq(j, 5)), +pa: H.Place(a), +f: H.Fine(w, Act(a, k)), +g: H.Fine(v, Act(a, k)), +hw: H.Has(w, 38), +hv: H.Has(v, 38), +s: {Me.Read(w, 0, j) == Me.Read(v, 0, j) : Mu()}) -> {Me.Read(B.G(a, k, t, w, d, e), 0, j) == Me.Read(Up(a, k, t, v), 0, j) : Mu()}:
  Equal.trans(Mu(), Me.Read(B.G(a, k, t, w, d, e), 0, j), Me.Read(Up(a, k, t, w), 0, j), Me.Read(Up(a, k, t, v), 0, j), B.upper(a, k, t, w, d, e, j, h5), up.same(a, k, t, w, v, j, hj, pa, f, g, hw, hv, s))

def ne(+p: Nat, +c: Nat, +fp: S.Yes(Nu.fits(Nm.n32(), p)), +fc: S.Yes(Nu.fits(Nm.n32(), c)), +le: Gc.Le(1n+c, p)) -> H.No(U32.is_eq(Gr.U(p), Gr.U(c))):
  Q.eq.word(p, c, fp, fc, M.ne.gt(p, c, le))

def far(+p: Nat, +fp: S.Yes(Nu.fits(Nm.n32(), p)), +le: Gc.Le(16n, p)) -> H.Far(Gr.U(p)):
  (ne(p, 0n, fp, {==}, K.le.trans(1n, 16n, p, {==}, le)), (ne(p, 2n, fp, {==}, K.le.trans(3n, 16n, p, {==}, le)), ne(p, 4n, fp, {==}, K.le.trans(5n, 16n, p, {==}, le))))

# what the lemmas on words need
def Both(+a: U32, +k: U32, +w: Mm.Buffers, +v: Mm.Buffers) -> Data:
  Gc.And(H.Place(a), Gc.And(Gc.And(H.Fine(w, Act(a, k)), H.Fine(v, Act(a, k))), Gc.And(H.Has(w, 38), H.Has(v, 38))))

# LEMMA: so from the word 16 on
def word.far(+a: U32, +k: U32, +t: Nat, +w: Mm.Buffers, +v: Mm.Buffers, +d: Mm.Buffer, +e: Mm.Buffer, +p: Nat, +fp: S.Yes(Nu.fits(Nm.n32(), p)), +le: Gc.Le(16n, p), b: Both(a, k, w, v), +s: {Me.Read(w, 0, Gr.U(p)) == Me.Read(v, 0, Gr.U(p)) : Mu()}) -> {Me.Read(B.G(a, k, t, w, d, e), 0, Gr.U(p)) == Me.Read(Up(a, k, t, v), 0, Gr.U(p)) : Mu()}:
  match b:
    case Tuple{+pa, Tuple{Tuple{+f, +g}, Tuple{+hw, +hv}}}:
      word(a, k, t, w, v, d, e, Gr.U(p), far(p, fp, le), ne(p, 5n, fp, {==}, K.le.trans(6n, 16n, p, {==}, le)), pa, f, g, hw, hv, s)

def words(n: Nat, +i: Nat, +a: U32, +k: U32, +t: Nat, +w: Mm.Buffers, +v: Mm.Buffers, +d: Mm.Buffer, +e: Mm.Buffer, +m: Mm.Buffers, +m2: Mm.Buffers, +fi: S.Yes(Nu.fits(Nm.n32(), Nat.add(i, n))), +le: Gc.Le(16n, i), +b: Both(a, k, w, v), +e1: {Mm.Buffers.at(m, 0) == Mm.Buffers.at(w, 0) : MB()}, +e2: {Mm.Buffers.at(m2, 0) == Mm.Buffers.at(B.G(a, k, t, w, d, e), 0) : MB()}, s: S.Words.both(n, m, 0, i, v, 0, i)) -> S.Words.both(n, m2, 0, i, Up(a, k, t, v), 0, i):
  match n s:
    case 0n _:
      Unit{}
    case 1n++p Tuple{+x, more}:
      +j = {Gr.U(Nat.add(i, p)) : U32}
      +fp = {Nu.fits.le(Nm.n32(), Nat.add(i, p), Nat.add(i, 1n+p), K.le.mono(i, p, 1n+p, K.le.succ(p, p, K.le.refl(p))), fi) : S.Yes(Nu.fits(Nm.n32(), Nat.add(i, p)))}
      (Equal.trans(Mu(), Me.Read(m2, 0, j), Me.Read(B.G(a, k, t, w, d, e), 0, j), Me.Read(Up(a, k, t, v), 0, j), Q.at.read(B.G(a, k, t, w, d, e), m2, 0, j, e2),
        word.far(a, k, t, w, v, d, e, Nat.add(i, p), fp, K.le.trans(16n, i, Nat.add(i, p), le, K.le.add(i, p)), b, Equal.trans(Mu(), Me.Read(w, 0, j), Me.Read(m, 0, j), Me.Read(v, 0, j), Equal.sym(Mu(), Me.Read(m, 0, j), Me.Read(w, 0, j), Q.at.read(w, m, 0, j, e1)), x))),
        words(p, i, a, k, t, w, v, d, e, m, m2, fp, le, b, e1, e2, more))

# The words 0, 4 and 5 of the lane
# --------------------------------

def lane.zero(+a: U32, +k: U32, +t: Nat, +v: Mm.Buffers, +f: H.Fine(v, Act(a, k)), h: H.Has(v, 0)) -> S.Control.is(Up(a, k, t, v), 0, 0):
  +c = {H.Done(v, Act(a, k)) : Mm.Buffers}
  Equal.trans(Mu(), Me.Read(Up(a, k, t, v), 0, 0), Me.Read(H.To(v, Act(a, k), t), 0, 0), Some{0}, Q.say.word(Act(a, k), v, H.To(v, Act(a, k), t), 0, f, ({==}, {==})),
    Equal.trans(Mu(), Me.Read(H.To(v, Act(a, k), t), 0, 0), Me.Read(Sv.Spirv.with_control(c, 0, 0), 0, 0), Some{0}, H.put.other(Sv.Spirv.with_control(c, 0, 0), 2, U32.from_nat(t), 0, {==}), H.put.there(c, 0, 0, B.done.has(a, k, v, 0, f, h))))

def lane.four(+a: U32, +k: U32, +t: Nat, +v: Mm.Buffers, +pa: H.Place(a), +f: H.Fine(v, Act(a, k)), h: H.Has(v, 4)) -> S.Control.is(Up(a, k, t, v), 4, k):
  Equal.trans(Mu(), Me.Read(Up(a, k, t, v), 0, 4), Me.Read(H.To(v, Act(a, k), t), 0, 4), Some{k}, Q.say.word(Act(a, k), v, H.To(v, Act(a, k), t), 4, f, ({==}, {==})), B.to.four(a, k, t, v, pa, h))

def lane.five(+a: U32, +k: U32, +t: Nat, +v: Mm.Buffers, +f: H.Fine(v, Act(a, k)), h: S.Control.is(v, 5, 0)) -> S.Control.is(Up(a, k, t, v), 5, 0):
  Equal.trans(Mu(), Me.Read(Up(a, k, t, v), 0, 5), Me.Read(H.To(v, Act(a, k), t), 0, 5), Some{0}, Q.say.word(Act(a, k), v, H.To(v, Act(a, k), t), 5, f, ({==}, {==})), Equal.trans(Mu(), Me.Read(H.To(v, Act(a, k), t), 0, 5), Me.Read(v, 0, 5), Some{0}, H.to.word(v, Act(a, k), t, 5, ({==}, ({==}, {==})), f), h))

def join(+x: Mm.Buffers, +y: Mm.Buffers, +j: U32, +z: U32, a: S.Control.is(x, j, z), b: S.Control.is(y, j, z)) -> {Me.Read(x, 0, j) == Me.Read(y, 0, j) : Mu()}:
  Equal.trans(Mu(), Me.Read(x, 0, j), Some{z}, Me.Read(y, 0, j), a, Equal.sym(Mu(), Me.Read(y, 0, j), Some{z}, b))

# LEMMA: nobody asks now
def status(+a: U32, +k: U32, +t: Nat, +two: Nat, +w: Mm.Buffers, +v: Mm.Buffers, +d: Mm.Buffer, +e: Mm.Buffer, b: Both(a, k, w, v)) -> N.Status.first(two, B.G(a, k, t, w, d, e), Up(a, k, t, v)):
  match b:
    case Tuple{_, Tuple{Tuple{+f, +g}, Tuple{+hw, +hv}}}:
      Inl{(B.zero(a, k, t, w, d, e, f, B.has.le(w, 0n, 38n, {==}, {==}, {==}, hw)), Inl{lane.zero(a, k, t, v, g, B.has.le(v, 0n, 38n, {==}, {==}, {==}, hv))})}

# LEMMA: an answer that waits is the lane's too
def unread(+a: U32, +k: U32, +t: Nat, +w: Mm.Buffers, +v: Mm.Buffers, +d: Mm.Buffer, +e: Mm.Buffer, +c3: {Me.Read(w, 0, 3) == Me.Read(v, 0, 3) : Mu()}, +v5: S.Control.is(v, 5, 0), b: Both(a, k, w, v)) -> N.Unread(True{}, B.G(a, k, t, w, d, e), Up(a, k, t, v)):
  match b:
    case Tuple{+pa, Tuple{Tuple{+f, +g}, Tuple{+hw, +hv}}}:
      +x = {B.G(a, k, t, w, d, e) : Mm.Buffers}
      +y = {Up(a, k, t, v) : Mm.Buffers}
      Inr{((join(x, y, 5, 0, B.five(a, k, t, w, d, e, f, B.has.le(w, 5n, 38n, {==}, {==}, {==}, hw)), lane.five(a, k, t, v, g, v5)),
        (join(x, y, 4, k, B.four(a, k, t, w, d, e, pa, f, B.has.le(w, 4n, 38n, {==}, {==}, {==}, hw)), lane.four(a, k, t, v, pa, g, B.has.le(v, 4n, 38n, {==}, {==}, {==}, hv))),
          (word(a, k, t, w, v, d, e, 3, ({==}, ({==}, {==})), {==}, pa, f, g, hw, hv, c3), Unit{}))),
        Inl{lane.zero(a, k, t, v, g, B.has.le(v, 0n, 38n, {==}, {==}, {==}, hv))})}
