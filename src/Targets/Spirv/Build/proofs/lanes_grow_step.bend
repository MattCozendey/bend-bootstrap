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

# The step
# --------

def Ghost(+a: U32, +k: U32, +t: Nat, +w: Mm.Buffers, +d: Mm.Buffer, +e: Mm.Buffer) -> Mm.Buffers:
  B.G(a, k, t, w, d, e)

# the walk may go on so
def Ahead(+two: Nat, +w: Mm.Buffers, +g: Mm.Buffers, +la: Bool, +next: Bool) -> Data:
  Gc.And(N.Break.puts(w, g, two), Gc.And(N.Break.next(la, w, g, next), N.Served(0n, w, g)))

def Went.at(+ps: O.Ps(), +old: Nat, +two: Nat, +x: H.Act, +tt: Nat, +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +la: Bool, +next: Bool, +d: Mm.Buffer, +e: Mm.Buffer, +t2: Mm.Buffers) -> Data:
  Gc.And(Ahead(two, w, Gh.Ghost(x, tt, w, d, e), la, next), Gc.And(Gc.And(N.Status.first(two, Gh.Ghost(x, tt, w, d, e), Gh.Up(x, tt, v)), N.Unread(next, Gh.Ghost(x, tt, w, d, e), Gh.Up(x, tt, v))), Gc.And(Wk.Mem(ps, x, tt, w, d, e, Gh.Up(x, tt, v), t, t2), Bo.Bond(ps, old, two, Gh.Ghost(x, tt, w, d, e), t2, Gh.Up(x, tt, v)))))

def Went(+ps: O.Ps(), +old: Nat, +two: Nat, +x: H.Act, +tt: Nat, +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +la: Bool, +next: Bool) -> Data:
  Hp.Ex(Mm.Buffer, d => Hp.Ex(Mm.Buffer, e => Hp.Ex(Mm.Buffers, t2 => Went.at(ps, old, two, x, tt, w, t, v, la, next, d, e, t2))))

# The same notes, and what is shared then
# ---------------------------------------

def none(+m: Nat, +old: Nat, h: {Nat.is_le(old, m) == False{} : Bool}) -> {Nat.sub(m, old) == 0n : Nat}:
  match m old:
    case 0n 0n:
      {==}
    case 0n 1n++_:
      {==}
    case 1n++a 0n:
      K.ft({1n+a == 0n : Nat}, h)
    case 1n++a 1n++b:
      none(a, b, h)

def old.if(q: Bool, +ps: O.Ps(), +old: Nat, +m: U32, +n: U32, +x: H.Act, +tt: Nat, +w: Mm.Buffers, +d: Mm.Buffer, +e: Mm.Buffer, +v: Mm.Buffers, +u: Mm.Buffers, +t: Mm.Buffers, +t2: Mm.Buffers, +h: Wk.Mem(ps, x, tt, w, d, e, u, t, t2), +gr: Q.Grows(v, u, 1), +sm: {W.Size(t, 1) == Some{n} : Mu()}, +sv: {W.Size(v, 1) == Some{n} : Mu()}, +s: S.Words.both(Nat.sub(U32.to_nat(n), old), t, 1, old, v, 1, old), +eq: {Nat.is_le(old, U32.to_nat(m)) == q : Bool}) ->
  S.Words.both(Nat.sub(U32.to_nat(m), old), t2, 1, old, u, 1, old):
  match q eq:
    case True{} +eq:
      Wk.old(Nat.sub(U32.to_nat(m), old), old, n, ps, x, tt, w, d, e, v, u, t, t2, h, gr, sm, sv, (%Equal.sym(Nat, Nat.add(old, Nat.sub(U32.to_nat(m), old)), U32.to_nat(m), K.le.sub(old, U32.to_nat(m), eq)) : S.Yes(Nu.fits(Nm.n32(), _)); B.small(m)), s)
    case False{} +eq:
      %Equal.sym(Nat, Nat.sub(U32.to_nat(m), old), 0n, none(U32.to_nat(m), old, eq)) : S.Words.both(_, t2, 1, old, u, 1, old)
      Unit{}

# the sizes and the words of the memory
def grown(+ps: O.Ps(), +old: Nat, +a: U32, +k: U32, +tt: Nat, +w: Mm.Buffers, +d: Mm.Buffer, +e: Mm.Buffer, +v: Mm.Buffers, +t: Mm.Buffers, +t2: Mm.Buffers, +h: Wk.Mem(ps, Act(a, k), tt, w, d, e, Up(a, k, tt, v), t, t2), +gr: Q.Grows(v, Up(a, k, tt, v), 1), +o: Gh.Ones(ps), +p2: {O.Puts(ps, B.G(a, k, tt, w, d, e)) == Some{t2} : O.Ms()}, +eu: {Mm.Buffers.at(Up(a, k, tt, v), 1) == Some{e} : MB()},
  x: Hp.Ex(U32, n => Gc.And({W.Size(t, 1) == Some{n} : Mu()}, Gc.And({W.Size(v, 1) == Some{n} : Mu()}, S.Words.both(Nat.sub(U32.to_nat(n), old), t, 1, old, v, 1, old))))) ->
  Hp.Ex(U32, n => Gc.And({W.Size(t2, 1) == Some{n} : Mu()}, Gc.And({W.Size(Up(a, k, tt, v), 1) == Some{n} : Mu()}, S.Words.both(Nat.sub(U32.to_nat(n), old), t2, 1, old, Up(a, k, tt, v), 1, old)))):
  match x:
    case Tuple{+n, Tuple{+sm, Tuple{+sv, +s}}}:
      +m = {Mm.Buffer.size(e) : U32}
      (m, (Equal.trans(Mu(), W.Size(t2, 1), W.Size(B.G(a, k, tt, w, d, e), 1), Some{m}, Gh.long(ps, B.G(a, k, tt, w, d, e), t2, 1, o, p2), B.size.one(a, k, tt, w, d, e)), (B.size.d(Up(a, k, tt, v), e, eu),
        old.if(Nat.is_le(old, U32.to_nat(m)), ps, old, m, n, Act(a, k), tt, w, d, e, v, Up(a, k, tt, v), t, t2, h, gr, sm, sv, s, {==}))))

def links.fit(+two: Nat, +fs: S.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two)))) -> S.Yes(Nu.fits(Nm.n32(), Nat.add(16n, Nat.sub(Sl.Slice.links(two), 16n)))):
  Nu.fits.le(Nm.n32(), Nat.add(16n, Nat.sub(Sl.Slice.links(two), 16n)), Sl.Slice.size(two), K.le.trans(Nat.add(16n, Nat.sub(Sl.Slice.links(two), 16n)), Sl.Slice.links(two), Sl.Slice.size(two), L.rest(two), L.after(two)), fs)

def scan.fit(+two: Nat, +fs: S.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two)))) -> S.Yes(Nu.fits(Nm.n32(), Nat.add(Nat.add(Sl.Slice.links(two), 96n), 4n))):
  %Equal.sym(Nat, Nat.add(Nat.add(Sl.Slice.links(two), 96n), 4n), Nat.add(Sl.Slice.links(two), 100n), K.add.assoc(Sl.Slice.links(two), 96n, 4n)) : S.Yes(Nu.fits(Nm.n32(), _))
  Bo.links.lt(two, 100n, fs, {==})

def scan.far(+two: Nat) -> Gc.Le(16n, Nat.add(Sl.Slice.links(two), 96n)):
  %K.add.comm(96n, Sl.Slice.links(two)) : Gc.Le(16n, _)
  K.le.trans(16n, 96n, Nat.add(96n, Sl.Slice.links(two)), {==}, K.le.add(96n, Sl.Slice.links(two)))

# LEMMA: what the clauses say of the lane and its walk, they say after the answer
def bond(+ps: O.Ps(), +old: Nat, +two: Nat, +a: U32, +k: U32, +tt: Nat, +w: Mm.Buffers, +d: Mm.Buffer, +e: Mm.Buffer, +v: Mm.Buffers, +t: Mm.Buffers, +t2: Mm.Buffers, +fs: S.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), +h: Wk.Mem(ps, Act(a, k), tt, w, d, e, Up(a, k, tt, v), t, t2), +gr: Q.Grows(v, Up(a, k, tt, v), 1), +b: Both(a, k, w, v), +p2: {O.Puts(ps, B.G(a, k, tt, w, d, e)) == Some{t2} : O.Ms()}, +eu: {Mm.Buffers.at(Up(a, k, tt, v), 1) == Some{e} : MB()}, x: Bo.Bond(ps, old, two, w, t, v)) ->
  Bo.Bond(ps, old, two, B.G(a, k, tt, w, d, e), t2, Up(a, k, tt, v)):
  match x:
    case Tuple{Tuple{+o, +p}, Tuple{Tuple{+e2, +m}, Tuple{Tuple{+e3, +ws}, +sc}}}:
      +g = {B.G(a, k, tt, w, d, e) : Mm.Buffers}
      +u = {Up(a, k, tt, v) : Mm.Buffers}
      +z1 = {Gh.keep(ps, w, t, 0, o, {==}, p) : {Mm.Buffers.at(t, 0) == Mm.Buffers.at(w, 0) : MB()}}
      +z2 = {Gh.keep(ps, g, t2, 0, o, {==}, p2) : {Mm.Buffers.at(t2, 0) == Mm.Buffers.at(g, 0) : MB()}}
      ((o, p2), ((Equal.trans(MB(), Mm.Buffers.at(t2, 2), Mm.Buffers.at(g, 2), Mm.Buffers.at(u, 2), Gh.keep(ps, g, t2, 2, o, {==}, p2), Gh.both(Act(a, k), tt, w, v, d, e, 2, {==}, {==}, Bo.same.at(ps, w, t, v, 2, {==}, o, p, e2))), grown(ps, old, a, k, tt, w, d, e, v, t, t2, h, gr, o, p2, eu, m)),
        ((Equal.trans(MB(), Mm.Buffers.at(t2, 3), Mm.Buffers.at(g, 3), Mm.Buffers.at(u, 3), Gh.keep(ps, g, t2, 3, o, {==}, p2), Gh.both(Act(a, k), tt, w, v, d, e, 3, {==}, {==}, Bo.same.at(ps, w, t, v, 3, {==}, o, p, e3))), words(Nat.sub(Sl.Slice.links(two), 16n), 16n, a, k, tt, w, v, d, e, t, t2, links.fit(two, fs), {==}, b, z1, z2, ws)),
          words(4n, Nat.add(Sl.Slice.links(two), 96n), a, k, tt, w, v, d, e, t, t2, scan.fit(two, fs), scan.far(two), b, z1, z2, sc))))
