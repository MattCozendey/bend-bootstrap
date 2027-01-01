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

# The notes can be put on g
# -------------------------

def wider(+a: U32, +k: U32, +tt: Nat, +w: Mm.Buffers, +d: Mm.Buffer, +e: Mm.Buffer, +dw: {Mm.Buffers.at(w, 1) == Some{d} : MB()}, +le: Gc.Le(U32.to_nat(Mm.Buffer.size(d)), U32.to_nat(Mm.Buffer.size(e)))) -> Gh.Wider(w, B.G(a, k, tt, w, d, e)):
  (Mm.Buffer.size(d), (Mm.Buffer.size(e), ((B.size.d(w, d, dw), B.size.one(a, k, tt, w, d, e)), le)))

def went.put(+ps: O.Ps(), +old: Nat, +two: Nat, +a: U32, +k: U32, +tt: Nat, +w: Mm.Buffers, +d: Mm.Buffer, +e: Mm.Buffer, +v: Mm.Buffers, +t: Mm.Buffers, +la: Bool, +next: Bool, +fs: S.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), +gr: Q.Grows(v, Up(a, k, tt, v), 1), +b: Both(a, k, w, v), +o: Gh.Ones(ps), +p: {O.Puts(ps, w) == Some{t} : O.Ms()}, +m: Bo.Two(w, Up(a, k, tt, v), d, e), +x: Bo.Bond(ps, old, two, w, t, v), +ah: Ahead(two, w, B.G(a, k, tt, w, d, e), la, next), +un: N.Unread(next, B.G(a, k, tt, w, d, e), Up(a, k, tt, v)),
  c: Gh.Puts.some(ps, B.G(a, k, tt, w, d, e))) -> Went(ps, old, two, Act(a, k), tt, w, t, v, la, next):
  match m c:
    case Tuple{Tuple{+dw, +eu}, +y} Tuple{+t2, +p2}:
      +h = {((dw, eu), (y, (o, (p, p2)))) : Wk.Mem(ps, Act(a, k), tt, w, d, e, Up(a, k, tt, v), t, t2)}
      (d, (e, (t2, (ah, ((status(a, k, tt, two, w, v, d, e, b), un), (h, bond(ps, old, two, a, k, tt, w, d, e, v, t, t2, fs, h, gr, b, p2, eu, x)))))))

# LEMMA
def went(+ps: O.Ps(), +old: Nat, +two: Nat, +a: U32, +k: U32, +tt: Nat, +w: Mm.Buffers, +d: Mm.Buffer, +e: Mm.Buffer, +v: Mm.Buffers, +t: Mm.Buffers, +la: Bool, +next: Bool, +fs: S.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), +gr: Q.Grows(v, Up(a, k, tt, v), 1), +b: Both(a, k, w, v), +ah: Ahead(two, w, B.G(a, k, tt, w, d, e), la, next), +un: N.Unread(next, B.G(a, k, tt, w, d, e), Up(a, k, tt, v)), m: Bo.Two(w, Up(a, k, tt, v), d, e), x: Bo.Bond(ps, old, two, w, t, v)) -> Went(ps, old, two, Act(a, k), tt, w, t, v, la, next):
  match m x:
    case Tuple{Tuple{+dw, +eu}, Tuple{+sh, +le}} Tuple{Tuple{+o, +p}, +y}:
      went.put(ps, old, two, a, k, tt, w, d, e, v, t, la, next, fs, gr, b, o, p, ((dw, eu), (sh, le)), ((o, p), y), ah, un, Gh.can(ps, w, B.G(a, k, tt, w, d, e), t, o, wider(a, k, tt, w, d, e, dw, le), p))

# The program asked
# -----------------

def Said(+a: U32, +k: U32, +tt: Nat, +two: Nat, +w: Mm.Buffers, +v: Mm.Buffers, +d: Mm.Buffer, +e: Mm.Buffer) -> Data:
  Gc.And(Gc.And(H.Fine(v, Act(a, k)), Bo.Two(w, Up(a, k, tt, v), d, e)), Gc.And(Gc.And(S.Control.is(v, 3, a), S.Link.is(v, two, G.At.asks(), a)), N.Pages.more(v, a, k)))

def lane.has(+two: Nat, +v: Mm.Buffers, +x: U32, +fs: S.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), h: S.Link.is(v, two, G.At.asks(), x)) -> H.Has(v, 38):
  Bo.lane.has(two, v, x, 38n, fs, K.le.trans(38n, Bo.far.at(two), Nat.add(Sl.Slice.links(two), 123n), Bo.first.le(two), Bo.far.le(two)), h)

# no fewer than before
def more.le(+w: Mm.Buffers, +a: U32, +k: U32, m: N.Pages.more(w, a, k)) -> Hp.Ex(U32, p => Gc.And(N.Pages.are(w, a, p), S.Yes(U32.is_le(p, k)))):
  match m:
    case Tuple{_, Tuple{+p, Tuple{_, Tuple{x, Inl{e}}}}}:
      (p, (x, (%e : S.Yes(U32.is_le(p, _)); %Equal.sym(Bool, U32.is_le(p, p), Nat.is_le(U32.to_nat(p), U32.to_nat(p)), Na.le.to(p, p)) : S.Yes(_); K.le.refl(U32.to_nat(p)))))
    case Tuple{+y, Tuple{+p, Tuple{_, Tuple{x, Inr{l}}}}}:
      (p, (x, (%Equal.sym(Bool, U32.is_le(p, k), Nat.is_le(U32.to_nat(p), U32.to_nat(k)), Na.le.to(p, k)) : S.Yes(_); K.le.trans(U32.to_nat(p), Nat.add(U32.to_nat(p), U32.to_nat(y)), U32.to_nat(k), K.le.add(U32.to_nat(p), U32.to_nat(y)), l))))

def step.one(+k: U32, +tt: Nat, +two: Nat, +w: Mm.Buffers, +d: Mm.Buffer, +e: Mm.Buffer, +fs: S.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), +h: B.Here(1, k, two, w, d, e), +as: B.Asked(1, k, w), +se: {Mm.Buffer.size(e) == U32.mul(k, 16384) : U32}, x: Hp.Ex(U32, p => Gc.And(N.Pages.are(w, 1, p), S.Yes(U32.is_le(p, k))))) -> B.Step(1, k, tt, two, w, d, e):
  match x:
    case Tuple{+p, Tuple{+pw, +lp}}:
      B.one(k, tt, two, w, d, e, p, fs, h, as, se, pw, lp)

def step.two(+k: U32, +tt: Nat, +two: Nat, +w: Mm.Buffers, +d: Mm.Buffer, +e: Mm.Buffer, +fs: S.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), +h: B.Here(2, k, two, w, d, e), +w0: S.Control.is(w, 0, 4), +w3: S.Control.is(w, 3, 2), +m: N.Pages.more(w, 2, k), +dw: {Mm.Buffers.at(w, 1) == Some{d} : MB()}, +se: {Mm.Buffer.size(e) == Mm.Buffer.size(d) : U32}, x: Hp.Ex(U32, p => N.Pages.are(w, 1, p))) -> B.Step(2, k, tt, two, w, d, e):
  match x:
    case Tuple{+p, +pw}:
      B.two(k, tt, two, w, d, e, p, fs, h, Inr{(w0, (w3, m))}, w0, w3, dw, se, pw)

def ahead(+two: Nat, +w: Mm.Buffers, +g: Mm.Buffers, +la: Bool, +next: Bool, n: N.Break.next(la, w, g, next), s: Gc.And(N.Break.puts(w, g, two), N.Served(0n, w, g))) -> Ahead(two, w, g, la, next):
  match s:
    case Tuple{p, v}:
      (p, (n, v))

# what every question brings: k is a count, and the buffers of the lane are whole
def Here(+ps: O.Ps(), +old: Nat, +two: Nat, +k: U32, +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers) -> Data:
  Gc.And(Gc.And(S.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), Bo.Bond(ps, old, two, w, t, v)), Gc.And(S.Yes(U32.is_lt(k, 65536)), Gc.And(H.Whole(v, 1), H.Whole(v, 2))))

def said.one(+ps: O.Ps(), +old: Nat, +two: Nat, +k: U32, +tt: Nat, +w: Mm.Buffers, +d: Mm.Buffer, +e: Mm.Buffer, +v: Mm.Buffers, +t: Mm.Buffers, +la: Bool, +v0: S.Control.is(v, 0, 4), +v5: S.Control.is(v, 5, 0), +s5: Bo.Same5(w, v), +gr: Q.Grows(v, Up(1, k, tt, v), 1), z: Here(ps, old, two, k, w, t, v), y: Said(1, k, tt, two, w, v, d, e)) -> Went(ps, old, two, Act(1, k), tt, w, t, v, la, True{}):
  match z y:
    case Tuple{Tuple{+fs, +x}, Tuple{+lk, Tuple{_, +h2}}} Tuple{Tuple{+f, Tuple{Tuple{+dw, +eu}, +y}}, Tuple{Tuple{+v3, +as}, +m}}:
      +tw = {((dw, eu), y) : Bo.Two(w, Up(1, k, tt, v), d, e)}
      +hv = {lane.has(two, v, 1, fs, as) : H.Has(v, 38)}
      +q = {Bo.asked.said(ps, old, two, w, t, v, 1, k, Inl{{==}}, x, v0, v3, m, s5) : Gc.And(S.Control.is(w, 0, 4), Gc.And(S.Control.is(w, 3, 1), N.Pages.more(w, 1, k)))}
      +b = {(Inl{{==}}, ((Bo.fine(ps, old, two, w, t, v, 1, k, x, f), f), (Bo.walk.has(ps, old, two, w, t, v, 1, fs, x, as), hv))) : Both(1, k, w, v)}
      went(ps, old, two, 1, k, tt, w, d, e, v, t, la, True{}, fs, gr, b,
        ahead(two, w, B.G(1, k, tt, w, d, e), la, True{}, B.next.said(la, w, B.G(1, k, tt, w, d, e), K.p2.fst(S.Control.is(w, 0, 4), Gc.And(S.Control.is(w, 3, 1), N.Pages.more(w, 1, k)), q)),
          step.one(k, tt, two, w, d, e, fs, Bo.here(ps, old, two, w, t, v, Up(1, k, tt, v), 1, k, 1, d, e, fs, x, Inl{{==}}, f, lk, h2, as, tw), Inr{q}, Bo.new.one(k, tt, v, e, f, B.has.le(v, 4n, 38n, {==}, {==}, {==}, hv), eu),
            more.le(w, 1, k, K.p2.snd(S.Control.is(w, 3, 1), N.Pages.more(w, 1, k), K.p2.snd(S.Control.is(w, 0, 4), Gc.And(S.Control.is(w, 3, 1), N.Pages.more(w, 1, k)), q))))),
        unread(1, k, tt, w, v, d, e, Bo.word.three(w, v, s5), v5, b), tw, x)

def walk.pages(+ps: O.Ps(), +old: Nat, +two: Nat, +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +x: Bo.Bond(ps, old, two, w, t, v), h: Hp.Ex(U32, p => N.Pages.are(v, 1, p))) -> Hp.Ex(U32, p => N.Pages.are(w, 1, p)):
  match h:
    case Tuple{+p, +pv}:
      (p, Bo.are(ps, old, two, w, t, v, 1, p, Inl{{==}}, x, pv))

def said.two(+ps: O.Ps(), +old: Nat, +two: Nat, +k: U32, +tt: Nat, +w: Mm.Buffers, +d: Mm.Buffer, +e: Mm.Buffer, +v: Mm.Buffers, +t: Mm.Buffers, +la: Bool, +v0: S.Control.is(v, 0, 4), +v5: S.Control.is(v, 5, 0), +s5: Bo.Same5(w, v), +gr: Q.Grows(v, Up(2, k, tt, v), 1), z: Here(ps, old, two, k, w, t, v), y: Said(2, k, tt, two, w, v, d, e)) -> Went(ps, old, two, Act(2, k), tt, w, t, v, la, True{}):
  match z y:
    case Tuple{Tuple{+fs, +x}, Tuple{+lk, Tuple{+h1, +h2}}} Tuple{Tuple{+f, Tuple{Tuple{+dw, +eu}, +y}}, Tuple{Tuple{+v3, +as}, +m}}:
      +tw = {((dw, eu), y) : Bo.Two(w, Up(2, k, tt, v), d, e)}
      +hv = {lane.has(two, v, 2, fs, as) : H.Has(v, 38)}
      +q = {Bo.asked.said(ps, old, two, w, t, v, 2, k, Inr{{==}}, x, v0, v3, m, s5) : Gc.And(S.Control.is(w, 0, 4), Gc.And(S.Control.is(w, 3, 2), N.Pages.more(w, 2, k)))}
      +q0 = {K.p2.fst(S.Control.is(w, 0, 4), Gc.And(S.Control.is(w, 3, 2), N.Pages.more(w, 2, k)), q) : S.Control.is(w, 0, 4)}
      +q1 = {K.p2.snd(S.Control.is(w, 0, 4), Gc.And(S.Control.is(w, 3, 2), N.Pages.more(w, 2, k)), q) : Gc.And(S.Control.is(w, 3, 2), N.Pages.more(w, 2, k))}
      +b = {(Inr{{==}}, ((Bo.fine(ps, old, two, w, t, v, 2, k, x, f), f), (Bo.walk.has(ps, old, two, w, t, v, 2, fs, x, as), hv))) : Both(2, k, w, v)}
      went(ps, old, two, 2, k, tt, w, d, e, v, t, la, True{}, fs, gr, b,
        ahead(two, w, B.G(2, k, tt, w, d, e), la, True{}, B.next.said(la, w, B.G(2, k, tt, w, d, e), q0),
          step.two(k, tt, two, w, d, e, fs, Bo.here(ps, old, two, w, t, v, Up(2, k, tt, v), 2, k, 2, d, e, fs, x, Inr{{==}}, f, lk, h2, as, tw), q0, K.p2.fst(S.Control.is(w, 3, 2), N.Pages.more(w, 2, k), q1), K.p2.snd(S.Control.is(w, 3, 2), N.Pages.more(w, 2, k), q1), dw, Bo.new.two(ps, old, two, w, t, k, tt, v, d, e, x, dw, eu),
            walk.pages(ps, old, two, w, t, v, x, Bo.whole.pages(v, 1, h1)))),
        unread(2, k, tt, w, v, d, e, Bo.word.three(w, v, s5), v5, b), tw, x)

# LEMMA: the answer to the program
def said.of(+a: U32, +ps: O.Ps(), +old: Nat, +two: Nat, +k: U32, +tt: Nat, +w: Mm.Buffers, +d: Mm.Buffer, +e: Mm.Buffer, +v: Mm.Buffers, +t: Mm.Buffers, +la: Bool, pa: H.Place(a), +v0: S.Control.is(v, 0, 4), +v5: S.Control.is(v, 5, 0), +s5: Bo.Same5(w, v), +gr: Q.Grows(v, Up(a, k, tt, v), 1), +z: Here(ps, old, two, k, w, t, v), +y: Said(a, k, tt, two, w, v, d, e)) -> Went(ps, old, two, Act(a, k), tt, w, t, v, la, True{}):
  match pa:
    case Inl{+q}:
      %Equal.sym(U32, a, 1, q) : Went(ps, old, two, Act(_, k), tt, w, t, v, la, True{})
      said.one(ps, old, two, k, tt, w, d, e, v, t, la, v0, v5, s5, (%q : Q.Grows(v, Up(_, k, tt, v), 1); gr), z, (%q : Said(_, k, tt, two, w, v, d, e); y))
    case Inr{+q}:
      %Equal.sym(U32, a, 2, q) : Went(ps, old, two, Act(_, k), tt, w, t, v, la, True{})
      said.two(ps, old, two, k, tt, w, d, e, v, t, la, v0, v5, s5, (%q : Q.Grows(v, Up(_, k, tt, v), 1); gr), z, (%q : Said(_, k, tt, two, w, v, d, e); y))

# The lane asked for itself
# -------------------------

def lt.le(+p: U32, +k: U32, h: S.Yes(U32.is_lt(p, k))) -> S.Yes(U32.is_le(p, k)):
  %Equal.sym(Bool, U32.is_le(p, k), Nat.is_le(U32.to_nat(p), U32.to_nat(k)), Na.le.to(p, k)) : S.Yes(_)
  K.lt.weak(U32.to_nat(p), U32.to_nat(k), (%Na.lt.to(p, k) : S.Yes(_); h))

# LEMMA: then the walk asks for nothing, and has more pages in the next step
def more.of(+ps: O.Ps(), +old: Nat, +two: Nat, +k: U32, +tt: Nat, +w: Mm.Buffers, +d: Mm.Buffer, +e: Mm.Buffer, +v: Mm.Buffers, +t: Mm.Buffers, +f: H.Fine(v, Act(1, k)), +as: S.Link.is(v, two, G.At.asks(), 0), +w0: S.Control.is(w, 0, 0), +gr: Q.Grows(v, Up(1, k, tt, v), 1), z: Here(ps, old, two, k, w, t, v), y: Bo.Two(w, Up(1, k, tt, v), d, e), q: Hp.Ex(U32, p => Gc.And(N.Pages.are(v, 1, p), S.Yes(U32.is_lt(p, k))))) -> Went(ps, old, two, Act(1, k), tt, w, t, v, False{}, False{}):
  match z y q:
    case Tuple{Tuple{+fs, +x}, Tuple{+lk, Tuple{_, +h2}}} Tuple{Tuple{+dw, +eu}, +y} Tuple{+p, Tuple{+pv, +lt}}:
      +tw = {((dw, eu), y) : Bo.Two(w, Up(1, k, tt, v), d, e)}
      +hv = {lane.has(two, v, 0, fs, as) : H.Has(v, 38)}
      +b = {(Inl{{==}}, ((Bo.fine(ps, old, two, w, t, v, 1, k, x, f), f), (Bo.walk.has(ps, old, two, w, t, v, 0, fs, x, as), hv))) : Both(1, k, w, v)}
      +se = {Bo.new.one(k, tt, v, e, f, B.has.le(v, 4n, 38n, {==}, {==}, {==}, hv), eu) : {Mm.Buffer.size(e) == U32.mul(k, 16384) : U32}}
      +pw = {Bo.are(ps, old, two, w, t, v, 1, p, Inl{{==}}, x, pv) : N.Pages.are(w, 1, p)}
      went(ps, old, two, 1, k, tt, w, d, e, v, t, False{}, False{}, fs, gr, b,
        ahead(two, w, B.G(1, k, tt, w, d, e), False{}, False{}, B.next.more(k, tt, w, d, e, p, w0, lk, se, pw, lt), B.one(k, tt, two, w, d, e, p, fs, Bo.here(ps, old, two, w, t, v, Up(1, k, tt, v), 1, k, 0, d, e, fs, x, Inl{{==}}, f, lk, h2, as, tw), Inl{w0}, se, pw, lt.le(p, k, lt))),
        Inl{{==}}, tw, x)
