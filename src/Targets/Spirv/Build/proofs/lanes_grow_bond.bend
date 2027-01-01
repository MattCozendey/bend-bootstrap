# What the walk of the first lane shares with the lane
# ====================================================
#
# w: the buffers at the end of the walk; t: w with the notes ps; v: what the first lane has. The clauses of N.Lane.goes say that t and v agree where the lane looks. Here it follows that the host's answer to v is also one to w: the
# premises of ./lanes_grow_break.bend.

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

def MB() -> Data:
  Maybe<&2, Mm.Buffer>

def Mu() -> Data:
  Maybe<&2, U32>

def Act(+a: U32, +k: U32) -> H.Act:
  H.Act.more{a, k}

# what the clauses say, for the first lane
def Bond(+ps: O.Ps(), +old: Nat, +two: Nat, +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Gh.Ones(ps), {O.Puts(ps, w) == Some{t} : O.Ms()}), Gc.And(Gc.And(Sc.Buffer.same(t, v, 2), Hp.Ex(U32, n => Gc.And({W.Size(t, 1) == Some{n} : Mu()}, Gc.And({W.Size(v, 1) == Some{n} : Mu()}, S.Words.both(Nat.sub(U32.to_nat(n), old), t, 1, old, v, 1, old))))),
    Gc.And(Gc.And(Sc.Buffer.same(t, v, 3), S.Words.both(Nat.sub(Sl.Slice.links(two), 16n), t, 0, 16n, v, 0, 16n)), N.Scan.same(t, v, two))))

# The sizes
# ---------

def same.at(+ps: O.Ps(), +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +b: U32, +h: H.No(U32.is_eq(b, 1)), +o: Gh.Ones(ps), +p: {O.Puts(ps, w) == Some{t} : O.Ms()}, +e: {Mm.Buffers.at(t, b) == Mm.Buffers.at(v, b) : MB()}) -> {Mm.Buffers.at(w, b) == Mm.Buffers.at(v, b) : MB()}:
  Equal.trans(MB(), Mm.Buffers.at(w, b), Mm.Buffers.at(t, b), Mm.Buffers.at(v, b), Equal.sym(MB(), Mm.Buffers.at(t, b), Mm.Buffers.at(w, b), Gh.keep(ps, w, t, b, o, h, p)), e)

def arrays(+ps: O.Ps(), +old: Nat, +two: Nat, +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, h: Bond(ps, old, two, w, t, v)) -> {Mm.Buffers.at(w, 2) == Mm.Buffers.at(v, 2) : MB()}:
  match h:
    case Tuple{Tuple{+o, +p}, Tuple{Tuple{+e, _}, _}}:
      same.at(ps, w, t, v, 2, {==}, o, p, e)

def size.one(+ps: O.Ps(), +old: Nat, +two: Nat, +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, h: Bond(ps, old, two, w, t, v)) -> Hp.Ex(U32, n => Gc.And({W.Size(w, 1) == Some{n} : Mu()}, {W.Size(v, 1) == Some{n} : Mu()})):
  match h:
    case Tuple{Tuple{+o, +p}, Tuple{Tuple{_, Tuple{+n, Tuple{+st, Tuple{+sv, _}}}}, _}}:
      (n, (Equal.trans(Mu(), W.Size(w, 1), W.Size(t, 1), Some{n}, Equal.sym(Mu(), W.Size(t, 1), W.Size(w, 1), Gh.long(ps, w, t, 1, o, p)), st), sv))

def one.as(+w: Mm.Buffers, +v: Mm.Buffers, e: Hp.Ex(U32, n => Gc.And({W.Size(w, 1) == Some{n} : Mu()}, {W.Size(v, 1) == Some{n} : Mu()}))) -> {W.Size(w, 1) == W.Size(v, 1) : Mu()}:
  match e:
    case Tuple{+n, Tuple{+a, +b}}:
      Equal.trans(Mu(), W.Size(w, 1), Some{n}, W.Size(v, 1), a, Equal.sym(Mu(), W.Size(v, 1), Some{n}, b))

# LEMMA: both have the same sizes
def sizes(+ps: O.Ps(), +old: Nat, +two: Nat, +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +a: U32, pa: H.Place(a), +h: Bond(ps, old, two, w, t, v)) -> {W.Size(w, a) == W.Size(v, a) : Mu()}:
  match pa:
    case Inl{e}:
      %Equal.sym(U32, a, 1, e) : {W.Size(w, _) == W.Size(v, _) : Mu()}
      one.as(w, v, size.one(ps, old, two, w, t, v, h))
    case Inr{e}:
      %Equal.sym(U32, a, 2, e) : {W.Size(w, _) == W.Size(v, _) : Mu()}
      Equal.cong(MB(), Mu(), m => W.Size.of(m), Mm.Buffers.at(w, 2), Mm.Buffers.at(v, 2), arrays(ps, old, two, w, t, v, h))

def fine(+ps: O.Ps(), +old: Nat, +two: Nat, +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +a: U32, +k: U32, +h: Bond(ps, old, two, w, t, v), f: H.Fine(v, Act(a, k))) -> H.Fine(w, Act(a, k)):
  match f:
    case Tuple{+pa, Tuple{pg, Tuple{+n, Tuple{+s, le}}}}:
      (pa, (pg, (n, (Equal.trans(Mu(), W.Size(w, a), W.Size(v, a), Some{n}, sizes(ps, old, two, w, t, v, a, pa, h), s), le))))

def are(+ps: O.Ps(), +old: Nat, +two: Nat, +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +a: U32, +p: U32, +pa: H.Place(a), +h: Bond(ps, old, two, w, t, v), x: N.Pages.are(v, a, p)) -> N.Pages.are(w, a, p):
  match x:
    case Tuple{l, +s}:
      (l, Equal.trans(Mu(), W.Size(w, a), W.Size(v, a), Some{U32.mul(p, 16384)}, sizes(ps, old, two, w, t, v, a, pa, h), s))

def whole.pages(+v: Mm.Buffers, +b: U32, h: H.Whole(v, b)) -> Hp.Ex(U32, p => N.Pages.are(v, b, p)):
  match h:
    case Tuple{+n, Tuple{+s, Tuple{l, +m}}}:
      (U32.div(n, 16384), (l, (%Equal.sym(U32, U32.mul(U32.div(n, 16384), 16384), n, m) : {W.Size(v, b) == Some{_} : Mu()}; s)))

# The two memories
# ----------------

def there(m: MB(), +v: Mm.Buffers, +b: U32, +n: U32, +e: {Mm.Buffers.at(v, b) == m : MB()}, h: {W.Size.of(m) == Some{n} : Mu()}) -> H.Sized(v, b, n):
  match m:
    case None{}:
      K.none.some(U32, H.Sized(v, b, n), n, h)
    case Some{+d}:
      (d, (e, K.some.inj(U32, Mm.Buffer.size(d), n, h)))

# d: the memory of the walk; e: that of the lane after the answer
def Two(+w: Mm.Buffers, +u: Mm.Buffers, +d: Mm.Buffer, +e: Mm.Buffer) -> Data:
  Gc.And(Gc.And({Mm.Buffers.at(w, 1) == Some{d} : MB()}, {Mm.Buffers.at(u, 1) == Some{e} : MB()}), Gc.And(Gh.Short(d), Gc.Le(U32.to_nat(Mm.Buffer.size(d)), U32.to_nat(Mm.Buffer.size(e)))))

def two.in(+w: Mm.Buffers, +u: Mm.Buffers, +n: U32, +m: U32, +pg: S.Yes(U32.is_le(n, 1073741824)), +le: Gc.Le(U32.to_nat(n), U32.to_nat(m)), a: H.Sized(w, 1, n), b: H.Sized(u, 1, m)) -> Hp.Ex(Mm.Buffer, d => Hp.Ex(Mm.Buffer, e => Two(w, u, d, e))):
  match a b:
    case Tuple{+d, Tuple{+x, +s}} Tuple{+e, Tuple{+y, +r}}:
      (d, (e, ((x, y), ((%Equal.sym(U32, Mm.Buffer.size(d), n, s) : S.Yes(U32.is_le(_, 1073741824)); pg), (%Equal.sym(U32, Mm.Buffer.size(d), n, s) : Gc.Le(U32.to_nat(_), U32.to_nat(Mm.Buffer.size(e))); %Equal.sym(U32, Mm.Buffer.size(e), m, r) : Gc.Le(U32.to_nat(n), U32.to_nat(_)); le)))))

def two.of(+w: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +e: {W.Size(w, 1) == W.Size(v, 1) : Mu()}, h: H.Whole(v, 1), g: Q.Grows(v, u, 1)) -> Hp.Ex(Mm.Buffer, d => Hp.Ex(Mm.Buffer, e => Two(w, u, d, e))):
  match h g:
    case Tuple{+n, Tuple{+s, +pg}} Tuple{_, Tuple{+n2, Tuple{+m, Tuple{Tuple{+s2, +sm}, +le}}}}:
      +q = {K.some.inj(U32, n2, n, Equal.trans(Mu(), Some{n2}, W.Size(v, 1), Some{n}, Equal.sym(Mu(), W.Size(v, 1), Some{n2}, s2), s)) : {n2 == n : U32}}
      two.in(w, u, n, m, B.top(n, pg), (%q : Gc.Le(U32.to_nat(_), U32.to_nat(m)); le), there(Mm.Buffers.at(w, 1), w, 1, n, {==}, Equal.trans(Mu(), W.Size(w, 1), W.Size(v, 1), Some{n}, e, s)), there(Mm.Buffers.at(u, 1), u, 1, m, {==}, sm))

# LEMMA: they are there, and the new one is not shorter
def memories(+ps: O.Ps(), +old: Nat, +two: Nat, +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +h: Bond(ps, old, two, w, t, v), +hw: H.Whole(v, 1), +g: Q.Grows(v, u, 1)) -> Hp.Ex(Mm.Buffer, d => Hp.Ex(Mm.Buffer, e => Two(w, u, d, e))):
  two.of(w, v, u, sizes(ps, old, two, w, t, v, 1, Inl{{==}}, h), hw, g)

# The words of control
# --------------------

def zero.at(+ps: O.Ps(), +old: Nat, +two: Nat, +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, h: Bond(ps, old, two, w, t, v)) -> {Mm.Buffers.at(t, 0) == Mm.Buffers.at(w, 0) : MB()}:
  match h:
    case Tuple{Tuple{+o, +p}, _}:
      Gh.keep(ps, w, t, 0, o, {==}, p)

def high.t(+ps: O.Ps(), +old: Nat, +two: Nat, +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +p: Nat, +lt: {Nat.is_lt(p, Nat.sub(Sl.Slice.links(two), 16n)) == True{} : Bool}, h: Bond(ps, old, two, w, t, v)) -> {Me.Read(t, 0, Gr.U(Nat.add(16n, p))) == Me.Read(v, 0, Gr.U(Nat.add(16n, p))) : Mu()}:
  match h:
    case Tuple{_, Tuple{_, Tuple{Tuple{_, +x}, _}}}:
      Bh.both.at(Nat.sub(Sl.Slice.links(two), 16n), p, t, 0, 16n, v, lt, x)

# LEMMA: from the word 16 on
def high(+ps: O.Ps(), +old: Nat, +two: Nat, +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +p: Nat, +lt: {Nat.is_lt(p, Nat.sub(Sl.Slice.links(two), 16n)) == True{} : Bool}, +h: Bond(ps, old, two, w, t, v)) -> {Me.Read(w, 0, Gr.U(Nat.add(16n, p))) == Me.Read(v, 0, Gr.U(Nat.add(16n, p))) : Mu()}:
  Equal.trans(Mu(), Me.Read(w, 0, Gr.U(Nat.add(16n, p))), Me.Read(t, 0, Gr.U(Nat.add(16n, p))), Me.Read(v, 0, Gr.U(Nat.add(16n, p))), Equal.sym(Mu(), Me.Read(t, 0, Gr.U(Nat.add(16n, p))), Me.Read(w, 0, Gr.U(Nat.add(16n, p))), Q.at.read(w, t, 0, Gr.U(Nat.add(16n, p)), zero.at(ps, old, two, w, t, v, h))),
    high.t(ps, old, two, w, t, v, p, lt, h))

def scan.t(+ps: O.Ps(), +old: Nat, +two: Nat, +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, h: Bond(ps, old, two, w, t, v)) -> Q.Same.at(t, v, Nat.add(Nat.add(Sl.Slice.links(two), 96n), 0n)):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{x, _}}}}}}}:
      x
