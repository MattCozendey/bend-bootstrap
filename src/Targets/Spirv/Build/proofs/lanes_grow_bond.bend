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

# the word of a list of words that the scan has
def far.at(+two: Nat) -> Nat:
  Nat.add(Nat.add(Sl.Slice.links(two), 96n), 0n)

def links.lt(+two: Nat, +q: Nat, +fs: S.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), +hq: Gc.Le(1n+q, 128n)) -> S.Yes(Nu.fits(Nm.n32(), Nat.add(Sl.Slice.links(two), q))):
  Nu.fits.le(Nm.n32(), Nat.add(Sl.Slice.links(two), q), Sl.Slice.size(two), K.lt.weak(Nat.add(Sl.Slice.links(two), q), Sl.Slice.size(two), K.le.lt(Nat.add(Sl.Slice.links(two), q), Sl.Slice.size(two), Sl.link.word(two, q, hq))), fs)

# v has the link that says for which buffer the question is, so it has all words before it
def lane.has(+two: Nat, +v: Mm.Buffers, +x: U32, +p: Nat, +fs: S.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), +le: Gc.Le(p, Nat.add(Sl.Slice.links(two), 123n)), h: S.Link.is(v, two, G.At.asks(), x)) -> H.Has(v, Gr.U(p)):
  +q = {Nat.add(Sl.Slice.links(two), 123n) : Nat}
  +fq = {links.lt(two, 123n, fs, {==}) : S.Yes(Nu.fits(Nm.n32(), q))}
  B.has.le(v, p, q, Nu.fits.le(Nm.n32(), p, q, le, fq), fq, le, Q.has.move(v, v, Gr.U(q), {==}, (x, (%Equal.sym(U32, Gr.U(q), U32.add(Gr.U(Sl.Slice.links(two)), 123), Gr.nat(Sl.Slice.links(two), 123n)) : S.Control.is(v, _, x); h))))

def far.le(+two: Nat) -> Gc.Le(far.at(two), Nat.add(Sl.Slice.links(two), 123n)):
  +l = {Sl.Slice.links(two) : Nat}
  %Equal.sym(Nat, far.at(two), Nat.add(l, 96n), K.add.zero(Nat.add(l, 96n))) : Gc.Le(_, Nat.add(l, 123n))
  K.le.mono(l, 96n, 123n, {==})

def first.le(+two: Nat) -> Gc.Le(38n, far.at(two)):
  +l = {Sl.Slice.links(two) : Nat}
  %Equal.sym(Nat, far.at(two), Nat.add(l, 96n), K.add.zero(Nat.add(l, 96n))) : Gc.Le(38n, _)
  %K.add.comm(96n, l) : Gc.Le(38n, _)
  K.le.trans(38n, 96n, Nat.add(96n, l), {==}, K.le.add(96n, l))

def has.same(+v: Mm.Buffers, +w: Mm.Buffers, +j: U32, +e: {Me.Read(v, 0, j) == Me.Read(w, 0, j) : Mu()}, +h: H.Has(v, j)) -> H.Has(w, j):
  Q.has.move(v, w, j, e, Q.has.read(v, j, h))

def back.at(+w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +j: U32, +e: {Mm.Buffers.at(t, 0) == Mm.Buffers.at(w, 0) : MB()}, +f: {Me.Read(t, 0, j) == Me.Read(v, 0, j) : Mu()}) -> {Me.Read(v, 0, j) == Me.Read(w, 0, j) : Mu()}:
  Equal.trans(Mu(), Me.Read(v, 0, j), Me.Read(t, 0, j), Me.Read(w, 0, j), Equal.sym(Mu(), Me.Read(t, 0, j), Me.Read(v, 0, j), f), Q.at.read(w, t, 0, j, e))

# LEMMA: so the walk's buffers have the word 38 too
def walk.has(+ps: O.Ps(), +old: Nat, +two: Nat, +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +x: U32, +fs: S.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), +h: Bond(ps, old, two, w, t, v), +a: S.Link.is(v, two, G.At.asks(), x)) -> H.Has(w, 38):
  +q = {far.at(two) : Nat}
  +fq = {Nu.fits.le(Nm.n32(), q, Nat.add(Sl.Slice.links(two), 123n), far.le(two), links.lt(two, 123n, fs, {==})) : S.Yes(Nu.fits(Nm.n32(), q))}
  B.has.le(w, 38n, q, {==}, fq, first.le(two), has.same(v, w, Gr.U(q), back.at(w, t, v, Gr.U(q), zero.at(ps, old, two, w, t, v, h), scan.t(ps, old, two, w, t, v, h)), lane.has(two, v, x, q, fs, far.le(two), a)))

# The question
# ------------

def four.zero(-X: Type, +w: Mm.Buffers, +x: U32, +h: {U32.is_eq(x, 4) == False{} : Bool}, a: S.Control.is(w, 0, x), b: S.Control.is(w, 0, 4)) -> X:
  K.ft(X, (%K.some.inj(U32, x, 4, Equal.trans(Mu(), Some{x}, Me.Read(w, 0, 0), Some{4}, Equal.sym(Mu(), Me.Read(w, 0, 0), Some{x}, a), b)) : {U32.is_eq(_, 4) == False{} : Bool}; h))

def asks.two(-X: Type, +v: Mm.Buffers, +two: Nat, +x: U32, +y: U32, +h: {U32.is_eq(x, y) == False{} : Bool}, a: S.Link.is(v, two, G.At.asks(), x), b: S.Link.is(v, two, G.At.asks(), y)) -> X:
  K.ff(X, Equal.trans(Bool, False{}, U32.is_eq(x, y), True{}, Equal.sym(Bool, U32.is_eq(x, y), False{}, h), (%K.some.inj(U32, x, y, Equal.trans(Mu(), Some{x}, Me.Read(v, 0, U32.add(Gr.U(Sl.Slice.links(two)), G.At.asks())), Some{y}, Equal.sym(Mu(), Me.Read(v, 0, U32.add(Gr.U(Sl.Slice.links(two)), G.At.asks())), Some{x}, a), b)) : {U32.is_eq(x, _) == True{} : Bool}; Qn.eq.same(x))))

# what the walk was asked for: the words 0 to 4 are those of the lane
def Same5(+w: Mm.Buffers, +v: Mm.Buffers) -> Data:
  S.Words.both(5n, w, 0, 0n, v, 0, 0n)

def status.said(+two: Nat, +w: Mm.Buffers, +v: Mm.Buffers, +a: U32, pa: H.Place(a), +v0: S.Control.is(v, 0, 4), +as: S.Link.is(v, two, G.At.asks(), a), h: N.Status.first(two, w, v)) -> Same5(w, v):
  match pa h:
    case _ Inr{Tuple{s, _}}:
      s
    case _ Inl{Tuple{_, Inl{z}}}:
      four.zero(Same5(w, v), v, 0, {==}, z, v0)
    case Inl{e} Inl{Tuple{_, Inr{Tuple{_, k}}}}:
      asks.two(Same5(w, v), v, two, 0, 1, {==}, k, (%e : S.Link.is(v, two, G.At.asks(), _); as))
    case Inr{e} Inl{Tuple{_, Inr{Tuple{_, k}}}}:
      asks.two(Same5(w, v), v, two, 0, 2, {==}, k, (%e : S.Link.is(v, two, G.At.asks(), _); as))

def word.zero(+w: Mm.Buffers, +v: Mm.Buffers, h: Same5(w, v)) -> {Me.Read(w, 0, 0) == Me.Read(v, 0, 0) : Mu()}:
  match h:
    case (_, (_, (_, (_, (x, _))))):
      x

def word.three(+w: Mm.Buffers, +v: Mm.Buffers, h: Same5(w, v)) -> {Me.Read(w, 0, 3) == Me.Read(v, 0, 3) : Mu()}:
  match h:
    case (_, (x, _)):
      x

def word.four(+w: Mm.Buffers, +v: Mm.Buffers, h: Same5(w, v)) -> {Me.Read(w, 0, 4) == Me.Read(v, 0, 4) : Mu()}:
  match h:
    case (x, _):
      x

def more.walk(+ps: O.Ps(), +old: Nat, +two: Nat, +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +a: U32, +k: U32, +pa: H.Place(a), +h: Bond(ps, old, two, w, t, v), +e: {Me.Read(w, 0, 4) == Me.Read(v, 0, 4) : Mu()}, m: N.Pages.more(v, a, k)) -> N.Pages.more(w, a, k):
  match m:
    case Tuple{+y, Tuple{+p, Tuple{+c, Tuple{x, o}}}}:
      (y, (p, (Equal.trans(Mu(), Me.Read(w, 0, 4), Me.Read(v, 0, 4), Some{y}, e, c), (are(ps, old, two, w, t, v, a, p, pa, h, x), o))))

# LEMMA: the program asked, so the walk has the question
def asked.said(+ps: O.Ps(), +old: Nat, +two: Nat, +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +a: U32, +k: U32, +pa: H.Place(a), +h: Bond(ps, old, two, w, t, v), +v0: S.Control.is(v, 0, 4), +v3: S.Control.is(v, 3, a), +m: N.Pages.more(v, a, k), +s: Same5(w, v)) -> Gc.And(S.Control.is(w, 0, 4), Gc.And(S.Control.is(w, 3, a), N.Pages.more(w, a, k))):
  (Equal.trans(Mu(), Me.Read(w, 0, 0), Me.Read(v, 0, 0), Some{4}, word.zero(w, v, s), v0), (Equal.trans(Mu(), Me.Read(w, 0, 3), Me.Read(v, 0, 3), Some{a}, word.three(w, v, s), v3), more.walk(ps, old, two, w, t, v, a, k, pa, h, word.four(w, v, s), m)))

# LEMMA: the lane asked for pages of its own, so the walk asks for nothing
def status.more(+two: Nat, +w: Mm.Buffers, +v: Mm.Buffers, +v0: S.Control.is(v, 0, 4), +as: S.Link.is(v, two, G.At.asks(), 0), h: N.Status.first(two, w, v)) -> S.Control.is(w, 0, 0):
  match h:
    case Inl{Tuple{z, _}}:
      z
    case Inr{Tuple{+s, Inl{Tuple{+q, Tuple{+c, +n}}}}}:
      four.zero(S.Control.is(w, 0, 0), w, q, n, c, Equal.trans(Mu(), Me.Read(w, 0, 0), Me.Read(v, 0, 0), Some{4}, word.zero(w, v, s), v0))
    case Inr{Tuple{_, Inr{Inl{b}}}}:
      asks.two(S.Control.is(w, 0, 0), v, two, 0, 1, {==}, as, b)
    case Inr{Tuple{_, Inr{Inr{b}}}}:
      asks.two(S.Control.is(w, 0, 0), v, two, 0, 2, {==}, as, b)

# and no answer waits
def unread.more(+last: Bool, +w: Mm.Buffers, +v: Mm.Buffers, +v0: S.Control.is(v, 0, 4), +w0: S.Control.is(w, 0, 0), h: N.Unread(last, w, v)) -> {last == False{} : Bool}:
  match h:
    case Inl{e}:
      e
    case Inr{Tuple{_, Inl{z}}}:
      four.zero({last == False{} : Bool}, v, 0, {==}, z, v0)
    case Inr{Tuple{_, Inr{+e}}}:
      four.zero({last == False{} : Bool}, w, 0, {==}, w0, Equal.trans(Mu(), Me.Read(w, 0, 0), Me.Read(v, 0, 0), Some{4}, Equal.sym(Mu(), Me.Read(v, 0, 0), Me.Read(w, 0, 0), e), v0))

# The premises of the break
# -------------------------

def zero.some(+v: Mm.Buffers, h: H.Has(v, 38)) -> Hp.Ex(U32, n => {W.Size(v, 0) == Some{n} : Mu()}):
  Q.size.some(v, B.has.le(v, 0n, 38n, {==}, {==}, {==}, h))

# LEMMA
def here(+ps: O.Ps(), +old: Nat, +two: Nat, +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +a: U32, +k: U32, +x: U32, +d: Mm.Buffer, +e: Mm.Buffer, +fs: S.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), +h: Bond(ps, old, two, w, t, v), +pa: H.Place(a), +f: H.Fine(v, Act(a, k)), +lk: S.Yes(U32.is_lt(k, 65536)), +h2: H.Whole(v, 2), +as: S.Link.is(v, two, G.At.asks(), x), m: Two(w, u, d, e)) -> B.Here(a, k, two, w, d, e):
  match m:
    case Tuple{Tuple{+dw, _}, Tuple{+sh, +le}}:
      +hh = {walk.has(ps, old, two, w, t, v, x, fs, h, as) : H.Has(w, 38)}
      ((pa, (fine(ps, old, two, w, t, v, a, k, h, f), lk)), ((Q.whole.move(w, v, 2, arrays(ps, old, two, w, t, v, h), h2), (hh, zero.some(w, hh))), (dw, (sh, le))))

# The memory of the lane after the answer
# ---------------------------------------

def one.up(+x: H.Act, +t: Nat, +v: Mm.Buffers, +b: U32, +h: H.No(U32.is_eq(b, 0))) -> {Mm.Buffers.at(Gh.Up(x, t, v), b) == Mm.Buffers.at(H.Done(v, x), b) : MB()}:
  Equal.trans(MB(), Mm.Buffers.at(Gh.Up(x, t, v), b), Mm.Buffers.at(H.To(v, x, t), b), Mm.Buffers.at(H.Done(v, x), b), Q.say.at(x, H.To(v, x, t), b, h), H.to.at(v, x, t, b, h))

def said.one(+k: U32, +v: Mm.Buffers, +t: Nat, +h4: H.Has(v, 4), h: N.Pages.said(H.To(v, Act(1, k), t), 1)) -> {W.Size(H.To(v, Act(1, k), t), 1) == Some{U32.mul(k, 16384)} : Mu()}:
  match h:
    case Tuple{+p, Tuple{+e4, +s}}:
      %H.one(H.To(v, Act(1, k), t), 4, p, k, e4, B.to.four(1, k, t, v, Inl{{==}}, h4)) : {W.Size(H.To(v, Act(1, k), t), 1) == Some{U32.mul(_, 16384)} : Mu()}
      s

# LEMMA: it has k pages when the answer was for it
def new.one(+k: U32, +t: Nat, +v: Mm.Buffers, +e: Mm.Buffer, +f: H.Fine(v, Act(1, k)), +h4: H.Has(v, 4), +eu: {Mm.Buffers.at(Gh.Up(Act(1, k), t, v), 1) == Some{e} : MB()}) -> {Mm.Buffer.size(e) == U32.mul(k, 16384) : U32}:
  K.some.inj(U32, Mm.Buffer.size(e), U32.mul(k, 16384), Equal.trans(Mu(), Some{Mm.Buffer.size(e)}, W.Size(H.To(v, Act(1, k), t), 1), Some{U32.mul(k, 16384)},
    Equal.cong(MB(), Mu(), m => W.Size.of(m), Some{e}, Mm.Buffers.at(H.To(v, Act(1, k), t), 1), Equal.trans(MB(), Some{e}, Mm.Buffers.at(Gh.Up(Act(1, k), t, v), 1), Mm.Buffers.at(H.To(v, Act(1, k), t), 1), Equal.sym(MB(), Mm.Buffers.at(Gh.Up(Act(1, k), t, v), 1), Some{e}, eu), Q.say.at(Act(1, k), H.To(v, Act(1, k), t), 1, {==}))),
    said.one(k, v, t, h4, H.said(v, 1, k, t, f, h4))))

# LEMMA: it is as long as before when the answer was for the arrays
def new.two(+ps: O.Ps(), +old: Nat, +two: Nat, +w: Mm.Buffers, +t0: Mm.Buffers, +k: U32, +t: Nat, +v: Mm.Buffers, +d: Mm.Buffer, +e: Mm.Buffer, +h: Bond(ps, old, two, w, t0, v), +dw: {Mm.Buffers.at(w, 1) == Some{d} : MB()}, +eu: {Mm.Buffers.at(Gh.Up(Act(2, k), t, v), 1) == Some{e} : MB()}) -> {Mm.Buffer.size(e) == Mm.Buffer.size(d) : U32}:
  +up = {Gh.Up(Act(2, k), t, v) : Mm.Buffers}
  +a = {Equal.trans(MB(), Mm.Buffers.at(up, 1), Mm.Buffers.at(H.Done(v, Act(2, k)), 1), Mm.Buffers.at(v, 1), one.up(Act(2, k), t, v, 1, {==}), Equal.trans(MB(), Mm.Buffers.at(H.Done(v, Act(2, k)), 1), Mm.Buffers.at(H.Grown(v, 2, k), 1), Mm.Buffers.at(v, 1), H.put.at(H.Grown(v, 2, k), 4, k, 1, {==}), H.grown.other(v, 2, k, 1, {==}))) : {Mm.Buffers.at(up, 1) == Mm.Buffers.at(v, 1) : MB()}}
  K.some.inj(U32, Mm.Buffer.size(e), Mm.Buffer.size(d), Equal.trans(Mu(), Some{Mm.Buffer.size(e)}, W.Size(v, 1), Some{Mm.Buffer.size(d)},
    Equal.cong(MB(), Mu(), m => W.Size.of(m), Some{e}, Mm.Buffers.at(v, 1), Equal.trans(MB(), Some{e}, Mm.Buffers.at(up, 1), Mm.Buffers.at(v, 1), Equal.sym(MB(), Mm.Buffers.at(up, 1), Some{e}, eu), a)),
    Equal.trans(Mu(), W.Size(v, 1), W.Size(w, 1), Some{Mm.Buffer.size(d)}, Equal.sym(Mu(), W.Size(w, 1), W.Size(v, 1), sizes(ps, old, two, w, t0, v, 1, Inl{{==}}, h)), B.size.d(w, d, dw))))
