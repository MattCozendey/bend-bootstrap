# X2: an answer of the host leaves the slices of the lanes
# ========================================================
#
# As lanes_x2_ask_stays.bend, but the program may ask for pages of control too: then control is longer, and the words that it had stay. LEMMA slices.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/impl.bend as Sv
import ../../Model/proofs/pages.bend as Mp
import ../../Model/proofs/up.bend as Up
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/host/model.bend as Md
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_boots_act.bend as A
import ./lanes_boots_host.bend as H
import ./lanes_boots_kept.bend as Bk
import ./lanes_first.bend as Fi
import ./lanes_first_rest.bend as Fr
import ./lanes_first_turn.bend as Ft
import ./lanes_solo.bend as So
import ./lanes_solo_state.bend as Sst
import ./lanes_x2.bend as X
import ./lanes_x2_pages.bend as Pg
import ./lanes_x2_ask_stays.bend as St

def MU() -> Data:
  Maybe<&2, U32>

def MB() -> Data:
  Maybe<&2, Mm.Buffer>

def MS() -> Data:
  Maybe<&2, Mm.Buffers>

def MT() -> Data:
  Maybe<&2, X.Told>

# the word j of control stays when control had it, and control gets no shorter
def Grown(+m: Mm.Buffers, +j: U32, +u: Mm.Buffers) -> Data:
  Hp.Ex(U32, n => Hp.Ex(U32, n2 => Gc.And(Gc.And({W.Size(m, 0) == Some{n} : MU()}, {W.Size(u, 0) == Some{n2} : MU()}), Gc.And(Gc.Le(U32.to_nat(n), U32.to_nat(n2)), Gc.Alt({U32.is_lt(j, n) == False{} : Bool}, {Me.Read(u, 0, j) == Me.Read(m, 0, j) : MU()})))))

def of.stay(+m: Mm.Buffers, +j: U32, +u: Mm.Buffers, h: Pg.First(m), s: St.Stay(m, j, u)) -> Grown(m, j, u):
  (+n, (+z, _)) = h
  (e, r) = s
  (n, (n, ((z, Equal.trans(MU(), W.Size(u, 0), W.Size(m, 0), Some{n}, e, z)), (K.le.refl(U32.to_nat(n)), Inr{r}))))

def then.read(+m: Mm.Buffers, +j: U32, +u: Mm.Buffers, +w: Mm.Buffers, +n: U32, +f: {Me.Read(w, 0, j) == Me.Read(u, 0, j) : MU()}, r: Gc.Alt({U32.is_lt(j, n) == False{} : Bool}, {Me.Read(u, 0, j) == Me.Read(m, 0, j) : MU()})) -> Gc.Alt({U32.is_lt(j, n) == False{} : Bool}, {Me.Read(w, 0, j) == Me.Read(m, 0, j) : MU()}):
  match r:
    case Inl{no}:
      Inl{no}
    case Inr{e}:
      Inr{Equal.trans(MU(), Me.Read(w, 0, j), Me.Read(u, 0, j), Me.Read(m, 0, j), f, e)}

def then(+m: Mm.Buffers, +j: U32, +u: Mm.Buffers, +w: Mm.Buffers, b: St.Stay(u, j, w), a: Grown(m, j, u)) -> Grown(m, j, w):
  (+e, +f) = b
  (+n, (+n2, ((z, z2), (l, r)))) = a
  (n, (n2, ((z, Equal.trans(MU(), W.Size(w, 0), W.Size(u, 0), Some{n2}, e, z2)), (l, then.read(m, j, u, w, n, f, r)))))

# Pages of control
# ----------------

def read.if(b: Bool, +m: Mm.Buffers, +d: Mm.Buffer, +p: U32, +j: U32, +ed: {Mm.Buffers.at(m, 0) == Some{d} : MB()}, +le: Gc.Le(U32.to_nat(Mm.Buffer.size(d)), U32.to_nat(U32.mul(p, 16384))), +e: {U32.is_lt(j, Mm.Buffer.size(d)) == b : Bool}) ->
  Gc.Alt({U32.is_lt(j, Mm.Buffer.size(d)) == False{} : Bool}, {Me.Read(Mm.Buffers.with(m, 0, H.Page(d, p)), 0, j) == Me.Read(m, 0, j) : MU()}):
  match b:
    case False{}:
      Inl{e}
    case True{}:
      +w = Mm.Buffers.with(m, 0, H.Page(d, p))
      Inr{Equal.trans(MU(), Me.Read(w, 0, j), Me.Read.of(H.Page(d, p), j), Me.Read(m, 0, j), Equal.cong(MB(), MU(), y => Maybe.bind(&2, Mm.Buffer, U32, y, c => Me.Read.of(c, j)), Mm.Buffers.at(w, 0), Some{H.Page(d, p)}, W.with.same(m, 0, H.Page(d, p))),
        Equal.trans(MU(), Me.Read.of(H.Page(d, p), j), Me.Read.of(d, j), Me.Read(m, 0, j), Equal.sym(MU(), Me.Read.of(d, j), Me.Read.of(H.Page(d, p), j), H.long.of(d, p, j, e, le)),
          Equal.sym(MU(), Me.Read(m, 0, j), Me.Read.of(d, j), Equal.cong(MB(), MU(), y => Maybe.bind(&2, Mm.Buffer, U32, y, c => Me.Read.of(c, j)), Mm.Buffers.at(m, 0), Some{d}, ed))))}

def with(+m: Mm.Buffers, +d: Mm.Buffer, +p: U32, +j: U32, +ed: {Mm.Buffers.at(m, 0) == Some{d} : MB()}, +le: Gc.Le(U32.to_nat(Mm.Buffer.size(d)), U32.to_nat(U32.mul(p, 16384)))) -> Grown(m, j, Mm.Buffers.with(m, 0, H.Page(d, p))):
  +w = Mm.Buffers.with(m, 0, H.Page(d, p))
  (Mm.Buffer.size(d), (U32.mul(p, 16384), ((H.size.at(m, 0, d, ed), Equal.trans(MU(), W.Size(w, 0), Some{Mm.Buffer.size(H.Page(d, p))}, Some{U32.mul(p, 16384)}, H.size.at(w, 0, H.Page(d, p), W.with.same(m, 0, H.Page(d, p))), Equal.cong(U32, MU(), y => Some{y}, Mm.Buffer.size(H.Page(d, p)), U32.mul(p, 16384), H.page.size(d, p)))),
    (le, read.if(U32.is_lt(j, Mm.Buffer.size(d)), m, d, p, j, ed, le, {==})))))

def pages.of(b: Mm.Buffer, +m: Mm.Buffers, +p: U32, +j: U32, +f: St.Far(j), +g: Grown(m, j, Mm.Buffers.with(m, 0, H.Page(b, p))), h: Pg.First(Mm.Buffers.with(m, 0, H.Page(b, p)))) -> Grown(m, j, Sv.Spirv.with_pages(m, 0, b, p)):
  match b:
    case Mm.Buffer{+z, +ws, +cs}:
      +u = Mm.Buffers.with(m, 0, H.Page(Mm.Buffer{z, ws, cs}, p))
      then(m, j, u, Sv.Spirv.with_control(u, 4, p), St.word(u, 4, p, j, f, {==}, h), g)

def Each(x: MS(), +m: Mm.Buffers, +j: U32) -> Data:
  match x:
    case None{}:
      Unit
    case Some{u}:
      Grown(m, j, u)

def paged(+m: Mm.Buffers, +d: Mm.Buffer, +ed: {Mm.Buffers.at(m, 0) == Some{d} : MB()}, h: Pg.First(m)) -> Up.Paged(Mm.Buffer.size(d)):
  K.p2.snd(S.Yes(U32.is_le(16384, Mm.Buffer.size(d))), Up.Paged(Mm.Buffer.size(d)), Pg.first.size(m, d, ed, h))

def grow.of(y: MB(), +m: Mm.Buffers, +i: U32, +x: Maybe<&2, Nat>, +most: U32, +hm: S.Yes(U32.is_lt(most, 65536)), +j: U32, +f: St.Far(j), +h: Pg.First(m), +ey: {Mm.Buffers.at(m, 0) == y : MB()}) -> Each(H.Grow(m, 0, i, x, most, y), m, j):
  match y ey:
    case None{} _:
      Unit{}
    case Some{+d} +ed:
      +p = H.Grown(x, i, most, d)
      +le = {K.p2.fst({Nat.is_le(U32.to_nat(Mm.Buffer.size(d)), U32.to_nat(U32.mul(p, 16384))) == True{} : Bool}, Up.Paged(U32.mul(p, 16384)), Mp.grown(x, Mm.Buffer.size(d), i, most, paged(m, d, ed, h), hm)) : Gc.Le(U32.to_nat(Mm.Buffer.size(d)), U32.to_nat(U32.mul(p, 16384)))}
      pages.of(d, m, p, j, f, with(m, d, p, j, ed, le), Pg.first.more(m, d, x, i, most, hm, Pg.first.size(m, d, ed, h)))

def each.of(y: MS(), +m: Mm.Buffers, +j: U32, +h: Pg.First(m), e: St.Each(y, m, j)) -> Each(y, m, j):
  match y e:
    case None{} _:
      Unit{}
    case Some{+u} s:
      of.stay(m, j, u, h, s)

def granted.if(b: Bool, +m: Mm.Buffers, +a: U32, +i: U32, +x: Maybe<&2, Nat>, +most: U32, +hm: S.Yes(U32.is_lt(most, 65536)), +j: U32, +f: St.Far(j), +h: Pg.First(m), +e: {U32.is_eq(0, a) == b : Bool}) -> Each(Md.Granted(m, a, i, x, most), m, j):
  match b:
    case False{}:
      each.of(Md.Granted(m, a, i, x, most), m, j, h, St.granted(m, a, i, x, most, hm, j, f, e, h))
    case True{}:
      %Q.eq.of(0, a, e) : Each(Md.Granted(m, _, i, x, most), m, j)
      %Equal.sym(MS(), Md.Granted(m, 0, i, x, most), Sv.Spirv.grow(m, 0, i, x, most), Md.granted.host(m, 0, i, x, most, hm)) : Each(_, m, j)
      grow.of(Mm.Buffers.at(m, 0), m, i, x, most, hm, j, f, h, {==})

# What the host has then
# ----------------------

def Told(y: MT(), +m: Mm.Buffers, +j: U32) -> Data:
  match y:
    case None{}:
      Unit
    case Some{X.Told{u, _, _}}:
      Grown(m, j, u)

def told(y: MS(), +xs: X.Bs(), +qs: X.Bs(), +m: Mm.Buffers, +j: U32, h: Each(y, m, j)) -> Told(X.Told.with(y, xs, qs), m, j):
  match y h:
    case None{} _:
      Unit{}
    case Some{+u} s:
      s

def told.of(y: MT(), +m: Mm.Buffers, +j: U32, +h: Pg.First(m), e: St.Told(y, m, j)) -> Told(y, m, j):
  match y e:
    case None{} _:
      Unit{}
    case Some{X.Told{+u, _, _}} s:
      of.stay(m, j, u, h, s)

def answer(q: X.Asking, +m: Mm.Buffers, +a: U32, +n: U32, +xs: X.Bs(), +qs: X.Bs(), +most: U32, +hm: S.Yes(U32.is_lt(most, 65536)), +j: U32, +f: St.Far(j), +h: Pg.First(m)) -> Told(X.Answer(q, m, a, n, xs, qs, most), m, j):
  match q:
    case X.Asking.none{}:
      told.of(X.Answer(X.Asking.none{}, m, a, n, xs, qs, most), m, j, h, St.answer(X.Asking.none{}, m, a, n, xs, qs, most, hm, j, f, Unit{}, h))
    case X.Asking.input{}:
      told.of(X.Answer(X.Asking.input{}, m, a, n, xs, qs, most), m, j, h, St.answer(X.Asking.input{}, m, a, n, xs, qs, most, hm, j, f, Unit{}, h))
    case X.Asking.said{}:
      told.of(X.Answer(X.Asking.said{}, m, a, n, xs, qs, most), m, j, h, St.answer(X.Asking.said{}, m, a, n, xs, qs, most, hm, j, f, Unit{}, h))
    case X.Asking.pages{+x}:
      told(Md.Granted(m, a, n, x, most), xs, qs, m, j, granted.if(U32.is_eq(0, a), m, a, n, x, most, hm, j, f, h, {==}))

# LEMMA
def served(+q: X.Asking, +m: Mm.Buffers, +xs: X.Bs(), +qs: X.Bs(), +most: U32, +m1: Mm.Buffers, +xs1: X.Bs(), +qs1: X.Bs(), +hm: S.Yes(U32.is_lt(most, 65536)), +j: U32, +f: St.Far(j), +h: Pg.First(m), e: {X.Served(q, m, xs, qs, most) == Some{X.Told{m1, xs1, qs1}} : MT()}) -> Grown(m, j, m1):
  %e : Told(_, m, j)
  answer(q, m, Sv.Spirv.control(m, 3), Sv.Spirv.control(m, 4), xs, qs, most, hm, j, f, h)

# The next dispatch
# -----------------

# the host answers q at m with m1
def Serves(+q: X.Asking, +m: Mm.Buffers, +most: U32, +m1: Mm.Buffers) -> Data:
  Gc.And(Gc.And(S.Yes(U32.is_lt(most, 65536)), Pg.Fine(m, most)), Hp.Ex(X.Bs(), xs => Hp.Ex(X.Bs(), qs => Hp.Ex(X.Bs(), xs1 => Hp.Ex(X.Bs(), qs1 => {X.Served(q, m, xs, qs, most) == Some{X.Told{m1, xs1, qs1}} : MT()})))))

def one(+m: Mm.Buffers, +most: U32, f: Pg.Fine(m, most)) -> Pg.First(m):
  (x, _) = f
  x

def first(+q: X.Asking, +m: Mm.Buffers, +most: U32, +m1: Mm.Buffers, h: Serves(q, m, most, m1)) -> Pg.First(m1):
  ((+hm, +f), (+xs, (+qs, (+xs1, (+qs1, e))))) = h
  one(m1, most, (%e : Pg.Told(_, most); Pg.answer(q, m, Sv.Spirv.control(m, 3), Sv.Spirv.control(m, 4), xs, qs, most, hm, f)))

def now(+q: X.Asking, +m: Mm.Buffers, +most: U32, +m1: Mm.Buffers, +j: U32, +f: St.Far(j), h: Serves(q, m, most, m1)) -> Grown(m, j, m1):
  ((+hm, +fi), (+xs, (+qs, (+xs1, (+qs1, e))))) = h
  served(q, m, xs, qs, most, m1, xs1, qs1, hm, j, f, one(m, most, fi), e)

# LEMMA
def ready(+q: X.Asking, +m: Mm.Buffers, +most: U32, +m1: Mm.Buffers, +n: Nat, +j: U32, +f: St.Far(j), +h: Serves(q, m, most, m1)) -> Grown(m, j, Md.Ready(m1, n)):
  +w = Sv.Spirv.with_control(m1, 0, 0)
  +fi = {first(q, m, most, m1, h) : Pg.First(m1)}
  +a = {St.word(m1, 0, 0, j, f, {==}, fi) : St.Stay(m1, j, w)}
  +b = {St.word(w, 2, U32.from_nat(n), j, f, {==}, Pg.first.at(m1, w, K.p2.fst({W.Size(w, 0) == W.Size(m1, 0) : MU()}, {Me.Read(w, 0, j) == Me.Read(m1, 0, j) : MU()}, a), fi)) : St.Stay(w, j, Md.Ready(m1, n))}
  then(m, j, m1, Md.Ready(m1, n), St.then(m1, j, w, Md.Ready(m1, n), a, b), now(q, m, most, m1, j, f, h))

# The slices
# ----------

def same.of(+m: Mm.Buffers, +j: U32, +u: Mm.Buffers, +z: U32, +n: U32, +e: {n == z : U32}, +l: {U32.is_lt(j, z) == True{} : Bool}, h: Gc.Alt({U32.is_lt(j, n) == False{} : Bool}, {Me.Read(u, 0, j) == Me.Read(m, 0, j) : MU()})) -> {Me.Read(m, 0, j) == Me.Read(u, 0, j) : MU()}:
  match h:
    case Inl{no}:
      K.ft({Me.Read(m, 0, j) == Me.Read(u, 0, j) : MU()}, Equal.trans(Bool, True{}, U32.is_lt(j, z), False{}, Equal.sym(Bool, U32.is_lt(j, z), True{}, l), (%e : {U32.is_lt(j, _) == False{} : Bool}; no)))
    case Inr{r}:
      Equal.sym(MU(), Me.Read(u, 0, j), Me.Read(m, 0, j), r)

# a word that control had
def same(+m: Mm.Buffers, +j: U32, +u: Mm.Buffers, +z: U32, +s: {W.Size(m, 0) == Some{z} : MU()}, +l: {U32.is_lt(j, z) == True{} : Bool}, h: Grown(m, j, u)) -> {Me.Read(m, 0, j) == Me.Read(u, 0, j) : MU()}:
  (+n, (+n2, ((z1, _), (_, r)))) = h
  same.of(m, j, u, z, n, K.some.inj(U32, n, z, Equal.trans(MU(), Some{n}, W.Size(m, 0), Some{z}, Equal.sym(MU(), W.Size(m, 0), Some{n}, z1), s)), l, r)

def longer(+m: Mm.Buffers, +j: U32, +u: Mm.Buffers, +z: U32, +s: {W.Size(m, 0) == Some{z} : MU()}, h: Grown(m, j, u)) -> Hp.Ex(U32, n => Gc.And({W.Size(u, 0) == Some{n} : MU()}, Gc.Le(U32.to_nat(z), U32.to_nat(n)))):
  (+n, (+n2, ((z1, z2), (l, _)))) = h
  (n2, (z2, (%K.some.inj(U32, n, z, Equal.trans(MU(), Some{n}, W.Size(m, 0), Some{z}, Equal.sym(MU(), W.Size(m, 0), Some{n}, z1), s)) : Gc.Le(U32.to_nat(_), U32.to_nat(n2)); l)))

def words(k: Nat, +q: X.Asking, +m: Mm.Buffers, +most: U32, +m1: Mm.Buffers, +n: Nat, +i: Nat, +z: U32, +s: {W.Size(m, 0) == Some{z} : MU()}, +hi: Gc.Le(5n, i), +lz: Gc.Le(Nat.add(i, k), U32.to_nat(z)), +h: Serves(q, m, most, m1)) -> S.Words.both(k, m, 0, i, Md.Ready(m1, n), 0, i):
  match k:
    case 0n:
      Unit{}
    case 1n++p:
      +j = Nat.add(i, p)
      +l = {(%K.add.succ(i, p) : Gc.Le(_, U32.to_nat(z)); lz) : Gc.Le(1n+j, U32.to_nat(z))}
      +fj = {Nm.fits.le(Nu.n32(), j, U32.to_nat(z), K.le.trans(j, 1n+j, U32.to_nat(z), K.le.right(1n, j), l), Na.to.fits(z)) : S.Yes(Nm.fits(Nu.n32(), j))}
      (same(m, Gr.U(j), Md.Ready(m1, n), z, s, H.before.size(j, z, K.le.lt(j, U32.to_nat(z), l)), ready(q, m, most, m1, n, Gr.U(j), A.num.far(j, fj, K.le.trans(5n, i, j, hi, K.le.add(i, p))), h)),
        words(p, q, m, most, m1, n, i, z, s, hi, K.le.trans(j, 1n+j, U32.to_nat(z), K.le.right(1n, j), l), h))
