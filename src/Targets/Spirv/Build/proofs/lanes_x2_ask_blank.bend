# X2: the words behind the machine stay 0 when the host answers
# =============================================================
#
# As lanes_x2_ask_grows.bend. A word that control did not have before is 0, when all was 0 behind its end (Zeros of lanes_control_zero.bend). LEMMA blanks: so control is as the lanes ask for it, also with new pages.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Link/proofs/cells.bend as Ce
import ../../Model/impl.bend as Sv
import ../../Model/proofs/up.bend as Up
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/wait_host.bend as Wh
import ../../Machine/proofs/host/fresh.bend as Hf
import ../../Machine/proofs/host/model.bend as Md
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_boots_act.bend as A
import ./lanes_boots_host.bend as H
import ./lanes_control_zero.bend as Ze
import ./lanes_first.bend as Fi
import ./lanes_grow_break.bend as Gb
import ./lanes_x2.bend as X
import ./lanes_x2_pages.bend as Pg
import ./lanes_x2_ask_stays.bend as St
import ./lanes_x2_ask_grows.bend as Gs

def MU() -> Data:
  Maybe<&2, U32>

def MB() -> Data:
  Maybe<&2, Mm.Buffer>

def MS() -> Data:
  Maybe<&2, Mm.Buffers>

def MT() -> Data:
  Maybe<&2, X.Told>

# all words from n on are 0 in the tree of control
def Late(+n: U32, +u: Mm.Buffers) -> Data:
  Ce.BufTreeZero(Mm.Buffers.at(u, 0), U32.to_nat(n))

# control got no new words, or they are 0
def Tailed(+m: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Hp.Ex(U32, n => Hp.Ex(U32, n2 => Gc.And(Gc.And({W.Size(m, 0) == Some{n} : MU()}, {W.Size(u, 0) == Some{n2} : MU()}), Gc.Alt({n2 == n : U32}, Gc.And(S.Yes(U32.is_le(16384, n)), Late(n, u))))))

def whole.of(b: Mm.Buffer, h: Ze.Whole(Some{b})) -> Ce.BufTreeZero(Some{b}, U32.to_nat(Mm.Buffer.size(b))):
  match b h:
    case Mm.Buffer{_, _, _} z:
      z

def page(b: Mm.Buffer, +p: U32, +n: Nat, h: Ce.BufTreeZero(Some{b}, n)) -> Ce.BufTreeZero(Some{H.Page(b, p)}, n):
  match b h:
    case Mm.Buffer{_, _, _} z:
      z

def wrote(+n: U32, +u: Mm.Buffers, +i: U32, +x: U32, +u2: Mm.Buffers, +l: Gc.Le(1n+U32.to_nat(i), U32.to_nat(n)), z: Late(n, u), h: W.Changed(u, 0, i, x, u2)) -> Late(n, u2):
  match h:
    case (+d, (+hat, (+has, +em))):
      %em : Late(n, _)
      %Equal.sym(MB(), Mm.Buffers.at(W.Written(u, 0, i, x, d), 0), Some{Mm.Buffer.with_word(d, i, Me.Word.of(x))}, W.with.same(u, 0, Mm.Buffer.with_word(d, i, Me.Word.of(x)))) : Ce.BufTreeZero(_, U32.to_nat(n))
      Ce.buf.tree.zero.write.buf(d, i, x, U32.to_nat(i), U32.to_nat(n), U32.to_nat(n), Ze.number(i), Na.to.fits(i), K.le.refl(U32.to_nat(n)), l, (%hat : Ce.BufTreeZero(_, U32.to_nat(n)); z))

# the host writes a word of the first five
def word(+n: U32, +u: Mm.Buffers, +i: U32, +x: U32, +l: S.Yes(U32.is_lt(i, 5)), +ge: S.Yes(U32.is_le(16384, n)), h: Pg.First(u), z: Late(n, u)) -> Late(n, Sv.Spirv.with_control(u, i, x)):
  (+k, (+s, (+r, _))) = h
  wrote(n, u, i, x, Sv.Spirv.with_control(u, i, x), Ze.below(i, n, Q.lt.le.trans(i, 16384, n, Q.lt.trans(i, 5, 16384, l, {==}), ge)), z, W.changed(u, 0, i, x, Sv.Spirv.with_control(u, i, x), Wh.puts(u, i, x, St.there(u, k, i, l, s, r))))

# The answers
# -----------

def of.size(+m: Mm.Buffers, +u: Mm.Buffers, h: Pg.First(m), e: {W.Size(u, 0) == W.Size(m, 0) : MU()}) -> Tailed(m, u):
  (+n, (+s, _)) = h
  (n, (n, ((s, Equal.trans(MU(), W.Size(u, 0), W.Size(m, 0), Some{n}, e, s)), Inl{{==}})))

def pages.of(b: Mm.Buffer, +m: Mm.Buffers, +p: U32, +ed: {Mm.Buffers.at(m, 0) == Some{b} : MB()}, +ge: S.Yes(U32.is_le(16384, Mm.Buffer.size(b))), +z: Ce.BufTreeZero(Some{b}, U32.to_nat(Mm.Buffer.size(b))), h: Pg.First(Mm.Buffers.with(m, 0, H.Page(b, p)))) -> Tailed(m, Sv.Spirv.with_pages(m, 0, b, p)):
  match b:
    case Mm.Buffer{+k, +ws, +cs}:
      +d = H.Page(Mm.Buffer{k, ws, cs}, p)
      +u = Mm.Buffers.with(m, 0, d)
      (k, (Mm.Buffer.size(d), ((H.size.at(m, 0, Mm.Buffer{k, ws, cs}, ed), Equal.trans(MU(), W.Size(Sv.Spirv.with_control(u, 4, p), 0), W.Size(u, 0), Some{Mm.Buffer.size(d)}, Hf.size(u, 4, p), H.size.at(u, 0, d, W.with.same(m, 0, d)))),
        Inr{(ge, word(k, u, 4, p, {==}, ge, h, (%Equal.sym(MB(), Mm.Buffers.at(u, 0), Some{d}, W.with.same(m, 0, d)) : Ce.BufTreeZero(_, U32.to_nat(k)); z)))})))

def Each(x: MS(), +m: Mm.Buffers) -> Data:
  match x:
    case None{}:
      Unit
    case Some{u}:
      Tailed(m, u)

def least(+m: Mm.Buffers, +d: Mm.Buffer, +ed: {Mm.Buffers.at(m, 0) == Some{d} : MB()}, h: Pg.First(m)) -> S.Yes(U32.is_le(16384, Mm.Buffer.size(d))):
  K.p2.fst(S.Yes(U32.is_le(16384, Mm.Buffer.size(d))), Up.Paged(Mm.Buffer.size(d)), Pg.first.size(m, d, ed, h))

def grow.of(y: MB(), +m: Mm.Buffers, +i: U32, +x: Maybe<&2, Nat>, +most: U32, +hm: S.Yes(U32.is_lt(most, 65536)), +h: Pg.First(m), +ey: {Mm.Buffers.at(m, 0) == y : MB()}, z: Ze.Whole(y)) -> Each(H.Grow(m, 0, i, x, most, y), m):
  match y ey z:
    case None{} _ _:
      Unit{}
    case Some{+d} +ed z0:
      pages.of(d, m, H.Grown(x, i, most, d), ed, least(m, d, ed, h), whole.of(d, z0), Pg.first.more(m, d, x, i, most, hm, Pg.first.size(m, d, ed, h)))

def each.of(y: MS(), +m: Mm.Buffers, +h: Pg.First(m), e: St.Each(y, m, 5)) -> Each(y, m):
  match y e:
    case None{} _:
      Unit{}
    case Some{+u} Tuple{s, _}:
      of.size(m, u, h, s)

def granted.if(b: Bool, +m: Mm.Buffers, +a: U32, +i: U32, +x: Maybe<&2, Nat>, +most: U32, +hm: S.Yes(U32.is_lt(most, 65536)), +h: Pg.First(m), +z: Ze.Zeros(m), +e: {U32.is_eq(0, a) == b : Bool}) -> Each(Md.Granted(m, a, i, x, most), m):
  match b:
    case False{}:
      each.of(Md.Granted(m, a, i, x, most), m, h, St.granted(m, a, i, x, most, hm, 5, {==}, e, h))
    case True{}:
      %Q.eq.of(0, a, e) : Each(Md.Granted(m, _, i, x, most), m)
      %Equal.sym(MS(), Md.Granted(m, 0, i, x, most), Sv.Spirv.grow(m, 0, i, x, most), Md.granted.host(m, 0, i, x, most, hm)) : Each(_, m)
      grow.of(Mm.Buffers.at(m, 0), m, i, x, most, hm, h, {==}, z)

def Told(y: MT(), +m: Mm.Buffers) -> Data:
  match y:
    case None{}:
      Unit
    case Some{X.Told{u, _, _}}:
      Tailed(m, u)

def told(y: MS(), +xs: X.Bs(), +qs: X.Bs(), +m: Mm.Buffers, h: Each(y, m)) -> Told(X.Told.with(y, xs, qs), m):
  match y h:
    case None{} _:
      Unit{}
    case Some{+u} s:
      s

def told.of(y: MT(), +m: Mm.Buffers, +h: Pg.First(m), e: St.Told(y, m, 5)) -> Told(y, m):
  match y e:
    case None{} _:
      Unit{}
    case Some{X.Told{+u, _, _}} Tuple{s, _}:
      of.size(m, u, h, s)

def answer(q: X.Asking, +m: Mm.Buffers, +a: U32, +n: U32, +xs: X.Bs(), +qs: X.Bs(), +most: U32, +hm: S.Yes(U32.is_lt(most, 65536)), +h: Pg.First(m), +z: Ze.Zeros(m)) -> Told(X.Answer(q, m, a, n, xs, qs, most), m):
  match q:
    case X.Asking.none{}:
      told.of(X.Answer(X.Asking.none{}, m, a, n, xs, qs, most), m, h, St.answer(X.Asking.none{}, m, a, n, xs, qs, most, hm, 5, {==}, Unit{}, h))
    case X.Asking.input{}:
      told.of(X.Answer(X.Asking.input{}, m, a, n, xs, qs, most), m, h, St.answer(X.Asking.input{}, m, a, n, xs, qs, most, hm, 5, {==}, Unit{}, h))
    case X.Asking.said{}:
      told.of(X.Answer(X.Asking.said{}, m, a, n, xs, qs, most), m, h, St.answer(X.Asking.said{}, m, a, n, xs, qs, most, hm, 5, {==}, Unit{}, h))
    case X.Asking.pages{+x}:
      told(Md.Granted(m, a, n, x, most), xs, qs, m, granted.if(U32.is_eq(0, a), m, a, n, x, most, hm, h, z, {==}))

def served(+q: X.Asking, +m: Mm.Buffers, +xs: X.Bs(), +qs: X.Bs(), +most: U32, +m1: Mm.Buffers, +xs1: X.Bs(), +qs1: X.Bs(), +hm: S.Yes(U32.is_lt(most, 65536)), +h: Pg.First(m), +z: Ze.Zeros(m), e: {X.Served(q, m, xs, qs, most) == Some{X.Told{m1, xs1, qs1}} : MT()}) -> Tailed(m, m1):
  %e : Told(_, m)
  answer(q, m, Sv.Spirv.control(m, 3), Sv.Spirv.control(m, 4), xs, qs, most, hm, h, z)

def now(+q: X.Asking, +m: Mm.Buffers, +most: U32, +m1: Mm.Buffers, +z: Ze.Zeros(m), h: Gs.Serves(q, m, most, m1)) -> Tailed(m, m1):
  ((+hm, +fi), (+xs, (+qs, (+xs1, (+qs1, e))))) = h
  served(q, m, xs, qs, most, m1, xs1, qs1, hm, Gs.one(m, most, fi), z, e)

# The next dispatch
# -----------------

def ready.at(+m: Mm.Buffers, +u: Mm.Buffers, +t: Nat, +fi: Pg.First(u), +n: U32, +n2: U32, h: Gc.Alt({n2 == n : U32}, Gc.And(S.Yes(U32.is_le(16384, n)), Late(n, u)))) -> Gc.Alt({n2 == n : U32}, Gc.And(S.Yes(U32.is_le(16384, n)), Late(n, Md.Ready(u, t)))):
  match h:
    case Inl{e}:
      Inl{e}
    case Inr{Tuple{+ge, z}}:
      +w = Sv.Spirv.with_control(u, 0, 0)
      Inr{(ge, word(n, w, 2, U32.from_nat(t), {==}, ge, Pg.first.at(u, w, Hf.size(u, 0, 0), fi), word(n, u, 0, 0, {==}, ge, fi, z)))}

def ready.of(+m: Mm.Buffers, +u: Mm.Buffers, +t: Nat, +fi: Pg.First(u), h: Tailed(m, u)) -> Tailed(m, Md.Ready(u, t)):
  (+n, (+n2, ((s, +s2), r))) = h
  +w = Sv.Spirv.with_control(u, 0, 0)
  (n, (n2, ((s, Equal.trans(MU(), W.Size(Md.Ready(u, t), 0), W.Size(w, 0), Some{n2}, Hf.size(w, 2, U32.from_nat(t)), Equal.trans(MU(), W.Size(w, 0), W.Size(u, 0), Some{n2}, Hf.size(u, 0, 0), s2))), ready.at(m, u, t, fi, n, n2, r))))

def ready(+q: X.Asking, +m: Mm.Buffers, +most: U32, +m1: Mm.Buffers, +t: Nat, +z: Ze.Zeros(m), +h: Gs.Serves(q, m, most, m1)) -> Tailed(m, Md.Ready(m1, t)):
  ready.of(m, m1, t, Gs.first(q, m, most, m1, h), now(q, m, most, m1, z, h))

# The words of the lanes
# ----------------------

# a word that control did not have
def late(+n: U32, +n2: U32, +u: Mm.Buffers, +p: Nat, +s2: {W.Size(u, 0) == Some{n2} : MU()}, +pg: Up.Paged(n2), +le: Gc.Le(U32.to_nat(n), p), +l: Gc.Le(1n+p, U32.to_nat(n2)), z: Late(n, u)) -> {Me.Read(u, 0, Gr.U(p)) == Some{0} : MU()}:
  +f = {Nm.fits.le(Nu.n32(), p, U32.to_nat(n2), K.le.trans(p, 1n+p, U32.to_nat(n2), K.le.right(1n, p), l), Na.to.fits(n2)) : S.Yes(Nm.fits(Nu.n32(), p))}
  +b = {H.before.size(p, n2, K.le.lt(p, U32.to_nat(n2), l)) : S.Yes(U32.is_lt(Gr.U(p), n2))}
  Ce.buf.word.zero.read(u, 0, Gr.U(p), (n2, (s2, K.and.i(U32.is_lt(Gr.U(p), 1073741824), U32.is_lt(Gr.U(p), n2), Q.lt.le.trans(Gr.U(p), n2, 1073741824, b, Gb.top(n2, pg)), b))), Ce.buf.tree.zero.get(Mm.Buffers.at(u, 0), U32.to_nat(n), p, Gr.U(p), {==}, f, le, z))

# u is m with an answer of the host, for the next dispatch
def Grows(+m: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Hp.Ex(X.Asking, q => Hp.Ex(U32, most => Hp.Ex(Mm.Buffers, m1 => Hp.Ex(Nat, t => Gc.And({Md.Ready(m1, t) == u : Mm.Buffers}, Gs.Serves(q, m, most, m1))))))

def grown(+m: Mm.Buffers, +u: Mm.Buffers, +j: U32, +fj: St.Far(j), h: Grows(m, u)) -> Gs.Grown(m, j, u):
  (+q, (+most, (+m1, (+t, (e, +s))))) = h
  %e : Gs.Grown(m, j, _)
  Gs.ready(q, m, most, m1, t, j, fj, s)

def zero.if(b: Bool, +lo: Nat, +n: U32, +n2: U32, +m: Mm.Buffers, +u: Mm.Buffers, +p: Nat, +s: {W.Size(m, 0) == Some{n} : MU()}, +s2: {W.Size(u, 0) == Some{n2} : MU()}, +pg: Up.Paged(n2), +g: Gc.Le(lo, p), +l: Gc.Le(1n+p, U32.to_nat(n2)), +f: Grows(m, u), +five: Gc.Le(5n, lo), +z: Fi.Blank(U32.to_nat(n), lo, m),
  r: Gc.Alt({n2 == n : U32}, Gc.And(S.Yes(U32.is_le(16384, n)), Late(n, u))), +e: {Nat.is_lt(p, U32.to_nat(n)) == b : Bool}) -> Fi.IsZero(u, p):
  match b r:
    case True{} _:
      +fj = {Nm.fits.le(Nu.n32(), p, U32.to_nat(n2), K.le.trans(p, 1n+p, U32.to_nat(n2), K.le.right(1n, p), l), Na.to.fits(n2)) : S.Yes(Nm.fits(Nu.n32(), p))}
      Equal.trans(MU(), Me.Read(u, 0, Gr.U(p)), Me.Read(m, 0, Gr.U(p)), Some{0}, Equal.sym(MU(), Me.Read(m, 0, Gr.U(p)), Me.Read(u, 0, Gr.U(p)), Gs.same(m, Gr.U(p), u, n, s, H.before.size(p, n, e), grown(m, u, Gr.U(p), A.num.far(p, fj, K.le.trans(5n, lo, p, five, g)), f))), Fi.blank.at(U32.to_nat(n), lo, m, p, z, e, g))
    case False{} Inl{+q}:
      K.ft(Fi.IsZero(u, p), Equal.trans(Bool, True{}, Nat.is_lt(p, U32.to_nat(n)), False{}, Equal.sym(Bool, Nat.is_lt(p, U32.to_nat(n)), True{}, (%q : {Nat.is_lt(p, U32.to_nat(_)) == True{} : Bool}; K.le.lt(p, U32.to_nat(n2), l))), e))
    case False{} Inr{Tuple{_, y}}:
      late(n, n2, u, p, s2, pg, K.lt.not(p, U32.to_nat(n), e), l, y)

def blank.if(b: Bool, +lo: Nat, +n: U32, +n2: U32, +m: Mm.Buffers, +u: Mm.Buffers, +p: Nat, +s: {W.Size(m, 0) == Some{n} : MU()}, +s2: {W.Size(u, 0) == Some{n2} : MU()}, +pg: Up.Paged(n2), +l: Gc.Le(1n+p, U32.to_nat(n2)), +f: Grows(m, u), +five: Gc.Le(5n, lo), +z: Fi.Blank(U32.to_nat(n), lo, m),
  +r: Gc.Alt({n2 == n : U32}, Gc.And(S.Yes(U32.is_le(16384, n)), Late(n, u))), +e: {Nat.is_lt(p, lo) == b : Bool}) -> Gc.Alt({Nat.is_lt(p, lo) == True{} : Bool}, Fi.IsZero(u, p)):
  match b:
    case True{}:
      Inl{e}
    case False{}:
      Inr{zero.if(Nat.is_lt(p, U32.to_nat(n)), lo, n, n2, m, u, p, s, s2, pg, K.lt.not(p, lo, e), l, f, five, z, r, {==})}

def blank.to(k: Nat, +lo: Nat, +n: U32, +n2: U32, +m: Mm.Buffers, +u: Mm.Buffers, +s: {W.Size(m, 0) == Some{n} : MU()}, +s2: {W.Size(u, 0) == Some{n2} : MU()}, +pg: Up.Paged(n2), +l: Gc.Le(k, U32.to_nat(n2)), +f: Grows(m, u), +five: Gc.Le(5n, lo), +z: Fi.Blank(U32.to_nat(n), lo, m),
  +r: Gc.Alt({n2 == n : U32}, Gc.And(S.Yes(U32.is_le(16384, n)), Late(n, u)))) -> Fi.Blank(k, lo, u):
  match k:
    case 0n:
      Unit{}
    case 1n++p:
      (blank.if(Nat.is_lt(p, lo), lo, n, n2, m, u, p, s, s2, pg, l, f, five, z, r, {==}), blank.to(p, lo, n, n2, m, u, s, s2, pg, K.le.trans(p, 1n+p, U32.to_nat(n2), K.le.right(1n, p), l), f, five, z, r))

def paged(+u: Mm.Buffers, +n: U32, +s: {W.Size(u, 0) == Some{n} : MU()}, h: Pg.First(u)) -> Up.Paged(n):
  (+k, (+e, (_, p))) = h
  %K.some.inj(U32, k, n, Equal.trans(MU(), Some{k}, W.Size(u, 0), Some{n}, Equal.sym(MU(), W.Size(u, 0), Some{k}, e), s)) : Up.Paged(_)
  p

def start.of(+lo: Nat, +m: Mm.Buffers, +u: Mm.Buffers, +k: U32, +sk: {W.Size(m, 0) == Some{k} : MU()}, +fi: Pg.First(u), +f: Grows(m, u), +five: Gc.Le(5n, lo), +z: Fi.Blank(U32.to_nat(k), lo, m), h: Tailed(m, u)) -> Hp.Ex(U32, n2 => Gc.And({W.Size(u, 0) == Some{n2} : MU()}, Fi.Blank(U32.to_nat(n2), lo, u))):
  (+n, (+n2, ((+s, +s2), +r))) = h
  (n2, (s2, blank.to(U32.to_nat(n2), lo, n, n2, m, u, s, s2, paged(u, n2, s2, fi), K.le.refl(U32.to_nat(n2)), f, five,
    (%K.some.inj(U32, k, n, Equal.trans(MU(), Some{k}, W.Size(m, 0), Some{n}, Equal.sym(MU(), W.Size(m, 0), Some{k}, sk), s)) : Fi.Blank(U32.to_nat(_), lo, m); z), r)))

def wide.of(+u: Mm.Buffers, +k: U32, +n2: U32, +n: U32, +s2: {W.Size(u, 0) == Some{n2} : MU()}, +s: {W.Size(u, 0) == Some{n} : MU()}, +l: Gc.Le(128n, U32.to_nat(k)), +a: Gc.Le(U32.to_nat(k), U32.to_nat(n))) -> Gc.Le(128n, U32.to_nat(n2)):
  %K.some.inj(U32, n, n2, Equal.trans(MU(), Some{n}, W.Size(u, 0), Some{n2}, Equal.sym(MU(), W.Size(u, 0), Some{n}, s), s2)) : Gc.Le(128n, U32.to_nat(_))
  K.le.trans(128n, U32.to_nat(k), U32.to_nat(n), l, a)

def wide(+u: Mm.Buffers, +k: U32, +n2: U32, +s2: {W.Size(u, 0) == Some{n2} : MU()}, +l: Gc.Le(128n, U32.to_nat(k)), h: Hp.Ex(U32, n => Gc.And({W.Size(u, 0) == Some{n} : MU()}, Gc.Le(U32.to_nat(k), U32.to_nat(n))))) -> Gc.Le(128n, U32.to_nat(n2)):
  (+n, (+s, +a)) = h
  wide.of(u, k, n2, n, s2, s, l, a)

def bare(+g: N.Prog, +u: Mm.Buffers, +k: U32, +l: Gc.Le(128n, U32.to_nat(k)), h: Hp.Ex(U32, n => Gc.And({W.Size(u, 0) == Some{n} : MU()}, Gc.Le(U32.to_nat(k), U32.to_nat(n))))) -> X.Blanks(False{}, g, u):
  (+n, (s, a)) = h
  (n, (s, (K.le.trans(128n, U32.to_nat(k), U32.to_nat(n), l, a), Unit{})))

def last(+u: Mm.Buffers, +t: Nat, +fi: Pg.First(u)) -> Pg.First(Md.Ready(u, t)):
  +w = Sv.Spirv.with_control(u, 0, 0)
  Pg.first.at(w, Md.Ready(u, t), Hf.size(w, 2, U32.from_nat(t)), Pg.first.at(u, w, Hf.size(u, 0, 0), fi))

def join(+g: N.Prog, +u: Mm.Buffers, +k: U32, +l: Gc.Le(128n, U32.to_nat(k)), +a: Hp.Ex(U32, n => Gc.And({W.Size(u, 0) == Some{n} : MU()}, Gc.Le(U32.to_nat(k), U32.to_nat(n)))), h: Hp.Ex(U32, n2 => Gc.And({W.Size(u, 0) == Some{n2} : MU()}, Fi.Blank(U32.to_nat(n2), Sl.Slice.links(N.Prog.two(g)), u)))) -> X.Blanks(True{}, g, u):
  (+n2, (+s2, b)) = h
  (n2, (s2, (wide(u, k, n2, s2, l, a), b)))

# LEMMA
def blanks(start: Bool, +g: N.Prog, +q: X.Asking, +m: Mm.Buffers, +most: U32, +m1: Mm.Buffers, +t: Nat, +z: Ze.Zeros(m), +h: Gs.Serves(q, m, most, m1), b: X.Blanks(start, g, m)) -> X.Blanks(start, g, Md.Ready(m1, t)):
  match start b:
    case True{} Tuple{+k, Tuple{+s, Tuple{+l, +y}}}:
      +u = Md.Ready(m1, t)
      +f = {(q, (most, (m1, (t, ({==}, h))))) : Grows(m, u)}
      join(g, u, k, l, Gs.longer(m, 5, u, k, s, Gs.ready(q, m, most, m1, t, 5, {==}, h)), start.of(Sl.Slice.links(N.Prog.two(g)), m, u, k, s, last(m1, t, Gs.first(q, m, most, m1, h)), f, {==}, y, ready(q, m, most, m1, t, z, h)))
    case False{} Tuple{+k, Tuple{+s, Tuple{+l, _}}}:
      bare(g, Md.Ready(m1, t), k, l, Gs.longer(m, 5, Md.Ready(m1, t), k, s, Gs.ready(q, m, most, m1, t, 5, {==}, h)))
