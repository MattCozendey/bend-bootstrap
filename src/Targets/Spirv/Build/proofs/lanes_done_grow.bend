import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/like_same.bend as Sk
import ../../Machine/proofs/host/low.bend as Lo
import ../../Machine/proofs/host/model.bend as Md
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_boots.bend as B
import ./lanes_boots_host.bend as Bh
import ./lanes_solo.bend as So
import ./lanes_solo_answer.bend as Sa
import ./lanes_follow.bend as F
import ./lanes_follow_answer.bend as An
import ./lanes_follow_grant.bend as Fr
import ./lanes_follow_hat.bend as Fh
import ./lanes_like_host.bend as Lh
import ./lanes_lists.bend as Lc
import ./lanes_rides.bend as Ri
import ./lanes_done_like.bend as Dl
import ./lanes_done_near.bend as Ne
import ./lanes_done_put.bend as Pt
import ./lanes_done_told.bend as Td
import ./lanes_done_give.bend as Gi

# The start of a dispatch that gives the memory new pages
# =======================================================
#
# The real host may give the memory pages that no one asked for. On the way the host then does the same, with the words of the real buffer, and Bond holds again

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

def MB() -> Data:
  Maybe<&2, Mm.Buffer>

# Control is long enough
# ----------------------
def big.in(+u: Mm.Buffers, +j: U32, +l: Yes(Nat.is_le(127n, U32.to_nat(j))), h: W.In(u, 0, j)) -> Lo.Big(u):
  (+n, (e, +g)) = h
  (n, (e, Lh.lt.of.nat(127, n, K.le.lt.lt(127n, U32.to_nat(j), U32.to_nat(n), l, Q.lt.nat(j, n, K.and.r(U32.is_lt(j, 1073741824), U32.is_lt(j, n), g))))))

def big.top(+two: Nat, +u: Mm.Buffers, t: Ne.Top(Sl.Slice.links(two), u)) -> Lo.Big(u):
  (+j, (+ej, (+y, +e))) = t
  big.in(u, j, (%ej : Yes(Nat.is_le(128n, _)); K.le.add(128n, Nat.mul(32n, two))), K.p2.snd({Sk.Raw(u, 0, j) == Some{y} : Mu()}, W.In(u, 0, j), Sk.raw.read(u, 0, j, y, e)))

# The memory gets no shorter
# --------------------------
def refl(+p: U32) -> Yes(U32.is_le(p, p)):
  Lh.le.of.nat(p, p, K.le.refl(U32.to_nat(p)))

def le.trans(+a: U32, +b: U32, +c: U32, h: Yes(U32.is_le(a, b)), g: Yes(U32.is_le(b, c))) -> Yes(U32.is_le(a, c)):
  Lh.le.of.nat(a, c, K.le.trans(U32.to_nat(a), U32.to_nat(b), U32.to_nat(c), Q.le.nat(a, b, h), Q.le.nat(b, c, g)))

def le.both(+a: U32, +b: U32, h: Yes(U32.is_le(a, b)), g: Yes(U32.is_le(b, a))) -> {a == b : U32}:
  Td.same.nat(a, b, Li.le.eq(U32.to_nat(a), U32.to_nat(b), Q.le.nat(a, b, h), Q.le.nat(b, a, g)))

def lt.le(+a: Nat, +b: Nat, h: Yes(Nat.is_lt(a, b))) -> Gc.Le(a, b):
  K.le.trans(a, 1n+a, b, K.le.succ(a, a, K.le.refl(a)), K.lt.le(a, b, h))

# a number of pages in words is small
def words.lt(+y: U32, +ly: Yes(U32.is_lt(y, 65536)), h: Yes(U32.is_le(1073741824, U32.mul(y, 16384)))) -> Empty:
  K.ff(Empty, le.trans(1073741824, U32.mul(y, 16384), U32.mul(65535, 16384), h, Fh.pages.le(y, 65535, ly, {==}, Lh.le.of.nat(y, 65535, Lc.most(y, ly)))))

def same.page(+p: U32, +y: U32, +lp: Yes(U32.is_lt(p, 65536)), +ly: Yes(U32.is_lt(y, 65536)), +e: {U32.mul(p, 16384) == U32.mul(y, 16384) : U32}) -> {p == y : U32}:
  Td.one(p, y, lp, ly, Some{U32.mul(p, 16384)}, {==}, Equal.cong(U32, Mu(), x => Some{x}, U32.mul(p, 16384), U32.mul(y, 16384), e))

# p pages have no more words than y
def words.le(b: Bool, +p: U32, +y: U32, +lp: Yes(U32.is_lt(p, 65536)), +ly: Yes(U32.is_lt(y, 65536)), +eb: {U32.is_lt(y, p) == b : Bool}, h: Yes(U32.is_le(U32.mul(p, 16384), U32.mul(y, 16384)))) -> Yes(U32.is_le(p, y)):
  match b:
    case False{}:
      Lh.big(y, p, eb)
    case True{}:
      %same.page(p, y, lp, ly, le.both(U32.mul(p, 16384), U32.mul(y, 16384), h, Fh.pages.le(y, p, ly, lp, Lh.le.of.nat(y, p, lt.le(U32.to_nat(y), U32.to_nat(p), Q.lt.nat(y, p, eb)))))) : Yes(U32.is_le(p, _))
      refl(p)

def more.far(+p: U32, +y: U32, +lp: Yes(U32.is_lt(p, 65536)), +ly: Yes(U32.is_lt(y, 65536)), h: Sk.Alt(Yes(U32.is_le(U32.mul(p, 16384), U32.mul(y, 16384))), Yes(U32.is_le(1073741824, U32.mul(y, 16384))))) -> Yes(U32.is_le(p, y)):
  match h:
    case Inl{l}:
      words.le(U32.is_lt(y, p), p, y, lp, ly, {==}, l)
    case Inr{l}:
      Empty.absurd(Yes(U32.is_le(p, y)), words.lt(y, ly, l))

def more.of(+u: Mm.Buffers, +p: U32, +y: U32, +lp: Yes(U32.is_lt(p, 65536)), +pu: N.Pages.are(u, 1, y), h: Sk.Alt({U32.mul(p, 16384) == 0 : U32}, Sk.Long(u, 1, U32.mul(p, 16384)))) -> Yes(U32.is_le(p, y)):
  (+ly, +sy) = pu
  match h:
    case Inl{+e}:
      %Equal.sym(U32, p, 0, same.page(p, 0, lp, {==}, e)) : Yes(U32.is_le(_, y))
      Lh.le.of.nat(0, y, K.le.of_zero(U32.to_nat(y)))
    case Inr{Tuple{+q, Tuple{+eq, l}}}:
      +e = {K.some.inj(U32, q, U32.mul(y, 16384), Equal.trans(Mu(), Some{q}, W.Size(u, 1), Some{U32.mul(y, 16384)}, Equal.sym(Mu(), W.Size(u, 1), Some{q}, eq), sy)) : {q == U32.mul(y, 16384) : U32}}
      more.far(p, y, lp, ly, (%e : Sk.Alt(Yes(U32.is_le(U32.mul(p, 16384), _)), Yes(U32.is_le(1073741824, _))); l))

def more.step(+v: Mm.Buffers, +u: Mm.Buffers, +p: U32, +y: U32, +pv: N.Pages.are(v, 1, p), +pu: N.Pages.are(u, 1, y), h: Sk.Less(v, u, 1)) -> Yes(U32.is_le(p, y)):
  (+lp, +sp) = pv
  (+n, (+e, l)) = h
  more.of(u, p, y, lp, pu, (%K.some.inj(U32, n, U32.mul(p, 16384), Equal.trans(Mu(), Some{n}, W.Size(v, 1), Some{U32.mul(p, 16384)}, Equal.sym(Mu(), W.Size(v, 1), Some{n}, e), sp)) : Sk.Alt({_ == 0 : U32}, Sk.Long(u, 1, _)); l))

# LEMMA
def more(+v: Mm.Buffers, +u: Mm.Buffers, +p: U32, +y: U32, +pv: N.Pages.are(v, 1, p), +pu: N.Pages.are(u, 1, y), +lo: N.Longer(v, u, 1)) -> Yes(U32.is_le(p, y)):
  more.step(v, u, p, y, pv, pu, Lh.less(v, v, u, 1, Fh.less(v, v, p, p, refl(p), pv, pv), lo))

# The word 34 says no more pages than there are
# ---------------------------------------------
# LEMMA: when it is so on the way, it is so in the real lane
def told.real(+m: Mm.Buffers, +v: Mm.Buffers, +s: B.Same.size(m, v, 1), t: Ne.Told(m), h: Ne.Memory.said(m, v)) -> Ne.Told(v):
  match t h:
    case +x Inl{+e}:
      Ne.told.move(m, v, s, e, x)
    case _ Inr{Inl{Tuple{+y, Tuple{+e, +p}}}}:
      (y, (y, (e, (p, refl(y)))))
    case _ Inr{Inr{Tuple{_, x}}}:
      x

def told.over(+v: Mm.Buffers, t: Ne.Told(v), o: B.Over(v)) -> Empty:
  match t o:
    case Tuple{+x, Tuple{+p, Tuple{+ex, Tuple{Tuple{+lp, +sp}, +l}}}} Tuple{+z, Tuple{+r, Tuple{+n, Tuple{Tuple{+ez, +lz}, Tuple{+lr, Tuple{+sn, +ln}}}}}}:
      +xz = {K.some.inj(U32, x, z, Equal.trans(Mu(), Some{x}, Me.Read(v, 0, 34), Some{z}, Equal.sym(Mu(), Me.Read(v, 0, 34), Some{x}, ex), ez)) : {x == z : U32}}
      +np = {K.some.inj(U32, n, U32.mul(p, 16384), Equal.trans(Mu(), Some{n}, W.Size(v, 1), Some{U32.mul(p, 16384)}, Equal.sym(Mu(), W.Size(v, 1), Some{n}, sn), sp)) : {n == U32.mul(p, 16384) : U32}}
      +pr = {words.le(U32.is_lt(r, p), p, r, lp, lr, {==}, Lh.le.of.nat(U32.mul(p, 16384), U32.mul(r, 16384), (%np : Gc.Le(U32.to_nat(_), U32.to_nat(U32.mul(r, 16384))); ln))) : Yes(U32.is_le(p, r))}
      K.ff(Empty, (%Q.le.not(x, r, le.trans(x, p, r, l, pr)) : Yes(_); (%Equal.sym(U32, x, z, xz) : Yes(U32.is_lt(r, _)); lz)))

# The size of the memory at the start of a dispatch
# -------------------------------------------------
# it has more pages, and the word 34 says how many
def Grown(+v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Hp.Ex(U32, p => Hp.Ex(U32, y => Gc.And(Gc.And(N.Pages.are(v, 1, p), N.Pages.are(u, 1, y)), Gc.And(Yes(U32.is_lt(p, y)), S.Control.is(u, 34, y)))))

def size.eq(+v: Mm.Buffers, +u: Mm.Buffers, +p: U32, +y: U32, +pv: N.Pages.are(v, 1, p), +pu: N.Pages.are(u, 1, y), +e: {p == y : U32}) -> B.Same.size(v, u, 1):
  (_, +sp) = pv
  (_, +sy) = pu
  Equal.trans(Mu(), W.Size(u, 1), Some{U32.mul(y, 16384)}, W.Size(v, 1), sy, (%e : {Some{U32.mul(_, 16384)} == W.Size(v, 1) : Mu()}; Equal.sym(Mu(), W.Size(v, 1), Some{U32.mul(p, 16384)}, sp)))

def size.if(b: Bool, +v: Mm.Buffers, +u: Mm.Buffers, +p: U32, +y: U32, +pv: N.Pages.are(v, 1, p), +pu: N.Pages.are(u, 1, y), +ey: S.Control.is(u, 34, y), +l: Yes(U32.is_le(p, y)), +eb: {U32.is_lt(p, y) == b : Bool}) -> Gc.Alt(B.Same.size(v, u, 1), Grown(v, u)):
  match b:
    case True{}:
      Inr{(p, (y, ((pv, pu), (eb, ey))))}
    case False{}:
      Inl{size.eq(v, u, p, y, pv, pu, le.both(p, y, l, Lh.big(p, y, eb)))}

# LEMMA
def size.of(+v: Mm.Buffers, +u: Mm.Buffers, +lo: N.Longer(v, u, 1), +t: Ne.Told(v), h: B.Memory.pages(Unit, v, u)) -> Gc.Alt(B.Same.size(v, u, 1), Grown(v, u)):
  match t h:
    case Tuple{_, Tuple{+p, Tuple{_, Tuple{+pv, _}}}} Inl{Tuple{+y, Tuple{+ey, +pu}}}:
      size.if(U32.is_lt(p, y), v, u, p, y, pv, pu, ey, more(v, u, p, y, pv, pu, lo), {==})
    case _ Inr{Tuple{_, Inl{Tuple{s, _}}}}:
      Inl{s}
    case +t0 Inr{Tuple{_, Inr{o}}}:
      Empty.absurd(Gc.Alt(B.Same.size(v, u, 1), Grown(v, u)), told.over(v, t0, o))

# The step of the host on the way
# -------------------------------
def Ps(+y: U32) -> Pt.Puts():
  [Pt.Put{34, y}, Pt.Put{4, y}]

def Way(+m: Mm.Buffers, +y: U32, +d: Mm.Buffer) -> Mm.Buffers:
  Pt.Do(Ps(y), Fr.Given(m, 1, y, d))

def page.id(d: Mm.Buffer, +y: U32, +e: {Mm.Buffer.size(d) == U32.mul(y, 16384) : U32}) -> {Bh.Page(d, y) == d : Mm.Buffer}:
  match d:
    case Mm.Buffer{+n, +ws, +cs}:
      %e : {Mm.Buffer{_, ws, cs} == Mm.Buffer{n, ws, cs} : Mm.Buffer}
      {==}

# the memory on the way is the real one now
def same.one(+m: Mm.Buffers, +u: Mm.Buffers, +y: U32, +d: Mm.Buffer, +ed: {Mm.Buffers.at(u, 1) == Some{d} : MB()}, +pu: N.Pages.are(u, 1, y)) -> {Mm.Buffers.at(Way(m, y, d), 1) == Mm.Buffers.at(u, 1) : MB()}:
  (_, +sy) = pu
  Equal.trans(MB(), Mm.Buffers.at(Way(m, y, d), 1), Some{Bh.Page(d, y)}, Mm.Buffers.at(u, 1), Gi.at.new(Ps(y), m, 1, y, d, {==}), Equal.trans(MB(), Some{Bh.Page(d, y)}, Some{d}, Mm.Buffers.at(u, 1), Equal.cong(Mm.Buffer, MB(), x => Some{x}, Bh.Page(d, y), d, page.id(d, y, An.size.of(u, 1, y, d, ed, sy))), Equal.sym(MB(), Mm.Buffers.at(u, 1), Some{d}, ed)))

# LEMMA
def bond(+two: Nat, +b: U32, +m: Mm.Buffers, +u: Mm.Buffers, +y: U32, +d: Mm.Buffer, +f: Pt.Fits(two), +ed: {Mm.Buffers.at(u, 1) == Some{d} : MB()}, +pu: N.Pages.are(u, 1, y), +ey: S.Control.is(u, 34, y), al: Ne.Alls(Ne.Kept(two, False{}), m, u), near: B.Pages.near(m, u, 38, 2), w2: Dl.Whole(m, u, 2), w3: Dl.Whole(m, u, 3), ow: Ne.Own(two, b, False{}, False{}, u)) ->
  Ne.Bond(two, b, False{}, False{}, Way(m, y, d), u):
  ((e0, _), a) = al
  +g = Fr.Given(m, 1, y, d)
  +x = Way(m, y, d)
  +n = {same.one(m, u, y, d, ed, pu) : {Mm.Buffers.at(x, 1) == Mm.Buffers.at(u, 1) : MB()}}
  +eg = {Fr.given.other(d, m, 1, y, 0, {==}) : {Mm.Buffers.at(g, 0) == Mm.Buffers.at(m, 0) : MB()}}
  +s2 = {Gi.at.same(Ps(y), m, 1, y, d, 2, {==}, {==}) : {Mm.Buffers.at(x, 2) == Mm.Buffers.at(m, 2) : MB()}}
  +s3 = {Gi.at.same(Ps(y), m, 1, y, d, 3, {==}, {==}) : {Mm.Buffers.at(x, 3) == Mm.Buffers.at(m, 3) : MB()}}
  ((((Gi.moves(Ps(y), Nil{}, g, u, m, u, 0, eg, {==}, {==}, {==}, e0), Unit{}), Pt.tail(two, Ps(y), Nil{}, g, u, m, u, f, eg, {==}, {==}, {==}, a)),
      (Inr{Inl{(y, (ey, pu))}}, Gi.near.two(Ps(y), Nil{}, g, u, m, u, 38, 2, eg, {==}, {==}, {==}, {==}, near))),
    (((Gi.longer.eq(x, u, U32.mul(y, 16384), Gi.new.size(Ps(y), m, 1, y, d, {==}), n), (Equal.trans(MB(), Mm.Buffers.at(x, 2), Mm.Buffers.at(m, 2), Mm.Buffers.at(u, 2), s2, w2), Equal.trans(MB(), Mm.Buffers.at(x, 3), Mm.Buffers.at(m, 3), Mm.Buffers.at(u, 3), s3, w3))), Equal.sym(Mu(), W.Size(x, 1), W.Size(u, 1), Gi.size.cong(x, u, 1, n))),
      (Inl{{==}}, ow)))

def size.zero(+m: Mm.Buffers, +y: U32, +d: Mm.Buffer, +b: Lo.Big(Fr.Given(m, 1, y, d))) -> N.Size.stays(m, Way(m, y, d), 0):
  +g = Fr.Given(m, 1, y, d)
  +h = Sv.Spirv.with_control(g, 4, y)
  +e = {Ri.size.put(g, 4, y, b, {==}) : {W.Size(h, 0) == W.Size(g, 0) : Mu()}}
  Equal.trans(Mu(), W.Size(Way(m, y, d), 0), W.Size(h, 0), W.Size(m, 0), Ri.size.put(h, 34, y, Lo.big.move(g, h, b, e), {==}), Equal.trans(Mu(), W.Size(h, 0), W.Size(g, 0), W.Size(m, 0), e, Gi.size.cong(g, m, 0, Fr.given.other(d, m, 1, y, 0, {==}))))

# LEMMA
def host(+two: Nat, +cap: U32, +m: Mm.Buffers, +y: U32, +d: Mm.Buffer, +p: U32, +n2: U32, +gv: {Md.Gives(cap) == True{} : Bool}, +f: {Nm.fits(Nu.n32(), An.Size(two)) == True{} : Bool}, +bm: Lo.Big(m), +st: S.Control.is(m, 0, 0), +pm: N.Pages.are(m, 1, p), +s2: {W.Size(m, 2) == Some{n2} : Mu()}, +ly: Yes(U32.is_lt(y, 65536)), +lt: Yes(U32.is_lt(p, y)), +lo: N.Longer(m, Way(m, y, d), 1)) ->
  Gc.And(Gi.Host(two, cap, m, Way(m, y, d)), N.Break.next(False{}, m, Way(m, y, d), False{})):
  +g = Fr.Given(m, 1, y, d)
  +w = Way(m, y, d)
  +eg = {Fr.given.other(d, m, 1, y, 0, {==}) : {Mm.Buffers.at(g, 0) == Mm.Buffers.at(m, 0) : MB()}}
  +b = {Gi.big(two, m, g, eg, bm) : Lo.Big(g)}
  +pw = {(ly, Gi.new.size(Ps(y), m, 1, y, d, {==})) : N.Pages.are(w, 1, y)}
  +w4 = {Gi.word(Ps(y), g, 4, y, b, {==}, {==}) : S.Control.is(w, 4, y)}
  +w34 = {Gi.word(Ps(y), g, 34, y, b, {==}, {==}) : S.Control.is(w, 34, y)}
  +k = {Equal.sym(Mu(), Me.Read(m, 0, 38), Me.Read(w, 0, 38), Gi.still(Ps(y), g, m, 38, eg, {==})) : {Me.Read(w, 0, 38) == Me.Read(m, 0, 38) : Mu()}}
  +a2 = {Gi.at.same(Ps(y), m, 1, y, d, 2, {==}, {==}) : {Mm.Buffers.at(w, 2) == Mm.Buffers.at(m, 2) : MB()}}
  +le = {lt.le(U32.to_nat(p), U32.to_nat(y), Q.lt.nat(p, y, lt)) : Gc.Le(U32.to_nat(p), U32.to_nat(y))}
  +g2 = {Inl{Equal.sym(MB(), Mm.Buffers.at(w, 2), Mm.Buffers.at(m, 2), a2)} : Sa.Grows(m, w, 2)}
  +z = {Gi.new.size(Ps(y), m, 1, y, d, {==}) : {W.Size(w, 1) == Some{U32.mul(y, 16384)} : Mu()}}
  +rest = {(Inl{st}, (Pt.stay(3n, 35n, Ps(y), g, m, eg, {==}), (Pt.stay(Nat.sub(An.Size(two), 39n), 39n, Ps(y), g, m, eg, Pt.before.outs(Nat.sub(An.Size(two), 39n), 39n, Ps(y), An.rest.fits(An.Size(two), 39n, f, An.size.above(two)), {==})),
    (Inr{(Equal.trans(Mu(), Me.Read(w, 0, 34), Some{y}, Me.Read(w, 0, 4), w34, Equal.sym(Mu(), Me.Read(w, 0, 4), Some{y}, w4)), (y, (w4, z)))}, (Inl{k}, (lo, (Sa.grown(m, w, 2, n2, s2, g2), Gi.at.same(Ps(y), m, 1, y, d, 3, {==}, {==})))))))) : N.Host.rest(m, w, two)}
  +known = {(p, (y, ((pm, pw), (Lh.le.of.nat(p, y, le), Inr{Inl{w34}})))) : N.Pages.known(m, w)}
  +reads = {(Equal.trans(Mu(), Me.Read(w, 0, 0), Me.Read(m, 0, 0), Some{0}, Pt.out(Ps(y), g, m, 0, eg, {==}), st), (Pt.stay(23n, 11n, Ps(y), g, m, eg, {==}), ((Inl{st}, known), rest))) : N.Break.reads(m, w, two)}
  +an = {(Inl{st}, (Inr{(Gi.size.cong(w, m, 2, a2), k)}, (p, (y, ((pm, pw), Inr{(Inl{w34}, (Lh.le.of.nat(p, y, le), An.below(y, cap, gv, ly)))}))))) : F.Answers(True{}, cap, m, w)}
  (((reads, (An.arrays(m, w, g2), size.zero(m, y, d, b))), an), Inr{((st, (p, (y, ((pm, pw), lt)))), ({==}, Inl{{==}}))})
