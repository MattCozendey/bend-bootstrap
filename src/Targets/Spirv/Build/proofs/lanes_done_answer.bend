# The host answers a question for pages
# =====================================
#
# For Done.law. The real lane u asks for pages (the status 4), and so does the way m. Whatever the real host gives, the host of the way gives the same, and all that holds between two steps (Inv of ./lanes_done_state.bend) holds again. LEMMA answer.

import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nat.bend as Ng
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/host/low.bend as Lo
import ../../Machine/proofs/like_same.bend as Sa
import ../../Link/proofs/boot_line.bend as Bt
import ../../Link/proofs/boot.bend as Bu
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_boots.bend as B
import ./lanes_boots_act.bend as Ac
import ./lanes_boots_host.bend as Bh
import ./lanes_follow.bend as Fo
import ./lanes_follow_answer.bend as An
import ./lanes_follow_grant.bend as Fr
import ./lanes_solo_grown.bend as Sg
import ./lanes_ways.bend as Wy
import ./lanes_done_like.bend as Dl
import ./lanes_done_near.bend as Ne
import ./lanes_done_told.bend as Td
import ./lanes_done_put.bend as Pt
import ./lanes_done_give.bend as Gi
import ./lanes_done_grow.bend as Gp
import ./lanes_done_begin.bend as Bg
import ./lanes_done_parts.bend as Dp
import ./lanes_done_state.bend as Ds

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

def MB() -> Data:
  Maybe<&2, Mm.Buffer>

# What the way alone has behind an answer
# ---------------------------------------

def first.same(+m: Mm.Buffers, +w: Mm.Buffers, +b: U32, h: W.In(m, b, 0), l: N.Longer(m, w, b)) -> {Me.Read(m, b, 0) == Me.Read(w, b, 0) : Mu()}:
  (+n, (+e, +a)) = h
  (+k, (+e2, +ws)) = l
  +x = {K.some.inj(U32, n, k, Equal.trans(Mu(), Some{n}, W.Size(m, b), Some{k}, Equal.sym(Mu(), W.Size(m, b), Some{n}, e), e2)) : {n == k : U32}}
  Bh.both.at(U32.to_nat(k), 0n, m, b, 0n, w, (%x : Yes(Nat.is_lt(0n, U32.to_nat(_))); (%Ng.lt.to(0, n) : Yes(_); K.and.r(U32.is_lt(0, 1073741824), U32.is_lt(0, n), a))), ws)

def first.in(+m: Mm.Buffers, +w: Mm.Buffers, +b: U32, +e: {Me.Read(m, b, 0) == Me.Read(w, b, 0) : Mu()}, h: Sigma<&2, &2, U32, x => {Me.Read(m, b, 0) == Some{x} : Mu()}>) -> W.In(w, b, 0):
  (+x, +ex) = h
  Dl.in.some(w, b, 0, (x, Equal.trans(Mu(), Me.Read(w, b, 0), Me.Read(m, b, 0), Some{x}, Equal.sym(Mu(), Me.Read(m, b, 0), Me.Read(w, b, 0), e), ex)))

# LEMMA
def ground.host(+two: Nat, +m: Mm.Buffers, +w: Mm.Buffers, h: N.Break.puts(m, w, two), +p1: Hp.Ex(U32, p => N.Pages.are(w, 1, p)), +p2: Hp.Ex(U32, p => N.Pages.are(w, 2, p)), g: Ds.Ground(m)) -> Ds.Ground(w):
  ((_, (_, (_, (_, (_, (_, (_, (_, (+l1, (+l2, _)))))))))), (_, +s0)) = h
  ((+n, (+en, +ln)), (_, (_, (+a, +wd)))) = g
  ((n, (Equal.trans(Mu(), W.Size(w, 0), W.Size(m, 0), Some{n}, s0, en), ln)), (p1, (p2, (first.in(m, w, 2, first.same(m, w, 2, a, l2), Sa.in.some(m, 2, 0, a)),
    Equal.trans(Mu(), Me.Read(w, 1, 128), Me.Read(m, 1, 128), Some{0}, Equal.sym(Mu(), Me.Read(m, 1, 128), Me.Read(w, 1, 128), Ne.longer.at(m, w, 128, l1, Dl.in.some(m, 1, 128, (0, wd)))), wd)))))

def zero.host(+two: Nat, +m: Mm.Buffers, +w: Mm.Buffers, h: N.Break.puts(m, w, two)) -> S.Control.is(w, 0, 0):
  ((z, _), _) = h
  z

# What the real host gives
# ------------------------

def If(b: Bool, A: Data) -> Data:
  Bool.pick(Data, b, A, Unit)

# free: the driver refuses no pages
def Answered(+two: Nat, +free: Bool, +most: U32, +x: Maybe<&2, Nat>, +m: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Sigma<&2, &2, U32, a => Sigma<&2, &2, U32, n => Sigma<&2, &2, Mm.Buffers, w => Sigma<&2, &2, Mm.Buffers, m2 =>
    K.P2(K.P2(K.P2(Yes(U32.is_lt(a, 3)), Yes(U32.is_lt(0, a))), K.P2(Hp.Ex(U32, p => N.Pages.are(u, a, p)), B.Asked(u, a, n))), K.P2(K.P2({Sv.Spirv.grow(u, a, n, x, most) == Some{w} : Maybe<&2, Mm.Buffers>}, B.Count.zero(w)),
      K.P2(K.P2(Gi.Host(two, Bg.Most(), m, m2), If(free, Wy.Fills(most, m, m2))), Ds.Inv(two, Ds.Base(), True{}, True{}, m2, B.Served(w)))))>>>>

def fills.some(x: Maybe<&2, Nat>, +most: U32, +c: U32, +y: U32, +p: U32, +m: Mm.Buffers, +w: Mm.Buffers, h: Yes(Maybe.is_some(&2, Nat, x)), +v3: S.Control.is(m, 3, c), +v4: S.Control.is(m, 4, y), +pm: Fo.Pages(m, c, p), +pw: Fo.Pages(w, c, Sv.Spirv.grown(x, p, y, most))) -> Wy.Fills(most, m, w):
  match x h pw:
    case None{} h0 _:
      K.ff(Wy.Fills(most, m, w), h0)
    case Some{+k} _ pw0:
      Gi.fills(k, most, c, y, p, Sv.Spirv.grown(Some{k}, p, y, most), m, w, v3, v4, pm, pw0, {==})

def fills.if(free: Bool, +x: Maybe<&2, Nat>, +most: U32, +c: U32, +y: U32, +p: U32, +m: Mm.Buffers, +w: Mm.Buffers, h: Gc.Alt({free == False{} : Bool}, Yes(Maybe.is_some(&2, Nat, x))), +v3: S.Control.is(m, 3, c), +v4: S.Control.is(m, 4, y), +pm: Fo.Pages(m, c, p), +pw: Fo.Pages(w, c, Sv.Spirv.grown(x, p, y, most))) -> If(free, Wy.Fills(most, m, w)):
  match free h:
    case False{} _:
      Unit{}
    case True{} Inl{e}:
      K.ft(Wy.Fills(most, m, w), e)
    case True{} Inr{s}:
      fills.some(x, most, c, y, p, m, w, s, v3, v4, pm, pw)

# the end of the dispatch writes the word 0 alone
def Zero() -> Pt.Puts():
  [Pt.Put{0, 0}]

def zero.before(+w: Mm.Buffers, h: B.Count.zero(B.Served(w))) -> B.Count.zero(w):
  match h:
    case Inl{z}:
      Inl{Equal.trans(Mu(), Me.Read(w, 0, 40), Me.Read(B.Served(w), 0, 40), Some{0}, Equal.sym(Mu(), Me.Read(B.Served(w), 0, 40), Me.Read(w, 0, 40), Pt.do.out(Zero(), w, 40, {==})), z)}
    case Inr{Tuple{z, Tuple{e, Tuple{+x, g}}}}:
      Inr{(Equal.trans(Mu(), Me.Read(w, 0, 54), Me.Read(B.Served(w), 0, 54), Some{Ds.Base()}, Equal.sym(Mu(), Me.Read(B.Served(w), 0, 54), Me.Read(w, 0, 54), Pt.do.out(Zero(), w, 54, {==})), z),
        ((%Pt.do.at(Zero(), w, 1, {==}) : {W.Read.at(_, 128) == Some{0} : Mu()}; e), (x, (%Pt.do.at(Zero(), w, 2, {==}) : {W.Read.at(_, 0) == Some{x} : Mu()}; g))))}

def page.of(+u: Mm.Buffers, +a: U32, +p: U32, +d: Mm.Buffer, +lp: Yes(U32.is_lt(p, 65536)), +ed: {Mm.Buffers.at(u, a) == Some{d} : MB()}, pu: N.Pages.are(u, a, p)) -> {Sv.Spirv.pages(d) == p : U32}:
  (_, s) = pu
  %Equal.sym(U32, Mm.Buffer.size(d), U32.mul(p, 16384), An.size.of(u, a, p, d, ed, s)) : {U32.div(_, 16384) == p : U32}
  Bt.pages.back(p, lp)

# a: the buffer of the question, which is 1 or 2
def close(+two: Nat, +free: Bool, +most: U32, +x: Maybe<&2, Nat>, +m: Mm.Buffers, +u: Mm.Buffers, +a: U32, +y: U32, +p: U32, +q: U32, +d: Mm.Buffer, +la: Yes(U32.is_lt(a, 3)), +l0: Yes(U32.is_lt(0, a)), +eq: {Sv.Spirv.grown(x, p, y, most) == q : U32},
  +lp: Yes(U32.is_lt(p, 65536)), +pu: N.Pages.are(u, a, p), +ed: {Mm.Buffers.at(u, a) == Some{d} : MB()}, +u3: S.Control.is(u, 3, a), +u4: S.Control.is(u, 4, y), +g: Ds.Ground(m), +p1: Hp.Ex(U32, p => N.Pages.are(Gi.Way(m, a, q, d), 1, p)), +p2: Hp.Ex(U32, p => N.Pages.are(Gi.Way(m, a, q, d), 2, p)),
  +ho: Gi.Host(two, Bg.Most(), m, Gi.Way(m, a, q, d)), +fl: If(free, Wy.Fills(most, m, Gi.Way(m, a, q, d))), +bd: Ne.Bond(two, Ds.Base(), True{}, True{}, Gi.Way(m, a, q, d), Gi.Real(u, a, q, d))) -> Answered(two, free, most, x, m, u):
  +v = {Fr.Given(u, a, q, d) : Mm.Buffers}
  +w = {Sv.Spirv.with_control(v, 4, q) : Mm.Buffers}
  +m2 = {Gi.Way(m, a, q, d) : Mm.Buffers}
  +pt = {K.p2.fst(N.Break.puts(m, m2, two), N.Served.low(m, m2), K.p2.fst(Gc.And(N.Break.puts(m, m2, two), N.Served.low(m, m2)), Fo.Answers(True{}, Bg.Most(), m, m2), ho)) : N.Break.puts(m, m2, two)}
  +g2 = {ground.host(two, m, m2, pt, p1, p2, g) : Ds.Ground(m2)}
  (a, (y, (w, (m2, (((la, l0), ((p, pu), (u3, u4))), ((Fr.grow(d, u, a, p, y, q, x, most, la, ed, page.of(u, a, p, d, lp, ed, pu), eq), zero.before(w, Ds.zero.of(two, True{}, True{}, m2, Gi.Real(u, a, q, d), g2, bd))),
    ((ho, fl), ((g2, zero.host(two, m, m2, pt)), bd))))))))

# More pages for the memory
# -------------------------

def Real.is(+u: Mm.Buffers, +b: U32) -> Data:
  Hp.Ex(Mm.Buffer, d => {Mm.Buffers.at(u, b) == Some{d} : MB()})

def memory(+two: Nat, +free: Bool, +most: U32, +x: Maybe<&2, Nat>, +m: Mm.Buffers, +u: Mm.Buffers, +y: U32, +p: U32, +p2: U32, +q: U32, rl: Real.is(u, 1), +eq: {Sv.Spirv.grown(x, p, y, most) == q : U32}, +ge: Yes(U32.is_le(p, q)), +lq: Yes(U32.is_lt(q, 65536)), +f: Ac.Fits(two),
  +gv: Gc.Alt({free == False{} : Bool}, Yes(Maybe.is_some(&2, Nat, x))), +st: S.Control.is(m, 0, 4), +v3: S.Control.is(m, 3, 1), +v4: S.Control.is(m, 4, y), +u3: S.Control.is(u, 3, 1), +u4: S.Control.is(u, 4, y), +ak: S.Words.both(2n, m, 0, 3n, u, 0, 3n), +pm: N.Pages.are(m, 1, p), +pn: N.Pages.are(m, 2, p2), +c: N.Counted(m), +g: Ds.Ground(m), +bm: Lo.Big(m), +bu: Lo.Big(u),
  +five: S.Control.is(u, 5, 0), +sz: B.Same.size(m, u, 1), +lo: N.Longer(m, u, 1), +bd: Ne.Bond(two, Ds.Base(), True{}, False{}, m, u)) -> Answered(two, free, most, x, m, u):
  (+d, +ed) = rl
  +lp = {K.p2.fst(Yes(U32.is_lt(p, 65536)), {W.Size(m, 1) == Some{U32.mul(p, 16384)} : Mu()}, pm) : Yes(U32.is_lt(p, 65536))}
  +sm = {K.p2.snd(Yes(U32.is_lt(p, 65536)), {W.Size(m, 1) == Some{U32.mul(p, 16384)} : Mu()}, pm) : {W.Size(m, 1) == Some{U32.mul(p, 16384)} : Mu()}}
  +ln = {K.p2.fst(Yes(U32.is_lt(p2, 65536)), {W.Size(m, 2) == Some{U32.mul(p2, 16384)} : Mu()}, pn) : Yes(U32.is_lt(p2, 65536))}
  +sn = {K.p2.snd(Yes(U32.is_lt(p2, 65536)), {W.Size(m, 2) == Some{U32.mul(p2, 16384)} : Mu()}, pn) : {W.Size(m, 2) == Some{U32.mul(p2, 16384)} : Mu()}}
  +pu = {(lp, Equal.trans(Mu(), W.Size(u, 1), W.Size(m, 1), Some{U32.mul(p, 16384)}, sz, sm)) : N.Pages.are(u, 1, p)}
  +w = {Gi.Way(m, 1, q, d) : Mm.Buffers}
  +pw = {(lq, Gi.new.size(Gi.Ps(q), m, 1, q, d, {==})) : N.Pages.are(w, 1, q)}
  +ho = {Bg.hosts(two, m, w, Gi.memory.host(two, Bg.Top(), m, d, y, p, U32.mul(p2, 16384), q, {==}, Ac.size.fits(two, f), bm, st, v3, v4, pm, sn, lq, Gi.memory.longer(m, u, q, d, sz, lo, Gi.real.longer(u, p, q, d, pu, lq, ge, ed)), (%eq : Sg.Enough(p, y, _); Sg.grown(x, p, y, most)))) : Gi.Host(two, Bg.Most(), m, w)}
  close(two, free, most, x, m, u, 1, y, p, q, d, {==}, {==}, eq, lp, pu, ed, u3, u4, g, (q, pw), (p2, (ln, Equal.trans(Mu(), W.Size(w, 2), W.Size(m, 2), Some{U32.mul(p2, 16384)}, Gi.size.cong(w, m, 2, Gi.at.same(Gi.Ps(q), m, 1, q, d, 2, {==}, {==})), sn))), ho,
    fills.if(free, x, most, 1, y, p, m, w, gv, v3, v4, pm, (%Equal.sym(U32, Sv.Spirv.grown(x, p, y, most), q, eq) : Fo.Pages(w, 1, _); pw)),
    Gi.memory.bond(two, Ds.Base(), False{}, m, u, p, q, d, Ac.link.fits(100n, two, f, {==}), bm, bu, five, pm, pu, lq, ge, ed, Td.told.of(m, p, pm, c), ak, bd))

# More pages for the arrays
# -------------------------

def arrays(+two: Nat, +free: Bool, +most: U32, +x: Maybe<&2, Nat>, +m: Mm.Buffers, +u: Mm.Buffers, +y: U32, +p: U32, +p1: U32, +q: U32, rl: Real.is(u, 2), +eq: {Sv.Spirv.grown(x, p, y, most) == q : U32}, +ge: Yes(U32.is_le(p, q)), +lq: Yes(U32.is_lt(q, 65536)), +f: Ac.Fits(two),
  +gv: Gc.Alt({free == False{} : Bool}, Yes(Maybe.is_some(&2, Nat, x))), +st: S.Control.is(m, 0, 4), +v3: S.Control.is(m, 3, 2), +v4: S.Control.is(m, 4, y), +u3: S.Control.is(u, 3, 2), +u4: S.Control.is(u, 4, y), +ak: S.Words.both(2n, m, 0, 3n, u, 0, 3n), +pm: N.Pages.are(m, 2, p), +pn: N.Pages.are(m, 1, p1), +ct: Wy.Count.true(m, 38, 2), +g: Ds.Ground(m), +bm: Lo.Big(m), +bu: Lo.Big(u),
  +five: S.Control.is(u, 5, 0), +wh: Dl.Whole(m, u, 2), +bd: Ne.Bond(two, Ds.Base(), True{}, False{}, m, u)) -> Answered(two, free, most, x, m, u):
  (+d, +ed) = rl
  +lp = {K.p2.fst(Yes(U32.is_lt(p, 65536)), {W.Size(m, 2) == Some{U32.mul(p, 16384)} : Mu()}, pm) : Yes(U32.is_lt(p, 65536))}
  +sm = {K.p2.snd(Yes(U32.is_lt(p, 65536)), {W.Size(m, 2) == Some{U32.mul(p, 16384)} : Mu()}, pm) : {W.Size(m, 2) == Some{U32.mul(p, 16384)} : Mu()}}
  +ln = {K.p2.fst(Yes(U32.is_lt(p1, 65536)), {W.Size(m, 1) == Some{U32.mul(p1, 16384)} : Mu()}, pn) : Yes(U32.is_lt(p1, 65536))}
  +sn = {K.p2.snd(Yes(U32.is_lt(p1, 65536)), {W.Size(m, 1) == Some{U32.mul(p1, 16384)} : Mu()}, pn) : {W.Size(m, 1) == Some{U32.mul(p1, 16384)} : Mu()}}
  +w = {Gi.Way(m, 2, q, d) : Mm.Buffers}
  +pw = {(lq, Gi.new.size(Gi.Ps(q), m, 2, q, d, {==})) : N.Pages.are(w, 2, q)}
  +ho = {Bg.hosts(two, m, w, Gi.arrays.host(two, Bg.Top(), m, d, y, p, p1, q, {==}, Ac.size.fits(two, f), bm, st, v3, v4, pm, pn, Equal.trans(MB(), Mm.Buffers.at(m, 2), Mm.Buffers.at(u, 2), Some{d}, wh, ed), lq, (%eq : Sg.Enough(p, y, _); Sg.grown(x, p, y, most)))) : Gi.Host(two, Bg.Most(), m, w)}
  close(two, free, most, x, m, u, 2, y, p, q, d, {==}, {==}, eq, lp, (lp, Equal.trans(Mu(), W.Size(u, 2), W.Size(m, 2), Some{U32.mul(p, 16384)}, Ne.whole.size(m, u, 2, wh), sm)), ed, u3, u4, g,
    (p1, (ln, Equal.trans(Mu(), W.Size(w, 1), W.Size(m, 1), Some{U32.mul(p1, 16384)}, Gi.size.cong(w, m, 1, Gi.at.same(Gi.Ps(q), m, 2, q, d, 1, {==}, {==})), sn))), (q, pw), ho,
    fills.if(free, x, most, 2, y, p, m, w, gv, v3, v4, pm, (%Equal.sym(U32, Sv.Spirv.grown(x, p, y, most), q, eq) : Fo.Pages(w, 2, _); pw)),
    Gi.arrays.bond(two, Ds.Base(), False{}, m, u, U32.mul(p1, 16384), q, d, Ac.link.fits(100n, two, f, {==}), bm, bu, five, sn, ct, ak, bd))

# The answer
# ----------

def four.in(+m: Mm.Buffers, h: Lo.Big(m)) -> Sigma<&2, &2, U32, y => S.Control.is(m, 4, y)>:
  (+n, (+e, +l)) = h
  Sa.in.some(m, 0, 4, (n, (e, Ne.down(4, 127, n, {==}, l))))

def asked.of(+m: Mm.Buffers, +u: Mm.Buffers, h: Ne.Asked(True{}, m, u)) -> S.Words.both(2n, m, 0, 3n, u, 0, 3n):
  match h:
    case Inl{e}:
      K.ft(S.Words.both(2n, m, 0, 3n, u, 0, 3n), e)
    case Inr{w}:
      w

def three.same(+m: Mm.Buffers, +u: Mm.Buffers, h: S.Words.both(2n, m, 0, 3n, u, 0, 3n)) -> {Me.Read(u, 0, 3) == Me.Read(m, 0, 3) : Mu()}:
  (_, (e, _)) = h
  Equal.sym(Mu(), Me.Read(m, 0, 3), Me.Read(u, 0, 3), e)

def four.same(+m: Mm.Buffers, +u: Mm.Buffers, h: S.Words.both(2n, m, 0, 3n, u, 0, 3n)) -> {Me.Read(u, 0, 4) == Me.Read(m, 0, 4) : Mu()}:
  (e, _) = h
  Equal.sym(Mu(), Me.Read(m, 0, 4), Me.Read(u, 0, 4), e)

def bond.asked(+two: Nat, +m: Mm.Buffers, +u: Mm.Buffers, h: Ne.Bond(two, Ds.Base(), True{}, False{}, m, u)) -> Ne.Asked(True{}, m, u):
  (_, (_, (a, _))) = h
  a

def answer.y(+two: Nat, +free: Bool, +most: U32, +x: Maybe<&2, Nat>, +m: Mm.Buffers, +u: Mm.Buffers, +a: U32, y4: Sigma<&2, &2, U32, y => S.Control.is(m, 4, y)>, +f: Ac.Fits(two), +lm: Yes(U32.is_lt(most, 65536)), +gv: Gc.Alt({free == False{} : Bool}, Yes(Maybe.is_some(&2, Nat, x))), +st: S.Control.is(m, 0, 4), +v3: S.Control.is(m, 3, a), ab: Gc.Alt({a == 1 : U32}, {a == 2 : U32}),
  +ak: S.Words.both(2n, m, 0, 3n, u, 0, 3n), g1: Ds.Ground(m), +g: Ds.Ground(m), bo: Dp.Both(m), +five: S.Control.is(u, 5, 0), +bd: Ne.Bond(two, Ds.Base(), True{}, False{}, m, u), b1: Ne.Bond(two, Ds.Base(), True{}, False{}, m, u)) -> Answered(two, free, most, x, m, u):
  match y4 ab g1 bo b1:
    case Tuple{+y, +v4} Inl{+e} Tuple{+bm, Tuple{Tuple{+p, Tuple{+lp, +sp}}, Tuple{Tuple{+p2, +pn}, _}}} Tuple{+c, _} Tuple{_, Tuple{Tuple{Tuple{+lo, _}, +sz}, Tuple{_, +ow}}}:
      +v31 = {(%e : S.Control.is(m, 3, _); v3) : S.Control.is(m, 3, 1)}
      +ge = {Bu.grown.ge.lt(x, p, y, most, lp, lm) : K.P2(Yes(U32.is_le(p, Sv.Spirv.grown(x, p, y, most))), Yes(U32.is_lt(Sv.Spirv.grown(x, p, y, most), 65536)))}
      memory(two, free, most, x, m, u, y, p, p2, Sv.Spirv.grown(x, p, y, most), Bg.buffer.at(Mm.Buffers.at(u, 1), u, 1, U32.mul(p, 16384), {==}, Equal.trans(Mu(), W.Size(u, 1), W.Size(m, 1), Some{U32.mul(p, 16384)}, sz, sp)), {==},
        K.p2.fst(Yes(U32.is_le(p, Sv.Spirv.grown(x, p, y, most))), Yes(U32.is_lt(Sv.Spirv.grown(x, p, y, most), 65536)), ge), K.p2.snd(Yes(U32.is_le(p, Sv.Spirv.grown(x, p, y, most))), Yes(U32.is_lt(Sv.Spirv.grown(x, p, y, most), 65536)), ge), f, gv, st, v31, v4,
        Equal.trans(Mu(), Me.Read(u, 0, 3), Me.Read(m, 0, 3), Some{1}, three.same(m, u, ak), v31), Equal.trans(Mu(), Me.Read(u, 0, 4), Me.Read(m, 0, 4), Some{y}, four.same(m, u, ak), v4), ak, (lp, sp), pn, c, g, bm, Gp.big.top(two, u, Ne.own.top(two, Ds.Base(), True{}, False{}, u, ow)), five, sz, lo, bd)
    case Tuple{+y, +v4} Inr{+e} Tuple{+bm, Tuple{Tuple{+p1, +pn}, Tuple{Tuple{+p, Tuple{+lp, +sp}}, _}}} Tuple{_, +ct} Tuple{_, Tuple{Tuple{Tuple{_, Tuple{+wh, _}}, _}, Tuple{_, +ow}}}:
      +v32 = {(%e : S.Control.is(m, 3, _); v3) : S.Control.is(m, 3, 2)}
      +ge = {Bu.grown.ge.lt(x, p, y, most, lp, lm) : K.P2(Yes(U32.is_le(p, Sv.Spirv.grown(x, p, y, most))), Yes(U32.is_lt(Sv.Spirv.grown(x, p, y, most), 65536)))}
      arrays(two, free, most, x, m, u, y, p, p1, Sv.Spirv.grown(x, p, y, most), Bg.buffer.at(Mm.Buffers.at(u, 2), u, 2, U32.mul(p, 16384), {==}, Equal.trans(Mu(), W.Size(u, 2), W.Size(m, 2), Some{U32.mul(p, 16384)}, Ne.whole.size(m, u, 2, wh), sp)), {==},
        K.p2.fst(Yes(U32.is_le(p, Sv.Spirv.grown(x, p, y, most))), Yes(U32.is_lt(Sv.Spirv.grown(x, p, y, most), 65536)), ge), K.p2.snd(Yes(U32.is_le(p, Sv.Spirv.grown(x, p, y, most))), Yes(U32.is_lt(Sv.Spirv.grown(x, p, y, most), 65536)), ge), f, gv, st, v32, v4,
        Equal.trans(Mu(), Me.Read(u, 0, 3), Me.Read(m, 0, 3), Some{2}, three.same(m, u, ak), v32), Equal.trans(Mu(), Me.Read(u, 0, 4), Me.Read(m, 0, 4), Some{y}, four.same(m, u, ak), v4), ak, (lp, sp), pn, ct, g, bm, Gp.big.top(two, u, Ne.own.top(two, Ds.Base(), True{}, False{}, u, ow)), five, wh, bd)

def answer.at(+two: Nat, +free: Bool, +most: U32, +x: Maybe<&2, Nat>, +m: Mm.Buffers, +u: Mm.Buffers, +f: Ac.Fits(two), +lm: Yes(U32.is_lt(most, 65536)), +gv: Gc.Alt({free == False{} : Bool}, Yes(Maybe.is_some(&2, Nat, x))), +st: S.Control.is(m, 0, 4), q: Ds.Question(m), +five: S.Control.is(u, 5, 0), h: Ds.Inv(two, Ds.Base(), True{}, False{}, m, u)) -> Answered(two, free, most, x, m, u):
  (+a, (+v3, +ab)) = q
  ((+g, (+bo, _)), +bd) = h
  answer.y(two, free, most, x, m, u, a, four.in(m, Ds.ground.big(m, g)), f, lm, gv, st, v3, ab, asked.of(m, u, bond.asked(two, m, u, bd)), g, g, bo, five, bd, bd)

def four.of(+q: U32, +m: Mm.Buffers, +st: S.Control.is(m, 0, 4), +e: S.Control.is(m, 0, q), h: Ds.Grows(q, m)) -> Ds.Question(m):
  match h:
    case Inl{f}:
      K.ft(Ds.Question(m), (%K.some.inj(U32, q, 4, Equal.trans(Mu(), Some{q}, Me.Read(m, 0, 0), Some{4}, Equal.sym(Mu(), Me.Read(m, 0, 0), Some{q}, e), st)) : {U32.is_eq(_, 4) == False{} : Bool}; f))
    case Inr{x}:
      x

def question(+two: Nat, +m: Mm.Buffers, +u: Mm.Buffers, +st: S.Control.is(m, 0, 4), h: Ds.Inv(two, Ds.Base(), True{}, False{}, m, u)) -> Ds.Question(m):
  ((_, (_, (+q, (+e, x)))), _) = h
  four.of(q, m, st, e, x)

# LEMMA
def answer(+two: Nat, +free: Bool, +most: U32, +x: Maybe<&2, Nat>, +m: Mm.Buffers, +u: Mm.Buffers, +f: Ac.Fits(two), +lm: Yes(U32.is_lt(most, 65536)), +gv: Gc.Alt({free == False{} : Bool}, Yes(Maybe.is_some(&2, Nat, x))), +st: S.Control.is(m, 0, 4), +five: S.Control.is(u, 5, 0), +h: Ds.Inv(two, Ds.Base(), True{}, False{}, m, u)) -> Answered(two, free, most, x, m, u):
  answer.at(two, free, most, x, m, u, f, lm, gv, st, question(two, m, u, st, h), five, h)
