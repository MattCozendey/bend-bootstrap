# The act of the host for a question
# ==================================
#
# What the first lane asked (N.Question.now of ./lanes_now.bend) says what the host does, and how the state between two dispatches goes on: nothing, pages for the program, or pages for the lanes (Q.Facts of ./lanes_grow.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/numop.bend as Ql
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Link/proofs/boot.bend as Bo
import ../../Link/proofs/boot_line.bend as Bl
import ../../Model/shared/memory.bend as Mm
import ../../Model/impl.bend as Sv
import ../../Model/proofs/up.bend as Up
import ../../Model/proofs/pages.bend as Pg
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/writes.bend as W
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_host.bend as H
import ./lanes_boots_host.bend as Bh
import ./lanes_solo_grown.bend as Sg
import ./lanes_grow.bend as Q
import ./lanes_grow_started.bend as St
import ./lanes_grow_bond.bend as Gb
import ./lanes_done_grow.bend as Dg
import ./lanes_like_host.bend as Lh
import ./lanes_boots.bend as Br
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/host/low.bend as Lo

def Mu() -> Data:
  Maybe<&2, U32>

def Ms() -> Data:
  Maybe<&2, Mm.Buffers>

def Mb() -> Data:
  Maybe<&2, Mm.Buffer>

# The pages
# ---------

# the buffer b has p pages, and the host gives k for n more of them
def Gives(+v: Mm.Buffers, +b: U32, +n: U32, +x: Maybe<&2, Nat>, +most: U32, +p: U32, +k: U32) -> Data:
  Gc.And(Gc.And({Sv.Spirv.grow(v, b, n, x, most) == Some{H.Done(v, H.Act.more{b, k})} : Ms()}, H.Fine(v, H.Act.more{b, k})), Gc.And(Gc.And(N.Pages.are(v, b, p), S.Yes(U32.is_lt(k, 65536))), Gc.And(Gc.And(S.Yes(U32.is_le(p, k)), S.Yes(U32.is_le(k, most))), Sg.Enough(p, n, k))))

def gives.of(+v: Mm.Buffers, +b: U32, +n: U32, +x: Maybe<&2, Nat>, +most: U32, +p: U32, +pb: H.Place(b), +pa: N.Pages.are(v, b, p), +hm: S.Yes(U32.is_lt(most, 65536)), +le: S.Yes(U32.is_le(p, most)), z: H.Sized(v, b, U32.mul(p, 16384))) -> Gives(v, b, n, x, most, p, Sv.Spirv.grown(x, p, n, most)):
  (+d, (+e, +s)) = z
  +lp = {K.p2.fst(S.Yes(U32.is_lt(p, 65536)), {W.Size(v, b) == Some{U32.mul(p, 16384)} : Mu()}, pa) : S.Yes(U32.is_lt(p, 65536))}
  +es = {K.p2.snd(S.Yes(U32.is_lt(p, 65536)), {W.Size(v, b) == Some{U32.mul(p, 16384)} : Mu()}, pa) : {W.Size(v, b) == Some{U32.mul(p, 16384)} : Mu()}}
  +u = {U32.mul(p, 16384) : U32}
  +k = {Sv.Spirv.grown(x, p, n, most) : U32}
  +old = {Bl.pages.back(p, lp) : {U32.div(u, 16384) == p : U32}}
  +g = {(%old : K.P2({Nat.is_le(U32.to_nat(u), U32.to_nat(U32.mul(Sv.Spirv.grown(x, _, n, most), 16384))) == True{} : Bool}, Up.Paged(U32.mul(Sv.Spirv.grown(x, _, n, most), 16384))); Pg.grown(x, u, n, most, Pg.paged(p, lp), hm)) : K.P2({Nat.is_le(U32.to_nat(u), U32.to_nat(U32.mul(k, 16384))) == True{} : Bool}, Up.Paged(U32.mul(k, 16384)))}
  ((Equal.trans(Ms(), Sv.Spirv.grow(v, b, n, x, most), H.Given(v, b, n, x, most, Mm.Buffers.at(v, b)), Some{H.Done(v, H.Act.more{b, k})}, H.acts.pick(v, b, pb, H.Given(v, b, n, x, most, Mm.Buffers.at(v, b))),
      (%Equal.sym(Mb(), Mm.Buffers.at(v, b), Some{d}, e) : {H.Given(v, b, n, x, most, _) == Some{Sv.Spirv.with_control(H.Grow.of(v, b, k, _), 4, k)} : Ms()};
        H.given(v, b, n, x, most, d, k, Equal.cong(U32, U32, q => Sv.Spirv.grown(x, q, n, most), Sv.Spirv.pages(d), p, Equal.trans(U32, Sv.Spirv.pages(d), U32.div(u, 16384), p, Equal.cong(U32, U32, q => U32.div(q, 16384), Mm.Buffer.size(d), u, s), old))))),
    (pb, (K.p2.snd({Nat.is_le(U32.to_nat(u), U32.to_nat(U32.mul(k, 16384))) == True{} : Bool}, Up.Paged(U32.mul(k, 16384)), g), (u, (es, K.p2.fst({Nat.is_le(U32.to_nat(u), U32.to_nat(U32.mul(k, 16384))) == True{} : Bool}, Up.Paged(U32.mul(k, 16384)), g)))))),
    ((pa, Ql.le.lt.trans(k, most, 65536, Bo.grown.le.most(x, p, n, most, le), hm)), ((Bo.grown.ge.old(x, p, n, most, le), Bo.grown.le.most(x, p, n, most, le)), Sg.grown(x, p, n, most))))

# FACT
def gives(+v: Mm.Buffers, +b: U32, +n: U32, +x: Maybe<&2, Nat>, +most: U32, +p: U32, +pb: H.Place(b), +pa: N.Pages.are(v, b, p), +hm: S.Yes(U32.is_lt(most, 65536)), +le: S.Yes(U32.is_le(p, most))) -> Hp.Ex(U32, k => Gives(v, b, n, x, most, p, k)):
  (Sv.Spirv.grown(x, p, n, most), gives.of(v, b, n, x, most, p, pb, pa, hm, le, H.sized(v, b, U32.mul(p, 16384), K.p2.snd(S.Yes(U32.is_lt(p, 65536)), {W.Size(v, b) == Some{U32.mul(p, 16384)} : Mu()}, pa))))

# THE ANSWER
# ----------

# the host does x for the question in v, the next dispatch has 1 + t turns, and y is how the state goes on
def Told(+two: Nat, +v: Mm.Buffers, +x: H.Act, +t: Nat, +y: Q.Reply) -> Data:
  Gc.And(Gc.And(H.Fine(v, x), Q.Facts(y, x, two, v)), Gc.And(H.Acted(v, x), {N.Started(two, H.To(v, x, t)) == Q.Say(x, H.To(v, x, t)) : Mm.Buffers}))

# the act, from what the lane left
def Served(+two: Nat, +v: Mm.Buffers, +x: Maybe<&2, Nat>, +most: U32, +t: Nat) -> Data:
  Hp.Ex(H.Act, z => Hp.Ex(Q.Reply, y => Gc.And(Told(two, v, z, t, y), Gc.Alt(Gc.And(S.Control.is(v, 0, 0), {z == H.Act.idle{} : H.Act}), Gc.And(S.Control.is(v, 0, 4), Hp.Ex(U32, b => Hp.Ex(U32, n => Hp.Ex(U32, k => Gc.And(Gc.And(Gc.And(S.Control.is(v, 3, b), S.Control.is(v, 4, n)), Gc.And({z == H.Act.more{b, k} : H.Act}, Gc.And(S.Yes(U32.is_lt(k, 65536)), S.Yes(U32.is_le(k, most))))), {Sv.Spirv.grow(v, b, n, x, most) == Some{H.Done(v, z)} : Ms()})))))))))

def calm(+two: Nat, +v: Mm.Buffers, +x: Maybe<&2, Nat>, +most: U32, +t: Nat, +c: U32, +a: U32, +p: U32, +m: U32, +fs: S.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), +h0: S.Control.is(v, 0, 0), +h3: S.Control.is(v, 3, c), +w: St.Words(v, two, a, p, m), q: St.Calm(a, p, m)) -> Served(two, v, x, most, t):
  (H.Act.idle{}, (Q.Reply.stay{}, (((Unit{}, h0), ((0, (c, (h0, (h3, {==})))), St.calm(v, t, two, a, p, m, fs, H.has(v, 0, 0, h0), w, q))), Inl{(h0, {==})})))

# the program asked for n pages of the buffer a
def said(+two: Nat, +v: Mm.Buffers, +x: Maybe<&2, Nat>, +most: U32, +t: Nat, +a: U32, +p: U32, +m: U32, +n: U32, +o: U32, +k: U32, +pa: H.Place(a), +fs: S.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), +bg: Lo.Big(v), +h0: S.Control.is(v, 0, 4), +h3: S.Control.is(v, 3, a), +h4: S.Control.is(v, 4, n), +h5: S.Control.is(v, 5, 0), +w: St.Words(v, two, a, p, m), g: Gives(v, a, n, x, most, o, k)) -> Served(two, v, x, most, t):
  ((+ge, +f), ((+are, +lk), ((_, +lm), en))) = g
  +z = {H.Act.more{a, k} : H.Act}
  (z, (Q.Reply.said{}, (((f, (h0, (h3, (h5, (K.p2.fst(S.Link.is(v, two, G.At.asks(), a), Gc.And(S.Link.is(v, two, G.At.short(), p), S.Link.is(v, two, G.At.mode(), m)), w), (lk, (n, (o, (h4, (are, en)))))))))), ((4, (a, (h0, (h3, ({==}, {==}))))), St.more(v, a, k, t, two, a, p, m, fs, pa, f, H.has(v, 0, 4, h0), H.has(v, 4, n, h4), bg, w, St.owe.said(a, p, m, pa)))), Inr{(h0, (a, (n, (k, (((h3, h4), ({==}, (lk, lm))), ge)))))})))

def wish(+two: Nat, +v: Mm.Buffers, +a: U32, +p: U32, +m: U32, w: St.Words(v, two, a, p, m), q: St.Own(a, p, m)) -> Q.Wish(two, v):
  match w q:
    case Tuple{_, Tuple{_, hm}} Tuple{_, Inl{Tuple{+e, _}}}:
      Inl{(%e : S.Link.is(v, two, G.At.mode(), _); hm)}
    case Tuple{_, Tuple{hp, _}} Tuple{_, Inr{Tuple{_, +e}}}:
      Inr{(%e : S.Link.is(v, two, G.At.short(), _); hp)}

def zero(+two: Nat, +v: Mm.Buffers, +a: U32, +p: U32, +m: U32, w: St.Words(v, two, a, p, m), q: St.Own(a, p, m)) -> S.Link.is(v, two, G.At.asks(), 0):
  (ha, _) = w
  (+e, _) = q
  (%e : S.Link.is(v, two, G.At.asks(), _); ha)

# what the lanes asked for themselves: more is there, or as much as before
def Mine(+v: Mm.Buffers, +two: Nat, +k: U32) -> Data:
  Hp.Ex(Q.Reply, y => Q.Facts(y, H.Act.more{1, k}, two, v))

def mine(b: Bool, +v: Mm.Buffers, +two: Nat, +o: U32, +k: U32, +eb: {U32.is_lt(o, k) == b : Bool}, +le: S.Yes(U32.is_le(o, k)), +are: N.Pages.are(v, 1, o), +lk: S.Yes(U32.is_lt(k, 65536)), +h0: S.Control.is(v, 0, 4), +h3: S.Control.is(v, 3, 1), +h5: S.Control.is(v, 5, 0), +ha: S.Link.is(v, two, G.At.asks(), 0), +hw: Q.Wish(two, v), +ct: S.Control.is(v, 34, o)) -> Mine(v, two, k):
  match b:
    case True{}:
      (Q.Reply.more{}, ({==}, (h0, (h3, (h5, (ha, (lk, (hw, (o, (are, eb))))))))))
    case False{}:
      +e = {Dg.le.both(o, k, le, Lh.big(o, k, eb)) : {o == k : U32}}
      (Q.Reply.stay{}, ({==}, (h0, (ha, ((%e : {W.Size(v, 1) == Some{U32.mul(_, 16384)} : Mu()}; K.p2.snd(S.Yes(U32.is_lt(o, 65536)), {W.Size(v, 1) == Some{U32.mul(o, 16384)} : Mu()}, are)), (%e : S.Control.is(v, 34, _); ct))))))

def own.of(+two: Nat, +v: Mm.Buffers, +x: Maybe<&2, Nat>, +most: U32, +t: Nat, +a: U32, +p: U32, +m: U32, +n: U32, +k: U32, +fs: S.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), +bg: Lo.Big(v), +h0: S.Control.is(v, 0, 4), +h3: S.Control.is(v, 3, 1), +h4: S.Control.is(v, 4, n), +w: St.Words(v, two, a, p, m), +q: St.Own(a, p, m), +f: H.Fine(v, H.Act.more{1, k}), +ge: {Sv.Spirv.grow(v, 1, n, x, most) == Some{H.Done(v, H.Act.more{1, k})} : Ms()}, +lk: S.Yes(U32.is_lt(k, 65536)), +lm: S.Yes(U32.is_le(k, most)), y0: Mine(v, two, k)) -> Served(two, v, x, most, t):
  (+y, fa) = y0
  (H.Act.more{1, k}, (y, (((f, fa), ((4, (1, (h0, (h3, ({==}, {==}))))), St.more(v, 1, k, t, two, a, p, m, fs, Inl{{==}}, f, H.has(v, 0, 4, h0), H.has(v, 4, n, h4), bg, w, St.owe.own(a, p, m, q)))), Inr{(h0, (1, (n, (k, (((h3, h4), ({==}, (lk, lm))), ge)))))})))

def own(+two: Nat, +v: Mm.Buffers, +x: Maybe<&2, Nat>, +most: U32, +t: Nat, +a: U32, +p: U32, +m: U32, +n: U32, +o: U32, +k: U32, +fs: S.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), +bg: Lo.Big(v), +h0: S.Control.is(v, 0, 4), +h3: S.Control.is(v, 3, 1), +h4: S.Control.is(v, 4, n), +h5: S.Control.is(v, 5, 0), +w: St.Words(v, two, a, p, m), +q: St.Own(a, p, m), +ct: S.Control.is(v, 34, o), g: Gives(v, 1, n, x, most, o, k)) -> Served(two, v, x, most, t):
  ((+ge, +f), ((+are, +lk), ((+le, +lm), _))) = g
  own.of(two, v, x, most, t, a, p, m, n, k, fs, bg, h0, h3, h4, w, q, f, ge, lk, lm, mine(U32.is_lt(o, k), v, two, o, k, {==}, le, are, lk, h0, h3, h5, zero(two, v, a, p, m, w, q), wish(two, v, a, p, m, w, q), ct))

# The pages of both buffers
# -------------------------

def Held(+v: Mm.Buffers, +b: U32, +most: U32) -> Data:
  Hp.Ex(U32, p => Gc.And(N.Pages.are(v, b, p), S.Yes(U32.is_le(p, most))))

def held.of(+v: Mm.Buffers, +b: U32, +most: U32, +n: U32, +z: {W.Size(v, b) == Some{n} : Mu()}, +l: Gc.Le(U32.to_nat(U32.div(n, 16384)), U32.to_nat(most)), h: Hp.Ex(U32, p => N.Pages.are(v, b, p))) -> Held(v, b, most):
  (+p, (+lp, +sp)) = h
  +e = {K.some.inj(U32, n, U32.mul(p, 16384), Equal.trans(Mu(), Some{n}, W.Size(v, b), Some{U32.mul(p, 16384)}, Equal.sym(Mu(), W.Size(v, b), Some{n}, z), sp)) : {n == U32.mul(p, 16384) : U32}}
  (p, ((lp, sp), Lh.le.of.nat(p, most, (%Bl.pages.back(p, lp) : Gc.Le(U32.to_nat(_), U32.to_nat(most)); %e : Gc.Le(U32.to_nat(U32.div(_, 16384)), U32.to_nat(most)); l))))

def held(+v: Mm.Buffers, +most: U32, h1: H.Whole(v, 1), h2: H.Whole(v, 2), h: Br.Pages.most(v, most)) -> Gc.And(Held(v, 1, most), Held(v, 2, most)):
  (+n, (+m, ((+z1, +z2), (l1, l2)))) = h
  (held.of(v, 1, most, n, z1, l1, Gb.whole.pages(v, 1, h1)), held.of(v, 2, most, m, z2, l2, Gb.whole.pages(v, 2, h2)))

def held.at(+v: Mm.Buffers, +most: U32, a: U32, pa: H.Place(a), h: Gc.And(Held(v, 1, most), Held(v, 2, most))) -> Held(v, a, most):
  match pa h:
    case Inl{+e} Tuple{h1, _}:
      %Equal.sym(U32, a, 1, e) : Held(v, _, most)
      h1
    case Inr{+e} Tuple{_, h2}:
      %Equal.sym(U32, a, 2, e) : Held(v, _, most)
      h2

# the count is that of the memory
def counted(+v: Mm.Buffers, +o: U32, h: N.Pages.exact(v), +are: N.Pages.are(v, 1, o)) -> S.Control.is(v, 34, o):
  (+p, (a, (+c, +b))) = h
  (+lo, +so) = are
  (%Dg.same.page(p, o, c, lo, K.some.inj(U32, U32.mul(p, 16384), U32.mul(o, 16384), Equal.trans(Mu(), Some{U32.mul(p, 16384)}, W.Size(v, 1), Some{U32.mul(o, 16384)}, Equal.sym(Mu(), W.Size(v, 1), Some{U32.mul(p, 16384)}, b), so))) : S.Control.is(v, 34, _); a)

# the lanes ask for themselves, so the count is exact
def exact(+v: Mm.Buffers, +a: U32, +p: U32, +m: U32, q: St.Own(a, p, m), h: N.Question.pages(v, 2, p, m)) -> N.Pages.exact(v):
  match q h:
    case _ Inr{x}:
      x
    case Tuple{_, Inl{Tuple{+e, _}}} Inl{Tuple{_, +n}}:
      K.ft(N.Pages.exact(v), (%e : H.No(U32.is_eq(_, G.Mode.asked())); n))
    case Tuple{_, Inr{Tuple{_, +e}}} Inl{Tuple{+n, _}}:
      K.ft(N.Pages.exact(v), (%e : H.No(U32.is_eq(_, 2)); n))

# THE QUESTION
# ------------

def five(+v: Mm.Buffers, h: Gc.Alt({4 == 0 : U32}, S.Control.is(v, 5, 0))) -> S.Control.is(v, 5, 0):
  match h:
    case Inl{e}:
      K.ff(S.Control.is(v, 5, 0), Equal.cong(U32, Bool, z => U32.is_eq(z, 0), 4, 0, e))
    case Inr{g}:
      g

def said.of(+two: Nat, +v: Mm.Buffers, +x: Maybe<&2, Nat>, +most: U32, +t: Nat, +a: U32, +p: U32, +m: U32, +n: U32, +pa: H.Place(a), +fs: S.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), +bg: Lo.Big(v), +h0: S.Control.is(v, 0, 4), +h3: S.Control.is(v, 3, a), +h4: S.Control.is(v, 4, n), +h5: S.Control.is(v, 5, 0), +w: St.Words(v, two, a, p, m), +o: U32, g: Hp.Ex(U32, k => Gives(v, a, n, x, most, o, k))) -> Served(two, v, x, most, t):
  (+k, z) = g
  said(two, v, x, most, t, a, p, m, n, o, k, pa, fs, bg, h0, h3, h4, h5, w, z)

def said.held(+two: Nat, +v: Mm.Buffers, +x: Maybe<&2, Nat>, +most: U32, +t: Nat, +a: U32, +p: U32, +m: U32, +n: U32, +pa: H.Place(a), +fs: S.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), +bg: Lo.Big(v), +h0: S.Control.is(v, 0, 4), +h3: S.Control.is(v, 3, a), +h4: S.Control.is(v, 4, n), +h5: S.Control.is(v, 5, 0), +w: St.Words(v, two, a, p, m), +hm: S.Yes(U32.is_lt(most, 65536)), g: Held(v, a, most)) -> Served(two, v, x, most, t):
  (+o, (+are, +le)) = g
  said.of(two, v, x, most, t, a, p, m, n, pa, fs, bg, h0, h3, h4, h5, w, o, gives(v, a, n, x, most, o, pa, are, hm, le))

def mine.of(+two: Nat, +v: Mm.Buffers, +x: Maybe<&2, Nat>, +most: U32, +t: Nat, +a: U32, +p: U32, +m: U32, +n: U32, +fs: S.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), +bg: Lo.Big(v), +h0: S.Control.is(v, 0, 4), +h3: S.Control.is(v, 3, 1), +h4: S.Control.is(v, 4, n), +h5: S.Control.is(v, 5, 0), +w: St.Words(v, two, a, p, m), +q: St.Own(a, p, m), +o: U32, +ct: S.Control.is(v, 34, o), g: Hp.Ex(U32, k => Gives(v, 1, n, x, most, o, k))) -> Served(two, v, x, most, t):
  (+k, z) = g
  own(two, v, x, most, t, a, p, m, n, o, k, fs, bg, h0, h3, h4, h5, w, q, ct, z)

def mine.held(+two: Nat, +v: Mm.Buffers, +x: Maybe<&2, Nat>, +most: U32, +t: Nat, +a: U32, +p: U32, +m: U32, +n: U32, +fs: S.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), +bg: Lo.Big(v), +h0: S.Control.is(v, 0, 4), +h3: S.Control.is(v, 3, 1), +h4: S.Control.is(v, 4, n), +h5: S.Control.is(v, 5, 0), +w: St.Words(v, two, a, p, m), +q: St.Own(a, p, m), +hm: S.Yes(U32.is_lt(most, 65536)), c: N.Pages.exact(v), g: Held(v, 1, most)) -> Served(two, v, x, most, t):
  (+o, (+are, +le)) = g
  mine.of(two, v, x, most, t, a, p, m, n, fs, bg, h0, h3, h4, h5, w, q, o, counted(v, o, c, are), gives(v, 1, n, x, most, o, Inl{{==}}, are, hm, le))

# what the host knows of the buffers
def Known(+two: Nat, +v: Mm.Buffers, +most: U32) -> Data:
  Gc.And(Gc.And(S.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), Lo.Big(v)), Gc.And(Gc.And(H.Whole(v, 1), H.Whole(v, 2)), Gc.And(Br.Pages.most(v, most), Gc.And(N.Counted(v), S.Yes(U32.is_lt(most, 65536))))))

def asked(+two: Nat, +v: Mm.Buffers, +x: Maybe<&2, Nat>, +most: U32, +t: Nat, +n: U32, +h4: S.Control.is(v, 4, n), kn: Known(two, v, most), +s: U32, +c: U32, +a: U32, +p: U32, +m: U32, +h0: S.Control.is(v, 0, s), +h3: S.Control.is(v, 3, c), +w: St.Words(v, two, a, p, m), h5: Gc.Alt({s == 0 : U32}, S.Control.is(v, 5, 0)), q: H.Cases(s, c, a, p, m), pg: N.Question.pages(v, 2, p, m), +z: Gc.Alt({s == 0 : U32}, {s == 4 : U32})) -> Served(two, v, x, most, t):
  match kn q pg z:
    case Tuple{Tuple{fs, _}, _} Inl{Tuple{_, qc}} _ Inl{+e}:
      calm(two, v, x, most, t, c, a, p, m, fs, (%e : S.Control.is(v, 0, _); h0), h3, w, qc)
    case _ Inl{Tuple{no, _}} _ Inr{+e}:
      K.ft(Served(two, v, x, most, t), (%e : {U32.is_eq(_, 4) == False{} : Bool}; no))
    case Tuple{Tuple{fs, bg}, Tuple{Tuple{w1, w2}, Tuple{pm, Tuple{_, hm}}}} Inr{Inl{Tuple{+e, Tuple{+ec, +qo}}}} pg _:
      mine.held(two, v, x, most, t, a, p, m, n, fs, bg, (%e : S.Control.is(v, 0, _); h0), (%ec : S.Control.is(v, 3, _); h3), h4, five(v, (%e : Gc.Alt({_ == 0 : U32}, S.Control.is(v, 5, 0)); h5)), w, qo, hm, exact(v, a, p, m, qo, pg), K.p2.fst(Held(v, 1, most), Held(v, 2, most), held(v, most, w1, w2, pm)))
    case Tuple{Tuple{fs, bg}, Tuple{Tuple{w1, w2}, Tuple{pm, Tuple{_, hm}}}} Inr{Inr{Tuple{+e, Tuple{Tuple{+ec, +pa}, _}}}} _ _:
      said.held(two, v, x, most, t, a, p, m, n, pa, fs, bg, (%e : S.Control.is(v, 0, _); h0), (%ec : S.Control.is(v, 3, _); h3), h4, five(v, (%e : Gc.Alt({_ == 0 : U32}, S.Control.is(v, 5, 0)); h5)), w, hm, held.at(v, most, a, pa, held(v, most, w1, w2, pm)))

def status(+v: Mm.Buffers, +s: U32, +q: U32, a: S.Control.is(v, 0, s), b: S.Control.is(v, 0, q), h: Gc.Alt({q == 0 : U32}, {q == 4 : U32})) -> Gc.Alt({s == 0 : U32}, {s == 4 : U32}):
  %H.one(v, 0, q, s, b, a) : Gc.Alt({_ == 0 : U32}, {_ == 4 : U32})
  h

# LEMMA: what the host does for the question
def served(+two: Nat, +v: Mm.Buffers, +x: Maybe<&2, Nat>, +most: U32, +t: Nat, +n: U32, +q: U32, +h4: S.Control.is(v, 4, n), +hq: S.Control.is(v, 0, q), +z: Gc.Alt({q == 0 : U32}, {q == 4 : U32}), kn: Known(two, v, most), h: N.Question.now(v, two)) -> Served(two, v, x, most, t):
  (+s, (+c, (+a, (+p, (+m, ((+h0, (+h3, +w)), (qu, (h5, (_, pg))))))))) = h
  asked(two, v, x, most, t, n, h4, kn, s, c, a, p, m, h0, h3, w, h5, qu, pg, status(v, s, q, h0, hq, z))

# The pages after the act
# -----------------------

def Under(+v: Mm.Buffers, +b: U32, +most: U32) -> Data:
  Hp.Ex(U32, n => Gc.And({W.Size(v, b) == Some{n} : Mu()}, Gc.Le(U32.to_nat(U32.div(n, 16384)), U32.to_nat(most))))

def under.same(+v: Mm.Buffers, +w: Mm.Buffers, +b: U32, +most: U32, +e: {Mm.Buffers.at(w, b) == Mm.Buffers.at(v, b) : Mb()}, h: Under(v, b, most)) -> Under(w, b, most):
  (+n, (+s, l)) = h
  (n, (Equal.trans(Mu(), W.Size(w, b), W.Size(v, b), Some{n}, Equal.cong(Mb(), Mu(), m => Maybe.map(&2, Mm.Buffer, U32, d => Mm.Buffer.size(d), m), Mm.Buffers.at(w, b), Mm.Buffers.at(v, b), e), s), l))

def under.long(+v: Mm.Buffers, +t: Nat, +b: U32, +k: U32, +n: U32, +most: U32, +h0: H.No(U32.is_eq(b, 0)), +lk: S.Yes(U32.is_lt(k, 65536)), +lm: S.Yes(U32.is_le(k, most)), z: H.Sized(v, b, n)) -> Under(H.To(v, H.Act.more{b, k}, t), b, most):
  (+d, (+e, _)) = z
  +w = {H.To(v, H.Act.more{b, k}, t) : Mm.Buffers}
  (U32.mul(k, 16384), ((%H.long.size(d, k) : {W.Size(w, b) == Some{_} : Mu()}; H.size.of(w, b, H.Long(k, d),
      Equal.trans(Mb(), Mm.Buffers.at(w, b), Mm.Buffers.at(H.Done(v, H.Act.more{b, k}), b), Some{H.Long(k, d)}, H.to.at(v, H.Act.more{b, k}, t, b, h0),
        Equal.trans(Mb(), Mm.Buffers.at(H.Done(v, H.Act.more{b, k}), b), Mm.Buffers.at(H.Grown(v, b, k), b), Some{H.Long(k, d)}, H.put.at(H.Grown(v, b, k), 4, k, b, h0), H.grown.same(v, b, k, d, e))))),
    (%Equal.sym(U32, U32.div(U32.mul(k, 16384), 16384), k, Bl.pages.back(k, lk)) : Gc.Le(U32.to_nat(_), U32.to_nat(most)); Ql.le.nat(k, most, lm))))

def under.more(q: Bool, +v: Mm.Buffers, +t: Nat, +a: U32, +k: U32, +b: U32, +most: U32, +pb: H.Place(b), +e: {U32.is_eq(b, a) == q : Bool}, +lk: S.Yes(U32.is_lt(k, 65536)), +lm: S.Yes(U32.is_le(k, most)), f: H.Fine(v, H.Act.more{a, k}), h: Under(v, b, most)) -> Under(H.To(v, H.Act.more{a, k}, t), b, most):
  match q f:
    case True{} Tuple{+pa, Tuple{_, Tuple{+n, Tuple{+s, _}}}}:
      %Equal.sym(U32, b, a, Ql.eq.of(b, a, e)) : Under(H.To(v, H.Act.more{a, k}, t), _, most)
      under.long(v, t, a, k, n, most, H.place.back(a, pa), lk, lm, H.sized(v, a, n, s))
    case False{} _:
      under.same(v, H.To(v, H.Act.more{a, k}, t), b, most,
        Equal.trans(Mb(), Mm.Buffers.at(H.To(v, H.Act.more{a, k}, t), b), Mm.Buffers.at(H.Done(v, H.Act.more{a, k}), b), Mm.Buffers.at(v, b), H.to.at(v, H.Act.more{a, k}, t, b, H.place.back(b, pb)),
          Equal.trans(Mb(), Mm.Buffers.at(H.Done(v, H.Act.more{a, k}), b), Mm.Buffers.at(H.Grown(v, a, k), b), Mm.Buffers.at(v, b), H.put.at(H.Grown(v, a, k), 4, k, b, H.place.back(b, pb)), H.grown.other(v, a, k, b, e))), h)

def both(+v: Mm.Buffers, +most: U32, h: Br.Pages.most(v, most)) -> Gc.And(Under(v, 1, most), Under(v, 2, most)):
  (+n, (+m, ((z1, z2), (l1, l2)))) = h
  ((n, (z1, l1)), (m, (z2, l2)))

def join(+v: Mm.Buffers, +most: U32, h1: Under(v, 1, most), h2: Under(v, 2, most)) -> Br.Pages.most(v, most):
  (+n, (z1, l1)) = h1
  (+m, (z2, l2)) = h2
  (n, (m, ((z1, z2), (l1, l2))))

# LEMMA: no buffer gets more pages than the driver has
def most.more(+v: Mm.Buffers, +t: Nat, +a: U32, +k: U32, +most: U32, +lk: S.Yes(U32.is_lt(k, 65536)), +lm: S.Yes(U32.is_le(k, most)), +f: H.Fine(v, H.Act.more{a, k}), h: Br.Pages.most(v, most)) -> Br.Pages.most(H.To(v, H.Act.more{a, k}, t), most):
  +g = {both(v, most, h) : Gc.And(Under(v, 1, most), Under(v, 2, most))}
  join(H.To(v, H.Act.more{a, k}, t), most, under.more(U32.is_eq(1, a), v, t, a, k, 1, most, Inl{{==}}, {==}, lk, lm, f, K.p2.fst(Under(v, 1, most), Under(v, 2, most), g)), under.more(U32.is_eq(2, a), v, t, a, k, 2, most, Inr{{==}}, {==}, lk, lm, f, K.p2.snd(Under(v, 1, most), Under(v, 2, most), g)))

def most.idle(+v: Mm.Buffers, +t: Nat, +most: U32, h: Br.Pages.most(v, most)) -> Br.Pages.most(H.To(v, H.Act.idle{}, t), most):
  +g = {both(v, most, h) : Gc.And(Under(v, 1, most), Under(v, 2, most))}
  +w = {H.To(v, H.Act.idle{}, t) : Mm.Buffers}
  join(w, most, under.same(v, w, 1, most, H.to.at(v, H.Act.idle{}, t, 1, {==}), K.p2.fst(Under(v, 1, most), Under(v, 2, most), g)), under.same(v, w, 2, most, H.to.at(v, H.Act.idle{}, t, 2, {==}), K.p2.snd(Under(v, 1, most), Under(v, 2, most), g)))
