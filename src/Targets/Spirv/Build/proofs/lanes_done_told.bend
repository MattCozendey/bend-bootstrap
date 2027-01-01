import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32.bend as U3
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Link/proofs/boot.bend as Bt
import ../../Link/proofs/boot_line.bend as Bl
import ../../Link/proofs/frames.bend as Fm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/areas.bend as Ar
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_boots.bend as B
import ./lanes_scans.bend as Sc
import ./lanes_like_host.bend as Lh
import ./lanes_make_numbers.bend as Mn
import ./lanes_kept.bend as Kp
import ./lanes_ways.bend as Wy
import ./lanes_done_near.bend as Ne

# The two counts of pages on the way and in the real lane
# =======================================================
#
# When a buffer gets longer, or the start of a dispatch writes the true number

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

def same.nat(+x: U32, +p: U32, +e: {U32.to_nat(x) == U32.to_nat(p) : Nat}) -> {x == p : U32}:
  Equal.trans(U32, x, Gr.U(U32.to_nat(x)), p, Equal.sym(U32, Gr.U(U32.to_nat(x)), x, Ar.as.nat(x)), (%Equal.sym(Nat, U32.to_nat(x), U32.to_nat(p), e) : {Gr.U(_) == p : U32}; Ar.as.nat(p)))

# as many pages when the buffer has as many words
def one(+p: U32, +q: U32, +lp: Yes(U32.is_lt(p, 65536)), +lq: Yes(U32.is_lt(q, 65536)), +s: Mu(), +ep: {s == Some{U32.mul(p, 16384)} : Mu()}, +eq: {s == Some{U32.mul(q, 16384)} : Mu()}) -> {p == q : U32}:
  Sc.pages.one(p, q, Bl.pages.back(p, lp), Bl.pages.back(q, lq), K.some.inj(U32, U32.mul(p, 16384), U32.mul(q, 16384), Equal.trans(Mu(), Some{U32.mul(p, 16384)}, s, Some{U32.mul(q, 16384)}, Equal.sym(Mu(), s, Some{U32.mul(p, 16384)}, ep), eq)))

def half(+p: U32, +lp: Yes(U32.is_lt(p, 65536))) -> {U32.to_nat(U32.shrn(U32.mul(p, 16384), 1n)) == Mn.W(U32.to_nat(p)) : Nat}:
  (%U3.back(p) : {U32.to_nat(U32.shrn(U32.mul(_, 16384), 1n)) == Mn.W(U32.to_nat(p)) : Nat}; %Equal.sym(Nat, Mn.W(U32.to_nat(p)), Mn.T(13n, U32.to_nat(p)), Fm.mul.times2(13n, U32.to_nat(p))) : {U32.to_nat(U32.shrn(U32.mul(U32.from_nat(U32.to_nat(p)), 16384), 1n)) == _ : Nat}; Kp.pages(U32.to_nat(p), Bt.u32.lt_most.fits16(p, lp)))

# LEMMA
def told.of(+m: Mm.Buffers, +p: U32, +pm: N.Pages.are(m, 1, p), h: N.Counted(m)) -> Ne.Told(m):
  (+lp, +sz) = pm
  (+x, (+n, (+ex, (+en, le)))) = h
  +e = {K.some.inj(U32, n, U32.mul(p, 16384), Equal.trans(Mu(), Some{n}, W.Size(m, 1), Some{U32.mul(p, 16384)}, Equal.sym(Mu(), W.Size(m, 1), Some{n}, en), sz)) : {n == U32.mul(p, 16384) : U32}}
  (x, (p, (ex, (pm, Lh.le.of.nat(x, p, Mn.words.out(U32.to_nat(x), U32.to_nat(p), (%half(p, lp) : Gc.Le(Mn.W(U32.to_nat(x)), _); (%e : Gc.Le(Mn.W(U32.to_nat(x)), U32.to_nat(U32.shrn(_, 1n))); le))))))))

# The memory gets longer, from p pages to q
# -----------------------------------------
def less.more(+m: Mm.Buffers, +w: Mm.Buffers, +p: U32, +q: U32, +pm: N.Pages.are(m, 1, p), +pw: N.Pages.are(w, 1, q), +le: Yes(U32.is_le(p, q)), +e: {Me.Read(m, 0, 34) == Me.Read(w, 0, 34) : Mu()}, h: Ne.Less(m)) -> Ne.Less(w):
  (+lp, +sp) = pm
  (+x, (+o, (ex, ((+lo, +so), lt)))) = h
  +op = {one(o, p, lo, lp, W.Size(m, 1), so, sp) : {o == p : U32}}
  (x, (q, ((%e : {_ == Some{x} : Mu()}; ex), (pw, Q.lt.le.trans(x, p, q, (%op : Yes(U32.is_lt(x, _)); lt), le)))))

def told.more(+m: Mm.Buffers, +w: Mm.Buffers, +p: U32, +q: U32, +pm: N.Pages.are(m, 1, p), +pw: N.Pages.are(w, 1, q), +le: Yes(U32.is_le(p, q)), +e: {Me.Read(m, 0, 34) == Me.Read(w, 0, 34) : Mu()}, h: Ne.Told(m)) -> Ne.Told(w):
  (+lp, +sp) = pm
  (+x, (+o, (ex, ((+lo, +so), +l)))) = h
  +op = {one(o, p, lo, lp, W.Size(m, 1), so, sp) : {o == p : U32}}
  (x, (q, ((%e : {_ == Some{x} : Mu()}; ex), (pw, Lh.le.of.nat(x, q, K.le.trans(U32.to_nat(x), U32.to_nat(p), U32.to_nat(q), (%op : Gc.Le(U32.to_nat(x), U32.to_nat(_)); Q.le.nat(x, o, l)), Q.le.nat(p, q, le)))))))

# y is the true number, and x is no more
def all.more(b: Bool, +m: Mm.Buffers, +u: Mm.Buffers, +m2: Mm.Buffers, +u2: Mm.Buffers, +p: U32, +q: U32, +x: U32, +eb: {U32.is_lt(x, p) == b : Bool}, +l: Yes(U32.is_le(x, p)), +ex: S.Control.is(m, 34, x), +ep: S.Control.is(u, 34, p), +pu: N.Pages.are(u, 1, p), +pm2: N.Pages.are(m2, 1, q), +pu2: N.Pages.are(u2, 1, q), +le: Yes(U32.is_le(p, q)),
  +e: {Me.Read(m, 0, 34) == Me.Read(m2, 0, 34) : Mu()}, +g: {Me.Read(u, 0, 34) == Me.Read(u2, 0, 34) : Mu()}) -> Ne.Memory.said(m2, u2):
  match b:
    case True{}:
      Inr{Inr{((x, (q, ((%e : {_ == Some{x} : Mu()}; ex), (pm2, Q.lt.le.trans(x, p, q, eb, le))))), told.more(u, u2, p, q, pu, pu2, le, g, (p, (p, (ep, (pu, Lh.le.of.nat(p, p, K.le.refl(U32.to_nat(p)))))))))}}
    case False{}:
      +xp = {same.nat(x, p, Li.le.eq(U32.to_nat(x), U32.to_nat(p), Q.le.nat(x, p, l), Q.le.nat(p, x, Lh.big(x, p, eb)))) : {x == p : U32}}
      Inl{(%e : {_ == Me.Read(u2, 0, 34) : Mu()}; (%g : {Me.Read(m, 0, 34) == _ : Mu()}; Equal.trans(Mu(), Me.Read(m, 0, 34), Some{x}, Me.Read(u, 0, 34), ex, (%Equal.sym(U32, x, p, xp) : {Some{_} == Me.Read(u, 0, 34) : Mu()}; Equal.sym(Mu(), Me.Read(u, 0, 34), Some{p}, ep)))))}

# LEMMA
def more(+m: Mm.Buffers, +u: Mm.Buffers, +m2: Mm.Buffers, +u2: Mm.Buffers, +p: U32, +q: U32, +pm: N.Pages.are(m, 1, p), +pu: N.Pages.are(u, 1, p), +pm2: N.Pages.are(m2, 1, q), +pu2: N.Pages.are(u2, 1, q), +le: Yes(U32.is_le(p, q)), +e: {Me.Read(m, 0, 34) == Me.Read(m2, 0, 34) : Mu()}, +g: {Me.Read(u, 0, 34) == Me.Read(u2, 0, 34) : Mu()}, c: Ne.Told(m), h: Ne.Memory.said(m, u)) -> Ne.Memory.said(m2, u2):
  match c h:
    case _ Inl{x}:
      Inl{(%e : {_ == Me.Read(u2, 0, 34) : Mu()}; (%g : {Me.Read(m, 0, 34) == _ : Mu()}; x))}
    case Tuple{+x, Tuple{+o, Tuple{+ex, Tuple{Tuple{+lo, +so}, +l}}}} Inr{Inl{Tuple{+y, Tuple{+ey, +py}}}}:
      +lp = K.p2.fst(Yes(U32.is_lt(p, 65536)), {W.Size(m, 1) == Some{U32.mul(p, 16384)} : Mu()}, pm)
      +op = {one(o, p, lo, lp, W.Size(m, 1), so, K.p2.snd(Yes(U32.is_lt(p, 65536)), {W.Size(m, 1) == Some{U32.mul(p, 16384)} : Mu()}, pm)) : {o == p : U32}}
      +yp = {one(y, p, K.p2.fst(Yes(U32.is_lt(y, 65536)), {W.Size(u, 1) == Some{U32.mul(y, 16384)} : Mu()}, py), lp, W.Size(u, 1), K.p2.snd(Yes(U32.is_lt(y, 65536)), {W.Size(u, 1) == Some{U32.mul(y, 16384)} : Mu()}, py), K.p2.snd(Yes(U32.is_lt(p, 65536)), {W.Size(u, 1) == Some{U32.mul(p, 16384)} : Mu()}, pu)) : {y == p : U32}}
      all.more(U32.is_lt(x, p), m, u, m2, u2, p, q, x, {==}, (%op : Yes(U32.is_le(x, _)); l), ex, (%yp : S.Control.is(u, 34, _); ey), pu, pm2, pu2, le, e, g)
    case _ Inr{Inr{Tuple{l, t}}}:
      Inr{Inr{(less.more(m, m2, p, q, pm, pm2, le, e, l), told.more(u, u2, p, q, pu, pu2, le, g, t))}}

# The arrays
# ----------
# LEMMA: when the count is the true one on the way, it is the same in the real lane
def eight(+m: Mm.Buffers, +u: Mm.Buffers, t: Wy.Count.true(m, 38, 2), +s: B.Same.size(m, u, 2), h: B.Pages.near(m, u, 38, 2)) -> {Me.Read(m, 0, 38) == Me.Read(u, 0, 38) : Mu()}:
  match t h:
    case _ Inl{e}:
      e
    case Tuple{+x, Tuple{+ex, Tuple{+lx, +sx}}} Inr{Tuple{+y, Tuple{+ey, Tuple{+ly, +sy}}}}:
      +xy = {one(x, y, lx, ly, W.Size(m, 2), sx, Equal.trans(Mu(), W.Size(m, 2), W.Size(u, 2), Some{U32.mul(y, 16384)}, Equal.sym(Mu(), W.Size(u, 2), W.Size(m, 2), s), sy)) : {x == y : U32}}
      Equal.trans(Mu(), Me.Read(m, 0, 38), Some{x}, Me.Read(u, 0, 38), ex, (%Equal.sym(U32, x, y, xy) : {Some{_} == Me.Read(u, 0, 38) : Mu()}; Equal.sym(Mu(), Me.Read(u, 0, 38), Some{y}, ey)))
