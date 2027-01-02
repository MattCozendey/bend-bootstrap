# SPIR-V Build: the frames of a plain-code program fit in the pages granted by Spirv.need
# =======================================================================================
#
# A corollary of the bound on the locals of each function (plain_code.bend, source.len.top).

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/sums.bend as U
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Book/impl.bend as Bk
import ../../../../Program/impl.bend as Pg
import ../../../../Shared/proofs/lin.bend as Li
import ../../../Native/impl.bend as Nt
import ../../../Select/impl.bend as Sl
import ../../../Select/proofs/spec.bend as Ss
import ../../../Select/proofs/source.bend as Se
import ../../../Runtime/impl.bend as Rt
import ../../../Runtime/program.bend as Rup
import ../../../Runtime/proofs/gc_num.bend as Gn
import ../../../Build/impl.bend as Bd
import ../../../Build/program.bend as Bup
import ../../../proofs/big.bend as Bg
import ../../../proofs/memory.bend as Me
import ../../Link/impl.bend as Lk
import ../../Link/spec.bend as Ls
import ../program.bend as Spb
import ../../Code/impl.bend as Cd
import ./status.bend as St
import ./plain_code.bend as Plc
import ../../../../Shared/proofs/split.bend as By
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/proofs/arith.bend as A1
import ../../Machine/proofs/floats/round.bend as Sround
import ./terms.bend as Te
import ../../Link/proofs/terms.bend as Te2
import ../../../Select/proofs/terms.bend as Te3

# Section 1: Arithmetic and Lk.Frames.pages bridge
# ------------------------------------------------

def add.of2(top: Nat) -> Nat:
  Nat.add(8192n, Nat.add(63n, Nat.mul(32n, top)))

def Le(a: Nat, b: Nat) -> Data:
  K.Yes(Nat.is_le(a, b))

def cancel.mul.step(c: Bool, +k: Nat, +a: Nat, +b: Nat, e: {Nat.is_le(a, b) == c : Bool}, h: Le(Nat.mul(1n+k, a), Nat.mul(1n+k, b))) -> Le(a, b):
  match c e:
    case True{} h0:
      h0
    case False{} h0:
      +hb : Le(1n+b, a) = Plc.le.false.gt(a, b, h0)
      +hm : Le(Nat.mul(1n+k, 1n+b), Nat.mul(1n+k, a)) = Li.le.times(1n+k, 1n+b, a, hb)
      +h1 : Le(1n+Nat.add(k, Nat.mul(1n+k, b)), Nat.mul(1n+k, b)) =
        K.le.trans(1n+Nat.add(k, Nat.mul(1n+k, b)), Nat.mul(1n+k, a), Nat.mul(1n+k, b),
          (%Li.mul.one(1n+k) : Le(Nat.add(_, Nat.mul(1n+k, b)), Nat.mul(1n+k, a)); %Li.mul.sum(1n+k, 1n, b) : Le(_, Nat.mul(1n+k, a)); hm), h)
      K.ff(Le(a, b), Li.le([k, Nat.mul(1n+k, b)], [Li.F{Li.p.C(), Li.V{1n}}], Li.C{1n}, Li.C{0n}, (h1, {==})))

def cancel.mul(+k: Nat, +a: Nat, +b: Nat, h: Le(Nat.mul(1n+k, a), Nat.mul(1n+k, b))) -> Le(a, b):
  cancel.mul.step(Nat.is_le(a, b), k, a, b, {==}, h)

def times2.thirteen(+n: Nat) -> {Q.times2(13n, n) == Nat.mul(8192n, n) : Nat}:
  %K.add.zero(n) : {Q.times2(13n, _) == Nat.mul(8192n, n) : Nat}
  Equal.sym(Nat, Nat.mul(Q.times2(13n, 1n), n), Q.times2(13n, Nat.mul(1n, n)), Dou.mul.times2.l(13n, 1n, n))

def fits16.max() -> K.Yes(N.fits(16n, 65535n)):
  +w16 = Sd.Word.fill(16n, True{})
  +h : K.Yes(N.fits(16n, N.to(16n, w16))) =
    N.eq.fits(16n, N.to(16n, w16), (%Q.inc.to(16n, w16) : {N.to(16n, N.from(16n, N.to(16n, w16))) == N.to(16n, _) : Nat}; {==}))
  %Equal.sym(Nat, N.to(16n, w16), 65535n, (+w162 = Sd.Word.fill(16n, True{}); +w32 = Sd.Word.pad(16n, 16n, w162); +einc : {U32.to_nat(65536) == 1n+N.to(32n, w32) : Nat} = N.inc.nat(32n, w32); +epad : {N.to(32n, w32) == N.to(16n, w162) : Nat} = N.to.pad(16n, 16n, w162); +e1 : {1n+N.to(16n, w162) == 1n+65535n : Nat} = Equal.trans(Nat, 1n+N.to(16n, w162), 1n+N.to(32n, w32), 1n+65535n, (%Equal.sym(Nat, N.to(32n, w32), N.to(16n, w162), epad) : {1n+N.to(16n, w162) == 1n+_ : Nat}; {==}), (%einc : {_ == 1n+65535n : Nat}; K.most.number())); K.succ.inj(N.to(16n, w162), 65535n, e1))) : K.Yes(N.fits(16n, _))
  h

def const.budget.go(+a: Nat, +u262: Nat, +u1051: Nat, +c: Nat,
  h1: Li.Le(a, u1051),
  h2: Li.Le(Nat.mul(8n, Nat.add(24n, Nat.add(Nat.mul(2n, u262), u1051))), c)) -> Li.Le(Nat.mul(8n, a), c):
  +b = Nat.add(24n, Nat.add(Nat.mul(2n, u262), u1051))
  +hab : Li.Le(a, b) =
    Li.le([a, u262, u1051], [Li.F{Li.V{0n}, Li.V{2n}}], Li.V{0n}, Li.P{Li.C{24n}, Li.P{Li.M{2n, Li.V{1n}}, Li.V{2n}}}, (h1, {==}))
  A1.le.to(Nat.mul(8n, a), c, c, K.le.trans(Nat.mul(8n, a), Nat.mul(8n, b), c, Li.le.times(8n, a, b, A1.le.to(a, b, b, hab, {==})), A1.le.to(Nat.mul(8n, b), c, c, h2, {==})), {==})

def frames.pages.le(+S: Nat, +L: Nat, +m: Word(64n), +top: Nat,
  htop: Le(Nat.mul(16n, top), Nat.add(Nat.mul(64n, S), 8192n)),
  big: K.Yes(Nat.is_le(Nat.add(Nat.add(Nat.mul(64n, Nat.add(S, L)), 16777216n), Nat.mul(960n, S)), Nat.mul(65536n, Ls.Pages(m))))) ->
  K.Yes(Nat.is_le(U32.to_nat(Te2.pages.of2(top)), Ls.Pages(m))):
  -t5 = U32.mul(32, U32.from_nat(top))
  -t2 = U32.to_nat(8192)
  -t1 = U32.from_nat(Nat.mul(32n, top))
  +P = Ls.Pages(m)
  -t4 = Nat.mul(8n, Nat.mul(P, 8192n))
  +hbig = A1.le.to(Nat.add(Nat.add(Nat.mul(64n, Nat.add(S, L)), 16777216n), Nat.mul(960n, S)), Nat.mul(65536n, P), Nat.mul(65536n, P), big, {==})
  +hineq0 : Li.Le(add.of2(top), Nat.mul(P, 8192n)) =
    {(+h8 : Li.Le(Nat.mul(8n, add.of2(top)), t4) = Li.le([S, L, P, top, 16777216n, 8192n, Nat.mul(65536n, P), Nat.mul(P, 8192n)], [Li.F{Li.M{8n, Li.P{Li.V{5n}, Li.P{Li.C{63n}, Li.M{2n, Li.V{5n}}}}}, Li.V{4n}}, Li.W{16n, Li.M{16n, Li.V{3n}}, Li.P{Li.M{64n, Li.V{0n}}, Li.V{5n}}}, Li.F{Li.P{Li.P{Li.M{64n, Li.P{Li.V{0n}, Li.V{1n}}}, Li.V{4n}}, Li.M{960n, Li.V{0n}}}, Li.V{6n}}, Li.F{Li.V{6n}, Li.M{8n, Li.V{7n}}}], Li.M{8n, Li.P{Li.V{5n}, Li.P{Li.C{63n}, Li.M{32n, Li.V{3n}}}}}, Li.M{8n, Li.V{7n}}, (const.budget.go(Nat.add(8192n, Nat.add(63n, Nat.mul(2n, 8192n))), U32.to_nat(262144), U32.to_nat(1051000), 16777216n, (+e8192 : {t2 == 8192n : Nat} = {==}; +e63 : {U32.to_nat(63) == 63n : Nat} = {==}; +u1 = Gn.Times(2n, 8192); +u2 = U32.add(63, u1); +u3 = U32.add(8192, u2); %e8192 : Li.Le(Nat.add(_, Nat.add(63n, Nat.mul(2n, _))), U32.to_nat(1051000)); %e63 : Li.Le(Nat.add(t2, Nat.add(_, Nat.mul(2n, t2))), U32.to_nat(1051000)); %Equal.sym(Nat, Nat.mul(2n, t2), U32.to_nat(u1), Gn.lit.mul(2n, 8192, {==})) : Li.Le(Nat.add(t2, Nat.add(U32.to_nat(63), _)), U32.to_nat(1051000)); %Equal.sym(Nat, Nat.add(U32.to_nat(63), U32.to_nat(u1)), U32.to_nat(u2), Gn.lit.add(63, u1, {==})) : Li.Le(Nat.add(t2, _), U32.to_nat(1051000)); %Equal.sym(Nat, Nat.add(t2, U32.to_nat(u2)), U32.to_nat(u3), Gn.lit.add(8192, u2, {==})) : Li.Le(_, U32.to_nat(1051000)); Gn.lit.le(u3, 1051000, {==})), Bg.enough()), (A1.le.to(Nat.mul(16n, top), Nat.add(Nat.mul(64n, S), 8192n), Nat.add(Nat.mul(64n, S), 8192n), htop, {==}), (hbig, (Me.pages.words(P, 65536n, Nt.Page.words(), Me.page()), {==}))))); A1.le.to(add.of2(top), Nat.mul(P, 8192n), Nat.mul(P, 8192n), cancel.mul(7n, add.of2(top), Nat.mul(P, 8192n), A1.le.to(Nat.mul(8n, add.of2(top)), t4, t4, h8, {==})), {==})) : Li.Le(add.of2(top), Nat.mul(P, 8192n))}
  +hineq : Le(add.of2(top), Nat.mul(8192n, P)) =
    (%Li.mul.flip(P, 8192n) : Le(add.of2(top), _);
     A1.le.to(add.of2(top), Nat.mul(P, 8192n), Nat.mul(P, 8192n), hineq0, {==}))
  +x = Nat.add(63n, Nat.mul(32n, top))
  +hxle : Le(x, Nat.mul(8192n, P)) =
    K.le.trans(x, Nat.add(8192n, x), Nat.mul(8192n, P), Li.le([x, 8192n], Nil{}, Li.V{0n}, Li.P{Li.V{1n}, Li.V{0n}}, {==}), hineq)
  +hxfits : K.Yes(N.fits(32n, x)) = N.fits.le(32n, x, Nat.mul(8192n, P), hxle, (+p = Ls.Pages(m); +hp16 : K.Yes(N.fits(16n, p)) = N.fits.le(16n, p, 65535n, A1.min.r(Word.to_nat(64n, m), 65535n), fits16.max()); +ht29 : K.Yes(N.fits(29n, Q.times2(13n, p))) = Dou.fits.times2(13n, 16n, p, hp16); +hm29 : K.Yes(N.fits(29n, Nat.mul(8192n, p))) = (%times2.thirteen(p) : K.Yes(N.fits(29n, _)); ht29); N.fits.more(29n, 3n, Nat.mul(8192n, p), hm29)))
  +q = Q.halved(13n, x)
  +hqle1 : Le(Nat.mul(8192n, q), x) =
    (%times2.thirteen(q) : Le(_, x); Sround.back.le(13n, x))
  +h8192q : Le(Nat.mul(8192n, 1n+q), Nat.mul(8192n, P)) =
    (%Equal.sym(Nat, Nat.mul(8192n, 1n+q), Nat.add(8192n, Nat.mul(8192n, q)), Li.mul.succ(8192n, q)) : Le(_, Nat.mul(8192n, P));
     K.le.trans(Nat.add(8192n, Nat.mul(8192n, q)), Nat.add(8192n, x), Nat.mul(8192n, P), K.le.mono(8192n, Nat.mul(8192n, q), x, hqle1), hineq))
  +hle : Le(1n+q, P) = cancel.mul(8191n, 1n+q, P, h8192q)
  +hPfits : K.Yes(N.fits(32n, P)) = N.fits.more(16n, 16n, P, N.fits.le(16n, P, 65535n, A1.min.r(Word.to_nat(64n, m), 65535n), fits16.max()))
  +hqfits : K.Yes(N.fits(32n, 1n+q)) = N.fits.le(32n, 1n+q, P, hle, hPfits)
  %Equal.sym(U32, Te2.pages.of2(top), U32.from_nat(1n+q), (+x = Nat.add(63n, Nat.mul(32n, top)); -t6 = U32.from_nat(x); -t3 = U32.from_nat(1n+Q.halved(13n, x)); +em : {t5 == t1 : U32} = {(%Equal.sym(U32, U32.from_nat(top), U32{N.from(32n, top)}, N.u32.from(top)) : {U32.mul(32, _) == t1 : U32}; %Equal.sym(U32, t1, U32{N.from(32n, Nat.mul(32n, top))}, N.u32.from(Nat.mul(32n, top))) : {U32.mul(32, U32{N.from(32n, top)}) == _ : U32}; (%U.mul(32n, 32n, top, {==}) : {U32{Word.mul(32n, N.from(32n, 32n), N.from(32n, top))} == U32{_} : U32}; {==})) : {t5 == t1 : U32}}; +ea : {U32.add(63, t1) == t6 : U32} = U.add(63n, Nat.mul(32n, top)); +es : {U32.shrn(t6, 13n) == U32.from_nat(Q.halved(13n, x)) : U32} = U321.shrn(13n, x, hxfits); %Equal.sym(U32, t5, t1, em) : {U32.inc(U32.shrn(U32.add(63, _), 13n)) == t3 : U32}; %Equal.sym(U32, U32.add(63, t1), t6, ea) : {U32.inc(U32.shrn(_, 13n)) == t3 : U32}; %Equal.sym(U32, U32.shrn(t6, 13n), U32.from_nat(Q.halved(13n, x)), es) : {U32.inc(_) == t3 : U32}; {==})) : Le(U32.to_nat(_), P)
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(1n+q)), 1n+q, U321.to.from(1n+q, hqfits)) : Le(_, P)
  hle

# Trie invariants for Defs.of(ds) and Defs.ifaces(ds, fd, sg, t)
# --------------------------------------------------------------

def prog.source.eq(+ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>) ->
  {Ss.Prog.source(Bup.Book.prog(0n, ds, hs)) == Rup.Source{Te3.of.main(), Te.funs.blocks(ds), Ss.Parts.native(Te.parts.of(hs, ds))} : Rup.Source}:
  Se.source.same(
    Ss.Prog.source(Bup.Book.prog(0n, ds, hs)),
    Rup.Source{Te3.of.main(), Te.funs.blocks(ds), Ss.Parts.native(Te.parts.of(hs, ds))},
    (Se.runtime.eq(), ({==}, {==})))

def top.more(-A: Data, +t: Nat, +s: Nat, h: K.P2(A, Plc.Le(Nat.mul(16n, t), Nat.add(Nat.mul(64n, s), 5256n)))) -> Le(Nat.mul(16n, t), Nat.add(Nat.mul(64n, s), 8192n)):
  (_, h2) = h
  K.le.trans(Nat.mul(16n, t), Nat.add(Nat.mul(64n, s), 5256n), Nat.add(Nat.mul(64n, s), 8192n), h2,
    Li.le([s], Nil{}, Li.P{Li.M{64n, Li.V{0n}}, Li.C{5256n}}, Li.P{Li.M{64n, Li.V{0n}}, Li.C{8192n}}, {==}))


def program.plain.frames.lay(+y: Rt.Layout, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +L: Nat, +m: Word(64n), once: K.Yes(Bup.Homes.are_once(hs)),
  big: K.Yes(Nat.is_le(Nat.add(Nat.add(Nat.mul(64n, Nat.add(Pg.Form.size.defs(ds), L)), 16777216n), Nat.mul(960n, Pg.Form.size.defs(ds))), Nat.mul(65536n, Ls.Pages(m))))) ->
  K.Yes(Nat.is_le(U32.to_nat(Lk.Frames.pages(U32.from_nat(Lk.Bodies.top(Ls.Source.bodies(Rup.Source{Rt.Runtime.funs.of(y), Te.funs.blocks(ds), Ss.Parts.native(Te.parts.of(hs, ds))}), 8n)))), Ls.Pages(m))):
  +t1 = Ls.Source.bodies(Rup.Source{Rt.Runtime.funs.of(y), Te.funs.blocks(ds), Ss.Parts.native(Te.parts.of(hs, ds))})
  frames.pages.le(Pg.Form.size.defs(ds), L, m,
    Lk.Bodies.top(t1, 8n),
    top.more(Plc.Le(Nat.add(St.Bodies.len(Con{Cd.Out.body(Lk.Boot.out.of(St.Regs8(0n, 0n, 0n, 0n, 0n, 0n, 0n), 0), Lk.Fn.boot(), 0n), Con{Te.body.out(), t1}}), 5n), Nat.add(60000n, Te.mul.of2(ds))), Lk.Bodies.top(t1, 8n), Pg.Form.size.defs(ds), Plc.source.len.top(0n, 0n, 0n, 0n, 0n, 0n, 0n, y, ds, hs, 0, once)), big)

# FACT: Spb.program.plain.frames
def Spb.program.plain.frames(ds, hs, hs.ok, L, m, big):
  %Equal.sym(Rup.Source,
    Ss.Prog.source(Bup.Book.prog(0n, ds, hs)),
    Rup.Source{Rt.Runtime.funs.of(Rt.Layout.main()), Sl.Home.funs(Bup.Start.blocks(Bd.Known.of(0n, ds))), Ss.Parts.native(Bup.Homes.parts(hs, Bd.Defs.of(ds), Bd.Known.of(0n, ds)))},
    prog.source.eq(ds, hs)) :
    K.Yes(Nat.is_le(U32.to_nat(Lk.Frames.pages(U32.from_nat(Lk.Bodies.top(Ls.Source.bodies(_), 8n)))), Ls.Pages(m)))
  program.plain.frames.lay(Rt.Layout.main(), ds, hs, L, m,
    K.and.l(Bup.Homes.are_once(hs), Bup.Prog.is_closed(Bup.Book.prog(0n, ds, hs), Bd.Defs.of(ds)), hs.ok), big)
