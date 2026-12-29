# SPIR-V Build: the frames of a plain-code program fit in the pages granted by Spirv.need
# =======================================================================================
#
# Proves Spb.program.plain.frames by bounding every function body's local count top via
# 16 * top <= 64 * Pg.Form.size.defs(ds) + 8192 using By.Code.cost (r=5,o=5 for a block's
# own body; r=1,o=2 for child blocks) and Te.term, then converting to Lk.Frames.pages
# without unfolding large runtime or memory constants.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/sums.bend as U
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Book/impl.bend as Bk
import ../../../../Program/impl.bend as Pg
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Names/proof.bend as Np
import ../../../../Compiler/Levels/impl.bend as Lv
import ../../../../Compiler/Code/impl.bend as Cd0
import ../../../../Compiler/Naive/impl.bend as Nv
import ../../../../Compiler/Naive/proofs/lin.bend as Li
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Prims/impl.bend as Pm
import ../../../../Compiler/Facts/impl.bend as Fx
import ../../../../Compiler/Face/impl.bend as Fc
import ../../../../Compiler/Flat/impl.bend as Fa
import ../../../../Compiler/Flat/proofs/plain.bend as Pl
import ../../../../Compiler/Flat/proofs/plain_each.bend as Pe
import ../../../../Compiler/Flat/proofs/sides.bend as Si
import ../../../../Compiler/Flat/proofs/bytes.bend as By
import ../../../../Compiler/Flat/proofs/slim.bend as Sm
import ../../../../Compiler/Flat/proofs/weight_place.bend as Pc
import ../../../../Compiler/Flat/proofs/weight_term.bend as Te
import ../../../../Compiler/Flat/proofs/whole_plain.bend as Who
import ../../../../Compiler/Flat/proofs/run_levels.bend as Rl
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/spec.bend as Ss
import ../../../../Compiler/Select/proofs/source.bend as Se
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/program.bend as Rup
import ../../../../Compiler/Runtime/proofs/gc_num.bend as Gn
import ../../../../Compiler/Build/impl.bend as Bd
import ../../../../Compiler/Build/program.bend as Bup
import ../../../../Compiler/proofs/big.bend as Bg
import ../../../../Compiler/proofs/memory.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Code/impl.bend as Cd
import ../../Link/impl.bend as Lk
import ../../Link/spec.bend as Ls
import ../program.bend as Spb
import ./rt_top_ok.bend as Rto

# Section 1: Arithmetic and Lk.Frames.pages bridge
# ------------------------------------------------

def Le(a: Nat, b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

def le.zero(n: Nat) -> Le(0n, n):
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def max.le(a: Nat, b: Nat, m: Nat, ha: Le(a, m), hb: Le(b, m)) -> Le(Nat.max(a, b), m):
  match a b m:
    case 0n _ _:
      hb
    case 1n+_ 0n _:
      ha
    case 1n+(+p) 1n+(+q) 1n+(+r):
      max.le(p, q, r, ha, hb)
    case 1n+(+p) 1n+(+q) 0n:
      K.ff(Le(Nat.max(1n+p, 1n+q), 0n), ha)

def mul.le.r(k: Nat, +a: Nat, +b: Nat, +h: Le(a, b)) -> Le(Nat.mul(k, a), Nat.mul(k, b)):
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      Li.lin([a, b, Nat.mul(p, a), Nat.mul(p, b)],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{3n}}],
        Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{3n}}, {==}, (h, (mul.le.r(p, a, b, h), {==})))

def max.eq.if(c: Bool, a: Nat, b: Nat, e: {Nat.is_le(a, b) == c : Bool}) ->
  {Nat.max(a, b) == Bool.pick(Nat, c, b, a) : Nat}:
  match c a b e:
    case True{} 0n +b0 _:
      {==}
    case False{} 0n +b0 h:
      K.ft({b0 == 0n : Nat}, Equal.trans(Bool, True{}, Nat.is_le(0n, b0), False{}, Equal.sym(Bool, Nat.is_le(0n, b0), True{}, le.zero(b0)), h))
    case False{} 1n+(+p) 0n _:
      {==}
    case True{} 1n+(+p) 0n h:
      K.ff({1n+p == 0n : Nat}, h)
    case True{} 1n+(+p) 1n+(+q) h:
      Equal.cong(Nat, Nat, x => 1n+x, Nat.max(p, q), q, max.eq.if(True{}, p, q, h))
    case False{} 1n+(+p) 1n+(+q) h:
      Equal.cong(Nat, Nat, x => 1n+x, Nat.max(p, q), p, max.eq.if(False{}, p, q, h))

def mul.max.le.if(c: Bool, +a: Nat, +b: Nat, +M: Nat, e: {Nat.is_le(a, b) == c : Bool}, ha: Le(Nat.mul(16n, a), M), hb: Le(Nat.mul(16n, b), M)) -> Le(Nat.mul(16n, Nat.max(a, b)), M):
  match c e:
    case True{} e0:
      %Equal.sym(Nat, Nat.max(a, b), b, max.eq.if(True{}, a, b, e0)) : Le(Nat.mul(16n, _), M)
      hb
    case False{} e0:
      %Equal.sym(Nat, Nat.max(a, b), a, max.eq.if(False{}, a, b, e0)) : Le(Nat.mul(16n, _), M)
      ha

def mul.max.le(a: Nat, b: Nat, +M: Nat, ha: Le(Nat.mul(16n, a), M), hb: Le(Nat.mul(16n, b), M)) -> Le(Nat.mul(16n, Nat.max(a, b)), M):
  match a b:
    case 0n +b0:
      hb
    case 1n+(+p) 0n:
      ha
    case 1n+(+p) 1n+(+q):
      mul.max.le.if(Nat.is_le(1n+p, 1n+q), 1n+p, 1n+q, M, {==}, ha, hb)

def min.le.r(a: Nat, b: Nat) -> Le(Nat.min(a, b), b):
  match a b:
    case 0n +b0:
      le.zero(b0)
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+q:
      min.le.r(p, q)

def le.not(a: Nat, b: Nat, h: {Nat.is_le(a, b) == False{} : Bool}) -> Le(1n+b, a):
  match a b h:
    case 0n +b0 h0:
      K.ft(Le(1n+b0, 0n), Equal.trans(Bool, True{}, Nat.is_le(0n, b0), False{}, Equal.sym(Bool, Nat.is_le(0n, b0), True{}, le.zero(b0)), h0))
    case 1n+p 0n _:
      le.zero(p)
    case 1n+p 1n+q h0:
      le.not(p, q, h0)

def cancel.mul.step(c: Bool, +k: Nat, +a: Nat, +b: Nat, e: {Nat.is_le(a, b) == c : Bool}, h: Le(Nat.mul(1n+k, a), Nat.mul(1n+k, b))) -> Le(a, b):
  match c e:
    case True{} h0:
      h0
    case False{} h0:
      +hb : Le(1n+b, a) = le.not(a, b, h0)
      +hm : Le(Nat.mul(1n+k, 1n+b), Nat.mul(1n+k, a)) = mul.le.r(1n+k, 1n+b, a, hb)
      +h1 : Le(1n+Nat.add(k, Nat.mul(1n+k, b)), Nat.mul(1n+k, b)) =
        K.le.trans(1n+Nat.add(k, Nat.mul(1n+k, b)), Nat.mul(1n+k, a), Nat.mul(1n+k, b),
          (%Equal.trans(Nat, Nat.mul(1n+k, 1n+b), Nat.add(Nat.mul(1n+k, 1n), Nat.mul(1n+k, b)), 1n+Nat.add(k, Nat.mul(1n+k, b)),
              Li.mul.add.r(1n+k, 1n, b),
              Equal.cong(Nat, Nat, x => Nat.add(x, Nat.mul(1n+k, b)), Nat.mul(1n+k, 1n), 1n+k, Li.mul.one(1n+k))) : Le(_, Nat.mul(1n+k, a)); hm), h)
      K.ff(Le(a, b), Li.lin([k, Nat.mul(1n+k, b)], [Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.v{1n}}], Li.Ex.k{1n}, Li.Ex.k{0n}, {==}, (h1, {==})))

def cancel.mul(+k: Nat, +a: Nat, +b: Nat, h: Le(Nat.mul(1n+k, a), Nat.mul(1n+k, b))) -> Le(a, b):
  cancel.mul.step(Nat.is_le(a, b), k, a, b, {==}, h)

def double.le(a: Nat, b: Nat, h: Le(a, b)) -> Le(Nat.double(a), Nat.double(b)):
  match a b:
    case 0n +b0:
      le.zero(Nat.double(b0))
    case 1n+(+p) 0n:
      K.ff(Le(Nat.double(1n+p), 0n), h)
    case 1n+p 1n+q:
      double.le(p, q, h)

def bit.le(b: Bool, +n: Nat) -> Le(Nat.double(n), Q.bit(b, n)):
  match b:
    case False{}:
      K.le.refl(Nat.double(n))
    case True{}:
      K.le.succ(Nat.double(n), Nat.double(n), K.le.refl(Nat.double(n)))

def times2.halved(k: Nat, +x: Nat) -> Le(Q.times2(k, Q.halved(k, x)), x):
  match k:
    case 0n:
      K.le.refl(x)
    case 1n+(+j):
      %Q.times2.out(j, Q.halved(j, Q.half(x))) : Le(_, x)
      K.le.trans(Nat.double(Q.times2(j, Q.halved(j, Q.half(x)))), Nat.double(Q.half(x)), x,
        double.le(Q.times2(j, Q.halved(j, Q.half(x))), Q.half(x), times2.halved(j, Q.half(x))),
        (%Q.halves(x) : Le(Nat.double(Q.half(x)), _); bit.le(Q.odd(x), Q.half(x))))

def times2.double.mul(+k: Nat, +n: Nat) -> {Nat.double(Nat.mul(k, n)) == Nat.mul(Nat.double(k), n) : Nat}:
  Equal.sym(Nat, Nat.mul(Nat.double(k), n), Nat.double(Nat.mul(k, n)), U.mul.even(k, n))

def times2.mul.step(j: Nat, +k: Nat, +n: Nat) -> {Q.times2(j, Nat.mul(k, n)) == Nat.mul(Q.times2(j, k), n) : Nat}:
  match j:
    case 0n:
      {==}
    case 1n+(+p):
      %Equal.sym(Nat, Nat.double(Nat.mul(k, n)), Nat.mul(Nat.double(k), n), times2.double.mul(k, n)) :
        {Q.times2(p, _) == Nat.mul(Q.times2(p, Nat.double(k)), n) : Nat}
      times2.mul.step(p, Nat.double(k), n)

def times2.thirteen(+n: Nat) -> {Q.times2(13n, n) == Nat.mul(8192n, n) : Nat}:
  %K.add.zero(n) : {Q.times2(13n, _) == Nat.mul(8192n, n) : Nat}
  times2.mul.step(13n, 1n, n)

def fits.times2(k: Nat, +w: Nat, +n: Nat, h: {N.fits(w, n) == True{} : Bool}) -> {N.fits(Nat.add(k, w), Q.times2(k, n)) == True{} : Bool}:
  match k:
    case 0n:
      h
    case 1n+(+p):
      %Q.times2.out(p, n) : {N.fits(1n+Nat.add(p, w), _) == True{} : Bool}
      Q.fits.double(Q.times2(p, n), Nat.add(p, w), fits.times2(p, w, n, h))

def fill16.eq() -> {N.to(16n, Sd.Word.fill(16n, True{})) == 65535n : Nat}:
  +w16 = Sd.Word.fill(16n, True{})
  +w32 = Sd.Word.pad(16n, 16n, w16)
  +einc : {U32.to_nat(65536) == 1n+N.to(32n, w32) : Nat} = N.inc.nat(32n, w32)
  +epad : {N.to(32n, w32) == N.to(16n, w16) : Nat} = N.to.pad(16n, 16n, w16)
  +e1 : {1n+N.to(16n, w16) == 1n+65535n : Nat} =
    Equal.trans(Nat, 1n+N.to(16n, w16), 1n+N.to(32n, w32), 1n+65535n,
      Equal.cong(Nat, Nat, x => 1n+x, N.to(16n, w16), N.to(32n, w32), Equal.sym(Nat, N.to(32n, w32), N.to(16n, w16), epad)),
      Equal.trans(Nat, 1n+N.to(32n, w32), U32.to_nat(65536), 1n+65535n,
        Equal.sym(Nat, U32.to_nat(65536), 1n+N.to(32n, w32), einc),
        K.most.number()))
  K.succ.inj(N.to(16n, w16), 65535n, e1)

def fits16.max() -> {N.fits(16n, 65535n) == True{} : Bool}:
  +w16 = Sd.Word.fill(16n, True{})
  +h : {N.fits(16n, N.to(16n, w16)) == True{} : Bool} =
    N.eq.fits(16n, N.to(16n, w16), Equal.cong(Word(16n), Nat, x => N.to(16n, x), N.from(16n, N.to(16n, w16)), w16, Q.inc.to(16n, w16)))
  %Equal.sym(Nat, N.to(16n, w16), 65535n, fill16.eq()) : {N.fits(16n, _) == True{} : Bool}
  h

def fits32.pages(+m: Word(64n)) -> {N.fits(32n, Nat.mul(8192n, Ls.Pages(m))) == True{} : Bool}:
  +p = Ls.Pages(m)
  +hp16 : {N.fits(16n, p) == True{} : Bool} = N.fits.le(16n, p, 65535n, min.le.r(Word.to_nat(64n, m), 65535n), fits16.max())
  +ht29 : {N.fits(29n, Q.times2(13n, p)) == True{} : Bool} = fits.times2(13n, 16n, p, hp16)
  +hm29 : {N.fits(29n, Nat.mul(8192n, p)) == True{} : Bool} =
    (%times2.thirteen(p) : {N.fits(29n, _) == True{} : Bool}; ht29)
  N.fits.more(29n, 3n, Nat.mul(8192n, p), hm29)

def const.budget.u32() -> Li.Le(Nat.add(8192n, Nat.add(63n, Nat.mul(2n, 8192n))), U32.to_nat(1051000)):
  +e8192 : {U32.to_nat(8192) == 8192n : Nat} = {==}
  +e63 : {U32.to_nat(63) == 63n : Nat} = {==}
  +u1 = Gn.Times(2n, 8192)
  +u2 = U32.add(63, u1)
  +u3 = U32.add(8192, u2)
  %e8192 : Li.Le(Nat.add(_, Nat.add(63n, Nat.mul(2n, _))), U32.to_nat(1051000))
  %e63 : Li.Le(Nat.add(U32.to_nat(8192), Nat.add(_, Nat.mul(2n, U32.to_nat(8192)))), U32.to_nat(1051000))
  %Equal.sym(Nat, Nat.mul(2n, U32.to_nat(8192)), U32.to_nat(u1), Gn.lit.mul(2n, 8192, {==})) : Li.Le(Nat.add(U32.to_nat(8192), Nat.add(U32.to_nat(63), _)), U32.to_nat(1051000))
  %Equal.sym(Nat, Nat.add(U32.to_nat(63), U32.to_nat(u1)), U32.to_nat(u2), Gn.lit.add(63, u1, {==})) : Li.Le(Nat.add(U32.to_nat(8192), _), U32.to_nat(1051000))
  %Equal.sym(Nat, Nat.add(U32.to_nat(8192), U32.to_nat(u2)), U32.to_nat(u3), Gn.lit.add(8192, u2, {==})) : Li.Le(_, U32.to_nat(1051000))
  Gn.lit.le(u3, 1051000, {==})

def const.budget.go(+a: Nat, +u262: Nat, +u1051: Nat, +c: Nat,
  h1: Li.Le(a, u1051),
  h2: Li.Le(Nat.mul(8n, Nat.add(24n, Nat.add(Nat.mul(2n, u262), u1051))), c)) -> Li.Le(Nat.mul(8n, a), c):
  +b = Nat.add(24n, Nat.add(Nat.mul(2n, u262), u1051))
  +hab : Li.Le(a, b) =
    Li.lin([a, u262, u1051],
      [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{2n}}],
      Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.v{2n}}}, {==}, (h1, {==}))
  Me.le.of(Nat.mul(8n, a), c,
    K.le.trans(Nat.mul(8n, a), Nat.mul(8n, b), c, mul.le.r(8n, a, b, Me.le.to(a, b, hab)), Me.le.to(Nat.mul(8n, b), c, h2)))

def const.budget() -> Li.Le(Nat.mul(8n, Nat.add(8192n, Nat.add(63n, Nat.mul(2n, 8192n)))), 16777216n):
  const.budget.go(Nat.add(8192n, Nat.add(63n, Nat.mul(2n, 8192n))), U32.to_nat(262144), U32.to_nat(1051000), 16777216n, const.budget.u32(), Bg.enough())

def big.to.frames.ineq(+S: Nat, +L: Nat, +P: Nat, +top: Nat, +C16: Nat, +Y: Nat, +Z: Nat, +W: Nat,
  hconst: Li.Le(Nat.mul(8n, Nat.add(W, Nat.add(63n, Nat.mul(2n, W)))), C16),
  htop: Li.Le(Nat.mul(16n, top), Nat.add(Nat.mul(64n, S), W)),
  hbig: Li.Le(Nat.add(Nat.add(Nat.mul(64n, Nat.add(S, L)), C16), Nat.mul(960n, S)), Y),
  hY: Li.Le(Y, Nat.mul(8n, Z))) ->
  Li.Le(Nat.add(W, Nat.add(63n, Nat.mul(32n, top))), Z):
  +h8 : Li.Le(Nat.mul(8n, Nat.add(W, Nat.add(63n, Nat.mul(32n, top)))), Nat.mul(8n, Z)) =
    Li.lin([S, L, P, top, C16, W, Y, Z],
      [Li.Hy{1n, Li.Ex.mul{8n, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.add{Li.Ex.k{63n}, Li.Ex.mul{2n, Li.Ex.v{5n}}}}}, Li.Ex.v{4n}},
       Li.Hy{16n, Li.Ex.mul{16n, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.mul{64n, Li.Ex.v{0n}}, Li.Ex.v{5n}}},
       Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.mul{64n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.v{4n}}, Li.Ex.mul{960n, Li.Ex.v{0n}}}, Li.Ex.v{6n}},
       Li.Hy{1n, Li.Ex.v{6n}, Li.Ex.mul{8n, Li.Ex.v{7n}}}],
      Li.Ex.mul{8n, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.add{Li.Ex.k{63n}, Li.Ex.mul{32n, Li.Ex.v{3n}}}}},
      Li.Ex.mul{8n, Li.Ex.v{7n}}, {==}, (hconst, (htop, (hbig, (hY, {==})))))
  Me.le.of(Nat.add(W, Nat.add(63n, Nat.mul(32n, top))), Z,
    cancel.mul(7n, Nat.add(W, Nat.add(63n, Nat.mul(32n, top))), Z, Me.le.to(Nat.mul(8n, Nat.add(W, Nat.add(63n, Nat.mul(32n, top)))), Nat.mul(8n, Z), h8)))

def u32.mul.k32(+top: Nat) -> {U32.mul(32, U32.from_nat(top)) == U32.from_nat(Nat.mul(32n, top)) : U32}:
  %Equal.sym(U32, U32.from_nat(top), U32{N.from(32n, top)}, N.u32.from(top)) : {U32.mul(32, _) == U32.from_nat(Nat.mul(32n, top)) : U32}
  %Equal.sym(U32, U32.from_nat(Nat.mul(32n, top)), U32{N.from(32n, Nat.mul(32n, top))}, N.u32.from(Nat.mul(32n, top))) : {U32.mul(32, U32{N.from(32n, top)}) == _ : U32}
  Equal.cong(Word(32n), U32, w => U32{w}, Word.mul(32n, N.from(32n, 32n), N.from(32n, top)), N.from(32n, Nat.mul(32n, top)), U.mul(32n, 32n, top, {==}))

def frames.pages.eq(+top: Nat, hx: {N.fits(32n, Nat.add(63n, Nat.mul(32n, top))) == True{} : Bool}) ->
  {Lk.Frames.pages(U32.from_nat(top)) == U32.from_nat(1n+Q.halved(13n, Nat.add(63n, Nat.mul(32n, top)))) : U32}:
  +x = Nat.add(63n, Nat.mul(32n, top))
  +em : {U32.mul(32, U32.from_nat(top)) == U32.from_nat(Nat.mul(32n, top)) : U32} = u32.mul.k32(top)
  +ea : {U32.add(63, U32.from_nat(Nat.mul(32n, top))) == U32.from_nat(x) : U32} = U.add(63n, Nat.mul(32n, top))
  +es : {U32.shrn(U32.from_nat(x), 13n) == U32.from_nat(Q.halved(13n, x)) : U32} = U321.shrn(13n, x, hx)
  %Equal.sym(U32, U32.mul(32, U32.from_nat(top)), U32.from_nat(Nat.mul(32n, top)), em) :
    {U32.inc(U32.shrn(U32.add(63, _), 13n)) == U32.from_nat(1n+Q.halved(13n, x)) : U32}
  %Equal.sym(U32, U32.add(63, U32.from_nat(Nat.mul(32n, top))), U32.from_nat(x), ea) :
    {U32.inc(U32.shrn(_, 13n)) == U32.from_nat(1n+Q.halved(13n, x)) : U32}
  %Equal.sym(U32, U32.shrn(U32.from_nat(x), 13n), U32.from_nat(Q.halved(13n, x)), es) :
    {U32.inc(_) == U32.from_nat(1n+Q.halved(13n, x)) : U32}
  {==}

def frames.pages.le(+S: Nat, +L: Nat, +m: Word(64n), +top: Nat,
  htop: Le(Nat.mul(16n, top), Nat.add(Nat.mul(64n, S), 8192n)),
  big: {Nat.is_le(Nat.add(Nat.add(Nat.mul(64n, Nat.add(S, L)), 16777216n), Nat.mul(960n, S)), Nat.mul(65536n, Ls.Pages(m))) == True{} : Bool}) ->
  {Nat.is_le(U32.to_nat(Lk.Frames.pages(U32.from_nat(top))), Ls.Pages(m)) == True{} : Bool}:
  +P = Ls.Pages(m)
  +hbig = Me.le.of(Nat.add(Nat.add(Nat.mul(64n, Nat.add(S, L)), 16777216n), Nat.mul(960n, S)), Nat.mul(65536n, P), big)
  +hineq0 : Li.Le(Nat.add(8192n, Nat.add(63n, Nat.mul(32n, top))), Nat.mul(P, 8192n)) =
    big.to.frames.ineq(S, L, P, top, 16777216n, Nat.mul(65536n, P), Nat.mul(P, 8192n), 8192n,
      const.budget(), Me.le.of(Nat.mul(16n, top), Nat.add(Nat.mul(64n, S), 8192n), htop), hbig,
      Me.pages.words(P, 65536n, Nt.Page.words(), Me.page()))
  +hineq : Le(Nat.add(8192n, Nat.add(63n, Nat.mul(32n, top))), Nat.mul(8192n, P)) =
    (%Me.mul.comm(P, 8192n) : Le(Nat.add(8192n, Nat.add(63n, Nat.mul(32n, top))), _);
     Me.le.to(Nat.add(8192n, Nat.add(63n, Nat.mul(32n, top))), Nat.mul(P, 8192n), hineq0))
  +x = Nat.add(63n, Nat.mul(32n, top))
  +hxle : Le(x, Nat.mul(8192n, P)) =
    K.le.trans(x, Nat.add(8192n, x), Nat.mul(8192n, P), Li.lin([x, 8192n], Nil{}, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{0n}}, {==}, {==}), hineq)
  +hxfits : {N.fits(32n, x) == True{} : Bool} = N.fits.le(32n, x, Nat.mul(8192n, P), hxle, fits32.pages(m))
  +q = Q.halved(13n, x)
  +hqle1 : Le(Nat.mul(8192n, q), x) =
    (%times2.thirteen(q) : Le(_, x); times2.halved(13n, x))
  +h8192q : Le(Nat.mul(8192n, 1n+q), Nat.mul(8192n, P)) =
    (%Equal.sym(Nat, Nat.mul(8192n, 1n+q), Nat.add(8192n, Nat.mul(8192n, q)), Li.mul.succ(8192n, q)) : Le(_, Nat.mul(8192n, P));
     K.le.trans(Nat.add(8192n, Nat.mul(8192n, q)), Nat.add(8192n, x), Nat.mul(8192n, P), K.le.mono(8192n, Nat.mul(8192n, q), x, hqle1), hineq))
  +hle : Le(1n+q, P) = cancel.mul(8191n, 1n+q, P, h8192q)
  +hPfits : {N.fits(32n, P) == True{} : Bool} = N.fits.more(16n, 16n, P, N.fits.le(16n, P, 65535n, min.le.r(Word.to_nat(64n, m), 65535n), fits16.max()))
  +hqfits : {N.fits(32n, 1n+q) == True{} : Bool} = N.fits.le(32n, 1n+q, P, hle, hPfits)
  %Equal.sym(U32, Lk.Frames.pages(U32.from_nat(top)), U32.from_nat(1n+q), frames.pages.eq(top, hxfits)) : Le(U32.to_nat(_), P)
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(1n+q)), 1n+q, U321.to.from(1n+q, hqfits)) : Le(_, P)
  hle

# Section 2: Targets/Spirv/Code Out.top bounds (16 * Top(o) <= M style)
# -------------------------------------------------------------

def Out.top(o: Cd.Out) -> Nat:
  match o:
    case Cd.Out{_, top, _}:
      top

def Body.top(b: Cd.Body) -> Nat:
  match b:
    case Cd.Body{_, top, _, _}:
      top

def TopLe(o: Cd.Out, M: Nat) -> Data:
  Le(Nat.mul(16n, Out.top(o)), M)

def out.ins.top(o: Cd.Out, i: Cd.Instr) -> {Out.top(Cd.Out.ins(o, i)) == Out.top(o) : Nat}:
  match o:
    case Cd.Out{_, _, _}:
      {==}

def out.uses.top(o: Cd.Out, i: Nat) -> {Out.top(Cd.Out.uses(o, i)) == Nat.max(1n+i, Out.top(o)) : Nat}:
  match o:
    case Cd.Out{_, _, _}:
      {==}

def out.ins.le(+o: Cd.Out, +i: Cd.Instr, +M: Nat, h: TopLe(o, M)) -> TopLe(Cd.Out.ins(o, i), M):
  %Equal.sym(Nat, Out.top(Cd.Out.ins(o, i)), Out.top(o), out.ins.top(o, i)) : Le(Nat.mul(16n, _), M)
  h

def give.le(+op: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Nat, +r: Cd.Out, +M: Nat, hd: Le(Nat.mul(16n, 1n+d), M), hr: TopLe(r, M)) -> TopLe(Cd.Give(op, x, y, d, r), M):
  %Equal.sym(Nat, Out.top(Cd.Give(op, x, y, d, r)), Nat.max(1n+d, Out.top(Cd.Put(op, x, y, d, r))), out.uses.top(Cd.Put(op, x, y, d, r), d)) : Le(Nat.mul(16n, _), M)
  mul.max.le(1n+d, Out.top(Cd.Put(op, x, y, d, r)), M, hd, out.ins.le(r, Cd.Instr{op, x, y, 0, Cd.Word32.k{U32.from_nat(d)}}, M, hr))

def steps.put.le(ss: List<&2, Cd.Step>, +h: U32, +k: U32, +r: Cd.Out, +M: Nat, hr: TopLe(r, M)) -> TopLe(Cd.Steps.put(ss, h, k, r), M):
  match ss:
    case Nil{}:
      hr
    case Con{Cd.Step.need{+o, +x, +y}, +rest}:
      out.ins.le(Cd.Steps.put(rest, h, k, r), Cd.Instr{o, x, y, 0, Cd.Far(k, Cd.Steps.put(rest, h, k, r))}, M, steps.put.le(rest, h, k, r, M, hr))
    case Con{Cd.Step.hit{+o, +x, +y}, +rest}:
      out.ins.le(Cd.Steps.put(rest, h, k, r), Cd.Instr{Ma.Op.no{o}, x, y, 0, Cd.Far(h, Cd.Steps.put(rest, h, k, r))}, M, steps.put.le(rest, h, k, r, M, hr))

def calc.put.le(c: Cd.Calc, +d: Nat, +r: Cd.Out, +M: Nat, +hd: Le(Nat.mul(16n, 1n+d), M), hr: TopLe(r, M)) -> TopLe(Cd.Calc.put(c, d, r), M):
  match c:
    case Cd.Calc{+o, +x, +y}:
      give.le(o, x, y, d, r, M, hd, hr)
    case Cd.Calc.two{+o, +x, +y, +p, +z}:
      give.le(o, x, y, d, Cd.Give(p, Cd.Ref.local{d}, z, d, r), M, hd, give.le(p, Cd.Ref.local{d}, z, d, r, M, hd, hr))

def field.put.special(+s0: Nt.Special, +i: Nat, +x: Cd.Ref, +d: Nat, +r: Cd.Out, +M: Nat, +hd: Le(Nat.mul(16n, 1n+d), M), hr: TopLe(r, M)) ->
  TopLe(Cd.Out.ins(Cd.Calc.put(Cd.Special.field(s0, i, x), d, Cd.Go(Cd.Out.count(r), Cd.Load.put(x, i, d, r))),
    Cd.Instr{Ma.Op.kind{}, x, Cd.Packed(), 0, Cd.Far(Cd.Out.count(Cd.Load.put(x, i, d, r)), Cd.Calc.put(Cd.Special.field(s0, i, x), d, Cd.Go(Cd.Out.count(r), Cd.Load.put(x, i, d, r))))}), M):
  +cell = Cd.Load.put(x, i, d, r)
  +hcell : TopLe(cell, M) = give.le(Ma.Op.load{}, x, Cd.Num(i), d, r, M, hd, hr)
  +hgo : TopLe(Cd.Go(Cd.Out.count(r), cell), M) = out.ins.le(cell, Cd.Instr{Ma.Op.go{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Far(Cd.Out.count(r), cell)}, M, hcell)
  +hcalc : TopLe(Cd.Calc.put(Cd.Special.field(s0, i, x), d, Cd.Go(Cd.Out.count(r), cell)), M) = calc.put.le(Cd.Special.field(s0, i, x), d, Cd.Go(Cd.Out.count(r), cell), M, hd, hgo)
  out.ins.le(Cd.Calc.put(Cd.Special.field(s0, i, x), d, Cd.Go(Cd.Out.count(r), cell)), Cd.Instr{Ma.Op.kind{}, x, Cd.Packed(), 0, Cd.Far(Cd.Out.count(cell), Cd.Calc.put(Cd.Special.field(s0, i, x), d, Cd.Go(Cd.Out.count(r), cell)))}, M, hcalc)

def field.put.le(s: Nt.Special, +i: Nat, +x: Cd.Ref, +d: Nat, +r: Cd.Out, +M: Nat, +hd: Le(Nat.mul(16n, 1n+d), M), hr: TopLe(r, M)) -> TopLe(Cd.Field.put(s, i, x, d, r), M):
  match s:
    case Nt.Special.none{}:
      give.le(Ma.Op.load{}, x, Cd.Num(i), d, r, M, hd, hr)
    case Nt.Special.zero{}:
      field.put.special(Nt.Special.zero{}, i, x, d, r, M, hd, hr)
    case Nt.Special.succ{}:
      field.put.special(Nt.Special.succ{}, i, x, d, r, M, hd, hr)
    case Nt.Special.wnil{}:
      field.put.special(Nt.Special.wnil{}, i, x, d, r, M, hd, hr)
    case Nt.Special.wcon{}:
      field.put.special(Nt.Special.wcon{}, i, x, d, r, M, hd, hr)
    case Nt.Special.u32{}:
      field.put.special(Nt.Special.u32{}, i, x, d, r, M, hd, hr)

def pick.out.le(b: Bool, +x: Cd.Out, +y: Cd.Out, +M: Nat, hx: TopLe(x, M), hy: TopLe(y, M)) -> TopLe(Bool.pick(Cd.Out, b, x, y), M):
  match b:
    case True{}:
      hx
    case False{}:
      hy

def exp.next.le.if(b: Bool, +t: Nat) -> Le(Bool.pick(Nat, b, t, 1n+t), 1n+t):
  match b:
    case True{}:
      K.le.succ(t, t, K.le.refl(t))
    case False{}:
      K.le.refl(1n+t)

def exp.next.le(+e: Nt.Exp, +ok: Bool, +t: Nat) -> Le(Cd.Exp.next(e, ok, t), 1n+t):
  exp.next.le.if(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(e, ok)), t)

# Scratch local depth needed above t by Exp.put / Exp.need
def Exp.s(e: Nt.Exp) -> Nat:
  match e:
    case Nt.Exp.loc{_}:
      0n
    case Nt.Exp.imm{_}:
      0n
    case Nt.Exp.reg{_}:
      0n
    case Nt.Exp.load{x, _}:
      1n+Exp.s(x)
    case Nt.Exp.field{_, x, _}:
      1n+Exp.s(x)
    case Nt.Exp.byte{x, y}:
      Nat.max(1n+Exp.s(x), 2n+Exp.s(y))
    case Nt.Exp.op{_, x, y}:
      Nat.max(1n+Exp.s(x), 2n+Exp.s(y))
    case Nt.Exp.if{_, x, y, a, b}:
      Nat.max(Nat.max(1n+Exp.s(x), 2n+Exp.s(y)), Nat.max(Exp.s(a), Exp.s(b)))

def le.max.l(a: Nat, b: Nat) -> Le(a, Nat.max(a, b)):
  match a b:
    case 0n +b0:
      le.zero(b0)
    case 1n+(+p) 0n:
      K.le.refl(1n+p)
    case 1n+p 1n+q:
      le.max.l(p, q)

def le.max.r(a: Nat, b: Nat) -> Le(b, Nat.max(a, b)):
  match a b:
    case 0n +b0:
      K.le.refl(b0)
    case 1n+p 0n:
      le.zero(1n+p)
    case 1n+p 1n+q:
      le.max.r(p, q)

def exp.put.le(e: Nt.Exp, +d: Nat, +t: Nat, +r: Cd.Out, +M: Nat,
  +hd: Le(Nat.mul(16n, 1n+d), M),
  hs: Le(Nat.mul(16n, Nat.add(t, Exp.s(e))), M),
  +hr: TopLe(r, M)) -> TopLe(Cd.Exp.put(e, d, t, r), M):
  match e hs:
    case Nt.Exp.loc{+i} _:
      give.le(Ma.Op.move{}, Cd.Ref.local{i}, Cd.Ref.any{}, d, r, M, hd, hr)
    case Nt.Exp.imm{+w} _:
      give.le(Ma.Op.move{}, Cd.Wd.ref(w), Cd.Ref.any{}, d, r, M, hd, hr)
    case Nt.Exp.reg{+i} _:
      give.le(Ma.Op.move{}, Cd.Ref.reg{U32.add(8, U32.from_nat(i))}, Cd.Ref.any{}, d, r, M, hd, hr)
    case Nt.Exp.load{+x, +i} +hs0:
      +h1 : TopLe(Cd.Give(Ma.Op.move{}, Cd.Exp.ref(Nt.Exp.load{x, i}, True{}, t), Cd.Ref.any{}, d, r), M) =
        give.le(Ma.Op.move{}, Cd.Exp.ref(Nt.Exp.load{x, i}, True{}, t), Cd.Ref.any{}, d, r, M, hd, hr)
      +h2 : TopLe(Cd.Load.put(Cd.Exp.ref(x, False{}, t), i, d, r), M) =
        give.le(Ma.Op.load{}, Cd.Exp.ref(x, False{}, t), Cd.Num(i), d, r, M, hd, hr)
      +h3 : TopLe(Cd.Load.put(Cd.Ref.local{t}, i, d, r), M) =
        give.le(Ma.Op.load{}, Cd.Ref.local{t}, Cd.Num(i), d, r, M, hd, hr)
      +ht : Le(Nat.mul(16n, 1n+t), M) =
        Li.lin([t, Exp.s(x), M], [Li.Hy{1n, Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}}, Li.Ex.v{2n}}],
          Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Ex.v{2n}, {==}, (hs0, {==}))
      +hx : Le(Nat.mul(16n, Nat.add(t, Exp.s(x))), M) =
        Li.lin([t, Exp.s(x), M], [Li.Hy{1n, Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}}, Li.Ex.v{2n}}],
          Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.v{2n}, {==}, (hs0, {==}))
      pick.out.le(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(Nt.Exp.load{x, i}, True{})),
        Cd.Give(Ma.Op.move{}, Cd.Exp.ref(Nt.Exp.load{x, i}, True{}, t), Cd.Ref.any{}, d, r),
        Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, False{})), Cd.Load.put(Cd.Exp.ref(x, False{}, t), i, d, r),
          Cd.Exp.put(x, t, t, Cd.Load.put(Cd.Ref.local{t}, i, d, r))), M, h1,
        pick.out.le(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, False{})),
          Cd.Load.put(Cd.Exp.ref(x, False{}, t), i, d, r),
          Cd.Exp.put(x, t, t, Cd.Load.put(Cd.Ref.local{t}, i, d, r)), M, h2,
          exp.put.le(x, t, t, Cd.Load.put(Cd.Ref.local{t}, i, d, r), M, ht, hx, h3)))
    case Nt.Exp.field{+k, +x, +i} +hs0:
      +o = Cd.Field.put(Nt.Special.of(k), i, Cd.Exp.ref(x, False{}, t), d, r)
      +ho : TopLe(o, M) = field.put.le(Nt.Special.of(k), i, Cd.Exp.ref(x, False{}, t), d, r, M, hd, hr)
      +ht : Le(Nat.mul(16n, 1n+t), M) =
        Li.lin([t, Exp.s(x), M], [Li.Hy{1n, Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}}, Li.Ex.v{2n}}],
          Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Ex.v{2n}, {==}, (hs0, {==}))
      +hx : Le(Nat.mul(16n, Nat.add(t, Exp.s(x))), M) =
        Li.lin([t, Exp.s(x), M], [Li.Hy{1n, Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}}, Li.Ex.v{2n}}],
          Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.v{2n}, {==}, (hs0, {==}))
      pick.out.le(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, False{})), o, Cd.Exp.put(x, t, t, o), M, ho, exp.put.le(x, t, t, o, M, ht, hx, ho))
    case Nt.Exp.byte{+x, +y} +hs0:
      +u = Cd.Exp.next(x, True{}, t)
      +ok = Cd.Exp.ok2(x, True{}, t)
      +o = Cd.Give(Ma.Op.byte{}, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), d, r)
      +ho : TopLe(o, M) = give.le(Ma.Op.byte{}, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), d, r, M, hd, hr)
      +hml : Le(1n+Exp.s(x), Nat.max(1n+Exp.s(x), 2n+Exp.s(y))) = le.max.l(1n+Exp.s(x), 2n+Exp.s(y))
      +hmr : Le(2n+Exp.s(y), Nat.max(1n+Exp.s(x), 2n+Exp.s(y))) = le.max.r(1n+Exp.s(x), 2n+Exp.s(y))
      +hu1 : Le(u, 1n+t) = exp.next.le(x, True{}, t)
      +hu : Le(Nat.mul(16n, 1n+u), M) =
        Li.lin([t, u, Exp.s(y), Nat.max(1n+Exp.s(x), 2n+Exp.s(y)), M],
          [Li.Hy{16n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}},
           Li.Hy{16n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{2n}}, Li.Ex.v{3n}},
           Li.Hy{1n, Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{3n}}}, Li.Ex.v{4n}}],
          Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, Li.Ex.v{4n}, {==}, (hu1, (hmr, (hs0, {==}))))
      +hy : Le(Nat.mul(16n, Nat.add(u, Exp.s(y))), M) =
        Li.lin([t, u, Exp.s(y), Nat.max(1n+Exp.s(x), 2n+Exp.s(y)), M],
          [Li.Hy{16n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}},
           Li.Hy{16n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{2n}}, Li.Ex.v{3n}},
           Li.Hy{1n, Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{3n}}}, Li.Ex.v{4n}}],
          Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.v{4n}, {==}, (hu1, (hmr, (hs0, {==}))))
      +p = Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(y, ok)), o, Cd.Exp.put(y, u, u, o))
      +hp : TopLe(p, M) = pick.out.le(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(y, ok)), o, Cd.Exp.put(y, u, u, o), M, ho, exp.put.le(y, u, u, o, M, hu, hy, ho))
      +ht : Le(Nat.mul(16n, 1n+t), M) =
        Li.lin([t, Exp.s(x), Nat.max(1n+Exp.s(x), 2n+Exp.s(y)), M],
          [Li.Hy{16n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.v{2n}},
           Li.Hy{1n, Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}}, Li.Ex.v{3n}}],
          Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Ex.v{3n}, {==}, (hml, (hs0, {==})))
      +hx : Le(Nat.mul(16n, Nat.add(t, Exp.s(x))), M) =
        Li.lin([t, Exp.s(x), Nat.max(1n+Exp.s(x), 2n+Exp.s(y)), M],
          [Li.Hy{16n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.v{2n}},
           Li.Hy{1n, Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}}, Li.Ex.v{3n}}],
          Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.v{3n}, {==}, (hml, (hs0, {==})))
      pick.out.le(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, True{})), p, Cd.Exp.put(x, t, t, p), M, hp, exp.put.le(x, t, t, p, M, ht, hx, hp))
    case Nt.Exp.op{+op, +x, +y} +hs0:
      +u = Cd.Exp.next(x, True{}, t)
      +ok = Cd.Exp.ok2(x, True{}, t)
      +q = Cd.Calc.put(Cd.Op.calc(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u)), d, r)
      +hq : TopLe(q, M) = calc.put.le(Cd.Op.calc(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u)), d, r, M, hd, hr)
      +hml : Le(1n+Exp.s(x), Nat.max(1n+Exp.s(x), 2n+Exp.s(y))) = le.max.l(1n+Exp.s(x), 2n+Exp.s(y))
      +hmr : Le(2n+Exp.s(y), Nat.max(1n+Exp.s(x), 2n+Exp.s(y))) = le.max.r(1n+Exp.s(x), 2n+Exp.s(y))
      +hu1 : Le(u, 1n+t) = exp.next.le(x, True{}, t)
      +hu : Le(Nat.mul(16n, 1n+u), M) =
        Li.lin([t, u, Exp.s(y), Nat.max(1n+Exp.s(x), 2n+Exp.s(y)), M],
          [Li.Hy{16n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}},
           Li.Hy{16n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{2n}}, Li.Ex.v{3n}},
           Li.Hy{1n, Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{3n}}}, Li.Ex.v{4n}}],
          Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, Li.Ex.v{4n}, {==}, (hu1, (hmr, (hs0, {==}))))
      +hy : Le(Nat.mul(16n, Nat.add(u, Exp.s(y))), M) =
        Li.lin([t, u, Exp.s(y), Nat.max(1n+Exp.s(x), 2n+Exp.s(y)), M],
          [Li.Hy{16n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}},
           Li.Hy{16n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{2n}}, Li.Ex.v{3n}},
           Li.Hy{1n, Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{3n}}}, Li.Ex.v{4n}}],
          Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.v{4n}, {==}, (hu1, (hmr, (hs0, {==}))))
      +p = Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(y, ok)), q, Cd.Exp.put(y, u, u, q))
      +hp : TopLe(p, M) = pick.out.le(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(y, ok)), q, Cd.Exp.put(y, u, u, q), M, hq, exp.put.le(y, u, u, q, M, hu, hy, hq))
      +ht : Le(Nat.mul(16n, 1n+t), M) =
        Li.lin([t, Exp.s(x), Nat.max(1n+Exp.s(x), 2n+Exp.s(y)), M],
          [Li.Hy{16n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.v{2n}},
           Li.Hy{1n, Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}}, Li.Ex.v{3n}}],
          Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Ex.v{3n}, {==}, (hml, (hs0, {==})))
      +hx : Le(Nat.mul(16n, Nat.add(t, Exp.s(x))), M) =
        Li.lin([t, Exp.s(x), Nat.max(1n+Exp.s(x), 2n+Exp.s(y)), M],
          [Li.Hy{16n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.v{2n}},
           Li.Hy{1n, Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}}, Li.Ex.v{3n}}],
          Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.v{3n}, {==}, (hml, (hs0, {==})))
      pick.out.le(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, True{})), p, Cd.Exp.put(x, t, t, p), M, hp, exp.put.le(x, t, t, p, M, ht, hx, hp))
    case Nt.Exp.if{+op, +x, +y, +a, +b} +hs0:
      +sxy = Nat.max(1n+Exp.s(x), 2n+Exp.s(y))
      +sab = Nat.max(Exp.s(a), Exp.s(b))
      +sall = Nat.max(sxy, sab)
      +hxy : Le(sxy, sall) = le.max.l(sxy, sab)
      +hab : Le(sab, sall) = le.max.r(sxy, sab)
      +hsx : Le(1n+Exp.s(x), sall) = K.le.trans(1n+Exp.s(x), sxy, sall, le.max.l(1n+Exp.s(x), 2n+Exp.s(y)), hxy)
      +hsy : Le(2n+Exp.s(y), sall) = K.le.trans(2n+Exp.s(y), sxy, sall, le.max.r(1n+Exp.s(x), 2n+Exp.s(y)), hxy)
      +hsa : Le(Exp.s(a), sall) = K.le.trans(Exp.s(a), sab, sall, le.max.l(Exp.s(a), Exp.s(b)), hab)
      +hsb : Le(Exp.s(b), sall) = K.le.trans(Exp.s(b), sab, sall, le.max.r(Exp.s(a), Exp.s(b)), hab)
      +u = Cd.Exp.next(x, True{}, t)
      +ok = Cd.Exp.ok2(x, True{}, t)
      +m = Cd.Exp.put(b, d, t, r)
      +hm : TopLe(m, M) = exp.put.le(b, d, t, r, M, hd,
        Li.lin([t, Exp.s(b), sall, M], [Li.Hy{16n, Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}}, Li.Ex.v{3n}}],
          Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.v{3n}, {==}, (hsb, (hs0, {==}))), hr)
      +mg = Cd.Go(Cd.Out.count(r), m)
      +hmg : TopLe(mg, M) = out.ins.le(m, Cd.Instr{Ma.Op.go{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Far(Cd.Out.count(r), m)}, M, hm)
      +h = Cd.Exp.put(a, d, t, mg)
      +hh : TopLe(h, M) = exp.put.le(a, d, t, mg, M, hd,
        Li.lin([t, Exp.s(a), sall, M], [Li.Hy{16n, Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}}, Li.Ex.v{3n}}],
          Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.v{3n}, {==}, (hsa, (hs0, {==}))), hmg)
      +q = Cd.Steps.put(Cd.Test.steps(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u)), Cd.Out.count(h), Cd.Out.count(m), h)
      +hq : TopLe(q, M) = steps.put.le(Cd.Test.steps(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u)), Cd.Out.count(h), Cd.Out.count(m), h, M, hh)
      +hu1 : Le(u, 1n+t) = exp.next.le(x, True{}, t)
      +hu : Le(Nat.mul(16n, 1n+u), M) =
        Li.lin([t, u, Exp.s(y), sall, M],
          [Li.Hy{16n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}},
           Li.Hy{16n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{2n}}, Li.Ex.v{3n}},
           Li.Hy{1n, Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{3n}}}, Li.Ex.v{4n}}],
          Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, Li.Ex.v{4n}, {==}, (hu1, (hsy, (hs0, {==}))))
      +hy : Le(Nat.mul(16n, Nat.add(u, Exp.s(y))), M) =
        Li.lin([t, u, Exp.s(y), sall, M],
          [Li.Hy{16n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}},
           Li.Hy{16n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{2n}}, Li.Ex.v{3n}},
           Li.Hy{1n, Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{3n}}}, Li.Ex.v{4n}}],
          Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.v{4n}, {==}, (hu1, (hsy, (hs0, {==}))))
      +p = Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(y, ok)), q, Cd.Exp.put(y, u, u, q))
      +hp : TopLe(p, M) = pick.out.le(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(y, ok)), q, Cd.Exp.put(y, u, u, q), M, hq, exp.put.le(y, u, u, q, M, hu, hy, hq))
      +ht : Le(Nat.mul(16n, 1n+t), M) =
        Li.lin([t, Exp.s(x), sall, M], [Li.Hy{16n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}}, Li.Ex.v{3n}}],
          Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Ex.v{3n}, {==}, (hsx, (hs0, {==})))
      +hx : Le(Nat.mul(16n, Nat.add(t, Exp.s(x))), M) =
        Li.lin([t, Exp.s(x), sall, M], [Li.Hy{16n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}}, Li.Ex.v{3n}}],
          Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.v{3n}, {==}, (hsx, (hs0, {==})))
      pick.out.le(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, True{})), p, Cd.Exp.put(x, t, t, p), M, hp, exp.put.le(x, t, t, p, M, ht, hx, hp))

def exp.need.le(e: Nt.Exp, +ok: Bool, +t: Nat, +r: Cd.Out, +M: Nat,
  hs: Le(Nat.mul(16n, Nat.add(t, Exp.s(e))), M),
  +hr: TopLe(r, M)) -> TopLe(Cd.Exp.need(e, ok, t, r), M):
  match e hs:
    case Nt.Exp.loc{_} _:
      hr
    case Nt.Exp.imm{_} _:
      hr
    case Nt.Exp.reg{_} _:
      hr
    case Nt.Exp.load{+x, +i} +hs0:
      +ht : Le(Nat.mul(16n, 1n+t), M) =
        Li.lin([t, Exp.s(x), M], [Li.Hy{1n, Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}}, Li.Ex.v{2n}}],
          Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Ex.v{2n}, {==}, (hs0, {==}))
      pick.out.le(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(Nt.Exp.load{x, i}, ok)), r, Cd.Exp.put(Nt.Exp.load{x, i}, t, t, r), M, hr, exp.put.le(Nt.Exp.load{x, i}, t, t, r, M, ht, hs0, hr))
    case Nt.Exp.field{+k, +x, +i} +hs0:
      +ht : Le(Nat.mul(16n, 1n+t), M) =
        Li.lin([t, Exp.s(x), M], [Li.Hy{1n, Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}}, Li.Ex.v{2n}}],
          Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Ex.v{2n}, {==}, (hs0, {==}))
      exp.put.le(Nt.Exp.field{k, x, i}, t, t, r, M, ht, hs0, hr)
    case Nt.Exp.byte{+x, +y} +hs0:
      +hml : Le(1n+Exp.s(x), Nat.max(1n+Exp.s(x), 2n+Exp.s(y))) = le.max.l(1n+Exp.s(x), 2n+Exp.s(y))
      +ht : Le(Nat.mul(16n, 1n+t), M) =
        Li.lin([t, Exp.s(x), Nat.max(1n+Exp.s(x), 2n+Exp.s(y)), M],
          [Li.Hy{16n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.v{2n}},
           Li.Hy{1n, Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}}, Li.Ex.v{3n}}],
          Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Ex.v{3n}, {==}, (hml, (hs0, {==})))
      exp.put.le(Nt.Exp.byte{x, y}, t, t, r, M, ht, hs0, hr)
    case Nt.Exp.op{+op, +x, +y} +hs0:
      +hml : Le(1n+Exp.s(x), Nat.max(1n+Exp.s(x), 2n+Exp.s(y))) = le.max.l(1n+Exp.s(x), 2n+Exp.s(y))
      +ht : Le(Nat.mul(16n, 1n+t), M) =
        Li.lin([t, Exp.s(x), Nat.max(1n+Exp.s(x), 2n+Exp.s(y)), M],
          [Li.Hy{16n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.v{2n}},
           Li.Hy{1n, Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}}, Li.Ex.v{3n}}],
          Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Ex.v{3n}, {==}, (hml, (hs0, {==})))
      exp.put.le(Nt.Exp.op{op, x, y}, t, t, r, M, ht, hs0, hr)
    case Nt.Exp.if{+op, +x, +y, +a, +b} +hs0:
      +sxy = Nat.max(1n+Exp.s(x), 2n+Exp.s(y))
      +sab = Nat.max(Exp.s(a), Exp.s(b))
      +sall = Nat.max(sxy, sab)
      +hsx : Le(1n+Exp.s(x), sall) = K.le.trans(1n+Exp.s(x), sxy, sall, le.max.l(1n+Exp.s(x), 2n+Exp.s(y)), le.max.l(sxy, sab))
      +ht : Le(Nat.mul(16n, 1n+t), M) =
        Li.lin([t, Exp.s(x), sall, M],
          [Li.Hy{16n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}, Li.Ex.v{2n}},
           Li.Hy{1n, Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}}, Li.Ex.v{3n}}],
          Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Ex.v{3n}, {==}, (hsx, (hs0, {==})))
      exp.put.le(Nt.Exp.if{op, x, y, a, b}, t, t, r, M, ht, hs0, hr)

def AllS1(es: List<&2, Nt.Exp>) -> Data:
  match es:
    case Nil{}:
      Unit
    case Con{e, rest}:
      K.P2(Le(Exp.s(e), 1n), AllS1(rest))

def all.s1.app(as: List<&2, Nt.Exp>, +bs: List<&2, Nt.Exp>, ha: AllS1(as), hb: AllS1(bs)) -> AllS1(List.append(&2, Nt.Exp, as, bs)):
  match as ha:
    case Nil{} _:
      hb
    case Con{_, +rest} hp:
      (h1, hr) = hp
      (h1, all.s1.app(rest, bs, hr, hb))

def exp.need.s1(+e: Nt.Exp, +ok: Bool, +t: Nat, +r: Cd.Out, +M: Nat,
  he: Le(Exp.s(e), 1n),
  ht: Le(Nat.mul(16n, 1n+t), M),
  hr: TopLe(r, M)) -> TopLe(Cd.Exp.need(e, ok, t, r), M):
  exp.need.le(e, ok, t, r, M,
    Li.lin([t, Exp.s(e), M],
      [Li.Hy{16n, Li.Ex.v{1n}, Li.Ex.k{1n}}, Li.Hy{1n, Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Ex.v{2n}}],
      Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.v{2n}, {==}, (he, (ht, {==}))), hr)

def args.one.le(+one: Ma.Op, +x: Nt.Exp, +i: Nat, +t: Nat, +r: Cd.Out, +M: Nat,
  hx: Le(Exp.s(x), 1n), ht: Le(Nat.mul(16n, 1n+t), M), hr: TopLe(r, M)) -> TopLe(Cd.Args.one(one, x, i, t, r), M):
  exp.need.s1(x, True{}, t, Cd.Put(one, Cd.Exp.ref(x, True{}, t), Cd.Ref.any{}, i, r), M, hx, ht,
    out.ins.le(r, Cd.Instr{one, Cd.Exp.ref(x, True{}, t), Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(i)}}, M, hr))

def args.two.le(+two: Ma.Op, +x: Nt.Exp, +y: Nt.Exp, +i: Nat, +t: Nat, +r: Cd.Out, +M: Nat,
  hx: Le(Exp.s(x), 1n), hy: Le(Exp.s(y), 1n), +ht: Le(Nat.mul(16n, 2n+t), M), hr: TopLe(r, M)) -> TopLe(Cd.Args.two(two, x, y, i, t, r), M):
  +u = Cd.Exp.next(x, True{}, t)
  +ok = Cd.Exp.ok2(x, True{}, t)
  +hu1 : Le(u, 1n+t) = exp.next.le(x, True{}, t)
  +ht1 : Le(Nat.mul(16n, 1n+t), M) =
    Li.lin([t, M], [Li.Hy{1n, Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}}, Li.Ex.v{1n}}],
      Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Ex.v{1n}, {==}, (ht, {==}))
  +hu : Le(Nat.mul(16n, 1n+u), M) =
    Li.lin([t, u, M], [Li.Hy{16n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Hy{1n, Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}}, Li.Ex.v{2n}}],
      Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, Li.Ex.v{2n}, {==}, (hu1, (ht, {==})))
  exp.need.s1(x, True{}, t, Cd.Exp.need(y, ok, u, Cd.Put(two, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), i, r)), M, hx, ht1,
    exp.need.s1(y, ok, u, Cd.Put(two, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), i, r), M, hy, hu,
      out.ins.le(r, Cd.Instr{two, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), 0, Cd.Word32.k{U32.from_nat(i)}}, M, hr)))

def jump.put.le(es: List<&2, Nt.Exp>, +f: Cd.Word32, +i: Nat, +t: Nat, +r: Cd.Out, +M: Nat,
  hes: AllS1(es), +ht: Le(Nat.mul(16n, 2n+t), M), hr: TopLe(r, M)) -> TopLe(Cd.Jump.put(es, f, i, t, r), M):
  match es hes:
    case Nil{} _:
      out.ins.le(r, Cd.Instr{Ma.Op.jump{}, Cd.Ref.any{}, Cd.Ref.any{}, U32.from_nat(0n), f}, M, hr)
    case Con{+x, Nil{}} hp:
      (hx, _) = hp
      +ht1 : Le(Nat.mul(16n, 1n+t), M) =
        Li.lin([t, M], [Li.Hy{1n, Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}}, Li.Ex.v{1n}}],
          Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Ex.v{1n}, {==}, (ht, {==}))
      exp.need.s1(x, False{}, t, Cd.Last(Ma.Op.jump_one{}, Cd.Exp.ref(x, False{}, t), Cd.Ref.any{}, i, f, r), M, hx, ht1,
        out.ins.le(r, Cd.Instr{Ma.Op.jump_one{}, Cd.Exp.ref(x, False{}, t), Cd.Ref.any{}, U32.from_nat(i), f}, M, hr))
    case Con{+x, Con{+y, Nil{}}} hp:
      (hx, hyu) = hp
      (hy, _) = hyu
      +u = Cd.Exp.next(x, False{}, t)
      +hu1 : Le(u, 1n+t) = exp.next.le(x, False{}, t)
      +ht1 : Le(Nat.mul(16n, 1n+t), M) =
        Li.lin([t, M], [Li.Hy{1n, Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}}, Li.Ex.v{1n}}],
          Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Ex.v{1n}, {==}, (ht, {==}))
      +hu : Le(Nat.mul(16n, 1n+u), M) =
        Li.lin([t, u, M], [Li.Hy{16n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Hy{1n, Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}}, Li.Ex.v{2n}}],
          Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, Li.Ex.v{2n}, {==}, (hu1, (ht, {==})))
      exp.need.s1(x, False{}, t, Cd.Exp.need(y, False{}, u, Cd.Last(Ma.Op.jump_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), i, f, r)), M, hx, ht1,
        exp.need.s1(y, False{}, u, Cd.Last(Ma.Op.jump_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), i, f, r), M, hy, hu,
          out.ins.le(r, Cd.Instr{Ma.Op.jump_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), U32.from_nat(i), f}, M, hr)))
    case Con{+x, Con{+y, Con{+z, +rest}}} hp:
      (hx, hp2) = hp
      (hy, hzr) = hp2
      args.two.le(Ma.Op.arg_two{}, x, y, i, t, Cd.Jump.put(Con{z, rest}, f, 2n+i, t, r), M, hx, hy, ht,
        jump.put.le(Con{z, rest}, f, 2n+i, t, r, M, hzr, ht, hr))

def goto.put.le(es: List<&2, Nt.Exp>, +g: Nt.Exp, +n: Cd.Word32, +i: Nat, +t: Nat, +r: Cd.Out, +M: Nat,
  +hg: Le(Exp.s(g), 2n), hes: AllS1(es), +ht: Le(Nat.mul(16n, 2n+t), M), hr: TopLe(r, M)) -> TopLe(Cd.Goto.put(es, g, n, i, t, r), M):
  match es hes:
    case Nil{} _:
      exp.need.le(g, False{}, t, Cd.Last(Ma.Op.goto{}, Cd.Exp.ref(g, False{}, t), Cd.Ref.any{}, 0n, n, r), M,
        Li.lin([t, Exp.s(g), M], [Li.Hy{16n, Li.Ex.v{1n}, Li.Ex.k{2n}}, Li.Hy{1n, Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}}, Li.Ex.v{2n}}],
          Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.v{2n}, {==}, (hg, (ht, {==}))),
        out.ins.le(r, Cd.Instr{Ma.Op.goto{}, Cd.Exp.ref(g, False{}, t), Cd.Ref.any{}, U32.from_nat(0n), n}, M, hr))
    case Con{+y, Nil{}} hp:
      (hy, _) = hp
      +u = Cd.Exp.next(g, False{}, t)
      +hu1 : Le(u, 1n+t) = exp.next.le(g, False{}, t)
      +hu : Le(Nat.mul(16n, 1n+u), M) =
        Li.lin([t, u, M], [Li.Hy{16n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Hy{1n, Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}}, Li.Ex.v{2n}}],
          Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, Li.Ex.v{2n}, {==}, (hu1, (ht, {==})))
      exp.need.le(g, False{}, t, Cd.Exp.need(y, False{}, u, Cd.Last(Ma.Op.goto_one{}, Cd.Exp.ref(g, False{}, t), Cd.Exp.ref(y, False{}, u), i, n, r)), M,
        Li.lin([t, Exp.s(g), M], [Li.Hy{16n, Li.Ex.v{1n}, Li.Ex.k{2n}}, Li.Hy{1n, Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}}, Li.Ex.v{2n}}],
          Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.v{2n}, {==}, (hg, (ht, {==}))),
        exp.need.s1(y, False{}, u, Cd.Last(Ma.Op.goto_one{}, Cd.Exp.ref(g, False{}, t), Cd.Exp.ref(y, False{}, u), i, n, r), M, hy, hu,
          out.ins.le(r, Cd.Instr{Ma.Op.goto_one{}, Cd.Exp.ref(g, False{}, t), Cd.Exp.ref(y, False{}, u), U32.from_nat(i), n}, M, hr)))
    case Con{+x, Con{+y, Nil{}}} hp:
      (hx, hyu) = hp
      (hy, _) = hyu
      +ht1 : Le(Nat.mul(16n, 1n+t), M) =
        Li.lin([t, M], [Li.Hy{1n, Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}}, Li.Ex.v{1n}}],
          Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Ex.v{1n}, {==}, (ht, {==}))
      args.one.le(Ma.Op.arg{}, x, i, t, Cd.Goto.put([y], g, n, 1n+i, t, r), M, hx, ht1,
        goto.put.le([y], g, n, 1n+i, t, r, M, hg, (hy, Unit{}), ht, hr))
    case Con{+x, Con{+y, Con{+z, +rest}}} hp:
      (hx, hp2) = hp
      (hy, hzr) = hp2
      args.two.le(Ma.Op.arg_two{}, x, y, i, t, Cd.Goto.put(Con{z, rest}, g, n, 2n+i, t, r), M, hx, hy, ht,
        goto.put.le(Con{z, rest}, g, n, 2n+i, t, r, M, hg, hzr, ht, hr))

def call.put.le(es: List<&2, Nt.Exp>, +f: Cd.Ref, +d: Nat, +i: Nat, +t: Nat, +r: Cd.Out, +M: Nat,
  hes: AllS1(es), +hd: Le(Nat.mul(16n, 1n+d), M), +ht: Le(Nat.mul(16n, 2n+t), M), hr: TopLe(r, M)) -> TopLe(Cd.Call.put(es, f, d, i, t, r), M):
  match es hes:
    case Nil{} _:
      +l = Cd.Last(Ma.Op.call{}, Cd.Ref.any{}, f, 0n, Cd.Word32.k{U32.from_nat(d)}, r)
      %Equal.sym(Nat, Out.top(Cd.Out.uses(l, d)), Nat.max(1n+d, Out.top(l)), out.uses.top(l, d)) : Le(Nat.mul(16n, _), M)
      mul.max.le(1n+d, Out.top(l), M, hd, out.ins.le(r, Cd.Instr{Ma.Op.call{}, Cd.Ref.any{}, f, U32.from_nat(0n), Cd.Word32.k{U32.from_nat(d)}}, M, hr))
    case Con{+x, Nil{}} hp:
      (hx, _) = hp
      +l = Cd.Last(Ma.Op.call_one{}, Cd.Exp.ref(x, False{}, t), f, i, Cd.Word32.k{U32.from_nat(d)}, r)
      +ht1 : Le(Nat.mul(16n, 1n+t), M) =
        Li.lin([t, M], [Li.Hy{1n, Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}}, Li.Ex.v{1n}}],
          Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Ex.v{1n}, {==}, (ht, {==}))
      +hl : TopLe(Cd.Out.uses(l, d), M) =
        (%Equal.sym(Nat, Out.top(Cd.Out.uses(l, d)), Nat.max(1n+d, Out.top(l)), out.uses.top(l, d)) : Le(Nat.mul(16n, _), M);
         mul.max.le(1n+d, Out.top(l), M, hd, out.ins.le(r, Cd.Instr{Ma.Op.call_one{}, Cd.Exp.ref(x, False{}, t), f, U32.from_nat(i), Cd.Word32.k{U32.from_nat(d)}}, M, hr)))
      exp.need.s1(x, False{}, t, Cd.Out.uses(l, d), M, hx, ht1, hl)
    case Con{+x, Con{+y, Nil{}}} hp:
      (hx, hyu) = hp
      (hy, _) = hyu
      +ht1 : Le(Nat.mul(16n, 1n+t), M) =
        Li.lin([t, M], [Li.Hy{1n, Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}}, Li.Ex.v{1n}}],
          Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Ex.v{1n}, {==}, (ht, {==}))
      args.one.le(Ma.Op.call_arg{}, x, i, t, Cd.Call.put([y], f, d, 1n+i, t, r), M, hx, ht1,
        call.put.le([y], f, d, 1n+i, t, r, M, (hy, Unit{}), hd, ht, hr))
    case Con{+x, Con{+y, Con{+z, +rest}}} hp:
      (hx, hp2) = hp
      (hy, hzr) = hp2
      args.two.le(Ma.Op.call_arg_two{}, x, y, i, t, Cd.Call.put(Con{z, rest}, f, d, 2n+i, t, r), M, hx, hy, ht,
        call.put.le(Con{z, rest}, f, d, 2n+i, t, r, M, hzr, hd, ht, hr))

def fields.put.le(es: List<&2, Nt.Exp>, +i: Nat, +t: Nat, +r: Cd.Out, +M: Nat, hr: TopLe(r, M)) -> TopLe(Cd.Fields.put(es, i, t, r), M):
  match es:
    case Nil{}:
      hr
    case Con{+x, Nil{}}:
      out.ins.le(r, Cd.Instr{Ma.Op.cell{}, Cd.Exp.ref(x, False{}, t), Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(i)}}, M, hr)
    case Con{+x, Con{+y, +rest}}:
      +u = Cd.Exp.next(x, False{}, t)
      +v = Cd.Exp.next(y, False{}, u)
      out.ins.le(Cd.Fields.put(rest, 2n+i, v, r), Cd.Instr{Ma.Op.cell_two{}, Cd.Exp.ref(x, False{}, t), Cd.Exp.ref(y, False{}, u), 0, Cd.Word32.k{U32.from_nat(i)}}, M,
        fields.put.le(rest, 2n+i, v, r, M, hr))

def exps.need.le(es: List<&2, Nt.Exp>, +t: Nat, +r: Cd.Out, +M: Nat,
  hes: AllS1(es), hlen: Le(Nat.mul(16n, Nat.add(t, List.length(&2, Nt.Exp, es))), M), hr: TopLe(r, M)) -> TopLe(Cd.Exps.need(es, t, r), M):
  match es hes hlen:
    case Nil{} _ _:
      hr
    case Con{+e, +rest} hp +hl:
      (he, hrest) = hp
      +u = Cd.Exp.next(e, False{}, t)
      +hu1 : Le(u, 1n+t) = exp.next.le(e, False{}, t)
      +ht1 : Le(Nat.mul(16n, 1n+t), M) =
        Li.lin([t, List.length(&2, Nt.Exp, rest), M],
          [Li.Hy{1n, Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}}, Li.Ex.v{2n}}],
          Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Ex.v{2n}, {==}, (hl, {==}))
      +hul : Le(Nat.mul(16n, Nat.add(u, List.length(&2, Nt.Exp, rest))), M) =
        Li.lin([t, u, List.length(&2, Nt.Exp, rest), M],
          [Li.Hy{16n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}},
           Li.Hy{1n, Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}}}, Li.Ex.v{3n}}],
          Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.v{3n}, {==}, (hu1, (hl, {==})))
      exp.need.s1(e, False{}, t, Cd.Exps.need(rest, u, r), M, he, ht1, exps.need.le(rest, u, r, M, hrest, hul, hr))

def cell.fields.two(+x: Nt.Exp, +y: Nt.Exp, +n: Nat, +r: Cd.Out, +M: Nat,
  hx: Le(Exp.s(x), 1n), hy: Le(Exp.s(y), 1n), +hl: Le(Nat.mul(16n, Nat.add(n, 2n)), M), hr: TopLe(r, M)) ->
  TopLe(Cd.Exp.need(x, True{}, n, Cd.Exp.need(y, Cd.Exp.ok2(x, True{}, n), Cd.Exp.next(x, True{}, n),
    Cd.Put(Ma.Op.cell_two{}, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, n), Cd.Exp.next(x, True{}, n)), 0n, r))), M):
  +u = Cd.Exp.next(x, True{}, n)
  +ok = Cd.Exp.ok2(x, True{}, n)
  +hu1 : Le(u, 1n+n) = exp.next.le(x, True{}, n)
  +hn1 : Le(Nat.mul(16n, 1n+n), M) =
    Li.lin([n, M], [Li.Hy{1n, Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}}, Li.Ex.v{1n}}],
      Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Ex.v{1n}, {==}, (hl, {==}))
  +hu : Le(Nat.mul(16n, 1n+u), M) =
    Li.lin([n, u, M], [Li.Hy{16n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Hy{1n, Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}}, Li.Ex.v{2n}}],
      Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, Li.Ex.v{2n}, {==}, (hu1, (hl, {==})))
  +p = Cd.Put(Ma.Op.cell_two{}, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(y, ok, u), 0n, r)
  +hp : TopLe(p, M) = out.ins.le(r, Cd.Instr{Ma.Op.cell_two{}, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(y, ok, u), 0, Cd.Word32.k{U32.from_nat(0n)}}, M, hr)
  exp.need.s1(x, True{}, n, Cd.Exp.need(y, ok, u, p), M, hx, hn1, exp.need.s1(y, ok, u, p, M, hy, hu, hp))

def cell.fields.le(t: Nt.Cell, es: List<&2, Nt.Exp>, +n: Nat, +r: Cd.Out, +M: Nat,
  hes: AllS1(es), hlen: Le(Nat.mul(16n, Nat.add(n, List.length(&2, Nt.Exp, es))), M), hr: TopLe(r, M)) -> TopLe(Cd.Cell.fields(t, es, n, r), M):
  match t es hes hlen:
    case Nt.Cell.pair{Bk.Quan.Q0{}} Con{+x, Con{+y, Nil{}}} hp +hl:
      (hx, hyu) = hp
      (hy, _) = hyu
      +u = Cd.Exp.next(x, False{}, n)
      +hu1 : Le(u, 1n+n) = exp.next.le(x, False{}, n)
      +hn1 : Le(Nat.mul(16n, 1n+n), M) =
        Li.lin([n, M], [Li.Hy{1n, Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}}, Li.Ex.v{1n}}],
          Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Ex.v{1n}, {==}, (hl, {==}))
      +hu : Le(Nat.mul(16n, 1n+u), M) =
        Li.lin([n, u, M], [Li.Hy{16n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Hy{1n, Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}}, Li.Ex.v{2n}}],
          Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, Li.Ex.v{2n}, {==}, (hu1, (hl, {==})))
      +p1 = Cd.Put(Ma.Op.store{}, Cd.Ref.reg{8}, Cd.Exp.ref(x, False{}, n), 0n, r)
      +hp1 : TopLe(p1, M) = out.ins.le(r, Cd.Instr{Ma.Op.store{}, Cd.Ref.reg{8}, Cd.Exp.ref(x, False{}, n), 0, Cd.Word32.k{U32.from_nat(0n)}}, M, hr)
      +p2 = Cd.Put(Ma.Op.cell{}, Cd.Exp.ref(y, True{}, u), Cd.Ref.any{}, 1n, p1)
      +hp2 : TopLe(p2, M) = out.ins.le(p1, Cd.Instr{Ma.Op.cell{}, Cd.Exp.ref(y, True{}, u), Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(1n)}}, M, hp1)
      exp.need.s1(x, False{}, n, Cd.Exp.need(y, True{}, u, p2), M, hx, hn1, exp.need.s1(y, True{}, u, p2, M, hy, hu, hp2))
    case Nt.Cell.pair{Bk.Quan.Q1{}} Con{+x, Con{+y, Nil{}}} hp hl:
      (hx, hyu) = hp
      (hy, _) = hyu
      cell.fields.two(x, y, n, r, M, hx, hy, hl, hr)
    case Nt.Cell.pair{Bk.Quan.Q2{}} Con{+x, Con{+y, Nil{}}} hp hl:
      (hx, hyu) = hp
      (hy, _) = hyu
      cell.fields.two(x, y, n, r, M, hx, hy, hl, hr)
    case Nt.Cell.ctor{_, _} Con{+x, Con{+y, Nil{}}} hp hl:
      (hx, hyu) = hp
      (hy, _) = hyu
      cell.fields.two(x, y, n, r, M, hx, hy, hl, hr)
    case Nt.Cell.con{} Con{+x, Con{+y, Nil{}}} hp hl:
      (hx, hyu) = hp
      (hy, _) = hyu
      cell.fields.two(x, y, n, r, M, hx, hy, hl, hr)
    case Nt.Cell.fun{} Con{+x, Con{+y, Nil{}}} hp hl:
      (hx, hyu) = hp
      (hy, _) = hyu
      cell.fields.two(x, y, n, r, M, hx, hy, hl, hr)
    case Nt.Cell.exp{} Con{+x, Con{+y, Nil{}}} hp hl:
      (hx, hyu) = hp
      (hy, _) = hyu
      cell.fields.two(x, y, n, r, M, hx, hy, hl, hr)
    case Nt.Cell.frame{} Con{+x, Con{+y, Nil{}}} hp hl:
      (hx, hyu) = hp
      (hy, _) = hyu
      cell.fields.two(x, y, n, r, M, hx, hy, hl, hr)
    case _ Nil{} _ _:
      hr
    case _ Con{+x, Nil{}} hes0 hl:
      exps.need.le([x], n, Cd.Fields.put([x], 0n, n, r), M, hes0, hl, fields.put.le([x], 0n, n, r, M, hr))
    case _ Con{+x, Con{+y, Con{+z, +rest}}} hes0 hl:
      +es0 = {Con{x, Con{y, Con{z, rest}}} : List<&2, Nt.Exp>}
      exps.need.le(es0, n, Cd.Fields.put(es0, 0n, n, r), M, hes0, hl, fields.put.le(es0, 0n, n, r, M, hr))

def cell.put.le(+t: Nt.Cell, +es: List<&2, Nt.Exp>, +n: Nat, +r: Cd.Out, +M: Nat,
  hes: AllS1(es), hn1: Le(Nat.mul(16n, 1n+n), M), hlen: Le(Nat.mul(16n, Nat.add(n, List.length(&2, Nt.Exp, es))), M), hr: TopLe(r, M)) -> TopLe(Cd.Cell.put(t, es, n, r), M):
  +g = Cd.Give(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(t), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(List.length(&2, Nt.Exp, es))}, Cd.Ptr.high(t, False{}, True{})}, n, r)
  +hg : TopLe(g, M) = give.le(Ma.Op.new{}, Cd.Const(Cd.Cell.asks(t), 0), Cd.Ref.const{Cd.Word32.k{Cd.Low8(List.length(&2, Nt.Exp, es))}, Cd.Ptr.high(t, False{}, True{})}, n, r, M, hn1, hr)
  cell.fields.le(t, es, n, g, M, hes, hlen, hg)

# Helper for Nt.Ins.if with arbitrary Exp.s(x) <= sx, Exp.s(y) == 0
def ins.if.any(+o: Nt.Test, +x: Nt.Exp, +a: Nt.Ins, +b: Nt.Ins, +n: Nat, +r: Cd.Out, +M: Nat,
  hx: Le(Nat.mul(16n, Nat.add(n, Exp.s(x))), M),
  ha: @+r2: Cd.Out -> TopLe(r2, M) -> TopLe(Cd.Ins.code(a, n, r2), M),
  hb: TopLe(Cd.Ins.code(b, n, r), M)) ->
  TopLe(Cd.Ins.code(Nt.Ins.if{o, x, Sl.Exp.any(), a, b}, n, r), M):
  +u = Cd.Exp.next(x, True{}, n)
  +ok = Cd.Exp.ok2(x, True{}, n)
  +m = Cd.Ins.code(b, n, r)
  +h = Cd.Ins.code(a, n, m)
  +hh : TopLe(h, M) = ha(m, hb)
  +hst : TopLe(Cd.Steps.put(Cd.Test.steps(o, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(Sl.Exp.any(), ok, u)), Cd.Out.count(h), Cd.Out.count(m), h), M) =
    steps.put.le(Cd.Test.steps(o, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(Sl.Exp.any(), ok, u)), Cd.Out.count(h), Cd.Out.count(m), h, M, hh)
  exp.need.le(x, True{}, n, Cd.Steps.put(Cd.Test.steps(o, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(Sl.Exp.any(), ok, u)), Cd.Out.count(h), Cd.Out.count(m), h), M, hx, hst)

def ins.fix.any(+o: Nt.Test, +x: Nt.Exp, +a: Nt.Exp, +f: Nat, +es: List<&2, Nt.Exp>, +d: Nt.Ins, +n: Nat, +r: Cd.Out, +M: Nat,
  hx: Le(Exp.s(x), 1n), ha: Le(Exp.s(a), 1n), hes: AllS1(es),
  +hn2: Le(Nat.mul(16n, 2n+n), M),
  hd: TopLe(Cd.Ins.code(d, 1n+n, r), M)) ->
  TopLe(Cd.Ins.code(Nt.Ins.fix{o, x, Sl.Exp.any(), a, f, es, d}, n, r), M):
  +u = Cd.Exp.next(x, True{}, n)
  +ok = Cd.Exp.ok2(x, True{}, n)
  +q = Cd.Ins.code(d, 1n+n, r)
  +hn1 : Le(Nat.mul(16n, 1n+n), M) =
    Li.lin([n, M], [Li.Hy{1n, Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}}, Li.Ex.v{1n}}],
      Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Ex.v{1n}, {==}, (hn2, {==}))
  +p1 = Cd.Put(Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0n, q)
  +hp1 : TopLe(p1, M) = out.ins.le(q, Cd.Instr{Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(0n)}}, M, hd)
  +t1 = Cd.Test(Ma.Op.eq{}, Cd.Ref.local{n}, Cd.None64(), Cd.Out.count(q), p1)
  +ht1 : TopLe(t1, M) = out.ins.le(p1, Cd.Instr{Ma.Op.eq{}, Cd.Ref.local{n}, Cd.None64(), 0, Cd.Far(Cd.Out.count(q), p1)}, M, hp1)
  +m = Cd.Call.put(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{f}}, Cd.Word32.k{0}}, n, 0n, n, t1)
  +hm : TopLe(m, M) = call.put.le(es, Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{f}}, Cd.Word32.k{0}}, n, 0n, n, t1, M, hes, hn1, hn2, ht1)
  +mg = Cd.Go(Cd.Out.count(q), m)
  +hmg : TopLe(mg, M) = out.ins.le(m, Cd.Instr{Ma.Op.go{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Far(Cd.Out.count(q), m)}, M, hm)
  +h = Cd.Exp.put(a, n, n, mg)
  +hh : TopLe(h, M) = exp.put.le(a, n, n, mg, M, hn1,
    Li.lin([n, Exp.s(a), M], [Li.Hy{16n, Li.Ex.v{1n}, Li.Ex.k{1n}}, Li.Hy{1n, Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Ex.v{2n}}],
      Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.v{2n}, {==}, (ha, (hn1, {==}))), hmg)
  +hst : TopLe(Cd.Steps.put(Cd.Test.steps(o, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(Sl.Exp.any(), ok, u)), Cd.Out.count(h), Cd.Out.count(m), h), M) =
    steps.put.le(Cd.Test.steps(o, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(Sl.Exp.any(), ok, u)), Cd.Out.count(h), Cd.Out.count(m), h, M, hh)
  exp.need.s1(x, True{}, n, Cd.Steps.put(Cd.Test.steps(o, Cd.Exp.ref(x, True{}, n), Cd.Exp.ref(Sl.Exp.any(), ok, u)), Cd.Out.count(h), Cd.Out.count(m), h), M, hx, hn1, hst)

# Section 3: Select Env and instruction bounds
# --------------------------------------------

def Env.n(env: Sl.Env) -> Nat:
  match env:
    case Sl.Env{n, _}:
      n

def EnvS(env: Sl.Env) -> Data:
  match env:
    case Sl.Env{_, es}:
      AllS1(es)

def MaybeS1(m: Maybe<&2, Nt.Exp>) -> Data:
  match m:
    case Some{e}:
      Le(Exp.s(e), 1n)
    case None{}:
      Unit

def exp.or.s1(m: Maybe<&2, Nt.Exp>, h: MaybeS1(m)) -> Le(Exp.s(Sl.Exp.or(m)), 1n):
  match m h:
    case Some{_} he:
      he
    case None{} _:
      {==}

def list.get.s1(es: List<&2, Nt.Exp>, i: Nat, hes: AllS1(es)) -> MaybeS1(List.get(&2, Nt.Exp, es, i)):
  match es i hes:
    case Nil{} _ _:
      Unit{}
    case Con{_, _} 0n hp:
      (h1, _) = hp
      h1
    case Con{_, +rest} 1n+(+j) hp:
      (_, hr) = hp
      list.get.s1(rest, j, hr)

def env.at.s1(env: Sl.Env, +i: Nat, h: EnvS(env)) -> Le(Exp.s(Sl.Env.at(env, i)), 1n):
  match env h:
    case Sl.Env{+n, +es} hes:
      exp.or.s1(List.get(&2, Nt.Exp, es, Nat.sub(n, 1n+i)), list.get.s1(es, Nat.sub(n, 1n+i), hes))

def atom.exp.s1(+env: Sl.Env, a: Fl.Atom, h: EnvS(env)) -> Le(Exp.s(Sl.Atom.exp(env, a)), 1n):
  match a:
    case Fl.Atom.loc{+i}:
      env.at.s1(env, i, h)
    case Fl.Atom.imm{_}:
      {==}

def atom.exps.s1(+env: Sl.Env, as: List<&2, Fl.Atom>, +h: EnvS(env)) -> AllS1(Sl.Atom.exps(env, as)):
  match as:
    case Nil{}:
      Unit{}
    case Con{+a, +rest}:
      (atom.exp.s1(env, a, h), atom.exps.s1(env, rest, h))

def atom.exps.len(+env: Sl.Env, as: List<&2, Fl.Atom>) -> {List.length(&2, Nt.Exp, Sl.Atom.exps(env, as)) == List.length(&2, Fl.Atom, as) : Nat}:
  match as:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, x => 1n+x, List.length(&2, Nt.Exp, Sl.Atom.exps(env, rest)), List.length(&2, Fl.Atom, rest), atom.exps.len(env, rest))

def env.snoc.s1(env: Sl.Env, +e: Nt.Exp, h: EnvS(env), he: Le(Exp.s(e), 1n)) -> EnvS(Sl.Env.snoc(env, e)):
  match env h:
    case Sl.Env{_, _} hes:
      (he, hes)

def env.snoc.n(env: Sl.Env, +e: Nt.Exp) -> {Env.n(Sl.Env.snoc(env, e)) == 1n+Env.n(env) : Nat}:
  match env:
    case Sl.Env{_, _}:
      {==}

def env.with.s1(es: List<&2, Nt.Exp>, +env: Sl.Env, hes: AllS1(es), h: EnvS(env)) -> EnvS(Sl.Env.with(es, env)):
  match es hes:
    case Nil{} _:
      h
    case Con{+e, +rest} hp:
      (h1, hr) = hp
      env.with.s1(rest, Sl.Env.snoc(env, e), hr, env.snoc.s1(env, e, h, h1))

def env.with.n(es: List<&2, Nt.Exp>, +env: Sl.Env) -> {Env.n(Sl.Env.with(es, env)) == Nat.add(List.length(&2, Nt.Exp, es), Env.n(env)) : Nat}:
  match es:
    case Nil{}:
      {==}
    case Con{+e, +rest}:
      Equal.trans(Nat, Env.n(Sl.Env.with(rest, Sl.Env.snoc(env, e))), Nat.add(List.length(&2, Nt.Exp, rest), Env.n(Sl.Env.snoc(env, e))), 1n+Nat.add(List.length(&2, Nt.Exp, rest), Env.n(env)),
        env.with.n(rest, Sl.Env.snoc(env, e)),
        (%Equal.sym(Nat, Env.n(Sl.Env.snoc(env, e)), 1n+Env.n(env), env.snoc.n(env, e)) : {Nat.add(List.length(&2, Nt.Exp, rest), _) == 1n+Nat.add(List.length(&2, Nt.Exp, rest), Env.n(env)) : Nat};
         K.add.succ(List.length(&2, Nt.Exp, rest), Env.n(env))))

def exp.locs.s1(n: Nat, +i: Nat, +es: List<&2, Nt.Exp>, hes: AllS1(es)) -> AllS1(Sl.Exp.locs(n, i, es)):
  match n:
    case 0n:
      hes
    case 1n+p:
      ({==}, exp.locs.s1(p, 1n+i, es, hes))

def exp.locs.len(n: Nat, +i: Nat, +es: List<&2, Nt.Exp>) -> {List.length(&2, Nt.Exp, Sl.Exp.locs(n, i, es)) == Nat.add(n, List.length(&2, Nt.Exp, es)) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, x => 1n+x, List.length(&2, Nt.Exp, Sl.Exp.locs(p, 1n+i, es)), Nat.add(p, List.length(&2, Nt.Exp, es)), exp.locs.len(p, 1n+i, es))

def exp.loads.s1(n: Nat, +l: Nat, +i: Nat) -> AllS1(Sl.Exp.loads(n, l, i)):
  match n:
    case 0n:
      Unit{}
    case 1n+p:
      ({==}, exp.loads.s1(p, l, 1n+i))

def exp.loads.len(n: Nat, +l: Nat, +i: Nat) -> {List.length(&2, Nt.Exp, Sl.Exp.loads(n, l, i)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, x => 1n+x, List.length(&2, Nt.Exp, Sl.Exp.loads(p, l, 1n+i)), p, exp.loads.len(p, l, 1n+i))

def held.env.s1(n: Nat, +x: Nt.Exp, +l: Nat, +i: Nat, hx: Le(Exp.s(x), 1n)) -> AllS1(Sl.Held.env(n, x, l, i)):
  match n:
    case 0n:
      Unit{}
    case 1n+p:
      (hx, exp.loads.s1(p, l, i))

def held.env.len(n: Nat, +x: Nt.Exp, +l: Nat, +i: Nat) -> {List.length(&2, Nt.Exp, Sl.Held.env(n, x, l, i)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, Nt.Exp, Sl.Exp.loads(p, l, i)), p, exp.loads.len(p, l, i))

def sub.same(n: Nat) -> {Nat.sub(n, n) == 0n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      sub.same(p)

def env.snoc.at.top(env: Sl.Env, +e: Nt.Exp, +n: Nat, hn: {Env.n(env) == n : Nat}) ->
  {Sl.Env.at(Sl.Env.snoc(env, e), n) == e : Nt.Exp}:
  match env hn:
    case Sl.Env{+m, +es} hm:
      %Equal.sym(Nat, m, n, hm) : {Sl.Exp.or(List.get(&2, Nt.Exp, Con{e, es}, Nat.sub(1n+_, 1n+n))) == e : Nt.Exp}
      %Equal.sym(Nat, Nat.sub(n, n), 0n, sub.same(n)) : {Sl.Exp.or(List.get(&2, Nt.Exp, Con{e, es}, _)) == e : Nt.Exp}
      {==}

def exp.code.s2(+e: Nt.Exp, +he: Le(Exp.s(e), 1n)) -> Le(Exp.s(Sl.Exp.code(e)), 2n):
  max.le(Nat.max(1n+Exp.s(e), 2n), Nat.max(1n+Exp.s(e), Exp.s(e)), 2n,
    max.le(1n+Exp.s(e), 2n, 2n, he, {==}),
    max.le(1n+Exp.s(e), Exp.s(e), 2n, he, K.le.trans(Exp.s(e), 1n, 2n, he, {==})))

def exp.seen.s3(t: Sl.Tree, +l: Nat) -> Le(Exp.s(Sl.Exp.seen(t, Nt.Exp.loc{l})), 3n):
  match t:
    case Sl.Tree.none{}:
      {==}
    case Sl.Tree.leaf{}:
      {==}
    case Sl.Tree.node{}:
      {==}

def ins.stuck.le(+n: Nat, +r: Cd.Out, +M: Nat, hr: TopLe(r, M)) -> TopLe(Cd.Ins.code(Sl.Ins.stuck(), n, r), M):
  out.ins.le(r, Cd.Instr{Ma.Op.return{}, Cd.Wd.ref(Nt.Status.none()), Cd.Ref.any{}, 0, Cd.Word32.k{U32.from_nat(0n)}}, M, hr)

def ins.give.le(+e: Nt.Exp, +k: Nt.Exp, +n: Nat, +r: Cd.Out, +M: Nat,
  he: Le(Exp.s(e), 1n), +hk: Le(Exp.s(k), 1n), hn2: Le(Nat.mul(16n, 2n+n), M), hr: TopLe(r, M)) ->
  TopLe(Cd.Ins.code(Sl.Ins.give(e, k), n, r), M):
  goto.put.le([e, k], Nt.Exp.load{k, 0n}, Cd.Word32.k{U32.from_nat(2n)}, 0n, n, r, M, hk, (he, (hk, Unit{})), hn2, hr)

def call.words.s1(d: Bool, +f: Nt.Exp, +x: Nt.Exp, +k: Nt.Exp,
  hf: Le(Exp.s(f), 1n), hx: Le(Exp.s(x), 1n), hk: Le(Exp.s(k), 1n)) -> AllS1(Sl.Call.words(d, f, x, k)):
  match d:
    case False{}:
      (hf, (hx, (hk, Unit{})))
    case True{}:
      (hf, (hx, (hk, ({==}, Unit{}))))

def ins.app.other(+d: Bool, +f0: Nt.Exp, +x: Nt.Exp, +k: Nt.Exp, +n: Nat, +r: Cd.Out, +M: Nat,
  +hf: Le(Exp.s(f0), 1n), hx: Le(Exp.s(x), 1n), hk: Le(Exp.s(k), 1n), +hn2: Le(Nat.mul(16n, 2n+n), M), hr: TopLe(r, M)) ->
  TopLe(Cd.Ins.code(Nt.Ins.if{Nt.Test.fun{}, f0, Sl.Exp.any(), Nt.Ins.goto{Sl.Exp.code(f0), Sl.Call.words(d, f0, x, k)}, Sl.Ins.stuck()}, n, r), M):
  ins.if.any(Nt.Test.fun{}, f0, Nt.Ins.goto{Sl.Exp.code(f0), Sl.Call.words(d, f0, x, k)}, Sl.Ins.stuck(), n, r, M,
    Li.lin([n, Exp.s(f0), M], [Li.Hy{16n, Li.Ex.v{1n}, Li.Ex.k{1n}}, Li.Hy{1n, Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}}, Li.Ex.v{2n}}],
      Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.v{2n}, {==}, (hf, (hn2, {==}))),
    +r2 => hr2 => goto.put.le(Sl.Call.words(d, f0, x, k), Sl.Exp.code(f0), Cd.Word32.k{U32.from_nat(List.length(&2, Nt.Exp, Sl.Call.words(d, f0, x, k)))}, 0n, n, r2, M,
      exp.code.s2(f0, hf), call.words.s1(d, f0, x, k, hf, hx, hk), hn2, hr2),
    ins.stuck.le(n, r, M, hr))

def ins.app.imm(+d: Bool, w: Nt.Wd, +x: Nt.Exp, +k: Nt.Exp, +n: Nat, +r: Cd.Out, +M: Nat,
  hx: Le(Exp.s(x), 1n), hk: Le(Exp.s(k), 1n), hn2: Le(Nat.mul(16n, 2n+n), M), hr: TopLe(r, M)) ->
  TopLe(Cd.Ins.code(Sl.Ins.app(d, Nt.Exp.imm{w}, x, k), n, r), M):
  match w:
    case Nt.Wd.fun{+g}:
      +f0 : Nt.Exp = Nt.Exp.imm{Nt.Wd.fun{g}}
      goto.put.le(Sl.Call.words(d, f0, x, k), f0, Cd.Word32.k{U32.from_nat(List.length(&2, Nt.Exp, Sl.Call.words(d, f0, x, k)))}, 0n, n, r, M,
        {==}, call.words.s1(d, f0, x, k, {==}, hx, hk), hn2, hr)
    case Nt.Wd.ptr{+t, +d0, +a, +u}:
      ins.app.other(d, Nt.Exp.imm{Nt.Wd.ptr{t, d0, a, u}}, x, k, n, r, M, {==}, hx, hk, hn2, hr)
    case Nt.Wd.ctor{+j}:
      ins.app.other(d, Nt.Exp.imm{Nt.Wd.ctor{j}}, x, k, n, r, M, {==}, hx, hk, hn2, hr)
    case Nt.Wd.odd{+j}:
      ins.app.other(d, Nt.Exp.imm{Nt.Wd.odd{j}}, x, k, n, r, M, {==}, hx, hk, hn2, hr)
    case Nt.Wd.lab{+j}:
      ins.app.other(d, Nt.Exp.imm{Nt.Wd.lab{j}}, x, k, n, r, M, {==}, hx, hk, hn2, hr)
    case Nt.Wd.rfl{}:
      ins.app.other(d, Nt.Exp.imm{Nt.Wd.rfl{}}, x, k, n, r, M, {==}, hx, hk, hn2, hr)
    case Nt.Wd.opq{}:
      ins.app.other(d, Nt.Exp.imm{Nt.Wd.opq{}}, x, k, n, r, M, {==}, hx, hk, hn2, hr)
    case Nt.Wd.nil{}:
      ins.app.other(d, Nt.Exp.imm{Nt.Wd.nil{}}, x, k, n, r, M, {==}, hx, hk, hn2, hr)
    case Nt.Wd.nat{+m}:
      ins.app.other(d, Nt.Exp.imm{Nt.Wd.nat{m}}, x, k, n, r, M, {==}, hx, hk, hn2, hr)
    case Nt.Wd.word{+m, +v}:
      ins.app.other(d, Nt.Exp.imm{Nt.Wd.word{m, v}}, x, k, n, r, M, {==}, hx, hk, hn2, hr)
    case Nt.Wd.u32{+v}:
      ins.app.other(d, Nt.Exp.imm{Nt.Wd.u32{v}}, x, k, n, r, M, {==}, hx, hk, hn2, hr)
    case Nt.Wd.exp{+g}:
      ins.app.other(d, Nt.Exp.imm{Nt.Wd.exp{g}}, x, k, n, r, M, {==}, hx, hk, hn2, hr)
    case Nt.Wd.none{}:
      ins.app.other(d, Nt.Exp.imm{Nt.Wd.none{}}, x, k, n, r, M, {==}, hx, hk, hn2, hr)
    case Nt.Wd.hdr{+m, +g}:
      ins.app.other(d, Nt.Exp.imm{Nt.Wd.hdr{m, g}}, x, k, n, r, M, {==}, hx, hk, hn2, hr)
    case Nt.Wd.fwd{+a}:
      ins.app.other(d, Nt.Exp.imm{Nt.Wd.fwd{a}}, x, k, n, r, M, {==}, hx, hk, hn2, hr)
    case Nt.Wd.adr{+a}:
      ins.app.other(d, Nt.Exp.imm{Nt.Wd.adr{a}}, x, k, n, r, M, {==}, hx, hk, hn2, hr)
    case Nt.Wd.num{+m}:
      ins.app.other(d, Nt.Exp.imm{Nt.Wd.num{m}}, x, k, n, r, M, {==}, hx, hk, hn2, hr)
    case Nt.Wd.arr{+a, +s, +k0, +u}:
      ins.app.other(d, Nt.Exp.imm{Nt.Wd.arr{a, s, k0, u}}, x, k, n, r, M, {==}, hx, hk, hn2, hr)
    case Nt.Wd.flat{+ws, +ps}:
      ins.app.other(d, Nt.Exp.imm{Nt.Wd.flat{ws, ps}}, x, k, n, r, M, {==}, hx, hk, hn2, hr)
    case Nt.Wd.slot{+a, +m}:
      ins.app.other(d, Nt.Exp.imm{Nt.Wd.slot{a, m}}, x, k, n, r, M, {==}, hx, hk, hn2, hr)
    case Nt.Wd.raw{+bs}:
      ins.app.other(d, Nt.Exp.imm{Nt.Wd.raw{bs}}, x, k, n, r, M, {==}, hx, hk, hn2, hr)

def ins.app.le(+d: Bool, f: Nt.Exp, +x: Nt.Exp, +k: Nt.Exp, +n: Nat, +r: Cd.Out, +M: Nat,
  hf: Le(Exp.s(f), 1n), hx: Le(Exp.s(x), 1n), hk: Le(Exp.s(k), 1n), hn2: Le(Nat.mul(16n, 2n+n), M), hr: TopLe(r, M)) ->
  TopLe(Cd.Ins.code(Sl.Ins.app(d, f, x, k), n, r), M):
  match f hf:
    case Nt.Exp.imm{w} _:
      ins.app.imm(d, w, x, k, n, r, M, hx, hk, hn2, hr)
    case Nt.Exp.loc{+i} _:
      ins.app.other(d, Nt.Exp.loc{i}, x, k, n, r, M, {==}, hx, hk, hn2, hr)
    case Nt.Exp.reg{+i} _:
      ins.app.other(d, Nt.Exp.reg{i}, x, k, n, r, M, {==}, hx, hk, hn2, hr)
    case Nt.Exp.load{+e0, +i} hf0:
      ins.app.other(d, Nt.Exp.load{e0, i}, x, k, n, r, M, hf0, hx, hk, hn2, hr)
    case Nt.Exp.field{+j, +e0, +i} hf0:
      ins.app.other(d, Nt.Exp.field{j, e0, i}, x, k, n, r, M, hf0, hx, hk, hn2, hr)
    case Nt.Exp.byte{+e0, +e1} hf0:
      ins.app.other(d, Nt.Exp.byte{e0, e1}, x, k, n, r, M, hf0, hx, hk, hn2, hr)
    case Nt.Exp.op{+op, +e0, +e1} hf0:
      ins.app.other(d, Nt.Exp.op{op, e0, e1}, x, k, n, r, M, hf0, hx, hk, hn2, hr)
    case Nt.Exp.if{+op, +e0, +e1, +ea, +eb} hf0:
      ins.app.other(d, Nt.Exp.if{op, e0, e1, ea, eb}, x, k, n, r, M, hf0, hx, hk, hn2, hr)

def ins.eval.le(+e: Nt.Exp, +k: Nt.Exp, +n: Nat, +r: Cd.Out, +M: Nat,
  +he: Le(Exp.s(e), 1n), +hk: Le(Exp.s(k), 1n), +hn2: Le(Nat.mul(16n, 2n+n), M), hr: TopLe(r, M)) ->
  TopLe(Cd.Ins.code(Sl.Ins.eval(e, k), n, r), M):
  +hxe : Le(Nat.mul(16n, Nat.add(n, Exp.s(e))), M) =
    Li.lin([n, Exp.s(e), M], [Li.Hy{16n, Li.Ex.v{1n}, Li.Ex.k{1n}}, Li.Hy{1n, Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}}, Li.Ex.v{2n}}],
      Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.v{2n}, {==}, (he, (hn2, {==})))
  ins.if.any(Nt.Test.data{}, e, Sl.Ins.give(e, k),
    Nt.Ins.if{Nt.Test.exp{}, e, Sl.Exp.any(), Nt.Ins.goto{Sl.Exp.code(e), [e, k]}, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.eval()}, [e, k]}}, n, r, M,
    hxe,
    +r2 => hr2 => ins.give.le(e, k, n, r2, M, he, hk, hn2, hr2),
    ins.if.any(Nt.Test.exp{}, e, Nt.Ins.goto{Sl.Exp.code(e), [e, k]}, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.eval()}, [e, k]}, n, r, M,
      hxe,
      +r2 => hr2 => goto.put.le([e, k], Sl.Exp.code(e), Cd.Word32.k{U32.from_nat(2n)}, 0n, n, r2, M, exp.code.s2(e, he), (he, (hk, Unit{})), hn2, hr2),
      jump.put.le([e, k], Cd.Word32.fn{Nt.Fn.rt{Sl.Rt.eval()}}, 0n, n, r, M, (he, (hk, Unit{})), hn2, hr)))

def hold.cell.le(es: List<&2, Nt.Exp>, +w: Nt.Wd, +t: Nt.Cell, +f: Nt.Fn, +c: Nt.Ins, +n: Nat, +r: Cd.Out, +M: Nat,
  hes: AllS1(es), hlen: Le(List.length(&2, Nt.Exp, es), 1n), +hn2: Le(Nat.mul(16n, 2n+n), M), hc: TopLe(Cd.Ins.code(c, 1n+n, r), M)) ->
  TopLe(Cd.Ins.code(Sl.Hold.cell(es, w, t, f, c), n, r), M):
  match es hes hlen:
    case Nil{} _ _:
      +hn1 : Le(Nat.mul(16n, 1n+n), M) =
        Li.lin([n, M], [Li.Hy{1n, Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}}, Li.Ex.v{1n}}],
          Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Ex.v{1n}, {==}, (hn2, {==}))
      give.le(Ma.Op.move{}, Cd.Wd.ref(w), Cd.Ref.any{}, n, Cd.Ins.code(c, 1n+n, r), M, hn1, hc)
    case Con{+e, Nil{}} hp _:
      (he, _) = hp
      +hn1 : Le(Nat.mul(16n, 1n+n), M) =
        Li.lin([n, M], [Li.Hy{1n, Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}}, Li.Ex.v{1n}}],
          Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Ex.v{1n}, {==}, (hn2, {==}))
      +cs : List<&2, Nt.Exp> = Con{Nt.Exp.imm{Nt.Wd.hdr{2n, f}}, Con{e, Nil{}}}
      cell.put.le(t, cs, n, Cd.Ins.code(c, 1n+n, r), M, ({==}, (he, Unit{})), hn1,
        Li.lin([n, M], [Li.Hy{1n, Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}}, Li.Ex.v{1n}}],
          Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}}, Li.Ex.v{1n}, {==}, (hn2, {==})), hc)
    case Con{+e, Con{+e2, +rest}} _ hl:
      K.ff(TopLe(Cd.Ins.code(Sl.Hold.cell(Con{e, Con{e2, rest}}, w, t, f, c), n, r), M), hl)

def ins.fields.le(m: Nat, +k: List<&2, Word(8n)>, +l: Nat, +i: Nat, +c: Nt.Ins, +n: Nat, +r: Cd.Out, +M: Nat,
  hnm: Le(Nat.mul(16n, Nat.add(m, n)), M), hc: TopLe(Cd.Ins.code(c, Nat.add(m, n), r), M)) ->
  TopLe(Cd.Ins.code(Sl.Ins.fields(m, k, Nt.Exp.loc{l}, i, c), n, r), M):
  match m hnm hc:
    case 0n _ hc0:
      hc0
    case 1n+(+p) +hnm0 hc0:
      +hn1 : Le(Nat.mul(16n, 1n+n), M) =
        Li.lin([p, n, M], [Li.Hy{1n, Li.Ex.mul{16n, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}}, Li.Ex.v{2n}}],
          Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, Li.Ex.v{2n}, {==}, (hnm0, {==}))
      +hpm : Le(Nat.mul(16n, Nat.add(p, 1n+n)), M) =
        Li.lin([p, n, M], [Li.Hy{1n, Li.Ex.mul{16n, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}}, Li.Ex.v{2n}}],
          Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}}, Li.Ex.v{2n}, {==}, (hnm0, {==}))
      +hcp : TopLe(Cd.Ins.code(c, Nat.add(p, 1n+n), r), M) =
        (%Equal.sym(Nat, Nat.add(p, 1n+n), 1n+Nat.add(p, n), K.add.succ(p, n)) : TopLe(Cd.Ins.code(c, _, r), M); hc0)
      exp.put.le(Nt.Exp.field{k, Nt.Exp.loc{l}, i}, n, n, Cd.Ins.code(Sl.Ins.fields(p, k, Nt.Exp.loc{l}, 1n+i, c), 1n+n, r), M, hn1,
        Li.lin([n, M], [Li.Hy{1n, Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Ex.v{1n}}],
          Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{1n}}}, Li.Ex.v{1n}, {==}, (hn1, {==})),
        ins.fields.le(p, k, l, 1n+i, c, 1n+n, r, M, hpm, hcp))

def arm.ins.le(only: Bool, +k: List<&2, Word(8n)>, +r0: Nat, +e: Nt.Exp, +h: Nt.Ins, +o: Nt.Ins, +m: Nt.Ins, +n: Nat, +r: Cd.Out, +M: Nat,
  he: Le(Exp.s(e), 3n), hn3: Le(Nat.mul(16n, 3n+n), M),
  hh: @+r2: Cd.Out -> TopLe(r2, M) -> TopLe(Cd.Ins.code(h, n, r2), M),
  ho: @+r2: Cd.Out -> TopLe(r2, M) -> TopLe(Cd.Ins.code(o, n, r2), M),
  hm: TopLe(Cd.Ins.code(m, n, r), M)) ->
  TopLe(Cd.Ins.code(Sl.Arm.ins(only, k, r0, e, h, o, m), n, r), M):
  match only:
    case True{}:
      +hxe : Le(Nat.mul(16n, Nat.add(n, Exp.s(e))), M) =
        Li.lin([n, Exp.s(e), M], [Li.Hy{16n, Li.Ex.v{1n}, Li.Ex.k{3n}}, Li.Hy{1n, Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{0n}}}, Li.Ex.v{2n}}],
          Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.v{2n}, {==}, (he, (hn3, {==})))
      ins.if.any(Nt.Test.exact{k, r0}, e, h, m, n, r, M, hxe, hh, hm)
    case False{}:
      +hxe : Le(Nat.mul(16n, Nat.add(n, Exp.s(e))), M) =
        Li.lin([n, Exp.s(e), M], [Li.Hy{16n, Li.Ex.v{1n}, Li.Ex.k{3n}}, Li.Hy{1n, Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{0n}}}, Li.Ex.v{2n}}],
          Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.v{2n}, {==}, (he, (hn3, {==})))
      ins.if.any(Nt.Test.ctor{k}, e, Nt.Ins.if{Nt.Test.count{k, r0}, e, Sl.Exp.any(), h, o}, m, n, r, M, hxe,
        +r2 => hr2 => ins.if.any(Nt.Test.count{k, r0}, e, h, o, n, r2, M, hxe, hh, ho(r2, hr2)), hm)

def gen.c(g: Sl.Gen) -> Nt.Ins:
  match g:
    case Sl.Gen{c, _}:
      c

def gen.with.c(g: Sl.Gen, m: Nat, f: Nt.Ins -> Nt.Ins) -> {gen.c(Sl.Gen.with(g, m, f)) == f(gen.c(g)) : Nt.Ins}:
  match g:
    case Sl.Gen{_, _}:
      {==}

def gen.or.c(g: Sl.Gen, h: Sl.Gen, f: Nt.Ins -> Nt.Ins -> Nt.Ins) -> {gen.c(Sl.Gen.or(g, h, f)) == f(gen.c(g), gen.c(h)) : Nt.Ins}:
  match g h:
    case Sl.Gen{_, _} Sl.Gen{_, _}:
      {==}

def gen.or3.c(g: Sl.Gen, h: Sl.Gen, i: Sl.Gen, f: Nt.Ins -> Nt.Ins -> Nt.Ins -> Nt.Ins) -> {gen.c(Sl.Gen.or3(g, h, i, f)) == f(gen.c(g), gen.c(h), gen.c(i)) : Nt.Ins}:
  match g h i:
    case Sl.Gen{_, _} Sl.Gen{_, _} Sl.Gen{_, _}:
      {==}

def body.of.top(+f: Nt.Fn, +top: Nat, +ws: List<&2, Cd.Word32>) -> {Body.top(Cd.Body.of(f, top, ws)) == top : Nat}:
  {==}

def out.body.top(o: Cd.Out, +f: Nt.Fn, +k: Nat) -> {Body.top(Cd.Out.body(o, f, k)) == Out.top(o) : Nat}:
  match o:
    case Cd.Out{_, _, _}:
      {==}

def FunTop(f: Nt.Fun) -> Nat:
  match f:
    case Nt.Fun{_, +n, c}:
      Out.top(Cd.Ins.code(c, n, Cd.Out{0, n, Nil{}}))

def fun.body.top(f: Nt.Fun) -> {Body.top(Cd.Fun.body(f)) == FunTop(f) : Nat}:
  match f:
    case Nt.Fun{+g, +n, +c}:
      out.body.top(Cd.Ins.code(c, n, Cd.Out{0, n, Nil{}}), g, n)

def fun.of.le(m: Nat, +f: Nt.Fn, +n: Nat, +c: Nt.Ins, +M: Nat,
  +hn2: Le(Nat.mul(16n, 2n+n), M),
  hc: TopLe(Cd.Ins.code(c, n, Cd.Out{0, n, Nil{}}), M)) ->
  Le(Nat.mul(16n, Body.top(Cd.Fun.body(Sl.Fun.of(m, f, n, c)))), M):
  match m:
    case 0n:
      %Equal.sym(Nat, Body.top(Cd.Fun.body(Nt.Fun{f, n, c})), Out.top(Cd.Ins.code(c, n, Cd.Out{0, n, Nil{}})), fun.body.top(Nt.Fun{f, n, c})) : Le(Nat.mul(16n, _), M)
      hc
    case 1n+(+p):
      +cond : Nt.Exp = Nt.Exp.op{Nt.Op.plus{}, Nt.Exp.reg{Nt.Reg.hp()}, Nt.Exp.imm{Nt.Wd.num{1n+p}}}
      +es = Sl.Exp.locs(n, 0n, [Nt.Exp.imm{Nt.Wd.num{1n+p}}, Nt.Exp.imm{Nt.Wd.hdr{0n, f}}])
      +br : Nt.Ins = Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.collect(n)}, es}
      +ins : Nt.Ins = Nt.Ins.if{Nt.Test.lt{}, Nt.Exp.reg{Nt.Reg.lim()}, cond, br, c}
      %Equal.sym(Nat, Body.top(Cd.Fun.body(Nt.Fun{f, n, ins})), Out.top(Cd.Ins.code(ins, n, Cd.Out{0, n, Nil{}})), fun.body.top(Nt.Fun{f, n, ins})) : Le(Nat.mul(16n, _), M)
      +m_out = Cd.Ins.code(c, n, Cd.Out{0, n, Nil{}})
      +h_out = Cd.Ins.code(br, n, m_out)
      +hh : TopLe(h_out, M) = jump.put.le(es, Cd.Word32.fn{Nt.Fn.rt{Sl.Rt.collect(n)}}, 0n, n, m_out, M, exp.locs.s1(n, 0n, [Nt.Exp.imm{Nt.Wd.num{1n+p}}, Nt.Exp.imm{Nt.Wd.hdr{0n, f}}], ({==}, ({==}, Unit{}))), hn2, hc)
      +hst : TopLe(Cd.Steps.put(Cd.Test.steps(Nt.Test.lt{}, Cd.Ref.reg{U32.add(8, U32.from_nat(Nt.Reg.lim()))}, Cd.Ref.local{n}), Cd.Out.count(h_out), Cd.Out.count(m_out), h_out), M) =
        steps.put.le(Cd.Test.steps(Nt.Test.lt{}, Cd.Ref.reg{U32.add(8, U32.from_nat(Nt.Reg.lim()))}, Cd.Ref.local{n}), Cd.Out.count(h_out), Cd.Out.count(m_out), h_out, M, hh)
      exp.need.le(cond, True{}, n, Cd.Steps.put(Cd.Test.steps(Nt.Test.lt{}, Cd.Ref.reg{U32.add(8, U32.from_nat(Nt.Reg.lim()))}, Cd.Ref.local{n}), Cd.Out.count(h_out), Cd.Out.count(m_out), h_out), M,
        Li.lin([n, M], [Li.Hy{1n, Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}}, Li.Ex.v{1n}}],
          Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}}, Li.Ex.v{1n}, {==}, (hn2, {==})), hst)

def gen.fun.le(g: Sl.Gen, +f: Nt.Fn, +n: Nat, +M: Nat,
  hn2: Le(Nat.mul(16n, 2n+n), M),
  hc: TopLe(Cd.Ins.code(gen.c(g), n, Cd.Out{0, n, Nil{}}), M)) ->
  Le(Nat.mul(16n, Body.top(Cd.Fun.body(Sl.Gen.fun(g, f, n)))), M):
  match g hc:
    case Sl.Gen{+c, +m} hc0:
      fun.of.le(m, f, n, c, M, hn2, hc0)

def BlockTop(b: Fl.Block) -> Nat:
  Body.top(Cd.Fun.body(Sl.Block.fun(b)))

# Section 4: MatchEnv, Claim 1 (own block, r=5 o=5), Claim 2 (child blocks, r=1 o=2)
# ----------------------------------------------------------------------------------

def MatchSym.k(k: By.Know, s: Fa.Sym) -> Data:
  match k s:
    case By.Know.list{ka, kb} Fa.Sym.list{_, a, b}:
      K.P2(MatchSym.k(ka, a), MatchSym.k(kb, b))
    case By.Know.lab{} Fa.Sym.atom{Fl.Atom.imm{Fl.Val.lab{_}}}:
      Unit
    case By.Know.nil{} Fa.Sym.atom{Fl.Atom.imm{Fl.Val.nil{}}}:
      Unit
    case By.Know.imm{} Fa.Sym.atom{Fl.Atom.imm{_}}:
      Unit
    case By.Know.at{_} Fa.Sym.atom{Fl.Atom.loc{_}}:
      Unit
    case _ _:
      Empty

def MatchSym(s: Fa.Sym, k: By.Know) -> Data:
  MatchSym.k(k, s)

def Levels.len(-A: Data, l: Lv.Levels<A>) -> Nat:
  match l:
    case Lv.Levels{n, _}:
      n

def MatchEnv.go(n: Nat, +fenv: Fa.Env(), +kenv: List<&2, By.Know>) -> Data:
  match n:
    case 0n:
      Unit
    case 1n+(+p):
      K.P2(MatchSym(Lv.Levels.at(Fa.Sym, fenv, p, Fa.Sym.imm(Fl.Val.nil{})), By.Know.or(List.get(&2, By.Know, kenv, p))),
        MatchEnv.go(p, fenv, kenv))

def MatchEnv(+fenv: Fa.Env(), +kenv: List<&2, By.Know>) -> Data:
  K.P2({Levels.len(Fa.Sym, fenv) == List.length(&2, By.Know, kenv) : Nat},
    MatchEnv.go(Levels.len(Fa.Sym, fenv), fenv, kenv))

def match.env.none() -> MatchEnv(Lv.Levels.none(Fa.Sym), Nil{}):
  ({==}, Unit{})

def list.get.app.l(-A: Data, xs: List<&2, A>, +ys: List<&2, A>, i: Nat, h: {Nat.is_lt(i, List.length(&2, A, xs)) == True{} : Bool}) ->
  {List.get(&2, A, List.append(&2, A, xs, ys), i) == List.get(&2, A, xs, i) : Maybe<&2, A>}:
  match xs i h:
    case Nil{} 0n h0:
      K.ff({List.get(&2, A, ys, 0n) == None{} : Maybe<&2, A>}, h0)
    case Nil{} 1n+(+j) h0:
      K.ff({List.get(&2, A, ys, 1n+j) == None{} : Maybe<&2, A>}, h0)
    case Con{_, _} 0n _:
      {==}
    case Con{_, +rest} 1n+(+j) h0:
      list.get.app.l(A, rest, ys, j, h0)

def list.get.app.r(-A: Data, xs: List<&2, A>, +ys: List<&2, A>, +j: Nat) ->
  {List.get(&2, A, List.append(&2, A, xs, ys), Nat.add(List.length(&2, A, xs), j)) == List.get(&2, A, ys, j) : Maybe<&2, A>}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      list.get.app.r(A, rest, ys, j)

def list.len.app(-A: Data, xs: List<&2, A>, +ys: List<&2, A>) ->
  {List.length(&2, A, List.append(&2, A, xs, ys)) == Nat.add(List.length(&2, A, xs), List.length(&2, A, ys)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, x => 1n+x, List.length(&2, A, List.append(&2, A, rest, ys)), Nat.add(List.length(&2, A, rest), List.length(&2, A, ys)), list.len.app(A, rest, ys))

def sub.lt.succ(n: Nat, i: Nat, h: {Nat.is_lt(i, n) == True{} : Bool}) -> {Nat.sub(1n+n, i) == 1n+Nat.sub(n, i) : Nat}:
  match n i h:
    case 0n 0n h0:
      K.ff({Nat.sub(1n, 0n) == 1n+Nat.sub(0n, 0n) : Nat}, h0)
    case 0n 1n+(+j) h0:
      K.ff({Nat.sub(1n, 1n+j) == 1n+Nat.sub(0n, 1n+j) : Nat}, h0)
    case 1n+_ 0n _:
      {==}
    case 1n+p 1n+j h0:
      sub.lt.succ(p, j, h0)

def sub.gt.zero(n: Nat, i: Nat, h: {Nat.is_lt(i, n) == True{} : Bool}) ->
  Sigma<&2, &2, Nat, m => {Nat.sub(n, i) == 1n+m : Nat}>:
  match n i h:
    case 0n 0n h0:
      K.ff(Sigma<&2, &2, Nat, m => {Nat.sub(0n, 0n) == 1n+m : Nat}>, h0)
    case 0n 1n+(+j) h0:
      K.ff(Sigma<&2, &2, Nat, m => {Nat.sub(0n, 1n+j) == 1n+m : Nat}>, h0)
    case 1n+(+p) 0n _:
      (p, {==})
    case 1n+p 1n+j h0:
      sub.gt.zero(p, j, h0)

def push.at.old.of(-A: Data, +n: Nat, +ts: Lv.Trees<A>, +x: A, +i: Nat, +z: A,
  h0: {Nat.is_lt(i, n) == True{} : Bool}, sg: Sigma<&2, &2, Nat, m => {Nat.sub(n, i) == 1n+m : Nat}>) ->
  {Lv.Levels.at.of(A, Lv.Trees.push(A, ts, x), Nat.sub(1n+n, i), z) == Lv.Levels.at.of(A, ts, Nat.sub(n, i), z) : A}:
  (m, em) = sg
  +m = m
  %Equal.sym(Nat, Nat.sub(1n+n, i), 1n+Nat.sub(n, i), sub.lt.succ(n, i, h0)) : {Lv.Levels.at.of(A, Lv.Trees.push(A, ts, x), _, z) == Lv.Levels.at.of(A, ts, Nat.sub(n, i), z) : A}
  %Equal.sym(Nat, Nat.sub(n, i), 1n+m, em) : {Lv.Trees.at(A, Lv.Trees.push(A, ts, x), _, z) == Lv.Levels.at.of(A, ts, _, z) : A}
  Rl.push.old(A, ts, x, m, z)

def push.at.old(-A: Data, l: Lv.Levels<A>, +x: A, +i: Nat, +z: A, h: {Nat.is_lt(i, Levels.len(A, l)) == True{} : Bool}) ->
  {Lv.Levels.at(A, Lv.Levels.push(A, l, x), i, z) == Lv.Levels.at(A, l, i, z) : A}:
  match l h:
    case Lv.Levels{+n, +ts} +h0:
      push.at.old.of(A, n, ts, x, i, z, h0, sub.gt.zero(n, i, h0))

def push.at.new(-A: Data, l: Lv.Levels<A>, +x: A, +z: A) ->
  {Lv.Levels.at(A, Lv.Levels.push(A, l, x), Levels.len(A, l), z) == x : A}:
  match l:
    case Lv.Levels{+n, +ts}:
      +es : {Nat.sub(1n+n, n) == 1n : Nat} =
        (%K.add.zero(n) : {Nat.sub(1n+_, n) == 1n : Nat}; Rl.sub.more(n, 0n))
      %Equal.sym(Nat, Nat.sub(1n+n, n), 1n, es) : {Lv.Levels.at.of(A, Lv.Trees.push(A, ts, x), _, z) == x : A}
      Rl.push.new(A, ts, x, z)

def sub.past.ge(n: Nat, i: Nat, h: {Nat.is_le(n, i) == True{} : Bool}) -> {Nat.sub(n, i) == 0n : Nat}:
  match n i h:
    case 0n _ _:
      {==}
    case 1n+(+p) 0n h0:
      K.ff({1n+p == 0n : Nat}, h0)
    case 1n+p 1n+j h0:
      sub.past.ge(p, j, h0)

def list.get.past(-A: Data, xs: List<&2, A>, i: Nat, h: {Nat.is_le(List.length(&2, A, xs), i) == True{} : Bool}) ->
  {List.get(&2, A, xs, i) == None{} : Maybe<&2, A>}:
  match xs i h:
    case Nil{} _ _:
      {==}
    case Con{+x, +rest} 0n h0:
      K.ff({Some{x} == None{} : Maybe<&2, A>}, h0)
    case Con{_, +rest} 1n+(+j) h0:
      list.get.past(A, rest, j, h0)

def ge.ne.succ(n: Nat, i: Nat, hge: Le(n, i), hne: {Nat.is_eq(i, n) == False{} : Bool}) -> Le(1n+n, i):
  match n i hge hne:
    case 0n 0n _ h0:
      K.ft(Le(1n, 0n), h0)
    case 0n 1n+j _ _:
      le.zero(j)
    case 1n+(+p) 0n h0 _:
      K.ff(Le(2n+p, 0n), h0)
    case 1n+p 1n+j h0 h1:
      ge.ne.succ(p, j, h0, h1)

def lv.len.push(-A: Data, l: Lv.Levels<A>, +x: A) -> {Levels.len(A, Lv.Levels.push(A, l, x)) == 1n+Levels.len(A, l) : Nat}:
  match l:
    case Lv.Levels{_, _}:
      {==}

def levels.at.past(-A: Data, l: Lv.Levels<A>, +i: Nat, +z: A, h: Le(Levels.len(A, l), i)) -> {Lv.Levels.at(A, l, i, z) == z : A}:
  match l h:
    case Lv.Levels{+n, +ts} h0:
      %Equal.sym(Nat, Nat.sub(n, i), 0n, sub.past.ge(n, i, h0)) : {Lv.Levels.at.of(A, ts, _, z) == z : A}
      {==}

def lt.zero(i: Nat, -G: Type, h: {Nat.is_lt(i, 0n) == True{} : Bool}) -> G:
  match i h:
    case 0n h0:
      K.ff(G, h0)
    case 1n+_ h0:
      K.ff(G, h0)

def lt.succ.ne(i: Nat, p: Nat, hlt: {Nat.is_lt(i, 1n+p) == True{} : Bool}, hne: {Nat.is_eq(i, p) == False{} : Bool}) -> {Nat.is_lt(i, p) == True{} : Bool}:
  match i p hlt hne:
    case 0n 0n _ h0:
      K.ft({Nat.is_lt(0n, 0n) == True{} : Bool}, h0)
    case 0n 1n+_ _ _:
      {==}
    case 1n+(+j) 0n h0 _:
      lt.zero(j, {Nat.is_lt(1n+j, 0n) == True{} : Bool}, h0)
    case 1n+j 1n+q h0 h1:
      lt.succ.ne(j, q, h0, h1)

def le.to.lt(p: Nat, n: Nat, h: Le(1n+p, n)) -> {Nat.is_lt(p, n) == True{} : Bool}:
  match p n h:
    case 0n 0n h0:
      K.ff({Nat.is_lt(0n, 0n) == True{} : Bool}, h0)
    case 0n 1n+_ _:
      {==}
    case 1n+(+p0) 0n h0:
      K.ff({Nat.is_lt(1n+p0, 0n) == True{} : Bool}, h0)
    case 1n+p0 1n+n0 h0:
      le.to.lt(p0, n0, h0)

def match.env.go.at.if(eq: Bool, +p: Nat, +fenv: Fa.Env(), +kenv: List<&2, By.Know>, +i: Nat,
  heq: {Nat.is_eq(i, p) == eq : Bool},
  hlt: {Nat.is_lt(i, 1n+p) == True{} : Bool},
  hp0: MatchSym(Lv.Levels.at(Fa.Sym, fenv, p, Fa.Sym.imm(Fl.Val.nil{})), By.Know.or(List.get(&2, By.Know, kenv, p))),
  hrest: {Nat.is_lt(i, p) == True{} : Bool} -> MatchSym(Lv.Levels.at(Fa.Sym, fenv, i, Fa.Sym.imm(Fl.Val.nil{})), By.Know.or(List.get(&2, By.Know, kenv, i)))) ->
  MatchSym(Lv.Levels.at(Fa.Sym, fenv, i, Fa.Sym.imm(Fl.Val.nil{})), By.Know.or(List.get(&2, By.Know, kenv, i))):
  match eq heq:
    case True{} h0:
      %Equal.sym(Nat, i, p, K.eq.nat(i, p, h0)) : MatchSym(Lv.Levels.at(Fa.Sym, fenv, _, Fa.Sym.imm(Fl.Val.nil{})), By.Know.or(List.get(&2, By.Know, kenv, _)))
      hp0
    case False{} h0:
      hrest(lt.succ.ne(i, p, hlt, h0))

def match.env.go.at(n: Nat, +fenv: Fa.Env(), +kenv: List<&2, By.Know>, +i: Nat,
  hlt: {Nat.is_lt(i, n) == True{} : Bool}, h: MatchEnv.go(n, fenv, kenv)) ->
  MatchSym(Lv.Levels.at(Fa.Sym, fenv, i, Fa.Sym.imm(Fl.Val.nil{})), By.Know.or(List.get(&2, By.Know, kenv, i))):
  match n hlt h:
    case 0n hlt0 _:
      lt.zero(i, MatchSym(Lv.Levels.at(Fa.Sym, fenv, i, Fa.Sym.imm(Fl.Val.nil{})), By.Know.or(List.get(&2, By.Know, kenv, i))), hlt0)
    case 1n+(+p) hlt0 hp:
      (hp0, hrest) = hp
      match.env.go.at.if(Nat.is_eq(i, p), p, fenv, kenv, i, {==}, hlt0, hp0, hlt1 => match.env.go.at(p, fenv, kenv, i, hlt1, hrest))

def match.env.at.if(lt: Bool, +fenv: Fa.Env(), +kenv: List<&2, By.Know>, +i: Nat,
  hlt: {Nat.is_lt(i, Levels.len(Fa.Sym, fenv)) == lt : Bool},
  he: MatchEnv(fenv, kenv)) ->
  MatchSym(Lv.Levels.at(Fa.Sym, fenv, i, Fa.Sym.imm(Fl.Val.nil{})), By.Know.or(List.get(&2, By.Know, kenv, i))):
  match lt hlt:
    case True{} hlt0:
      (_, hgo) = he
      match.env.go.at(Levels.len(Fa.Sym, fenv), fenv, kenv, i, hlt0, hgo)
    case False{} hlt0:
      (hlen, _) = he
      +hge : Le(Levels.len(Fa.Sym, fenv), i) = K.lt.not(i, Levels.len(Fa.Sym, fenv), hlt0)
      +hge_k : Le(List.length(&2, By.Know, kenv), i) = (%hlen : Le(_, i); hge)
      +e1 : {Lv.Levels.at(Fa.Sym, fenv, i, Fa.Sym.imm(Fl.Val.nil{})) == Fa.Sym.imm(Fl.Val.nil{}) : Fa.Sym} =
        levels.at.past(Fa.Sym, fenv, i, Fa.Sym.imm(Fl.Val.nil{}), hge)
      +e2 : {List.get(&2, By.Know, kenv, i) == None{} : Maybe<&2, By.Know>} =
        list.get.past(By.Know, kenv, i, hge_k)
      %Equal.sym(Fa.Sym, Lv.Levels.at(Fa.Sym, fenv, i, Fa.Sym.imm(Fl.Val.nil{})), Fa.Sym.imm(Fl.Val.nil{}), e1) :
        MatchSym(_, By.Know.or(List.get(&2, By.Know, kenv, i)))
      %Equal.sym(Maybe<&2, By.Know>, List.get(&2, By.Know, kenv, i), None{}, e2) : MatchSym(Fa.Sym.imm(Fl.Val.nil{}), By.Know.or(_))
      Unit{}

def match.env.push.go(m: Nat, +fenv: Fa.Env(), +kenv: List<&2, By.Know>, +s: Fa.Sym, +k: By.Know,
  +hlen: {Levels.len(Fa.Sym, fenv) == List.length(&2, By.Know, kenv) : Nat},
  hmn: Le(m, Levels.len(Fa.Sym, fenv)),
  hgo: MatchEnv.go(m, fenv, kenv)) ->
  MatchEnv.go(m, Fa.Env.push(fenv, s), By.Env.with(kenv, [k])):
  match m hmn hgo:
    case 0n _ _:
      Unit{}
    case 1n+(+p) +hmn0 hp:
      (hp0, hrest) = hp
      +hlt : {Nat.is_lt(p, Levels.len(Fa.Sym, fenv)) == True{} : Bool} = le.to.lt(p, Levels.len(Fa.Sym, fenv), hmn0)
      +hlt_k : {Nat.is_lt(p, List.length(&2, By.Know, kenv)) == True{} : Bool} = (%hlen : {Nat.is_lt(p, _) == True{} : Bool}; hlt)
      +hp1 : MatchSym(Lv.Levels.at(Fa.Sym, Fa.Env.push(fenv, s), p, Fa.Sym.imm(Fl.Val.nil{})), By.Know.or(List.get(&2, By.Know, By.Env.with(kenv, [k]), p))) =
        (%Equal.sym(Fa.Sym, Lv.Levels.at(Fa.Sym, Fa.Env.push(fenv, s), p, Fa.Sym.imm(Fl.Val.nil{})), Lv.Levels.at(Fa.Sym, fenv, p, Fa.Sym.imm(Fl.Val.nil{})), push.at.old(Fa.Sym, fenv, s, p, Fa.Sym.imm(Fl.Val.nil{}), hlt)) :
          MatchSym(_, By.Know.or(List.get(&2, By.Know, By.Env.with(kenv, [k]), p)));
         %Equal.sym(Maybe<&2, By.Know>, List.get(&2, By.Know, By.Env.with(kenv, [k]), p), List.get(&2, By.Know, kenv, p), list.get.app.l(By.Know, kenv, [k], p, hlt_k)) :
          MatchSym(Lv.Levels.at(Fa.Sym, fenv, p, Fa.Sym.imm(Fl.Val.nil{})), By.Know.or(_));
         hp0)
      +hpm : Le(p, Levels.len(Fa.Sym, fenv)) = K.le.trans(p, 1n+p, Levels.len(Fa.Sym, fenv), K.le.succ(p, p, K.le.refl(p)), hmn0)
      (hp1, match.env.push.go(p, fenv, kenv, s, k, hlen, hpm, hrest))

def match.env.push(+fenv: Fa.Env(), +kenv: List<&2, By.Know>, +s: Fa.Sym, +k: By.Know,
  he: MatchEnv(fenv, kenv), hsk: MatchSym(s, k)) -> MatchEnv(Fa.Env.push(fenv, s), By.Env.with(kenv, [k])):
  (+hlen, hgo) = he
  +n = Levels.len(Fa.Sym, fenv)
  +hlen2 : {Levels.len(Fa.Sym, Fa.Env.push(fenv, s)) == List.length(&2, By.Know, By.Env.with(kenv, [k])) : Nat} =
    Equal.trans(Nat, Levels.len(Fa.Sym, Fa.Env.push(fenv, s)), 1n+n, List.length(&2, By.Know, By.Env.with(kenv, [k])),
      lv.len.push(Fa.Sym, fenv, s),
      Equal.trans(Nat, 1n+n, 1n+List.length(&2, By.Know, kenv), List.length(&2, By.Know, By.Env.with(kenv, [k])),
        Equal.cong(Nat, Nat, x => 1n+x, n, List.length(&2, By.Know, kenv), hlen),
        Equal.trans(Nat, 1n+List.length(&2, By.Know, kenv), Nat.add(List.length(&2, By.Know, kenv), 1n), List.length(&2, By.Know, By.Env.with(kenv, [k])),
          Equal.sym(Nat, Nat.add(List.length(&2, By.Know, kenv), 1n), 1n+List.length(&2, By.Know, kenv), Si.add.one(List.length(&2, By.Know, kenv))),
          Equal.sym(Nat, List.length(&2, By.Know, By.Env.with(kenv, [k])), Nat.add(List.length(&2, By.Know, kenv), 1n), list.len.app(By.Know, kenv, [k])))))
  +hnew : MatchSym(Lv.Levels.at(Fa.Sym, Fa.Env.push(fenv, s), n, Fa.Sym.imm(Fl.Val.nil{})), By.Know.or(List.get(&2, By.Know, By.Env.with(kenv, [k]), n))) =
    (%Equal.sym(Fa.Sym, Lv.Levels.at(Fa.Sym, Fa.Env.push(fenv, s), n, Fa.Sym.imm(Fl.Val.nil{})), s, push.at.new(Fa.Sym, fenv, s, Fa.Sym.imm(Fl.Val.nil{}))) :
      MatchSym(_, By.Know.or(List.get(&2, By.Know, By.Env.with(kenv, [k]), n)));
     %Equal.sym(Nat, n, List.length(&2, By.Know, kenv), hlen) : MatchSym(s, By.Know.or(List.get(&2, By.Know, By.Env.with(kenv, [k]), _)));
     %Equal.sym(Maybe<&2, By.Know>, List.get(&2, By.Know, By.Env.with(kenv, [k]), List.length(&2, By.Know, kenv)), Some{k},
       (%K.add.zero(List.length(&2, By.Know, kenv)) : {List.get(&2, By.Know, By.Env.with(kenv, [k]), _) == Some{k} : Maybe<&2, By.Know>};
        list.get.app.r(By.Know, kenv, [k], 0n))) : MatchSym(s, By.Know.or(_));
     hsk)
  +hgo2 : MatchEnv.go(Levels.len(Fa.Sym, Fa.Env.push(fenv, s)), Fa.Env.push(fenv, s), By.Env.with(kenv, [k])) =
    (%Equal.sym(Nat, Levels.len(Fa.Sym, Fa.Env.push(fenv, s)), 1n+n, lv.len.push(Fa.Sym, fenv, s)) : MatchEnv.go(_, Fa.Env.push(fenv, s), By.Env.with(kenv, [k]));
     (hnew, match.env.push.go(n, fenv, kenv, s, k, hlen, K.le.refl(n), hgo)))
  (hlen2, hgo2)

def match.env.sym(+fenv: Fa.Env(), +kenv: List<&2, By.Know>, a: Cd0.Atom, he: MatchEnv(fenv, kenv)) -> MatchSym(Fa.Env.sym(fenv, a), By.Atom.know(a, kenv)):
  match a:
    case Cd0.Atom.loc{+i}:
      match.env.at.if(Nat.is_lt(i, Levels.len(Fa.Sym, fenv)), fenv, kenv, i, {==}, he)
    case Cd0.Atom.lab{_}:
      Unit{}
    case Cd0.Atom.rfl{}:
      Unit{}
    case Cd0.Atom.opq{}:
      Unit{}
    case Cd0.Atom.nil{}:
      Unit{}
    case Cd0.Atom.glo{_}:
      Unit{}
    case Cd0.Atom.bad{}:
      Unit{}

def list.app.assoc(-A: Data, xs: List<&2, A>, +ys: List<&2, A>, +zs: List<&2, A>) ->
  {List.append(&2, A, List.append(&2, A, xs, ys), zs) == List.append(&2, A, xs, List.append(&2, A, ys, zs)) : List<&2, A>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Equal.cong(List<&2, A>, List<&2, A>, l => Con{x, l}, List.append(&2, A, List.append(&2, A, rest, ys), zs), List.append(&2, A, rest, List.append(&2, A, ys, zs)), list.app.assoc(A, rest, ys, zs))

def list.app.nil(-A: Data, xs: List<&2, A>) -> {List.append(&2, A, xs, Nil{}) == xs : List<&2, A>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Equal.cong(List<&2, A>, List<&2, A>, l => Con{x, l}, List.append(&2, A, rest, Nil{}), rest, list.app.nil(A, rest))

def match.env.levels(n: Nat, +i: Nat, +fenv: Fa.Env(), +kenv: List<&2, By.Know>, +r: Nat, he: MatchEnv(fenv, kenv)) ->
  MatchEnv(Fa.Env.levels(n, i, fenv), By.Env.with(kenv, By.Loads.know(n, r))):
  match n:
    case 0n:
      %Equal.sym(List<&2, By.Know>, List.append(&2, By.Know, kenv, Nil{}), kenv, list.app.nil(By.Know, kenv)) : MatchEnv(fenv, _)
      he
    case 1n+(+p):
      +he1 = match.env.push(fenv, kenv, Fa.Sym.atom{Fl.Atom.loc{i}}, By.Know.load(r), he, Unit{})
      +he2 = match.env.levels(p, 1n+i, Fa.Env.level(fenv, i), By.Env.with(kenv, [By.Know.load(r)]), r, he1)
      %list.app.assoc(By.Know, kenv, [By.Know.load(r)], By.Loads.know(p, r)) :
        MatchEnv(Fa.Env.levels(p, 1n+i, Fa.Env.level(fenv, i)), _)
      he2

def match.env.cut.go(as: List<&2, Cd0.Atom>, +fenv: Fa.Env(), +kenv: List<&2, By.Know>, +new: Fa.Env(), +knew: List<&2, By.Know>,
  +he: MatchEnv(fenv, kenv), hnew: MatchEnv(new, knew)) ->
  MatchEnv(Fa.Env.cut(as, fenv, new), By.Env.with(knew, By.Atoms.know(as, kenv))):
  match as:
    case Nil{}:
      %Equal.sym(List<&2, By.Know>, List.append(&2, By.Know, knew, Nil{}), knew, list.app.nil(By.Know, knew)) : MatchEnv(new, _)
      hnew
    case Con{+a, +rest}:
      +h1 = match.env.push(new, knew, Fa.Env.sym(fenv, a), By.Atom.know(a, kenv), hnew, match.env.sym(fenv, kenv, a, he))
      +h2 = match.env.cut.go(rest, fenv, kenv, Fa.Env.push(new, Fa.Env.sym(fenv, a)), By.Env.with(knew, [By.Atom.know(a, kenv)]), he, h1)
      %list.app.assoc(By.Know, knew, [By.Atom.know(a, kenv)], By.Atoms.know(rest, kenv)) :
        MatchEnv(Fa.Env.cut(rest, fenv, Fa.Env.push(new, Fa.Env.sym(fenv, a))), _)
      h2

def match.env.cut(+as: List<&2, Cd0.Atom>, +fenv: Fa.Env(), +kenv: List<&2, By.Know>, +he: MatchEnv(fenv, kenv)) ->
  MatchEnv(Fa.Env.cut(as, fenv, Lv.Levels.none(Fa.Sym)), By.Atoms.know(as, kenv)):
  match.env.cut.go(as, fenv, kenv, Lv.Levels.none(Fa.Sym), Nil{}, he, match.env.none())

def MatchAtoms(as: List<&2, Fl.Atom>, ks: List<&2, By.Know>) -> Data:
  match as ks:
    case Nil{} Nil{}:
      Unit
    case Con{a, rest} Con{k, krest}:
      K.P2(MatchSym(Fa.Sym.atom{a}, k), MatchAtoms(rest, krest))
    case _ _:
      Empty

def match.env.with(as: List<&2, Fl.Atom>, ks: List<&2, By.Know>, +fenv: Fa.Env(), +kenv: List<&2, By.Know>,
  ha: MatchAtoms(as, ks), he: MatchEnv(fenv, kenv)) ->
  MatchEnv(Fa.Env.with(as, fenv), By.Env.with(kenv, ks)):
  match as ks ha:
    case Nil{} Nil{} _:
      %Equal.sym(List<&2, By.Know>, List.append(&2, By.Know, kenv, Nil{}), kenv, list.app.nil(By.Know, kenv)) : MatchEnv(fenv, _)
      he
    case Nil{} Con{+k, +krest} h:
      Empty.absurd(MatchEnv(fenv, By.Env.with(kenv, Con{k, krest})), h)
    case Con{+a, +rest} Nil{} h:
      Empty.absurd(MatchEnv(Fa.Env.with(Con{a, rest}, fenv), By.Env.with(kenv, Nil{})), h)
    case Con{+a, +rest} Con{+k, +krest} hp:
      (h1, hr) = hp
      +he1 = match.env.push(fenv, kenv, Fa.Sym.atom{a}, k, he, h1)
      +he2 = match.env.with(rest, krest, Fa.Env.push(fenv, Fa.Sym.atom{a}), By.Env.with(kenv, [k]), hr, he1)
      %list.app.assoc(By.Know, kenv, [k], krest) :
        MatchEnv(Fa.Env.with(rest, Fa.Env.push(fenv, Fa.Sym.atom{a})), _)
      he2

def match.env.of(+as: List<&2, Fl.Atom>, +ks: List<&2, By.Know>, ha: MatchAtoms(as, ks)) ->
  MatchEnv(Fa.Env.of(as), ks):
  match.env.with(as, ks, Lv.Levels.none(Fa.Sym), Nil{}, ha, match.env.none())

def CapsAs(r: Fa.Caps) -> List<&2, Fl.Atom>:
  match r:
    case Fa.Caps{as, _}:
      as

def CapsEnv(r: Fa.Caps) -> List<&2, Fl.Atom>:
  match r:
    case Fa.Caps{_, env}:
      env

def MatchAt.k(k: By.Know, x: Fl.Atom) -> Data:
  match k x:
    case By.Know.lab{} Fl.Atom.imm{Fl.Val.lab{_}}:
      Unit
    case By.Know.nil{} Fl.Atom.imm{Fl.Val.nil{}}:
      Unit
    case By.Know.imm{} Fl.Atom.imm{_}:
      Unit
    case By.Know.at{_} Fl.Atom.loc{_}:
      Unit
    case By.Know.list{_, _} Fl.Atom.loc{_}:
      Unit
    case _ _:
      Empty

def MatchAt(x: Fl.Atom, k: By.Know) -> Data:
  MatchAt.k(k, x)

def match.caps.res(+r: Fa.Caps, +ks: List<&2, By.Know>, +last: List<&2, Fl.Atom>, +klast: List<&2, By.Know>) -> Data:
  K.P2({List.length(&2, Fl.Atom, CapsAs(r)) == By.Caps.count(ks) : Nat},
    MatchAtoms(CapsEnv(r), By.Caps.know(ks, klast)))

def sym.lab.to.at(v: Fl.Val, h: MatchSym(Fa.Sym.atom{Fl.Atom.imm{v}}, By.Know.lab{})) -> MatchAt(Fl.Atom.imm{v}, By.Know.lab{}):
  match v h:
    case Fl.Val.lab{_} h0:
      h0
    case Fl.Val.rfl{} h0:
      h0
    case Fl.Val.opq{} h0:
      h0
    case Fl.Val.nil{} h0:
      h0
    case Fl.Val.tup{_, _, _} h0:
      h0
    case Fl.Val.ctor{_, _} h0:
      h0
    case Fl.Val.odd{_} h0:
      h0
    case Fl.Val.nat{_} h0:
      h0
    case Fl.Val.u32{_} h0:
      h0
    case Fl.Val.word{_, _} h0:
      h0
    case Fl.Val.fun{_, _} h0:
      h0
    case Fl.Val.exp{_, _} h0:
      h0
    case Fl.Val.con{_, _} h0:
      h0

def sym.nil.to.at(v: Fl.Val, h: MatchSym(Fa.Sym.atom{Fl.Atom.imm{v}}, By.Know.nil{})) -> MatchAt(Fl.Atom.imm{v}, By.Know.nil{}):
  match v h:
    case Fl.Val.lab{_} h0:
      h0
    case Fl.Val.rfl{} h0:
      h0
    case Fl.Val.opq{} h0:
      h0
    case Fl.Val.nil{} h0:
      h0
    case Fl.Val.tup{_, _, _} h0:
      h0
    case Fl.Val.ctor{_, _} h0:
      h0
    case Fl.Val.odd{_} h0:
      h0
    case Fl.Val.nat{_} h0:
      h0
    case Fl.Val.u32{_} h0:
      h0
    case Fl.Val.word{_, _} h0:
      h0
    case Fl.Val.fun{_, _} h0:
      h0
    case Fl.Val.exp{_, _} h0:
      h0
    case Fl.Val.con{_, _} h0:
      h0

def match.sym.at(s: Fa.Sym, k: By.Know, h: MatchSym(s, k)) -> MatchAt(Fa.Sym.at(s), k):
  match s k h:
    case Fa.Sym.list{_, _, _} By.Know.list{_, _} _:
      Unit{}
    case Fa.Sym.list{+i, _, _} By.Know.at{+w} h0:
      Empty.absurd(MatchAt(Fl.Atom.loc{i}, By.Know.at{w}), h0)
    case Fa.Sym.list{+i, _, _} By.Know.lab{} h0:
      Empty.absurd(MatchAt(Fl.Atom.loc{i}, By.Know.lab{}), h0)
    case Fa.Sym.list{+i, _, _} By.Know.nil{} h0:
      Empty.absurd(MatchAt(Fl.Atom.loc{i}, By.Know.nil{}), h0)
    case Fa.Sym.list{+i, _, _} By.Know.imm{} h0:
      Empty.absurd(MatchAt(Fl.Atom.loc{i}, By.Know.imm{}), h0)
    case Fa.Sym.atom{Fl.Atom.imm{+v}} By.Know.lab{} h0:
      sym.lab.to.at(v, h0)
    case Fa.Sym.atom{Fl.Atom.imm{+v}} By.Know.nil{} h0:
      sym.nil.to.at(v, h0)
    case Fa.Sym.atom{Fl.Atom.imm{_}} By.Know.imm{} _:
      Unit{}
    case Fa.Sym.atom{Fl.Atom.loc{_}} By.Know.at{_} _:
      Unit{}
    case Fa.Sym.atom{Fl.Atom.loc{+i}} By.Know.list{+k1, +k2} h0:
      Empty.absurd(MatchAt(Fl.Atom.loc{i}, By.Know.list{k1, k2}), h0)
    case Fa.Sym.atom{Fl.Atom.loc{+i}} By.Know.lab{} h0:
      Empty.absurd(MatchAt(Fl.Atom.loc{i}, By.Know.lab{}), h0)
    case Fa.Sym.atom{Fl.Atom.loc{+i}} By.Know.nil{} h0:
      Empty.absurd(MatchAt(Fl.Atom.loc{i}, By.Know.nil{}), h0)
    case Fa.Sym.atom{Fl.Atom.loc{+i}} By.Know.imm{} h0:
      Empty.absurd(MatchAt(Fl.Atom.loc{i}, By.Know.imm{}), h0)
    case Fa.Sym.atom{Fl.Atom.imm{+v}} By.Know.at{+w} h0:
      Empty.absurd(MatchAt(Fl.Atom.imm{v}, By.Know.at{w}), h0)
    case Fa.Sym.atom{Fl.Atom.imm{+v}} By.Know.list{+k1, +k2} h0:
      Empty.absurd(MatchAt(Fl.Atom.imm{v}, By.Know.list{k1, k2}), h0)

def match.caps.con(r: Fa.Caps, +a: Fl.Atom, +l: Fl.Atom, +ks: List<&2, By.Know>, +last: List<&2, Fl.Atom>, +klast: List<&2, By.Know>,
  +k: By.Know, hl: MatchSym(Fa.Sym.atom{l}, By.Know.at{6n}), hr: match.caps.res(r, ks, last, klast)) ->
  K.P2({List.length(&2, Fl.Atom, CapsAs(Fa.Caps.con(a, l, r))) == 1n+By.Caps.count(ks) : Nat},
    MatchAtoms(CapsEnv(Fa.Caps.con(a, l, r)), Con{By.Know.at{6n}, By.Caps.know(ks, klast)})):
  match r hr:
    case Fa.Caps{+as, +env} hp:
      (elen, hm) = hp
      (Equal.cong(Nat, Nat, x => 1n+x, List.length(&2, Fl.Atom, as), By.Caps.count(ks), elen), (hl, hm))

def match.caps.known(r: Fa.Caps, +a: Fl.Atom, +ks: List<&2, By.Know>, +last: List<&2, Fl.Atom>, +klast: List<&2, By.Know>,
  +k: By.Know, ha: MatchSym(Fa.Sym.atom{a}, k), hr: match.caps.res(r, ks, last, klast)) ->
  K.P2({List.length(&2, Fl.Atom, CapsAs(Fa.Caps.known(a, r))) == By.Caps.count(ks) : Nat},
    MatchAtoms(CapsEnv(Fa.Caps.known(a, r)), Con{k, By.Caps.know(ks, klast)})):
  match r hr:
    case Fa.Caps{+as, +env} hp:
      (elen, hm) = hp
      (elen, (ha, hm))

def caps.step.lab(v: Fl.Val, +rest: List<&2, Cd0.Atom>, +fenv: Fa.Env(), +kenv: List<&2, By.Know>, +i: Nat, +last: List<&2, Fl.Atom>, +klast: List<&2, By.Know>,
  hx: MatchAt(Fl.Atom.imm{v}, By.Know.lab{}),
  h0: match.caps.res(Fa.Caps.of(Fa.Atoms.flat(fenv, rest), i, last), By.Atoms.know(rest, kenv), last, klast)) ->
  match.caps.res(Fa.Caps.of(Con{Fl.Atom.imm{v}, Fa.Atoms.flat(fenv, rest)}, i, last), Con{By.Know.lab{}, By.Atoms.know(rest, kenv)}, last, klast):
  match v hx:
    case Fl.Val.lab{+j} _:
      match.caps.known(Fa.Caps.of(Fa.Atoms.flat(fenv, rest), i, last), Fl.Atom.imm{Fl.Val.lab{j}}, By.Atoms.know(rest, kenv), last, klast, By.Know.lab{}, Unit{}, h0)
    case Fl.Val.rfl{} hx0:
      Empty.absurd(match.caps.res(Fa.Caps.of(Con{Fl.Atom.imm{Fl.Val.rfl{}}, Fa.Atoms.flat(fenv, rest)}, i, last), Con{By.Know.lab{}, By.Atoms.know(rest, kenv)}, last, klast), hx0)
    case Fl.Val.opq{} hx0:
      Empty.absurd(match.caps.res(Fa.Caps.of(Con{Fl.Atom.imm{Fl.Val.opq{}}, Fa.Atoms.flat(fenv, rest)}, i, last), Con{By.Know.lab{}, By.Atoms.know(rest, kenv)}, last, klast), hx0)
    case Fl.Val.nil{} hx0:
      Empty.absurd(match.caps.res(Fa.Caps.of(Con{Fl.Atom.imm{Fl.Val.nil{}}, Fa.Atoms.flat(fenv, rest)}, i, last), Con{By.Know.lab{}, By.Atoms.know(rest, kenv)}, last, klast), hx0)
    case Fl.Val.tup{+q, +a, +b} hx0:
      Empty.absurd(match.caps.res(Fa.Caps.of(Con{Fl.Atom.imm{Fl.Val.tup{q, a, b}}, Fa.Atoms.flat(fenv, rest)}, i, last), Con{By.Know.lab{}, By.Atoms.know(rest, kenv)}, last, klast), hx0)
    case Fl.Val.ctor{+j, +vs} hx0:
      Empty.absurd(match.caps.res(Fa.Caps.of(Con{Fl.Atom.imm{Fl.Val.ctor{j, vs}}, Fa.Atoms.flat(fenv, rest)}, i, last), Con{By.Know.lab{}, By.Atoms.know(rest, kenv)}, last, klast), hx0)
    case Fl.Val.odd{+j} hx0:
      Empty.absurd(match.caps.res(Fa.Caps.of(Con{Fl.Atom.imm{Fl.Val.odd{j}}, Fa.Atoms.flat(fenv, rest)}, i, last), Con{By.Know.lab{}, By.Atoms.know(rest, kenv)}, last, klast), hx0)
    case Fl.Val.nat{+n} hx0:
      Empty.absurd(match.caps.res(Fa.Caps.of(Con{Fl.Atom.imm{Fl.Val.nat{n}}, Fa.Atoms.flat(fenv, rest)}, i, last), Con{By.Know.lab{}, By.Atoms.know(rest, kenv)}, last, klast), hx0)
    case Fl.Val.u32{+n} hx0:
      Empty.absurd(match.caps.res(Fa.Caps.of(Con{Fl.Atom.imm{Fl.Val.u32{n}}, Fa.Atoms.flat(fenv, rest)}, i, last), Con{By.Know.lab{}, By.Atoms.know(rest, kenv)}, last, klast), hx0)
    case Fl.Val.word{+n, +w} hx0:
      Empty.absurd(match.caps.res(Fa.Caps.of(Con{Fl.Atom.imm{Fl.Val.word{n, w}}, Fa.Atoms.flat(fenv, rest)}, i, last), Con{By.Know.lab{}, By.Atoms.know(rest, kenv)}, last, klast), hx0)
    case Fl.Val.fun{+fn, +vs} hx0:
      Empty.absurd(match.caps.res(Fa.Caps.of(Con{Fl.Atom.imm{Fl.Val.fun{fn, vs}}, Fa.Atoms.flat(fenv, rest)}, i, last), Con{By.Know.lab{}, By.Atoms.know(rest, kenv)}, last, klast), hx0)
    case Fl.Val.exp{+fn, +vs} hx0:
      Empty.absurd(match.caps.res(Fa.Caps.of(Con{Fl.Atom.imm{Fl.Val.exp{fn, vs}}, Fa.Atoms.flat(fenv, rest)}, i, last), Con{By.Know.lab{}, By.Atoms.know(rest, kenv)}, last, klast), hx0)
    case Fl.Val.con{+a, +b} hx0:
      Empty.absurd(match.caps.res(Fa.Caps.of(Con{Fl.Atom.imm{Fl.Val.con{a, b}}, Fa.Atoms.flat(fenv, rest)}, i, last), Con{By.Know.lab{}, By.Atoms.know(rest, kenv)}, last, klast), hx0)

def caps.step.nil(v: Fl.Val, +rest: List<&2, Cd0.Atom>, +fenv: Fa.Env(), +kenv: List<&2, By.Know>, +i: Nat, +last: List<&2, Fl.Atom>, +klast: List<&2, By.Know>,
  hx: MatchAt(Fl.Atom.imm{v}, By.Know.nil{}),
  h0: match.caps.res(Fa.Caps.of(Fa.Atoms.flat(fenv, rest), i, last), By.Atoms.know(rest, kenv), last, klast)) ->
  match.caps.res(Fa.Caps.of(Con{Fl.Atom.imm{v}, Fa.Atoms.flat(fenv, rest)}, i, last), Con{By.Know.nil{}, By.Atoms.know(rest, kenv)}, last, klast):
  match v hx:
    case Fl.Val.nil{} _:
      match.caps.known(Fa.Caps.of(Fa.Atoms.flat(fenv, rest), i, last), Fl.Atom.imm{Fl.Val.nil{}}, By.Atoms.know(rest, kenv), last, klast, By.Know.nil{}, Unit{}, h0)
    case Fl.Val.lab{+j} hx0:
      Empty.absurd(match.caps.res(Fa.Caps.of(Con{Fl.Atom.imm{Fl.Val.lab{j}}, Fa.Atoms.flat(fenv, rest)}, i, last), Con{By.Know.nil{}, By.Atoms.know(rest, kenv)}, last, klast), hx0)
    case Fl.Val.rfl{} hx0:
      Empty.absurd(match.caps.res(Fa.Caps.of(Con{Fl.Atom.imm{Fl.Val.rfl{}}, Fa.Atoms.flat(fenv, rest)}, i, last), Con{By.Know.nil{}, By.Atoms.know(rest, kenv)}, last, klast), hx0)
    case Fl.Val.opq{} hx0:
      Empty.absurd(match.caps.res(Fa.Caps.of(Con{Fl.Atom.imm{Fl.Val.opq{}}, Fa.Atoms.flat(fenv, rest)}, i, last), Con{By.Know.nil{}, By.Atoms.know(rest, kenv)}, last, klast), hx0)
    case Fl.Val.tup{+q, +a, +b} hx0:
      Empty.absurd(match.caps.res(Fa.Caps.of(Con{Fl.Atom.imm{Fl.Val.tup{q, a, b}}, Fa.Atoms.flat(fenv, rest)}, i, last), Con{By.Know.nil{}, By.Atoms.know(rest, kenv)}, last, klast), hx0)
    case Fl.Val.ctor{+j, +vs} hx0:
      Empty.absurd(match.caps.res(Fa.Caps.of(Con{Fl.Atom.imm{Fl.Val.ctor{j, vs}}, Fa.Atoms.flat(fenv, rest)}, i, last), Con{By.Know.nil{}, By.Atoms.know(rest, kenv)}, last, klast), hx0)
    case Fl.Val.odd{+j} hx0:
      Empty.absurd(match.caps.res(Fa.Caps.of(Con{Fl.Atom.imm{Fl.Val.odd{j}}, Fa.Atoms.flat(fenv, rest)}, i, last), Con{By.Know.nil{}, By.Atoms.know(rest, kenv)}, last, klast), hx0)
    case Fl.Val.nat{+n} hx0:
      Empty.absurd(match.caps.res(Fa.Caps.of(Con{Fl.Atom.imm{Fl.Val.nat{n}}, Fa.Atoms.flat(fenv, rest)}, i, last), Con{By.Know.nil{}, By.Atoms.know(rest, kenv)}, last, klast), hx0)
    case Fl.Val.u32{+n} hx0:
      Empty.absurd(match.caps.res(Fa.Caps.of(Con{Fl.Atom.imm{Fl.Val.u32{n}}, Fa.Atoms.flat(fenv, rest)}, i, last), Con{By.Know.nil{}, By.Atoms.know(rest, kenv)}, last, klast), hx0)
    case Fl.Val.word{+n, +w} hx0:
      Empty.absurd(match.caps.res(Fa.Caps.of(Con{Fl.Atom.imm{Fl.Val.word{n, w}}, Fa.Atoms.flat(fenv, rest)}, i, last), Con{By.Know.nil{}, By.Atoms.know(rest, kenv)}, last, klast), hx0)
    case Fl.Val.fun{+fn, +vs} hx0:
      Empty.absurd(match.caps.res(Fa.Caps.of(Con{Fl.Atom.imm{Fl.Val.fun{fn, vs}}, Fa.Atoms.flat(fenv, rest)}, i, last), Con{By.Know.nil{}, By.Atoms.know(rest, kenv)}, last, klast), hx0)
    case Fl.Val.exp{+fn, +vs} hx0:
      Empty.absurd(match.caps.res(Fa.Caps.of(Con{Fl.Atom.imm{Fl.Val.exp{fn, vs}}, Fa.Atoms.flat(fenv, rest)}, i, last), Con{By.Know.nil{}, By.Atoms.know(rest, kenv)}, last, klast), hx0)
    case Fl.Val.con{+a, +b} hx0:
      Empty.absurd(match.caps.res(Fa.Caps.of(Con{Fl.Atom.imm{Fl.Val.con{a, b}}, Fa.Atoms.flat(fenv, rest)}, i, last), Con{By.Know.nil{}, By.Atoms.know(rest, kenv)}, last, klast), hx0)

def match.caps.step(x: Fl.Atom, k: By.Know, +rest: List<&2, Cd0.Atom>, +fenv: Fa.Env(), +kenv: List<&2, By.Know>, +i: Nat, +last: List<&2, Fl.Atom>, +klast: List<&2, By.Know>,
  hx: MatchAt(x, k),
  h0: match.caps.res(Fa.Caps.of(Fa.Atoms.flat(fenv, rest), i, last), By.Atoms.know(rest, kenv), last, klast),
  h1: match.caps.res(Fa.Caps.of(Fa.Atoms.flat(fenv, rest), 1n+i, last), By.Atoms.know(rest, kenv), last, klast)) ->
  match.caps.res(Fa.Caps.of(Con{x, Fa.Atoms.flat(fenv, rest)}, i, last), Con{k, By.Atoms.know(rest, kenv)}, last, klast):
  match x k hx:
    case Fl.Atom.imm{+v} By.Know.lab{} hx0:
      caps.step.lab(v, rest, fenv, kenv, i, last, klast, hx0, h0)
    case Fl.Atom.imm{+v} By.Know.nil{} hx0:
      caps.step.nil(v, rest, fenv, kenv, i, last, klast, hx0, h0)
    case Fl.Atom.imm{+v} By.Know.imm{} _:
      match.caps.known(Fa.Caps.of(Fa.Atoms.flat(fenv, rest), i, last), Fl.Atom.imm{v}, By.Atoms.know(rest, kenv), last, klast, By.Know.imm{}, Unit{}, h0)
    case Fl.Atom.loc{+j} By.Know.at{_} _:
      match.caps.con(Fa.Caps.of(Fa.Atoms.flat(fenv, rest), 1n+i, last), Fl.Atom.loc{j}, Fl.Atom.loc{i}, By.Atoms.know(rest, kenv), last, klast, By.Know.at{6n}, Unit{}, h1)
    case Fl.Atom.loc{+j} By.Know.list{_, _} _:
      match.caps.con(Fa.Caps.of(Fa.Atoms.flat(fenv, rest), 1n+i, last), Fl.Atom.loc{j}, Fl.Atom.loc{i}, By.Atoms.know(rest, kenv), last, klast, By.Know.at{6n}, Unit{}, h1)
    case Fl.Atom.imm{+v} By.Know.at{+w} hx0:
      Empty.absurd(match.caps.res(Fa.Caps.of(Con{Fl.Atom.imm{v}, Fa.Atoms.flat(fenv, rest)}, i, last), Con{By.Know.at{w}, By.Atoms.know(rest, kenv)}, last, klast), hx0)
    case Fl.Atom.imm{+v} By.Know.list{+k1, +k2} hx0:
      Empty.absurd(match.caps.res(Fa.Caps.of(Con{Fl.Atom.imm{v}, Fa.Atoms.flat(fenv, rest)}, i, last), Con{By.Know.list{k1, k2}, By.Atoms.know(rest, kenv)}, last, klast), hx0)
    case Fl.Atom.loc{+j} By.Know.lab{} hx0:
      Empty.absurd(match.caps.res(Fa.Caps.of(Con{Fl.Atom.loc{j}, Fa.Atoms.flat(fenv, rest)}, i, last), Con{By.Know.lab{}, By.Atoms.know(rest, kenv)}, last, klast), hx0)
    case Fl.Atom.loc{+j} By.Know.nil{} hx0:
      Empty.absurd(match.caps.res(Fa.Caps.of(Con{Fl.Atom.loc{j}, Fa.Atoms.flat(fenv, rest)}, i, last), Con{By.Know.nil{}, By.Atoms.know(rest, kenv)}, last, klast), hx0)
    case Fl.Atom.loc{+j} By.Know.imm{} hx0:
      Empty.absurd(match.caps.res(Fa.Caps.of(Con{Fl.Atom.loc{j}, Fa.Atoms.flat(fenv, rest)}, i, last), Con{By.Know.imm{}, By.Atoms.know(rest, kenv)}, last, klast), hx0)

def match.caps.of(as: List<&2, Cd0.Atom>, +fenv: Fa.Env(), +kenv: List<&2, By.Know>, +i: Nat, +last: List<&2, Fl.Atom>, +klast: List<&2, By.Know>,
  +he: MatchEnv(fenv, kenv), +hlast: MatchAtoms(last, klast)) ->
  match.caps.res(Fa.Caps.of(Fa.Atoms.flat(fenv, as), i, last), By.Atoms.know(as, kenv), last, klast):
  match as:
    case Nil{}:
      ({==}, hlast)
    case Con{+a, +rest}:
      +hs = match.env.sym(fenv, kenv, a, he)
      +hsa = match.sym.at(Fa.Env.sym(fenv, a), By.Atom.know(a, kenv), hs)
      match.caps.step(Fa.Atom.flat(fenv, a), By.Atom.know(a, kenv), rest, fenv, kenv, i, last, klast, hsa,
        match.caps.of(rest, fenv, kenv, i, last, klast, he, hlast),
        match.caps.of(rest, fenv, kenv, 1n+i, last, klast, he, hlast))

def caps.count.le.k(ks: List<&2, By.Know>) -> Le(By.Caps.count(ks), List.length(&2, By.Know, ks)):
  match ks:
    case Nil{}:
      {==}
    case Con{By.Know.at{_}, +rest}:
      caps.count.le.k(rest)
    case Con{By.Know.list{_, _}, +rest}:
      caps.count.le.k(rest)
    case Con{By.Know.lab{}, +rest}:
      K.le.succ(By.Caps.count(rest), List.length(&2, By.Know, rest), caps.count.le.k(rest))
    case Con{By.Know.nil{}, +rest}:
      K.le.succ(By.Caps.count(rest), List.length(&2, By.Know, rest), caps.count.le.k(rest))
    case Con{By.Know.imm{}, +rest}:
      K.le.succ(By.Caps.count(rest), List.length(&2, By.Know, rest), caps.count.le.k(rest))

def atoms.know.len(as: List<&2, Cd0.Atom>, +kenv: List<&2, By.Know>) -> {List.length(&2, By.Know, By.Atoms.know(as, kenv)) == List.length(&2, Cd0.Atom, as) : Nat}:
  match as:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, x => 1n+x, List.length(&2, By.Know, By.Atoms.know(rest, kenv)), List.length(&2, Cd0.Atom, rest), atoms.know.len(rest, kenv))

def caps.count.le(+as: List<&2, Cd0.Atom>, +kenv: List<&2, By.Know>) -> Le(By.Caps.count(By.Atoms.know(as, kenv)), List.length(&2, Cd0.Atom, as)):
  %atoms.know.len(as, kenv) :
    Le(By.Caps.count(By.Atoms.know(as, kenv)), _)
  caps.count.le.k(By.Atoms.know(as, kenv))

# Flat accessors and Claim 1 (own block, r=5 o=5)
# ------------------------------------------------

def Flat.c(r: Fa.Flat) -> Fl.Code:
  match r:
    case Fa.Flat{c, _, _}:
      c

def Flat.bs(r: Fa.Flat) -> List<&2, Fl.Block>:
  match r:
    case Fa.Flat{_, bs, _}:
      bs

def Flat.u(r: Fa.Flat) -> Nat:
  match r:
    case Fa.Flat{_, _, u}:
      u

def is_ret.slim(c: Cd0.Code, h: {By.Code.is_ret(c) == True{} : Bool}) -> By.Slim(c):
  match c h:
    case Cd0.Code.ret{_} _:
      {==}
    case Cd0.Code.lit{+v} h0:
      K.ff(By.Slim(Cd0.Code.lit{v}), h0)
    case Cd0.Code.eval{+a} h0:
      K.ff(By.Slim(Cd0.Code.eval{a}), h0)
    case Cd0.Code.app{+d, +f, +x} h0:
      K.ff(By.Slim(Cd0.Code.app{d, f, x}), h0)
    case Cd0.Code.apply{+t, +f, +p} h0:
      K.ff(By.Slim(Cd0.Code.apply{t, f, p}), h0)
    case Cd0.Code.min{+a, +b} h0:
      K.ff(By.Slim(Cd0.Code.min{a, b}), h0)
    case Cd0.Code.call{+j, +as} h0:
      K.ff(By.Slim(Cd0.Code.call{j, as}), h0)
    case Cd0.Code.jump{+j} h0:
      K.ff(By.Slim(Cd0.Code.jump{j}), h0)
    case Cd0.Code.push{+f, +as, +d} h0:
      K.ff(By.Slim(Cd0.Code.push{f, as, d}), h0)
    case Cd0.Code.clo{+q, +f, +as, +d} h0:
      K.ff(By.Slim(Cd0.Code.clo{q, f, as, d}), h0)
    case Cd0.Code.exp{+f, +as, +d} h0:
      K.ff(By.Slim(Cd0.Code.exp{f, as, d}), h0)
    case Cd0.Code.tup{+q, +a, +b, +d} h0:
      K.ff(By.Slim(Cd0.Code.tup{q, a, b, d}), h0)
    case Cd0.Code.con{+a, +b, +d} h0:
      K.ff(By.Slim(Cd0.Code.con{a, b, d}), h0)
    case Cd0.Code.pap{+k, +q, +a, +d} h0:
      K.ff(By.Slim(Cd0.Code.pap{k, q, a, d}), h0)
    case Cd0.Code.open{+a, +d} h0:
      K.ff(By.Slim(Cd0.Code.open{a, d}), h0)
    case Cd0.Code.split{+q, +a, +d} h0:
      K.ff(By.Slim(Cd0.Code.split{q, a, d}), h0)
    case Cd0.Code.unpair{+a, +d} h0:
      K.ff(By.Slim(Cd0.Code.unpair{a, d}), h0)
    case Cd0.Code.data{+a, +d} h0:
      K.ff(By.Slim(Cd0.Code.data{a, d}), h0)
    case Cd0.Code.rfl{+a, +d} h0:
      K.ff(By.Slim(Cd0.Code.rfl{a, d}), h0)
    case Cd0.Code.cut{+as, +d} h0:
      K.ff(By.Slim(Cd0.Code.cut{as, d}), h0)
    case Cd0.Code.mat{+a, +j, +x, +y} h0:
      K.ff(By.Slim(Cd0.Code.mat{a, j, x, y}), h0)
    case Cd0.Code.case{+a, +j, +n, +x, +y} h0:
      K.ff(By.Slim(Cd0.Code.case{a, j, n, x, y}), h0)
    case Cd0.Code.more{+a, +x, +y} h0:
      K.ff(By.Slim(Cd0.Code.more{a, x, y}), h0)
    case Cd0.Code.stuck{} h0:
      K.ff(By.Slim(Cd0.Code.stuck{}), h0)

def CodeGenLe(+fc: Fl.Code, +senv: Sl.Env, +k: Nt.Exp, +n_loc: Nat, +M: Nat) -> Type:
  @+r: Cd.Out -> TopLe(r, M) -> TopLe(Cd.Ins.code(gen.c(Sl.Code.gen(fc, senv, k, n_loc)), n_loc, r), M)

def code.with.own(fc: Fl.Code, -f: Fl.Code -> Fl.Code, +senv: Sl.Env, +k: Nt.Exp, +n_loc: Nat, +M: Nat,
  h: CodeGenLe(f(fc), senv, k, n_loc, M)) -> CodeGenLe(Fa.Code.with(fc, f), senv, k, n_loc, M):
  match fc h:
    case Fl.Code.stuck{} _:
      +r => hr => ins.stuck.le(n_loc, r, M, hr)
    case Fl.Code.op{_, _} h0:
      h0
    case Fl.Code.push{_, _, _} h0:
      h0
    case Fl.Code.open{_, _} h0:
      h0
    case Fl.Code.more{_, _, _} h0:
      h0
    case Fl.Code.split{_, _, _} h0:
      h0
    case Fl.Code.unpair{_, _} h0:
      h0
    case Fl.Code.pair{_, _, _} h0:
      h0
    case Fl.Code.data{_, _} h0:
      h0
    case Fl.Code.rfl{_, _} h0:
      h0
    case Fl.Code.mat{_, _, _, _} h0:
      h0
    case Fl.Code.norm{_, _} h0:
      h0
    case Fl.Code.arm{_, _, _, _, _, _} h0:
      h0
    case Fl.Code.num{_, _, _, _} h0:
      h0
    case Fl.Code.test{_, _, _, _, _} h0:
      h0
    case Fl.Code.len{_, _, _} h0:
      h0
    case Fl.Code.at{_, _, _, _, _} h0:
      h0
    case Fl.Code.put{_, _, _, _, _, _} h0:
      h0
    case Fl.Code.ret{_} h0:
      h0
    case Fl.Code.eval{_} h0:
      h0
    case Fl.Code.app{_, _, _} h0:
      h0
    case Fl.Code.apply{_, _, _} h0:
      h0
    case Fl.Code.jump{_, _} h0:
      h0
    case Fl.Code.min{_, _} h0:
      h0

def code.or.stuck(fd: Fl.Code, -f: Fl.Code -> Fl.Code -> Fl.Code, +senv: Sl.Env, +k: Nt.Exp, +n_loc: Nat, +M: Nat,
  h: CodeGenLe(f(Fl.Code.stuck{}, fd), senv, k, n_loc, M)) -> CodeGenLe(Fa.Code.or(Fl.Code.stuck{}, fd, f), senv, k, n_loc, M):
  match fd h:
    case Fl.Code.stuck{} _:
      +r => hr => ins.stuck.le(n_loc, r, M, hr)
    case Fl.Code.op{_, _} h0:
      h0
    case Fl.Code.push{_, _, _} h0:
      h0
    case Fl.Code.open{_, _} h0:
      h0
    case Fl.Code.more{_, _, _} h0:
      h0
    case Fl.Code.split{_, _, _} h0:
      h0
    case Fl.Code.unpair{_, _} h0:
      h0
    case Fl.Code.pair{_, _, _} h0:
      h0
    case Fl.Code.data{_, _} h0:
      h0
    case Fl.Code.rfl{_, _} h0:
      h0
    case Fl.Code.mat{_, _, _, _} h0:
      h0
    case Fl.Code.norm{_, _} h0:
      h0
    case Fl.Code.arm{_, _, _, _, _, _} h0:
      h0
    case Fl.Code.num{_, _, _, _} h0:
      h0
    case Fl.Code.test{_, _, _, _, _} h0:
      h0
    case Fl.Code.len{_, _, _} h0:
      h0
    case Fl.Code.at{_, _, _, _, _} h0:
      h0
    case Fl.Code.put{_, _, _, _, _, _} h0:
      h0
    case Fl.Code.ret{_} h0:
      h0
    case Fl.Code.eval{_} h0:
      h0
    case Fl.Code.app{_, _, _} h0:
      h0
    case Fl.Code.apply{_, _, _} h0:
      h0
    case Fl.Code.jump{_, _} h0:
      h0
    case Fl.Code.min{_, _} h0:
      h0

def code.or.own(fc: Fl.Code, fd: Fl.Code, -f: Fl.Code -> Fl.Code -> Fl.Code, +senv: Sl.Env, +k: Nt.Exp, +n_loc: Nat, +M: Nat,
  h: CodeGenLe(f(fc, fd), senv, k, n_loc, M)) -> CodeGenLe(Fa.Code.or(fc, fd, f), senv, k, n_loc, M):
  match fc h:
    case Fl.Code.stuck{} h0:
      code.or.stuck(fd, f, senv, k, n_loc, M, h0)
    case Fl.Code.op{_, _} h0:
      h0
    case Fl.Code.push{_, _, _} h0:
      h0
    case Fl.Code.open{_, _} h0:
      h0
    case Fl.Code.more{_, _, _} h0:
      h0
    case Fl.Code.split{_, _, _} h0:
      h0
    case Fl.Code.unpair{_, _} h0:
      h0
    case Fl.Code.pair{_, _, _} h0:
      h0
    case Fl.Code.data{_, _} h0:
      h0
    case Fl.Code.rfl{_, _} h0:
      h0
    case Fl.Code.mat{_, _, _, _} h0:
      h0
    case Fl.Code.norm{_, _} h0:
      h0
    case Fl.Code.arm{_, _, _, _, _, _} h0:
      h0
    case Fl.Code.num{_, _, _, _} h0:
      h0
    case Fl.Code.test{_, _, _, _, _} h0:
      h0
    case Fl.Code.len{_, _, _} h0:
      h0
    case Fl.Code.at{_, _, _, _, _} h0:
      h0
    case Fl.Code.put{_, _, _, _, _, _} h0:
      h0
    case Fl.Code.ret{_} h0:
      h0
    case Fl.Code.eval{_} h0:
      h0
    case Fl.Code.app{_, _, _} h0:
      h0
    case Fl.Code.apply{_, _, _} h0:
      h0
    case Fl.Code.jump{_, _} h0:
      h0
    case Fl.Code.min{_, _} h0:
      h0

def flat.with.own(r: Fa.Flat, -f: Fl.Code -> Fl.Code, +senv: Sl.Env, +k: Nt.Exp, +n_loc: Nat, +M: Nat,
  h: CodeGenLe(f(Flat.c(r)), senv, k, n_loc, M)) -> CodeGenLe(Flat.c(Fa.Flat.with(r, f)), senv, k, n_loc, M):
  match r h:
    case Fa.Flat{+c, _, _} h0:
      code.with.own(c, f, senv, k, n_loc, M, h0)

def flat.or.of.own(r: Fa.Flat, +fc: Fl.Code, -f: Fl.Code -> Fl.Code -> Fl.Code, +senv: Sl.Env, +k: Nt.Exp, +n_loc: Nat, +M: Nat,
  h: CodeGenLe(f(fc, Flat.c(r)), senv, k, n_loc, M)) -> CodeGenLe(Flat.c(Fa.Flat.or.of(r, fc, f)), senv, k, n_loc, M):
  match r h:
    case Fa.Flat{+fd, _, _} h0:
      code.or.own(fc, fd, f, senv, k, n_loc, M, h0)

def flat.or.own(r: Fa.Flat, next: List<&2, Fl.Block> -> Nat -> Fa.Flat, -f: Fl.Code -> Fl.Code -> Fl.Code, +senv: Sl.Env, +k: Nt.Exp, +n_loc: Nat, +M: Nat,
  h: @+fc: Fl.Code -> @+bs: List<&2, Fl.Block> -> @+u: Nat -> {r == Fa.Flat{fc, bs, u} : Fa.Flat} -> CodeGenLe(f(fc, Flat.c(next(bs, u))), senv, k, n_loc, M)) ->
  CodeGenLe(Flat.c(Fa.Flat.or(r, next, f)), senv, k, n_loc, M):
  match r h:
    case Fa.Flat{+fc, +bs, +u} h0:
      flat.or.of.own(next(bs, u), fc, f, senv, k, n_loc, M, h0(fc, bs, u, {==}))

def WrapCon(acc: List<&2, Fl.Atom>, k_fn: Nt.Fn, p: Fl.Atom, +m: Nat) -> Fl.Code:
  match acc:
    case Nil{}:
      Fl.Code.jump{k_fn, [p]}
    case Con{a, rest}:
      Fl.Code.op{Fl.Op.con{a, p}, WrapCon(rest, k_fn, Fl.Atom.loc{m}, 1n+m)}

def wrap.con.own(acc: List<&2, Fl.Atom>, +k_fn: Nt.Fn, +p: Fl.Atom, +m: Nat, +senv: Sl.Env, +k: Nt.Exp, +n_loc: Nat, +M: Nat,
  +hsenv: EnvS(senv), +hk: Le(Exp.s(k), 1n),
  hM: Le(Nat.mul(16n, Nat.add(Nat.add(n_loc, List.length(&2, Fl.Atom, acc)), 2n)), M)) ->
  CodeGenLe(WrapCon(acc, k_fn, p, m), senv, k, n_loc, M):
  match acc hM:
    case Nil{} hM0:
      +r => hr =>
        jump.put.le(Sl.Atom.exps.then(senv, [p], [k]), Cd.Word32.fn{k_fn}, 0n, n_loc, r, M,
          (atom.exp.s1(senv, p, hsenv), (hk, Unit{})),
          Li.lin([n_loc, M], [Li.Hy{1n, Li.Ex.mul{16n, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}, Li.Ex.k{2n}}}, Li.Ex.v{1n}}],
            Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}}, Li.Ex.v{1n}, {==}, (hM0, {==})), hr)
    case Con{+a, +rest} +hM0:
      +r => hr =>
        (%Equal.sym(Nt.Ins, gen.c(Sl.Code.gen(Fl.Code.op{Fl.Op.con{a, p}, WrapCon(rest, k_fn, Fl.Atom.loc{m}, 1n+m)}, senv, k, n_loc)),
          Nt.Ins.call{Sl.Rt.cons(), [Sl.Atom.exp(senv, a), Sl.Atom.exp(senv, p)], gen.c(Sl.Code.gen(WrapCon(rest, k_fn, Fl.Atom.loc{m}, 1n+m), Sl.Env.snoc(senv, Nt.Exp.loc{n_loc}), k, 1n+n_loc))},
          gen.with.c(Sl.Code.gen(WrapCon(rest, k_fn, Fl.Atom.loc{m}, 1n+m), Sl.Env.snoc(senv, Nt.Exp.loc{n_loc}), k, 1n+n_loc), Fl.Op.room(Fl.Op.con{a, p}), d => Sl.Op.ins(Fl.Op.con{a, p}, senv, n_loc, d))) : TopLe(Cd.Ins.code(_, n_loc, r), M);
         call.put.le([Sl.Atom.exp(senv, a), Sl.Atom.exp(senv, p)], Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{Sl.Rt.cons()}}, Cd.Word32.k{0}}, n_loc, 0n, n_loc,
           Cd.Ins.code(gen.c(Sl.Code.gen(WrapCon(rest, k_fn, Fl.Atom.loc{m}, 1n+m), Sl.Env.snoc(senv, Nt.Exp.loc{n_loc}), k, 1n+n_loc)), 1n+n_loc, r), M,
           (atom.exp.s1(senv, a, hsenv), (atom.exp.s1(senv, p, hsenv), Unit{})),
           Li.lin([n_loc, List.length(&2, Fl.Atom, rest), M], [Li.Hy{1n, Li.Ex.mul{16n, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, Li.Ex.k{2n}}}, Li.Ex.v{2n}}],
             Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Ex.v{2n}, {==}, (hM0, {==})),
           Li.lin([n_loc, List.length(&2, Fl.Atom, rest), M], [Li.Hy{1n, Li.Ex.mul{16n, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, Li.Ex.k{2n}}}, Li.Ex.v{2n}}],
             Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}}, Li.Ex.v{2n}, {==}, (hM0, {==})),
           wrap.con.own(rest, k_fn, Fl.Atom.loc{m}, 1n+m, Sl.Env.snoc(senv, Nt.Exp.loc{n_loc}), k, 1n+n_loc, M,
             env.snoc.s1(senv, Nt.Exp.loc{n_loc}, hsenv, {==}), hk,
             Li.lin([n_loc, List.length(&2, Fl.Atom, rest), M], [Li.Hy{1n, Li.Ex.mul{16n, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, Li.Ex.k{2n}}}, Li.Ex.v{2n}}],
               Li.Ex.mul{16n, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.k{2n}}}, Li.Ex.v{2n}, {==}, (hM0, {==})), r, hr)))

def atoms.list.own.go(as: List<&2, Fl.Atom>, +acc: List<&2, Fl.Atom>, +n_fl: Nat, +k_fn: Nt.Fn, +senv: Sl.Env, +k: Nt.Exp, +n_loc: Nat, +M: Nat,
  +hsenv: EnvS(senv), +hk: Le(Exp.s(k), 1n),
  hM: Le(Nat.mul(16n, Nat.add(Nat.add(Nat.add(n_loc, List.length(&2, Fl.Atom, as)), List.length(&2, Fl.Atom, acc)), 2n)), M)) ->
  CodeGenLe(Fa.Atoms.list(as, n_fl, p => m => WrapCon(acc, k_fn, p, m)), senv, k, n_loc, M):
  match as hM:
    case Nil{} hM0:
      wrap.con.own(acc, k_fn, Fl.Atom.imm{Fl.Val.nil{}}, n_fl, senv, k, n_loc, M, hsenv, hk,
        Li.lin([n_loc, List.length(&2, Fl.Atom, acc), M], [Li.Hy{1n, Li.Ex.mul{16n, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}, Li.Ex.v{1n}}, Li.Ex.k{2n}}}, Li.Ex.v{2n}}],
          Li.Ex.mul{16n, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.k{2n}}}, Li.Ex.v{2n}, {==}, (hM0, {==})))
    case Con{+a, +rest} hM0:
      atoms.list.own.go(rest, Con{a, acc}, n_fl, k_fn, senv, k, n_loc, M, hsenv, hk,
        Li.lin([n_loc, List.length(&2, Fl.Atom, rest), List.length(&2, Fl.Atom, acc), M],
          [Li.Hy{1n, Li.Ex.mul{16n, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, Li.Ex.v{2n}}, Li.Ex.k{2n}}}, Li.Ex.v{3n}}],
          Li.Ex.mul{16n, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}}, Li.Ex.k{2n}}}, Li.Ex.v{3n}, {==}, (hM0, {==})))

def atoms.list.own.step(+as: List<&2, Fl.Atom>, +n_fl: Nat, +k_fn: Nt.Fn, +senv: Sl.Env, +k: Nt.Exp, +n_loc: Nat, +M: Nat,
  +hsenv: EnvS(senv), +hk: Le(Exp.s(k), 1n),
  hM: Le(Nat.mul(16n, Nat.add(Nat.add(n_loc, List.length(&2, Fl.Atom, as)), 2n)), M)) ->
  CodeGenLe(Fa.Atoms.list(as, n_fl, p => m => Fl.Code.jump{k_fn, [p]}), senv, k, n_loc, M):
  atoms.list.own.go(as, Nil{}, n_fl, k_fn, senv, k, n_loc, M, hsenv, hk,
    Li.lin([n_loc, List.length(&2, Fl.Atom, as), M],
      [Li.Hy{1n, Li.Ex.mul{16n, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.k{2n}}}, Li.Ex.v{2n}}],
      Li.Ex.mul{16n, Li.Ex.add{Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.k{0n}}, Li.Ex.k{2n}}}, Li.Ex.v{2n}, {==}, (hM, {==})))

def args.cost.ge(as: List<&2, Cd0.Atom>, +kenv: List<&2, By.Know>) -> Le(Nat.mul(16n, List.length(&2, Cd0.Atom, as)), By.Args.cost(as, kenv, 5n)):
  match as:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      Li.lin([List.length(&2, Cd0.Atom, rest), By.Atom.price(a, kenv, 5n), By.Args.cost(rest, kenv, 5n)],
        [Li.Hy{1n, Li.Ex.mul{16n, Li.Ex.v{0n}}, Li.Ex.v{2n}}],
        Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}},
        Li.Ex.add{Li.Ex.k{22n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, {==}, (args.cost.ge(rest, kenv), {==}))

def atoms.flat.len(+fenv: Fa.Env(), as: List<&2, Cd0.Atom>) -> {List.length(&2, Fl.Atom, Fa.Atoms.flat(fenv, as)) == List.length(&2, Cd0.Atom, as) : Nat}:
  match as:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, x => 1n+x, List.length(&2, Fl.Atom, Fa.Atoms.flat(fenv, rest)), List.length(&2, Cd0.Atom, rest), atoms.flat.len(fenv, rest))

type LitK is Data:
  LitK.ret{}
  LitK.left{q: Bk.Quan, b: Cd0.Val, k: LitK}
  LitK.right{q: Bk.Quan, x: Fl.Atom, k: LitK}

def LitK.app(lk: LitK, a: Fl.Atom, +n: Nat) -> Fl.Code:
  match lk:
    case LitK.ret{}:
      Fl.Code.ret{a}
    case LitK.left{q, b, k}:
      Fa.Lit.code(b, n, y => +n3 => Fl.Code.op{Fl.Op.tup{q, a, y}, LitK.app(k, Fl.Atom.loc{n3}, 1n+n3)})
    case LitK.right{q, x, k}:
      Fl.Code.op{Fl.Op.tup{q, x, a}, LitK.app(k, Fl.Atom.loc{n}, 1n+n)}

def lit.tup.own(x: Maybe<&2, Fl.Val>, +q: Bk.Quan, +a: Cd0.Val, +b: Cd0.Val, +n_fl: Nat, +lk: LitK, +senv: Sl.Env, +k: Nt.Exp, +n_loc: Nat, +extra: Nat, +M: Nat,
  +hsenv: EnvS(senv), +hk: Le(Exp.s(k), 1n),
  hgo: @+a0: Fl.Atom -> @+m_fl: Nat -> @+senv2: Sl.Env -> @+n2: Nat ->
    EnvS(senv2) -> Le(Nat.add(Nat.mul(16n, Nat.add(n2, 2n)), extra), M) -> CodeGenLe(LitK.app(lk, a0, m_fl), senv2, k, n2, M),
  +hM0: Le(Nat.add(Nat.mul(16n, Nat.add(n_loc, 2n)), Nat.add(Nat.add(103n, Nat.add(By.Lit.cost(a, 5n, 5n), By.Lit.cost(b, 5n, 5n))), extra)), M),
  ih_ab: (@+a0: Fl.Atom -> @+m_fl: Nat -> @+senv2: Sl.Env -> @+n2: Nat ->
    EnvS(senv2) -> Le(Nat.add(Nat.mul(16n, Nat.add(n2, 2n)), extra), M) -> CodeGenLe(LitK.app(lk, a0, m_fl), senv2, k, n2, M)) ->
    CodeGenLe(Fa.Lit.code(a, n_fl, x0 => n2 => Fa.Lit.code(b, n2, y => +n3 => Fl.Code.op{Fl.Op.tup{q, x0, y}, LitK.app(lk, Fl.Atom.loc{n3}, 1n+n3)})), senv, k, n_loc, M)) ->
  CodeGenLe(Fa.Lit.or(x, n_fl, a0 => m => LitK.app(lk, a0, m), go2 => Fa.Lit.code(a, n_fl, x0 => n2 => Fa.Lit.code(b, n2, y => +n3 => Fl.Code.op{Fl.Op.tup{q, x0, y}, go2(Fl.Atom.loc{n3}, 1n+n3)}))), senv, k, n_loc, M):
  match x:
    case Some{+w}:
      hgo(Fl.Atom.imm{w}, n_fl, senv, n_loc, hsenv,
        Li.lin([n_loc, By.Lit.cost(a, 5n, 5n), By.Lit.cost(b, 5n, 5n), extra, M],
          [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{103n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Ex.v{4n}}],
          Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}}, Li.Ex.v{3n}}, Li.Ex.v{4n}, {==}, (hM0, {==})))
    case None{}:
      ih_ab(hgo)

def lit.code.own(v: Cd0.Val, +n_fl: Nat, +lk: LitK, +senv: Sl.Env, +k: Nt.Exp, +n_loc: Nat, +extra: Nat, +M: Nat,
  +hsenv: EnvS(senv), +hk: Le(Exp.s(k), 1n),
  hgo: @+a: Fl.Atom -> @+m_fl: Nat -> @+senv2: Sl.Env -> @+n2: Nat ->
    EnvS(senv2) -> Le(Nat.add(Nat.mul(16n, Nat.add(n2, 2n)), extra), M) -> CodeGenLe(LitK.app(lk, a, m_fl), senv2, k, n2, M),
  hM: Le(Nat.add(Nat.mul(16n, Nat.add(n_loc, 2n)), Nat.add(By.Lit.cost(v, 5n, 5n), extra)), M)) ->
  CodeGenLe(Fa.Lit.code(v, n_fl, a0 => m => LitK.app(lk, a0, m)), senv, k, n_loc, M):
  match v hM:
    case Cd0.Val.lab{+j} hM0:
      hgo(Fl.Atom.imm{Fl.Val.lab{j}}, n_fl, senv, n_loc, hsenv, hM0)
    case Cd0.Val.rfl{} hM0:
      hgo(Fl.Atom.imm{Fl.Val.rfl{}}, n_fl, senv, n_loc, hsenv, hM0)
    case Cd0.Val.opq{} hM0:
      hgo(Fl.Atom.imm{Fl.Val.rfl{}}, n_fl, senv, n_loc, hsenv, hM0)
    case Cd0.Val.fun{_, _, _} hM0:
      hgo(Fl.Atom.imm{Fl.Val.rfl{}}, n_fl, senv, n_loc, hsenv, hM0)
    case Cd0.Val.exp{_, _} hM0:
      hgo(Fl.Atom.imm{Fl.Val.rfl{}}, n_fl, senv, n_loc, hsenv, hM0)
    case Cd0.Val.pap{_, _, _} hM0:
      hgo(Fl.Atom.imm{Fl.Val.rfl{}}, n_fl, senv, n_loc, hsenv, hM0)
    case Cd0.Val.nil{} hM0:
      hgo(Fl.Atom.imm{Fl.Val.rfl{}}, n_fl, senv, n_loc, hsenv, hM0)
    case Cd0.Val.con{_, _} hM0:
      hgo(Fl.Atom.imm{Fl.Val.rfl{}}, n_fl, senv, n_loc, hsenv, hM0)
    case Cd0.Val.tup{+q, +a, +b} +hM0:
      lit.tup.own(Fc.Lit.number(Cd0.Val.tup{q, a, b}), q, a, b, n_fl, lk, senv, k, n_loc, extra, M, hsenv, hk, hgo, hM0,
        hgo0 =>
        lit.code.own(a, n_fl, LitK.left{q, b, lk},
          senv, k, n_loc, Nat.add(103n, Nat.add(By.Lit.cost(b, 5n, 5n), extra)), M, hsenv, hk,
          +x => +n2 => +senv2 => +nl2 => +hsenv2 => +hM2 =>
            lit.code.own(b, n2, LitK.right{q, x, lk},
              senv2, k, nl2, Nat.add(103n, extra), M, hsenv2, hk,
              +y => +n3 => +senv3 => +nl3 => +hsenv3 => +hM3 => +r => hr =>
                (%Equal.sym(Nt.Ins, gen.c(Sl.Code.gen(Fl.Code.op{Fl.Op.tup{q, x, y}, LitK.app(lk, Fl.Atom.loc{n3}, 1n+n3)}, senv3, k, nl3)),
                  Nt.Ins.cell{Nt.Cell.pair{q}, [Sl.Atom.exp(senv3, x), Sl.Atom.exp(senv3, y)], gen.c(Sl.Code.gen(LitK.app(lk, Fl.Atom.loc{n3}, 1n+n3), Sl.Env.snoc(senv3, Nt.Exp.loc{nl3}), k, 1n+nl3))},
                  gen.with.c(Sl.Code.gen(LitK.app(lk, Fl.Atom.loc{n3}, 1n+n3), Sl.Env.snoc(senv3, Nt.Exp.loc{nl3}), k, 1n+nl3), Fl.Op.room(Fl.Op.tup{q, x, y}), d => Sl.Op.ins(Fl.Op.tup{q, x, y}, senv3, nl3, d))) : TopLe(Cd.Ins.code(_, nl3, r), M);
                 cell.put.le(Nt.Cell.pair{q}, [Sl.Atom.exp(senv3, x), Sl.Atom.exp(senv3, y)], nl3,
                   Cd.Ins.code(gen.c(Sl.Code.gen(LitK.app(lk, Fl.Atom.loc{n3}, 1n+n3), Sl.Env.snoc(senv3, Nt.Exp.loc{nl3}), k, 1n+nl3)), 1n+nl3, r), M,
                   (atom.exp.s1(senv3, x, hsenv3), (atom.exp.s1(senv3, y, hsenv3), Unit{})),
                   Li.lin([nl3, extra, M], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}}, Li.Ex.add{Li.Ex.k{103n}, Li.Ex.v{1n}}}, Li.Ex.v{2n}}],
                     Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Ex.v{2n}, {==}, (hM3, {==})),
                   Li.lin([nl3, extra, M], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}}, Li.Ex.add{Li.Ex.k{103n}, Li.Ex.v{1n}}}, Li.Ex.v{2n}}],
                     Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}}, Li.Ex.v{2n}, {==}, (hM3, {==})),
                   hgo0(Fl.Atom.loc{n3}, 1n+n3, Sl.Env.snoc(senv3, Nt.Exp.loc{nl3}), 1n+nl3, env.snoc.s1(senv3, Nt.Exp.loc{nl3}, hsenv3, {==}),
                     Li.lin([nl3, extra, M], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}}, Li.Ex.add{Li.Ex.k{103n}, Li.Ex.v{1n}}}, Li.Ex.v{2n}}],
                       Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.k{2n}}}, Li.Ex.v{1n}}, Li.Ex.v{2n}, {==}, (hM3, {==})), r, hr))),
              Li.lin([nl2, By.Lit.cost(b, 5n, 5n), extra, M],
                [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}}, Li.Ex.add{Li.Ex.k{103n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.v{3n}}],
                Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{103n}, Li.Ex.v{2n}}}}, Li.Ex.v{3n}, {==}, (hM2, {==}))),
          Li.lin([n_loc, By.Lit.cost(a, 5n, 5n), By.Lit.cost(b, 5n, 5n), extra, M],
            [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{103n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Ex.v{4n}}],
            Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{103n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}}, Li.Ex.v{4n}, {==}, (hM0, {==}))))

def lets.cost.ge(n: Nat) -> Le(Nat.mul(16n, n), By.Lets.cost(n, 5n)):
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      Li.lin([p, By.Lets.cost(p, 5n)], [Li.Hy{1n, Li.Ex.mul{16n, Li.Ex.v{0n}}, Li.Ex.v{1n}}],
        Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.k{79n}, Li.Ex.v{1n}}, {==}, (lets.cost.ge(p), {==}))

def TreeCostIs1000(t: Sl.Tree, +u: Sl.Tree) -> Data:
  match t:
    case Sl.Tree.none{}:
      Unit
    case Sl.Tree.leaf{}:
      {By.Tree.cost(u) == 1000n : Nat}
    case Sl.Tree.node{}:
      {By.Tree.cost(u) == 1000n : Nat}

def TreeArity(t: Sl.Tree, +r: Nat) -> Data:
  match t:
    case Sl.Tree.none{}:
      Unit
    case Sl.Tree.leaf{}:
      {r == 1n : Nat}
    case Sl.Tree.node{}:
      {r == 2n : Nat}

def tree.cost.leaf(bl: Bool, bn: Bool) ->
  TreeCostIs1000(Sl.Tree.if(bl, Sl.Tree.leaf{}), Sl.Tree.or(Sl.Tree.if(bl, Sl.Tree.leaf{}), Sl.Tree.if(bn, Sl.Tree.node{}))):
  match bl:
    case True{}:
      {==}
    case False{}:
      Unit{}

def tree.cost.node(bl: Bool, bn: Bool) ->
  TreeCostIs1000(Sl.Tree.if(bn, Sl.Tree.node{}), Sl.Tree.or(Sl.Tree.if(bl, Sl.Tree.leaf{}), Sl.Tree.if(bn, Sl.Tree.node{}))):
  match bl bn:
    case True{} True{}:
      {==}
    case False{} True{}:
      {==}
    case _ False{}:
      Unit{}

def tree.cost.of(+j: List<&2, Word(8n)>, r: Nat) -> TreeCostIs1000(Sl.Tree.of(j, r), Sl.Tree.named(j)):
  match r:
    case 0n:
      Unit{}
    case 1n:
      tree.cost.leaf(Nm.Name.same(j, Sl.Name.leaf()), Nm.Name.same(j, Sl.Name.node()))
    case 2n:
      tree.cost.node(Nm.Name.same(j, Sl.Name.leaf()), Nm.Name.same(j, Sl.Name.node()))
    case 3n+_:
      Unit{}

def tree.of.r.if(b: Bool, t: Sl.Tree, +r: Nat, +h: TreeArity(t, r)) -> TreeArity(Sl.Tree.if(b, t), r):
  match b:
    case True{}:
      h
    case False{}:
      Unit{}

def tree.of.r(j: List<&2, Word(8n)>, r: Nat) -> TreeArity(Sl.Tree.of(j, r), r):
  match r:
    case 0n:
      Unit{}
    case 1n:
      tree.of.r.if(Nm.Name.same(j, Sl.Name.leaf()), Sl.Tree.leaf{}, 1n, {==})
    case 2n:
      tree.of.r.if(Nm.Name.same(j, Sl.Name.node()), Sl.Tree.node{}, 2n, {==})
    case 3n+_:
      Unit{}

def arm.gen.let(+sp0: Nt.Special, +r0: Nat, +j: List<&2, Word(8n)>, +n_loc: Nat, +senv1: Sl.Env, +k: Nt.Exp, +n_fl: Nat, +M: Nat, +ch: Fl.Code, +cost_h: Nat,
  hsenv1: EnvS(senv1), hnfl1: {Env.n(senv1) == 1n+n_fl : Nat},
  +hM0: Le(Nat.add(Nat.mul(16n, Nat.add(1n+n_loc, 6n)), Nat.add(Nat.add(130n, Nat.add(By.Lets.cost(r0, 5n), By.Tree.cost(Sl.Tree.named(j)))), cost_h)), M),
  ih: @+senv2: Sl.Env -> @+n2: Nat -> EnvS(senv2) -> {Env.n(senv2) == Nat.add(r0, 1n+n_fl) : Nat} ->
    Le(Nat.add(Nat.mul(16n, Nat.add(n2, 6n)), cost_h), M) -> CodeGenLe(ch, senv2, k, n2, M)) ->
  @+r: Cd.Out -> TopLe(r, M) -> TopLe(Cd.Ins.code(gen.c(Sl.Gen.with(Sl.Code.gen(ch, Sl.Env.with(Sl.Exp.locs(r0, 1n+n_loc, Nil{}), senv1), k, Nat.add(r0, 1n+n_loc)), 0n, c => Sl.Ins.fields(r0, j, Nt.Exp.loc{n_loc}, 0n, c))), 1n+n_loc, r), M):
  +n1 : Nat = 1n+n_loc
  +senv2 = Sl.Env.with(Sl.Exp.locs(r0, n1, Nil{}), senv1)
  +hn2 : {Env.n(senv2) == Nat.add(r0, 1n+n_fl) : Nat} =
    Equal.trans(Nat, Env.n(senv2), Nat.add(List.length(&2, Nt.Exp, Sl.Exp.locs(r0, n1, Nil{})), Env.n(senv1)), Nat.add(r0, 1n+n_fl),
      env.with.n(Sl.Exp.locs(r0, n1, Nil{}), senv1),
      (%Equal.sym(Nat, List.length(&2, Nt.Exp, Sl.Exp.locs(r0, n1, Nil{})), r0,
        Equal.trans(Nat, List.length(&2, Nt.Exp, Sl.Exp.locs(r0, n1, Nil{})), Nat.add(r0, 0n), r0, exp.locs.len(r0, n1, Nil{}), K.add.zero(r0))) : {Nat.add(_, Env.n(senv1)) == Nat.add(r0, 1n+n_fl) : Nat};
       Equal.cong(Nat, Nat, x => Nat.add(r0, x), Env.n(senv1), 1n+n_fl, hnfl1)))
  hih : CodeGenLe(ch, senv2, k, Nat.add(r0, n1), M) =
    ih(senv2, Nat.add(r0, n1), env.with.s1(Sl.Exp.locs(r0, n1, Nil{}), senv1, exp.locs.s1(r0, n1, Nil{}, Unit{}), hsenv1), hn2,
      Li.lin([n_loc, r0, By.Lets.cost(r0, 5n), By.Tree.cost(Sl.Tree.named(j)), cost_h, M],
        [Li.Hy{1n, Li.Ex.mul{16n, Li.Ex.v{1n}}, Li.Ex.v{2n}},
         Li.Hy{1n, Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.k{6n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{130n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}, Li.Ex.v{4n}}}, Li.Ex.v{5n}}],
        Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Ex.k{6n}}}, Li.Ex.v{4n}}, Li.Ex.v{5n}, {==}, (lets.cost.ge(r0), (hM0, {==}))))
  +r => hr =>
    (%Equal.sym(Nt.Ins, gen.c(Sl.Gen.with(Sl.Code.gen(ch, senv2, k, Nat.add(r0, n1)), 0n, c => Sl.Ins.fields(r0, j, Nt.Exp.loc{n_loc}, 0n, c))),
      Sl.Ins.fields(r0, j, Nt.Exp.loc{n_loc}, 0n, gen.c(Sl.Code.gen(ch, senv2, k, Nat.add(r0, n1)))),
      gen.with.c(Sl.Code.gen(ch, senv2, k, Nat.add(r0, n1)), 0n, c => Sl.Ins.fields(r0, j, Nt.Exp.loc{n_loc}, 0n, c))) : TopLe(Cd.Ins.code(_, n1, r), M);
     ins.fields.le(r0, j, n_loc, 0n, gen.c(Sl.Code.gen(ch, senv2, k, Nat.add(r0, n1))), n1, r, M,
       Li.lin([n_loc, r0, By.Lets.cost(r0, 5n), By.Tree.cost(Sl.Tree.named(j)), cost_h, M],
         [Li.Hy{1n, Li.Ex.mul{16n, Li.Ex.v{1n}}, Li.Ex.v{2n}},
          Li.Hy{1n, Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.k{6n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{130n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}, Li.Ex.v{4n}}}, Li.Ex.v{5n}}],
         Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}}, Li.Ex.v{5n}, {==}, (lets.cost.ge(r0), (hM0, {==}))),
       hih(r, hr)))

def arm.gen.none(sp: Nt.Special, +r0: Nat, +j: List<&2, Word(8n)>, +n_loc: Nat, +senv1: Sl.Env, +k: Nt.Exp, +n_fl: Nat, +M: Nat, +ch: Fl.Code, +cost_h: Nat,
  hsenv1: EnvS(senv1), hnfl1: {Env.n(senv1) == 1n+n_fl : Nat},
  hM: Le(Nat.add(Nat.mul(16n, Nat.add(1n+n_loc, 6n)), Nat.add(Nat.add(130n, Nat.add(By.Fields.cost(sp, r0, 5n), By.Tree.cost(Sl.Tree.named(j)))), cost_h)), M),
  ih: @+senv2: Sl.Env -> @+n2: Nat -> EnvS(senv2) -> {Env.n(senv2) == Nat.add(r0, 1n+n_fl) : Nat} ->
    Le(Nat.add(Nat.mul(16n, Nat.add(n2, 6n)), cost_h), M) -> CodeGenLe(ch, senv2, k, n2, M)) ->
  @+r: Cd.Out -> TopLe(r, M) -> TopLe(Cd.Ins.code(gen.c(Sl.Arm.gen(Sl.Fields.of(sp), Sl.Tree.none{}, r0, j, Nt.Exp.loc{n_loc}, 1n+n_loc, senv1, env2 => n2 => Sl.Code.gen(ch, env2, k, n2))), 1n+n_loc, r), M):
  match sp hM:
    case Nt.Special.none{} hM0:
      +n1 : Nat = 1n+n_loc
      +senv2 = Sl.Env.with(Sl.Exp.loads(r0, n_loc, 0n), senv1)
      +hn2 : {Env.n(senv2) == Nat.add(r0, 1n+n_fl) : Nat} =
        Equal.trans(Nat, Env.n(senv2), Nat.add(List.length(&2, Nt.Exp, Sl.Exp.loads(r0, n_loc, 0n)), Env.n(senv1)), Nat.add(r0, 1n+n_fl),
          env.with.n(Sl.Exp.loads(r0, n_loc, 0n), senv1),
          (%Equal.sym(Nat, List.length(&2, Nt.Exp, Sl.Exp.loads(r0, n_loc, 0n)), r0, exp.loads.len(r0, n_loc, 0n)) : {Nat.add(_, Env.n(senv1)) == Nat.add(r0, 1n+n_fl) : Nat};
           Equal.cong(Nat, Nat, x => Nat.add(r0, x), Env.n(senv1), 1n+n_fl, hnfl1)))
      ih(senv2, n1, env.with.s1(Sl.Exp.loads(r0, n_loc, 0n), senv1, exp.loads.s1(r0, n_loc, 0n), hsenv1), hn2,
        Li.lin([n_loc, By.Tree.cost(Sl.Tree.named(j)), cost_h, M],
          [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.k{6n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{130n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.v{1n}}}, Li.Ex.v{2n}}}, Li.Ex.v{3n}}],
          Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.k{6n}}}, Li.Ex.v{2n}}, Li.Ex.v{3n}, {==}, (hM0, {==})))
    case Nt.Special.zero{} hM0:
      arm.gen.let(Nt.Special.zero{}, r0, j, n_loc, senv1, k, n_fl, M, ch, cost_h, hsenv1, hnfl1, hM0, ih)
    case Nt.Special.succ{} hM0:
      arm.gen.let(Nt.Special.succ{}, r0, j, n_loc, senv1, k, n_fl, M, ch, cost_h, hsenv1, hnfl1, hM0, ih)
    case Nt.Special.wnil{} hM0:
      arm.gen.let(Nt.Special.wnil{}, r0, j, n_loc, senv1, k, n_fl, M, ch, cost_h, hsenv1, hnfl1, hM0, ih)
    case Nt.Special.wcon{} hM0:
      arm.gen.let(Nt.Special.wcon{}, r0, j, n_loc, senv1, k, n_fl, M, ch, cost_h, hsenv1, hnfl1, hM0, ih)
    case Nt.Special.u32{} hM0:
      arm.gen.let(Nt.Special.u32{}, r0, j, n_loc, senv1, k, n_fl, M, ch, cost_h, hsenv1, hnfl1, hM0, ih)

def arm.gen.node.eq(s: Sl.Fields, +r: Nat, +j: List<&2, Word(8n)>, +n_loc: Nat, +senv1: Sl.Env, +k: Nt.Exp, +ch: Fl.Code) ->
  {Sl.Arm.gen(s, Sl.Tree.node{}, r, j, Nt.Exp.loc{n_loc}, 1n+n_loc, senv1, env2 => n2 => Sl.Code.gen(ch, env2, k, n2)) ==
   Sl.Gen.with(Sl.Code.gen(ch, Sl.Env.with([Nt.Exp.loc{1n+n_loc}, Nt.Exp.loc{1n+(1n+n_loc)}], senv1), k, 2n+(1n+n_loc)), 0n, c => Nt.Ins.let{Sl.Exp.half(n_loc, True{}), Nt.Ins.let{Sl.Exp.half(n_loc, False{}), c}}) : Sl.Gen}:
  match s:
    case Sl.Fields.load{}:
      {==}
    case Sl.Fields.let{}:
      {==}

def arm.gen.leaf.eq(s: Sl.Fields, +r: Nat, +j: List<&2, Word(8n)>, +n_loc: Nat, +senv1: Sl.Env, +k: Nt.Exp, +ch: Fl.Code) ->
  {Sl.Arm.gen(s, Sl.Tree.leaf{}, r, j, Nt.Exp.loc{n_loc}, 1n+n_loc, senv1, env2 => n2 => Sl.Code.gen(ch, env2, k, n2)) ==
   Sl.Gen.with(Sl.Code.gen(ch, Sl.Env.snoc(senv1, Nt.Exp.loc{1n+n_loc}), k, 1n+(1n+n_loc)), Sl.Row.most(), c => Nt.Ins.fix{Nt.Test.ptr{}, Nt.Exp.loc{n_loc}, Sl.Exp.any(), Nt.Exp.load{Nt.Exp.loc{n_loc}, 0n}, Sl.Rt.leaf(), [Nt.Exp.loc{n_loc}], c}) : Sl.Gen}:
  match s:
    case Sl.Fields.load{}:
      {==}
    case Sl.Fields.let{}:
      {==}

def arm.gen.own(+sp: Nt.Special, t: Sl.Tree, +r0: Nat, +j: List<&2, Word(8n)>, +n_loc: Nat, +senv1: Sl.Env, +k: Nt.Exp, +n_fl: Nat, +M: Nat, +ch: Fl.Code, +cost_h: Nat,
  hsenv1: EnvS(senv1), hnfl1: {Env.n(senv1) == 1n+n_fl : Nat},
  htc: TreeCostIs1000(t, Sl.Tree.named(j)),
  htr: TreeArity(t, r0),
  hM: Le(Nat.add(Nat.mul(16n, Nat.add(1n+n_loc, 6n)), Nat.add(Nat.add(130n, Nat.add(By.Fields.cost(sp, r0, 5n), By.Tree.cost(Sl.Tree.named(j)))), cost_h)), M),
  ih: @+senv2: Sl.Env -> @+n2: Nat -> EnvS(senv2) -> {Env.n(senv2) == Nat.add(r0, 1n+n_fl) : Nat} ->
    Le(Nat.add(Nat.mul(16n, Nat.add(n2, 6n)), cost_h), M) -> CodeGenLe(ch, senv2, k, n2, M)) ->
  @+r: Cd.Out -> TopLe(r, M) -> TopLe(Cd.Ins.code(gen.c(Sl.Arm.gen(Sl.Fields.of(sp), t, r0, j, Nt.Exp.loc{n_loc}, 1n+n_loc, senv1, env2 => n2 => Sl.Code.gen(ch, env2, k, n2))), 1n+n_loc, r), M):
  match t htc htr hM:
    case Sl.Tree.node{} etc er2 +hM0:
      +n1 : Nat = 1n+n_loc
      +senv2 = Sl.Env.with([Nt.Exp.loc{n1}, Nt.Exp.loc{1n+n1}], senv1)
      +hn2 : {Env.n(senv2) == Nat.add(r0, 1n+n_fl) : Nat} =
        (%Equal.sym(Nat, r0, 2n, er2) : {Env.n(senv2) == Nat.add(_, 1n+n_fl) : Nat};
         Equal.trans(Nat, Env.n(senv2), 2n+Env.n(senv1), 2n+(1n+n_fl), env.with.n([Nt.Exp.loc{n1}, Nt.Exp.loc{1n+n1}], senv1), Equal.cong(Nat, Nat, x => 2n+x, Env.n(senv1), 1n+n_fl, hnfl1)))
      hih : CodeGenLe(ch, senv2, k, 2n+n1, M) =
        ih(senv2, 2n+n1, env.with.s1([Nt.Exp.loc{n1}, Nt.Exp.loc{1n+n1}], senv1, ({==}, ({==}, Unit{})), hsenv1), hn2,
          Li.lin([n_loc, By.Fields.cost(sp, r0, 5n), cost_h, M],
            [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.k{6n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{130n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{1000n}}}, Li.Ex.v{2n}}}, Li.Ex.v{3n}}],
            Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{0n}}, Li.Ex.k{6n}}}, Li.Ex.v{2n}}, Li.Ex.v{3n}, {==},
            ((%etc : Le(Nat.add(Nat.mul(16n, Nat.add(1n+n_loc, 6n)), Nat.add(Nat.add(130n, Nat.add(By.Fields.cost(sp, r0, 5n), _)), cost_h)), M); hM0), {==})))
      +r => hr =>
        (%Equal.sym(Sl.Gen, Sl.Arm.gen(Sl.Fields.of(sp), Sl.Tree.node{}, r0, j, Nt.Exp.loc{n_loc}, 1n+n_loc, senv1, env2 => n2 => Sl.Code.gen(ch, env2, k, n2)),
          Sl.Gen.with(Sl.Code.gen(ch, senv2, k, 2n+n1), 0n, c => Nt.Ins.let{Sl.Exp.half(n_loc, True{}), Nt.Ins.let{Sl.Exp.half(n_loc, False{}), c}}),
          arm.gen.node.eq(Sl.Fields.of(sp), r0, j, n_loc, senv1, k, ch)) : TopLe(Cd.Ins.code(gen.c(_), n1, r), M);
         %Equal.sym(Nt.Ins, gen.c(Sl.Gen.with(Sl.Code.gen(ch, senv2, k, 2n+n1), 0n, c => Nt.Ins.let{Sl.Exp.half(n_loc, True{}), Nt.Ins.let{Sl.Exp.half(n_loc, False{}), c}})),
          Nt.Ins.let{Sl.Exp.half(n_loc, True{}), Nt.Ins.let{Sl.Exp.half(n_loc, False{}), gen.c(Sl.Code.gen(ch, senv2, k, 2n+n1))}},
          gen.with.c(Sl.Code.gen(ch, senv2, k, 2n+n1), 0n, c => Nt.Ins.let{Sl.Exp.half(n_loc, True{}), Nt.Ins.let{Sl.Exp.half(n_loc, False{}), c}})) : TopLe(Cd.Ins.code(_, n1, r), M);
         exp.put.le(Sl.Exp.half(n_loc, True{}), n1, n1,
           Cd.Ins.code(Nt.Ins.let{Sl.Exp.half(n_loc, False{}), gen.c(Sl.Code.gen(ch, senv2, k, 2n+n1))}, 1n+n1, r), M,
           Li.lin([n_loc, By.Fields.cost(sp, r0, 5n), By.Tree.cost(Sl.Tree.named(j)), cost_h, M],
             [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.k{6n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{130n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Ex.v{4n}}],
             Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}}, Li.Ex.v{4n}, {==}, (hM0, {==})),
           Li.lin([n_loc, By.Fields.cost(sp, r0, 5n), By.Tree.cost(Sl.Tree.named(j)), cost_h, M],
             [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.k{6n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{130n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Ex.v{4n}}],
             Li.Ex.mul{16n, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.k{2n}}}, Li.Ex.v{4n}, {==}, (hM0, {==})),
           exp.put.le(Sl.Exp.half(n_loc, False{}), 1n+n1, 1n+n1, Cd.Ins.code(gen.c(Sl.Code.gen(ch, senv2, k, 2n+n1)), 2n+n1, r), M,
             Li.lin([n_loc, By.Fields.cost(sp, r0, 5n), By.Tree.cost(Sl.Tree.named(j)), cost_h, M],
               [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.k{6n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{130n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Ex.v{4n}}],
               Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{0n}}}, Li.Ex.v{4n}, {==}, (hM0, {==})),
             Li.lin([n_loc, By.Fields.cost(sp, r0, 5n), By.Tree.cost(Sl.Tree.named(j)), cost_h, M],
               [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.k{6n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{130n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Ex.v{4n}}],
               Li.Ex.mul{16n, Li.Ex.add{Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}, Li.Ex.k{2n}}}, Li.Ex.v{4n}, {==}, (hM0, {==})),
             hih(r, hr))))
    case Sl.Tree.leaf{} etc er1 +hM0:
      +n1 : Nat = 1n+n_loc
      +senv2 = Sl.Env.snoc(senv1, Nt.Exp.loc{n1})
      +hn2 : {Env.n(senv2) == Nat.add(r0, 1n+n_fl) : Nat} =
        (%Equal.sym(Nat, r0, 1n, er1) : {Env.n(senv2) == Nat.add(_, 1n+n_fl) : Nat};
         Equal.trans(Nat, Env.n(senv2), 1n+Env.n(senv1), 1n+(1n+n_fl), env.snoc.n(senv1, Nt.Exp.loc{n1}), Equal.cong(Nat, Nat, x => 1n+x, Env.n(senv1), 1n+n_fl, hnfl1)))
      hih : CodeGenLe(ch, senv2, k, 1n+n1, M) =
        ih(senv2, 1n+n1, env.snoc.s1(senv1, Nt.Exp.loc{n1}, hsenv1, {==}), hn2,
          Li.lin([n_loc, By.Fields.cost(sp, r0, 5n), cost_h, M],
            [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.k{6n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{130n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{1000n}}}, Li.Ex.v{2n}}}, Li.Ex.v{3n}}],
            Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}, Li.Ex.k{6n}}}, Li.Ex.v{2n}}, Li.Ex.v{3n}, {==},
            ((%etc : Le(Nat.add(Nat.mul(16n, Nat.add(1n+n_loc, 6n)), Nat.add(Nat.add(130n, Nat.add(By.Fields.cost(sp, r0, 5n), _)), cost_h)), M); hM0), {==})))
      +r => hr =>
        (%Equal.sym(Sl.Gen, Sl.Arm.gen(Sl.Fields.of(sp), Sl.Tree.leaf{}, r0, j, Nt.Exp.loc{n_loc}, 1n+n_loc, senv1, env2 => n2 => Sl.Code.gen(ch, env2, k, n2)),
          Sl.Gen.with(Sl.Code.gen(ch, senv2, k, 1n+n1), Sl.Row.most(), c => Nt.Ins.fix{Nt.Test.ptr{}, Nt.Exp.loc{n_loc}, Sl.Exp.any(), Nt.Exp.load{Nt.Exp.loc{n_loc}, 0n}, Sl.Rt.leaf(), [Nt.Exp.loc{n_loc}], c}),
          arm.gen.leaf.eq(Sl.Fields.of(sp), r0, j, n_loc, senv1, k, ch)) : TopLe(Cd.Ins.code(gen.c(_), n1, r), M);
         %Equal.sym(Nt.Ins, gen.c(Sl.Gen.with(Sl.Code.gen(ch, senv2, k, 1n+n1), Sl.Row.most(), c => Nt.Ins.fix{Nt.Test.ptr{}, Nt.Exp.loc{n_loc}, Sl.Exp.any(), Nt.Exp.load{Nt.Exp.loc{n_loc}, 0n}, Sl.Rt.leaf(), [Nt.Exp.loc{n_loc}], c})),
          Nt.Ins.fix{Nt.Test.ptr{}, Nt.Exp.loc{n_loc}, Sl.Exp.any(), Nt.Exp.load{Nt.Exp.loc{n_loc}, 0n}, Sl.Rt.leaf(), [Nt.Exp.loc{n_loc}], gen.c(Sl.Code.gen(ch, senv2, k, 1n+n1))},
          gen.with.c(Sl.Code.gen(ch, senv2, k, 1n+n1), Sl.Row.most(), c => Nt.Ins.fix{Nt.Test.ptr{}, Nt.Exp.loc{n_loc}, Sl.Exp.any(), Nt.Exp.load{Nt.Exp.loc{n_loc}, 0n}, Sl.Rt.leaf(), [Nt.Exp.loc{n_loc}], c})) : TopLe(Cd.Ins.code(_, n1, r), M);
         ins.fix.any(Nt.Test.ptr{}, Nt.Exp.loc{n_loc}, Nt.Exp.load{Nt.Exp.loc{n_loc}, 0n}, Sl.Rt.leaf(), [Nt.Exp.loc{n_loc}], gen.c(Sl.Code.gen(ch, senv2, k, 1n+n1)), n1, r, M,
           {==}, {==}, ({==}, Unit{}),
           Li.lin([n_loc, By.Fields.cost(sp, r0, 5n), By.Tree.cost(Sl.Tree.named(j)), cost_h, M],
             [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.k{6n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{130n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.v{3n}}}, Li.Ex.v{4n}}],
             Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}}, Li.Ex.v{4n}, {==}, (hM0, {==})),
           hih(r, hr)))
    case Sl.Tree.none{} _ _ hM0:
      arm.gen.none(sp, r0, j, n_loc, senv1, k, n_fl, M, ch, cost_h, hsenv1, hnfl1, hM0, ih)

def call.code.own(xs: Maybe<&2, List<&2, Fl.Atom>>, +j: List<&2, Word(8n)>, +as: List<&2, Fl.Atom>, +n_fl: Nat, +senv: Sl.Env, +k: Nt.Exp, +n_loc: Nat, +M: Nat,
  hsenv: EnvS(senv), hk: Le(Exp.s(k), 1n), hM: Le(Nat.mul(16n, Nat.add(Nat.add(n_loc, List.length(&2, Fl.Atom, as)), 2n)), M)) ->
  CodeGenLe(Fa.Call.code(xs, j, as, n_fl), senv, k, n_loc, M):
  match xs:
    case Some{+xs0}:
      +r => hr =>
        jump.put.le(Sl.Atom.exps.then(senv, xs0, [k]), Cd.Word32.fn{Nt.Fn.call(j)}, 0n, n_loc, r, M,
          all.s1.app(Sl.Atom.exps(senv, xs0), [k], atom.exps.s1(senv, xs0, hsenv), (hk, Unit{})),
          Li.lin([n_loc, List.length(&2, Fl.Atom, as), M],
            [Li.Hy{1n, Li.Ex.mul{16n, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.k{2n}}}, Li.Ex.v{2n}}],
            Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}}, Li.Ex.v{2n}, {==}, (hM, {==})), hr)
    case None{}:
      atoms.list.own.step(as, n_fl, Nt.Fn.tree(j), senv, k, n_loc, M, hsenv, hk, hM)

def flat.block.own(r: Fa.Flat, +o: Fa.Place, +w: Fl.Way, +n: Nat, next: Nt.Fn -> List<&2, Fl.Block> -> Nat -> Fa.Flat,
  +senv: Sl.Env, +k: Nt.Exp, +n_loc: Nat, +M: Nat,
  h: @+f: Nt.Fn -> @+bs: List<&2, Fl.Block> -> @+u: Nat -> CodeGenLe(Flat.c(next(f, bs, u)), senv, k, n_loc, M)) ->
  CodeGenLe(Flat.c(Fa.Flat.block(r, o, w, n, next)), senv, k, n_loc, M):
  match r:
    case Fa.Flat{+c, +bs, +u}:
      h(Fa.Place.fn(o, u), Con{Fl.Block{Fa.Place.fn(o, u), w, n, c}, bs}, 1n+u)

def push.own(cap: Fa.Caps, +o: Fa.Place, body: List<&2, Fl.Atom> -> Nat -> Fa.Flat, +d: Cd0.Code, +fenv: Fa.Env(), +n_fl: Nat,
  +senv: Sl.Env, +k: Nt.Exp, +n_loc: Nat, +M: Nat,
  hsenv: EnvS(senv), hk: Le(Exp.s(k), 1n),
  hlen: Le(List.length(&2, Fl.Atom, CapsAs(cap)), 1n),
  +hn3: Le(Nat.mul(16n, Nat.add(n_loc, 3n)), M),
  hrest: @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> CodeGenLe(Flat.c(Fa.Code.flat(d, o, fenv, n_fl, bs2, u2)), senv, Nt.Exp.loc{n_loc}, 1n+n_loc, M)) ->
  CodeGenLe(Flat.c(Fa.Flat.push(cap, o, body, bs2 => u2 => Fa.Code.flat(d, o, fenv, n_fl, bs2, u2))), senv, k, n_loc, M):
  match cap hlen:
    case Fa.Caps{+cas, +cenv} hl:
      +nf = Nat.add(1n, List.length(&2, Fl.Atom, cas))
      flat.block.own(body(cenv, nf), o, Fl.Way.frame{}, nf, +f => +bs2 => +u2 => Fa.Flat.with(Fa.Code.flat(d, o, fenv, n_fl, bs2, u2), c => Fl.Code.push{f, cas, c}),
        senv, k, n_loc, M,
        +f => +bs2 => +u2 =>
          flat.with.own(Fa.Code.flat(d, o, fenv, n_fl, bs2, u2), c => Fl.Code.push{f, cas, c}, senv, k, n_loc, M,
            +r => hr =>
              (%Equal.sym(Nt.Ins, gen.c(Sl.Code.gen(Fl.Code.push{f, cas, Flat.c(Fa.Code.flat(d, o, fenv, n_fl, bs2, u2))}, senv, k, n_loc)),
                Nt.Ins.cell{Nt.Cell.frame{}, Con{Nt.Exp.imm{Nt.Wd.hdr{Nat.add(2n, List.length(&2, Fl.Atom, cas)), f}}, Con{k, Sl.Atom.exps(senv, cas)}},
                  gen.c(Sl.Code.gen(Flat.c(Fa.Code.flat(d, o, fenv, n_fl, bs2, u2)), senv, Nt.Exp.loc{n_loc}, 1n+n_loc))},
                gen.with.c(Sl.Code.gen(Flat.c(Fa.Code.flat(d, o, fenv, n_fl, bs2, u2)), senv, Nt.Exp.loc{n_loc}, 1n+n_loc), Nat.add(2n, List.length(&2, Fl.Atom, cas)),
                  c0 => Nt.Ins.cell{Nt.Cell.frame{}, Con{Nt.Exp.imm{Nt.Wd.hdr{Nat.add(2n, List.length(&2, Fl.Atom, cas)), f}}, Con{k, Sl.Atom.exps(senv, cas)}}, c0})) : TopLe(Cd.Ins.code(_, n_loc, r), M);
               cell.put.le(Nt.Cell.frame{}, Con{Nt.Exp.imm{Nt.Wd.hdr{Nat.add(2n, List.length(&2, Fl.Atom, cas)), f}}, Con{k, Sl.Atom.exps(senv, cas)}}, n_loc,
                 Cd.Ins.code(gen.c(Sl.Code.gen(Flat.c(Fa.Code.flat(d, o, fenv, n_fl, bs2, u2)), senv, Nt.Exp.loc{n_loc}, 1n+n_loc)), 1n+n_loc, r), M,
                 ({==}, (hk, atom.exps.s1(senv, cas, hsenv))),
                 Li.lin([n_loc, M], [Li.Hy{1n, Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{3n}}}, Li.Ex.v{1n}}],
                   Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Ex.v{1n}, {==}, (hn3, {==})),
                 (%Equal.sym(Nat, List.length(&2, Nt.Exp, Sl.Atom.exps(senv, cas)), List.length(&2, Fl.Atom, cas), atom.exps.len(senv, cas)) : Le(Nat.mul(16n, Nat.add(n_loc, 2n+_)), M);
                  Li.lin([n_loc, List.length(&2, Fl.Atom, cas), M],
                    [Li.Hy{16n, Li.Ex.v{1n}, Li.Ex.k{1n}}, Li.Hy{1n, Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{3n}}}, Li.Ex.v{2n}}],
                    Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}}, Li.Ex.v{2n}, {==}, (hl, (hn3, {==})))),
                 hrest(bs2, u2, r, hr)))))

def clo.hold.own(cas: List<&2, Fl.Atom>, +cn: Nat, +fn_f: Nt.Fn, +o: Fa.Place, +n_fl: Nat, +bs2: List<&2, Fl.Block>, +u2: Nat,
  +xs: List<&2, By.Know>, +bf: Nat, +d: Cd0.Code, +fenv: Fa.Env(), +kenv: List<&2, By.Know>, +kk: Nat, +late: Bool,
  +senv: Sl.Env, +k: Nt.Exp, +n_loc: Nat, +M: Nat,
  elen: {List.length(&2, Fl.Atom, cas) == cn : Nat},
  hcn1: Le(cn, 1n), henv: MatchEnv(fenv, kenv), +hsenv: EnvS(senv), hnfl: {Env.n(senv) == n_fl : Nat},
  hM: Le(Nat.add(Nat.mul(16n, Nat.add(n_loc, 6n)), Nat.add(By.Hold.cost(cn, 5n, 5n, xs), Nat.add(bf, By.Code.cost(d, 5n, 5n, By.Env.with(kenv, [By.Hold.know(cn, 5n)]), kk, By.Hold.late(cn, late))))), M),
  ih_d: @+fenv2: Fa.Env() -> @+kenv2: List<&2, By.Know> -> @+n_fl2: Nat -> @+bs3: List<&2, Fl.Block> -> @+u3: Nat -> @+late2: Bool ->
    @+senv2: Sl.Env -> @+n_loc2: Nat ->
    MatchEnv(fenv2, kenv2) -> EnvS(senv2) -> {Env.n(senv2) == n_fl2 : Nat} ->
    Le(Nat.add(Nat.mul(16n, Nat.add(n_loc2, 6n)), By.Code.cost(d, 5n, 5n, kenv2, kk, late2)), M) ->
    CodeGenLe(Flat.c(Fa.Code.flat(d, o, fenv2, n_fl2, bs3, u3)), senv2, k, n_loc2, M)) ->
  CodeGenLe(Flat.c(Fa.Flat.hold(cas, Fl.Val.fun{fn_f, Fl.Val.nil{}}, Fl.Op.fun{fn_f, cas}, n_fl, a => n2 => Fa.Code.flat(d, o, Fa.Env.push(fenv, Fa.Sym.atom{a}), n2, bs2, u2))), senv, k, n_loc, M):
  match cas elen hcn1 hM:
    case Nil{} e0 _ hM0:
      +hM1 : Le(Nat.add(Nat.mul(16n, Nat.add(n_loc, 6n)), By.Code.cost(d, 5n, 5n, By.Env.with(kenv, [By.Know.imm{}]), kk, late)), M) =
        Li.lin([n_loc, bf, By.Code.cost(d, 5n, 5n, By.Env.with(kenv, [By.Know.imm{}]), kk, late), M],
          [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{6n}}}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.v{3n}}],
          Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{6n}}}, Li.Ex.v{2n}}, Li.Ex.v{3n}, {==},
          ((%Equal.sym(Nat, 0n, cn, e0) : Le(Nat.add(Nat.mul(16n, Nat.add(n_loc, 6n)), Nat.add(By.Hold.cost(_, 5n, 5n, xs), Nat.add(bf, By.Code.cost(d, 5n, 5n, By.Env.with(kenv, [By.Hold.know(_, 5n)]), kk, By.Hold.late(_, late))))), M); hM0), {==}))
      ih_d(Fa.Env.push(fenv, Fa.Sym.atom{Fl.Atom.imm{Fl.Val.fun{fn_f, Fl.Val.nil{}}}}), By.Env.with(kenv, [By.Know.imm{}]), n_fl, bs2, u2, late, senv, n_loc,
        match.env.push(fenv, kenv, Fa.Sym.atom{Fl.Atom.imm{Fl.Val.fun{fn_f, Fl.Val.nil{}}}}, By.Know.imm{}, henv, Unit{}), hsenv, hnfl, hM1)
    case Con{+a0, +crest} +e1 h1 hM0:
      +m0 = List.length(&2, Fl.Atom, crest)
      +hM1 : Le(Nat.add(Nat.mul(16n, Nat.add(n_loc, 6n)), Nat.add(Nat.add(43n, By.Caps.cost(xs, 5n, 5n)), Nat.add(bf, By.Code.cost(d, 5n, 5n, By.Env.with(kenv, [By.Know.loc(5n)]), kk, True{})))), M) =
        (%Equal.sym(Nat, 1n+m0, cn, e1) : Le(Nat.add(Nat.mul(16n, Nat.add(n_loc, 6n)), Nat.add(By.Hold.cost(_, 5n, 5n, xs), Nat.add(bf, By.Code.cost(d, 5n, 5n, By.Env.with(kenv, [By.Hold.know(_, 5n)]), kk, By.Hold.late(_, late))))), M); hM0)
      +senv2 = Sl.Env.snoc(senv, Nt.Exp.loc{n_loc})
      hd : CodeGenLe(Flat.c(Fa.Code.flat(d, o, Fa.Env.push(fenv, Fa.Sym.atom{Fl.Atom.loc{n_fl}}), 1n+n_fl, bs2, u2)), senv2, k, 1n+n_loc, M) =
        ih_d(Fa.Env.push(fenv, Fa.Sym.atom{Fl.Atom.loc{n_fl}}), By.Env.with(kenv, [By.Know.loc(5n)]), 1n+n_fl, bs2, u2, True{}, senv2, 1n+n_loc,
          match.env.push(fenv, kenv, Fa.Sym.atom{Fl.Atom.loc{n_fl}}, By.Know.loc(5n), henv, Unit{}),
          env.snoc.s1(senv, Nt.Exp.loc{n_loc}, hsenv, {==}), Equal.trans(Nat, Env.n(senv2), 1n+Env.n(senv), 1n+n_fl, env.snoc.n(senv, Nt.Exp.loc{n_loc}), Equal.cong(Nat, Nat, x => 1n+x, Env.n(senv), n_fl, hnfl)),
          Li.lin([n_loc, By.Caps.cost(xs, 5n, 5n), bf, By.Code.cost(d, 5n, 5n, By.Env.with(kenv, [By.Know.loc(5n)]), kk, True{}), M],
            [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{6n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{43n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}, Li.Ex.v{4n}}],
            Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.k{6n}}}, Li.Ex.v{3n}}, Li.Ex.v{4n}, {==}, (hM1, {==})))
      +op : Fl.Op = Fl.Op.fun{fn_f, Con{a0, crest}}
      +hlen1 : Le(List.length(&2, Nt.Exp, Sl.Atom.exps(senv, Con{a0, crest})), 1n) =
        (%Equal.sym(Nat, List.length(&2, Nt.Exp, Sl.Atom.exps(senv, Con{a0, crest})), 1n+m0, atom.exps.len(senv, Con{a0, crest})) : Le(_, 1n);
         %Equal.sym(Nat, 1n+m0, cn, e1) : Le(_, 1n); h1)
      flat.with.own(Fa.Code.flat(d, o, Fa.Env.push(fenv, Fa.Sym.atom{Fl.Atom.loc{n_fl}}), 1n+n_fl, bs2, u2), c3 => Fl.Code.op{op, c3}, senv, k, n_loc, M,
        +r => hr =>
          (%Equal.sym(Nt.Ins, gen.c(Sl.Code.gen(Fl.Code.op{op, Flat.c(Fa.Code.flat(d, o, Fa.Env.push(fenv, Fa.Sym.atom{Fl.Atom.loc{n_fl}}), 1n+n_fl, bs2, u2))}, senv, k, n_loc)),
            Sl.Op.ins(op, senv, n_loc, gen.c(Sl.Code.gen(Flat.c(Fa.Code.flat(d, o, Fa.Env.push(fenv, Fa.Sym.atom{Fl.Atom.loc{n_fl}}), 1n+n_fl, bs2, u2)), senv2, k, 1n+n_loc))),
            gen.with.c(Sl.Code.gen(Flat.c(Fa.Code.flat(d, o, Fa.Env.push(fenv, Fa.Sym.atom{Fl.Atom.loc{n_fl}}), 1n+n_fl, bs2, u2)), senv2, k, 1n+n_loc), Fl.Op.room(op), c3 => Sl.Op.ins(op, senv, n_loc, c3))) : TopLe(Cd.Ins.code(_, n_loc, r), M);
           hold.cell.le(Sl.Atom.exps(senv, Con{a0, crest}), Nt.Wd.fun{fn_f}, Nt.Cell.fun{}, fn_f,
             gen.c(Sl.Code.gen(Flat.c(Fa.Code.flat(d, o, Fa.Env.push(fenv, Fa.Sym.atom{Fl.Atom.loc{n_fl}}), 1n+n_fl, bs2, u2)), senv2, k, 1n+n_loc)), n_loc, r, M,
             atom.exps.s1(senv, Con{a0, crest}, hsenv), hlen1,
             Li.lin([n_loc, By.Caps.cost(xs, 5n, 5n), bf, By.Code.cost(d, 5n, 5n, By.Env.with(kenv, [By.Know.loc(5n)]), kk, True{}), M],
               [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{6n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{43n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}, Li.Ex.v{4n}}],
               Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}}, Li.Ex.v{4n}, {==}, (hM1, {==})),
             hd(r, hr))))

def clo.own(cap: Fa.Caps, +o: Fa.Place, +q: Bool, +n_fl: Nat, body: List<&2, Fl.Atom> -> Nat -> Fa.Flat,
  +xs: List<&2, By.Know>, +cn: Nat, +bf: Nat, +d: Cd0.Code, +fenv: Fa.Env(), +kenv: List<&2, By.Know>, +kk: Nat, +late: Bool,
  +senv: Sl.Env, +k: Nt.Exp, +n_loc: Nat, +M: Nat,
  elen: {List.length(&2, Fl.Atom, CapsAs(cap)) == cn : Nat},
  hcn1: Le(cn, 1n), henv: MatchEnv(fenv, kenv), hsenv: EnvS(senv), hnfl: {Env.n(senv) == n_fl : Nat},
  hM: Le(Nat.add(Nat.mul(16n, Nat.add(n_loc, 6n)), Nat.add(By.Hold.cost(cn, 5n, 5n, xs), Nat.add(bf, By.Code.cost(d, 5n, 5n, By.Env.with(kenv, [By.Hold.know(cn, 5n)]), kk, By.Hold.late(cn, late))))), M),
  ih_d: @+fenv2: Fa.Env() -> @+kenv2: List<&2, By.Know> -> @+n_fl2: Nat -> @+bs3: List<&2, Fl.Block> -> @+u3: Nat -> @+late2: Bool ->
    @+senv2: Sl.Env -> @+n_loc2: Nat ->
    MatchEnv(fenv2, kenv2) -> EnvS(senv2) -> {Env.n(senv2) == n_fl2 : Nat} ->
    Le(Nat.add(Nat.mul(16n, Nat.add(n_loc2, 6n)), By.Code.cost(d, 5n, 5n, kenv2, kk, late2)), M) ->
    CodeGenLe(Flat.c(Fa.Code.flat(d, o, fenv2, n_fl2, bs3, u3)), senv2, k, n_loc2, M)) ->
  CodeGenLe(Flat.c(Fa.Flat.clo(cap, o, q, n_fl, body, bs2 => u2 => a => n2 => Fa.Code.flat(d, o, Fa.Env.push(fenv, Fa.Sym.atom{a}), n2, bs2, u2))), senv, k, n_loc, M):
  match cap elen:
    case Fa.Caps{+cas, +cenv} el:
      +m = Nat.add(1n, List.length(&2, Fl.Atom, cas))
      flat.block.own(body(cenv, m), o, Fl.Way.fun{q}, m, +fn_f => +bs2 => +u2 => Fa.Flat.hold(cas, Fl.Val.fun{fn_f, Fl.Val.nil{}}, Fl.Op.fun{fn_f, cas}, n_fl, a => n2 => Fa.Code.flat(d, o, Fa.Env.push(fenv, Fa.Sym.atom{a}), n2, bs2, u2)),
        senv, k, n_loc, M,
        +fn_f => +bs2 => +u2 => clo.hold.own(cas, cn, fn_f, o, n_fl, bs2, u2, xs, bf, d, fenv, kenv, kk, late, senv, k, n_loc, M, el, hcn1, henv, hsenv, hnfl, hM, ih_d))

def exp.hold.own(cas: List<&2, Fl.Atom>, +cn: Nat, +fn_f: Nt.Fn, +o: Fa.Place, +n_fl: Nat, +bs2: List<&2, Fl.Block>, +u2: Nat,
  +xs: List<&2, By.Know>, +bf: Nat, +d: Cd0.Code, +fenv: Fa.Env(), +kenv: List<&2, By.Know>, +kk: Nat, +late: Bool,
  +senv: Sl.Env, +k: Nt.Exp, +n_loc: Nat, +M: Nat,
  elen: {List.length(&2, Fl.Atom, cas) == cn : Nat},
  hcn1: Le(cn, 1n), henv: MatchEnv(fenv, kenv), +hsenv: EnvS(senv), hnfl: {Env.n(senv) == n_fl : Nat},
  hM: Le(Nat.add(Nat.mul(16n, Nat.add(n_loc, 6n)), Nat.add(By.Hold.cost(cn, 5n, 5n, xs), Nat.add(bf, By.Code.cost(d, 5n, 5n, By.Env.with(kenv, [By.Hold.know(cn, 5n)]), kk, By.Hold.late(cn, late))))), M),
  ih_d: @+fenv2: Fa.Env() -> @+kenv2: List<&2, By.Know> -> @+n_fl2: Nat -> @+bs3: List<&2, Fl.Block> -> @+u3: Nat -> @+late2: Bool ->
    @+senv2: Sl.Env -> @+n_loc2: Nat ->
    MatchEnv(fenv2, kenv2) -> EnvS(senv2) -> {Env.n(senv2) == n_fl2 : Nat} ->
    Le(Nat.add(Nat.mul(16n, Nat.add(n_loc2, 6n)), By.Code.cost(d, 5n, 5n, kenv2, kk, late2)), M) ->
    CodeGenLe(Flat.c(Fa.Code.flat(d, o, fenv2, n_fl2, bs3, u3)), senv2, k, n_loc2, M)) ->
  CodeGenLe(Flat.c(Fa.Flat.hold(cas, Fl.Val.exp{fn_f, Fl.Val.nil{}}, Fl.Op.exp{fn_f, cas}, n_fl, a => n2 => Fa.Code.flat(d, o, Fa.Env.push(fenv, Fa.Sym.atom{a}), n2, bs2, u2))), senv, k, n_loc, M):
  match cas elen hcn1 hM:
    case Nil{} e0 _ hM0:
      +hM1 : Le(Nat.add(Nat.mul(16n, Nat.add(n_loc, 6n)), By.Code.cost(d, 5n, 5n, By.Env.with(kenv, [By.Know.imm{}]), kk, late)), M) =
        Li.lin([n_loc, bf, By.Code.cost(d, 5n, 5n, By.Env.with(kenv, [By.Know.imm{}]), kk, late), M],
          [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{6n}}}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.v{3n}}],
          Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{6n}}}, Li.Ex.v{2n}}, Li.Ex.v{3n}, {==},
          ((%Equal.sym(Nat, 0n, cn, e0) : Le(Nat.add(Nat.mul(16n, Nat.add(n_loc, 6n)), Nat.add(By.Hold.cost(_, 5n, 5n, xs), Nat.add(bf, By.Code.cost(d, 5n, 5n, By.Env.with(kenv, [By.Hold.know(_, 5n)]), kk, By.Hold.late(_, late))))), M); hM0), {==}))
      ih_d(Fa.Env.push(fenv, Fa.Sym.atom{Fl.Atom.imm{Fl.Val.exp{fn_f, Fl.Val.nil{}}}}), By.Env.with(kenv, [By.Know.imm{}]), n_fl, bs2, u2, late, senv, n_loc,
        match.env.push(fenv, kenv, Fa.Sym.atom{Fl.Atom.imm{Fl.Val.exp{fn_f, Fl.Val.nil{}}}}, By.Know.imm{}, henv, Unit{}), hsenv, hnfl, hM1)
    case Con{+a0, +crest} +e1 h1 hM0:
      +m0 = List.length(&2, Fl.Atom, crest)
      +hM1 : Le(Nat.add(Nat.mul(16n, Nat.add(n_loc, 6n)), Nat.add(Nat.add(43n, By.Caps.cost(xs, 5n, 5n)), Nat.add(bf, By.Code.cost(d, 5n, 5n, By.Env.with(kenv, [By.Know.loc(5n)]), kk, True{})))), M) =
        (%Equal.sym(Nat, 1n+m0, cn, e1) : Le(Nat.add(Nat.mul(16n, Nat.add(n_loc, 6n)), Nat.add(By.Hold.cost(_, 5n, 5n, xs), Nat.add(bf, By.Code.cost(d, 5n, 5n, By.Env.with(kenv, [By.Hold.know(_, 5n)]), kk, By.Hold.late(_, late))))), M); hM0)
      +senv2 = Sl.Env.snoc(senv, Nt.Exp.loc{n_loc})
      hd : CodeGenLe(Flat.c(Fa.Code.flat(d, o, Fa.Env.push(fenv, Fa.Sym.atom{Fl.Atom.loc{n_fl}}), 1n+n_fl, bs2, u2)), senv2, k, 1n+n_loc, M) =
        ih_d(Fa.Env.push(fenv, Fa.Sym.atom{Fl.Atom.loc{n_fl}}), By.Env.with(kenv, [By.Know.loc(5n)]), 1n+n_fl, bs2, u2, True{}, senv2, 1n+n_loc,
          match.env.push(fenv, kenv, Fa.Sym.atom{Fl.Atom.loc{n_fl}}, By.Know.loc(5n), henv, Unit{}),
          env.snoc.s1(senv, Nt.Exp.loc{n_loc}, hsenv, {==}), Equal.trans(Nat, Env.n(senv2), 1n+Env.n(senv), 1n+n_fl, env.snoc.n(senv, Nt.Exp.loc{n_loc}), Equal.cong(Nat, Nat, x => 1n+x, Env.n(senv), n_fl, hnfl)),
          Li.lin([n_loc, By.Caps.cost(xs, 5n, 5n), bf, By.Code.cost(d, 5n, 5n, By.Env.with(kenv, [By.Know.loc(5n)]), kk, True{}), M],
            [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{6n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{43n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}, Li.Ex.v{4n}}],
            Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.k{6n}}}, Li.Ex.v{3n}}, Li.Ex.v{4n}, {==}, (hM1, {==})))
      +op : Fl.Op = Fl.Op.exp{fn_f, Con{a0, crest}}
      +hlen1 : Le(List.length(&2, Nt.Exp, Sl.Atom.exps(senv, Con{a0, crest})), 1n) =
        (%Equal.sym(Nat, List.length(&2, Nt.Exp, Sl.Atom.exps(senv, Con{a0, crest})), 1n+m0, atom.exps.len(senv, Con{a0, crest})) : Le(_, 1n);
         %Equal.sym(Nat, 1n+m0, cn, e1) : Le(_, 1n); h1)
      flat.with.own(Fa.Code.flat(d, o, Fa.Env.push(fenv, Fa.Sym.atom{Fl.Atom.loc{n_fl}}), 1n+n_fl, bs2, u2), c3 => Fl.Code.op{op, c3}, senv, k, n_loc, M,
        +r => hr =>
          (%Equal.sym(Nt.Ins, gen.c(Sl.Code.gen(Fl.Code.op{op, Flat.c(Fa.Code.flat(d, o, Fa.Env.push(fenv, Fa.Sym.atom{Fl.Atom.loc{n_fl}}), 1n+n_fl, bs2, u2))}, senv, k, n_loc)),
            Sl.Op.ins(op, senv, n_loc, gen.c(Sl.Code.gen(Flat.c(Fa.Code.flat(d, o, Fa.Env.push(fenv, Fa.Sym.atom{Fl.Atom.loc{n_fl}}), 1n+n_fl, bs2, u2)), senv2, k, 1n+n_loc))),
            gen.with.c(Sl.Code.gen(Flat.c(Fa.Code.flat(d, o, Fa.Env.push(fenv, Fa.Sym.atom{Fl.Atom.loc{n_fl}}), 1n+n_fl, bs2, u2)), senv2, k, 1n+n_loc), Fl.Op.room(op), c3 => Sl.Op.ins(op, senv, n_loc, c3))) : TopLe(Cd.Ins.code(_, n_loc, r), M);
           hold.cell.le(Sl.Atom.exps(senv, Con{a0, crest}), Nt.Wd.exp{fn_f}, Nt.Cell.exp{}, fn_f,
             gen.c(Sl.Code.gen(Flat.c(Fa.Code.flat(d, o, Fa.Env.push(fenv, Fa.Sym.atom{Fl.Atom.loc{n_fl}}), 1n+n_fl, bs2, u2)), senv2, k, 1n+n_loc)), n_loc, r, M,
             atom.exps.s1(senv, Con{a0, crest}, hsenv), hlen1,
             Li.lin([n_loc, By.Caps.cost(xs, 5n, 5n), bf, By.Code.cost(d, 5n, 5n, By.Env.with(kenv, [By.Know.loc(5n)]), kk, True{}), M],
               [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{6n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{43n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}, Li.Ex.v{4n}}],
               Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}}, Li.Ex.v{4n}, {==}, (hM1, {==})),
             hd(r, hr))))

def exp.own(cap: Fa.Caps, +o: Fa.Place, +n_fl: Nat, body: List<&2, Fl.Atom> -> Nat -> Fa.Flat,
  +xs: List<&2, By.Know>, +cn: Nat, +bf: Nat, +d: Cd0.Code, +fenv: Fa.Env(), +kenv: List<&2, By.Know>, +kk: Nat, +late: Bool,
  +senv: Sl.Env, +k: Nt.Exp, +n_loc: Nat, +M: Nat,
  elen: {List.length(&2, Fl.Atom, CapsAs(cap)) == cn : Nat},
  hcn1: Le(cn, 1n), henv: MatchEnv(fenv, kenv), hsenv: EnvS(senv), hnfl: {Env.n(senv) == n_fl : Nat},
  hM: Le(Nat.add(Nat.mul(16n, Nat.add(n_loc, 6n)), Nat.add(By.Hold.cost(cn, 5n, 5n, xs), Nat.add(bf, By.Code.cost(d, 5n, 5n, By.Env.with(kenv, [By.Hold.know(cn, 5n)]), kk, By.Hold.late(cn, late))))), M),
  ih_d: @+fenv2: Fa.Env() -> @+kenv2: List<&2, By.Know> -> @+n_fl2: Nat -> @+bs3: List<&2, Fl.Block> -> @+u3: Nat -> @+late2: Bool ->
    @+senv2: Sl.Env -> @+n_loc2: Nat ->
    MatchEnv(fenv2, kenv2) -> EnvS(senv2) -> {Env.n(senv2) == n_fl2 : Nat} ->
    Le(Nat.add(Nat.mul(16n, Nat.add(n_loc2, 6n)), By.Code.cost(d, 5n, 5n, kenv2, kk, late2)), M) ->
    CodeGenLe(Flat.c(Fa.Code.flat(d, o, fenv2, n_fl2, bs3, u3)), senv2, k, n_loc2, M)) ->
  CodeGenLe(Flat.c(Fa.Flat.exp(cap, o, n_fl, body, bs2 => u2 => a => n2 => Fa.Code.flat(d, o, Fa.Env.push(fenv, Fa.Sym.atom{a}), n2, bs2, u2))), senv, k, n_loc, M):
  match cap elen:
    case Fa.Caps{+cas, +cenv} el:
      +m = List.length(&2, Fl.Atom, cas)
      flat.block.own(body(cenv, m), o, Fl.Way.exp{}, m, +fn_f => +bs2 => +u2 => Fa.Flat.hold(cas, Fl.Val.exp{fn_f, Fl.Val.nil{}}, Fl.Op.exp{fn_f, cas}, n_fl, a => n2 => Fa.Code.flat(d, o, Fa.Env.push(fenv, Fa.Sym.atom{a}), n2, bs2, u2)),
        senv, k, n_loc, M,
        +fn_f => +bs2 => +u2 => exp.hold.own(cas, cn, fn_f, o, n_fl, bs2, u2, xs, bf, d, fenv, kenv, kk, late, senv, k, n_loc, M, el, hcn1, henv, hsenv, hnfl, hM, ih_d))

def match.env.push2(+fenv: Fa.Env(), +kenv: List<&2, By.Know>, +s1: Fa.Sym, +s2: Fa.Sym, +k1: By.Know, +k2: By.Know,
  he: MatchEnv(fenv, kenv), h1: MatchSym(s1, k1), h2: MatchSym(s2, k2)) ->
  MatchEnv(Fa.Env.push(Fa.Env.push(fenv, s1), s2), By.Env.with(kenv, [k1, k2])):
  +he1 = match.env.push(fenv, kenv, s1, k1, he, h1)
  +he2 = match.env.push(Fa.Env.push(fenv, s1), By.Env.with(kenv, [k1]), s2, k2, he1, h2)
  %list.app.assoc(By.Know, kenv, [k1], [k2]) :
    MatchEnv(Fa.Env.push(Fa.Env.push(fenv, s1), s2), _)
  he2

def open.own.atom(+a0: Fl.Atom, +w: Nat, +d: Cd0.Code, +o: Fa.Place, +fenv: Fa.Env(), +kenv: List<&2, By.Know>, +n_fl: Nat, +bs: List<&2, Fl.Block>, +u: Nat, +kk: Nat, +late: Bool,
  +senv: Sl.Env, +k: Nt.Exp, +n_loc: Nat, +M: Nat,
  henv: MatchEnv(fenv, kenv), +hsenv: EnvS(senv), hnfl: {Env.n(senv) == n_fl : Nat},
  +hM0: Le(Nat.add(Nat.mul(16n, Nat.add(n_loc, 6n)), Nat.add(32n, Nat.add(By.Late(late, 5n, 5n), Nat.add(Nat.mul(2n, w), By.Code.cost(d, 5n, 5n, By.Env.with(kenv, [By.Know.loc(5n), By.Know.loc(5n)]), kk, False{}))))), M),
  ih_d: @+fenv2: Fa.Env() -> @+kenv2: List<&2, By.Know> -> @+n_fl2: Nat -> @+late2: Bool ->
    @+senv2: Sl.Env -> @+n_loc2: Nat ->
    MatchEnv(fenv2, kenv2) -> EnvS(senv2) -> {Env.n(senv2) == n_fl2 : Nat} ->
    Le(Nat.add(Nat.mul(16n, Nat.add(n_loc2, 6n)), By.Code.cost(d, 5n, 5n, kenv2, kk, late2)), M) ->
    CodeGenLe(Flat.c(Fa.Code.flat(d, o, fenv2, n_fl2, bs, u)), senv2, k, n_loc2, M)) ->
  CodeGenLe(Flat.c(Fa.Flat.with(Fa.Code.flat(d, o, Fa.Env.push(Fa.Env.push(fenv, Fa.Sym.atom{Fl.Atom.loc{n_fl}}), Fa.Sym.atom{Fl.Atom.loc{1n+n_fl}}), 2n+n_fl, bs, u), c3 => Fl.Code.open{a0, c3})), senv, k, n_loc, M):
  +senv2 = Sl.Env.with(Sl.Exp.locs(2n, n_loc, Nil{}), senv)
  +hn2 : {Env.n(senv2) == 2n+n_fl : Nat} =
    Equal.trans(Nat, Env.n(senv2), 2n+Env.n(senv), 2n+n_fl, env.with.n(Sl.Exp.locs(2n, n_loc, Nil{}), senv), Equal.cong(Nat, Nat, x => 2n+x, Env.n(senv), n_fl, hnfl))
  +fenv2 = Fa.Env.push(Fa.Env.push(fenv, Fa.Sym.atom{Fl.Atom.loc{n_fl}}), Fa.Sym.atom{Fl.Atom.loc{1n+n_fl}})
  hd : CodeGenLe(Flat.c(Fa.Code.flat(d, o, fenv2, 2n+n_fl, bs, u)), senv2, k, 2n+n_loc, M) =
    ih_d(fenv2, By.Env.with(kenv, [By.Know.loc(5n), By.Know.loc(5n)]), 2n+n_fl, False{}, senv2, 2n+n_loc,
      match.env.push2(fenv, kenv, Fa.Sym.atom{Fl.Atom.loc{n_fl}}, Fa.Sym.atom{Fl.Atom.loc{1n+n_fl}}, By.Know.loc(5n), By.Know.loc(5n), henv, Unit{}, Unit{}),
      env.with.s1(Sl.Exp.locs(2n, n_loc, Nil{}), senv, exp.locs.s1(2n, n_loc, Nil{}, Unit{}), hsenv), hn2,
      Li.lin([n_loc, By.Late(late, 5n, 5n), w, By.Code.cost(d, 5n, 5n, By.Env.with(kenv, [By.Know.loc(5n), By.Know.loc(5n)]), kk, False{}), M],
        [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{6n}}}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{2n}}, Li.Ex.v{3n}}}}}, Li.Ex.v{4n}}],
        Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}, Li.Ex.k{6n}}}, Li.Ex.v{3n}}, Li.Ex.v{4n}, {==}, (hM0, {==})))
  +e0 = Sl.Atom.exp(senv, a0)
  +he0 : Le(Exp.s(e0), 1n) = atom.exp.s1(senv, a0, hsenv)
  flat.with.own(Fa.Code.flat(d, o, fenv2, 2n+n_fl, bs, u), c3 => Fl.Code.open{a0, c3}, senv, k, n_loc, M,
    +r => hr =>
      (%Equal.sym(Nt.Ins, gen.c(Sl.Code.gen(Fl.Code.open{a0, Flat.c(Fa.Code.flat(d, o, fenv2, 2n+n_fl, bs, u))}, senv, k, n_loc)),
        Nt.Ins.call{Sl.Rt.head(), [e0], Nt.Ins.call{Sl.Rt.tail(), [e0], gen.c(Sl.Code.gen(Flat.c(Fa.Code.flat(d, o, fenv2, 2n+n_fl, bs, u)), senv2, k, 2n+n_loc))}},
        gen.with.c(Sl.Code.gen(Flat.c(Fa.Code.flat(d, o, fenv2, 2n+n_fl, bs, u)), senv2, k, 2n+n_loc), 0n, c3 => Nt.Ins.call{Sl.Rt.head(), [e0], Nt.Ins.call{Sl.Rt.tail(), [e0], c3}})) : TopLe(Cd.Ins.code(_, n_loc, r), M);
       call.put.le([e0], Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{Sl.Rt.head()}}, Cd.Word32.k{0}}, n_loc, 0n, n_loc,
         Cd.Ins.code(Nt.Ins.call{Sl.Rt.tail(), [e0], gen.c(Sl.Code.gen(Flat.c(Fa.Code.flat(d, o, fenv2, 2n+n_fl, bs, u)), senv2, k, 2n+n_loc))}, 1n+n_loc, r), M,
         (he0, Unit{}),
         Li.lin([n_loc, By.Late(late, 5n, 5n), w, By.Code.cost(d, 5n, 5n, By.Env.with(kenv, [By.Know.loc(5n), By.Know.loc(5n)]), kk, False{}), M],
           [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{6n}}}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{2n}}, Li.Ex.v{3n}}}}}, Li.Ex.v{4n}}],
           Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Ex.v{4n}, {==}, (hM0, {==})),
         Li.lin([n_loc, By.Late(late, 5n, 5n), w, By.Code.cost(d, 5n, 5n, By.Env.with(kenv, [By.Know.loc(5n), By.Know.loc(5n)]), kk, False{}), M],
           [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{6n}}}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{2n}}, Li.Ex.v{3n}}}}}, Li.Ex.v{4n}}],
           Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}}, Li.Ex.v{4n}, {==}, (hM0, {==})),
         call.put.le([e0], Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{Sl.Rt.tail()}}, Cd.Word32.k{0}}, 1n+n_loc, 0n, 1n+n_loc,
           Cd.Ins.code(gen.c(Sl.Code.gen(Flat.c(Fa.Code.flat(d, o, fenv2, 2n+n_fl, bs, u)), senv2, k, 2n+n_loc)), 2n+n_loc, r), M,
           (he0, Unit{}),
           Li.lin([n_loc, By.Late(late, 5n, 5n), w, By.Code.cost(d, 5n, 5n, By.Env.with(kenv, [By.Know.loc(5n), By.Know.loc(5n)]), kk, False{}), M],
             [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{6n}}}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{2n}}, Li.Ex.v{3n}}}}}, Li.Ex.v{4n}}],
             Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}}, Li.Ex.v{4n}, {==}, (hM0, {==})),
           Li.lin([n_loc, By.Late(late, 5n, 5n), w, By.Code.cost(d, 5n, 5n, By.Env.with(kenv, [By.Know.loc(5n), By.Know.loc(5n)]), kk, False{}), M],
             [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{6n}}}, Li.Ex.add{Li.Ex.k{32n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{2n}}, Li.Ex.v{3n}}}}}, Li.Ex.v{4n}}],
             Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{0n}}}, Li.Ex.v{4n}, {==}, (hM0, {==})),
           hd(r, hr)))))

def open.own(s: Fa.Sym, ka: By.Know, +d: Cd0.Code, +o: Fa.Place, +fenv: Fa.Env(), +kenv: List<&2, By.Know>, +n_fl: Nat, +bs: List<&2, Fl.Block>, +u: Nat, +kk: Nat, +late: Bool,
  +senv: Sl.Env, +k: Nt.Exp, +n_loc: Nat, +M: Nat,
  hsk: MatchSym(s, ka), henv: MatchEnv(fenv, kenv), hsenv: EnvS(senv), hnfl: {Env.n(senv) == n_fl : Nat},
  hM: Le(Nat.add(Nat.mul(16n, Nat.add(n_loc, 6n)), By.Open.cost(ka, 5n, 5n, late, x => y => l => By.Code.cost(d, 5n, 5n, By.Env.with(kenv, [x, y]), kk, l))), M),
  ih_d: @+fenv2: Fa.Env() -> @+kenv2: List<&2, By.Know> -> @+n_fl2: Nat -> @+late2: Bool ->
    @+senv2: Sl.Env -> @+n_loc2: Nat ->
    MatchEnv(fenv2, kenv2) -> EnvS(senv2) -> {Env.n(senv2) == n_fl2 : Nat} ->
    Le(Nat.add(Nat.mul(16n, Nat.add(n_loc2, 6n)), By.Code.cost(d, 5n, 5n, kenv2, kk, late2)), M) ->
    CodeGenLe(Flat.c(Fa.Code.flat(d, o, fenv2, n_fl2, bs, u)), senv2, k, n_loc2, M)) ->
  CodeGenLe(Flat.c(Fa.Flat.open(s, n_fl, x => y => n2 => Fa.Code.flat(d, o, Fa.Env.push(Fa.Env.push(fenv, x), y), n2, bs, u))), senv, k, n_loc, M):
  match s ka hsk hM:
    case Fa.Sym.list{_, +sx, +sy} By.Know.list{+kx, +ky} hp hM0:
      (hx, hy) = hp
      ih_d(Fa.Env.push(Fa.Env.push(fenv, sx), sy), By.Env.with(kenv, [kx, ky]), n_fl, late, senv, n_loc,
        match.env.push2(fenv, kenv, sx, sy, kx, ky, henv, hx, hy), hsenv, hnfl, hM0)
    case Fa.Sym.list{+i, +sx, +sy} By.Know.at{_} h0 _:
      Empty.absurd(CodeGenLe(Flat.c(Fa.Flat.open(Fa.Sym.list{i, sx, sy}, n_fl, x => y => n2 => Fa.Code.flat(d, o, Fa.Env.push(Fa.Env.push(fenv, x), y), n2, bs, u))), senv, k, n_loc, M), h0)
    case Fa.Sym.list{+i, +sx, +sy} By.Know.lab{} h0 _:
      Empty.absurd(CodeGenLe(Flat.c(Fa.Flat.open(Fa.Sym.list{i, sx, sy}, n_fl, x => y => n2 => Fa.Code.flat(d, o, Fa.Env.push(Fa.Env.push(fenv, x), y), n2, bs, u))), senv, k, n_loc, M), h0)
    case Fa.Sym.list{+i, +sx, +sy} By.Know.nil{} h0 _:
      Empty.absurd(CodeGenLe(Flat.c(Fa.Flat.open(Fa.Sym.list{i, sx, sy}, n_fl, x => y => n2 => Fa.Code.flat(d, o, Fa.Env.push(Fa.Env.push(fenv, x), y), n2, bs, u))), senv, k, n_loc, M), h0)
    case Fa.Sym.list{+i, +sx, +sy} By.Know.imm{} h0 _:
      Empty.absurd(CodeGenLe(Flat.c(Fa.Flat.open(Fa.Sym.list{i, sx, sy}, n_fl, x => y => n2 => Fa.Code.flat(d, o, Fa.Env.push(Fa.Env.push(fenv, x), y), n2, bs, u))), senv, k, n_loc, M), h0)
    case Fa.Sym.atom{+a0} By.Know.list{_, _} h0 _:
      Empty.absurd(CodeGenLe(Flat.c(Fa.Flat.open(Fa.Sym.atom{a0}, n_fl, x => y => n2 => Fa.Code.flat(d, o, Fa.Env.push(Fa.Env.push(fenv, x), y), n2, bs, u))), senv, k, n_loc, M), h0)
    case Fa.Sym.atom{+a0} By.Know.at{+w} _ hM0:
      open.own.atom(a0, w, d, o, fenv, kenv, n_fl, bs, u, kk, late, senv, k, n_loc, M, henv, hsenv, hnfl, hM0, ih_d)
    case Fa.Sym.atom{+a0} By.Know.lab{} _ hM0:
      open.own.atom(a0, 8n, d, o, fenv, kenv, n_fl, bs, u, kk, late, senv, k, n_loc, M, henv, hsenv, hnfl, hM0, ih_d)
    case Fa.Sym.atom{+a0} By.Know.nil{} _ hM0:
      open.own.atom(a0, 8n, d, o, fenv, kenv, n_fl, bs, u, kk, late, senv, k, n_loc, M, henv, hsenv, hnfl, hM0, ih_d)
    case Fa.Sym.atom{+a0} By.Know.imm{} _ hM0:
      open.own.atom(a0, 8n, d, o, fenv, kenv, n_fl, bs, u, kk, late, senv, k, n_loc, M, henv, hsenv, hnfl, hM0, ih_d)

def split.code.own(stored: Bool, +q: Bool, +x: Fl.Atom, +c3: Fl.Code, +senv: Sl.Env, +k: Nt.Exp, +n_loc: Nat, +M: Nat,
  hsenv: EnvS(senv), +hn2: Le(Nat.mul(16n, 2n+n_loc), M),
  hc: CodeGenLe(c3, Sl.Env.with(Sl.Exp.loads(2n, n_loc, 0n), senv), k, 1n+n_loc, M)) ->
  CodeGenLe(Fa.Split.code.if(stored, q, x, c3), senv, k, n_loc, M):
  match stored:
    case True{}:
      +ex = Sl.Atom.exp(senv, x)
      +hex : Le(Exp.s(ex), 1n) = atom.exp.s1(senv, x, hsenv)
      +senv2 = Sl.Env.with(Sl.Exp.loads(2n, n_loc, 0n), senv)
      +hn1 : Le(Nat.mul(16n, 1n+n_loc), M) =
        Li.lin([n_loc, M], [Li.Hy{1n, Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}}, Li.Ex.v{1n}}],
          Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Ex.v{1n}, {==}, (hn2, {==}))
      +r => hr =>
        (%Equal.sym(Nt.Ins, gen.c(Sl.Code.gen(Fl.Code.pair{q, x, c3}, senv, k, n_loc)),
          Nt.Ins.let{ex, Nt.Ins.if{Sl.Test.first(q), Nt.Exp.loc{n_loc}, Sl.Exp.any(), gen.c(Sl.Code.gen(c3, senv2, k, 1n+n_loc)), Sl.Ins.stuck()}},
          gen.with.c(Sl.Code.gen(c3, senv2, k, 1n+n_loc), 0n, c4 => Nt.Ins.let{ex, Nt.Ins.if{Sl.Test.first(q), Nt.Exp.loc{n_loc}, Sl.Exp.any(), c4, Sl.Ins.stuck()}})) : TopLe(Cd.Ins.code(_, n_loc, r), M);
         exp.put.le(ex, n_loc, n_loc,
           Cd.Ins.code(Nt.Ins.if{Sl.Test.first(q), Nt.Exp.loc{n_loc}, Sl.Exp.any(), gen.c(Sl.Code.gen(c3, senv2, k, 1n+n_loc)), Sl.Ins.stuck()}, 1n+n_loc, r), M,
           hn1,
           Li.lin([n_loc, Exp.s(ex), M], [Li.Hy{16n, Li.Ex.v{1n}, Li.Ex.k{1n}}, Li.Hy{1n, Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Ex.v{2n}}],
             Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.v{2n}, {==}, (hex, (hn1, {==}))),
           ins.if.any(Sl.Test.first(q), Nt.Exp.loc{n_loc}, gen.c(Sl.Code.gen(c3, senv2, k, 1n+n_loc)), Sl.Ins.stuck(), 1n+n_loc, r, M,
             Li.lin([n_loc, M], [Li.Hy{1n, Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Ex.v{1n}}],
               Li.Ex.mul{16n, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.k{0n}}}, Li.Ex.v{1n}, {==}, (hn1, {==})),
             hc, ins.stuck.le(1n+n_loc, r, M, hr))))
    case False{}:
      +ex = Sl.Atom.exp(senv, x)
      +hex : Le(Exp.s(ex), 1n) = atom.exp.s1(senv, x, hsenv)
      +senv2 = Sl.Env.with(Sl.Exp.loads(2n, n_loc, 0n), senv)
      +hn1 : Le(Nat.mul(16n, 1n+n_loc), M) =
        Li.lin([n_loc, M], [Li.Hy{1n, Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}}, Li.Ex.v{1n}}],
          Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Ex.v{1n}, {==}, (hn2, {==}))
      +r => hr =>
        (%Equal.sym(Nt.Ins, gen.c(Sl.Code.gen(Fl.Code.split{q, x, c3}, senv, k, n_loc)),
          Sl.Ins.pair(ex, Nt.Ins.if{Sl.Test.first(q), Nt.Exp.loc{n_loc}, Sl.Exp.any(), gen.c(Sl.Code.gen(c3, senv2, k, 1n+n_loc)), Sl.Ins.stuck()}),
          gen.with.c(Sl.Code.gen(c3, senv2, k, 1n+n_loc), Fl.Split.room(), c4 => Sl.Ins.pair(ex, Nt.Ins.if{Sl.Test.first(q), Nt.Exp.loc{n_loc}, Sl.Exp.any(), c4, Sl.Ins.stuck()}))) : TopLe(Cd.Ins.code(_, n_loc, r), M);
         ins.fix.any(Nt.Test.is_pair{}, ex, ex, Sl.Rt.split(), [ex],
           Nt.Ins.if{Sl.Test.first(q), Nt.Exp.loc{n_loc}, Sl.Exp.any(), gen.c(Sl.Code.gen(c3, senv2, k, 1n+n_loc)), Sl.Ins.stuck()}, n_loc, r, M,
           hex, hex, (hex, Unit{}), hn2,
           ins.if.any(Sl.Test.first(q), Nt.Exp.loc{n_loc}, gen.c(Sl.Code.gen(c3, senv2, k, 1n+n_loc)), Sl.Ins.stuck(), 1n+n_loc, r, M,
             Li.lin([n_loc, M], [Li.Hy{1n, Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Ex.v{1n}}],
               Li.Ex.mul{16n, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.k{0n}}}, Li.Ex.v{1n}, {==}, (hn1, {==})),
             hc, ins.stuck.le(1n+n_loc, r, M, hr))))

def split.own(x: Fl.Atom, +q: Bool, +d: Cd0.Code, +o: Fa.Place, +fenv: Fa.Env(), +kenv: List<&2, By.Know>, +n_fl: Nat, +bs: List<&2, Fl.Block>, +u: Nat, +kk: Nat,
  +senv: Sl.Env, +k: Nt.Exp, +n_loc: Nat, +M: Nat, +pa: Nat,
  hsenv: EnvS(senv),
  hM0: Le(Nat.add(Nat.mul(16n, Nat.add(n_loc, 6n)), Nat.add(71n, Nat.add(Nat.mul(3n, pa), By.Code.cost(d, 5n, 5n, By.Env.with(kenv, [By.Know.load(5n), By.Know.load(5n)]), kk, False{})))), M),
  hd: CodeGenLe(Flat.c(Fa.Code.flat(d, o, Fa.Env.levels(2n, n_fl, fenv), 2n+n_fl, bs, u)), Sl.Env.with(Sl.Exp.loads(2n, n_loc, 0n), senv), k, 1n+n_loc, M)) ->
  CodeGenLe(Flat.c(Fa.Flat.apart(x, bs, u, z => Fa.Flat.with(Fa.Code.flat(d, o, Fa.Env.levels(2n, n_fl, fenv), 2n+n_fl, bs, u), c3 => Fa.Split.code(q, x, n_fl, c3)))), senv, k, n_loc, M):
  match x:
    case Fl.Atom.imm{_}:
      +r => hr => ins.stuck.le(n_loc, r, M, hr)
    case Fl.Atom.loc{+j}:
      flat.with.own(Fa.Code.flat(d, o, Fa.Env.levels(2n, n_fl, fenv), 2n+n_fl, bs, u), c3 => Fa.Split.code(q, Fl.Atom.loc{j}, n_fl, c3), senv, k, n_loc, M,
        split.code.own(Fa.Code.needs_pair(Flat.c(Fa.Code.flat(d, o, Fa.Env.levels(2n, n_fl, fenv), 2n+n_fl, bs, u)), n_fl, 8n), q, Fl.Atom.loc{j},
          Flat.c(Fa.Code.flat(d, o, Fa.Env.levels(2n, n_fl, fenv), 2n+n_fl, bs, u)), senv, k, n_loc, M, hsenv,
          Li.lin([n_loc, pa, By.Code.cost(d, 5n, 5n, By.Env.with(kenv, [By.Know.load(5n), By.Know.load(5n)]), kk, False{}), M],
            [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{6n}}}, Li.Ex.add{Li.Ex.k{71n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{1n}}, Li.Ex.v{2n}}}}, Li.Ex.v{3n}}],
            Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}}, Li.Ex.v{3n}, {==}, (hM0, {==})), hd))

def unpair.own(x: Fl.Atom, +d: Cd0.Code, +o: Fa.Place, +fenv: Fa.Env(), +kenv: List<&2, By.Know>, +n_fl: Nat, +bs: List<&2, Fl.Block>, +u: Nat, +kk: Nat,
  +senv: Sl.Env, +k: Nt.Exp, +n_loc: Nat, +M: Nat, +pa: Nat,
  hsenv: EnvS(senv),
  +hM0: Le(Nat.add(Nat.mul(16n, Nat.add(n_loc, 6n)), Nat.add(88n, Nat.add(Nat.mul(3n, pa), By.Code.cost(d, 5n, 5n, By.Env.with(kenv, [By.Know.loc(5n), By.Know.load(5n), By.Know.load(5n)]), kk, False{})))), M),
  hd: CodeGenLe(Flat.c(Fa.Code.flat(d, o, Fa.Env.levels(3n, n_fl, fenv), 3n+n_fl, bs, u)), Sl.Env.with(Con{Nt.Exp.loc{1n+n_loc}, Sl.Exp.loads(2n, n_loc, 0n)}, senv), k, 2n+n_loc, M)) ->
  CodeGenLe(Flat.c(Fa.Flat.apart(x, bs, u, z => Fa.Flat.with(Fa.Code.flat(d, o, Fa.Env.levels(3n, n_fl, fenv), 3n+n_fl, bs, u), c3 => Fl.Code.unpair{x, c3}))), senv, k, n_loc, M):
  match x:
    case Fl.Atom.imm{_}:
      +r => hr => ins.stuck.le(n_loc, r, M, hr)
    case Fl.Atom.loc{+j}:
      +senv2 = Sl.Env.with(Con{Nt.Exp.loc{1n+n_loc}, Sl.Exp.loads(2n, n_loc, 0n)}, senv)
      +ex = Sl.Atom.exp(senv, Fl.Atom.loc{j})
      +hex : Le(Exp.s(ex), 1n) = atom.exp.s1(senv, Fl.Atom.loc{j}, hsenv)
      flat.with.own(Fa.Code.flat(d, o, Fa.Env.levels(3n, n_fl, fenv), 3n+n_fl, bs, u), c3 => Fl.Code.unpair{Fl.Atom.loc{j}, c3}, senv, k, n_loc, M,
        +r => hr =>
          (%Equal.sym(Nt.Ins, gen.c(Sl.Code.gen(Fl.Code.unpair{Fl.Atom.loc{j}, Flat.c(Fa.Code.flat(d, o, Fa.Env.levels(3n, n_fl, fenv), 3n+n_fl, bs, u))}, senv, k, n_loc)),
            Sl.Ins.pair(ex, Nt.Ins.let{Sl.Exp.flag(Nt.Exp.loc{n_loc}), gen.c(Sl.Code.gen(Flat.c(Fa.Code.flat(d, o, Fa.Env.levels(3n, n_fl, fenv), 3n+n_fl, bs, u)), senv2, k, 2n+n_loc))}),
            gen.with.c(Sl.Code.gen(Flat.c(Fa.Code.flat(d, o, Fa.Env.levels(3n, n_fl, fenv), 3n+n_fl, bs, u)), senv2, k, 2n+n_loc), Fl.Split.room(), c3 => Sl.Ins.pair(ex, Nt.Ins.let{Sl.Exp.flag(Nt.Exp.loc{n_loc}), c3}))) : TopLe(Cd.Ins.code(_, n_loc, r), M);
           ins.fix.any(Nt.Test.is_pair{}, ex, ex, Sl.Rt.split(), [ex],
             Nt.Ins.let{Sl.Exp.flag(Nt.Exp.loc{n_loc}), gen.c(Sl.Code.gen(Flat.c(Fa.Code.flat(d, o, Fa.Env.levels(3n, n_fl, fenv), 3n+n_fl, bs, u)), senv2, k, 2n+n_loc))}, n_loc, r, M,
             hex, hex, (hex, Unit{}),
             Li.lin([n_loc, pa, By.Code.cost(d, 5n, 5n, By.Env.with(kenv, [By.Know.loc(5n), By.Know.load(5n), By.Know.load(5n)]), kk, False{}), M],
               [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{6n}}}, Li.Ex.add{Li.Ex.k{88n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{1n}}, Li.Ex.v{2n}}}}, Li.Ex.v{3n}}],
               Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}}, Li.Ex.v{3n}, {==}, (hM0, {==})),
             exp.put.le(Sl.Exp.flag(Nt.Exp.loc{n_loc}), 1n+n_loc, 1n+n_loc,
               Cd.Ins.code(gen.c(Sl.Code.gen(Flat.c(Fa.Code.flat(d, o, Fa.Env.levels(3n, n_fl, fenv), 3n+n_fl, bs, u)), senv2, k, 2n+n_loc)), 2n+n_loc, r), M,
               Li.lin([n_loc, pa, By.Code.cost(d, 5n, 5n, By.Env.with(kenv, [By.Know.loc(5n), By.Know.load(5n), By.Know.load(5n)]), kk, False{}), M],
                 [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{6n}}}, Li.Ex.add{Li.Ex.k{88n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{1n}}, Li.Ex.v{2n}}}}, Li.Ex.v{3n}}],
                 Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}}, Li.Ex.v{3n}, {==}, (hM0, {==})),
               Li.lin([n_loc, pa, By.Code.cost(d, 5n, 5n, By.Env.with(kenv, [By.Know.loc(5n), By.Know.load(5n), By.Know.load(5n)]), kk, False{}), M],
                 [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{6n}}}, Li.Ex.add{Li.Ex.k{88n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{1n}}, Li.Ex.v{2n}}}}, Li.Ex.v{3n}}],
                 Li.Ex.mul{16n, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.k{2n}}}, Li.Ex.v{3n}, {==}, (hM0, {==})),
               hd(r, hr)))))

def flat.if.own(ok: Bool, r1: Unit -> Fa.Flat, r2: Unit -> Fa.Flat, +senv: Sl.Env, +k: Nt.Exp, +n_loc: Nat, +M: Nat,
  h1: CodeGenLe(Flat.c(r1(Unit{})), senv, k, n_loc, M),
  h2: CodeGenLe(Flat.c(r2(Unit{})), senv, k, n_loc, M)) ->
  CodeGenLe(Flat.c(Fa.Flat.if(ok, r1, r2)), senv, k, n_loc, M):
  match ok:
    case True{}:
      h1
    case False{}:
      h2

def test.data.own(x: Fl.Atom, +d: Cd0.Code, +o: Fa.Place, +fenv: Fa.Env(), +kenv: List<&2, By.Know>, +n_fl: Nat, +bs: List<&2, Fl.Block>, +u: Nat, +kk: Nat, +late: Bool,
  +senv: Sl.Env, +k: Nt.Exp, +n_loc: Nat, +M: Nat,
  hsenv: EnvS(senv),
  hMd: Le(Nat.add(Nat.mul(16n, Nat.add(n_loc, 6n)), By.Code.cost(d, 5n, 5n, kenv, kk, late)), M),
  hd: CodeGenLe(Flat.c(Fa.Code.flat(d, o, fenv, n_fl, bs, u)), senv, k, n_loc, M)) ->
  CodeGenLe(Flat.c(Fa.Flat.test(x, v => Fl.Val.is_data(v), bs, u, z => Fa.Code.flat(d, o, fenv, n_fl, bs, u), c3 => Fl.Code.data{x, c3})), senv, k, n_loc, M):
  match x:
    case Fl.Atom.imm{+v}:
      flat.if.own(Fl.Val.is_data(v), z => Fa.Code.flat(d, o, fenv, n_fl, bs, u), z => Fa.Flat.stuck(bs, u), senv, k, n_loc, M, hd, +r => hr => ins.stuck.le(n_loc, r, M, hr))
    case Fl.Atom.loc{+j}:
      +ex = Sl.Atom.exp(senv, Fl.Atom.loc{j})
      +hex : Le(Exp.s(ex), 1n) = atom.exp.s1(senv, Fl.Atom.loc{j}, hsenv)
      +hxe : Le(Nat.mul(16n, Nat.add(n_loc, Exp.s(ex))), M) =
        Li.lin([n_loc, Exp.s(ex), By.Code.cost(d, 5n, 5n, kenv, kk, late), M],
          [Li.Hy{16n, Li.Ex.v{1n}, Li.Ex.k{1n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{6n}}}, Li.Ex.v{2n}}, Li.Ex.v{3n}}],
          Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.v{3n}, {==}, (hex, (hMd, {==})))
      flat.with.own(Fa.Code.flat(d, o, fenv, n_fl, bs, u), c3 => Fl.Code.data{Fl.Atom.loc{j}, c3}, senv, k, n_loc, M,
        +r => hr =>
          (%Equal.sym(Nt.Ins, gen.c(Sl.Code.gen(Fl.Code.data{Fl.Atom.loc{j}, Flat.c(Fa.Code.flat(d, o, fenv, n_fl, bs, u))}, senv, k, n_loc)),
            Nt.Ins.if{Nt.Test.data{}, ex, Sl.Exp.any(), gen.c(Sl.Code.gen(Flat.c(Fa.Code.flat(d, o, fenv, n_fl, bs, u)), senv, k, n_loc)), Sl.Ins.stuck()},
            gen.with.c(Sl.Code.gen(Flat.c(Fa.Code.flat(d, o, fenv, n_fl, bs, u)), senv, k, n_loc), 0n, c3 => Nt.Ins.if{Nt.Test.data{}, ex, Sl.Exp.any(), c3, Sl.Ins.stuck()})) : TopLe(Cd.Ins.code(_, n_loc, r), M);
           ins.if.any(Nt.Test.data{}, ex, gen.c(Sl.Code.gen(Flat.c(Fa.Code.flat(d, o, fenv, n_fl, bs, u)), senv, k, n_loc)), Sl.Ins.stuck(), n_loc, r, M, hxe, hd, ins.stuck.le(n_loc, r, M, hr))))

def test.rfl.own(x: Fl.Atom, +d: Cd0.Code, +o: Fa.Place, +fenv: Fa.Env(), +kenv: List<&2, By.Know>, +n_fl: Nat, +bs: List<&2, Fl.Block>, +u: Nat, +kk: Nat, +late: Bool,
  +senv: Sl.Env, +k: Nt.Exp, +n_loc: Nat, +M: Nat,
  hsenv: EnvS(senv),
  hMd: Le(Nat.add(Nat.mul(16n, Nat.add(n_loc, 6n)), By.Code.cost(d, 5n, 5n, kenv, kk, late)), M),
  hd: CodeGenLe(Flat.c(Fa.Code.flat(d, o, fenv, n_fl, bs, u)), senv, k, n_loc, M)) ->
  CodeGenLe(Flat.c(Fa.Flat.test(x, v => Fa.Val.is_rfl(v), bs, u, z => Fa.Code.flat(d, o, fenv, n_fl, bs, u), c3 => Fl.Code.rfl{x, c3})), senv, k, n_loc, M):
  match x:
    case Fl.Atom.imm{+v}:
      flat.if.own(Fa.Val.is_rfl(v), z => Fa.Code.flat(d, o, fenv, n_fl, bs, u), z => Fa.Flat.stuck(bs, u), senv, k, n_loc, M, hd, +r => hr => ins.stuck.le(n_loc, r, M, hr))
    case Fl.Atom.loc{+j}:
      +ex = Sl.Atom.exp(senv, Fl.Atom.loc{j})
      +hex : Le(Exp.s(ex), 1n) = atom.exp.s1(senv, Fl.Atom.loc{j}, hsenv)
      +hxe : Le(Nat.mul(16n, Nat.add(n_loc, Exp.s(ex))), M) =
        Li.lin([n_loc, Exp.s(ex), By.Code.cost(d, 5n, 5n, kenv, kk, late), M],
          [Li.Hy{16n, Li.Ex.v{1n}, Li.Ex.k{1n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{6n}}}, Li.Ex.v{2n}}, Li.Ex.v{3n}}],
          Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.v{3n}, {==}, (hex, (hMd, {==})))
      flat.with.own(Fa.Code.flat(d, o, fenv, n_fl, bs, u), c3 => Fl.Code.rfl{Fl.Atom.loc{j}, c3}, senv, k, n_loc, M,
        +r => hr =>
          (%Equal.sym(Nt.Ins, gen.c(Sl.Code.gen(Fl.Code.rfl{Fl.Atom.loc{j}, Flat.c(Fa.Code.flat(d, o, fenv, n_fl, bs, u))}, senv, k, n_loc)),
            Nt.Ins.if{Nt.Test.rfl{}, ex, Sl.Exp.any(), gen.c(Sl.Code.gen(Flat.c(Fa.Code.flat(d, o, fenv, n_fl, bs, u)), senv, k, n_loc)), Sl.Ins.stuck()},
            gen.with.c(Sl.Code.gen(Flat.c(Fa.Code.flat(d, o, fenv, n_fl, bs, u)), senv, k, n_loc), 0n, c3 => Nt.Ins.if{Nt.Test.rfl{}, ex, Sl.Exp.any(), c3, Sl.Ins.stuck()})) : TopLe(Cd.Ins.code(_, n_loc, r), M);
           ins.if.any(Nt.Test.rfl{}, ex, gen.c(Sl.Code.gen(Flat.c(Fa.Code.flat(d, o, fenv, n_fl, bs, u)), senv, k, n_loc)), Sl.Ins.stuck(), n_loc, r, M, hxe, hd, ins.stuck.le(n_loc, r, M, hr))))

def mat.own.loc(+idx: Nat, +w: Nat, +j: List<&2, Word(8n)>, +h: Cd0.Code, +m: Cd0.Code, +o: Fa.Place, +fenv: Fa.Env(), +kenv: List<&2, By.Know>, +n_fl: Nat, +bs: List<&2, Fl.Block>, +u: Nat, +kk: Nat, +late: Bool,
  +senv: Sl.Env, +k: Nt.Exp, +n_loc: Nat, +M: Nat,
  hsenv: EnvS(senv),
  +hM1: Le(Nat.add(Nat.mul(16n, Nat.add(n_loc, 6n)), Nat.add(25n, Nat.add(By.Late(late, 5n, 5n), Nat.add(Nat.mul(2n, w), Nat.add(By.Code.cost(h, 5n, 5n, kenv, kk, late), By.Code.cost(m, 5n, 5n, kenv, kk, late)))))), M),
  ih_h: Le(Nat.add(Nat.mul(16n, Nat.add(n_loc, 6n)), By.Code.cost(h, 5n, 5n, kenv, kk, late)), M) -> CodeGenLe(Flat.c(Fa.Code.flat(h, o, fenv, n_fl, bs, u)), senv, k, n_loc, M),
  ih_m: @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> Le(Nat.add(Nat.mul(16n, Nat.add(n_loc, 6n)), By.Code.cost(m, 5n, 5n, kenv, kk, late)), M) -> CodeGenLe(Flat.c(Fa.Code.flat(m, o, fenv, n_fl, bs2, u2)), senv, k, n_loc, M)) ->
  CodeGenLe(Flat.c(Fa.Flat.or(Fa.Code.flat(h, o, fenv, n_fl, bs, u), bs2 => u2 => Fa.Code.flat(m, o, fenv, n_fl, bs2, u2), ch => cm => Fl.Code.mat{Fl.Atom.loc{idx}, j, ch, cm})), senv, k, n_loc, M):
  +ch = By.Code.cost(h, 5n, 5n, kenv, kk, late)
  +cm = By.Code.cost(m, 5n, 5n, kenv, kk, late)
  +hMh : Le(Nat.add(Nat.mul(16n, Nat.add(n_loc, 6n)), ch), M) =
    Li.lin([n_loc, By.Late(late, 5n, 5n), w, ch, cm, M],
      [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{6n}}}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}}}}, Li.Ex.v{5n}}],
      Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{6n}}}, Li.Ex.v{3n}}, Li.Ex.v{5n}, {==}, (hM1, {==}))
  +hMm : Le(Nat.add(Nat.mul(16n, Nat.add(n_loc, 6n)), cm), M) =
    Li.lin([n_loc, By.Late(late, 5n, 5n), w, ch, cm, M],
      [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{6n}}}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}}}}, Li.Ex.v{5n}}],
      Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{6n}}}, Li.Ex.v{4n}}, Li.Ex.v{5n}, {==}, (hM1, {==}))
  hh0 : CodeGenLe(Flat.c(Fa.Code.flat(h, o, fenv, n_fl, bs, u)), senv, k, n_loc, M) = ih_h(hMh)
  +ex = Sl.Atom.exp(senv, Fl.Atom.loc{idx})
  +hex : Le(Exp.s(ex), 1n) = atom.exp.s1(senv, Fl.Atom.loc{idx}, hsenv)
  +hxe : Le(Nat.mul(16n, Nat.add(n_loc, Exp.s(ex))), M) =
    Li.lin([n_loc, Exp.s(ex), ch, M], [Li.Hy{16n, Li.Ex.v{1n}, Li.Ex.k{1n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{6n}}}, Li.Ex.v{2n}}, Li.Ex.v{3n}}],
      Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.v{3n}, {==}, (hex, (hMh, {==})))
  flat.or.own(Fa.Code.flat(h, o, fenv, n_fl, bs, u), bs2 => u2 => Fa.Code.flat(m, o, fenv, n_fl, bs2, u2),
    fch => fcm => Fl.Code.mat{Fl.Atom.loc{idx}, j, fch, fcm}, senv, k, n_loc, M,
    +fch => +bs2 => +u2 => eh =>
      +fcm = Flat.c(Fa.Code.flat(m, o, fenv, n_fl, bs2, u2))
      hh : CodeGenLe(fch, senv, k, n_loc, M) = (%eh : CodeGenLe(Flat.c(_), senv, k, n_loc, M); hh0)
      hm : CodeGenLe(fcm, senv, k, n_loc, M) = ih_m(bs2, u2, hMm)
      +r => hr =>
        (%Equal.sym(Nt.Ins, gen.c(Sl.Code.gen(Fl.Code.mat{Fl.Atom.loc{idx}, j, fch, fcm}, senv, k, n_loc)),
          Nt.Ins.if{Nt.Test.lab{j}, ex, Sl.Exp.any(), gen.c(Sl.Code.gen(fch, senv, k, n_loc)), Nt.Ins.if{Nt.Test.is_lab{}, ex, Sl.Exp.any(), gen.c(Sl.Code.gen(fcm, senv, k, n_loc)), Sl.Ins.stuck()}},
          gen.or.c(Sl.Code.gen(fch, senv, k, n_loc), Sl.Code.gen(fcm, senv, k, n_loc), gh => gm => Nt.Ins.if{Nt.Test.lab{j}, ex, Sl.Exp.any(), gh, Nt.Ins.if{Nt.Test.is_lab{}, ex, Sl.Exp.any(), gm, Sl.Ins.stuck()}})) : TopLe(Cd.Ins.code(_, n_loc, r), M);
         ins.if.any(Nt.Test.lab{j}, ex, gen.c(Sl.Code.gen(fch, senv, k, n_loc)),
           Nt.Ins.if{Nt.Test.is_lab{}, ex, Sl.Exp.any(), gen.c(Sl.Code.gen(fcm, senv, k, n_loc)), Sl.Ins.stuck()}, n_loc, r, M, hxe, hh,
           ins.if.any(Nt.Test.is_lab{}, ex, gen.c(Sl.Code.gen(fcm, senv, k, n_loc)), Sl.Ins.stuck(), n_loc, r, M, hxe, hm, ins.stuck.le(n_loc, r, M, hr)))))

def mat.own(x: Fl.Atom, ka: By.Know, +j: List<&2, Word(8n)>, +h: Cd0.Code, +m: Cd0.Code, +o: Fa.Place, +fenv: Fa.Env(), +kenv: List<&2, By.Know>, +n_fl: Nat, +bs: List<&2, Fl.Block>, +u: Nat, +kk: Nat, +late: Bool,
  +senv: Sl.Env, +k: Nt.Exp, +n_loc: Nat, +M: Nat,
  hxa: MatchAt(x, ka),
  hsenv: EnvS(senv),
  hM0: Le(Nat.add(Nat.mul(16n, Nat.add(n_loc, 6n)), By.Mat.cost(ka, 5n, 5n, late, By.Code.cost(h, 5n, 5n, kenv, kk, late), By.Code.cost(m, 5n, 5n, kenv, kk, late))), M),
  ih_h: Le(Nat.add(Nat.mul(16n, Nat.add(n_loc, 6n)), By.Code.cost(h, 5n, 5n, kenv, kk, late)), M) -> CodeGenLe(Flat.c(Fa.Code.flat(h, o, fenv, n_fl, bs, u)), senv, k, n_loc, M),
  ih_m: @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> Le(Nat.add(Nat.mul(16n, Nat.add(n_loc, 6n)), By.Code.cost(m, 5n, 5n, kenv, kk, late)), M) -> CodeGenLe(Flat.c(Fa.Code.flat(m, o, fenv, n_fl, bs2, u2)), senv, k, n_loc, M)) ->
  CodeGenLe(Flat.c(Fa.Flat.mat(x, j, bs, u, z => Fa.Code.flat(h, o, fenv, n_fl, bs, u), z => Fa.Code.flat(m, o, fenv, n_fl, bs, u),
    z => Fa.Flat.or(Fa.Code.flat(h, o, fenv, n_fl, bs, u), bs2 => u2 => Fa.Code.flat(m, o, fenv, n_fl, bs2, u2), ch => cm => Fl.Code.mat{x, j, ch, cm}))), senv, k, n_loc, M):
  match x ka hxa hM0:
    case Fl.Atom.imm{Fl.Val.lab{+j2}} By.Know.lab{} _ +hM1:
      +ch = By.Code.cost(h, 5n, 5n, kenv, kk, late)
      +cm = By.Code.cost(m, 5n, 5n, kenv, kk, late)
      +hMh : Le(Nat.add(Nat.mul(16n, Nat.add(n_loc, 6n)), ch), M) =
        K.le.trans(Nat.add(Nat.mul(16n, Nat.add(n_loc, 6n)), ch), Nat.add(Nat.mul(16n, Nat.add(n_loc, 6n)), Nat.max(ch, cm)), M,
          K.le.mono(Nat.mul(16n, Nat.add(n_loc, 6n)), ch, Nat.max(ch, cm), le.max.l(ch, cm)), hM1)
      +hMm : Le(Nat.add(Nat.mul(16n, Nat.add(n_loc, 6n)), cm), M) =
        K.le.trans(Nat.add(Nat.mul(16n, Nat.add(n_loc, 6n)), cm), Nat.add(Nat.mul(16n, Nat.add(n_loc, 6n)), Nat.max(ch, cm)), M,
          K.le.mono(Nat.mul(16n, Nat.add(n_loc, 6n)), cm, Nat.max(ch, cm), le.max.r(ch, cm)), hM1)
      flat.if.own(Sd.Name.is_eq(j2, j), z => Fa.Code.flat(h, o, fenv, n_fl, bs, u), z => Fa.Code.flat(m, o, fenv, n_fl, bs, u), senv, k, n_loc, M,
        ih_h(hMh), ih_m(bs, u, hMm))
    case Fl.Atom.imm{Fl.Val.nil{}} By.Know.nil{} _ _:
      +r => hr => ins.stuck.le(n_loc, r, M, hr)
    case Fl.Atom.imm{Fl.Val.lab{+j2}} By.Know.imm{} _ +hM1:
      +ch = By.Code.cost(h, 5n, 5n, kenv, kk, late)
      +cm = By.Code.cost(m, 5n, 5n, kenv, kk, late)
      +hMh : Le(Nat.add(Nat.mul(16n, Nat.add(n_loc, 6n)), ch), M) =
        Li.lin([n_loc, By.Late(late, 5n, 5n), ch, cm, M],
          [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{6n}}}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}}}, Li.Ex.v{4n}}],
          Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{6n}}}, Li.Ex.v{2n}}, Li.Ex.v{4n}, {==}, (hM1, {==}))
      +hMm : Le(Nat.add(Nat.mul(16n, Nat.add(n_loc, 6n)), cm), M) =
        Li.lin([n_loc, By.Late(late, 5n, 5n), ch, cm, M],
          [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{6n}}}, Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}}}, Li.Ex.v{4n}}],
          Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{6n}}}, Li.Ex.v{3n}}, Li.Ex.v{4n}, {==}, (hM1, {==}))
      flat.if.own(Sd.Name.is_eq(j2, j), z => Fa.Code.flat(h, o, fenv, n_fl, bs, u), z => Fa.Code.flat(m, o, fenv, n_fl, bs, u), senv, k, n_loc, M,
        ih_h(hMh), ih_m(bs, u, hMm))
    case Fl.Atom.imm{Fl.Val.rfl{}} By.Know.imm{} _ _:
      +r => hr => ins.stuck.le(n_loc, r, M, hr)
    case Fl.Atom.imm{Fl.Val.opq{}} By.Know.imm{} _ _:
      +r => hr => ins.stuck.le(n_loc, r, M, hr)
    case Fl.Atom.imm{Fl.Val.nil{}} By.Know.imm{} _ _:
      +r => hr => ins.stuck.le(n_loc, r, M, hr)
    case Fl.Atom.imm{Fl.Val.tup{_, _, _}} By.Know.imm{} _ _:
      +r => hr => ins.stuck.le(n_loc, r, M, hr)
    case Fl.Atom.imm{Fl.Val.ctor{_, _}} By.Know.imm{} _ _:
      +r => hr => ins.stuck.le(n_loc, r, M, hr)
    case Fl.Atom.imm{Fl.Val.odd{_}} By.Know.imm{} _ _:
      +r => hr => ins.stuck.le(n_loc, r, M, hr)
    case Fl.Atom.imm{Fl.Val.nat{_}} By.Know.imm{} _ _:
      +r => hr => ins.stuck.le(n_loc, r, M, hr)
    case Fl.Atom.imm{Fl.Val.u32{_}} By.Know.imm{} _ _:
      +r => hr => ins.stuck.le(n_loc, r, M, hr)
    case Fl.Atom.imm{Fl.Val.word{_, _}} By.Know.imm{} _ _:
      +r => hr => ins.stuck.le(n_loc, r, M, hr)
    case Fl.Atom.imm{Fl.Val.fun{_, _}} By.Know.imm{} _ _:
      +r => hr => ins.stuck.le(n_loc, r, M, hr)
    case Fl.Atom.imm{Fl.Val.exp{_, _}} By.Know.imm{} _ _:
      +r => hr => ins.stuck.le(n_loc, r, M, hr)
    case Fl.Atom.imm{Fl.Val.con{_, _}} By.Know.imm{} _ _:
      +r => hr => ins.stuck.le(n_loc, r, M, hr)
    case Fl.Atom.loc{+idx} By.Know.at{+w} _ hM1:
      mat.own.loc(idx, w, j, h, m, o, fenv, kenv, n_fl, bs, u, kk, late, senv, k, n_loc, M, hsenv, hM1, ih_h, ih_m)
    case Fl.Atom.loc{+idx} By.Know.list{_, _} _ hM1:
      mat.own.loc(idx, 6n, j, h, m, o, fenv, kenv, n_fl, bs, u, kk, late, senv, k, n_loc, M, hsenv, hM1, ih_h, ih_m)
    case Fl.Atom.imm{+v} By.Know.at{_} h0 _:
      Empty.absurd(CodeGenLe(Flat.c(Fa.Flat.mat(Fl.Atom.imm{v}, j, bs, u, z => Fa.Code.flat(h, o, fenv, n_fl, bs, u), z => Fa.Code.flat(m, o, fenv, n_fl, bs, u),
        z => Fa.Flat.or(Fa.Code.flat(h, o, fenv, n_fl, bs, u), bs2 => u2 => Fa.Code.flat(m, o, fenv, n_fl, bs2, u2), ch => cm => Fl.Code.mat{Fl.Atom.imm{v}, j, ch, cm}))), senv, k, n_loc, M), h0)
    case Fl.Atom.imm{+v} By.Know.list{_, _} h0 _:
      Empty.absurd(CodeGenLe(Flat.c(Fa.Flat.mat(Fl.Atom.imm{v}, j, bs, u, z => Fa.Code.flat(h, o, fenv, n_fl, bs, u), z => Fa.Code.flat(m, o, fenv, n_fl, bs, u),
        z => Fa.Flat.or(Fa.Code.flat(h, o, fenv, n_fl, bs, u), bs2 => u2 => Fa.Code.flat(m, o, fenv, n_fl, bs2, u2), ch => cm => Fl.Code.mat{Fl.Atom.imm{v}, j, ch, cm}))), senv, k, n_loc, M), h0)
    case Fl.Atom.imm{+v} By.Know.lab{} h0 _:
      Empty.absurd(CodeGenLe(Flat.c(Fa.Flat.mat(Fl.Atom.imm{v}, j, bs, u, z => Fa.Code.flat(h, o, fenv, n_fl, bs, u), z => Fa.Code.flat(m, o, fenv, n_fl, bs, u),
        z => Fa.Flat.or(Fa.Code.flat(h, o, fenv, n_fl, bs, u), bs2 => u2 => Fa.Code.flat(m, o, fenv, n_fl, bs2, u2), ch => cm => Fl.Code.mat{Fl.Atom.imm{v}, j, ch, cm}))), senv, k, n_loc, M), h0)
    case Fl.Atom.imm{+v} By.Know.nil{} h0 _:
      Empty.absurd(CodeGenLe(Flat.c(Fa.Flat.mat(Fl.Atom.imm{v}, j, bs, u, z => Fa.Code.flat(h, o, fenv, n_fl, bs, u), z => Fa.Code.flat(m, o, fenv, n_fl, bs, u),
        z => Fa.Flat.or(Fa.Code.flat(h, o, fenv, n_fl, bs, u), bs2 => u2 => Fa.Code.flat(m, o, fenv, n_fl, bs2, u2), ch => cm => Fl.Code.mat{Fl.Atom.imm{v}, j, ch, cm}))), senv, k, n_loc, M), h0)
    case Fl.Atom.loc{+idx} By.Know.lab{} h0 _:
      Empty.absurd(CodeGenLe(Flat.c(Fa.Flat.mat(Fl.Atom.loc{idx}, j, bs, u, z => Fa.Code.flat(h, o, fenv, n_fl, bs, u), z => Fa.Code.flat(m, o, fenv, n_fl, bs, u),
        z => Fa.Flat.or(Fa.Code.flat(h, o, fenv, n_fl, bs, u), bs2 => u2 => Fa.Code.flat(m, o, fenv, n_fl, bs2, u2), ch => cm => Fl.Code.mat{Fl.Atom.loc{idx}, j, ch, cm}))), senv, k, n_loc, M), h0)
    case Fl.Atom.loc{+idx} By.Know.nil{} h0 _:
      Empty.absurd(CodeGenLe(Flat.c(Fa.Flat.mat(Fl.Atom.loc{idx}, j, bs, u, z => Fa.Code.flat(h, o, fenv, n_fl, bs, u), z => Fa.Code.flat(m, o, fenv, n_fl, bs, u),
        z => Fa.Flat.or(Fa.Code.flat(h, o, fenv, n_fl, bs, u), bs2 => u2 => Fa.Code.flat(m, o, fenv, n_fl, bs2, u2), ch => cm => Fl.Code.mat{Fl.Atom.loc{idx}, j, ch, cm}))), senv, k, n_loc, M), h0)
    case Fl.Atom.loc{+idx} By.Know.imm{} h0 _:
      Empty.absurd(CodeGenLe(Flat.c(Fa.Flat.mat(Fl.Atom.loc{idx}, j, bs, u, z => Fa.Code.flat(h, o, fenv, n_fl, bs, u), z => Fa.Code.flat(m, o, fenv, n_fl, bs, u),
        z => Fa.Flat.or(Fa.Code.flat(h, o, fenv, n_fl, bs, u), bs2 => u2 => Fa.Code.flat(m, o, fenv, n_fl, bs2, u2), ch => cm => Fl.Code.mat{Fl.Atom.loc{idx}, j, ch, cm}))), senv, k, n_loc, M), h0)

def more.own.both(+a0: Fl.Atom, +w: Nat, +h: Cd0.Code, +m: Cd0.Code, +o: Fa.Place, +fenv: Fa.Env(), +kenv: List<&2, By.Know>, +n_fl: Nat, +bs: List<&2, Fl.Block>, +u: Nat, +kk: Nat, +late: Bool,
  +senv: Sl.Env, +k: Nt.Exp, +n_loc: Nat, +M: Nat,
  hsenv: EnvS(senv),
  +hM1: Le(Nat.add(Nat.mul(16n, Nat.add(n_loc, 6n)), Nat.add(13n, Nat.add(w, Nat.add(By.Code.cost(h, 5n, 5n, kenv, kk, late), By.Code.cost(m, 5n, 5n, kenv, kk, late))))), M),
  ih_h: Le(Nat.add(Nat.mul(16n, Nat.add(n_loc, 6n)), By.Code.cost(h, 5n, 5n, kenv, kk, late)), M) -> CodeGenLe(Flat.c(Fa.Code.flat(h, o, fenv, n_fl, bs, u)), senv, k, n_loc, M),
  ih_m: @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> Le(Nat.add(Nat.mul(16n, Nat.add(n_loc, 6n)), By.Code.cost(m, 5n, 5n, kenv, kk, late)), M) -> CodeGenLe(Flat.c(Fa.Code.flat(m, o, fenv, n_fl, bs2, u2)), senv, k, n_loc, M)) ->
  CodeGenLe(Flat.c(Fa.Flat.or(Fa.Code.flat(h, o, fenv, n_fl, bs, u), bs2 => u2 => Fa.Code.flat(m, o, fenv, n_fl, bs2, u2), ch => cm => Fl.Code.more{a0, ch, cm})), senv, k, n_loc, M):
  +ch = By.Code.cost(h, 5n, 5n, kenv, kk, late)
  +cm = By.Code.cost(m, 5n, 5n, kenv, kk, late)
  +hMh : Le(Nat.add(Nat.mul(16n, Nat.add(n_loc, 6n)), ch), M) =
    Li.lin([n_loc, w, ch, cm, M],
      [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{6n}}}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}}, Li.Ex.v{4n}}],
      Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{6n}}}, Li.Ex.v{2n}}, Li.Ex.v{4n}, {==}, (hM1, {==}))
  +hMm : Le(Nat.add(Nat.mul(16n, Nat.add(n_loc, 6n)), cm), M) =
    Li.lin([n_loc, w, ch, cm, M],
      [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{6n}}}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}}, Li.Ex.v{4n}}],
      Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{6n}}}, Li.Ex.v{3n}}, Li.Ex.v{4n}, {==}, (hM1, {==}))
  hh0 : CodeGenLe(Flat.c(Fa.Code.flat(h, o, fenv, n_fl, bs, u)), senv, k, n_loc, M) = ih_h(hMh)
  +ex = Sl.Atom.exp(senv, a0)
  +hex : Le(Exp.s(ex), 1n) = atom.exp.s1(senv, a0, hsenv)
  +hxe : Le(Nat.mul(16n, Nat.add(n_loc, Exp.s(ex))), M) =
    Li.lin([n_loc, Exp.s(ex), ch, M], [Li.Hy{16n, Li.Ex.v{1n}, Li.Ex.k{1n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{6n}}}, Li.Ex.v{2n}}, Li.Ex.v{3n}}],
      Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.v{3n}, {==}, (hex, (hMh, {==})))
  flat.or.own(Fa.Code.flat(h, o, fenv, n_fl, bs, u), bs2 => u2 => Fa.Code.flat(m, o, fenv, n_fl, bs2, u2),
    fch => fcm => Fl.Code.more{a0, fch, fcm}, senv, k, n_loc, M,
    +fch => +bs2 => +u2 => eh =>
      +fcm = Flat.c(Fa.Code.flat(m, o, fenv, n_fl, bs2, u2))
      hh : CodeGenLe(fch, senv, k, n_loc, M) = (%eh : CodeGenLe(Flat.c(_), senv, k, n_loc, M); hh0)
      hm : CodeGenLe(fcm, senv, k, n_loc, M) = ih_m(bs2, u2, hMm)
      +r => hr =>
        (%Equal.sym(Nt.Ins, gen.c(Sl.Code.gen(Fl.Code.more{a0, fch, fcm}, senv, k, n_loc)),
          Nt.Ins.if{Nt.Test.nil{}, ex, Sl.Exp.any(), gen.c(Sl.Code.gen(fcm, senv, k, n_loc)), gen.c(Sl.Code.gen(fch, senv, k, n_loc))},
          gen.or.c(Sl.Code.gen(fch, senv, k, n_loc), Sl.Code.gen(fcm, senv, k, n_loc), gh => gm => Nt.Ins.if{Nt.Test.nil{}, ex, Sl.Exp.any(), gm, gh})) : TopLe(Cd.Ins.code(_, n_loc, r), M);
         ins.if.any(Nt.Test.nil{}, ex, gen.c(Sl.Code.gen(fcm, senv, k, n_loc)), gen.c(Sl.Code.gen(fch, senv, k, n_loc)), n_loc, r, M, hxe, hm, hh(r, hr))))

def more.own(s: Fa.Sym, ka: By.Know, +h: Cd0.Code, +m: Cd0.Code, +o: Fa.Place, +fenv: Fa.Env(), +kenv: List<&2, By.Know>, +n_fl: Nat, +bs: List<&2, Fl.Block>, +u: Nat, +kk: Nat, +late: Bool,
  +senv: Sl.Env, +k: Nt.Exp, +n_loc: Nat, +M: Nat,
  hsk: MatchSym(s, ka), hsenv: EnvS(senv),
  hM0: Le(Nat.add(Nat.mul(16n, Nat.add(n_loc, 6n)), By.More.cost(ka, 5n, By.Code.cost(h, 5n, 5n, kenv, kk, late), By.Code.cost(m, 5n, 5n, kenv, kk, late))), M),
  ih_h: Le(Nat.add(Nat.mul(16n, Nat.add(n_loc, 6n)), By.Code.cost(h, 5n, 5n, kenv, kk, late)), M) -> CodeGenLe(Flat.c(Fa.Code.flat(h, o, fenv, n_fl, bs, u)), senv, k, n_loc, M),
  ih_m: @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> Le(Nat.add(Nat.mul(16n, Nat.add(n_loc, 6n)), By.Code.cost(m, 5n, 5n, kenv, kk, late)), M) -> CodeGenLe(Flat.c(Fa.Code.flat(m, o, fenv, n_fl, bs2, u2)), senv, k, n_loc, M)) ->
  CodeGenLe(Flat.c(Fa.Flat.more(s, z => Fa.Code.flat(h, o, fenv, n_fl, bs, u), z => Fa.Code.flat(m, o, fenv, n_fl, bs, u),
    z => Fa.Flat.or(Fa.Code.flat(h, o, fenv, n_fl, bs, u), bs2 => u2 => Fa.Code.flat(m, o, fenv, n_fl, bs2, u2), ch => cm => Fl.Code.more{Fa.Sym.at(s), ch, cm}))), senv, k, n_loc, M):
  match s ka hsk hM0:
    case Fa.Sym.list{_, _, _} By.Know.list{_, _} _ hM1:
      ih_h(hM1)
    case Fa.Sym.atom{Fl.Atom.imm{Fl.Val.nil{}}} By.Know.nil{} _ hM1:
      ih_m(bs, u, hM1)
    case Fa.Sym.atom{Fl.Atom.imm{Fl.Val.nil{}}} By.Know.imm{} _ hM1:
      +ch = By.Code.cost(h, 5n, 5n, kenv, kk, late)
      +cm = By.Code.cost(m, 5n, 5n, kenv, kk, late)
      ih_m(bs, u,
        Li.lin([n_loc, ch, cm, M],
          [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{6n}}}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}}, Li.Ex.v{3n}}],
          Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{6n}}}, Li.Ex.v{2n}}, Li.Ex.v{3n}, {==}, (hM1, {==})))
    case Fa.Sym.atom{Fl.Atom.loc{+idx}} By.Know.at{+w} _ hM1:
      more.own.both(Fl.Atom.loc{idx}, w, h, m, o, fenv, kenv, n_fl, bs, u, kk, late, senv, k, n_loc, M, hsenv, hM1, ih_h, ih_m)
    case Fa.Sym.atom{Fl.Atom.imm{Fl.Val.lab{+j}}} By.Know.lab{} _ hM1:
      more.own.both(Fl.Atom.imm{Fl.Val.lab{j}}, 8n, h, m, o, fenv, kenv, n_fl, bs, u, kk, late, senv, k, n_loc, M, hsenv, hM1, ih_h, ih_m)
    case Fa.Sym.atom{Fl.Atom.imm{Fl.Val.lab{+j}}} By.Know.imm{} _ hM1:
      more.own.both(Fl.Atom.imm{Fl.Val.lab{j}}, 8n, h, m, o, fenv, kenv, n_fl, bs, u, kk, late, senv, k, n_loc, M, hsenv, hM1, ih_h, ih_m)
    case Fa.Sym.atom{Fl.Atom.imm{Fl.Val.rfl{}}} By.Know.imm{} _ hM1:
      more.own.both(Fl.Atom.imm{Fl.Val.rfl{}}, 8n, h, m, o, fenv, kenv, n_fl, bs, u, kk, late, senv, k, n_loc, M, hsenv, hM1, ih_h, ih_m)
    case Fa.Sym.atom{Fl.Atom.imm{Fl.Val.opq{}}} By.Know.imm{} _ hM1:
      more.own.both(Fl.Atom.imm{Fl.Val.opq{}}, 8n, h, m, o, fenv, kenv, n_fl, bs, u, kk, late, senv, k, n_loc, M, hsenv, hM1, ih_h, ih_m)
    case Fa.Sym.atom{Fl.Atom.imm{Fl.Val.tup{+q, +va, +vb}}} By.Know.imm{} _ hM1:
      more.own.both(Fl.Atom.imm{Fl.Val.tup{q, va, vb}}, 8n, h, m, o, fenv, kenv, n_fl, bs, u, kk, late, senv, k, n_loc, M, hsenv, hM1, ih_h, ih_m)
    case Fa.Sym.atom{Fl.Atom.imm{Fl.Val.ctor{+j, +vs}}} By.Know.imm{} _ hM1:
      more.own.both(Fl.Atom.imm{Fl.Val.ctor{j, vs}}, 8n, h, m, o, fenv, kenv, n_fl, bs, u, kk, late, senv, k, n_loc, M, hsenv, hM1, ih_h, ih_m)
    case Fa.Sym.atom{Fl.Atom.imm{Fl.Val.odd{+j}}} By.Know.imm{} _ hM1:
      more.own.both(Fl.Atom.imm{Fl.Val.odd{j}}, 8n, h, m, o, fenv, kenv, n_fl, bs, u, kk, late, senv, k, n_loc, M, hsenv, hM1, ih_h, ih_m)
    case Fa.Sym.atom{Fl.Atom.imm{Fl.Val.nat{+v}}} By.Know.imm{} _ hM1:
      more.own.both(Fl.Atom.imm{Fl.Val.nat{v}}, 8n, h, m, o, fenv, kenv, n_fl, bs, u, kk, late, senv, k, n_loc, M, hsenv, hM1, ih_h, ih_m)
    case Fa.Sym.atom{Fl.Atom.imm{Fl.Val.u32{+v}}} By.Know.imm{} _ hM1:
      more.own.both(Fl.Atom.imm{Fl.Val.u32{v}}, 8n, h, m, o, fenv, kenv, n_fl, bs, u, kk, late, senv, k, n_loc, M, hsenv, hM1, ih_h, ih_m)
    case Fa.Sym.atom{Fl.Atom.imm{Fl.Val.word{+n, +v}}} By.Know.imm{} _ hM1:
      more.own.both(Fl.Atom.imm{Fl.Val.word{n, v}}, 8n, h, m, o, fenv, kenv, n_fl, bs, u, kk, late, senv, k, n_loc, M, hsenv, hM1, ih_h, ih_m)
    case Fa.Sym.atom{Fl.Atom.imm{Fl.Val.fun{+fn, +vs}}} By.Know.imm{} _ hM1:
      more.own.both(Fl.Atom.imm{Fl.Val.fun{fn, vs}}, 8n, h, m, o, fenv, kenv, n_fl, bs, u, kk, late, senv, k, n_loc, M, hsenv, hM1, ih_h, ih_m)
    case Fa.Sym.atom{Fl.Atom.imm{Fl.Val.exp{+fn, +vs}}} By.Know.imm{} _ hM1:
      more.own.both(Fl.Atom.imm{Fl.Val.exp{fn, vs}}, 8n, h, m, o, fenv, kenv, n_fl, bs, u, kk, late, senv, k, n_loc, M, hsenv, hM1, ih_h, ih_m)
    case Fa.Sym.atom{Fl.Atom.imm{Fl.Val.con{+va, +vb}}} By.Know.imm{} _ hM1:
      more.own.both(Fl.Atom.imm{Fl.Val.con{va, vb}}, 8n, h, m, o, fenv, kenv, n_fl, bs, u, kk, late, senv, k, n_loc, M, hsenv, hM1, ih_h, ih_m)
    case Fa.Sym.list{+i, +sx, +sy} By.Know.at{_} h0 _:
      Empty.absurd(CodeGenLe(Flat.c(Fa.Flat.more(Fa.Sym.list{i, sx, sy}, z => Fa.Code.flat(h, o, fenv, n_fl, bs, u), z => Fa.Code.flat(m, o, fenv, n_fl, bs, u),
        z => Fa.Flat.or(Fa.Code.flat(h, o, fenv, n_fl, bs, u), bs2 => u2 => Fa.Code.flat(m, o, fenv, n_fl, bs2, u2), ch => cm => Fl.Code.more{Fa.Sym.at(Fa.Sym.list{i, sx, sy}), ch, cm}))), senv, k, n_loc, M), h0)
    case Fa.Sym.list{+i, +sx, +sy} By.Know.lab{} h0 _:
      Empty.absurd(CodeGenLe(Flat.c(Fa.Flat.more(Fa.Sym.list{i, sx, sy}, z => Fa.Code.flat(h, o, fenv, n_fl, bs, u), z => Fa.Code.flat(m, o, fenv, n_fl, bs, u),
        z => Fa.Flat.or(Fa.Code.flat(h, o, fenv, n_fl, bs, u), bs2 => u2 => Fa.Code.flat(m, o, fenv, n_fl, bs2, u2), ch => cm => Fl.Code.more{Fa.Sym.at(Fa.Sym.list{i, sx, sy}), ch, cm}))), senv, k, n_loc, M), h0)
    case Fa.Sym.list{+i, +sx, +sy} By.Know.nil{} h0 _:
      Empty.absurd(CodeGenLe(Flat.c(Fa.Flat.more(Fa.Sym.list{i, sx, sy}, z => Fa.Code.flat(h, o, fenv, n_fl, bs, u), z => Fa.Code.flat(m, o, fenv, n_fl, bs, u),
        z => Fa.Flat.or(Fa.Code.flat(h, o, fenv, n_fl, bs, u), bs2 => u2 => Fa.Code.flat(m, o, fenv, n_fl, bs2, u2), ch => cm => Fl.Code.more{Fa.Sym.at(Fa.Sym.list{i, sx, sy}), ch, cm}))), senv, k, n_loc, M), h0)
    case Fa.Sym.list{+i, +sx, +sy} By.Know.imm{} h0 _:
      Empty.absurd(CodeGenLe(Flat.c(Fa.Flat.more(Fa.Sym.list{i, sx, sy}, z => Fa.Code.flat(h, o, fenv, n_fl, bs, u), z => Fa.Code.flat(m, o, fenv, n_fl, bs, u),
        z => Fa.Flat.or(Fa.Code.flat(h, o, fenv, n_fl, bs, u), bs2 => u2 => Fa.Code.flat(m, o, fenv, n_fl, bs2, u2), ch => cm => Fl.Code.more{Fa.Sym.at(Fa.Sym.list{i, sx, sy}), ch, cm}))), senv, k, n_loc, M), h0)
    case Fa.Sym.atom{Fl.Atom.loc{+idx}} By.Know.list{_, _} h0 _:
      Empty.absurd(CodeGenLe(Flat.c(Fa.Flat.more(Fa.Sym.atom{Fl.Atom.loc{idx}}, z => Fa.Code.flat(h, o, fenv, n_fl, bs, u), z => Fa.Code.flat(m, o, fenv, n_fl, bs, u),
        z => Fa.Flat.or(Fa.Code.flat(h, o, fenv, n_fl, bs, u), bs2 => u2 => Fa.Code.flat(m, o, fenv, n_fl, bs2, u2), ch => cm => Fl.Code.more{Fl.Atom.loc{idx}, ch, cm}))), senv, k, n_loc, M), h0)
    case Fa.Sym.atom{Fl.Atom.loc{+idx}} By.Know.lab{} h0 _:
      Empty.absurd(CodeGenLe(Flat.c(Fa.Flat.more(Fa.Sym.atom{Fl.Atom.loc{idx}}, z => Fa.Code.flat(h, o, fenv, n_fl, bs, u), z => Fa.Code.flat(m, o, fenv, n_fl, bs, u),
        z => Fa.Flat.or(Fa.Code.flat(h, o, fenv, n_fl, bs, u), bs2 => u2 => Fa.Code.flat(m, o, fenv, n_fl, bs2, u2), ch => cm => Fl.Code.more{Fl.Atom.loc{idx}, ch, cm}))), senv, k, n_loc, M), h0)
    case Fa.Sym.atom{Fl.Atom.loc{+idx}} By.Know.nil{} h0 _:
      Empty.absurd(CodeGenLe(Flat.c(Fa.Flat.more(Fa.Sym.atom{Fl.Atom.loc{idx}}, z => Fa.Code.flat(h, o, fenv, n_fl, bs, u), z => Fa.Code.flat(m, o, fenv, n_fl, bs, u),
        z => Fa.Flat.or(Fa.Code.flat(h, o, fenv, n_fl, bs, u), bs2 => u2 => Fa.Code.flat(m, o, fenv, n_fl, bs2, u2), ch => cm => Fl.Code.more{Fl.Atom.loc{idx}, ch, cm}))), senv, k, n_loc, M), h0)
    case Fa.Sym.atom{Fl.Atom.loc{+idx}} By.Know.imm{} h0 _:
      Empty.absurd(CodeGenLe(Flat.c(Fa.Flat.more(Fa.Sym.atom{Fl.Atom.loc{idx}}, z => Fa.Code.flat(h, o, fenv, n_fl, bs, u), z => Fa.Code.flat(m, o, fenv, n_fl, bs, u),
        z => Fa.Flat.or(Fa.Code.flat(h, o, fenv, n_fl, bs, u), bs2 => u2 => Fa.Code.flat(m, o, fenv, n_fl, bs2, u2), ch => cm => Fl.Code.more{Fl.Atom.loc{idx}, ch, cm}))), senv, k, n_loc, M), h0)
    case Fa.Sym.atom{Fl.Atom.imm{+v}} By.Know.at{_} h0 _:
      Empty.absurd(CodeGenLe(Flat.c(Fa.Flat.more(Fa.Sym.atom{Fl.Atom.imm{v}}, z => Fa.Code.flat(h, o, fenv, n_fl, bs, u), z => Fa.Code.flat(m, o, fenv, n_fl, bs, u),
        z => Fa.Flat.or(Fa.Code.flat(h, o, fenv, n_fl, bs, u), bs2 => u2 => Fa.Code.flat(m, o, fenv, n_fl, bs2, u2), ch => cm => Fl.Code.more{Fl.Atom.imm{v}, ch, cm}))), senv, k, n_loc, M), h0)
    case Fa.Sym.atom{Fl.Atom.imm{+v}} By.Know.list{_, _} h0 _:
      Empty.absurd(CodeGenLe(Flat.c(Fa.Flat.more(Fa.Sym.atom{Fl.Atom.imm{v}}, z => Fa.Code.flat(h, o, fenv, n_fl, bs, u), z => Fa.Code.flat(m, o, fenv, n_fl, bs, u),
        z => Fa.Flat.or(Fa.Code.flat(h, o, fenv, n_fl, bs, u), bs2 => u2 => Fa.Code.flat(m, o, fenv, n_fl, bs2, u2), ch => cm => Fl.Code.more{Fl.Atom.imm{v}, ch, cm}))), senv, k, n_loc, M), h0)
    case Fa.Sym.atom{Fl.Atom.imm{+v}} By.Know.lab{} h0 _:
      Empty.absurd(CodeGenLe(Flat.c(Fa.Flat.more(Fa.Sym.atom{Fl.Atom.imm{v}}, z => Fa.Code.flat(h, o, fenv, n_fl, bs, u), z => Fa.Code.flat(m, o, fenv, n_fl, bs, u),
        z => Fa.Flat.or(Fa.Code.flat(h, o, fenv, n_fl, bs, u), bs2 => u2 => Fa.Code.flat(m, o, fenv, n_fl, bs2, u2), ch => cm => Fl.Code.more{Fl.Atom.imm{v}, ch, cm}))), senv, k, n_loc, M), h0)
    case Fa.Sym.atom{Fl.Atom.imm{+v}} By.Know.nil{} h0 _:
      Empty.absurd(CodeGenLe(Flat.c(Fa.Flat.more(Fa.Sym.atom{Fl.Atom.imm{v}}, z => Fa.Code.flat(h, o, fenv, n_fl, bs, u), z => Fa.Code.flat(m, o, fenv, n_fl, bs, u),
        z => Fa.Flat.or(Fa.Code.flat(h, o, fenv, n_fl, bs, u), bs2 => u2 => Fa.Code.flat(m, o, fenv, n_fl, bs2, u2), ch => cm => Fl.Code.more{Fl.Atom.imm{v}, ch, cm}))), senv, k, n_loc, M), h0)

def case.own(x: Fl.Atom, +j: List<&2, Word(8n)>, +r0: Nat, +h: Cd0.Code, +m: Cd0.Code, +o: Fa.Place, +fenv: Fa.Env(), +kenv: List<&2, By.Know>, +n_fl: Nat, +bs: List<&2, Fl.Block>, +u: Nat, +kk: Nat,
  +senv: Sl.Env, +k: Nt.Exp, +n_loc: Nat, +M: Nat, +pa: Nat,
  +hsenv: EnvS(senv), +hnfl: {Env.n(senv) == n_fl : Nat},
  +hM0: Le(Nat.add(Nat.mul(16n, Nat.add(n_loc, 6n)), Nat.add(146n, Nat.add(Nat.mul(3n, pa), Nat.add(Nat.add(By.Fields.cost(Nt.Special.of(j), r0, 5n), By.Tree.cost(Sl.Tree.named(j))), Nat.add(By.Code.cost(h, 5n, 5n, By.Env.with(kenv, By.Loads.know(r0, 5n)), kk, False{}), By.Code.cost(m, 5n, 5n, kenv, kk, False{})))))), M),
  ih_h: @+senv2: Sl.Env -> @+n2: Nat -> EnvS(senv2) -> {Env.n(senv2) == Nat.add(r0, 1n+n_fl) : Nat} ->
    Le(Nat.add(Nat.mul(16n, Nat.add(n2, 6n)), By.Code.cost(h, 5n, 5n, By.Env.with(kenv, By.Loads.know(r0, 5n)), kk, False{})), M) ->
    CodeGenLe(Flat.c(Fa.Code.flat(h, o, Fa.Env.levels(r0, 1n+n_fl, fenv), Nat.add(r0, 1n+n_fl), bs, u)), senv2, k, n2, M),
  ih_m: @+bs2: List<&2, Fl.Block> -> @+u2: Nat ->
    Le(Nat.add(Nat.mul(16n, Nat.add(1n+n_loc, 6n)), By.Code.cost(m, 5n, 5n, kenv, kk, False{})), M) ->
    CodeGenLe(Flat.c(Fa.Code.flat(m, o, fenv, 1n+n_fl, bs2, u2)), Sl.Env.snoc(senv, Nt.Exp.loc{n_loc}), k, 1n+n_loc, M)) ->
  CodeGenLe(Flat.c(Fa.Flat.apart(x, bs, u, z => Fa.Flat.or(Fa.Code.flat(h, o, Fa.Env.levels(r0, 1n+n_fl, fenv), Nat.add(r0, 1n+n_fl), bs, u), bs2 => u2 => Fa.Code.flat(m, o, fenv, 1n+n_fl, bs2, u2),
    ch => cm => Fl.Code.norm{x, Fl.Code.arm{Fl.Atom.loc{n_fl}, j, r0, ch, Fl.Code.stuck{}, cm}}))), senv, k, n_loc, M):
  match x:
    case Fl.Atom.imm{_}:
      +r => hr => ins.stuck.le(n_loc, r, M, hr)
    case Fl.Atom.loc{+idx}:
      +n1 : Nat = 1n+n_loc
      +senv1 = Sl.Env.snoc(senv, Nt.Exp.loc{n_loc})
      +hsenv1 : EnvS(senv1) = env.snoc.s1(senv, Nt.Exp.loc{n_loc}, hsenv, {==})
      +hnfl1 : {Env.n(senv1) == 1n+n_fl : Nat} =
        Equal.trans(Nat, Env.n(senv1), 1n+Env.n(senv), 1n+n_fl, env.snoc.n(senv, Nt.Exp.loc{n_loc}), Equal.cong(Nat, Nat, y => 1n+y, Env.n(senv), n_fl, hnfl))
      +eat : {Sl.Atom.exp(senv1, Fl.Atom.loc{n_fl}) == Nt.Exp.loc{n_loc} : Nt.Exp} = env.snoc.at.top(senv, Nt.Exp.loc{n_loc}, n_fl, hnfl)
      +ex = Sl.Atom.exp(senv, Fl.Atom.loc{idx})
      +hex : Le(Exp.s(ex), 1n) = atom.exp.s1(senv, Fl.Atom.loc{idx}, hsenv)
      +ch = By.Code.cost(h, 5n, 5n, By.Env.with(kenv, By.Loads.know(r0, 5n)), kk, False{})
      +cm = By.Code.cost(m, 5n, 5n, kenv, kk, False{})
      +fc = By.Fields.cost(Nt.Special.of(j), r0, 5n)
      +tc = By.Tree.cost(Sl.Tree.named(j))
      +hMh : Le(Nat.add(Nat.mul(16n, Nat.add(n1, 6n)), Nat.add(Nat.add(130n, Nat.add(fc, tc)), ch)), M) =
        Li.lin([n_loc, pa, fc, tc, ch, cm, M],
          [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{6n}}}, Li.Ex.add{Li.Ex.k{146n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}}}}, Li.Ex.v{6n}}],
          Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.k{6n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.k{130n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}, Li.Ex.v{4n}}}, Li.Ex.v{6n}, {==}, (hM0, {==}))
      +hMm : Le(Nat.add(Nat.mul(16n, Nat.add(n1, 6n)), cm), M) =
        Li.lin([n_loc, pa, fc, tc, ch, cm, M],
          [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{6n}}}, Li.Ex.add{Li.Ex.k{146n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}}}}, Li.Ex.v{6n}}],
          Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.k{6n}}}, Li.Ex.v{5n}}, Li.Ex.v{6n}, {==}, (hM0, {==}))
      +hn2 : Le(Nat.mul(16n, 2n+n_loc), M) =
        Li.lin([n_loc, pa, fc, tc, ch, cm, M],
          [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{6n}}}, Li.Ex.add{Li.Ex.k{146n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}}}}, Li.Ex.v{6n}}],
          Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}}, Li.Ex.v{6n}, {==}, (hM0, {==}))
      +hn4 : Le(Nat.mul(16n, 3n+n1), M) =
        Li.lin([n_loc, pa, fc, tc, ch, cm, M],
          [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{6n}}}, Li.Ex.add{Li.Ex.k{146n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}}}}, Li.Ex.v{6n}}],
          Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}}, Li.Ex.v{6n}, {==}, (hM0, {==}))
      flat.or.own(Fa.Code.flat(h, o, Fa.Env.levels(r0, 1n+n_fl, fenv), Nat.add(r0, 1n+n_fl), bs, u),
        bs2 => u2 => Fa.Code.flat(m, o, fenv, 1n+n_fl, bs2, u2),
        fch => fcm => Fl.Code.norm{Fl.Atom.loc{idx}, Fl.Code.arm{Fl.Atom.loc{n_fl}, j, r0, fch, Fl.Code.stuck{}, fcm}},
        senv, k, n_loc, M,
        +fch => +bs2 => +u2 => eh =>
          +fcm = Flat.c(Fa.Code.flat(m, o, fenv, 1n+n_fl, bs2, u2))
          harm : @+r: Cd.Out -> TopLe(r, M) -> TopLe(Cd.Ins.code(gen.c(Sl.Arm.gen(Sl.Fields.of(Nt.Special.of(j)), Sl.Tree.of(j, r0), r0, j, Nt.Exp.loc{n_loc}, n1, senv1, env2 => n2 => Sl.Code.gen(fch, env2, k, n2))), n1, r), M) =
            arm.gen.own(Nt.Special.of(j), Sl.Tree.of(j, r0), r0, j, n_loc, senv1, k, n_fl, M, fch, ch, hsenv1, hnfl1,
              tree.cost.of(j, r0), tree.of.r(j, r0), hMh,
              +senv2 => +n2 => hsenv2 => hn2 => hM2 =>
                (%eh : CodeGenLe(Flat.c(_), senv2, k, n2, M);
                 ih_h(senv2, n2, hsenv2, hn2, hM2)))
          hm : CodeGenLe(fcm, senv1, k, n1, M) = ih_m(bs2, u2, hMm)
          +r => hr =>
            +arm_code : Fl.Code = Fl.Code.arm{Fl.Atom.loc{n_fl}, j, r0, fch, Fl.Code.stuck{}, fcm}
            +s_f = Sl.Fields.of(Nt.Special.of(j))
            +t_f = Sl.Tree.of(j, r0)
            +gh = Sl.Arm.gen(s_f, t_f, r0, j, Nt.Exp.loc{n_loc}, n1, senv1, env2 => n2 => Sl.Code.gen(fch, env2, k, n2))
            +go = Sl.Code.gen(Fl.Code.stuck{}, senv1, k, n1)
            +gm = Sl.Code.gen(fcm, senv1, k, n1)
            +only = Sl.Arm.is_exact(s_f, Fl.Code.stuck{}, fcm, Fl.Atom.loc{n_fl}, j, r0)
            (%Equal.sym(Nt.Ins, gen.c(Sl.Code.gen(Fl.Code.norm{Fl.Atom.loc{idx}, arm_code}, senv, k, n_loc)),
              Sl.Ins.norm(ex, gen.c(Sl.Code.gen(arm_code, senv1, k, n1))),
              gen.with.c(Sl.Code.gen(arm_code, senv1, k, n1), Fl.Norm.room(), d0 => Sl.Ins.norm(ex, d0))) : TopLe(Cd.Ins.code(_, n_loc, r), M);
             ins.fix.any(Nt.Test.is_ctor{}, ex, ex, Sl.Rt.norm(), [ex], gen.c(Sl.Code.gen(arm_code, senv1, k, n1)), n_loc, r, M, hex, hex, (hex, Unit{}), hn2,
               (%Equal.sym(Nt.Exp, Sl.Atom.exp(senv1, Fl.Atom.loc{n_fl}), Nt.Exp.loc{n_loc}, eat) :
                 TopLe(Cd.Ins.code(gen.c(Sl.Gen.or3(Sl.Arm.gen(s_f, t_f, r0, j, _, n1, senv1, env2 => n2 => Sl.Code.gen(fch, env2, k, n2)), go, gm,
                   ch0 => co0 => cm0 => Sl.Arm.ins(only, j, r0, Sl.Exp.seen(Sl.Tree.named(j), _), ch0, co0, cm0))), n1, r), M);
                %Equal.sym(Nt.Ins, gen.c(Sl.Gen.or3(gh, go, gm, ch0 => co0 => cm0 => Sl.Arm.ins(only, j, r0, Sl.Exp.seen(Sl.Tree.named(j), Nt.Exp.loc{n_loc}), ch0, co0, cm0))),
                  Sl.Arm.ins(only, j, r0, Sl.Exp.seen(Sl.Tree.named(j), Nt.Exp.loc{n_loc}), gen.c(gh), Sl.Ins.stuck(), gen.c(gm)),
                  gen.or3.c(gh, go, gm, ch0 => co0 => cm0 => Sl.Arm.ins(only, j, r0, Sl.Exp.seen(Sl.Tree.named(j), Nt.Exp.loc{n_loc}), ch0, co0, cm0))) : TopLe(Cd.Ins.code(_, n1, r), M);
                arm.ins.le(only, j, r0, Sl.Exp.seen(Sl.Tree.named(j), Nt.Exp.loc{n_loc}), gen.c(gh), Sl.Ins.stuck(), gen.c(gm), n1, r, M,
                  exp.seen.s3(Sl.Tree.named(j), n_loc), hn4, harm, +r2 => hr2 => ins.stuck.le(n1, r2, M, hr2), hm(r, hr))))))

# CLAIM 1: For any slim Cd0.Code, its own flattened block obeys 16 * Top <= M whenever
# 16 * (n_loc + 6) + By.Code.cost(c, 5n, 5n, kenv, kk, late) <= M.
def code.flat.own(c: Cd0.Code, +o: Fa.Place, +fenv: Fa.Env(), +kenv: List<&2, By.Know>, +n_fl: Nat, +bs: List<&2, Fl.Block>, +u: Nat, +kk: Nat, +late: Bool,
  +senv: Sl.Env, +k: Nt.Exp, +n_loc: Nat, +M: Nat,
  hslim: By.Slim(c), +henv: MatchEnv(fenv, kenv), +hsenv: EnvS(senv), +hnfl: {Env.n(senv) == n_fl : Nat}, +hk: Le(Exp.s(k), 1n),
  hM: Le(Nat.add(Nat.mul(16n, Nat.add(n_loc, 6n)), By.Code.cost(c, 5n, 5n, kenv, kk, late)), M)) ->
  CodeGenLe(Flat.c(Fa.Code.flat(c, o, fenv, n_fl, bs, u)), senv, k, n_loc, M):
  match c hslim hM:
    case Cd0.Code.stuck{} _ _:
      +r => hr => ins.stuck.le(n_loc, r, M, hr)
    case Cd0.Code.ret{+a} _ hM0:
      +r => hr =>
        ins.give.le(Sl.Atom.exp(senv, Fa.Atom.flat(fenv, a)), k, n_loc, r, M,
          atom.exp.s1(senv, Fa.Atom.flat(fenv, a), hsenv), hk,
          Li.lin([n_loc, By.Code.cost(Cd0.Code.ret{a}, 5n, 5n, kenv, kk, late), M],
            [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{6n}}}, Li.Ex.v{1n}}, Li.Ex.v{2n}}],
            Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}}, Li.Ex.v{2n}, {==}, (hM0, {==})), hr)
    case Cd0.Code.lit{+v} _ hM0:
      lit.code.own(v, n_fl, LitK.ret{}, senv, k, n_loc, 0n, M, hsenv, hk,
        +a => +m => +senv2 => +n2 => hsenv2 => hn2 => +r => hr =>
          ins.give.le(Sl.Atom.exp(senv2, a), k, n2, r, M, atom.exp.s1(senv2, a, hsenv2), hk,
            Li.lin([n2, M], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}}, Li.Ex.k{0n}}, Li.Ex.v{1n}}],
              Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}}, Li.Ex.v{1n}, {==}, (hn2, {==})), hr),
        Li.lin([n_loc, kk, By.Lit.cost(v, 5n, 5n), M],
          [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{6n}}}, Li.Ex.add{Li.Ex.k{31n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.v{2n}}}}, Li.Ex.v{3n}}],
          Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{0n}}}, Li.Ex.v{3n}, {==}, (hM0, {==})))
    case Cd0.Code.eval{+a} _ hM0:
      +r => hr =>
        ins.eval.le(Sl.Atom.exp(senv, Fa.Atom.flat(fenv, a)), k, n_loc, r, M,
          atom.exp.s1(senv, Fa.Atom.flat(fenv, a), hsenv), hk,
          Li.lin([n_loc, By.Code.cost(Cd0.Code.eval{a}, 5n, 5n, kenv, kk, late), M],
            [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{6n}}}, Li.Ex.v{1n}}, Li.Ex.v{2n}}],
            Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}}, Li.Ex.v{2n}, {==}, (hM0, {==})), hr)
    case Cd0.Code.app{+d, +f, +x} _ hM0:
      +r => hr =>
        ins.app.le(d, Sl.Atom.exp(senv, Fa.Atom.flat(fenv, f)), Sl.Atom.exp(senv, Fa.Atom.flat(fenv, x)), k, n_loc, r, M,
          atom.exp.s1(senv, Fa.Atom.flat(fenv, f), hsenv), atom.exp.s1(senv, Fa.Atom.flat(fenv, x), hsenv), hk,
          Li.lin([n_loc, By.Code.cost(Cd0.Code.app{d, f, x}, 5n, 5n, kenv, kk, late), M],
            [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{6n}}}, Li.Ex.v{1n}}, Li.Ex.v{2n}}],
            Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}}, Li.Ex.v{2n}, {==}, (hM0, {==})), hr)
    case Cd0.Code.apply{+t, +f, +p} _ hM0:
      +r => hr =>
        jump.put.le([Sl.Atom.exp(senv, Fa.Atom.flat(fenv, f)), Sl.Atom.exp(senv, Fa.Atom.flat(fenv, p)), k], Cd.Word32.fn{Nt.Fn.rt{Sl.Rt.apply(t)}}, 0n, n_loc, r, M,
          (atom.exp.s1(senv, Fa.Atom.flat(fenv, f), hsenv), (atom.exp.s1(senv, Fa.Atom.flat(fenv, p), hsenv), (hk, Unit{}))),
          Li.lin([n_loc, By.Code.cost(Cd0.Code.apply{t, f, p}, 5n, 5n, kenv, kk, late), M],
            [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{6n}}}, Li.Ex.v{1n}}, Li.Ex.v{2n}}],
            Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}}, Li.Ex.v{2n}, {==}, (hM0, {==})), hr)
    case Cd0.Code.jump{+j} _ hM0:
      +r => hr =>
        jump.put.le([k], Cd.Word32.fn{Nt.Fn.call(j)}, 0n, n_loc, r, M, (hk, Unit{}),
          Li.lin([n_loc, By.Code.cost(Cd0.Code.jump{j}, 5n, 5n, kenv, kk, late), M],
            [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{6n}}}, Li.Ex.v{1n}}, Li.Ex.v{2n}}],
            Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}}, Li.Ex.v{2n}, {==}, (hM0, {==})), hr)
    case Cd0.Code.min{+a, +b} _ +hM0:
      +r => hr =>
        call.put.le([Sl.Atom.exp(senv, Fa.Atom.flat(fenv, a)), Sl.Atom.exp(senv, Fa.Atom.flat(fenv, b))],
          Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{Sl.Rt.min()}}, Cd.Word32.k{0}}, n_loc, 0n, n_loc,
          Cd.Ins.code(Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{n_loc}, Sl.Exp.any(), Sl.Ins.stuck(), Sl.Ins.give(Nt.Exp.loc{n_loc}, k)}, 1n+n_loc, r), M,
          (atom.exp.s1(senv, Fa.Atom.flat(fenv, a), hsenv), (atom.exp.s1(senv, Fa.Atom.flat(fenv, b), hsenv), Unit{})),
          Li.lin([n_loc, By.Code.cost(Cd0.Code.min{a, b}, 5n, 5n, kenv, kk, late), M],
            [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{6n}}}, Li.Ex.v{1n}}, Li.Ex.v{2n}}],
            Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Ex.v{2n}, {==}, (hM0, {==})),
          Li.lin([n_loc, By.Code.cost(Cd0.Code.min{a, b}, 5n, 5n, kenv, kk, late), M],
            [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{6n}}}, Li.Ex.v{1n}}, Li.Ex.v{2n}}],
            Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}}, Li.Ex.v{2n}, {==}, (hM0, {==})),
          ins.if.any(Nt.Test.none{}, Nt.Exp.loc{n_loc}, Sl.Ins.stuck(), Sl.Ins.give(Nt.Exp.loc{n_loc}, k), 1n+n_loc, r, M,
            Li.lin([n_loc, By.Code.cost(Cd0.Code.min{a, b}, 5n, 5n, kenv, kk, late), M],
              [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{6n}}}, Li.Ex.v{1n}}, Li.Ex.v{2n}}],
              Li.Ex.mul{16n, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.k{0n}}}, Li.Ex.v{2n}, {==}, (hM0, {==})),
            +r2 => hr2 => ins.stuck.le(1n+n_loc, r2, M, hr2),
            ins.give.le(Nt.Exp.loc{n_loc}, k, 1n+n_loc, r, M, {==}, hk,
              Li.lin([n_loc, By.Code.cost(Cd0.Code.min{a, b}, 5n, 5n, kenv, kk, late), M],
                [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{6n}}}, Li.Ex.v{1n}}, Li.Ex.v{2n}}],
                Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}}, Li.Ex.v{2n}, {==}, (hM0, {==})), hr)))
    case Cd0.Code.call{+j, +as} _ hM0:
      +xs = Fa.Atoms.flat(fenv, as)
      call.code.own(Fa.Atoms.fit(Fa.Place.args(o, j), xs), j, xs, n_fl, senv, k, n_loc, M, hsenv, hk,
        (%Equal.sym(Nat, List.length(&2, Fl.Atom, xs), List.length(&2, Cd0.Atom, as), atoms.flat.len(fenv, as)) : Le(Nat.mul(16n, Nat.add(Nat.add(n_loc, _), 2n)), M);
         Li.lin([n_loc, List.length(&2, Cd0.Atom, as), By.Late(late, 5n, 5n), kk, By.Args.cost(as, kenv, 5n), M],
           [Li.Hy{1n, Li.Ex.mul{16n, Li.Ex.v{1n}}, Li.Ex.v{4n}},
            Li.Hy{1n, Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{6n}}}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}}}, Li.Ex.v{5n}}],
           Li.Ex.mul{16n, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.k{2n}}}, Li.Ex.v{5n}, {==}, (args.cost.ge(as, kenv), (hM0, {==})))))
    case Cd0.Code.push{+f, +as, +d} hp +hM0:
      (hp1, hp2) = hp
      (hone, _) = hp1
      (_, hs_d) = hp2
      +cap = Fa.Caps.of(Fa.Atoms.flat(fenv, as), 1n, [Fl.Atom.loc{0n}])
      +hcap = match.caps.of(as, fenv, kenv, 1n, [Fl.Atom.loc{0n}], [By.Know.at{2n}], henv, (Unit{}, Unit{}))
      +xs = By.Atoms.know(as, kenv)
      +fe = By.Caps.know(xs, [By.Know.at{2n}])
      +bf = By.Block.cost(f, fe, 2n, 6n, By.Code.cost(f, 1n, 2n, fe, 6n, False{}), By.Code.cost(f, 2n, 3n, fe, 6n, False{}), By.Code.cost(f, 5n, 5n, fe, 6n, False{}))
      push.own(cap, o, as2 => n2 => Fa.Code.flat(f, o, Fa.Env.of(as2), n2, bs, u), d, fenv, n_fl,
        senv, k, n_loc, M, hsenv, hk,
        (%Equal.sym(Nat, List.length(&2, Fl.Atom, CapsAs(cap)), By.Caps.count(xs), K.p2.fst({List.length(&2, Fl.Atom, CapsAs(cap)) == By.Caps.count(xs) : Nat}, MatchAtoms(CapsEnv(cap), fe), hcap)) : Le(_, 1n);
         K.le.trans(By.Caps.count(xs), List.length(&2, Cd0.Atom, as), 1n, caps.count.le(as, kenv), K.lt.le(List.length(&2, Cd0.Atom, as), 2n, hone))),
        Li.lin([n_loc, kk, By.Caps.cost(xs, 5n, 5n), bf, By.Code.cost(d, 5n, 5n, kenv, 6n, True{}), M],
          [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{6n}}}, Li.Ex.add{Li.Ex.k{57n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}}}}, Li.Ex.v{5n}}],
          Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{3n}}}, Li.Ex.v{5n}, {==}, (hM0, {==})),
        +bs2 => +u2 => code.flat.own(d, o, fenv, kenv, n_fl, bs2, u2, 6n, True{}, senv, Nt.Exp.loc{n_loc}, 1n+n_loc, M, hs_d, henv, hsenv, hnfl, {==},
          Li.lin([n_loc, kk, By.Caps.cost(xs, 5n, 5n), bf, By.Code.cost(d, 5n, 5n, kenv, 6n, True{}), M],
            [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{6n}}}, Li.Ex.add{Li.Ex.k{57n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}}}}, Li.Ex.v{5n}}],
            Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.k{6n}}}, Li.Ex.v{4n}}, Li.Ex.v{5n}, {==}, (hM0, {==}))))
    case Cd0.Code.clo{+q, +f, +as, +d} hp hM0:
      (hp1, _) = hp
      (hone, hret) = hp1
      +cap = Fa.Caps.of(Fa.Atoms.flat(fenv, as), 1n, [Fl.Atom.loc{0n}])
      +xs = By.Atoms.know(as, kenv)
      +fe = By.Caps.know(xs, [By.Know.at{2n}])
      +cn = By.Caps.count(xs)
      +bf = By.Block.cost(f, fe, By.Fun.words(q), 2n, By.Code.cost(f, 1n, 2n, fe, 2n, False{}), By.Code.cost(f, 2n, 3n, fe, 2n, False{}), By.Code.cost(f, 5n, 5n, fe, 2n, False{}))
      +hcap = match.caps.of(as, fenv, kenv, 1n, [Fl.Atom.loc{0n}], [By.Know.at{2n}], henv, (Unit{}, Unit{}))
      +elen : {List.length(&2, Fl.Atom, CapsAs(cap)) == cn : Nat} =
        K.p2.fst({List.length(&2, Fl.Atom, CapsAs(cap)) == cn : Nat}, MatchAtoms(CapsEnv(cap), fe), hcap)
      +hcn1 : Le(cn, 1n) = K.le.trans(cn, List.length(&2, Cd0.Atom, as), 1n, caps.count.le(as, kenv), K.lt.le(List.length(&2, Cd0.Atom, as), 2n, hone))
      +hs_d = is_ret.slim(d, hret)
      clo.own(cap, o, q, n_fl, as2 => n2 => Fa.Code.flat(f, o, Fa.Env.of(as2), n2, bs, u),
        xs, cn, bf, d, fenv, kenv, kk, late, senv, k, n_loc, M, elen, hcn1, henv, hsenv, hnfl, hM0,
        +fenv2 => +kenv2 => +n_fl2 => +bs3 => +u3 => +late2 => +senv2 => +n_loc2 => henv2 => hsenv2 => hnfl2 => hM2 =>
          code.flat.own(d, o, fenv2, kenv2, n_fl2, bs3, u3, kk, late2, senv2, k, n_loc2, M, hs_d, henv2, hsenv2, hnfl2, hk, hM2))
    case Cd0.Code.exp{+f, +as, +d} hp hM0:
      (hp1, _) = hp
      (hone, hret) = hp1
      +cap = Fa.Caps.of(Fa.Atoms.flat(fenv, as), 0n, Nil{})
      +xs = By.Atoms.know(as, kenv)
      +fe = By.Caps.know(xs, Nil{})
      +cn = By.Caps.count(xs)
      +bf = By.Block.cost(f, fe, 2n, 2n, By.Code.cost(f, 1n, 2n, fe, 2n, False{}), By.Code.cost(f, 2n, 3n, fe, 2n, False{}), By.Code.cost(f, 5n, 5n, fe, 2n, False{}))
      +hcap = match.caps.of(as, fenv, kenv, 0n, Nil{}, Nil{}, henv, Unit{})
      +elen : {List.length(&2, Fl.Atom, CapsAs(cap)) == cn : Nat} =
        K.p2.fst({List.length(&2, Fl.Atom, CapsAs(cap)) == cn : Nat}, MatchAtoms(CapsEnv(cap), fe), hcap)
      +hcn1 : Le(cn, 1n) = K.le.trans(cn, List.length(&2, Cd0.Atom, as), 1n, caps.count.le(as, kenv), K.lt.le(List.length(&2, Cd0.Atom, as), 2n, hone))
      +hs_d = is_ret.slim(d, hret)
      exp.own(cap, o, n_fl, as2 => n2 => Fa.Code.flat(f, o, Fa.Env.of(as2), n2, bs, u),
        xs, cn, bf, d, fenv, kenv, kk, late, senv, k, n_loc, M, elen, hcn1, henv, hsenv, hnfl, hM0,
        +fenv2 => +kenv2 => +n_fl2 => +bs3 => +u3 => +late2 => +senv2 => +n_loc2 => henv2 => hsenv2 => hnfl2 => hM2 =>
          code.flat.own(d, o, fenv2, kenv2, n_fl2, bs3, u3, kk, late2, senv2, k, n_loc2, M, hs_d, henv2, hsenv2, hnfl2, hk, hM2))
    case Cd0.Code.pap{+j, +q, +a, +d} hret +hM0:
      +senv2 = Sl.Env.snoc(senv, Nt.Exp.loc{n_loc})
      hd : CodeGenLe(Flat.c(Fa.Code.flat(d, o, Fa.Env.level(fenv, n_fl), 1n+n_fl, bs, u)), senv2, k, 1n+n_loc, M) =
        code.flat.own(d, o, Fa.Env.level(fenv, n_fl), By.Env.with(kenv, [By.Know.loc(5n)]), 1n+n_fl, bs, u, kk, True{}, senv2, k, 1n+n_loc, M,
          is_ret.slim(d, hret), match.env.push(fenv, kenv, Fa.Sym.atom{Fl.Atom.loc{n_fl}}, By.Know.loc(5n), henv, Unit{}),
          env.snoc.s1(senv, Nt.Exp.loc{n_loc}, hsenv, {==}), Equal.trans(Nat, Env.n(senv2), 1n+Env.n(senv), 1n+n_fl, env.snoc.n(senv, Nt.Exp.loc{n_loc}), Equal.cong(Nat, Nat, x => 1n+x, Env.n(senv), n_fl, hnfl)), hk,
          Li.lin([n_loc, By.Atom.price(a, kenv, 5n), By.Code.cost(d, 5n, 5n, By.Env.with(kenv, [By.Know.loc(5n)]), kk, True{}), M],
            [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{6n}}}, Li.Ex.add{Li.Ex.k{57n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.v{3n}}],
            Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.k{6n}}}, Li.Ex.v{2n}}, Li.Ex.v{3n}, {==}, (hM0, {==})))
      +op : Fl.Op = Fl.Op.fun{Fa.Fn.pap(j, q), [Fa.Atom.flat(fenv, a)]}
      flat.with.own(Fa.Code.flat(d, o, Fa.Env.level(fenv, n_fl), 1n+n_fl, bs, u), c3 => Fl.Code.op{op, c3}, senv, k, n_loc, M,
        +r => hr =>
          (%Equal.sym(Nt.Ins, gen.c(Sl.Code.gen(Fl.Code.op{op, Flat.c(Fa.Code.flat(d, o, Fa.Env.level(fenv, n_fl), 1n+n_fl, bs, u))}, senv, k, n_loc)),
            Sl.Op.ins(op, senv, n_loc, gen.c(Sl.Code.gen(Flat.c(Fa.Code.flat(d, o, Fa.Env.level(fenv, n_fl), 1n+n_fl, bs, u)), senv2, k, 1n+n_loc))),
            gen.with.c(Sl.Code.gen(Flat.c(Fa.Code.flat(d, o, Fa.Env.level(fenv, n_fl), 1n+n_fl, bs, u)), senv2, k, 1n+n_loc), Fl.Op.room(op), c3 => Sl.Op.ins(op, senv, n_loc, c3))) : TopLe(Cd.Ins.code(_, n_loc, r), M);
           hold.cell.le([Sl.Atom.exp(senv, Fa.Atom.flat(fenv, a))], Nt.Wd.fun{Fa.Fn.pap(j, q)}, Nt.Cell.fun{}, Fa.Fn.pap(j, q),
             gen.c(Sl.Code.gen(Flat.c(Fa.Code.flat(d, o, Fa.Env.level(fenv, n_fl), 1n+n_fl, bs, u)), senv2, k, 1n+n_loc)), n_loc, r, M,
             (atom.exp.s1(senv, Fa.Atom.flat(fenv, a), hsenv), Unit{}), {==},
             Li.lin([n_loc, By.Atom.price(a, kenv, 5n), By.Code.cost(d, 5n, 5n, By.Env.with(kenv, [By.Know.loc(5n)]), kk, True{}), M],
               [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{6n}}}, Li.Ex.add{Li.Ex.k{57n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.v{3n}}],
               Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}}, Li.Ex.v{3n}, {==}, (hM0, {==})),
             hd(r, hr))))
    case Cd0.Code.tup{+q, +a, +b, +d} hret +hM0:
      +senv2 = Sl.Env.snoc(senv, Nt.Exp.loc{n_loc})
      hd : CodeGenLe(Flat.c(Fa.Code.flat(d, o, Fa.Env.level(fenv, n_fl), 1n+n_fl, bs, u)), senv2, k, 1n+n_loc, M) =
        code.flat.own(d, o, Fa.Env.level(fenv, n_fl), By.Env.with(kenv, [By.Know.loc(5n)]), 1n+n_fl, bs, u, kk, True{}, senv2, k, 1n+n_loc, M,
          is_ret.slim(d, hret), match.env.push(fenv, kenv, Fa.Sym.atom{Fl.Atom.loc{n_fl}}, By.Know.loc(5n), henv, Unit{}),
          env.snoc.s1(senv, Nt.Exp.loc{n_loc}, hsenv, {==}), Equal.trans(Nat, Env.n(senv2), 1n+Env.n(senv), 1n+n_fl, env.snoc.n(senv, Nt.Exp.loc{n_loc}), Equal.cong(Nat, Nat, x => 1n+x, Env.n(senv), n_fl, hnfl)), hk,
          Li.lin([n_loc, By.Atom.price(a, kenv, 5n), By.Atom.price(b, kenv, 5n), By.Code.cost(d, 5n, 5n, By.Env.with(kenv, [By.Know.loc(5n)]), kk, True{}), M],
            [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{6n}}}, Li.Ex.add{Li.Ex.k{87n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}}, Li.Ex.v{4n}}],
            Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.k{6n}}}, Li.Ex.v{3n}}, Li.Ex.v{4n}, {==}, (hM0, {==})))
      +op : Fl.Op = Fl.Op.tup{q, Fa.Atom.flat(fenv, a), Fa.Atom.flat(fenv, b)}
      flat.with.own(Fa.Code.flat(d, o, Fa.Env.level(fenv, n_fl), 1n+n_fl, bs, u), c3 => Fl.Code.op{op, c3}, senv, k, n_loc, M,
        +r => hr =>
          (%Equal.sym(Nt.Ins, gen.c(Sl.Code.gen(Fl.Code.op{op, Flat.c(Fa.Code.flat(d, o, Fa.Env.level(fenv, n_fl), 1n+n_fl, bs, u))}, senv, k, n_loc)),
            Sl.Op.ins(op, senv, n_loc, gen.c(Sl.Code.gen(Flat.c(Fa.Code.flat(d, o, Fa.Env.level(fenv, n_fl), 1n+n_fl, bs, u)), senv2, k, 1n+n_loc))),
            gen.with.c(Sl.Code.gen(Flat.c(Fa.Code.flat(d, o, Fa.Env.level(fenv, n_fl), 1n+n_fl, bs, u)), senv2, k, 1n+n_loc), Fl.Op.room(op), c3 => Sl.Op.ins(op, senv, n_loc, c3))) : TopLe(Cd.Ins.code(_, n_loc, r), M);
           cell.put.le(Nt.Cell.pair{q}, [Sl.Atom.exp(senv, Fa.Atom.flat(fenv, a)), Sl.Atom.exp(senv, Fa.Atom.flat(fenv, b))], n_loc,
             Cd.Ins.code(gen.c(Sl.Code.gen(Flat.c(Fa.Code.flat(d, o, Fa.Env.level(fenv, n_fl), 1n+n_fl, bs, u)), senv2, k, 1n+n_loc)), 1n+n_loc, r), M,
             (atom.exp.s1(senv, Fa.Atom.flat(fenv, a), hsenv), (atom.exp.s1(senv, Fa.Atom.flat(fenv, b), hsenv), Unit{})),
             Li.lin([n_loc, By.Code.cost(Cd0.Code.tup{q, a, b, d}, 5n, 5n, kenv, kk, late), M],
               [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{6n}}}, Li.Ex.v{1n}}, Li.Ex.v{2n}}],
               Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Ex.v{2n}, {==}, (hM0, {==})),
             Li.lin([n_loc, By.Code.cost(Cd0.Code.tup{q, a, b, d}, 5n, 5n, kenv, kk, late), M],
               [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{6n}}}, Li.Ex.v{1n}}, Li.Ex.v{2n}}],
               Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{2n}}}, Li.Ex.v{2n}, {==}, (hM0, {==})),
             hd(r, hr))))
    case Cd0.Code.con{+a, +b, +d} hs_d +hM0:
      +sx = Fa.Env.sym(fenv, a)
      +sy = Fa.Env.sym(fenv, b)
      +senv2 = Sl.Env.snoc(senv, Nt.Exp.loc{n_loc})
      +klist : By.Know = By.Know.list{By.Atom.know(a, kenv), By.Atom.know(b, kenv)}
      hd : CodeGenLe(Flat.c(Fa.Code.flat(d, o, Fa.Env.push(fenv, Fa.Sym.list{n_fl, sx, sy}), 1n+n_fl, bs, u)), senv2, k, 1n+n_loc, M) =
        code.flat.own(d, o, Fa.Env.push(fenv, Fa.Sym.list{n_fl, sx, sy}), By.Env.with(kenv, [klist]), 1n+n_fl, bs, u, kk, False{}, senv2, k, 1n+n_loc, M,
          hs_d, match.env.push(fenv, kenv, Fa.Sym.list{n_fl, sx, sy}, klist, henv, (match.env.sym(fenv, kenv, a, henv), match.env.sym(fenv, kenv, b, henv))),
          env.snoc.s1(senv, Nt.Exp.loc{n_loc}, hsenv, {==}), Equal.trans(Nat, Env.n(senv2), 1n+Env.n(senv), 1n+n_fl, env.snoc.n(senv, Nt.Exp.loc{n_loc}), Equal.cong(Nat, Nat, x => 1n+x, Env.n(senv), n_fl, hnfl)), hk,
          Li.lin([n_loc, By.Late(late, 5n, 5n), By.Atom.price(a, kenv, 5n), By.Atom.price(b, kenv, 5n), By.Code.cost(d, 5n, 5n, By.Env.with(kenv, [klist]), kk, False{}), M],
            [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{6n}}}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}}}}, Li.Ex.v{5n}}],
            Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.k{6n}}}, Li.Ex.v{4n}}, Li.Ex.v{5n}, {==}, (hM0, {==})))
      +op : Fl.Op = Fl.Op.con{Fa.Sym.at(sx), Fa.Sym.at(sy)}
      flat.with.own(Fa.Code.flat(d, o, Fa.Env.push(fenv, Fa.Sym.list{n_fl, sx, sy}), 1n+n_fl, bs, u), c3 => Fl.Code.op{op, c3}, senv, k, n_loc, M,
        +r => hr =>
          (%Equal.sym(Nt.Ins, gen.c(Sl.Code.gen(Fl.Code.op{op, Flat.c(Fa.Code.flat(d, o, Fa.Env.push(fenv, Fa.Sym.list{n_fl, sx, sy}), 1n+n_fl, bs, u))}, senv, k, n_loc)),
            Sl.Op.ins(op, senv, n_loc, gen.c(Sl.Code.gen(Flat.c(Fa.Code.flat(d, o, Fa.Env.push(fenv, Fa.Sym.list{n_fl, sx, sy}), 1n+n_fl, bs, u)), senv2, k, 1n+n_loc))),
            gen.with.c(Sl.Code.gen(Flat.c(Fa.Code.flat(d, o, Fa.Env.push(fenv, Fa.Sym.list{n_fl, sx, sy}), 1n+n_fl, bs, u)), senv2, k, 1n+n_loc), Fl.Op.room(op), c3 => Sl.Op.ins(op, senv, n_loc, c3))) : TopLe(Cd.Ins.code(_, n_loc, r), M);
           call.put.le([Sl.Atom.exp(senv, Fa.Sym.at(sx)), Sl.Atom.exp(senv, Fa.Sym.at(sy))], Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{Sl.Rt.cons()}}, Cd.Word32.k{0}}, n_loc, 0n, n_loc,
             Cd.Ins.code(gen.c(Sl.Code.gen(Flat.c(Fa.Code.flat(d, o, Fa.Env.push(fenv, Fa.Sym.list{n_fl, sx, sy}), 1n+n_fl, bs, u)), senv2, k, 1n+n_loc)), 1n+n_loc, r), M,
             (atom.exp.s1(senv, Fa.Sym.at(sx), hsenv), (atom.exp.s1(senv, Fa.Sym.at(sy), hsenv), Unit{})),
             Li.lin([n_loc, By.Code.cost(Cd0.Code.con{a, b, d}, 5n, 5n, kenv, kk, late), M],
               [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{6n}}}, Li.Ex.v{1n}}, Li.Ex.v{2n}}],
               Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Ex.v{2n}, {==}, (hM0, {==})),
             Li.lin([n_loc, By.Code.cost(Cd0.Code.con{a, b, d}, 5n, 5n, kenv, kk, late), M],
               [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{6n}}}, Li.Ex.v{1n}}, Li.Ex.v{2n}}],
               Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}}, Li.Ex.v{2n}, {==}, (hM0, {==})),
             hd(r, hr))))
    case Cd0.Code.open{+a, +d} hs_d hM0:
      open.own(Fa.Env.sym(fenv, a), By.Atom.know(a, kenv), d, o, fenv, kenv, n_fl, bs, u, kk, late, senv, k, n_loc, M,
        match.env.sym(fenv, kenv, a, henv), henv, hsenv, hnfl, hM0,
        +fenv2 => +kenv2 => +n_fl2 => +late2 => +senv2 => +n_loc2 => henv2 => hsenv2 => hnfl2 => hM2 =>
          code.flat.own(d, o, fenv2, kenv2, n_fl2, bs, u, kk, late2, senv2, k, n_loc2, M, hs_d, henv2, hsenv2, hnfl2, hk, hM2))
    case Cd0.Code.split{+q, +a, +d} hs_d +hM0:
      +senv2 = Sl.Env.with(Sl.Exp.loads(2n, n_loc, 0n), senv)
      +hn2 : {Env.n(senv2) == 2n+n_fl : Nat} =
        Equal.trans(Nat, Env.n(senv2), 2n+Env.n(senv), 2n+n_fl, env.with.n(Sl.Exp.loads(2n, n_loc, 0n), senv), Equal.cong(Nat, Nat, y => 2n+y, Env.n(senv), n_fl, hnfl))
      +pa = By.Atom.price(a, kenv, 5n)
      hd : CodeGenLe(Flat.c(Fa.Code.flat(d, o, Fa.Env.levels(2n, n_fl, fenv), 2n+n_fl, bs, u)), senv2, k, 1n+n_loc, M) =
        code.flat.own(d, o, Fa.Env.levels(2n, n_fl, fenv), By.Env.with(kenv, [By.Know.load(5n), By.Know.load(5n)]), 2n+n_fl, bs, u, kk, False{}, senv2, k, 1n+n_loc, M,
          hs_d, match.env.levels(2n, n_fl, fenv, kenv, 5n, henv), env.with.s1(Sl.Exp.loads(2n, n_loc, 0n), senv, exp.loads.s1(2n, n_loc, 0n), hsenv), hn2, hk,
          Li.lin([n_loc, pa, By.Code.cost(d, 5n, 5n, By.Env.with(kenv, [By.Know.load(5n), By.Know.load(5n)]), kk, False{}), M],
            [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{6n}}}, Li.Ex.add{Li.Ex.k{71n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{1n}}, Li.Ex.v{2n}}}}, Li.Ex.v{3n}}],
            Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.k{6n}}}, Li.Ex.v{2n}}, Li.Ex.v{3n}, {==}, (hM0, {==})))
      split.own(Fa.Atom.flat(fenv, a), q, d, o, fenv, kenv, n_fl, bs, u, kk, senv, k, n_loc, M, pa, hsenv, hM0, hd)
    case Cd0.Code.unpair{+a, +d} hs_d +hM0:
      +senv2 = Sl.Env.with(Con{Nt.Exp.loc{1n+n_loc}, Sl.Exp.loads(2n, n_loc, 0n)}, senv)
      +hn2 : {Env.n(senv2) == 3n+n_fl : Nat} =
        Equal.trans(Nat, Env.n(senv2), 3n+Env.n(senv), 3n+n_fl, env.with.n(Con{Nt.Exp.loc{1n+n_loc}, Sl.Exp.loads(2n, n_loc, 0n)}, senv), Equal.cong(Nat, Nat, y => 3n+y, Env.n(senv), n_fl, hnfl))
      +he1 = match.env.push(fenv, kenv, Fa.Sym.atom{Fl.Atom.loc{n_fl}}, By.Know.loc(5n), henv, Unit{})
      +he3 : MatchEnv(Fa.Env.levels(3n, n_fl, fenv), By.Env.with(kenv, [By.Know.loc(5n), By.Know.load(5n), By.Know.load(5n)])) =
        (%list.app.assoc(By.Know, kenv, [By.Know.loc(5n)], [By.Know.load(5n), By.Know.load(5n)]) :
          MatchEnv(Fa.Env.levels(2n, 1n+n_fl, Fa.Env.level(fenv, n_fl)), _);
         match.env.levels(2n, 1n+n_fl, Fa.Env.level(fenv, n_fl), By.Env.with(kenv, [By.Know.loc(5n)]), 5n, he1))
      +pa = By.Atom.price(a, kenv, 5n)
      hd : CodeGenLe(Flat.c(Fa.Code.flat(d, o, Fa.Env.levels(3n, n_fl, fenv), 3n+n_fl, bs, u)), senv2, k, 2n+n_loc, M) =
        code.flat.own(d, o, Fa.Env.levels(3n, n_fl, fenv), By.Env.with(kenv, [By.Know.loc(5n), By.Know.load(5n), By.Know.load(5n)]), 3n+n_fl, bs, u, kk, False{}, senv2, k, 2n+n_loc, M,
          hs_d, he3, env.with.s1(Con{Nt.Exp.loc{1n+n_loc}, Sl.Exp.loads(2n, n_loc, 0n)}, senv, ({==}, exp.loads.s1(2n, n_loc, 0n)), hsenv), hn2, hk,
          Li.lin([n_loc, pa, By.Code.cost(d, 5n, 5n, By.Env.with(kenv, [By.Know.loc(5n), By.Know.load(5n), By.Know.load(5n)]), kk, False{}), M],
            [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{6n}}}, Li.Ex.add{Li.Ex.k{88n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{1n}}, Li.Ex.v{2n}}}}, Li.Ex.v{3n}}],
            Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}, Li.Ex.k{6n}}}, Li.Ex.v{2n}}, Li.Ex.v{3n}, {==}, (hM0, {==})))
      unpair.own(Fa.Atom.flat(fenv, a), d, o, fenv, kenv, n_fl, bs, u, kk, senv, k, n_loc, M, pa, hsenv, hM0, hd)
    case Cd0.Code.data{+a, +d} hs_d hM0:
      +hMd : Le(Nat.add(Nat.mul(16n, Nat.add(n_loc, 6n)), By.Code.cost(d, 5n, 5n, kenv, kk, late)), M) =
        Li.lin([n_loc, By.Late(late, 5n, 5n), By.Atom.price(a, kenv, 5n), By.Code.cost(d, 5n, 5n, kenv, kk, late), M],
          [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{6n}}}, Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}}, Li.Ex.v{4n}}],
          Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{6n}}}, Li.Ex.v{3n}}, Li.Ex.v{4n}, {==}, (hM0, {==}))
      test.data.own(Fa.Atom.flat(fenv, a), d, o, fenv, kenv, n_fl, bs, u, kk, late, senv, k, n_loc, M,
        hsenv, hMd, code.flat.own(d, o, fenv, kenv, n_fl, bs, u, kk, late, senv, k, n_loc, M, hs_d, henv, hsenv, hnfl, hk, hMd))
    case Cd0.Code.rfl{+a, +d} hs_d hM0:
      +hMd : Le(Nat.add(Nat.mul(16n, Nat.add(n_loc, 6n)), By.Code.cost(d, 5n, 5n, kenv, kk, late)), M) =
        Li.lin([n_loc, By.Late(late, 5n, 5n), By.Atom.price(a, kenv, 5n), By.Code.cost(d, 5n, 5n, kenv, kk, late), M],
          [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{6n}}}, Li.Ex.add{Li.Ex.k{14n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}}, Li.Ex.v{4n}}],
          Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{6n}}}, Li.Ex.v{3n}}, Li.Ex.v{4n}, {==}, (hM0, {==}))
      test.rfl.own(Fa.Atom.flat(fenv, a), d, o, fenv, kenv, n_fl, bs, u, kk, late, senv, k, n_loc, M,
        hsenv, hMd, code.flat.own(d, o, fenv, kenv, n_fl, bs, u, kk, late, senv, k, n_loc, M, hs_d, henv, hsenv, hnfl, hk, hMd))
    case Cd0.Code.mat{+a, +j, +h, +m} hp hM0:
      (hs_h, hs_m) = hp
      mat.own(Fa.Atom.flat(fenv, a), By.Atom.know(a, kenv), j, h, m, o, fenv, kenv, n_fl, bs, u, kk, late, senv, k, n_loc, M,
        match.sym.at(Fa.Env.sym(fenv, a), By.Atom.know(a, kenv), match.env.sym(fenv, kenv, a, henv)), hsenv, hM0,
        hMh => code.flat.own(h, o, fenv, kenv, n_fl, bs, u, kk, late, senv, k, n_loc, M, hs_h, henv, hsenv, hnfl, hk, hMh),
        +bs2 => +u2 => hMm => code.flat.own(m, o, fenv, kenv, n_fl, bs2, u2, kk, late, senv, k, n_loc, M, hs_m, henv, hsenv, hnfl, hk, hMm))
    case Cd0.Code.more{+a, +h, +m} hp hM0:
      (hs_h, hs_m) = hp
      more.own(Fa.Env.sym(fenv, a), By.Atom.know(a, kenv), h, m, o, fenv, kenv, n_fl, bs, u, kk, late, senv, k, n_loc, M,
        match.env.sym(fenv, kenv, a, henv), hsenv, hM0,
        hMh => code.flat.own(h, o, fenv, kenv, n_fl, bs, u, kk, late, senv, k, n_loc, M, hs_h, henv, hsenv, hnfl, hk, hMh),
        +bs2 => +u2 => hMm => code.flat.own(m, o, fenv, kenv, n_fl, bs2, u2, kk, late, senv, k, n_loc, M, hs_m, henv, hsenv, hnfl, hk, hMm))
    case Cd0.Code.case{+a, +j, +r0, +h, +m} hp hM0:
      (_, hp2) = hp
      (hs_h, hs_m) = hp2
      +senv1 = Sl.Env.snoc(senv, Nt.Exp.loc{n_loc})
      +hsenv1 : EnvS(senv1) = env.snoc.s1(senv, Nt.Exp.loc{n_loc}, hsenv, {==})
      +hnfl1 : {Env.n(senv1) == 1n+n_fl : Nat} =
        Equal.trans(Nat, Env.n(senv1), 1n+Env.n(senv), 1n+n_fl, env.snoc.n(senv, Nt.Exp.loc{n_loc}), Equal.cong(Nat, Nat, y => 1n+y, Env.n(senv), n_fl, hnfl))
      case.own(Fa.Atom.flat(fenv, a), j, r0, h, m, o, fenv, kenv, n_fl, bs, u, kk, senv, k, n_loc, M,
        By.Atom.price(a, kenv, 5n), hsenv, hnfl, hM0,
        +senv2 => +n2 => hsenv2 => hn2 => hM2 =>
          code.flat.own(h, o, Fa.Env.levels(r0, 1n+n_fl, fenv), By.Env.with(kenv, By.Loads.know(r0, 5n)), Nat.add(r0, 1n+n_fl), bs, u, kk, False{}, senv2, k, n2, M,
            hs_h, match.env.levels(r0, 1n+n_fl, fenv, kenv, 5n, henv), hsenv2, hn2, hk, hM2),
        +bs2 => +u2 => hMm =>
          code.flat.own(m, o, fenv, kenv, 1n+n_fl, bs2, u2, kk, False{}, senv1, k, 1n+n_loc, M, hs_m, henv, hsenv1, hnfl1, hk, hMm))
    case Cd0.Code.cut{+as, +d} hs_d hM0:
      code.flat.own(d, o, Fa.Env.cut(as, fenv, Lv.Levels.none(Fa.Sym)), By.Atoms.know(as, kenv), n_fl, bs, u, kk, late, senv, k, n_loc, M,
        hs_d, match.env.cut(as, fenv, kenv, henv), hsenv, hnfl, hk, hM0)



# Claim 2: all child blocks created by Code.flat satisfy 16 * BlockTop(b) <= M (r=1, o=2)
# ---------------------------------------------------------------------------------------

def BlocksLe(bs: List<&2, Fl.Block>, +M: Nat) -> Data:
  match bs:
    case Nil{}:
      Unit
    case Con{b, rest}:
      K.P2(Le(Nat.mul(16n, BlockTop(b)), M), BlocksLe(rest, M))

def blocks.le.rev(bs: List<&2, Fl.Block>, +acc: List<&2, Fl.Block>, +M: Nat,
  hbs: BlocksLe(bs, M), hacc: BlocksLe(acc, M)) -> BlocksLe(Fa.Blocks.rev(bs, acc), M):
  match bs hbs:
    case Nil{} _:
      hacc
    case Con{+b, +rest} hp:
      (hb, hr) = hp
      blocks.le.rev(rest, Con{b, acc}, M, hr, (hb, hacc))

def blocks.le.app(bs: List<&2, Fl.Block>, +cs: List<&2, Fl.Block>, +M: Nat,
  hbs: BlocksLe(bs, M), hcs: BlocksLe(cs, M)) -> BlocksLe(List.append(&2, Fl.Block, bs, cs), M):
  match bs hbs:
    case Nil{} _:
      hcs
    case Con{_, +rest} hp:
      (hb, hr) = hp
      (hb, blocks.le.app(rest, cs, M, hr, hcs))

def flat.with.bs(r: Fa.Flat, f: Fl.Code -> Fl.Code) -> {Flat.bs(Fa.Flat.with(r, f)) == Flat.bs(r) : List<&2, Fl.Block>}:
  match r:
    case Fa.Flat{_, _, _}:
      {==}

def flat.or.of.bs(r: Fa.Flat, c: Fl.Code, f: Fl.Code -> Fl.Code -> Fl.Code) -> {Flat.bs(Fa.Flat.or.of(r, c, f)) == Flat.bs(r) : List<&2, Fl.Block>}:
  match r:
    case Fa.Flat{_, _, _}:
      {==}

def flat.or.kids(r: Fa.Flat, next: List<&2, Fl.Block> -> Nat -> Fa.Flat, f: Fl.Code -> Fl.Code -> Fl.Code, +M: Nat,
  hr: BlocksLe(Flat.bs(r), M),
  hnext: @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> BlocksLe(bs2, M) -> BlocksLe(Flat.bs(next(bs2, u2)), M)) ->
  BlocksLe(Flat.bs(Fa.Flat.or(r, next, f)), M):
  match r hr:
    case Fa.Flat{+c, +bs2, +u2} hr0:
      %Equal.sym(List<&2, Fl.Block>, Flat.bs(Fa.Flat.or.of(next(bs2, u2), c, f)), Flat.bs(next(bs2, u2)), flat.or.of.bs(next(bs2, u2), c, f)) : BlocksLe(_, M)
      hnext(bs2, u2, hr0)

def flat.if.kids(ok: Bool, r1: Unit -> Fa.Flat, r2: Unit -> Fa.Flat, +M: Nat,
  h1: BlocksLe(Flat.bs(r1(Unit{})), M), h2: BlocksLe(Flat.bs(r2(Unit{})), M)) ->
  BlocksLe(Flat.bs(Fa.Flat.if(ok, r1, r2)), M):
  match ok:
    case True{}:
      h1
    case False{}:
      h2

def sub.le.add(a: Nat, b: Nat) -> Le(a, Nat.add(Nat.sub(a, b), b)):
  match a b:
    case 0n +b0:
      le.zero(b0)
    case 1n+(+p) 0n:
      %Equal.sym(Nat, Nat.add(1n+p, 0n), 1n+p, K.add.zero(1n+p)) : Le(1n+p, _)
      K.le.refl(1n+p)
    case 1n+(+p) 1n+(+q):
      %Equal.sym(Nat, Nat.add(Nat.sub(p, q), 1n+q), 1n+Nat.add(Nat.sub(p, q), q), K.add.succ(Nat.sub(p, q), q)) : Le(1n+p, _)
      sub.le.add(p, q)

def fun.cost.x(+nw: Nat, +x: Nat, +m: Nat, +y: Nat) -> Le(x, By.Fun.cost(nw, x, m, y)):
  K.le.trans(x, Nat.add(42n, Nat.add(Nat.mul(2n, nw), x)), By.Fun.cost(nw, x, m, y),
    Li.lin([nw, x], Nil{}, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{42n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.v{1n}}}, {==}, {==}),
    le.max.l(Nat.add(42n, Nat.add(Nat.mul(2n, nw), x)), Nat.max(Nat.sub(Nat.add(47n, Nat.add(Nat.mul(2n, nw), m)), 123n), Nat.sub(Nat.add(61n, Nat.add(Nat.mul(2n, nw), y)), 5000n))))

def fun.cost.y(+nw: Nat, +x: Nat, +m: Nat, +y: Nat) -> Le(y, Nat.add(By.Fun.cost(nw, x, m, y), 5000n)):
  +a = Nat.add(61n, Nat.add(Nat.mul(2n, nw), y))
  +s = Nat.sub(a, 5000n)
  +hs : Le(s, By.Fun.cost(nw, x, m, y)) =
    K.le.trans(s, Nat.max(Nat.sub(Nat.add(47n, Nat.add(Nat.mul(2n, nw), m)), 123n), s), By.Fun.cost(nw, x, m, y),
      le.max.r(Nat.sub(Nat.add(47n, Nat.add(Nat.mul(2n, nw), m)), 123n), s),
      le.max.r(Nat.add(42n, Nat.add(Nat.mul(2n, nw), x)), Nat.max(Nat.sub(Nat.add(47n, Nat.add(Nat.mul(2n, nw), m)), 123n), s)))
  +ha : Le(a, Nat.add(s, 5000n)) = sub.le.add(a, 5000n)
  Li.lin([nw, y, s, By.Fun.cost(nw, x, m, y)],
    [Li.Hy{1n, Li.Ex.add{Li.Ex.k{61n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{0n}}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{5000n}}},
     Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{3n}}],
    Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{5000n}}, {==}, (ha, (hs, {==})))

def fun.words.le4(q: Bool) -> Le(Sl.Fun.words(q), 4n):
  match q:
    case False{}:
      {==}
    case True{}:
      {==}

def Way.not_run(w: Fl.Way) -> Data:
  match w:
    case Fl.Way.run{}:
      Empty
    case Fl.Way.fun{_}:
      Unit
    case Fl.Way.exp{}:
      Unit
    case Fl.Way.frame{}:
      Unit

def block.fun.own(w: Fl.Way, +fn_f: Nt.Fn, +m: Nat, +fc: Fl.Code, +M: Nat,
  hw: Way.not_run(w),
  hgen: @+senv: Sl.Env -> @+k: Nt.Exp -> @+n_loc: Nat ->
    EnvS(senv) -> {Env.n(senv) == m : Nat} -> Le(Exp.s(k), 1n) -> Le(n_loc, 4n) ->
    CodeGenLe(fc, senv, k, n_loc, M),
  +h5200: Le(5200n, M)) -> Le(Nat.mul(16n, BlockTop(Fl.Block{fn_f, w, m, fc})), M):
  match w hw:
    case Fl.Way.run{} h0:
      Empty.absurd(Le(Nat.mul(16n, BlockTop(Fl.Block{fn_f, Fl.Way.run{}, m, fc})), M), h0)
    case Fl.Way.fun{+q} _:
      +nl = Sl.Fun.words(q)
      +senv = Sl.Env.of(Sl.Held.env(m, Nt.Exp.loc{1n}, 0n, 1n))
      +hnl4 : Le(nl, 4n) = fun.words.le4(q)
      +hnl2 : Le(Nat.mul(16n, 2n+nl), M) =
        Li.lin([nl, M], [Li.Hy{16n, Li.Ex.v{0n}, Li.Ex.k{4n}}, Li.Hy{1n, Li.Ex.k{5200n}, Li.Ex.v{1n}}],
          Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}}, Li.Ex.v{1n}, {==}, (hnl4, (h5200, {==})))
      +hr : TopLe(Cd.Out{0, nl, Nil{}}, M) =
        Li.lin([nl, M], [Li.Hy{16n, Li.Ex.v{0n}, Li.Ex.k{4n}}, Li.Hy{1n, Li.Ex.k{5200n}, Li.Ex.v{1n}}],
          Li.Ex.mul{16n, Li.Ex.v{0n}}, Li.Ex.v{1n}, {==}, (hnl4, (h5200, {==})))
      +hn : {Env.n(senv) == m : Nat} =
        Equal.trans(Nat, Env.n(senv), Nat.add(List.length(&2, Nt.Exp, Sl.Held.env(m, Nt.Exp.loc{1n}, 0n, 1n)), 0n), m,
          env.with.n(Sl.Held.env(m, Nt.Exp.loc{1n}, 0n, 1n), Sl.Env{0n, Nil{}}),
          Equal.trans(Nat, Nat.add(List.length(&2, Nt.Exp, Sl.Held.env(m, Nt.Exp.loc{1n}, 0n, 1n)), 0n), List.length(&2, Nt.Exp, Sl.Held.env(m, Nt.Exp.loc{1n}, 0n, 1n)), m,
            K.add.zero(List.length(&2, Nt.Exp, Sl.Held.env(m, Nt.Exp.loc{1n}, 0n, 1n))), held.env.len(m, Nt.Exp.loc{1n}, 0n, 1n)))
      gen.fun.le(Sl.Code.gen(fc, senv, Nt.Exp.loc{2n}, nl), fn_f, nl, M, hnl2,
        hgen(senv, Nt.Exp.loc{2n}, nl, env.with.s1(Sl.Held.env(m, Nt.Exp.loc{1n}, 0n, 1n), Sl.Env{0n, Nil{}}, held.env.s1(m, Nt.Exp.loc{1n}, 0n, 1n, {==}), Unit{}), hn, {==}, hnl4, Cd.Out{0, nl, Nil{}}, hr))
    case Fl.Way.exp{} _:
      +senv = Sl.Env.of(Sl.Exp.loads(m, 0n, 1n))
      +hn : {Env.n(senv) == m : Nat} =
        Equal.trans(Nat, Env.n(senv), Nat.add(List.length(&2, Nt.Exp, Sl.Exp.loads(m, 0n, 1n)), 0n), m,
          env.with.n(Sl.Exp.loads(m, 0n, 1n), Sl.Env{0n, Nil{}}),
          Equal.trans(Nat, Nat.add(List.length(&2, Nt.Exp, Sl.Exp.loads(m, 0n, 1n)), 0n), List.length(&2, Nt.Exp, Sl.Exp.loads(m, 0n, 1n)), m,
            K.add.zero(List.length(&2, Nt.Exp, Sl.Exp.loads(m, 0n, 1n))), exp.loads.len(m, 0n, 1n)))
      +h64 : Le(64n, M) = K.le.trans(64n, 5200n, M, {==}, h5200)
      +h32 : Le(32n, M) = K.le.trans(32n, 5200n, M, {==}, h5200)
      gen.fun.le(Sl.Code.gen(fc, senv, Nt.Exp.loc{1n}, 2n), fn_f, 2n, M, h64,
        hgen(senv, Nt.Exp.loc{1n}, 2n, env.with.s1(Sl.Exp.loads(m, 0n, 1n), Sl.Env{0n, Nil{}}, exp.loads.s1(m, 0n, 1n), Unit{}), hn, {==}, {==}, Cd.Out{0, 2n, Nil{}}, h32))
    case Fl.Way.frame{} _:
      +senv = Sl.Env.of(Sl.Held.env(m, Nt.Exp.loc{0n}, 1n, 2n))
      +hn : {Env.n(senv) == m : Nat} =
        Equal.trans(Nat, Env.n(senv), Nat.add(List.length(&2, Nt.Exp, Sl.Held.env(m, Nt.Exp.loc{0n}, 1n, 2n)), 0n), m,
          env.with.n(Sl.Held.env(m, Nt.Exp.loc{0n}, 1n, 2n), Sl.Env{0n, Nil{}}),
          Equal.trans(Nat, Nat.add(List.length(&2, Nt.Exp, Sl.Held.env(m, Nt.Exp.loc{0n}, 1n, 2n)), 0n), List.length(&2, Nt.Exp, Sl.Held.env(m, Nt.Exp.loc{0n}, 1n, 2n)), m,
            K.add.zero(List.length(&2, Nt.Exp, Sl.Held.env(m, Nt.Exp.loc{0n}, 1n, 2n))), held.env.len(m, Nt.Exp.loc{0n}, 1n, 2n)))
      +h64 : Le(64n, M) = K.le.trans(64n, 5200n, M, {==}, h5200)
      +h32 : Le(32n, M) = K.le.trans(32n, 5200n, M, {==}, h5200)
      gen.fun.le(Sl.Code.gen(fc, senv, Nt.Exp.load{Nt.Exp.loc{1n}, 1n}, 2n), fn_f, 2n, M, h64,
        hgen(senv, Nt.Exp.load{Nt.Exp.loc{1n}, 1n}, 2n, env.with.s1(Sl.Held.env(m, Nt.Exp.loc{0n}, 1n, 2n), Sl.Env{0n, Nil{}}, held.env.s1(m, Nt.Exp.loc{0n}, 1n, 2n, {==}), Unit{}), hn, {==}, {==}, Cd.Out{0, 2n, Nil{}}, h32))

def child.block.gen(+f: Cd0.Code, +o: Fa.Place, +w: Fl.Way, +fenv: Fa.Env(), +fe: List<&2, By.Know>, +m_fl: Nat, +bs: List<&2, Fl.Block>, +u: Nat,
  +nw: Nat, +kf: Nat, +M: Nat,
  hw: Way.not_run(w),
  hs_f: By.Slim(f), hfe: MatchEnv(fenv, fe), hbs: BlocksLe(bs, M),
  heq: {By.Block.cost(f, fe, nw, kf, By.Code.cost(f, 1n, 2n, fe, kf, False{}), By.Code.cost(f, 2n, 3n, fe, kf, False{}), By.Code.cost(f, 5n, 5n, fe, kf, False{})) ==
        By.Fun.cost(nw, By.Code.cost(f, 1n, 2n, fe, kf, False{}), By.Code.cost(f, 2n, 3n, fe, kf, False{}), By.Code.cost(f, 5n, 5n, fe, kf, False{})) : Nat},
  hbf: Le(Nat.add(By.Block.cost(f, fe, nw, kf, By.Code.cost(f, 1n, 2n, fe, kf, False{}), By.Code.cost(f, 2n, 3n, fe, kf, False{}), By.Code.cost(f, 5n, 5n, fe, kf, False{})), 5200n), M),
  ih_f: @+M2: Nat -> Le(Nat.add(By.Code.cost(f, 1n, 2n, fe, kf, False{}), 5200n), M2) -> BlocksLe(bs, M2) -> BlocksLe(Flat.bs(Fa.Code.flat(f, o, fenv, m_fl, bs, u)), M2)) ->
  BlocksLe(Con{Fl.Block{Fa.Place.fn(o, Flat.u(Fa.Code.flat(f, o, fenv, m_fl, bs, u))), w, m_fl, Flat.c(Fa.Code.flat(f, o, fenv, m_fl, bs, u))}, Flat.bs(Fa.Code.flat(f, o, fenv, m_fl, bs, u))}, M):
  +xf = By.Code.cost(f, 1n, 2n, fe, kf, False{})
  +mf = By.Code.cost(f, 2n, 3n, fe, kf, False{})
  +yf = By.Code.cost(f, 5n, 5n, fe, kf, False{})
  +fcost = By.Fun.cost(nw, xf, mf, yf)
  +hfM : Le(Nat.add(fcost, 5200n), M) = (%heq : Le(Nat.add(_, 5200n), M); hbf)
  +hxM : Le(Nat.add(xf, 5200n), M) =
    Li.lin([xf, fcost, M], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{5200n}}, Li.Ex.v{2n}}],
      Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{5200n}}, Li.Ex.v{2n}, {==}, (fun.cost.x(nw, xf, mf, yf), (hfM, {==})))
  +h5200 : Le(5200n, M) =
    Li.lin([fcost, M], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{5200n}}, Li.Ex.v{1n}}], Li.Ex.k{5200n}, Li.Ex.v{1n}, {==}, (hfM, {==}))
  +hown : Le(Nat.mul(16n, BlockTop(Fl.Block{Fa.Place.fn(o, Flat.u(Fa.Code.flat(f, o, fenv, m_fl, bs, u))), w, m_fl, Flat.c(Fa.Code.flat(f, o, fenv, m_fl, bs, u))})), M) =
    block.fun.own(w, Fa.Place.fn(o, Flat.u(Fa.Code.flat(f, o, fenv, m_fl, bs, u))), m_fl, Flat.c(Fa.Code.flat(f, o, fenv, m_fl, bs, u)), M, hw,
      +senv => +k => +n_loc => hsenv => hnfl => hk => hnl4 =>
        code.flat.own(f, o, fenv, fe, m_fl, bs, u, kf, False{}, senv, k, n_loc, M, hs_f, hfe, hsenv, hnfl, hk,
          Li.lin([n_loc, yf, fcost, M],
            [Li.Hy{16n, Li.Ex.v{0n}, Li.Ex.k{4n}},
             Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{5000n}}},
             Li.Hy{1n, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{5200n}}, Li.Ex.v{3n}}],
            Li.Ex.add{Li.Ex.mul{16n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{6n}}}, Li.Ex.v{1n}}, Li.Ex.v{3n}, {==}, (hnl4, (fun.cost.y(nw, xf, mf, yf), (hfM, {==}))))),
      h5200)
  (hown, ih_f(M, hxM, hbs))

def child.block.con3(c3: Cd0.Code, +a: Cd0.Atom, +b: Cd0.Atom, +c: Cd0.Atom, +d: Cd0.Atom, +as: List<&2, Cd0.Atom>,
  +o: Fa.Place, +w: Fl.Way, +fenv: Fa.Env(), +fe: List<&2, By.Know>, +m_fl: Nat, +bs: List<&2, Fl.Block>, +u: Nat, +nw: Nat, +kf: Nat, +M: Nat,
  hw: Way.not_run(w),
  hs_f: By.Slim(Cd0.Code.con{a, b, Cd0.Code.con{c, d, Cd0.Code.cut{as, c3}}}),
  hfe: MatchEnv(fenv, fe), hbs: BlocksLe(bs, M),
  hbf: Le(Nat.add(By.Block.cost(Cd0.Code.con{a, b, Cd0.Code.con{c, d, Cd0.Code.cut{as, c3}}}, fe, nw, kf, By.Code.cost(Cd0.Code.con{a, b, Cd0.Code.con{c, d, Cd0.Code.cut{as, c3}}}, 1n, 2n, fe, kf, False{}), By.Code.cost(Cd0.Code.con{a, b, Cd0.Code.con{c, d, Cd0.Code.cut{as, c3}}}, 2n, 3n, fe, kf, False{}), By.Code.cost(Cd0.Code.con{a, b, Cd0.Code.con{c, d, Cd0.Code.cut{as, c3}}}, 5n, 5n, fe, kf, False{})), 5200n), M),
  ih_f: @+M2: Nat -> Le(Nat.add(By.Code.cost(Cd0.Code.con{a, b, Cd0.Code.con{c, d, Cd0.Code.cut{as, c3}}}, 1n, 2n, fe, kf, False{}), 5200n), M2) -> BlocksLe(bs, M2) -> BlocksLe(Flat.bs(Fa.Code.flat(Cd0.Code.con{a, b, Cd0.Code.con{c, d, Cd0.Code.cut{as, c3}}}, o, fenv, m_fl, bs, u)), M2)) ->
  BlocksLe(Con{Fl.Block{Fa.Place.fn(o, Flat.u(Fa.Code.flat(Cd0.Code.con{a, b, Cd0.Code.con{c, d, Cd0.Code.cut{as, c3}}}, o, fenv, m_fl, bs, u))), w, m_fl, Flat.c(Fa.Code.flat(Cd0.Code.con{a, b, Cd0.Code.con{c, d, Cd0.Code.cut{as, c3}}}, o, fenv, m_fl, bs, u))}, Flat.bs(Fa.Code.flat(Cd0.Code.con{a, b, Cd0.Code.con{c, d, Cd0.Code.cut{as, c3}}}, o, fenv, m_fl, bs, u))}, M):
  match c3 hs_f hbf ih_f:
    case Cd0.Code.stuck{} _ hbf0 _:
      +f_bad : Cd0.Code = Cd0.Code.con{a, b, Cd0.Code.con{c, d, Cd0.Code.cut{as, Cd0.Code.stuck{}}}}
      +h5200 : Le(5200n, M) =
        Li.lin([By.Block.cost(f_bad, fe, nw, kf, By.Code.cost(f_bad, 1n, 2n, fe, kf, False{}), By.Code.cost(f_bad, 2n, 3n, fe, kf, False{}), By.Code.cost(f_bad, 5n, 5n, fe, kf, False{})), M],
          [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{5200n}}, Li.Ex.v{1n}}], Li.Ex.k{5200n}, Li.Ex.v{1n}, {==}, (hbf0, {==}))
      (block.fun.own(w, Fa.Place.fn(o, u), m_fl, Fl.Code.stuck{}, M, hw,
        +senv => +k => +n_loc => _ => _ => _ => _ => +r => hr => ins.stuck.le(n_loc, r, M, hr), h5200), hbs)
    case Cd0.Code.ret{+x0} hs0 hbf0 ih0:
      child.block.gen(Cd0.Code.con{a, b, Cd0.Code.con{c, d, Cd0.Code.cut{as, Cd0.Code.ret{x0}}}}, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, {==}, hbf0, ih0)
    case Cd0.Code.lit{+x0} hs0 hbf0 ih0:
      child.block.gen(Cd0.Code.con{a, b, Cd0.Code.con{c, d, Cd0.Code.cut{as, Cd0.Code.lit{x0}}}}, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, {==}, hbf0, ih0)
    case Cd0.Code.eval{+x0} hs0 hbf0 ih0:
      child.block.gen(Cd0.Code.con{a, b, Cd0.Code.con{c, d, Cd0.Code.cut{as, Cd0.Code.eval{x0}}}}, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, {==}, hbf0, ih0)
    case Cd0.Code.app{+x0, +x1, +x2} hs0 hbf0 ih0:
      child.block.gen(Cd0.Code.con{a, b, Cd0.Code.con{c, d, Cd0.Code.cut{as, Cd0.Code.app{x0, x1, x2}}}}, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, {==}, hbf0, ih0)
    case Cd0.Code.apply{+x0, +x1, +x2} hs0 hbf0 ih0:
      child.block.gen(Cd0.Code.con{a, b, Cd0.Code.con{c, d, Cd0.Code.cut{as, Cd0.Code.apply{x0, x1, x2}}}}, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, {==}, hbf0, ih0)
    case Cd0.Code.call{+x0, +x1} hs0 hbf0 ih0:
      child.block.gen(Cd0.Code.con{a, b, Cd0.Code.con{c, d, Cd0.Code.cut{as, Cd0.Code.call{x0, x1}}}}, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, {==}, hbf0, ih0)
    case Cd0.Code.jump{+x0} hs0 hbf0 ih0:
      child.block.gen(Cd0.Code.con{a, b, Cd0.Code.con{c, d, Cd0.Code.cut{as, Cd0.Code.jump{x0}}}}, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, {==}, hbf0, ih0)
    case Cd0.Code.push{+x0, +x1, +x2} hs0 hbf0 ih0:
      child.block.gen(Cd0.Code.con{a, b, Cd0.Code.con{c, d, Cd0.Code.cut{as, Cd0.Code.push{x0, x1, x2}}}}, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, {==}, hbf0, ih0)
    case Cd0.Code.tup{+x0, +x1, +x2, +x3} hs0 hbf0 ih0:
      child.block.gen(Cd0.Code.con{a, b, Cd0.Code.con{c, d, Cd0.Code.cut{as, Cd0.Code.tup{x0, x1, x2, x3}}}}, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, {==}, hbf0, ih0)
    case Cd0.Code.con{+x0, +x1, +x2} hs0 hbf0 ih0:
      child.block.gen(Cd0.Code.con{a, b, Cd0.Code.con{c, d, Cd0.Code.cut{as, Cd0.Code.con{x0, x1, x2}}}}, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, {==}, hbf0, ih0)
    case Cd0.Code.clo{+x0, +x1, +x2, +x3} hs0 hbf0 ih0:
      child.block.gen(Cd0.Code.con{a, b, Cd0.Code.con{c, d, Cd0.Code.cut{as, Cd0.Code.clo{x0, x1, x2, x3}}}}, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, {==}, hbf0, ih0)
    case Cd0.Code.exp{+x0, +x1, +x2} hs0 hbf0 ih0:
      child.block.gen(Cd0.Code.con{a, b, Cd0.Code.con{c, d, Cd0.Code.cut{as, Cd0.Code.exp{x0, x1, x2}}}}, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, {==}, hbf0, ih0)
    case Cd0.Code.pap{+x0, +x1, +x2, +x3} hs0 hbf0 ih0:
      child.block.gen(Cd0.Code.con{a, b, Cd0.Code.con{c, d, Cd0.Code.cut{as, Cd0.Code.pap{x0, x1, x2, x3}}}}, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, {==}, hbf0, ih0)
    case Cd0.Code.open{+x0, +x1} hs0 hbf0 ih0:
      child.block.gen(Cd0.Code.con{a, b, Cd0.Code.con{c, d, Cd0.Code.cut{as, Cd0.Code.open{x0, x1}}}}, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, {==}, hbf0, ih0)
    case Cd0.Code.split{+x0, +x1, +x2} hs0 hbf0 ih0:
      child.block.gen(Cd0.Code.con{a, b, Cd0.Code.con{c, d, Cd0.Code.cut{as, Cd0.Code.split{x0, x1, x2}}}}, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, {==}, hbf0, ih0)
    case Cd0.Code.unpair{+x0, +x1} hs0 hbf0 ih0:
      child.block.gen(Cd0.Code.con{a, b, Cd0.Code.con{c, d, Cd0.Code.cut{as, Cd0.Code.unpair{x0, x1}}}}, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, {==}, hbf0, ih0)
    case Cd0.Code.data{+x0, +x1} hs0 hbf0 ih0:
      child.block.gen(Cd0.Code.con{a, b, Cd0.Code.con{c, d, Cd0.Code.cut{as, Cd0.Code.data{x0, x1}}}}, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, {==}, hbf0, ih0)
    case Cd0.Code.mat{+x0, +x1, +x2, +x3} hs0 hbf0 ih0:
      child.block.gen(Cd0.Code.con{a, b, Cd0.Code.con{c, d, Cd0.Code.cut{as, Cd0.Code.mat{x0, x1, x2, x3}}}}, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, {==}, hbf0, ih0)
    case Cd0.Code.case{+x0, +x1, +x2, +x3, +x4} hs0 hbf0 ih0:
      child.block.gen(Cd0.Code.con{a, b, Cd0.Code.con{c, d, Cd0.Code.cut{as, Cd0.Code.case{x0, x1, x2, x3, x4}}}}, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, {==}, hbf0, ih0)
    case Cd0.Code.rfl{+x0, +x1} hs0 hbf0 ih0:
      child.block.gen(Cd0.Code.con{a, b, Cd0.Code.con{c, d, Cd0.Code.cut{as, Cd0.Code.rfl{x0, x1}}}}, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, {==}, hbf0, ih0)
    case Cd0.Code.min{+x0, +x1} hs0 hbf0 ih0:
      child.block.gen(Cd0.Code.con{a, b, Cd0.Code.con{c, d, Cd0.Code.cut{as, Cd0.Code.min{x0, x1}}}}, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, {==}, hbf0, ih0)
    case Cd0.Code.cut{+x0, +x1} hs0 hbf0 ih0:
      child.block.gen(Cd0.Code.con{a, b, Cd0.Code.con{c, d, Cd0.Code.cut{as, Cd0.Code.cut{x0, x1}}}}, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, {==}, hbf0, ih0)
    case Cd0.Code.more{+x0, +x1, +x2} hs0 hbf0 ih0:
      child.block.gen(Cd0.Code.con{a, b, Cd0.Code.con{c, d, Cd0.Code.cut{as, Cd0.Code.more{x0, x1, x2}}}}, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, {==}, hbf0, ih0)

def child.block.con2(c2: Cd0.Code, +a: Cd0.Atom, +b: Cd0.Atom, +c: Cd0.Atom, +d: Cd0.Atom,
  +o: Fa.Place, +w: Fl.Way, +fenv: Fa.Env(), +fe: List<&2, By.Know>, +m_fl: Nat, +bs: List<&2, Fl.Block>, +u: Nat, +nw: Nat, +kf: Nat, +M: Nat,
  hw: Way.not_run(w),
  hs_f: By.Slim(Cd0.Code.con{a, b, Cd0.Code.con{c, d, c2}}),
  hfe: MatchEnv(fenv, fe), hbs: BlocksLe(bs, M),
  hbf: Le(Nat.add(By.Block.cost(Cd0.Code.con{a, b, Cd0.Code.con{c, d, c2}}, fe, nw, kf, By.Code.cost(Cd0.Code.con{a, b, Cd0.Code.con{c, d, c2}}, 1n, 2n, fe, kf, False{}), By.Code.cost(Cd0.Code.con{a, b, Cd0.Code.con{c, d, c2}}, 2n, 3n, fe, kf, False{}), By.Code.cost(Cd0.Code.con{a, b, Cd0.Code.con{c, d, c2}}, 5n, 5n, fe, kf, False{})), 5200n), M),
  ih_f: @+M2: Nat -> Le(Nat.add(By.Code.cost(Cd0.Code.con{a, b, Cd0.Code.con{c, d, c2}}, 1n, 2n, fe, kf, False{}), 5200n), M2) -> BlocksLe(bs, M2) -> BlocksLe(Flat.bs(Fa.Code.flat(Cd0.Code.con{a, b, Cd0.Code.con{c, d, c2}}, o, fenv, m_fl, bs, u)), M2)) ->
  BlocksLe(Con{Fl.Block{Fa.Place.fn(o, Flat.u(Fa.Code.flat(Cd0.Code.con{a, b, Cd0.Code.con{c, d, c2}}, o, fenv, m_fl, bs, u))), w, m_fl, Flat.c(Fa.Code.flat(Cd0.Code.con{a, b, Cd0.Code.con{c, d, c2}}, o, fenv, m_fl, bs, u))}, Flat.bs(Fa.Code.flat(Cd0.Code.con{a, b, Cd0.Code.con{c, d, c2}}, o, fenv, m_fl, bs, u))}, M):
  match c2 hs_f hbf ih_f:
    case Cd0.Code.cut{+as, +c3} hs0 hbf0 ih0:
      child.block.con3(c3, a, b, c, d, as, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, hbf0, ih0)
    case Cd0.Code.ret{+x0} hs0 hbf0 ih0:
      child.block.gen(Cd0.Code.con{a, b, Cd0.Code.con{c, d, Cd0.Code.ret{x0}}}, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, {==}, hbf0, ih0)
    case Cd0.Code.lit{+x0} hs0 hbf0 ih0:
      child.block.gen(Cd0.Code.con{a, b, Cd0.Code.con{c, d, Cd0.Code.lit{x0}}}, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, {==}, hbf0, ih0)
    case Cd0.Code.eval{+x0} hs0 hbf0 ih0:
      child.block.gen(Cd0.Code.con{a, b, Cd0.Code.con{c, d, Cd0.Code.eval{x0}}}, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, {==}, hbf0, ih0)
    case Cd0.Code.app{+x0, +x1, +x2} hs0 hbf0 ih0:
      child.block.gen(Cd0.Code.con{a, b, Cd0.Code.con{c, d, Cd0.Code.app{x0, x1, x2}}}, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, {==}, hbf0, ih0)
    case Cd0.Code.apply{+x0, +x1, +x2} hs0 hbf0 ih0:
      child.block.gen(Cd0.Code.con{a, b, Cd0.Code.con{c, d, Cd0.Code.apply{x0, x1, x2}}}, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, {==}, hbf0, ih0)
    case Cd0.Code.call{+x0, +x1} hs0 hbf0 ih0:
      child.block.gen(Cd0.Code.con{a, b, Cd0.Code.con{c, d, Cd0.Code.call{x0, x1}}}, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, {==}, hbf0, ih0)
    case Cd0.Code.jump{+x0} hs0 hbf0 ih0:
      child.block.gen(Cd0.Code.con{a, b, Cd0.Code.con{c, d, Cd0.Code.jump{x0}}}, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, {==}, hbf0, ih0)
    case Cd0.Code.push{+x0, +x1, +x2} hs0 hbf0 ih0:
      child.block.gen(Cd0.Code.con{a, b, Cd0.Code.con{c, d, Cd0.Code.push{x0, x1, x2}}}, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, {==}, hbf0, ih0)
    case Cd0.Code.tup{+x0, +x1, +x2, +x3} hs0 hbf0 ih0:
      child.block.gen(Cd0.Code.con{a, b, Cd0.Code.con{c, d, Cd0.Code.tup{x0, x1, x2, x3}}}, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, {==}, hbf0, ih0)
    case Cd0.Code.con{+x0, +x1, +x2} hs0 hbf0 ih0:
      child.block.gen(Cd0.Code.con{a, b, Cd0.Code.con{c, d, Cd0.Code.con{x0, x1, x2}}}, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, {==}, hbf0, ih0)
    case Cd0.Code.clo{+x0, +x1, +x2, +x3} hs0 hbf0 ih0:
      child.block.gen(Cd0.Code.con{a, b, Cd0.Code.con{c, d, Cd0.Code.clo{x0, x1, x2, x3}}}, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, {==}, hbf0, ih0)
    case Cd0.Code.exp{+x0, +x1, +x2} hs0 hbf0 ih0:
      child.block.gen(Cd0.Code.con{a, b, Cd0.Code.con{c, d, Cd0.Code.exp{x0, x1, x2}}}, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, {==}, hbf0, ih0)
    case Cd0.Code.pap{+x0, +x1, +x2, +x3} hs0 hbf0 ih0:
      child.block.gen(Cd0.Code.con{a, b, Cd0.Code.con{c, d, Cd0.Code.pap{x0, x1, x2, x3}}}, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, {==}, hbf0, ih0)
    case Cd0.Code.open{+x0, +x1} hs0 hbf0 ih0:
      child.block.gen(Cd0.Code.con{a, b, Cd0.Code.con{c, d, Cd0.Code.open{x0, x1}}}, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, {==}, hbf0, ih0)
    case Cd0.Code.split{+x0, +x1, +x2} hs0 hbf0 ih0:
      child.block.gen(Cd0.Code.con{a, b, Cd0.Code.con{c, d, Cd0.Code.split{x0, x1, x2}}}, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, {==}, hbf0, ih0)
    case Cd0.Code.unpair{+x0, +x1} hs0 hbf0 ih0:
      child.block.gen(Cd0.Code.con{a, b, Cd0.Code.con{c, d, Cd0.Code.unpair{x0, x1}}}, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, {==}, hbf0, ih0)
    case Cd0.Code.data{+x0, +x1} hs0 hbf0 ih0:
      child.block.gen(Cd0.Code.con{a, b, Cd0.Code.con{c, d, Cd0.Code.data{x0, x1}}}, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, {==}, hbf0, ih0)
    case Cd0.Code.mat{+x0, +x1, +x2, +x3} hs0 hbf0 ih0:
      child.block.gen(Cd0.Code.con{a, b, Cd0.Code.con{c, d, Cd0.Code.mat{x0, x1, x2, x3}}}, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, {==}, hbf0, ih0)
    case Cd0.Code.case{+x0, +x1, +x2, +x3, +x4} hs0 hbf0 ih0:
      child.block.gen(Cd0.Code.con{a, b, Cd0.Code.con{c, d, Cd0.Code.case{x0, x1, x2, x3, x4}}}, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, {==}, hbf0, ih0)
    case Cd0.Code.rfl{+x0, +x1} hs0 hbf0 ih0:
      child.block.gen(Cd0.Code.con{a, b, Cd0.Code.con{c, d, Cd0.Code.rfl{x0, x1}}}, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, {==}, hbf0, ih0)
    case Cd0.Code.min{+x0, +x1} hs0 hbf0 ih0:
      child.block.gen(Cd0.Code.con{a, b, Cd0.Code.con{c, d, Cd0.Code.min{x0, x1}}}, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, {==}, hbf0, ih0)
    case Cd0.Code.more{+x0, +x1, +x2} hs0 hbf0 ih0:
      child.block.gen(Cd0.Code.con{a, b, Cd0.Code.con{c, d, Cd0.Code.more{x0, x1, x2}}}, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, {==}, hbf0, ih0)
    case Cd0.Code.stuck{} hs0 hbf0 ih0:
      child.block.gen(Cd0.Code.con{a, b, Cd0.Code.con{c, d, Cd0.Code.stuck{}}}, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, {==}, hbf0, ih0)

def child.block.con1(c1: Cd0.Code, +a: Cd0.Atom, +b: Cd0.Atom,
  +o: Fa.Place, +w: Fl.Way, +fenv: Fa.Env(), +fe: List<&2, By.Know>, +m_fl: Nat, +bs: List<&2, Fl.Block>, +u: Nat, +nw: Nat, +kf: Nat, +M: Nat,
  hw: Way.not_run(w),
  hs_f: By.Slim(Cd0.Code.con{a, b, c1}),
  hfe: MatchEnv(fenv, fe), hbs: BlocksLe(bs, M),
  hbf: Le(Nat.add(By.Block.cost(Cd0.Code.con{a, b, c1}, fe, nw, kf, By.Code.cost(Cd0.Code.con{a, b, c1}, 1n, 2n, fe, kf, False{}), By.Code.cost(Cd0.Code.con{a, b, c1}, 2n, 3n, fe, kf, False{}), By.Code.cost(Cd0.Code.con{a, b, c1}, 5n, 5n, fe, kf, False{})), 5200n), M),
  ih_f: @+M2: Nat -> Le(Nat.add(By.Code.cost(Cd0.Code.con{a, b, c1}, 1n, 2n, fe, kf, False{}), 5200n), M2) -> BlocksLe(bs, M2) -> BlocksLe(Flat.bs(Fa.Code.flat(Cd0.Code.con{a, b, c1}, o, fenv, m_fl, bs, u)), M2)) ->
  BlocksLe(Con{Fl.Block{Fa.Place.fn(o, Flat.u(Fa.Code.flat(Cd0.Code.con{a, b, c1}, o, fenv, m_fl, bs, u))), w, m_fl, Flat.c(Fa.Code.flat(Cd0.Code.con{a, b, c1}, o, fenv, m_fl, bs, u))}, Flat.bs(Fa.Code.flat(Cd0.Code.con{a, b, c1}, o, fenv, m_fl, bs, u))}, M):
  match c1 hs_f hbf ih_f:
    case Cd0.Code.con{+c, +d, +c2} hs0 hbf0 ih0:
      child.block.con2(c2, a, b, c, d, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, hbf0, ih0)
    case Cd0.Code.ret{+x0} hs0 hbf0 ih0:
      child.block.gen(Cd0.Code.con{a, b, Cd0.Code.ret{x0}}, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, {==}, hbf0, ih0)
    case Cd0.Code.lit{+x0} hs0 hbf0 ih0:
      child.block.gen(Cd0.Code.con{a, b, Cd0.Code.lit{x0}}, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, {==}, hbf0, ih0)
    case Cd0.Code.eval{+x0} hs0 hbf0 ih0:
      child.block.gen(Cd0.Code.con{a, b, Cd0.Code.eval{x0}}, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, {==}, hbf0, ih0)
    case Cd0.Code.app{+x0, +x1, +x2} hs0 hbf0 ih0:
      child.block.gen(Cd0.Code.con{a, b, Cd0.Code.app{x0, x1, x2}}, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, {==}, hbf0, ih0)
    case Cd0.Code.apply{+x0, +x1, +x2} hs0 hbf0 ih0:
      child.block.gen(Cd0.Code.con{a, b, Cd0.Code.apply{x0, x1, x2}}, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, {==}, hbf0, ih0)
    case Cd0.Code.call{+x0, +x1} hs0 hbf0 ih0:
      child.block.gen(Cd0.Code.con{a, b, Cd0.Code.call{x0, x1}}, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, {==}, hbf0, ih0)
    case Cd0.Code.jump{+x0} hs0 hbf0 ih0:
      child.block.gen(Cd0.Code.con{a, b, Cd0.Code.jump{x0}}, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, {==}, hbf0, ih0)
    case Cd0.Code.push{+x0, +x1, +x2} hs0 hbf0 ih0:
      child.block.gen(Cd0.Code.con{a, b, Cd0.Code.push{x0, x1, x2}}, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, {==}, hbf0, ih0)
    case Cd0.Code.tup{+x0, +x1, +x2, +x3} hs0 hbf0 ih0:
      child.block.gen(Cd0.Code.con{a, b, Cd0.Code.tup{x0, x1, x2, x3}}, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, {==}, hbf0, ih0)
    case Cd0.Code.clo{+x0, +x1, +x2, +x3} hs0 hbf0 ih0:
      child.block.gen(Cd0.Code.con{a, b, Cd0.Code.clo{x0, x1, x2, x3}}, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, {==}, hbf0, ih0)
    case Cd0.Code.exp{+x0, +x1, +x2} hs0 hbf0 ih0:
      child.block.gen(Cd0.Code.con{a, b, Cd0.Code.exp{x0, x1, x2}}, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, {==}, hbf0, ih0)
    case Cd0.Code.pap{+x0, +x1, +x2, +x3} hs0 hbf0 ih0:
      child.block.gen(Cd0.Code.con{a, b, Cd0.Code.pap{x0, x1, x2, x3}}, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, {==}, hbf0, ih0)
    case Cd0.Code.open{+x0, +x1} hs0 hbf0 ih0:
      child.block.gen(Cd0.Code.con{a, b, Cd0.Code.open{x0, x1}}, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, {==}, hbf0, ih0)
    case Cd0.Code.split{+x0, +x1, +x2} hs0 hbf0 ih0:
      child.block.gen(Cd0.Code.con{a, b, Cd0.Code.split{x0, x1, x2}}, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, {==}, hbf0, ih0)
    case Cd0.Code.unpair{+x0, +x1} hs0 hbf0 ih0:
      child.block.gen(Cd0.Code.con{a, b, Cd0.Code.unpair{x0, x1}}, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, {==}, hbf0, ih0)
    case Cd0.Code.data{+x0, +x1} hs0 hbf0 ih0:
      child.block.gen(Cd0.Code.con{a, b, Cd0.Code.data{x0, x1}}, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, {==}, hbf0, ih0)
    case Cd0.Code.mat{+x0, +x1, +x2, +x3} hs0 hbf0 ih0:
      child.block.gen(Cd0.Code.con{a, b, Cd0.Code.mat{x0, x1, x2, x3}}, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, {==}, hbf0, ih0)
    case Cd0.Code.case{+x0, +x1, +x2, +x3, +x4} hs0 hbf0 ih0:
      child.block.gen(Cd0.Code.con{a, b, Cd0.Code.case{x0, x1, x2, x3, x4}}, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, {==}, hbf0, ih0)
    case Cd0.Code.rfl{+x0, +x1} hs0 hbf0 ih0:
      child.block.gen(Cd0.Code.con{a, b, Cd0.Code.rfl{x0, x1}}, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, {==}, hbf0, ih0)
    case Cd0.Code.min{+x0, +x1} hs0 hbf0 ih0:
      child.block.gen(Cd0.Code.con{a, b, Cd0.Code.min{x0, x1}}, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, {==}, hbf0, ih0)
    case Cd0.Code.cut{+x0, +x1} hs0 hbf0 ih0:
      child.block.gen(Cd0.Code.con{a, b, Cd0.Code.cut{x0, x1}}, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, {==}, hbf0, ih0)
    case Cd0.Code.more{+x0, +x1, +x2} hs0 hbf0 ih0:
      child.block.gen(Cd0.Code.con{a, b, Cd0.Code.more{x0, x1, x2}}, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, {==}, hbf0, ih0)
    case Cd0.Code.stuck{} hs0 hbf0 ih0:
      child.block.gen(Cd0.Code.con{a, b, Cd0.Code.stuck{}}, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, {==}, hbf0, ih0)

def child.block.ok(f: Cd0.Code, +o: Fa.Place, +w: Fl.Way, +fenv: Fa.Env(), +fe: List<&2, By.Know>, +m_fl: Nat, +bs: List<&2, Fl.Block>, +u: Nat,
  +nw: Nat, +kf: Nat, +M: Nat,
  hw: Way.not_run(w),
  hs_f: By.Slim(f), hfe: MatchEnv(fenv, fe), hbs: BlocksLe(bs, M),
  hbf: Le(Nat.add(By.Block.cost(f, fe, nw, kf, By.Code.cost(f, 1n, 2n, fe, kf, False{}), By.Code.cost(f, 2n, 3n, fe, kf, False{}), By.Code.cost(f, 5n, 5n, fe, kf, False{})), 5200n), M),
  ih_f: @+M2: Nat -> Le(Nat.add(By.Code.cost(f, 1n, 2n, fe, kf, False{}), 5200n), M2) -> BlocksLe(bs, M2) -> BlocksLe(Flat.bs(Fa.Code.flat(f, o, fenv, m_fl, bs, u)), M2)) ->
  BlocksLe(Con{Fl.Block{Fa.Place.fn(o, Flat.u(Fa.Code.flat(f, o, fenv, m_fl, bs, u))), w, m_fl, Flat.c(Fa.Code.flat(f, o, fenv, m_fl, bs, u))}, Flat.bs(Fa.Code.flat(f, o, fenv, m_fl, bs, u))}, M):
  match f hs_f hbf ih_f:
    case Cd0.Code.apply{+t, +fa, +p} _ hbf0 _:
      +h5200 : Le(5200n, M) =
        Li.lin([By.Block.cost(Cd0.Code.apply{t, fa, p}, fe, nw, kf, By.Code.cost(Cd0.Code.apply{t, fa, p}, 1n, 2n, fe, kf, False{}), By.Code.cost(Cd0.Code.apply{t, fa, p}, 2n, 3n, fe, kf, False{}), By.Code.cost(Cd0.Code.apply{t, fa, p}, 5n, 5n, fe, kf, False{})), M],
          [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{5200n}}, Li.Ex.v{1n}}], Li.Ex.k{5200n}, Li.Ex.v{1n}, {==}, (hbf0, {==}))
      (block.fun.own(w, Fa.Place.fn(o, u), m_fl, Fl.Code.apply{t, Fa.Atom.flat(fenv, fa), Fa.Atom.flat(fenv, p)}, M, hw,
        +senv => +k => +n_loc => +hsenv => _ => +hk => +hnl4 => +r => hr =>
          jump.put.le([Sl.Atom.exp(senv, Fa.Atom.flat(fenv, fa)), Sl.Atom.exp(senv, Fa.Atom.flat(fenv, p)), k], Cd.Word32.fn{Nt.Fn.rt{Sl.Rt.apply(t)}}, 0n, n_loc, r, M,
            (atom.exp.s1(senv, Fa.Atom.flat(fenv, fa), hsenv), (atom.exp.s1(senv, Fa.Atom.flat(fenv, p), hsenv), (hk, Unit{}))),
            Li.lin([n_loc, M], [Li.Hy{16n, Li.Ex.v{0n}, Li.Ex.k{4n}}, Li.Hy{1n, Li.Ex.k{5200n}, Li.Ex.v{1n}}],
              Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}}, Li.Ex.v{1n}, {==}, (hnl4, (h5200, {==}))), hr), h5200), hbs)
    case Cd0.Code.min{+a, +b} _ hbf0 _:
      +h5200 : Le(5200n, M) =
        Li.lin([By.Block.cost(Cd0.Code.min{a, b}, fe, nw, kf, By.Code.cost(Cd0.Code.min{a, b}, 1n, 2n, fe, kf, False{}), By.Code.cost(Cd0.Code.min{a, b}, 2n, 3n, fe, kf, False{}), By.Code.cost(Cd0.Code.min{a, b}, 5n, 5n, fe, kf, False{})), M],
          [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{5200n}}, Li.Ex.v{1n}}], Li.Ex.k{5200n}, Li.Ex.v{1n}, {==}, (hbf0, {==}))
      (block.fun.own(w, Fa.Place.fn(o, u), m_fl, Fl.Code.min{Fa.Atom.flat(fenv, a), Fa.Atom.flat(fenv, b)}, M, hw,
        +senv => +k => +n_loc => +hsenv => _ => +hk => +hnl4 => +r => hr =>
          call.put.le([Sl.Atom.exp(senv, Fa.Atom.flat(fenv, a)), Sl.Atom.exp(senv, Fa.Atom.flat(fenv, b))], Cd.Ref.const{Cd.Word32.fn{Nt.Fn.rt{Sl.Rt.min()}}, Cd.Word32.k{0}}, n_loc, 0n, n_loc,
            Cd.Ins.code(Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{n_loc}, Sl.Exp.any(), Sl.Ins.stuck(), Sl.Ins.give(Nt.Exp.loc{n_loc}, k)}, 1n+n_loc, r), M,
            (atom.exp.s1(senv, Fa.Atom.flat(fenv, a), hsenv), (atom.exp.s1(senv, Fa.Atom.flat(fenv, b), hsenv), Unit{})),
            Li.lin([n_loc, M], [Li.Hy{16n, Li.Ex.v{0n}, Li.Ex.k{4n}}, Li.Hy{1n, Li.Ex.k{5200n}, Li.Ex.v{1n}}],
              Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Ex.v{1n}, {==}, (hnl4, (h5200, {==}))),
            Li.lin([n_loc, M], [Li.Hy{16n, Li.Ex.v{0n}, Li.Ex.k{4n}}, Li.Hy{1n, Li.Ex.k{5200n}, Li.Ex.v{1n}}],
              Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}}, Li.Ex.v{1n}, {==}, (hnl4, (h5200, {==}))),
            ins.if.any(Nt.Test.none{}, Nt.Exp.loc{n_loc}, Sl.Ins.stuck(), Sl.Ins.give(Nt.Exp.loc{n_loc}, k), 1n+n_loc, r, M,
              Li.lin([n_loc, M], [Li.Hy{16n, Li.Ex.v{0n}, Li.Ex.k{4n}}, Li.Hy{1n, Li.Ex.k{5200n}, Li.Ex.v{1n}}],
                Li.Ex.mul{16n, Li.Ex.add{Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}, Li.Ex.k{0n}}}, Li.Ex.v{1n}, {==}, (hnl4, (h5200, {==}))),
              +r2 => hr2 => ins.stuck.le(1n+n_loc, r2, M, hr2),
              ins.give.le(Nt.Exp.loc{n_loc}, k, 1n+n_loc, r, M, {==}, hk,
                Li.lin([n_loc, M], [Li.Hy{16n, Li.Ex.v{0n}, Li.Ex.k{4n}}, Li.Hy{1n, Li.Ex.k{5200n}, Li.Ex.v{1n}}],
                  Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}}, Li.Ex.v{1n}, {==}, (hnl4, (h5200, {==}))), hr))), h5200), hbs)
    case Cd0.Code.app{+d, +fa, +x} _ hbf0 _:
      +h5200 : Le(5200n, M) =
        Li.lin([By.Block.cost(Cd0.Code.app{d, fa, x}, fe, nw, kf, By.Code.cost(Cd0.Code.app{d, fa, x}, 1n, 2n, fe, kf, False{}), By.Code.cost(Cd0.Code.app{d, fa, x}, 2n, 3n, fe, kf, False{}), By.Code.cost(Cd0.Code.app{d, fa, x}, 5n, 5n, fe, kf, False{})), M],
          [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{5200n}}, Li.Ex.v{1n}}], Li.Ex.k{5200n}, Li.Ex.v{1n}, {==}, (hbf0, {==}))
      (block.fun.own(w, Fa.Place.fn(o, u), m_fl, Fl.Code.app{d, Fa.Atom.flat(fenv, fa), Fa.Atom.flat(fenv, x)}, M, hw,
        +senv => +k => +n_loc => +hsenv => _ => +hk => +hnl4 => +r => hr =>
          ins.app.le(d, Sl.Atom.exp(senv, Fa.Atom.flat(fenv, fa)), Sl.Atom.exp(senv, Fa.Atom.flat(fenv, x)), k, n_loc, r, M,
            atom.exp.s1(senv, Fa.Atom.flat(fenv, fa), hsenv), atom.exp.s1(senv, Fa.Atom.flat(fenv, x), hsenv), hk,
            Li.lin([n_loc, M], [Li.Hy{16n, Li.Ex.v{0n}, Li.Ex.k{4n}}, Li.Hy{1n, Li.Ex.k{5200n}, Li.Ex.v{1n}}],
              Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}}, Li.Ex.v{1n}, {==}, (hnl4, (h5200, {==}))), hr), h5200), hbs)
    case Cd0.Code.con{+a, +b, +c1} hs0 hbf0 ih0:
      child.block.con1(c1, a, b, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, hbf0, ih0)
    case Cd0.Code.ret{+x0} hs0 hbf0 ih0:
      child.block.gen(Cd0.Code.ret{x0}, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, {==}, hbf0, ih0)
    case Cd0.Code.lit{+x0} hs0 hbf0 ih0:
      child.block.gen(Cd0.Code.lit{x0}, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, {==}, hbf0, ih0)
    case Cd0.Code.eval{+x0} hs0 hbf0 ih0:
      child.block.gen(Cd0.Code.eval{x0}, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, {==}, hbf0, ih0)
    case Cd0.Code.call{+x0, +x1} hs0 hbf0 ih0:
      child.block.gen(Cd0.Code.call{x0, x1}, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, {==}, hbf0, ih0)
    case Cd0.Code.jump{+x0} hs0 hbf0 ih0:
      child.block.gen(Cd0.Code.jump{x0}, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, {==}, hbf0, ih0)
    case Cd0.Code.push{+x0, +x1, +x2} hs0 hbf0 ih0:
      child.block.gen(Cd0.Code.push{x0, x1, x2}, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, {==}, hbf0, ih0)
    case Cd0.Code.tup{+x0, +x1, +x2, +x3} hs0 hbf0 ih0:
      child.block.gen(Cd0.Code.tup{x0, x1, x2, x3}, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, {==}, hbf0, ih0)
    case Cd0.Code.clo{+x0, +x1, +x2, +x3} hs0 hbf0 ih0:
      child.block.gen(Cd0.Code.clo{x0, x1, x2, x3}, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, {==}, hbf0, ih0)
    case Cd0.Code.exp{+x0, +x1, +x2} hs0 hbf0 ih0:
      child.block.gen(Cd0.Code.exp{x0, x1, x2}, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, {==}, hbf0, ih0)
    case Cd0.Code.pap{+x0, +x1, +x2, +x3} hs0 hbf0 ih0:
      child.block.gen(Cd0.Code.pap{x0, x1, x2, x3}, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, {==}, hbf0, ih0)
    case Cd0.Code.open{+x0, +x1} hs0 hbf0 ih0:
      child.block.gen(Cd0.Code.open{x0, x1}, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, {==}, hbf0, ih0)
    case Cd0.Code.split{+x0, +x1, +x2} hs0 hbf0 ih0:
      child.block.gen(Cd0.Code.split{x0, x1, x2}, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, {==}, hbf0, ih0)
    case Cd0.Code.unpair{+x0, +x1} hs0 hbf0 ih0:
      child.block.gen(Cd0.Code.unpair{x0, x1}, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, {==}, hbf0, ih0)
    case Cd0.Code.data{+x0, +x1} hs0 hbf0 ih0:
      child.block.gen(Cd0.Code.data{x0, x1}, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, {==}, hbf0, ih0)
    case Cd0.Code.mat{+x0, +x1, +x2, +x3} hs0 hbf0 ih0:
      child.block.gen(Cd0.Code.mat{x0, x1, x2, x3}, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, {==}, hbf0, ih0)
    case Cd0.Code.case{+x0, +x1, +x2, +x3, +x4} hs0 hbf0 ih0:
      child.block.gen(Cd0.Code.case{x0, x1, x2, x3, x4}, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, {==}, hbf0, ih0)
    case Cd0.Code.rfl{+x0, +x1} hs0 hbf0 ih0:
      child.block.gen(Cd0.Code.rfl{x0, x1}, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, {==}, hbf0, ih0)
    case Cd0.Code.cut{+x0, +x1} hs0 hbf0 ih0:
      child.block.gen(Cd0.Code.cut{x0, x1}, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, {==}, hbf0, ih0)
    case Cd0.Code.more{+x0, +x1, +x2} hs0 hbf0 ih0:
      child.block.gen(Cd0.Code.more{x0, x1, x2}, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, {==}, hbf0, ih0)
    case Cd0.Code.stuck{} hs0 hbf0 ih0:
      child.block.gen(Cd0.Code.stuck{}, o, w, fenv, fe, m_fl, bs, u, nw, kf, M, hw, hs0, hfe, hbs, {==}, hbf0, ih0)

def flat.block.kids(r: Fa.Flat, +o: Fa.Place, +w: Fl.Way, +n: Nat, next: Nt.Fn -> List<&2, Fl.Block> -> Nat -> Fa.Flat, +M: Nat,
  h1: BlocksLe(Con{Fl.Block{Fa.Place.fn(o, Flat.u(r)), w, n, Flat.c(r)}, Flat.bs(r)}, M),
  hnext: @+f: Nt.Fn -> @+bs: List<&2, Fl.Block> -> @+u: Nat -> BlocksLe(bs, M) -> BlocksLe(Flat.bs(next(f, bs, u)), M)) ->
  BlocksLe(Flat.bs(Fa.Flat.block(r, o, w, n, next)), M):
  match r h1:
    case Fa.Flat{+c, +bs, +u} h10:
      hnext(Fa.Place.fn(o, u), Con{Fl.Block{Fa.Place.fn(o, u), w, n, c}, bs}, 1n+u, h10)

def flat.hold.kids(cas: List<&2, Fl.Atom>, +w_val: Fl.Val, +op: Fl.Op, +n_fl: Nat, rest: Fl.Atom -> Nat -> Fa.Flat, +M: Nat,
  h0: BlocksLe(Flat.bs(rest(Fl.Atom.imm{w_val}, n_fl)), M),
  h1: BlocksLe(Flat.bs(rest(Fl.Atom.loc{n_fl}, 1n+n_fl)), M)) ->
  BlocksLe(Flat.bs(Fa.Flat.hold(cas, w_val, op, n_fl, rest)), M):
  match cas:
    case Nil{}:
      h0
    case Con{_, _}:
      %Equal.sym(List<&2, Fl.Block>, Flat.bs(Fa.Flat.with(rest(Fl.Atom.loc{n_fl}, 1n+n_fl), c => Fl.Code.op{op, c})), Flat.bs(rest(Fl.Atom.loc{n_fl}, 1n+n_fl)), flat.with.bs(rest(Fl.Atom.loc{n_fl}, 1n+n_fl), c => Fl.Code.op{op, c})) : BlocksLe(_, M)
      h1

def apart.kids(x: Fl.Atom, +bs: List<&2, Fl.Block>, +u: Nat, r: Unit -> Fa.Flat, +M: Nat,
  hbs: BlocksLe(bs, M), hr: BlocksLe(Flat.bs(r(Unit{})), M)) -> BlocksLe(Flat.bs(Fa.Flat.apart(x, bs, u, r)), M):
  match x:
    case Fl.Atom.loc{_}:
      hr
    case Fl.Atom.imm{_}:
      hbs

def test.kids(x: Fl.Atom, ok: Fl.Val -> Bool, +bs: List<&2, Fl.Block>, +u: Nat, r: Unit -> Fa.Flat, f: Fl.Code -> Fl.Code, +M: Nat,
  hbs: BlocksLe(bs, M), hr: BlocksLe(Flat.bs(r(Unit{})), M)) -> BlocksLe(Flat.bs(Fa.Flat.test(x, ok, bs, u, r, f)), M):
  match x:
    case Fl.Atom.loc{_}:
      %Equal.sym(List<&2, Fl.Block>, Flat.bs(Fa.Flat.with(r(Unit{}), f)), Flat.bs(r(Unit{})), flat.with.bs(r(Unit{}), f)) : BlocksLe(_, M)
      hr
    case Fl.Atom.imm{+v}:
      flat.if.kids(ok(v), r, z => Fa.Flat.stuck(bs, u), M, hr, hbs)

def push.kids(cap: Fa.Caps, +o: Fa.Place, +f: Cd0.Code, +d: Cd0.Code, +fenv: Fa.Env(), +kenv: List<&2, By.Know>, +fe: List<&2, By.Know>, +n_fl: Nat, +bs: List<&2, Fl.Block>, +u: Nat, +M: Nat,
  hs_f: By.Slim(f), hma: MatchAtoms(CapsEnv(cap), fe), hbs: BlocksLe(bs, M),
  hbf: Le(Nat.add(By.Block.cost(f, fe, 2n, 6n, By.Code.cost(f, 1n, 2n, fe, 6n, False{}), By.Code.cost(f, 2n, 3n, fe, 6n, False{}), By.Code.cost(f, 5n, 5n, fe, 6n, False{})), 5200n), M),
  ih_f: @+cenv: List<&2, Fl.Atom> -> @+nf: Nat -> @+M2: Nat -> MatchEnv(Fa.Env.of(cenv), fe) -> Le(Nat.add(By.Code.cost(f, 1n, 2n, fe, 6n, False{}), 5200n), M2) -> BlocksLe(bs, M2) -> BlocksLe(Flat.bs(Fa.Code.flat(f, o, Fa.Env.of(cenv), nf, bs, u)), M2),
  ih_d: @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> BlocksLe(bs2, M) -> BlocksLe(Flat.bs(Fa.Code.flat(d, o, fenv, n_fl, bs2, u2)), M)) ->
  BlocksLe(Flat.bs(Fa.Flat.push(cap, o, as2 => n2 => Fa.Code.flat(f, o, Fa.Env.of(as2), n2, bs, u), bs2 => u2 => Fa.Code.flat(d, o, fenv, n_fl, bs2, u2))), M):
  match cap hma:
    case Fa.Caps{+cas, +cenv} hma0:
      +nf = Nat.add(1n, List.length(&2, Fl.Atom, cas))
      +hfe = match.env.of(cenv, fe, hma0)
      flat.block.kids(Fa.Code.flat(f, o, Fa.Env.of(cenv), nf, bs, u), o, Fl.Way.frame{}, nf,
        fn_f => bs2 => u2 => Fa.Flat.with(Fa.Code.flat(d, o, fenv, n_fl, bs2, u2), c => Fl.Code.push{fn_f, cas, c}), M,
        child.block.ok(f, o, Fl.Way.frame{}, Fa.Env.of(cenv), fe, nf, bs, u, 2n, 6n, M, Unit{}, hs_f, hfe, hbs, hbf,
          +M2 => hM2 => hbs2 => ih_f(cenv, nf, M2, hfe, hM2, hbs2)),
        +fn_f => +bs2 => +u2 => hbs2 =>
          (%Equal.sym(List<&2, Fl.Block>, Flat.bs(Fa.Flat.with(Fa.Code.flat(d, o, fenv, n_fl, bs2, u2), c => Fl.Code.push{fn_f, cas, c})), Flat.bs(Fa.Code.flat(d, o, fenv, n_fl, bs2, u2)),
            flat.with.bs(Fa.Code.flat(d, o, fenv, n_fl, bs2, u2), c => Fl.Code.push{fn_f, cas, c})) : BlocksLe(_, M);
           ih_d(bs2, u2, hbs2)))

def clo.hold.kids(cas: List<&2, Fl.Atom>, +cn: Nat, +w_val: Fl.Val, +op: Fl.Op, +o: Fa.Place, +d: Cd0.Code, +fenv: Fa.Env(), +kenv: List<&2, By.Know>, +n_fl: Nat, +bs2: List<&2, Fl.Block>, +u2: Nat, +kk: Nat, +late: Bool, +M: Nat,
  elen: {List.length(&2, Fl.Atom, cas) == cn : Nat},
  henv: MatchEnv(fenv, kenv),
  hcd: Le(Nat.add(By.Code.cost(d, 1n, 2n, By.Env.with(kenv, [By.Hold.know(cn, 1n)]), kk, By.Hold.late(cn, late)), 5200n), M),
  ih_d: @+fenv2: Fa.Env() -> @+kenv2: List<&2, By.Know> -> @+n_fl2: Nat -> @+late2: Bool ->
    MatchEnv(fenv2, kenv2) -> Le(Nat.add(By.Code.cost(d, 1n, 2n, kenv2, kk, late2), 5200n), M) ->
    BlocksLe(Flat.bs(Fa.Code.flat(d, o, fenv2, n_fl2, bs2, u2)), M)) ->
  BlocksLe(Flat.bs(Fa.Flat.hold(cas, w_val, op, n_fl, a => n2 => Fa.Code.flat(d, o, Fa.Env.push(fenv, Fa.Sym.atom{a}), n2, bs2, u2))), M):
  match cas elen hcd:
    case Nil{} e0 hcd0:
      +hcd1 : Le(Nat.add(By.Code.cost(d, 1n, 2n, By.Env.with(kenv, [By.Know.imm{}]), kk, late), 5200n), M) =
        (%Equal.sym(Nat, 0n, cn, e0) : Le(Nat.add(By.Code.cost(d, 1n, 2n, By.Env.with(kenv, [By.Hold.know(_, 1n)]), kk, By.Hold.late(_, late)), 5200n), M); hcd0)
      ih_d(Fa.Env.push(fenv, Fa.Sym.atom{Fl.Atom.imm{w_val}}), By.Env.with(kenv, [By.Know.imm{}]), n_fl, late,
        match.env.push(fenv, kenv, Fa.Sym.atom{Fl.Atom.imm{w_val}}, By.Know.imm{}, henv, Unit{}), hcd1)
    case Con{_, +crest} e1 hcd0:
      +m0 = List.length(&2, Fl.Atom, crest)
      +hcd1 : Le(Nat.add(By.Code.cost(d, 1n, 2n, By.Env.with(kenv, [By.Know.loc(1n)]), kk, True{}), 5200n), M) =
        (%Equal.sym(Nat, 1n+m0, cn, e1) : Le(Nat.add(By.Code.cost(d, 1n, 2n, By.Env.with(kenv, [By.Hold.know(_, 1n)]), kk, By.Hold.late(_, late)), 5200n), M); hcd0)
      +rf = Fa.Code.flat(d, o, Fa.Env.push(fenv, Fa.Sym.atom{Fl.Atom.loc{n_fl}}), 1n+n_fl, bs2, u2)
      %Equal.sym(List<&2, Fl.Block>, Flat.bs(Fa.Flat.with(rf, c => Fl.Code.op{op, c})), Flat.bs(rf), flat.with.bs(rf, c => Fl.Code.op{op, c})) : BlocksLe(_, M)
      ih_d(Fa.Env.push(fenv, Fa.Sym.atom{Fl.Atom.loc{n_fl}}), By.Env.with(kenv, [By.Know.loc(1n)]), 1n+n_fl, True{},
        match.env.push(fenv, kenv, Fa.Sym.atom{Fl.Atom.loc{n_fl}}, By.Know.loc(1n), henv, Unit{}), hcd1)

def clo.kids(cap: Fa.Caps, +o: Fa.Place, +q: Bool, +f: Cd0.Code, +d: Cd0.Code, +fenv: Fa.Env(), +kenv: List<&2, By.Know>, +fe: List<&2, By.Know>, +cn: Nat, +n_fl: Nat, +bs: List<&2, Fl.Block>, +u: Nat, +kk: Nat, +late: Bool, +M: Nat,
  hs_f: By.Slim(f), henv: MatchEnv(fenv, kenv),
  hcap: K.P2({List.length(&2, Fl.Atom, CapsAs(cap)) == cn : Nat}, MatchAtoms(CapsEnv(cap), fe)),
  hbs: BlocksLe(bs, M),
  hbf: Le(Nat.add(By.Block.cost(f, fe, By.Fun.words(q), 2n, By.Code.cost(f, 1n, 2n, fe, 2n, False{}), By.Code.cost(f, 2n, 3n, fe, 2n, False{}), By.Code.cost(f, 5n, 5n, fe, 2n, False{})), 5200n), M),
  hcd: Le(Nat.add(By.Code.cost(d, 1n, 2n, By.Env.with(kenv, [By.Hold.know(cn, 1n)]), kk, By.Hold.late(cn, late)), 5200n), M),
  ih_f: @+cenv: List<&2, Fl.Atom> -> @+m: Nat -> @+M2: Nat -> MatchEnv(Fa.Env.of(cenv), fe) -> Le(Nat.add(By.Code.cost(f, 1n, 2n, fe, 2n, False{}), 5200n), M2) -> BlocksLe(bs, M2) -> BlocksLe(Flat.bs(Fa.Code.flat(f, o, Fa.Env.of(cenv), m, bs, u)), M2),
  ih_d: @+fenv2: Fa.Env() -> @+kenv2: List<&2, By.Know> -> @+n_fl2: Nat -> @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> @+late2: Bool ->
    MatchEnv(fenv2, kenv2) -> BlocksLe(bs2, M) -> Le(Nat.add(By.Code.cost(d, 1n, 2n, kenv2, kk, late2), 5200n), M) ->
    BlocksLe(Flat.bs(Fa.Code.flat(d, o, fenv2, n_fl2, bs2, u2)), M)) ->
  BlocksLe(Flat.bs(Fa.Flat.clo(cap, o, q, n_fl, as2 => n2 => Fa.Code.flat(f, o, Fa.Env.of(as2), n2, bs, u), bs2 => u2 => a => n2 => Fa.Code.flat(d, o, Fa.Env.push(fenv, Fa.Sym.atom{a}), n2, bs2, u2))), M):
  match cap hcap:
    case Fa.Caps{+cas, +cenv} hp:
      (elen, hma0) = hp
      +m = Nat.add(1n, List.length(&2, Fl.Atom, cas))
      +hfe = match.env.of(cenv, fe, hma0)
      flat.block.kids(Fa.Code.flat(f, o, Fa.Env.of(cenv), m, bs, u), o, Fl.Way.fun{q}, m,
        +fn_f => bs2 => u2 => Fa.Flat.hold(cas, Fl.Val.fun{fn_f, Fl.Val.nil{}}, Fl.Op.fun{fn_f, cas}, n_fl, a => n2 => Fa.Code.flat(d, o, Fa.Env.push(fenv, Fa.Sym.atom{a}), n2, bs2, u2)), M,
        child.block.ok(f, o, Fl.Way.fun{q}, Fa.Env.of(cenv), fe, m, bs, u, By.Fun.words(q), 2n, M, Unit{}, hs_f, hfe, hbs, hbf,
          +M2 => hM2 => hbs2 => ih_f(cenv, m, M2, hfe, hM2, hbs2)),
        +fn_f => +bs2 => +u2 => hbs2 =>
          clo.hold.kids(cas, cn, Fl.Val.fun{fn_f, Fl.Val.nil{}}, Fl.Op.fun{fn_f, cas}, o, d, fenv, kenv, n_fl, bs2, u2, kk, late, M, elen, henv, hcd,
            +fenv2 => +kenv2 => +n_fl2 => +late2 => henv2 => hcd2 => ih_d(fenv2, kenv2, n_fl2, bs2, u2, late2, henv2, hbs2, hcd2)))

def exp.kids(cap: Fa.Caps, +o: Fa.Place, +f: Cd0.Code, +d: Cd0.Code, +fenv: Fa.Env(), +kenv: List<&2, By.Know>, +fe: List<&2, By.Know>, +cn: Nat, +n_fl: Nat, +bs: List<&2, Fl.Block>, +u: Nat, +kk: Nat, +late: Bool, +M: Nat,
  hs_f: By.Slim(f), henv: MatchEnv(fenv, kenv),
  hcap: K.P2({List.length(&2, Fl.Atom, CapsAs(cap)) == cn : Nat}, MatchAtoms(CapsEnv(cap), fe)),
  hbs: BlocksLe(bs, M),
  hbf: Le(Nat.add(By.Block.cost(f, fe, 2n, 2n, By.Code.cost(f, 1n, 2n, fe, 2n, False{}), By.Code.cost(f, 2n, 3n, fe, 2n, False{}), By.Code.cost(f, 5n, 5n, fe, 2n, False{})), 5200n), M),
  hcd: Le(Nat.add(By.Code.cost(d, 1n, 2n, By.Env.with(kenv, [By.Hold.know(cn, 1n)]), kk, By.Hold.late(cn, late)), 5200n), M),
  ih_f: @+cenv: List<&2, Fl.Atom> -> @+m: Nat -> @+M2: Nat -> MatchEnv(Fa.Env.of(cenv), fe) -> Le(Nat.add(By.Code.cost(f, 1n, 2n, fe, 2n, False{}), 5200n), M2) -> BlocksLe(bs, M2) -> BlocksLe(Flat.bs(Fa.Code.flat(f, o, Fa.Env.of(cenv), m, bs, u)), M2),
  ih_d: @+fenv2: Fa.Env() -> @+kenv2: List<&2, By.Know> -> @+n_fl2: Nat -> @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> @+late2: Bool ->
    MatchEnv(fenv2, kenv2) -> BlocksLe(bs2, M) -> Le(Nat.add(By.Code.cost(d, 1n, 2n, kenv2, kk, late2), 5200n), M) ->
    BlocksLe(Flat.bs(Fa.Code.flat(d, o, fenv2, n_fl2, bs2, u2)), M)) ->
  BlocksLe(Flat.bs(Fa.Flat.exp(cap, o, n_fl, as2 => n2 => Fa.Code.flat(f, o, Fa.Env.of(as2), n2, bs, u), bs2 => u2 => a => n2 => Fa.Code.flat(d, o, Fa.Env.push(fenv, Fa.Sym.atom{a}), n2, bs2, u2))), M):
  match cap hcap:
    case Fa.Caps{+cas, +cenv} hp:
      (elen, hma0) = hp
      +m = List.length(&2, Fl.Atom, cas)
      +hfe = match.env.of(cenv, fe, hma0)
      flat.block.kids(Fa.Code.flat(f, o, Fa.Env.of(cenv), m, bs, u), o, Fl.Way.exp{}, m,
        +fn_f => bs2 => u2 => Fa.Flat.hold(cas, Fl.Val.exp{fn_f, Fl.Val.nil{}}, Fl.Op.exp{fn_f, cas}, n_fl, a => n2 => Fa.Code.flat(d, o, Fa.Env.push(fenv, Fa.Sym.atom{a}), n2, bs2, u2)), M,
        child.block.ok(f, o, Fl.Way.exp{}, Fa.Env.of(cenv), fe, m, bs, u, 2n, 2n, M, Unit{}, hs_f, hfe, hbs, hbf,
          +M2 => hM2 => hbs2 => ih_f(cenv, m, M2, hfe, hM2, hbs2)),
        +fn_f => +bs2 => +u2 => hbs2 =>
          clo.hold.kids(cas, cn, Fl.Val.exp{fn_f, Fl.Val.nil{}}, Fl.Op.exp{fn_f, cas}, o, d, fenv, kenv, n_fl, bs2, u2, kk, late, M, elen, henv, hcd,
            +fenv2 => +kenv2 => +n_fl2 => +late2 => henv2 => hcd2 => ih_d(fenv2, kenv2, n_fl2, bs2, u2, late2, henv2, hbs2, hcd2)))

def open.kids.atom(+a0: Fl.Atom, +w: Nat, +d: Cd0.Code, +o: Fa.Place, +fenv: Fa.Env(), +kenv: List<&2, By.Know>, +n_fl: Nat, +bs: List<&2, Fl.Block>, +u: Nat, +kk: Nat, +late: Bool, +M: Nat,
  henv: MatchEnv(fenv, kenv),
  hM0: Le(Nat.add(Nat.add(16n, Nat.add(By.Late(late, 1n, 2n), Nat.add(Nat.mul(2n, w), By.Code.cost(d, 1n, 2n, By.Env.with(kenv, [By.Know.loc(1n), By.Know.loc(1n)]), kk, False{})))), 5200n), M),
  ih_d: @+fenv2: Fa.Env() -> @+kenv2: List<&2, By.Know> -> @+n_fl2: Nat -> @+late2: Bool ->
    MatchEnv(fenv2, kenv2) -> Le(Nat.add(By.Code.cost(d, 1n, 2n, kenv2, kk, late2), 5200n), M) ->
    BlocksLe(Flat.bs(Fa.Code.flat(d, o, fenv2, n_fl2, bs, u)), M)) ->
  BlocksLe(Flat.bs(Fa.Flat.with(Fa.Code.flat(d, o, Fa.Env.push(Fa.Env.push(fenv, Fa.Sym.atom{Fl.Atom.loc{n_fl}}), Fa.Sym.atom{Fl.Atom.loc{1n+n_fl}}), 2n+n_fl, bs, u), c3 => Fl.Code.open{a0, c3})), M):
  +fenv2 = Fa.Env.push(Fa.Env.push(fenv, Fa.Sym.atom{Fl.Atom.loc{n_fl}}), Fa.Sym.atom{Fl.Atom.loc{1n+n_fl}})
  +rf = Fa.Code.flat(d, o, fenv2, 2n+n_fl, bs, u)
  %Equal.sym(List<&2, Fl.Block>, Flat.bs(Fa.Flat.with(rf, c3 => Fl.Code.open{a0, c3})), Flat.bs(rf), flat.with.bs(rf, c3 => Fl.Code.open{a0, c3})) : BlocksLe(_, M)
  ih_d(fenv2, By.Env.with(kenv, [By.Know.loc(1n), By.Know.loc(1n)]), 2n+n_fl, False{},
    match.env.push2(fenv, kenv, Fa.Sym.atom{Fl.Atom.loc{n_fl}}, Fa.Sym.atom{Fl.Atom.loc{1n+n_fl}}, By.Know.loc(1n), By.Know.loc(1n), henv, Unit{}, Unit{}),
    Li.lin([By.Late(late, 1n, 2n), w, By.Code.cost(d, 1n, 2n, By.Env.with(kenv, [By.Know.loc(1n), By.Know.loc(1n)]), kk, False{}), M],
      [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.v{2n}}}}, Li.Ex.k{5200n}}, Li.Ex.v{3n}}],
      Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{5200n}}, Li.Ex.v{3n}, {==}, (hM0, {==})))

def open.kids(s: Fa.Sym, ka: By.Know, +d: Cd0.Code, +o: Fa.Place, +fenv: Fa.Env(), +kenv: List<&2, By.Know>, +n_fl: Nat, +bs: List<&2, Fl.Block>, +u: Nat, +kk: Nat, +late: Bool, +M: Nat,
  hsk: MatchSym(s, ka), henv: MatchEnv(fenv, kenv),
  hM: Le(Nat.add(By.Open.cost(ka, 1n, 2n, late, x => y => l => By.Code.cost(d, 1n, 2n, By.Env.with(kenv, [x, y]), kk, l)), 5200n), M),
  ih_d: @+fenv2: Fa.Env() -> @+kenv2: List<&2, By.Know> -> @+n_fl2: Nat -> @+late2: Bool ->
    MatchEnv(fenv2, kenv2) -> Le(Nat.add(By.Code.cost(d, 1n, 2n, kenv2, kk, late2), 5200n), M) ->
    BlocksLe(Flat.bs(Fa.Code.flat(d, o, fenv2, n_fl2, bs, u)), M)) ->
  BlocksLe(Flat.bs(Fa.Flat.open(s, n_fl, x => y => n2 => Fa.Code.flat(d, o, Fa.Env.push(Fa.Env.push(fenv, x), y), n2, bs, u))), M):
  match s ka hsk hM:
    case Fa.Sym.list{_, +sx, +sy} By.Know.list{+kx, +ky} hp hM0:
      (hx, hy) = hp
      ih_d(Fa.Env.push(Fa.Env.push(fenv, sx), sy), By.Env.with(kenv, [kx, ky]), n_fl, late,
        match.env.push2(fenv, kenv, sx, sy, kx, ky, henv, hx, hy), hM0)
    case Fa.Sym.list{+i, +sx, +sy} By.Know.at{_} h0 _:
      Empty.absurd(BlocksLe(Flat.bs(Fa.Flat.open(Fa.Sym.list{i, sx, sy}, n_fl, x => y => n2 => Fa.Code.flat(d, o, Fa.Env.push(Fa.Env.push(fenv, x), y), n2, bs, u))), M), h0)
    case Fa.Sym.list{+i, +sx, +sy} By.Know.lab{} h0 _:
      Empty.absurd(BlocksLe(Flat.bs(Fa.Flat.open(Fa.Sym.list{i, sx, sy}, n_fl, x => y => n2 => Fa.Code.flat(d, o, Fa.Env.push(Fa.Env.push(fenv, x), y), n2, bs, u))), M), h0)
    case Fa.Sym.list{+i, +sx, +sy} By.Know.nil{} h0 _:
      Empty.absurd(BlocksLe(Flat.bs(Fa.Flat.open(Fa.Sym.list{i, sx, sy}, n_fl, x => y => n2 => Fa.Code.flat(d, o, Fa.Env.push(Fa.Env.push(fenv, x), y), n2, bs, u))), M), h0)
    case Fa.Sym.list{+i, +sx, +sy} By.Know.imm{} h0 _:
      Empty.absurd(BlocksLe(Flat.bs(Fa.Flat.open(Fa.Sym.list{i, sx, sy}, n_fl, x => y => n2 => Fa.Code.flat(d, o, Fa.Env.push(Fa.Env.push(fenv, x), y), n2, bs, u))), M), h0)
    case Fa.Sym.atom{+a0} By.Know.list{_, _} h0 _:
      Empty.absurd(BlocksLe(Flat.bs(Fa.Flat.open(Fa.Sym.atom{a0}, n_fl, x => y => n2 => Fa.Code.flat(d, o, Fa.Env.push(Fa.Env.push(fenv, x), y), n2, bs, u))), M), h0)
    case Fa.Sym.atom{+a0} By.Know.at{+w} _ hM0:
      open.kids.atom(a0, w, d, o, fenv, kenv, n_fl, bs, u, kk, late, M, henv, hM0, ih_d)
    case Fa.Sym.atom{+a0} By.Know.lab{} _ hM0:
      open.kids.atom(a0, 8n, d, o, fenv, kenv, n_fl, bs, u, kk, late, M, henv, hM0, ih_d)
    case Fa.Sym.atom{+a0} By.Know.nil{} _ hM0:
      open.kids.atom(a0, 8n, d, o, fenv, kenv, n_fl, bs, u, kk, late, M, henv, hM0, ih_d)
    case Fa.Sym.atom{+a0} By.Know.imm{} _ hM0:
      open.kids.atom(a0, 8n, d, o, fenv, kenv, n_fl, bs, u, kk, late, M, henv, hM0, ih_d)

def mat.kids.loc(+idx: Nat, +w: Nat, +j: List<&2, Word(8n)>, +h: Cd0.Code, +m: Cd0.Code, +o: Fa.Place, +fenv: Fa.Env(), +kenv: List<&2, By.Know>, +n_fl: Nat, +bs: List<&2, Fl.Block>, +u: Nat, +kk: Nat, +late: Bool, +M: Nat,
  +hM1: Le(Nat.add(Nat.add(25n, Nat.add(By.Late(late, 1n, 2n), Nat.add(Nat.mul(2n, w), Nat.add(By.Code.cost(h, 1n, 2n, kenv, kk, late), By.Code.cost(m, 1n, 2n, kenv, kk, late))))), 5200n), M),
  ih_h: Le(Nat.add(By.Code.cost(h, 1n, 2n, kenv, kk, late), 5200n), M) -> BlocksLe(Flat.bs(Fa.Code.flat(h, o, fenv, n_fl, bs, u)), M),
  ih_m: @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> BlocksLe(bs2, M) -> Le(Nat.add(By.Code.cost(m, 1n, 2n, kenv, kk, late), 5200n), M) -> BlocksLe(Flat.bs(Fa.Code.flat(m, o, fenv, n_fl, bs2, u2)), M)) ->
  BlocksLe(Flat.bs(Fa.Flat.or(Fa.Code.flat(h, o, fenv, n_fl, bs, u), bs2 => u2 => Fa.Code.flat(m, o, fenv, n_fl, bs2, u2), ch => cm => Fl.Code.mat{Fl.Atom.loc{idx}, j, ch, cm})), M):
  +ch = By.Code.cost(h, 1n, 2n, kenv, kk, late)
  +cm = By.Code.cost(m, 1n, 2n, kenv, kk, late)
  +hMh : Le(Nat.add(ch, 5200n), M) =
    Li.lin([By.Late(late, 1n, 2n), w, ch, cm, M],
      [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}}, Li.Ex.k{5200n}}, Li.Ex.v{4n}}],
      Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{5200n}}, Li.Ex.v{4n}, {==}, (hM1, {==}))
  +hMm : Le(Nat.add(cm, 5200n), M) =
    Li.lin([By.Late(late, 1n, 2n), w, ch, cm, M],
      [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}}, Li.Ex.k{5200n}}, Li.Ex.v{4n}}],
      Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{5200n}}, Li.Ex.v{4n}, {==}, (hM1, {==}))
  flat.or.kids(Fa.Code.flat(h, o, fenv, n_fl, bs, u), bs2 => u2 => Fa.Code.flat(m, o, fenv, n_fl, bs2, u2), fch => fcm => Fl.Code.mat{Fl.Atom.loc{idx}, j, fch, fcm}, M,
    ih_h(hMh), +bs2 => +u2 => hbs2 => ih_m(bs2, u2, hbs2, hMm))

def mat.kids(x: Fl.Atom, ka: By.Know, +j: List<&2, Word(8n)>, +h: Cd0.Code, +m: Cd0.Code, +o: Fa.Place, +fenv: Fa.Env(), +kenv: List<&2, By.Know>, +n_fl: Nat, +bs: List<&2, Fl.Block>, +u: Nat, +kk: Nat, +late: Bool, +M: Nat,
  hxa: MatchAt(x, ka),
  hbs: BlocksLe(bs, M),
  hM0: Le(Nat.add(By.Mat.cost(ka, 1n, 2n, late, By.Code.cost(h, 1n, 2n, kenv, kk, late), By.Code.cost(m, 1n, 2n, kenv, kk, late)), 5200n), M),
  ih_h: Le(Nat.add(By.Code.cost(h, 1n, 2n, kenv, kk, late), 5200n), M) -> BlocksLe(Flat.bs(Fa.Code.flat(h, o, fenv, n_fl, bs, u)), M),
  ih_m: @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> BlocksLe(bs2, M) -> Le(Nat.add(By.Code.cost(m, 1n, 2n, kenv, kk, late), 5200n), M) -> BlocksLe(Flat.bs(Fa.Code.flat(m, o, fenv, n_fl, bs2, u2)), M)) ->
  BlocksLe(Flat.bs(Fa.Flat.mat(x, j, bs, u, z => Fa.Code.flat(h, o, fenv, n_fl, bs, u), z => Fa.Code.flat(m, o, fenv, n_fl, bs, u),
    z => Fa.Flat.or(Fa.Code.flat(h, o, fenv, n_fl, bs, u), bs2 => u2 => Fa.Code.flat(m, o, fenv, n_fl, bs2, u2), ch => cm => Fl.Code.mat{x, j, ch, cm}))), M):
  match x ka hxa hM0:
    case Fl.Atom.imm{Fl.Val.lab{+j2}} By.Know.lab{} _ +hM1:
      +ch = By.Code.cost(h, 1n, 2n, kenv, kk, late)
      +cm = By.Code.cost(m, 1n, 2n, kenv, kk, late)
      +hMh : Le(Nat.add(ch, 5200n), M) =
        Li.lin([ch, Nat.max(ch, cm), M], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{5200n}}, Li.Ex.v{2n}}],
          Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{5200n}}, Li.Ex.v{2n}, {==}, (le.max.l(ch, cm), (hM1, {==})))
      +hMm : Le(Nat.add(cm, 5200n), M) =
        Li.lin([cm, Nat.max(ch, cm), M], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{5200n}}, Li.Ex.v{2n}}],
          Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{5200n}}, Li.Ex.v{2n}, {==}, (le.max.r(ch, cm), (hM1, {==})))
      flat.if.kids(Sd.Name.is_eq(j2, j), z => Fa.Code.flat(h, o, fenv, n_fl, bs, u), z => Fa.Code.flat(m, o, fenv, n_fl, bs, u), M,
        ih_h(hMh), ih_m(bs, u, hbs, hMm))
    case Fl.Atom.imm{Fl.Val.nil{}} By.Know.nil{} _ _:
      hbs
    case Fl.Atom.imm{Fl.Val.lab{+j2}} By.Know.imm{} _ +hM1:
      +ch = By.Code.cost(h, 1n, 2n, kenv, kk, late)
      +cm = By.Code.cost(m, 1n, 2n, kenv, kk, late)
      +hMh : Le(Nat.add(ch, 5200n), M) =
        Li.lin([By.Late(late, 1n, 2n), ch, cm, M],
          [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}}, Li.Ex.k{5200n}}, Li.Ex.v{3n}}],
          Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{5200n}}, Li.Ex.v{3n}, {==}, (hM1, {==}))
      +hMm : Le(Nat.add(cm, 5200n), M) =
        Li.lin([By.Late(late, 1n, 2n), ch, cm, M],
          [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{25n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{16n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}}, Li.Ex.k{5200n}}, Li.Ex.v{3n}}],
          Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{5200n}}, Li.Ex.v{3n}, {==}, (hM1, {==}))
      flat.if.kids(Sd.Name.is_eq(j2, j), z => Fa.Code.flat(h, o, fenv, n_fl, bs, u), z => Fa.Code.flat(m, o, fenv, n_fl, bs, u), M,
        ih_h(hMh), ih_m(bs, u, hbs, hMm))
    case Fl.Atom.imm{Fl.Val.rfl{}} By.Know.imm{} _ _:
      hbs
    case Fl.Atom.imm{Fl.Val.opq{}} By.Know.imm{} _ _:
      hbs
    case Fl.Atom.imm{Fl.Val.nil{}} By.Know.imm{} _ _:
      hbs
    case Fl.Atom.imm{Fl.Val.tup{_, _, _}} By.Know.imm{} _ _:
      hbs
    case Fl.Atom.imm{Fl.Val.ctor{_, _}} By.Know.imm{} _ _:
      hbs
    case Fl.Atom.imm{Fl.Val.odd{_}} By.Know.imm{} _ _:
      hbs
    case Fl.Atom.imm{Fl.Val.nat{_}} By.Know.imm{} _ _:
      hbs
    case Fl.Atom.imm{Fl.Val.u32{_}} By.Know.imm{} _ _:
      hbs
    case Fl.Atom.imm{Fl.Val.word{_, _}} By.Know.imm{} _ _:
      hbs
    case Fl.Atom.imm{Fl.Val.fun{_, _}} By.Know.imm{} _ _:
      hbs
    case Fl.Atom.imm{Fl.Val.exp{_, _}} By.Know.imm{} _ _:
      hbs
    case Fl.Atom.imm{Fl.Val.con{_, _}} By.Know.imm{} _ _:
      hbs
    case Fl.Atom.loc{+idx} By.Know.at{+w} _ hM1:
      mat.kids.loc(idx, w, j, h, m, o, fenv, kenv, n_fl, bs, u, kk, late, M, hM1, ih_h, ih_m)
    case Fl.Atom.loc{+idx} By.Know.list{_, _} _ hM1:
      mat.kids.loc(idx, 2n, j, h, m, o, fenv, kenv, n_fl, bs, u, kk, late, M, hM1, ih_h, ih_m)
    case Fl.Atom.imm{+v} By.Know.at{_} h0 _:
      Empty.absurd(BlocksLe(Flat.bs(Fa.Flat.mat(Fl.Atom.imm{v}, j, bs, u, z => Fa.Code.flat(h, o, fenv, n_fl, bs, u), z => Fa.Code.flat(m, o, fenv, n_fl, bs, u),
        z => Fa.Flat.or(Fa.Code.flat(h, o, fenv, n_fl, bs, u), bs2 => u2 => Fa.Code.flat(m, o, fenv, n_fl, bs2, u2), ch => cm => Fl.Code.mat{Fl.Atom.imm{v}, j, ch, cm}))), M), h0)
    case Fl.Atom.imm{+v} By.Know.list{_, _} h0 _:
      Empty.absurd(BlocksLe(Flat.bs(Fa.Flat.mat(Fl.Atom.imm{v}, j, bs, u, z => Fa.Code.flat(h, o, fenv, n_fl, bs, u), z => Fa.Code.flat(m, o, fenv, n_fl, bs, u),
        z => Fa.Flat.or(Fa.Code.flat(h, o, fenv, n_fl, bs, u), bs2 => u2 => Fa.Code.flat(m, o, fenv, n_fl, bs2, u2), ch => cm => Fl.Code.mat{Fl.Atom.imm{v}, j, ch, cm}))), M), h0)
    case Fl.Atom.imm{+v} By.Know.lab{} h0 _:
      Empty.absurd(BlocksLe(Flat.bs(Fa.Flat.mat(Fl.Atom.imm{v}, j, bs, u, z => Fa.Code.flat(h, o, fenv, n_fl, bs, u), z => Fa.Code.flat(m, o, fenv, n_fl, bs, u),
        z => Fa.Flat.or(Fa.Code.flat(h, o, fenv, n_fl, bs, u), bs2 => u2 => Fa.Code.flat(m, o, fenv, n_fl, bs2, u2), ch => cm => Fl.Code.mat{Fl.Atom.imm{v}, j, ch, cm}))), M), h0)
    case Fl.Atom.imm{+v} By.Know.nil{} h0 _:
      Empty.absurd(BlocksLe(Flat.bs(Fa.Flat.mat(Fl.Atom.imm{v}, j, bs, u, z => Fa.Code.flat(h, o, fenv, n_fl, bs, u), z => Fa.Code.flat(m, o, fenv, n_fl, bs, u),
        z => Fa.Flat.or(Fa.Code.flat(h, o, fenv, n_fl, bs, u), bs2 => u2 => Fa.Code.flat(m, o, fenv, n_fl, bs2, u2), ch => cm => Fl.Code.mat{Fl.Atom.imm{v}, j, ch, cm}))), M), h0)
    case Fl.Atom.loc{+idx} By.Know.lab{} h0 _:
      Empty.absurd(BlocksLe(Flat.bs(Fa.Flat.mat(Fl.Atom.loc{idx}, j, bs, u, z => Fa.Code.flat(h, o, fenv, n_fl, bs, u), z => Fa.Code.flat(m, o, fenv, n_fl, bs, u),
        z => Fa.Flat.or(Fa.Code.flat(h, o, fenv, n_fl, bs, u), bs2 => u2 => Fa.Code.flat(m, o, fenv, n_fl, bs2, u2), ch => cm => Fl.Code.mat{Fl.Atom.loc{idx}, j, ch, cm}))), M), h0)
    case Fl.Atom.loc{+idx} By.Know.nil{} h0 _:
      Empty.absurd(BlocksLe(Flat.bs(Fa.Flat.mat(Fl.Atom.loc{idx}, j, bs, u, z => Fa.Code.flat(h, o, fenv, n_fl, bs, u), z => Fa.Code.flat(m, o, fenv, n_fl, bs, u),
        z => Fa.Flat.or(Fa.Code.flat(h, o, fenv, n_fl, bs, u), bs2 => u2 => Fa.Code.flat(m, o, fenv, n_fl, bs2, u2), ch => cm => Fl.Code.mat{Fl.Atom.loc{idx}, j, ch, cm}))), M), h0)
    case Fl.Atom.loc{+idx} By.Know.imm{} h0 _:
      Empty.absurd(BlocksLe(Flat.bs(Fa.Flat.mat(Fl.Atom.loc{idx}, j, bs, u, z => Fa.Code.flat(h, o, fenv, n_fl, bs, u), z => Fa.Code.flat(m, o, fenv, n_fl, bs, u),
        z => Fa.Flat.or(Fa.Code.flat(h, o, fenv, n_fl, bs, u), bs2 => u2 => Fa.Code.flat(m, o, fenv, n_fl, bs2, u2), ch => cm => Fl.Code.mat{Fl.Atom.loc{idx}, j, ch, cm}))), M), h0)

def more.kids.both(+a0: Fl.Atom, +w: Nat, +h: Cd0.Code, +m: Cd0.Code, +o: Fa.Place, +fenv: Fa.Env(), +kenv: List<&2, By.Know>, +n_fl: Nat, +bs: List<&2, Fl.Block>, +u: Nat, +kk: Nat, +late: Bool, +M: Nat,
  +hM1: Le(Nat.add(Nat.add(13n, Nat.add(w, Nat.add(By.Code.cost(h, 1n, 2n, kenv, kk, late), By.Code.cost(m, 1n, 2n, kenv, kk, late)))), 5200n), M),
  ih_h: Le(Nat.add(By.Code.cost(h, 1n, 2n, kenv, kk, late), 5200n), M) -> BlocksLe(Flat.bs(Fa.Code.flat(h, o, fenv, n_fl, bs, u)), M),
  ih_m: @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> BlocksLe(bs2, M) -> Le(Nat.add(By.Code.cost(m, 1n, 2n, kenv, kk, late), 5200n), M) -> BlocksLe(Flat.bs(Fa.Code.flat(m, o, fenv, n_fl, bs2, u2)), M)) ->
  BlocksLe(Flat.bs(Fa.Flat.or(Fa.Code.flat(h, o, fenv, n_fl, bs, u), bs2 => u2 => Fa.Code.flat(m, o, fenv, n_fl, bs2, u2), ch => cm => Fl.Code.more{a0, ch, cm})), M):
  +ch = By.Code.cost(h, 1n, 2n, kenv, kk, late)
  +cm = By.Code.cost(m, 1n, 2n, kenv, kk, late)
  +hMh : Le(Nat.add(ch, 5200n), M) =
    Li.lin([w, ch, cm, M],
      [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.k{5200n}}, Li.Ex.v{3n}}],
      Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{5200n}}, Li.Ex.v{3n}, {==}, (hM1, {==}))
  +hMm : Le(Nat.add(cm, 5200n), M) =
    Li.lin([w, ch, cm, M],
      [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.k{5200n}}, Li.Ex.v{3n}}],
      Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{5200n}}, Li.Ex.v{3n}, {==}, (hM1, {==}))
  flat.or.kids(Fa.Code.flat(h, o, fenv, n_fl, bs, u), bs2 => u2 => Fa.Code.flat(m, o, fenv, n_fl, bs2, u2), fch => fcm => Fl.Code.more{a0, fch, fcm}, M,
    ih_h(hMh), +bs2 => +u2 => hbs2 => ih_m(bs2, u2, hbs2, hMm))

def more.kids(s: Fa.Sym, ka: By.Know, +h: Cd0.Code, +m: Cd0.Code, +o: Fa.Place, +fenv: Fa.Env(), +kenv: List<&2, By.Know>, +n_fl: Nat, +bs: List<&2, Fl.Block>, +u: Nat, +kk: Nat, +late: Bool, +M: Nat,
  hsk: MatchSym(s, ka), hbs: BlocksLe(bs, M),
  hM0: Le(Nat.add(By.More.cost(ka, 1n, By.Code.cost(h, 1n, 2n, kenv, kk, late), By.Code.cost(m, 1n, 2n, kenv, kk, late)), 5200n), M),
  ih_h: Le(Nat.add(By.Code.cost(h, 1n, 2n, kenv, kk, late), 5200n), M) -> BlocksLe(Flat.bs(Fa.Code.flat(h, o, fenv, n_fl, bs, u)), M),
  ih_m: @+bs2: List<&2, Fl.Block> -> @+u2: Nat -> BlocksLe(bs2, M) -> Le(Nat.add(By.Code.cost(m, 1n, 2n, kenv, kk, late), 5200n), M) -> BlocksLe(Flat.bs(Fa.Code.flat(m, o, fenv, n_fl, bs2, u2)), M)) ->
  BlocksLe(Flat.bs(Fa.Flat.more(s, z => Fa.Code.flat(h, o, fenv, n_fl, bs, u), z => Fa.Code.flat(m, o, fenv, n_fl, bs, u),
    z => Fa.Flat.or(Fa.Code.flat(h, o, fenv, n_fl, bs, u), bs2 => u2 => Fa.Code.flat(m, o, fenv, n_fl, bs2, u2), ch => cm => Fl.Code.more{Fa.Sym.at(s), ch, cm}))), M):
  match s ka hsk hM0:
    case Fa.Sym.list{_, _, _} By.Know.list{_, _} _ hM1:
      ih_h(hM1)
    case Fa.Sym.atom{Fl.Atom.imm{Fl.Val.nil{}}} By.Know.nil{} _ hM1:
      ih_m(bs, u, hbs, hM1)
    case Fa.Sym.atom{Fl.Atom.imm{Fl.Val.nil{}}} By.Know.imm{} _ hM1:
      +ch = By.Code.cost(h, 1n, 2n, kenv, kk, late)
      +cm = By.Code.cost(m, 1n, 2n, kenv, kk, late)
      ih_m(bs, u, hbs,
        Li.lin([ch, cm, M],
          [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.k{5200n}}, Li.Ex.v{2n}}],
          Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{5200n}}, Li.Ex.v{2n}, {==}, (hM1, {==})))
    case Fa.Sym.atom{Fl.Atom.loc{+idx}} By.Know.at{+w} _ hM1:
      more.kids.both(Fl.Atom.loc{idx}, w, h, m, o, fenv, kenv, n_fl, bs, u, kk, late, M, hM1, ih_h, ih_m)
    case Fa.Sym.atom{Fl.Atom.imm{Fl.Val.lab{+j}}} By.Know.lab{} _ hM1:
      more.kids.both(Fl.Atom.imm{Fl.Val.lab{j}}, 8n, h, m, o, fenv, kenv, n_fl, bs, u, kk, late, M, hM1, ih_h, ih_m)
    case Fa.Sym.atom{Fl.Atom.imm{Fl.Val.lab{+j}}} By.Know.imm{} _ hM1:
      more.kids.both(Fl.Atom.imm{Fl.Val.lab{j}}, 8n, h, m, o, fenv, kenv, n_fl, bs, u, kk, late, M, hM1, ih_h, ih_m)
    case Fa.Sym.atom{Fl.Atom.imm{Fl.Val.rfl{}}} By.Know.imm{} _ hM1:
      more.kids.both(Fl.Atom.imm{Fl.Val.rfl{}}, 8n, h, m, o, fenv, kenv, n_fl, bs, u, kk, late, M, hM1, ih_h, ih_m)
    case Fa.Sym.atom{Fl.Atom.imm{Fl.Val.opq{}}} By.Know.imm{} _ hM1:
      more.kids.both(Fl.Atom.imm{Fl.Val.opq{}}, 8n, h, m, o, fenv, kenv, n_fl, bs, u, kk, late, M, hM1, ih_h, ih_m)
    case Fa.Sym.atom{Fl.Atom.imm{Fl.Val.tup{+q, +va, +vb}}} By.Know.imm{} _ hM1:
      more.kids.both(Fl.Atom.imm{Fl.Val.tup{q, va, vb}}, 8n, h, m, o, fenv, kenv, n_fl, bs, u, kk, late, M, hM1, ih_h, ih_m)
    case Fa.Sym.atom{Fl.Atom.imm{Fl.Val.ctor{+j, +vs}}} By.Know.imm{} _ hM1:
      more.kids.both(Fl.Atom.imm{Fl.Val.ctor{j, vs}}, 8n, h, m, o, fenv, kenv, n_fl, bs, u, kk, late, M, hM1, ih_h, ih_m)
    case Fa.Sym.atom{Fl.Atom.imm{Fl.Val.odd{+j}}} By.Know.imm{} _ hM1:
      more.kids.both(Fl.Atom.imm{Fl.Val.odd{j}}, 8n, h, m, o, fenv, kenv, n_fl, bs, u, kk, late, M, hM1, ih_h, ih_m)
    case Fa.Sym.atom{Fl.Atom.imm{Fl.Val.nat{+v}}} By.Know.imm{} _ hM1:
      more.kids.both(Fl.Atom.imm{Fl.Val.nat{v}}, 8n, h, m, o, fenv, kenv, n_fl, bs, u, kk, late, M, hM1, ih_h, ih_m)
    case Fa.Sym.atom{Fl.Atom.imm{Fl.Val.u32{+v}}} By.Know.imm{} _ hM1:
      more.kids.both(Fl.Atom.imm{Fl.Val.u32{v}}, 8n, h, m, o, fenv, kenv, n_fl, bs, u, kk, late, M, hM1, ih_h, ih_m)
    case Fa.Sym.atom{Fl.Atom.imm{Fl.Val.word{+n, +v}}} By.Know.imm{} _ hM1:
      more.kids.both(Fl.Atom.imm{Fl.Val.word{n, v}}, 8n, h, m, o, fenv, kenv, n_fl, bs, u, kk, late, M, hM1, ih_h, ih_m)
    case Fa.Sym.atom{Fl.Atom.imm{Fl.Val.fun{+fn, +vs}}} By.Know.imm{} _ hM1:
      more.kids.both(Fl.Atom.imm{Fl.Val.fun{fn, vs}}, 8n, h, m, o, fenv, kenv, n_fl, bs, u, kk, late, M, hM1, ih_h, ih_m)
    case Fa.Sym.atom{Fl.Atom.imm{Fl.Val.exp{+fn, +vs}}} By.Know.imm{} _ hM1:
      more.kids.both(Fl.Atom.imm{Fl.Val.exp{fn, vs}}, 8n, h, m, o, fenv, kenv, n_fl, bs, u, kk, late, M, hM1, ih_h, ih_m)
    case Fa.Sym.atom{Fl.Atom.imm{Fl.Val.con{+va, +vb}}} By.Know.imm{} _ hM1:
      more.kids.both(Fl.Atom.imm{Fl.Val.con{va, vb}}, 8n, h, m, o, fenv, kenv, n_fl, bs, u, kk, late, M, hM1, ih_h, ih_m)
    case Fa.Sym.list{+i, +sx, +sy} By.Know.at{_} h0 _:
      Empty.absurd(BlocksLe(Flat.bs(Fa.Flat.more(Fa.Sym.list{i, sx, sy}, z => Fa.Code.flat(h, o, fenv, n_fl, bs, u), z => Fa.Code.flat(m, o, fenv, n_fl, bs, u),
        z => Fa.Flat.or(Fa.Code.flat(h, o, fenv, n_fl, bs, u), bs2 => u2 => Fa.Code.flat(m, o, fenv, n_fl, bs2, u2), ch => cm => Fl.Code.more{Fa.Sym.at(Fa.Sym.list{i, sx, sy}), ch, cm}))), M), h0)
    case Fa.Sym.list{+i, +sx, +sy} By.Know.lab{} h0 _:
      Empty.absurd(BlocksLe(Flat.bs(Fa.Flat.more(Fa.Sym.list{i, sx, sy}, z => Fa.Code.flat(h, o, fenv, n_fl, bs, u), z => Fa.Code.flat(m, o, fenv, n_fl, bs, u),
        z => Fa.Flat.or(Fa.Code.flat(h, o, fenv, n_fl, bs, u), bs2 => u2 => Fa.Code.flat(m, o, fenv, n_fl, bs2, u2), ch => cm => Fl.Code.more{Fa.Sym.at(Fa.Sym.list{i, sx, sy}), ch, cm}))), M), h0)
    case Fa.Sym.list{+i, +sx, +sy} By.Know.nil{} h0 _:
      Empty.absurd(BlocksLe(Flat.bs(Fa.Flat.more(Fa.Sym.list{i, sx, sy}, z => Fa.Code.flat(h, o, fenv, n_fl, bs, u), z => Fa.Code.flat(m, o, fenv, n_fl, bs, u),
        z => Fa.Flat.or(Fa.Code.flat(h, o, fenv, n_fl, bs, u), bs2 => u2 => Fa.Code.flat(m, o, fenv, n_fl, bs2, u2), ch => cm => Fl.Code.more{Fa.Sym.at(Fa.Sym.list{i, sx, sy}), ch, cm}))), M), h0)
    case Fa.Sym.list{+i, +sx, +sy} By.Know.imm{} h0 _:
      Empty.absurd(BlocksLe(Flat.bs(Fa.Flat.more(Fa.Sym.list{i, sx, sy}, z => Fa.Code.flat(h, o, fenv, n_fl, bs, u), z => Fa.Code.flat(m, o, fenv, n_fl, bs, u),
        z => Fa.Flat.or(Fa.Code.flat(h, o, fenv, n_fl, bs, u), bs2 => u2 => Fa.Code.flat(m, o, fenv, n_fl, bs2, u2), ch => cm => Fl.Code.more{Fa.Sym.at(Fa.Sym.list{i, sx, sy}), ch, cm}))), M), h0)
    case Fa.Sym.atom{Fl.Atom.loc{+idx}} By.Know.list{_, _} h0 _:
      Empty.absurd(BlocksLe(Flat.bs(Fa.Flat.more(Fa.Sym.atom{Fl.Atom.loc{idx}}, z => Fa.Code.flat(h, o, fenv, n_fl, bs, u), z => Fa.Code.flat(m, o, fenv, n_fl, bs, u),
        z => Fa.Flat.or(Fa.Code.flat(h, o, fenv, n_fl, bs, u), bs2 => u2 => Fa.Code.flat(m, o, fenv, n_fl, bs2, u2), ch => cm => Fl.Code.more{Fl.Atom.loc{idx}, ch, cm}))), M), h0)
    case Fa.Sym.atom{Fl.Atom.loc{+idx}} By.Know.lab{} h0 _:
      Empty.absurd(BlocksLe(Flat.bs(Fa.Flat.more(Fa.Sym.atom{Fl.Atom.loc{idx}}, z => Fa.Code.flat(h, o, fenv, n_fl, bs, u), z => Fa.Code.flat(m, o, fenv, n_fl, bs, u),
        z => Fa.Flat.or(Fa.Code.flat(h, o, fenv, n_fl, bs, u), bs2 => u2 => Fa.Code.flat(m, o, fenv, n_fl, bs2, u2), ch => cm => Fl.Code.more{Fl.Atom.loc{idx}, ch, cm}))), M), h0)
    case Fa.Sym.atom{Fl.Atom.loc{+idx}} By.Know.nil{} h0 _:
      Empty.absurd(BlocksLe(Flat.bs(Fa.Flat.more(Fa.Sym.atom{Fl.Atom.loc{idx}}, z => Fa.Code.flat(h, o, fenv, n_fl, bs, u), z => Fa.Code.flat(m, o, fenv, n_fl, bs, u),
        z => Fa.Flat.or(Fa.Code.flat(h, o, fenv, n_fl, bs, u), bs2 => u2 => Fa.Code.flat(m, o, fenv, n_fl, bs2, u2), ch => cm => Fl.Code.more{Fl.Atom.loc{idx}, ch, cm}))), M), h0)
    case Fa.Sym.atom{Fl.Atom.loc{+idx}} By.Know.imm{} h0 _:
      Empty.absurd(BlocksLe(Flat.bs(Fa.Flat.more(Fa.Sym.atom{Fl.Atom.loc{idx}}, z => Fa.Code.flat(h, o, fenv, n_fl, bs, u), z => Fa.Code.flat(m, o, fenv, n_fl, bs, u),
        z => Fa.Flat.or(Fa.Code.flat(h, o, fenv, n_fl, bs, u), bs2 => u2 => Fa.Code.flat(m, o, fenv, n_fl, bs2, u2), ch => cm => Fl.Code.more{Fl.Atom.loc{idx}, ch, cm}))), M), h0)
    case Fa.Sym.atom{Fl.Atom.imm{+v}} By.Know.at{_} h0 _:
      Empty.absurd(BlocksLe(Flat.bs(Fa.Flat.more(Fa.Sym.atom{Fl.Atom.imm{v}}, z => Fa.Code.flat(h, o, fenv, n_fl, bs, u), z => Fa.Code.flat(m, o, fenv, n_fl, bs, u),
        z => Fa.Flat.or(Fa.Code.flat(h, o, fenv, n_fl, bs, u), bs2 => u2 => Fa.Code.flat(m, o, fenv, n_fl, bs2, u2), ch => cm => Fl.Code.more{Fl.Atom.imm{v}, ch, cm}))), M), h0)
    case Fa.Sym.atom{Fl.Atom.imm{+v}} By.Know.list{_, _} h0 _:
      Empty.absurd(BlocksLe(Flat.bs(Fa.Flat.more(Fa.Sym.atom{Fl.Atom.imm{v}}, z => Fa.Code.flat(h, o, fenv, n_fl, bs, u), z => Fa.Code.flat(m, o, fenv, n_fl, bs, u),
        z => Fa.Flat.or(Fa.Code.flat(h, o, fenv, n_fl, bs, u), bs2 => u2 => Fa.Code.flat(m, o, fenv, n_fl, bs2, u2), ch => cm => Fl.Code.more{Fl.Atom.imm{v}, ch, cm}))), M), h0)
    case Fa.Sym.atom{Fl.Atom.imm{+v}} By.Know.lab{} h0 _:
      Empty.absurd(BlocksLe(Flat.bs(Fa.Flat.more(Fa.Sym.atom{Fl.Atom.imm{v}}, z => Fa.Code.flat(h, o, fenv, n_fl, bs, u), z => Fa.Code.flat(m, o, fenv, n_fl, bs, u),
        z => Fa.Flat.or(Fa.Code.flat(h, o, fenv, n_fl, bs, u), bs2 => u2 => Fa.Code.flat(m, o, fenv, n_fl, bs2, u2), ch => cm => Fl.Code.more{Fl.Atom.imm{v}, ch, cm}))), M), h0)
    case Fa.Sym.atom{Fl.Atom.imm{+v}} By.Know.nil{} h0 _:
      Empty.absurd(BlocksLe(Flat.bs(Fa.Flat.more(Fa.Sym.atom{Fl.Atom.imm{v}}, z => Fa.Code.flat(h, o, fenv, n_fl, bs, u), z => Fa.Code.flat(m, o, fenv, n_fl, bs, u),
        z => Fa.Flat.or(Fa.Code.flat(h, o, fenv, n_fl, bs, u), bs2 => u2 => Fa.Code.flat(m, o, fenv, n_fl, bs2, u2), ch => cm => Fl.Code.more{Fl.Atom.imm{v}, ch, cm}))), M), h0)

# CLAIM 2: Every block in Flat.bs(Code.flat(c, ...)) obeys 16 * BlockTop(b) <= M
def code.flat.kids(c: Cd0.Code, +o: Fa.Place, +fenv: Fa.Env(), +kenv: List<&2, By.Know>, +n_fl: Nat, +bs: List<&2, Fl.Block>, +u: Nat, +kk: Nat, +late: Bool, +M: Nat,
  hslim: By.Slim(c), +henv: MatchEnv(fenv, kenv), +hbs: BlocksLe(bs, M),
  hM: Le(Nat.add(By.Code.cost(c, 1n, 2n, kenv, kk, late), 5200n), M)) ->
  BlocksLe(Flat.bs(Fa.Code.flat(c, o, fenv, n_fl, bs, u)), M):
  match c hslim hM:
    case Cd0.Code.stuck{} _ _:
      hbs
    case Cd0.Code.ret{_} _ _:
      hbs
    case Cd0.Code.lit{_} _ _:
      hbs
    case Cd0.Code.eval{_} _ _:
      hbs
    case Cd0.Code.app{_, _, _} _ _:
      hbs
    case Cd0.Code.apply{_, _, _} _ _:
      hbs
    case Cd0.Code.call{_, _} _ _:
      hbs
    case Cd0.Code.jump{_} _ _:
      hbs
    case Cd0.Code.min{_, _} _ _:
      hbs
    case Cd0.Code.push{+f, +as, +d} hp +hM0:
      (_, hp2) = hp
      (+hs_f, hs_d) = hp2
      +cap = Fa.Caps.of(Fa.Atoms.flat(fenv, as), 1n, [Fl.Atom.loc{0n}])
      +xs = By.Atoms.know(as, kenv)
      +fe = By.Caps.know(xs, [By.Know.at{2n}])
      +hcap = match.caps.of(as, fenv, kenv, 1n, [Fl.Atom.loc{0n}], [By.Know.at{2n}], henv, (Unit{}, Unit{}))
      +bf = By.Block.cost(f, fe, 2n, 6n, By.Code.cost(f, 1n, 2n, fe, 6n, False{}), By.Code.cost(f, 2n, 3n, fe, 6n, False{}), By.Code.cost(f, 5n, 5n, fe, 6n, False{}))
      +cd = By.Code.cost(d, 1n, 2n, kenv, 2n, True{})
      +hbf : Le(Nat.add(bf, 5200n), M) =
        Li.lin([kk, By.Caps.cost(xs, 1n, 2n), bf, cd, M],
          [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{35n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}}, Li.Ex.k{5200n}}, Li.Ex.v{4n}}],
          Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{5200n}}, Li.Ex.v{4n}, {==}, (hM0, {==}))
      +hcd : Le(Nat.add(cd, 5200n), M) =
        Li.lin([kk, By.Caps.cost(xs, 1n, 2n), bf, cd, M],
          [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{35n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}}, Li.Ex.k{5200n}}, Li.Ex.v{4n}}],
          Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{5200n}}, Li.Ex.v{4n}, {==}, (hM0, {==}))
      push.kids(cap, o, f, d, fenv, kenv, fe, n_fl, bs, u, M, hs_f,
        K.p2.snd({List.length(&2, Fl.Atom, CapsAs(cap)) == By.Caps.count(xs) : Nat}, MatchAtoms(CapsEnv(cap), fe), hcap),
        hbs, hbf,
        +cenv => +nf => +M2 => hfe => hM2 => hbs2 => code.flat.kids(f, o, Fa.Env.of(cenv), fe, nf, bs, u, 6n, False{}, M2, hs_f, hfe, hbs2, hM2),
        +bs2 => +u2 => hbs2 => code.flat.kids(d, o, fenv, kenv, n_fl, bs2, u2, 2n, True{}, M, hs_d, henv, hbs2, hcd))
    case Cd0.Code.clo{+q, +f, +as, +d} hp +hM0:
      (hp1, +hs_f) = hp
      (_, hret) = hp1
      +cap = Fa.Caps.of(Fa.Atoms.flat(fenv, as), 1n, [Fl.Atom.loc{0n}])
      +xs = By.Atoms.know(as, kenv)
      +fe = By.Caps.know(xs, [By.Know.at{2n}])
      +cn = By.Caps.count(xs)
      +hcap = match.caps.of(as, fenv, kenv, 1n, [Fl.Atom.loc{0n}], [By.Know.at{2n}], henv, (Unit{}, Unit{}))
      +bf = By.Block.cost(f, fe, By.Fun.words(q), 2n, By.Code.cost(f, 1n, 2n, fe, 2n, False{}), By.Code.cost(f, 2n, 3n, fe, 2n, False{}), By.Code.cost(f, 5n, 5n, fe, 2n, False{}))
      +cd = By.Code.cost(d, 1n, 2n, By.Env.with(kenv, [By.Hold.know(cn, 1n)]), kk, By.Hold.late(cn, late))
      +hbf : Le(Nat.add(bf, 5200n), M) =
        Li.lin([By.Hold.cost(cn, 1n, 2n, xs), bf, cd, M],
          [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.k{5200n}}, Li.Ex.v{3n}}],
          Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{5200n}}, Li.Ex.v{3n}, {==}, (hM0, {==}))
      +hcd : Le(Nat.add(cd, 5200n), M) =
        Li.lin([By.Hold.cost(cn, 1n, 2n, xs), bf, cd, M],
          [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.k{5200n}}, Li.Ex.v{3n}}],
          Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{5200n}}, Li.Ex.v{3n}, {==}, (hM0, {==}))
      +hs_d = is_ret.slim(d, hret)
      clo.kids(cap, o, q, f, d, fenv, kenv, fe, cn, n_fl, bs, u, kk, late, M, hs_f, henv, hcap, hbs, hbf, hcd,
        +cenv => +m => +M2 => hfe => hM2 => hbs2 => code.flat.kids(f, o, Fa.Env.of(cenv), fe, m, bs, u, 2n, False{}, M2, hs_f, hfe, hbs2, hM2),
        +fenv2 => +kenv2 => +n_fl2 => +bs2 => +u2 => +late2 => henv2 => hbs2 => hcd2 => code.flat.kids(d, o, fenv2, kenv2, n_fl2, bs2, u2, kk, late2, M, hs_d, henv2, hbs2, hcd2))
    case Cd0.Code.exp{+f, +as, +d} hp +hM0:
      (hp1, +hs_f) = hp
      (_, hret) = hp1
      +cap = Fa.Caps.of(Fa.Atoms.flat(fenv, as), 0n, Nil{})
      +xs = By.Atoms.know(as, kenv)
      +fe = By.Caps.know(xs, Nil{})
      +cn = By.Caps.count(xs)
      +hcap = match.caps.of(as, fenv, kenv, 0n, Nil{}, Nil{}, henv, Unit{})
      +bf = By.Block.cost(f, fe, 2n, 2n, By.Code.cost(f, 1n, 2n, fe, 2n, False{}), By.Code.cost(f, 2n, 3n, fe, 2n, False{}), By.Code.cost(f, 5n, 5n, fe, 2n, False{}))
      +cd = By.Code.cost(d, 1n, 2n, By.Env.with(kenv, [By.Hold.know(cn, 1n)]), kk, By.Hold.late(cn, late))
      +hbf : Le(Nat.add(bf, 5200n), M) =
        Li.lin([By.Hold.cost(cn, 1n, 2n, xs), bf, cd, M],
          [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.k{5200n}}, Li.Ex.v{3n}}],
          Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{5200n}}, Li.Ex.v{3n}, {==}, (hM0, {==}))
      +hcd : Le(Nat.add(cd, 5200n), M) =
        Li.lin([By.Hold.cost(cn, 1n, 2n, xs), bf, cd, M],
          [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.k{5200n}}, Li.Ex.v{3n}}],
          Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{5200n}}, Li.Ex.v{3n}, {==}, (hM0, {==}))
      +hs_d = is_ret.slim(d, hret)
      exp.kids(cap, o, f, d, fenv, kenv, fe, cn, n_fl, bs, u, kk, late, M, hs_f, henv, hcap, hbs, hbf, hcd,
        +cenv => +m => +M2 => hfe => hM2 => hbs2 => code.flat.kids(f, o, Fa.Env.of(cenv), fe, m, bs, u, 2n, False{}, M2, hs_f, hfe, hbs2, hM2),
        +fenv2 => +kenv2 => +n_fl2 => +bs2 => +u2 => +late2 => henv2 => hbs2 => hcd2 => code.flat.kids(d, o, fenv2, kenv2, n_fl2, bs2, u2, kk, late2, M, hs_d, henv2, hbs2, hcd2))
    case Cd0.Code.pap{+j, +q, +a, +d} hret +hM0:
      +rf = Fa.Code.flat(d, o, Fa.Env.level(fenv, n_fl), 1n+n_fl, bs, u)
      %Equal.sym(List<&2, Fl.Block>, Flat.bs(Fa.Flat.with(rf, c3 => Fl.Code.op{Fl.Op.fun{Fa.Fn.pap(j, q), [Fa.Atom.flat(fenv, a)]}, c3})), Flat.bs(rf),
        flat.with.bs(rf, c3 => Fl.Code.op{Fl.Op.fun{Fa.Fn.pap(j, q), [Fa.Atom.flat(fenv, a)]}, c3})) : BlocksLe(_, M)
      code.flat.kids(d, o, Fa.Env.level(fenv, n_fl), By.Env.with(kenv, [By.Know.loc(1n)]), 1n+n_fl, bs, u, kk, True{}, M,
        is_ret.slim(d, hret), match.env.push(fenv, kenv, Fa.Sym.atom{Fl.Atom.loc{n_fl}}, By.Know.loc(1n), henv, Unit{}), hbs,
        Li.lin([By.Atom.price(a, kenv, 1n), By.Code.cost(d, 1n, 2n, By.Env.with(kenv, [By.Know.loc(1n)]), kk, True{}), M],
          [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{35n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.k{5200n}}, Li.Ex.v{2n}}],
          Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{5200n}}, Li.Ex.v{2n}, {==}, (hM0, {==})))
    case Cd0.Code.tup{+q, +a, +b, +d} hret +hM0:
      +rf = Fa.Code.flat(d, o, Fa.Env.level(fenv, n_fl), 1n+n_fl, bs, u)
      %Equal.sym(List<&2, Fl.Block>, Flat.bs(Fa.Flat.with(rf, c3 => Fl.Code.op{Fl.Op.tup{q, Fa.Atom.flat(fenv, a), Fa.Atom.flat(fenv, b)}, c3})), Flat.bs(rf),
        flat.with.bs(rf, c3 => Fl.Code.op{Fl.Op.tup{q, Fa.Atom.flat(fenv, a), Fa.Atom.flat(fenv, b)}, c3})) : BlocksLe(_, M)
      code.flat.kids(d, o, Fa.Env.level(fenv, n_fl), By.Env.with(kenv, [By.Know.loc(1n)]), 1n+n_fl, bs, u, kk, True{}, M,
        is_ret.slim(d, hret), match.env.push(fenv, kenv, Fa.Sym.atom{Fl.Atom.loc{n_fl}}, By.Know.loc(1n), henv, Unit{}), hbs,
        Li.lin([By.Atom.price(a, kenv, 1n), By.Atom.price(b, kenv, 1n), By.Code.cost(d, 1n, 2n, By.Env.with(kenv, [By.Know.loc(1n)]), kk, True{}), M],
          [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{51n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.k{5200n}}, Li.Ex.v{3n}}],
          Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{5200n}}, Li.Ex.v{3n}, {==}, (hM0, {==})))
    case Cd0.Code.con{+a, +b, +d} hs_d +hM0:
      +sx = Fa.Env.sym(fenv, a)
      +sy = Fa.Env.sym(fenv, b)
      +klist : By.Know = By.Know.list{By.Atom.know(a, kenv), By.Atom.know(b, kenv)}
      +rf = Fa.Code.flat(d, o, Fa.Env.push(fenv, Fa.Sym.list{n_fl, sx, sy}), 1n+n_fl, bs, u)
      %Equal.sym(List<&2, Fl.Block>, Flat.bs(Fa.Flat.with(rf, c3 => Fl.Code.op{Fl.Op.con{Fa.Sym.at(sx), Fa.Sym.at(sy)}, c3})), Flat.bs(rf),
        flat.with.bs(rf, c3 => Fl.Code.op{Fl.Op.con{Fa.Sym.at(sx), Fa.Sym.at(sy)}, c3})) : BlocksLe(_, M)
      code.flat.kids(d, o, Fa.Env.push(fenv, Fa.Sym.list{n_fl, sx, sy}), By.Env.with(kenv, [klist]), 1n+n_fl, bs, u, kk, False{}, M,
        hs_d, match.env.push(fenv, kenv, Fa.Sym.list{n_fl, sx, sy}, klist, henv, (match.env.sym(fenv, kenv, a, henv), match.env.sym(fenv, kenv, b, henv))), hbs,
        Li.lin([By.Late(late, 1n, 2n), By.Atom.price(a, kenv, 1n), By.Atom.price(b, kenv, 1n), By.Code.cost(d, 1n, 2n, By.Env.with(kenv, [klist]), kk, False{}), M],
          [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{8n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}}, Li.Ex.k{5200n}}, Li.Ex.v{4n}}],
          Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{5200n}}, Li.Ex.v{4n}, {==}, (hM0, {==})))
    case Cd0.Code.open{+a, +d} hs_d hM0:
      open.kids(Fa.Env.sym(fenv, a), By.Atom.know(a, kenv), d, o, fenv, kenv, n_fl, bs, u, kk, late, M, match.env.sym(fenv, kenv, a, henv), henv, hM0,
        +fenv2 => +kenv2 => +n_fl2 => +late2 => henv2 => hM2 => code.flat.kids(d, o, fenv2, kenv2, n_fl2, bs, u, kk, late2, M, hs_d, henv2, hbs, hM2))
    case Cd0.Code.split{+q, +a, +d} hs_d +hM0:
      apart.kids(Fa.Atom.flat(fenv, a), bs, u, z => Fa.Flat.with(Fa.Code.flat(d, o, Fa.Env.levels(2n, n_fl, fenv), 2n+n_fl, bs, u), c3 => Fa.Split.code(q, Fa.Atom.flat(fenv, a), n_fl, c3)), M, hbs,
        (%Equal.sym(List<&2, Fl.Block>, Flat.bs(Fa.Flat.with(Fa.Code.flat(d, o, Fa.Env.levels(2n, n_fl, fenv), 2n+n_fl, bs, u), c3 => Fa.Split.code(q, Fa.Atom.flat(fenv, a), n_fl, c3))), Flat.bs(Fa.Code.flat(d, o, Fa.Env.levels(2n, n_fl, fenv), 2n+n_fl, bs, u)),
          flat.with.bs(Fa.Code.flat(d, o, Fa.Env.levels(2n, n_fl, fenv), 2n+n_fl, bs, u), c3 => Fa.Split.code(q, Fa.Atom.flat(fenv, a), n_fl, c3))) : BlocksLe(_, M);
         code.flat.kids(d, o, Fa.Env.levels(2n, n_fl, fenv), By.Env.with(kenv, [By.Know.load(1n), By.Know.load(1n)]), 2n+n_fl, bs, u, kk, False{}, M,
           hs_d, match.env.levels(2n, n_fl, fenv, kenv, 1n, henv), hbs,
           Li.lin([By.Atom.price(a, kenv, 1n), By.Code.cost(d, 1n, 2n, By.Env.with(kenv, [By.Know.load(1n), By.Know.load(1n)]), kk, False{}), M],
             [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{51n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{0n}}, Li.Ex.v{1n}}}, Li.Ex.k{5200n}}, Li.Ex.v{2n}}],
             Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{5200n}}, Li.Ex.v{2n}, {==}, (hM0, {==})))))
    case Cd0.Code.unpair{+a, +d} hs_d hM0:
      +he1 = match.env.push(fenv, kenv, Fa.Sym.atom{Fl.Atom.loc{n_fl}}, By.Know.loc(1n), henv, Unit{})
      +he3 : MatchEnv(Fa.Env.levels(3n, n_fl, fenv), By.Env.with(kenv, [By.Know.loc(1n), By.Know.load(1n), By.Know.load(1n)])) =
        (%list.app.assoc(By.Know, kenv, [By.Know.loc(1n)], [By.Know.load(1n), By.Know.load(1n)]) :
          MatchEnv(Fa.Env.levels(2n, 1n+n_fl, Fa.Env.level(fenv, n_fl)), _);
         match.env.levels(2n, 1n+n_fl, Fa.Env.level(fenv, n_fl), By.Env.with(kenv, [By.Know.loc(1n)]), 1n, he1))
      apart.kids(Fa.Atom.flat(fenv, a), bs, u, z => Fa.Flat.with(Fa.Code.flat(d, o, Fa.Env.levels(3n, n_fl, fenv), 3n+n_fl, bs, u), c3 => Fl.Code.unpair{Fa.Atom.flat(fenv, a), c3}), M, hbs,
        (%Equal.sym(List<&2, Fl.Block>, Flat.bs(Fa.Flat.with(Fa.Code.flat(d, o, Fa.Env.levels(3n, n_fl, fenv), 3n+n_fl, bs, u), c3 => Fl.Code.unpair{Fa.Atom.flat(fenv, a), c3})), Flat.bs(Fa.Code.flat(d, o, Fa.Env.levels(3n, n_fl, fenv), 3n+n_fl, bs, u)),
          flat.with.bs(Fa.Code.flat(d, o, Fa.Env.levels(3n, n_fl, fenv), 3n+n_fl, bs, u), c3 => Fl.Code.unpair{Fa.Atom.flat(fenv, a), c3})) : BlocksLe(_, M);
         code.flat.kids(d, o, Fa.Env.levels(3n, n_fl, fenv), By.Env.with(kenv, [By.Know.loc(1n), By.Know.load(1n), By.Know.load(1n)]), 3n+n_fl, bs, u, kk, False{}, M,
           hs_d, he3, hbs,
           Li.lin([By.Atom.price(a, kenv, 1n), By.Code.cost(d, 1n, 2n, By.Env.with(kenv, [By.Know.loc(1n), By.Know.load(1n), By.Know.load(1n)]), kk, False{}), M],
             [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{64n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{0n}}, Li.Ex.v{1n}}}, Li.Ex.k{5200n}}, Li.Ex.v{2n}}],
             Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{5200n}}, Li.Ex.v{2n}, {==}, (hM0, {==})))))
    case Cd0.Code.data{+a, +d} hs_d hM0:
      test.kids(Fa.Atom.flat(fenv, a), v => Fl.Val.is_data(v), bs, u, z => Fa.Code.flat(d, o, fenv, n_fl, bs, u), c3 => Fl.Code.data{Fa.Atom.flat(fenv, a), c3}, M, hbs,
        code.flat.kids(d, o, fenv, kenv, n_fl, bs, u, kk, late, M, hs_d, henv, hbs,
          Li.lin([By.Late(late, 1n, 2n), By.Atom.price(a, kenv, 1n), By.Code.cost(d, 1n, 2n, kenv, kk, late), M],
            [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{13n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.k{5200n}}, Li.Ex.v{3n}}],
            Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{5200n}}, Li.Ex.v{3n}, {==}, (hM0, {==}))))
    case Cd0.Code.rfl{+a, +d} hs_d hM0:
      test.kids(Fa.Atom.flat(fenv, a), v => Fa.Val.is_rfl(v), bs, u, z => Fa.Code.flat(d, o, fenv, n_fl, bs, u), c3 => Fl.Code.rfl{Fa.Atom.flat(fenv, a), c3}, M, hbs,
        code.flat.kids(d, o, fenv, kenv, n_fl, bs, u, kk, late, M, hs_d, henv, hbs,
          Li.lin([By.Late(late, 1n, 2n), By.Atom.price(a, kenv, 1n), By.Code.cost(d, 1n, 2n, kenv, kk, late), M],
            [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{14n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.k{5200n}}, Li.Ex.v{3n}}],
            Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{5200n}}, Li.Ex.v{3n}, {==}, (hM0, {==}))))
    case Cd0.Code.mat{+a, +j, +h, +m} hp hM0:
      (hs_h, hs_m) = hp
      mat.kids(Fa.Atom.flat(fenv, a), By.Atom.know(a, kenv), j, h, m, o, fenv, kenv, n_fl, bs, u, kk, late, M,
        match.sym.at(Fa.Env.sym(fenv, a), By.Atom.know(a, kenv), match.env.sym(fenv, kenv, a, henv)), hbs, hM0,
        hMh => code.flat.kids(h, o, fenv, kenv, n_fl, bs, u, kk, late, M, hs_h, henv, hbs, hMh),
        +bs2 => +u2 => hbs2 => hMm => code.flat.kids(m, o, fenv, kenv, n_fl, bs2, u2, kk, late, M, hs_m, henv, hbs2, hMm))
    case Cd0.Code.more{+a, +h, +m} hp hM0:
      (hs_h, hs_m) = hp
      more.kids(Fa.Env.sym(fenv, a), By.Atom.know(a, kenv), h, m, o, fenv, kenv, n_fl, bs, u, kk, late, M,
        match.env.sym(fenv, kenv, a, henv), hbs, hM0,
        hMh => code.flat.kids(h, o, fenv, kenv, n_fl, bs, u, kk, late, M, hs_h, henv, hbs, hMh),
        +bs2 => +u2 => hbs2 => hMm => code.flat.kids(m, o, fenv, kenv, n_fl, bs2, u2, kk, late, M, hs_m, henv, hbs2, hMm))
    case Cd0.Code.case{+a, +j, +r0, +h, +m} hp +hM0:
      (_, hp2) = hp
      (hs_h, hs_m) = hp2
      +ch = By.Code.cost(h, 1n, 2n, By.Env.with(kenv, By.Loads.know(r0, 1n)), kk, False{})
      +cm = By.Code.cost(m, 1n, 2n, kenv, kk, False{})
      +hMh : Le(Nat.add(ch, 5200n), M) =
        Li.lin([By.Atom.price(a, kenv, 1n), By.Fields.cost(Nt.Special.of(j), r0, 1n), By.Tree.cost(Sl.Tree.named(j)), ch, cm, M],
          [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{106n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}}}, Li.Ex.k{5200n}}, Li.Ex.v{5n}}],
          Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{5200n}}, Li.Ex.v{5n}, {==}, (hM0, {==}))
      +hMm : Le(Nat.add(cm, 5200n), M) =
        Li.lin([By.Atom.price(a, kenv, 1n), By.Fields.cost(Nt.Special.of(j), r0, 1n), By.Tree.cost(Sl.Tree.named(j)), ch, cm, M],
          [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{106n}, Li.Ex.add{Li.Ex.mul{3n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}}}, Li.Ex.k{5200n}}, Li.Ex.v{5n}}],
          Li.Ex.add{Li.Ex.v{4n}, Li.Ex.k{5200n}}, Li.Ex.v{5n}, {==}, (hM0, {==}))
      apart.kids(Fa.Atom.flat(fenv, a), bs, u, z => Fa.Flat.or(Fa.Code.flat(h, o, Fa.Env.levels(r0, 1n+n_fl, fenv), Nat.add(r0, 1n+n_fl), bs, u), bs2 => u2 => Fa.Code.flat(m, o, fenv, 1n+n_fl, bs2, u2),
        fch => fcm => Fl.Code.norm{Fa.Atom.flat(fenv, a), Fl.Code.arm{Fl.Atom.loc{n_fl}, j, r0, fch, Fl.Code.stuck{}, fcm}}), M, hbs,
        flat.or.kids(Fa.Code.flat(h, o, Fa.Env.levels(r0, 1n+n_fl, fenv), Nat.add(r0, 1n+n_fl), bs, u), bs2 => u2 => Fa.Code.flat(m, o, fenv, 1n+n_fl, bs2, u2),
          fch => fcm => Fl.Code.norm{Fa.Atom.flat(fenv, a), Fl.Code.arm{Fl.Atom.loc{n_fl}, j, r0, fch, Fl.Code.stuck{}, fcm}}, M,
          code.flat.kids(h, o, Fa.Env.levels(r0, 1n+n_fl, fenv), By.Env.with(kenv, By.Loads.know(r0, 1n)), Nat.add(r0, 1n+n_fl), bs, u, kk, False{}, M, hs_h, match.env.levels(r0, 1n+n_fl, fenv, kenv, 1n, henv), hbs, hMh),
          +bs2 => +u2 => hbs2 => code.flat.kids(m, o, fenv, kenv, 1n+n_fl, bs2, u2, kk, False{}, M, hs_m, henv, hbs2, hMm)))
    case Cd0.Code.cut{+as, +d} hs_d hM0:
      code.flat.kids(d, o, Fa.Env.cut(as, fenv, Lv.Levels.none(Fa.Sym)), By.Atoms.know(as, kenv), n_fl, bs, u, kk, late, M,
        hs_d, match.env.cut(as, fenv, kenv, henv), hbs, hM0)

# Section 5: Per-def, Start, and Runtime bounds
# ---------------------------------------------

def is.env.nil(s: List<&2, Bool>, +z: Pc.Size) -> Pc.Is.env(s, By.Know.nil{}, z):
  match s:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def fun.term.cost.lin(z: Pc.Size, o: Nv.Out, +k: List<&2, Word(8n)>, +v: Bk.Term,
  hc: Le(Nat.add(320n, Nat.add(Nat.add(Pc.Path.pay(True{}, Te.count(v), z), 0n), Nat.add(By.Code.cost(Pc.Out.of(False{}, o), Pc.Size.r(z), Pc.Size.o(z), [By.Know.nil{}, By.Know.at{2n}, By.Know.at{2n}], 2n, False{}), Pc.Charge(Pc.Out.needs(o))))),
         Nat.add(Nat.mul(64n, Pg.Form.size.term(v)), Pc.Pot([Nv.Pend.arg{False{}}], Some{k}, True{}, Pc.Out.needs(o), z)))) ->
  Le(By.Code.cost(Nv.Out.code(o), Pc.Size.r(z), Pc.Size.o(z), [By.Know.nil{}, By.Know.at{2n}, By.Know.at{2n}], 2n, False{}),
     Nat.add(Nat.mul(64n, Pg.Form.size.term(v)), 210n)):
  match z o hc:
    case Pc.Size.small{} Nv.Out{+s, +c, _, _, _} hc0:
      Li.lin([Pc.Path.pay(True{}, Te.count(v), Pc.Size.small{}), By.Code.cost(c, 1n, 2n, [By.Know.nil{}, By.Know.at{2n}, By.Know.at{2n}], 2n, False{}), Pc.Charge(s), Pg.Form.size.term(v)],
        [Li.Hy{1n, Li.Ex.add{Li.Ex.k{320n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.mul{64n, Li.Ex.v{3n}}, Li.Ex.k{494n}}}],
        Li.Ex.v{1n}, Li.Ex.add{Li.Ex.mul{64n, Li.Ex.v{3n}}, Li.Ex.k{210n}}, {==}, (hc0, {==}))
    case Pc.Size.mid{} Nv.Out{+s, +c, _, _, _} hc0:
      Li.lin([Pc.Path.pay(True{}, Te.count(v), Pc.Size.mid{}), By.Code.cost(c, 2n, 3n, [By.Know.nil{}, By.Know.at{2n}, By.Know.at{2n}], 2n, False{}), Pc.Charge(s), Pg.Form.size.term(v)],
        [Li.Hy{1n, Li.Ex.add{Li.Ex.k{320n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.mul{64n, Li.Ex.v{3n}}, Li.Ex.k{528n}}}],
        Li.Ex.v{1n}, Li.Ex.add{Li.Ex.mul{64n, Li.Ex.v{3n}}, Li.Ex.k{210n}}, {==}, (hc0, {==}))
    case Pc.Size.large{} Nv.Out{+s, +c, _, _, _} hc0:
      Li.lin([Pc.Path.pay(True{}, Te.count(v), Pc.Size.large{}), By.Code.cost(c, 5n, 5n, [By.Know.nil{}, By.Know.at{2n}, By.Know.at{2n}], 2n, False{}), Pc.Charge(s), Pg.Form.size.term(v)],
        [Li.Hy{1n, Li.Ex.add{Li.Ex.k{320n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.add{Li.Ex.mul{64n, Li.Ex.v{3n}}, Li.Ex.k{419n}}}],
        Li.Ex.v{1n}, Li.Ex.add{Li.Ex.mul{64n, Li.Ex.v{3n}}, Li.Ex.k{210n}}, {==}, (hc0, {==}))

def fun.term.cost(+sg: Nm.Trie<Nv.Sig>, +k: List<&2, Word(8n)>, +v: Bk.Term, +z: Pc.Size) ->
  Le(By.Code.cost(Nv.Out.code(Nv.Term.out(sg, v, Nil{}, Some{k}, None{}, [Nv.Pend.arg{False{}}])), Pc.Size.r(z), Pc.Size.o(z), [By.Know.nil{}, By.Know.at{2n}, By.Know.at{2n}], 2n, False{}),
     Nat.add(Nat.mul(64n, Pg.Form.size.term(v)), 210n)):
  +ds = {[Nv.Pend.arg{False{}}] : List<&2, Nv.Pend>}
  +o = Nv.Term.out(sg, v, Nil{}, Some{k}, None{}, ds)
  +hc = Te.term(sg, v, Nil{}, Some{k}, None{}, ds, True{}, False{}, z, True{})({==}, {==}, {==})(By.Know.nil{}, By.Know.at{2n}, By.Know.at{2n}, 2n, False{}, ((is.env.nil(Pc.Out.needs(o), z), {==}), (({==}, {==}), {==})))
  fun.term.cost.lin(z, o, k, v, hc)

def run.term.cost.lin(z: Pc.Size, o: Nv.Out, +k: List<&2, Word(8n)>, +v: Bk.Term,
  hc: Le(Nat.add(320n, Nat.add(0n, Nat.add(By.Code.cost(Pc.Out.of(False{}, o), Pc.Size.r(z), Pc.Size.o(z), [By.Know.nil{}, By.Know.nil{}, By.Know.nil{}], 2n, False{}), Pc.Charge(Pc.Out.needs(o))))),
         Nat.add(Nat.mul(64n, Pg.Form.size.term(v)), Pc.Pot(Nil{}, Some{k}, False{}, Pc.Out.needs(o), z)))) ->
  Le(By.Code.cost(Nv.Out.code(o), Pc.Size.r(z), Pc.Size.o(z), [By.Know.nil{}, By.Know.nil{}, By.Know.nil{}], 2n, False{}),
     Nat.add(Nat.mul(64n, Pg.Form.size.term(v)), 214n)):
  match z o hc:
    case Pc.Size.small{} Nv.Out{+s, +c, _, _, _} hc0:
      Li.lin([By.Code.cost(c, 1n, 2n, [By.Know.nil{}, By.Know.nil{}, By.Know.nil{}], 2n, False{}), Pc.Charge(s), Pg.Form.size.term(v)],
        [Li.Hy{1n, Li.Ex.add{Li.Ex.k{320n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.mul{64n, Li.Ex.v{2n}}, Li.Ex.k{396n}}}],
        Li.Ex.v{0n}, Li.Ex.add{Li.Ex.mul{64n, Li.Ex.v{2n}}, Li.Ex.k{214n}}, {==}, (hc0, {==}))
    case Pc.Size.mid{} Nv.Out{+s, +c, _, _, _} hc0:
      Li.lin([By.Code.cost(c, 2n, 3n, [By.Know.nil{}, By.Know.nil{}, By.Know.nil{}], 2n, False{}), Pc.Charge(s), Pg.Form.size.term(v)],
        [Li.Hy{1n, Li.Ex.add{Li.Ex.k{320n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.mul{64n, Li.Ex.v{2n}}, Li.Ex.k{406n}}}],
        Li.Ex.v{0n}, Li.Ex.add{Li.Ex.mul{64n, Li.Ex.v{2n}}, Li.Ex.k{214n}}, {==}, (hc0, {==}))
    case Pc.Size.large{} Nv.Out{+s, +c, _, _, _} hc0:
      Li.lin([By.Code.cost(c, 5n, 5n, [By.Know.nil{}, By.Know.nil{}, By.Know.nil{}], 2n, False{}), Pc.Charge(s), Pg.Form.size.term(v)],
        [Li.Hy{1n, Li.Ex.add{Li.Ex.k{320n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}}, Li.Ex.add{Li.Ex.mul{64n, Li.Ex.v{2n}}, Li.Ex.k{534n}}}],
        Li.Ex.v{0n}, Li.Ex.add{Li.Ex.mul{64n, Li.Ex.v{2n}}, Li.Ex.k{214n}}, {==}, (hc0, {==}))

def run.term.cost(+sg: Nm.Trie<Nv.Sig>, +k: List<&2, Word(8n)>, +v: Bk.Term, +z: Pc.Size) ->
  Le(By.Code.cost(Nv.Out.code(Nv.Term.out(sg, v, Nil{}, Some{k}, None{}, Nil{})), Pc.Size.r(z), Pc.Size.o(z), [By.Know.nil{}, By.Know.nil{}, By.Know.nil{}], 2n, False{}),
     Nat.add(Nat.mul(64n, Pg.Form.size.term(v)), 214n)):
  +o = Nv.Term.out(sg, v, Nil{}, Some{k}, None{}, Nil{})
  +hc = Te.term(sg, v, Nil{}, Some{k}, None{}, Nil{}, False{}, False{}, z, True{})({==}, {==}, {==})(By.Know.nil{}, By.Know.nil{}, By.Know.nil{}, 2n, False{}, ((is.env.nil(Pc.Out.needs(o), z), {==}), (({==}, {==}), {==})))
  run.term.cost.lin(z, o, k, v, hc)

def code.with.cost(fd: Bool, +c: Cd0.Code, +r: Nat, +o: Nat, +kenv: List<&2, By.Know>, +kk: Nat, +late: Bool) ->
  {By.Code.cost(Who.Code.with(fd, c), r, o, kenv, kk, late) == By.Code.cost(c, r, o, kenv, kk, late) : Nat}:
  match fd:
    case True{}:
      Who.bytes.cost.whole(c, r, o, kenv, kk, late)
    case False{}:
      {==}

def code.with.slim(fd: Bool, +c: Cd0.Code, h: By.Slim(c)) -> By.Slim(Who.Code.with(fd, c)):
  match fd:
    case True{}:
      Who.slim.whole(c, h)
    case False{}:
      h

def flat.blocks.le(r: Fa.Flat, +f: Nt.Fn, +n: Nat, +then: List<&2, Fl.Block>, +M: Nat,
  hmain: Le(Nat.mul(16n, BlockTop(Fl.Block{f, Fl.Way.run{}, n, Flat.c(r)})), M),
  hkids: BlocksLe(Flat.bs(r), M),
  hthen: BlocksLe(then, M)) -> BlocksLe(Fa.Flat.blocks(r, f, n, then), M):
  match r hmain hkids:
    case Fa.Flat{+c, +bs, _} hm hk:
      (hm, blocks.le.app(then, Fa.Blocks.rev(bs, Nil{}), M, hthen, blocks.le.rev(bs, Nil{}, M, hk, Unit{})))

def rto.body.top(b: Cd.Body) -> {Body.top(b) == Rto.Body.top(b) : Nat}:
  match b:
    case Cd.Body{_, _, _, _}:
      {==}

def block.top.by.rto(+b: Fl.Block, h: Le(Rto.Fun.top(Sl.Block.fun(b)), 64n)) -> Le(Nat.mul(16n, BlockTop(b)), 8192n):
  +f = Sl.Block.fun(b)
  +h1 : Le(Body.top(Cd.Fun.body(f)), Rto.Fun.top(f)) =
    (%Equal.sym(Nat, Body.top(Cd.Fun.body(f)), Rto.Body.top(Cd.Fun.body(f)), rto.body.top(Cd.Fun.body(f))) : Le(_, Rto.Fun.top(f));
     Rto.fun.body.top(f))
  K.le.trans(Nat.mul(16n, Body.top(Cd.Fun.body(f))), Nat.mul(16n, 64n), 8192n,
    mul.le.r(16n, Body.top(Cd.Fun.body(f)), 64n, K.le.trans(Body.top(Cd.Fun.body(f)), Rto.Fun.top(f), 64n, h1, h)),
    {==})

def block.pap.top.ast(+k: List<&2, Word(8n)>, d: Bool) -> Le(Rto.Fun.top(Sl.Block.fun(Fa.Block.pap(k, d))), 64n):
  match d:
    case False{}:
      {==}
    case True{}:
      {==}

def block.pap.top(+k: List<&2, Word(8n)>, d: Bool) -> Le(Nat.mul(16n, BlockTop(Fa.Block.pap(k, d))), 8192n):
  match d:
    case False{}:
      block.top.by.rto(Fa.Block.pap(k, False{}), block.pap.top.ast(k, False{}))
    case True{}:
      block.top.by.rto(Fa.Block.pap(k, True{}), block.pap.top.ast(k, True{}))

def block.tree3.top.ast(+k: List<&2, Word(8n)>) -> Le(Rto.Fun.top(Sl.Block.fun(Fl.Block{Nt.Fn.def{Nt.Side.tree{}, k, 3n}, Fl.Way.frame{}, 1n, Fl.Code.jump{Nt.Fn.tree(k), [Fl.Atom.loc{0n}]}})), 64n):
  {==}

def block.tree3.top(+k: List<&2, Word(8n)>) -> Le(Nat.mul(16n, BlockTop(Fl.Block{Nt.Fn.def{Nt.Side.tree{}, k, 3n}, Fl.Way.frame{}, 1n, Fl.Code.jump{Nt.Fn.tree(k), [Fl.Atom.loc{0n}]}})), 8192n):
  block.top.by.rto(Fl.Block{Nt.Fn.def{Nt.Side.tree{}, k, 3n}, Fl.Way.frame{}, 1n, Fl.Code.jump{Nt.Fn.tree(k), [Fl.Atom.loc{0n}]}}, block.tree3.top.ast(k))

def args.zip.len(ds: List<&2, Bool>, xs: List<&2, Fl.Atom>) -> Le(List.length(&2, Fl.Atom, Fa.Args.zip(ds, xs)), Nat.mul(2n, List.length(&2, Bool, ds))):
  match ds xs:
    case Nil{} _:
      {==}
    case Con{_, +ds2} Nil{}:
      le.zero(Nat.mul(2n, 1n+List.length(&2, Bool, ds2)))
    case Con{_, +ds2} Con{_, +xs2}:
      Li.lin([List.length(&2, Fl.Atom, Fa.Args.zip(ds2, xs2)), List.length(&2, Bool, ds2)],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.mul{2n, Li.Ex.v{1n}}}],
        Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}, Li.Ex.mul{2n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, {==}, (args.zip.len(ds2, xs2), {==}))

def args.code.le(+k: List<&2, Word(8n)>, +ds: List<&2, Bool>, +xs: List<&2, Fl.Atom>, +n_fl: Nat, +senv: Sl.Env, +kf: Nt.Exp, +n_loc: Nat, +M: Nat,
  hsenv: EnvS(senv), hkf: Le(Exp.s(kf), 1n), hds: Le(List.length(&2, Bool, ds), 19n), hnl: Le(n_loc, 20n), h8192: Le(8192n, M)) ->
  CodeGenLe(Fa.Args.code(k, ds, xs, n_fl), senv, kf, n_loc, M):
  atoms.list.own.step(Fa.Args.zip(ds, xs), n_fl, Nt.Fn.tree(k), senv, kf, n_loc, M, hsenv, hkf,
    Li.lin([n_loc, List.length(&2, Fl.Atom, Fa.Args.zip(ds, xs)), List.length(&2, Bool, ds), M],
      [Li.Hy{16n, Li.Ex.v{0n}, Li.Ex.k{20n}},
       Li.Hy{16n, Li.Ex.v{1n}, Li.Ex.mul{2n, Li.Ex.v{2n}}},
       Li.Hy{32n, Li.Ex.v{2n}, Li.Ex.k{19n}},
       Li.Hy{1n, Li.Ex.k{8192n}, Li.Ex.v{3n}}],
      Li.Ex.mul{16n, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.k{2n}}}, Li.Ex.v{3n}, {==}, (hnl, (args.zip.len(ds, xs), (hds, (h8192, {==}))))))

def val.code.le(last: Bool, +k: List<&2, Word(8n)>, +i: Nat, +all: List<&2, Bool>, +senv: Sl.Env, +nl: Nat, +M: Nat,
  hsenv: EnvS(senv), hnl4: Le(nl, 4n), hall: Le(List.length(&2, Bool, all), 19n), h8192: Le(8192n, M)) ->
  CodeGenLe(Fa.Val.code(last, k, i, all), senv, Nt.Exp.loc{2n}, nl, M):
  match last:
    case True{}:
      +r => hr =>
        jump.put.le(Sl.Atom.exps.then(senv, Fa.Vals.atoms(i), [Nt.Exp.loc{2n}]), Cd.Word32.fn{Nt.Fn.call(k)}, 0n, nl, r, M,
          all.s1.app(Sl.Atom.exps(senv, Fa.Vals.atoms(i)), [Nt.Exp.loc{2n}], atom.exps.s1(senv, Fa.Vals.atoms(i), hsenv), ({==}, Unit{})),
          Li.lin([nl, M], [Li.Hy{16n, Li.Ex.v{0n}, Li.Ex.k{4n}}, Li.Hy{1n, Li.Ex.k{8192n}, Li.Ex.v{1n}}],
            Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}}, Li.Ex.v{1n}, {==}, (hnl4, (h8192, {==}))), hr)
    case False{}:
      args.code.le(k, all, Fa.Vals.atoms(i), 1n+i, senv, Nt.Exp.loc{2n}, nl, M, hsenv, {==}, hall, K.le.trans(nl, 4n, 20n, hnl4, {==}), h8192)

def vals.blocks.le(ds: List<&2, Bool>, +k: List<&2, Word(8n)>, +i: Nat, +all: List<&2, Bool>, +M: Nat,
  +hall: Le(List.length(&2, Bool, all), 19n), +h8192: Le(8192n, M)) -> BlocksLe(Fa.Vals.blocks(ds, k, i, all), M):
  match ds:
    case Nil{}:
      Unit{}
    case Con{+d, +rest}:
      +nl = Sl.Fun.words(d)
      +hnl4 : Le(nl, 4n) = fun.words.le4(d)
      +senv = Sl.Env.of(Sl.Held.env(1n+i, Nt.Exp.loc{1n}, 0n, 1n))
      +hsenv : EnvS(senv) = env.with.s1(Sl.Held.env(1n+i, Nt.Exp.loc{1n}, 0n, 1n), Sl.Env{0n, Nil{}}, held.env.s1(1n+i, Nt.Exp.loc{1n}, 0n, 1n, {==}), Unit{})
      +hnl2 : Le(Nat.mul(16n, 2n+nl), M) =
        Li.lin([nl, M], [Li.Hy{16n, Li.Ex.v{0n}, Li.Ex.k{4n}}, Li.Hy{1n, Li.Ex.k{8192n}, Li.Ex.v{1n}}],
          Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{0n}}}, Li.Ex.v{1n}, {==}, (hnl4, (h8192, {==})))
      +hr : TopLe(Cd.Out{0, nl, Nil{}}, M) =
        Li.lin([nl, M], [Li.Hy{16n, Li.Ex.v{0n}, Li.Ex.k{4n}}, Li.Hy{1n, Li.Ex.k{8192n}, Li.Ex.v{1n}}],
          Li.Ex.mul{16n, Li.Ex.v{0n}}, Li.Ex.v{1n}, {==}, (hnl4, (h8192, {==})))
      +hb : Le(Nat.mul(16n, BlockTop(Fl.Block{Nt.Fn.value(k, i), Fl.Way.fun{d}, 1n+i, Fa.Val.code(Fa.Bools.is_nil(rest), k, i, all)})), M) =
        gen.fun.le(Sl.Code.gen(Fa.Val.code(Fa.Bools.is_nil(rest), k, i, all), senv, Nt.Exp.loc{2n}, nl), Nt.Fn.value(k, i), nl, M, hnl2,
          val.code.le(Fa.Bools.is_nil(rest), k, i, all, senv, nl, M, hsenv, hnl4, hall, h8192, Cd.Out{0, nl, Nil{}}, hr))
      (hb, vals.blocks.le(rest, k, 1n+i, all, M, hall, h8192))

def def.with.fun(fd: Bool, +k: List<&2, Word(8n)>, +dead: Bool, +c: Cd0.Code) ->
  {Who.Def.with(fd, Cd0.Def.fun{k, dead, c}) == Cd0.Def.fun{k, dead, Who.Code.with(fd, c)} : Cd0.Def}:
  match fd:
    case True{}:
      {==}
    case False{}:
      {==}

def def.with.run(fd: Bool, +k: List<&2, Word(8n)>, +c: Cd0.Code) ->
  {Who.Def.with(fd, Cd0.Def.run{k, c}) == Cd0.Def.run{k, Who.Code.with(fd, c)} : Cd0.Def}:
  match fd:
    case True{}:
      {==}
    case False{}:
      {==}

def def.code.with(fd: Bool, +sg: Nm.Trie<Nv.Sig>, +d: Bk.Def) ->
  {Bd.Def.code(fd, sg, d) == Who.Def.with(fd, Nv.Def.code(sg, d)) : Cd0.Def}:
  match fd:
    case True{}:
      {==}
    case False{}:
      {==}

def def.blocks.ns(s: Nt.Side, +ns: Nm.Trie<Fc.Info>, +i: Fc.Info, +cd: Cd0.Def) -> Nm.Trie<Fc.Info>:
  match s:
    case Nt.Side.call{}:
      Nm.Trie.set(Fc.Info, Cd0.Def.name(cd), Some{i}, ns)
    case Nt.Side.value{}:
      ns
    case Nt.Side.tree{}:
      ns

def Info.args(i: Fc.Info) -> List<&2, Bool>:
  match i:
    case Fc.Info{ds, _, _, _, _}:
      ds

def side.opt.plain(s: Nt.Side, +ns: Nm.Trie<Fc.Info>, i: Fc.Info, +cd: Cd0.Def) ->
  {Bup.Opt.blocks(Bd.Side.opt(s, 0n, ns, i, cd)) == Pl.Side.blocks(s, def.blocks.ns(s, ns, i, cd), Info.args(i), cd) : List<&2, Fl.Block>}:
  match s i:
    case Nt.Side.call{} Fc.Info{_, _, _, _, _}:
      {==}
    case Nt.Side.value{} Fc.Info{_, _, _, _, _}:
      {==}
    case Nt.Side.tree{} Fc.Info{_, _, _, _, _}:
      {==}

def side.blocks.le(s: Nt.Side, g: Nv.Sig, +fd: Bool, +sg: Nm.Trie<Nv.Sig>, +ns: Nm.Trie<Fc.Info>, +ds0: List<&2, Bool>, +k: List<&2, Word(8n)>, +v: Bk.Term, +S: Nat,
  +hds0: Le(List.length(&2, Bool, ds0), 19n),
  +hvS: Le(Pg.Form.size.term(v), S)) ->
  BlocksLe(Pl.Side.blocks(s, ns, ds0, Who.Def.with(fd, Nv.Def.code.of(g, sg, k, v))), Nat.add(Nat.mul(64n, S), 8192n)):
  match s g:
    case Nt.Side.call{} Nv.Sig.fun{+n_ar}:
      +M = Nat.add(Nat.mul(64n, S), 8192n)
      +h8192 : Le(8192n, M) = Li.lin([S], Nil{}, Li.Ex.k{8192n}, Li.Ex.add{Li.Ex.mul{64n, Li.Ex.v{0n}}, Li.Ex.k{8192n}}, {==}, {==})
      +c0 : Cd0.Code = Cd0.Code.cut{[Cd0.Atom.nil{}, Cd0.Atom.loc{0n}, Cd0.Atom.loc{0n}], Nv.Out.code(Nv.Term.out(sg, v, Nil{}, Some{k}, None{}, [Nv.Pend.arg{False{}}]))}
      %Equal.sym(Cd0.Def, Who.Def.with(fd, Cd0.Def.fun{k, Nv.Term.is_dead_fun(v), c0}), Cd0.Def.fun{k, Nv.Term.is_dead_fun(v), Who.Code.with(fd, c0)}, def.with.fun(fd, k, Nv.Term.is_dead_fun(v), c0)) :
        BlocksLe(Fa.Def.call(ns, ds0, _), M)
      +n = List.length(&2, Bool, ds0)
      +senv = Sl.Env.of(Sl.Exp.locs(n, 0n, Nil{}))
      +hsenv : EnvS(senv) = env.with.s1(Sl.Exp.locs(n, 0n, Nil{}), Sl.Env{0n, Nil{}}, exp.locs.s1(n, 0n, Nil{}, Unit{}), Unit{})
      +hn20 : Le(1n+n, 20n) = hds0
      +hn2 : Le(Nat.mul(16n, 2n+(1n+n)), M) =
        Li.lin([n, S], [Li.Hy{16n, Li.Ex.v{0n}, Li.Ex.k{19n}}], Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.mul{64n, Li.Ex.v{1n}}, Li.Ex.k{8192n}}, {==}, (hds0, {==}))
      +hr : TopLe(Cd.Out{0, 1n+n, Nil{}}, M) =
        Li.lin([n, S], [Li.Hy{16n, Li.Ex.v{0n}, Li.Ex.k{19n}}], Li.Ex.mul{16n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.mul{64n, Li.Ex.v{1n}}, Li.Ex.k{8192n}}, {==}, (hds0, {==}))
      (gen.fun.le(Sl.Code.gen(Fa.Args.code(k, ds0, Fa.Atoms.levels(n, 0n), n), senv, Nt.Exp.loc{n}, 1n+n), Nt.Fn.call(k), 1n+n, M, hn2,
        args.code.le(k, ds0, Fa.Atoms.levels(n, 0n), n, senv, Nt.Exp.loc{n}, 1n+n, M, hsenv, {==}, hds0, hn20, h8192, Cd.Out{0, 1n+n, Nil{}}, hr)), Unit{})
    case Nt.Side.call{} Nv.Sig.run{}:
      +M = Nat.add(Nat.mul(64n, S), 8192n)
      +h8192 : Le(8192n, M) = Li.lin([S], Nil{}, Li.Ex.k{8192n}, Li.Ex.add{Li.Ex.mul{64n, Li.Ex.v{0n}}, Li.Ex.k{8192n}}, {==}, {==})
      +c0 : Cd0.Code = Cd0.Code.cut{[Cd0.Atom.nil{}, Cd0.Atom.nil{}, Cd0.Atom.nil{}], Nv.Out.code(Nv.Term.out(sg, v, Nil{}, Some{k}, None{}, Nil{}))}
      +cw = Who.Code.with(fd, c0)
      %Equal.sym(Cd0.Def, Who.Def.with(fd, Cd0.Def.run{k, c0}), Cd0.Def.run{k, cw}, def.with.run(fd, k, c0)) :
        BlocksLe(Fa.Def.call(ns, ds0, _), M)
      +hslim : By.Slim(cw) = code.with.slim(fd, c0, Sm.def.of(Nv.Sig.run{}, sg, k, v))
      +hc1 : Le(By.Code.cost(cw, 1n, 2n, [By.Know.nil{}], 2n, False{}), Nat.add(Nat.mul(64n, Pg.Form.size.term(v)), 214n)) =
        (%Equal.sym(Nat, By.Code.cost(cw, 1n, 2n, [By.Know.nil{}], 2n, False{}), By.Code.cost(c0, 1n, 2n, [By.Know.nil{}], 2n, False{}), code.with.cost(fd, c0, 1n, 2n, [By.Know.nil{}], 2n, False{})) : Le(_, Nat.add(Nat.mul(64n, Pg.Form.size.term(v)), 214n));
         run.term.cost(sg, k, v, Pc.Size.small{}))
      +hc5 : Le(By.Code.cost(cw, 5n, 5n, [By.Know.nil{}], 2n, False{}), Nat.add(Nat.mul(64n, Pg.Form.size.term(v)), 214n)) =
        (%Equal.sym(Nat, By.Code.cost(cw, 5n, 5n, [By.Know.nil{}], 2n, False{}), By.Code.cost(c0, 5n, 5n, [By.Know.nil{}], 2n, False{}), code.with.cost(fd, c0, 5n, 5n, [By.Know.nil{}], 2n, False{})) : Le(_, Nat.add(Nat.mul(64n, Pg.Form.size.term(v)), 214n));
         run.term.cost(sg, k, v, Pc.Size.large{}))
      +pl : Fa.Place = Fa.Place{Nt.Home.def{Nt.Side.call{}, k}, ns}
      +fenv = Fa.Env.of([Fl.Atom.imm{Fl.Val.nil{}}])
      +henv : MatchEnv(fenv, [By.Know.nil{}]) = match.env.of([Fl.Atom.imm{Fl.Val.nil{}}], [By.Know.nil{}], (Unit{}, Unit{}))
      +rf = Fa.Code.flat(cw, pl, fenv, 0n, Nil{}, 1n)
      +hmain : Le(Nat.mul(16n, BlockTop(Fl.Block{Nt.Fn.call(k), Fl.Way.run{}, 0n, Flat.c(rf)})), M) =
        gen.fun.le(Sl.Code.gen(Flat.c(rf), Sl.Env{0n, Nil{}}, Nt.Exp.loc{0n}, 1n), Nt.Fn.call(k), 1n, M,
          K.le.trans(48n, 8192n, M, {==}, h8192),
          code.flat.own(cw, pl, fenv, [By.Know.nil{}], 0n, Nil{}, 1n, 2n, False{}, Sl.Env{0n, Nil{}}, Nt.Exp.loc{0n}, 1n, M,
            hslim, henv, Unit{}, {==}, {==},
            Li.lin([By.Code.cost(cw, 5n, 5n, [By.Know.nil{}], 2n, False{}), Pg.Form.size.term(v), S],
              [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.mul{64n, Li.Ex.v{1n}}, Li.Ex.k{214n}}}, Li.Hy{64n, Li.Ex.v{1n}, Li.Ex.v{2n}}],
              Li.Ex.add{Li.Ex.k{112n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.mul{64n, Li.Ex.v{2n}}, Li.Ex.k{8192n}}, {==}, (hc5, (hvS, {==}))),
            Cd.Out{0, 1n, Nil{}}, K.le.trans(16n, 8192n, M, {==}, h8192)))
      +hkids : BlocksLe(Flat.bs(rf), M) =
        code.flat.kids(cw, pl, fenv, [By.Know.nil{}], 0n, Nil{}, 1n, 2n, False{}, M, hslim, henv, Unit{},
          Li.lin([By.Code.cost(cw, 1n, 2n, [By.Know.nil{}], 2n, False{}), Pg.Form.size.term(v), S],
            [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.mul{64n, Li.Ex.v{1n}}, Li.Ex.k{214n}}}, Li.Hy{64n, Li.Ex.v{1n}, Li.Ex.v{2n}}],
            Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{5200n}}, Li.Ex.add{Li.Ex.mul{64n, Li.Ex.v{2n}}, Li.Ex.k{8192n}}, {==}, (hc1, (hvS, {==}))))
      flat.blocks.le(rf, Nt.Fn.call(k), 0n, Nil{}, M, hmain, hkids, Unit{})
    case Nt.Side.value{} +g0:
      +M = Nat.add(Nat.mul(64n, S), 8192n)
      +h8192 : Le(8192n, M) = Li.lin([S], Nil{}, Li.Ex.k{8192n}, Li.Ex.add{Li.Ex.mul{64n, Li.Ex.v{0n}}, Li.Ex.k{8192n}}, {==}, {==})
      vals.blocks.le(ds0, Cd0.Def.name(Who.Def.with(fd, Nv.Def.code.of(g0, sg, k, v))), 0n, ds0, M, hds0, h8192)
    case Nt.Side.tree{} Nv.Sig.fun{+n_ar}:
      +M = Nat.add(Nat.mul(64n, S), 8192n)
      +h8192 : Le(8192n, M) = Li.lin([S], Nil{}, Li.Ex.k{8192n}, Li.Ex.add{Li.Ex.mul{64n, Li.Ex.v{0n}}, Li.Ex.k{8192n}}, {==}, {==})
      +c0 : Cd0.Code = Cd0.Code.cut{[Cd0.Atom.nil{}, Cd0.Atom.loc{0n}, Cd0.Atom.loc{0n}], Nv.Out.code(Nv.Term.out(sg, v, Nil{}, Some{k}, None{}, [Nv.Pend.arg{False{}}]))}
      +cw = Who.Code.with(fd, c0)
      %Equal.sym(Cd0.Def, Who.Def.with(fd, Cd0.Def.fun{k, Nv.Term.is_dead_fun(v), c0}), Cd0.Def.fun{k, Nv.Term.is_dead_fun(v), cw}, def.with.fun(fd, k, Nv.Term.is_dead_fun(v), c0)) :
        BlocksLe(Fa.Def.tree(ns, _), M)
      +hslim : By.Slim(cw) = code.with.slim(fd, c0, Sm.def.of(Nv.Sig.fun{n_ar}, sg, k, v))
      +hc1 : Le(By.Code.cost(cw, 1n, 2n, [By.Know.at{2n}], 2n, False{}), Nat.add(Nat.mul(64n, Pg.Form.size.term(v)), 210n)) =
        (%Equal.sym(Nat, By.Code.cost(cw, 1n, 2n, [By.Know.at{2n}], 2n, False{}), By.Code.cost(c0, 1n, 2n, [By.Know.at{2n}], 2n, False{}), code.with.cost(fd, c0, 1n, 2n, [By.Know.at{2n}], 2n, False{})) : Le(_, Nat.add(Nat.mul(64n, Pg.Form.size.term(v)), 210n));
         fun.term.cost(sg, k, v, Pc.Size.small{}))
      +hc5 : Le(By.Code.cost(cw, 5n, 5n, [By.Know.at{2n}], 2n, False{}), Nat.add(Nat.mul(64n, Pg.Form.size.term(v)), 210n)) =
        (%Equal.sym(Nat, By.Code.cost(cw, 5n, 5n, [By.Know.at{2n}], 2n, False{}), By.Code.cost(c0, 5n, 5n, [By.Know.at{2n}], 2n, False{}), code.with.cost(fd, c0, 5n, 5n, [By.Know.at{2n}], 2n, False{})) : Le(_, Nat.add(Nat.mul(64n, Pg.Form.size.term(v)), 210n));
         fun.term.cost(sg, k, v, Pc.Size.large{}))
      +pl : Fa.Place = Fa.Place{Nt.Home.def{Nt.Side.tree{}, k}, ns}
      +fenv = Fa.Env.of([Fl.Atom.loc{0n}])
      +henv : MatchEnv(fenv, [By.Know.at{2n}]) = match.env.of([Fl.Atom.loc{0n}], [By.Know.at{2n}], (Unit{}, Unit{}))
      +rf = Fa.Code.flat(cw, pl, fenv, 1n, Nil{}, 4n)
      +senv = Sl.Env.of([Nt.Exp.loc{0n}])
      +hmain : Le(Nat.mul(16n, BlockTop(Fl.Block{Nt.Fn.tree(k), Fl.Way.run{}, 1n, Flat.c(rf)})), M) =
        gen.fun.le(Sl.Code.gen(Flat.c(rf), senv, Nt.Exp.loc{1n}, 2n), Nt.Fn.tree(k), 2n, M,
          K.le.trans(64n, 8192n, M, {==}, h8192),
          code.flat.own(cw, pl, fenv, [By.Know.at{2n}], 1n, Nil{}, 4n, 2n, False{}, senv, Nt.Exp.loc{1n}, 2n, M,
            hslim, henv, ({==}, Unit{}), {==}, {==},
            Li.lin([By.Code.cost(cw, 5n, 5n, [By.Know.at{2n}], 2n, False{}), Pg.Form.size.term(v), S],
              [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.mul{64n, Li.Ex.v{1n}}, Li.Ex.k{210n}}}, Li.Hy{64n, Li.Ex.v{1n}, Li.Ex.v{2n}}],
              Li.Ex.add{Li.Ex.k{128n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.mul{64n, Li.Ex.v{2n}}, Li.Ex.k{8192n}}, {==}, (hc5, (hvS, {==}))),
            Cd.Out{0, 2n, Nil{}}, K.le.trans(32n, 8192n, M, {==}, h8192)))
      +hkids : BlocksLe(Flat.bs(rf), M) =
        code.flat.kids(cw, pl, fenv, [By.Know.at{2n}], 1n, Nil{}, 4n, 2n, False{}, M, hslim, henv, Unit{},
          Li.lin([By.Code.cost(cw, 1n, 2n, [By.Know.at{2n}], 2n, False{}), Pg.Form.size.term(v), S],
            [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.mul{64n, Li.Ex.v{1n}}, Li.Ex.k{210n}}}, Li.Hy{64n, Li.Ex.v{1n}, Li.Ex.v{2n}}],
            Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{5200n}}, Li.Ex.add{Li.Ex.mul{64n, Li.Ex.v{2n}}, Li.Ex.k{8192n}}, {==}, (hc1, (hvS, {==}))))
      +hthen : BlocksLe([Fa.Block.pap(k, False{}), Fa.Block.pap(k, True{}), Fl.Block{Nt.Fn.def{Nt.Side.tree{}, k, 3n}, Fl.Way.frame{}, 1n, Fl.Code.jump{Nt.Fn.tree(k), [Fl.Atom.loc{0n}]}}], M) =
        (K.le.trans(Nat.mul(16n, BlockTop(Fa.Block.pap(k, False{}))), 8192n, M, block.pap.top(k, False{}), h8192),
          (K.le.trans(Nat.mul(16n, BlockTop(Fa.Block.pap(k, True{}))), 8192n, M, block.pap.top(k, True{}), h8192),
            (K.le.trans(Nat.mul(16n, BlockTop(Fl.Block{Nt.Fn.def{Nt.Side.tree{}, k, 3n}, Fl.Way.frame{}, 1n, Fl.Code.jump{Nt.Fn.tree(k), [Fl.Atom.loc{0n}]}})), 8192n, M, block.tree3.top(k), h8192), Unit{})))
      flat.blocks.le(rf, Nt.Fn.tree(k), 1n, [Fa.Block.pap(k, False{}), Fa.Block.pap(k, True{}), Fl.Block{Nt.Fn.def{Nt.Side.tree{}, k, 3n}, Fl.Way.frame{}, 1n, Fl.Code.jump{Nt.Fn.tree(k), [Fl.Atom.loc{0n}]}}], M, hmain, hkids, hthen)
    case Nt.Side.tree{} Nv.Sig.run{}:
      +M = Nat.add(Nat.mul(64n, S), 8192n)
      +c0 : Cd0.Code = Cd0.Code.cut{[Cd0.Atom.nil{}, Cd0.Atom.nil{}, Cd0.Atom.nil{}], Nv.Out.code(Nv.Term.out(sg, v, Nil{}, Some{k}, None{}, Nil{}))}
      %Equal.sym(Cd0.Def, Who.Def.with(fd, Cd0.Def.run{k, c0}), Cd0.Def.run{k, Who.Code.with(fd, c0)}, def.with.run(fd, k, c0)) :
        BlocksLe(Fa.Def.tree(ns, _), M)
      Unit{}

# Runtime and Start bounds (abstracting Rt.Layout)
# ------------------------------------------------

def funs.top.by.rto(+fs: List<&2, Nt.Fun>, h: Le(Rto.Funs.top(fs, 8n), 64n)) ->
  Le(Lk.Bodies.top(Ls.Funs.bodies(fs, Nil{}), 8n), 64n):
  K.le.trans(Lk.Bodies.top(Ls.Funs.bodies(fs, Nil{}), 8n), Rto.Funs.top(fs, 8n), 64n,
    Rto.funs.top.le(fs, 8n, 8n, {==}), h)

def rt.bodies.top.ast(+y: Rt.Layout) -> Le(Rto.Funs.top(Rt.Runtime.funs.of(y), 8n), 64n):
  {==}

def rt.bodies.top(+y: Rt.Layout) -> Le(Lk.Bodies.top(Ls.Funs.bodies(Rt.Runtime.funs.of(y), Nil{}), 8n), 64n):
  funs.top.by.rto(Rt.Runtime.funs.of(y), rt.bodies.top.ast(y))

def start.ref.top.ast(g: Maybe<&2, Nv.Sig>, +ns: Nm.Trie<Fc.Info>) ->
  Le(Rto.Funs.top(Sl.Blocks.each(Fa.Start.flat(Rt.Rt.start(), ns,
    Cd0.Code.push{Cd0.Code.app{False{}, Cd0.Atom.loc{1n}, Cd0.Atom.loc{0n}}, [Cd0.Atom.loc{0n}],
      Cd0.Code.cut{[Cd0.Atom.nil{}], Nv.Out.code(Nv.Ref.out(Pg.Program.name.main(), g))}})), 8n), 64n):
  match g:
    case None{}:
      {==}
    case Some{Nv.Sig.run{}}:
      {==}
    case Some{Nv.Sig.fun{_}}:
      {==}

def start.ref.top.of(+g: Maybe<&2, Nv.Sig>, +ns: Nm.Trie<Fc.Info>,
  h: Le(Rto.Funs.top(Sl.Blocks.each(Fa.Start.flat(Rt.Rt.start(), ns,
    Cd0.Code.push{Cd0.Code.app{False{}, Cd0.Atom.loc{1n}, Cd0.Atom.loc{0n}}, [Cd0.Atom.loc{0n}],
      Cd0.Code.cut{[Cd0.Atom.nil{}], Nv.Out.code(Nv.Ref.out(Pg.Program.name.main(), g))}})), 8n), 64n)) ->
  Le(Lk.Bodies.top(Ls.Funs.bodies(Sl.Blocks.each(Fa.Start.flat(Rt.Rt.start(), ns,
    Cd0.Code.push{Cd0.Code.app{False{}, Cd0.Atom.loc{1n}, Cd0.Atom.loc{0n}}, [Cd0.Atom.loc{0n}],
      Cd0.Code.cut{[Cd0.Atom.nil{}], Nv.Out.code(Nv.Ref.out(Pg.Program.name.main(), g))}})), Nil{}), 8n), 64n):
  funs.top.by.rto(Sl.Blocks.each(Fa.Start.flat(Rt.Rt.start(), ns,
    Cd0.Code.push{Cd0.Code.app{False{}, Cd0.Atom.loc{1n}, Cd0.Atom.loc{0n}}, [Cd0.Atom.loc{0n}],
      Cd0.Code.cut{[Cd0.Atom.nil{}], Nv.Out.code(Nv.Ref.out(Pg.Program.name.main(), g))}})), h)

def start.ref.top(g: Maybe<&2, Nv.Sig>, +ns: Nm.Trie<Fc.Info>) ->
  Le(Lk.Bodies.top(Ls.Funs.bodies(Sl.Blocks.each(Fa.Start.flat(Rt.Rt.start(), ns,
    Cd0.Code.push{Cd0.Code.app{False{}, Cd0.Atom.loc{1n}, Cd0.Atom.loc{0n}}, [Cd0.Atom.loc{0n}],
      Cd0.Code.cut{[Cd0.Atom.nil{}], Nv.Out.code(Nv.Ref.out(Pg.Program.name.main(), g))}})), Nil{}), 8n), 64n):
  match g:
    case None{}:
      start.ref.top.of(None{}, ns, start.ref.top.ast(None{}, ns))
    case Some{Nv.Sig.run{}}:
      start.ref.top.of(Some{Nv.Sig.run{}}, ns, start.ref.top.ast(Some{Nv.Sig.run{}}, ns))
    case Some{Nv.Sig.fun{+n}}:
      start.ref.top.of(Some{Nv.Sig.fun{n}}, ns, start.ref.top.ast(Some{Nv.Sig.fun{n}}, ns))

# Section 6: Whole-program Bodies.top bound and Spb.program.plain.frames
# ----------------------------------------------------------------------

def BodiesLe(bs: List<&2, Cd.Body>, +M: Nat) -> Data:
  match bs:
    case Nil{}:
      Unit
    case Con{b, rest}:
      K.P2(Le(Nat.mul(16n, Body.top(b)), M), BodiesLe(rest, M))

def bodies.top.le(bs: List<&2, Cd.Body>, +m: Nat, +M: Nat, hm: Le(Nat.mul(16n, m), M), hbs: BodiesLe(bs, M)) ->
  Le(Nat.mul(16n, Lk.Bodies.top(bs, m)), M):
  match bs hbs:
    case Nil{} _:
      hm
    case Con{Cd.Body{_, +k, _, _}, +rest} hp:
      (hk, hr) = hp
      bodies.top.le(rest, Nat.max(k, m), M, mul.max.le(k, m, M, hk, hm), hr)

def bodies.top.app(bs: List<&2, Cd.Body>, +cs: List<&2, Cd.Body>, +m: Nat) ->
  {Lk.Bodies.top(List.append(&2, Cd.Body, bs, cs), m) == Lk.Bodies.top(cs, Lk.Bodies.top(bs, m)) : Nat}:
  match bs:
    case Nil{}:
      {==}
    case Con{Cd.Body{_, +k, _, _}, +rest}:
      bodies.top.app(rest, cs, Nat.max(k, m))

def funs.bodies.app(fs: List<&2, Nt.Fun>, +r: List<&2, Cd.Body>) ->
  {Ls.Funs.bodies(fs, r) == List.append(&2, Cd.Body, Ls.Funs.bodies(fs, Nil{}), r) : List<&2, Cd.Body>}:
  match fs:
    case Nil{}:
      {==}
    case Con{+f, +rest}:
      Equal.cong(List<&2, Cd.Body>, List<&2, Cd.Body>, cs => Con{Cd.Fun.body(f), cs}, Ls.Funs.bodies(rest, r), List.append(&2, Cd.Body, Ls.Funs.bodies(rest, Nil{}), r), funs.bodies.app(rest, r))

def blocks.each.bodies(bs: List<&2, Fl.Block>, +r: List<&2, Cd.Body>, +M: Nat, hbs: BlocksLe(bs, M), hr: BodiesLe(r, M)) ->
  BodiesLe(Ls.Funs.bodies(Sl.Blocks.each(bs), r), M):
  match bs hbs:
    case Nil{} _:
      hr
    case Con{_, +rest} hp:
      (hb, hrest) = hp
      (hb, blocks.each.bodies(rest, r, M, hrest, hr))

def BodiesLe.raw(bs: List<&2, Cd.Body>, +K0: Nat) -> Data:
  match bs:
    case Nil{}:
      Unit
    case Con{b, rest}:
      K.P2(Le(Body.top(b), K0), BodiesLe.raw(rest, K0))

def bodies.le.top(bs: List<&2, Cd.Body>, +m: Nat, +K0: Nat, h: Le(Lk.Bodies.top(bs, m), K0)) ->
  K.P2(Le(m, K0), BodiesLe.raw(bs, K0)):
  match bs h:
    case Nil{} h0:
      (h0, Unit{})
    case Con{Cd.Body{_, +k, _, _}, +rest} h0:
      +r = bodies.le.top(rest, Nat.max(k, m), K0, h0)
      +hkm : Le(Nat.max(k, m), K0) = K.p2.fst(Le(Nat.max(k, m), K0), BodiesLe.raw(rest, K0), r)
      +hrest : BodiesLe.raw(rest, K0) = K.p2.snd(Le(Nat.max(k, m), K0), BodiesLe.raw(rest, K0), r)
      (K.le.trans(m, Nat.max(k, m), K0, le.max.r(k, m), hkm), (K.le.trans(k, Nat.max(k, m), K0, le.max.l(k, m), hkm), hrest))

def bodies.raw.to.le(bs: List<&2, Cd.Body>, +K0: Nat, +M: Nat, hraw: BodiesLe.raw(bs, K0), +hK: Le(Nat.mul(16n, K0), M)) -> BodiesLe(bs, M):
  match bs hraw:
    case Nil{} _:
      Unit{}
    case Con{+b, +rest} hp:
      (hb, hr) = hp
      (K.le.trans(Nat.mul(16n, Body.top(b)), Nat.mul(16n, K0), M, mul.le.r(16n, Body.top(b), K0, hb), hK), bodies.raw.to.le(rest, K0, M, hr, hK))

def bodies.le.app(bs: List<&2, Cd.Body>, +cs: List<&2, Cd.Body>, +M: Nat, hbs: BodiesLe(bs, M), hcs: BodiesLe(cs, M)) ->
  BodiesLe(List.append(&2, Cd.Body, bs, cs), M):
  match bs hbs:
    case Nil{} _:
      hcs
    case Con{_, +rest} hp:
      (hb, hr) = hp
      (hb, bodies.le.app(rest, cs, M, hr, hcs))

# Trie invariants for Defs.of(ds) and Defs.ifaces(ds, fd, sg, t)
# --------------------------------------------------------------

def MaybeSizeLe(m: Maybe<&2, Bk.Def>, S: Nat) -> Data:
  match m:
    case Some{d}:
      Le(Pg.Form.size.term(Pl.Def.term(d)), S)
    case None{}:
      Unit

def def.core.size(d0: Bk.Def, +rest: List<&2, Bk.Def>) -> Le(Pg.Form.size.term(Pl.Def.term(Bd.Def.core(d0))), Pg.Form.size.defs(Con{d0, rest})):
  match d0:
    case Bk.Def{+k, +T, +v, _}:
      Li.lin([Pg.Form.size.name(k), Pg.Form.size.term(T), Pg.Form.size.term(v), Pg.Form.size.defs(rest)], Nil{},
        Li.Ex.v{2n}, Li.Ex.add{Li.Ex.k{5n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}}, Li.Ex.v{3n}}}, {==}, {==})

def defs.tail.size(d0: Bk.Def, +rest: List<&2, Bk.Def>) -> Le(Pg.Form.size.defs(rest), Pg.Form.size.defs(Con{d0, rest})):
  match d0:
    case Bk.Def{+k, +T, +v, _}:
      Li.lin([Pg.Form.size.name(k), Pg.Form.size.term(T), Pg.Form.size.term(v), Pg.Form.size.defs(rest)], Nil{},
        Li.Ex.v{3n}, Li.Ex.add{Li.Ex.k{5n}, Li.Ex.add{Li.Ex.add{Li.Ex.k{7n}, Li.Ex.add{Li.Ex.k{3n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}}, Li.Ex.v{3n}}}, {==}, {==})

def maybe.size.mono(m: Maybe<&2, Bk.Def>, +a: Nat, +b: Nat, h: MaybeSizeLe(m, a), hab: Le(a, b)) -> MaybeSizeLe(m, b):
  match m h:
    case Some{+d} h0:
      K.le.trans(Pg.Form.size.term(Pl.Def.term(d)), a, b, h0, hab)
    case None{} _:
      Unit{}

def defs.get.size.if(eq: Bool, +k: List<&2, Word(8n)>, +d0: Bk.Def, +rest: List<&2, Bk.Def>,
  heq: {Sd.Name.is_eq(k, Bd.Def.name(d0)) == eq : Bool},
  ih: MaybeSizeLe(Nm.Trie.get(Bk.Def, k, Bd.Defs.of(rest)), Pg.Form.size.defs(rest))) ->
  MaybeSizeLe(Nm.Trie.get(Bk.Def, k, Nm.Trie.set(Bk.Def, Bd.Def.name(d0), Some{Bd.Def.core(d0)}, Bd.Defs.of(rest))), Pg.Form.size.defs(Con{d0, rest})):
  match eq heq:
    case True{} h0:
      +ek = Np.name.eq(k, Bd.Def.name(d0), h0)
      %Equal.sym(List<&2, Word(8n)>, k, Bd.Def.name(d0), ek) :
        MaybeSizeLe(Nm.Trie.get(Bk.Def, _, Nm.Trie.set(Bk.Def, Bd.Def.name(d0), Some{Bd.Def.core(d0)}, Bd.Defs.of(rest))), Pg.Form.size.defs(Con{d0, rest}))
      %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, Bd.Def.name(d0), Nm.Trie.set(Bk.Def, Bd.Def.name(d0), Some{Bd.Def.core(d0)}, Bd.Defs.of(rest))), Some{Bd.Def.core(d0)}, Np.get.same(Bk.Def, Bd.Def.name(d0), Some{Bd.Def.core(d0)}, Bd.Defs.of(rest))) :
        MaybeSizeLe(_, Pg.Form.size.defs(Con{d0, rest}))
      def.core.size(d0, rest)
    case False{} h0:
      %Equal.sym(Maybe<&2, Bk.Def>, Nm.Trie.get(Bk.Def, k, Nm.Trie.set(Bk.Def, Bd.Def.name(d0), Some{Bd.Def.core(d0)}, Bd.Defs.of(rest))), Nm.Trie.get(Bk.Def, k, Bd.Defs.of(rest)), Np.get.other(Bk.Def, k, Bd.Def.name(d0), Some{Bd.Def.core(d0)}, Bd.Defs.of(rest), h0)) :
        MaybeSizeLe(_, Pg.Form.size.defs(Con{d0, rest}))
      maybe.size.mono(Nm.Trie.get(Bk.Def, k, Bd.Defs.of(rest)), Pg.Form.size.defs(rest), Pg.Form.size.defs(Con{d0, rest}), ih, defs.tail.size(d0, rest))

def defs.get.size(ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) ->
  MaybeSizeLe(Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), Pg.Form.size.defs(ds)):
  match ds:
    case Nil{}:
      Unit{}
    case Con{+d0, +rest}:
      defs.get.size.if(Sd.Name.is_eq(k, Bd.Def.name(d0)), k, d0, rest, {==}, defs.get.size(rest, k))

def iface.of.args(i: Fc.Info, +d: Bk.Def) -> {Info.args(Bd.Iface.info(Some{Bd.Iface.of(i, d)})) == Info.args(i) : List<&2, Bool>}:
  match i:
    case Fc.Info{_, _, None{}, _, _}:
      {==}
    case Fc.Info{_, _, Some{Fc.Body{_, _}}, _, _}:
      {==}
    case Fc.Info{_, _, Some{Fc.Body.val{_}}, _, _}:
      {==}
    case Fc.Info{_, _, Some{Fc.Body.rec{_, _}}, _, _}:
      {==}

def def.iface.args.few(+fd: Bool, +sg: Nm.Trie<Nv.Sig>, +t: Nm.Trie<Bk.Def>, d: Bk.Def) ->
  Le(List.length(&2, Bool, Info.args(Bd.Iface.info(Some{Bd.Def.iface(fd, sg, t, d)}))), 19n):
  match d:
    case Bk.Def{+k, +T, +v, +o}:
      +d0 : Bk.Def = Bk.Def{k, T, v, o}
      +inf = Fc.Def.info(d0, u => Bd.Def.code(fd, sg, d0), Pm.Prims.at(t, k))
      %Equal.sym(List<&2, Bool>, Info.args(Bd.Iface.info(Some{Bd.Iface.of(inf, d0)})), Info.args(inf), iface.of.args(inf, d0)) :
        Le(List.length(&2, Bool, _), 19n)
      Si.args.few(Nv.Term.is_fun(v), v)

def ifaces.get.args.few.if(eq: Bool, +k: List<&2, Word(8n)>, +d0: Bk.Def, +rest: List<&2, Bk.Def>, +fd: Bool, +sg: Nm.Trie<Nv.Sig>, +t: Nm.Trie<Bk.Def>,
  heq: {Sd.Name.is_eq(k, Bd.Def.name(Bd.Def.core(d0))) == eq : Bool},
  ih: Le(List.length(&2, Bool, Info.args(Bd.Iface.info(Nm.Trie.get(Bd.Iface, k, Bd.Defs.ifaces(rest, fd, sg, t))))), 19n)) ->
  Le(List.length(&2, Bool, Info.args(Bd.Iface.info(Nm.Trie.get(Bd.Iface, k, Nm.Trie.set(Bd.Iface, Bd.Def.name(Bd.Def.core(d0)), Some{Bd.Def.iface(fd, sg, t, Bd.Def.core(d0))}, Bd.Defs.ifaces(rest, fd, sg, t)))))), 19n):
  match eq heq:
    case True{} h0:
      +c = Bd.Def.core(d0)
      +ek = Np.name.eq(k, Bd.Def.name(c), h0)
      %Equal.sym(List<&2, Word(8n)>, k, Bd.Def.name(c), ek) :
        Le(List.length(&2, Bool, Info.args(Bd.Iface.info(Nm.Trie.get(Bd.Iface, _, Nm.Trie.set(Bd.Iface, Bd.Def.name(c), Some{Bd.Def.iface(fd, sg, t, c)}, Bd.Defs.ifaces(rest, fd, sg, t)))))), 19n)
      %Equal.sym(Maybe<&2, Bd.Iface>, Nm.Trie.get(Bd.Iface, Bd.Def.name(c), Nm.Trie.set(Bd.Iface, Bd.Def.name(c), Some{Bd.Def.iface(fd, sg, t, c)}, Bd.Defs.ifaces(rest, fd, sg, t))), Some{Bd.Def.iface(fd, sg, t, c)}, Np.get.same(Bd.Iface, Bd.Def.name(c), Some{Bd.Def.iface(fd, sg, t, c)}, Bd.Defs.ifaces(rest, fd, sg, t))) :
        Le(List.length(&2, Bool, Info.args(Bd.Iface.info(_))), 19n)
      def.iface.args.few(fd, sg, t, c)
    case False{} h0:
      +c = Bd.Def.core(d0)
      %Equal.sym(Maybe<&2, Bd.Iface>, Nm.Trie.get(Bd.Iface, k, Nm.Trie.set(Bd.Iface, Bd.Def.name(c), Some{Bd.Def.iface(fd, sg, t, c)}, Bd.Defs.ifaces(rest, fd, sg, t))), Nm.Trie.get(Bd.Iface, k, Bd.Defs.ifaces(rest, fd, sg, t)), Np.get.other(Bd.Iface, k, Bd.Def.name(c), Some{Bd.Def.iface(fd, sg, t, c)}, Bd.Defs.ifaces(rest, fd, sg, t), h0)) :
        Le(List.length(&2, Bool, Info.args(Bd.Iface.info(_))), 19n)
      ih

def ifaces.get.args.few(ds: List<&2, Bk.Def>, +fd: Bool, +sg: Nm.Trie<Nv.Sig>, +t: Nm.Trie<Bk.Def>, +k: List<&2, Word(8n)>) ->
  Le(List.length(&2, Bool, Info.args(Bd.Iface.info(Nm.Trie.get(Bd.Iface, k, Bd.Defs.ifaces(ds, fd, sg, t))))), 19n):
  match ds:
    case Nil{}:
      {==}
    case Con{+d0, +rest}:
      ifaces.get.args.few.if(Sd.Name.is_eq(k, Bd.Def.name(Bd.Def.core(d0))), k, d0, rest, fd, sg, t, {==}, ifaces.get.args.few(rest, fd, sg, t, k))

def def.bodies.le(+ds: List<&2, Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +ifs: Nm.Trie<Bd.Iface>, +fd: Bool, +t: Nm.Trie<Bk.Def>, +s: Nt.Side, d: Bk.Def, +r: List<&2, Cd.Body>,
  eifs: {ifs == Bd.Defs.ifaces(ds, fd, sg, t) : Nm.Trie<Bd.Iface>},
  hd: Le(Pg.Form.size.term(Pl.Def.term(d)), Pg.Form.size.defs(ds)),
  hr: BodiesLe(r, Nat.add(Nat.mul(64n, Pg.Form.size.defs(ds)), 8192n))) ->
  BodiesLe(Ls.Funs.bodies(Sl.Home.funs(Bup.Def.blocks(Bd.Known{0n, sg, ifs, fd}, s, d)), r), Nat.add(Nat.mul(64n, Pg.Form.size.defs(ds)), 8192n)):
  match d hd:
    case Bk.Def{+k, +T1, +v, +o} hvS:
      +S = Pg.Form.size.defs(ds)
      +M = Nat.add(Nat.mul(64n, S), 8192n)
      +d0 : Bk.Def = Bk.Def{k, T1, v, o}
      +ns0 = Bd.Scope.infos(Bd.Scope.of(Bd.Def.names(d0), ifs))
      +i0 = Bd.Iface.info(Nm.Trie.get(Bd.Iface, k, ifs))
      +cd = Who.Def.with(fd, Nv.Def.code(sg, d0))
      +ns = def.blocks.ns(s, ns0, i0, cd)
      +ds0 = Info.args(i0)
      +bs = Pl.Side.blocks(s, ns, ds0, cd)
      +eb : {Bup.Def.blocks(Bd.Known{0n, sg, ifs, fd}, s, d0) == bs : List<&2, Fl.Block>} =
        Equal.trans(List<&2, Fl.Block>,
          Bup.Opt.blocks(Bd.Side.opt(s, 0n, ns0, i0, Bd.Def.code(fd, sg, d0))),
          Bup.Opt.blocks(Bd.Side.opt(s, 0n, ns0, i0, cd)),
          bs,
          Equal.cong(Cd0.Def, List<&2, Fl.Block>, c => Bup.Opt.blocks(Bd.Side.opt(s, 0n, ns0, i0, c)),
            Bd.Def.code(fd, sg, d0), cd, def.code.with(fd, sg, d0)),
          side.opt.plain(s, ns0, i0, cd))
      +hds0 : Le(List.length(&2, Bool, ds0), 19n) =
        (%Equal.sym(Nm.Trie<Bd.Iface>, ifs, Bd.Defs.ifaces(ds, fd, sg, t), eifs) : Le(List.length(&2, Bool, Info.args(Bd.Iface.info(Nm.Trie.get(Bd.Iface, k, _)))), 19n);
         ifaces.get.args.few(ds, fd, sg, t, k))
      %Equal.sym(List<&2, Fl.Block>, Bup.Def.blocks(Bd.Known{0n, sg, ifs, fd}, s, d0), bs, eb) : BodiesLe(Ls.Funs.bodies(Sl.Home.funs(_), r), M)
      %Equal.sym(List<&2, Nt.Fun>, Sl.Home.funs(bs), Sl.Blocks.each(bs), Pe.side(s, ns, ds0, cd)) : BodiesLe(Ls.Funs.bodies(_, r), M)
      blocks.each.bodies(bs, r, M, side.blocks.le(s, Nv.Sig.of(Nv.Term.is_fun(v), Nv.Term.arity(v)), fd, sg, ns, ds0, k, v, S, hds0, hvS), hr)

def part.con.le(md: Maybe<&2, Bk.Def>, +ds: List<&2, Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +ifs: Nm.Trie<Bd.Iface>, +fd: Bool, +t: Nm.Trie<Bk.Def>, +h: Nt.Home, +s: Nt.Side, +ps: List<&2, Fs.Part>, +base: List<&2, Cd.Body>,
  eifs: {ifs == Bd.Defs.ifaces(ds, fd, sg, t) : Nm.Trie<Bd.Iface>},
  hmd: MaybeSizeLe(md, Pg.Form.size.defs(ds)),
  hrest: BodiesLe(Ls.Parts.bodies(Ss.Parts.native(ps), base), Nat.add(Nat.mul(64n, Pg.Form.size.defs(ds)), 8192n))) ->
  BodiesLe(Ls.Parts.bodies(Ss.Parts.native(Bup.Part.con(md, h, s, Bd.Known{0n, sg, ifs, fd}, ps)), base), Nat.add(Nat.mul(64n, Pg.Form.size.defs(ds)), 8192n)):
  match md hmd:
    case None{} _:
      hrest
    case Some{+d0} hd0:
      def.bodies.le(ds, sg, ifs, fd, t, s, d0, Ls.Parts.bodies(Ss.Parts.native(ps), base), eifs, hd0, hrest)

def parts.bodies.le(hs: List<&2, Nt.Home>, +ds: List<&2, Bk.Def>, +sg: Nm.Trie<Nv.Sig>, +ifs: Nm.Trie<Bd.Iface>, +fd: Bool, +t: Nm.Trie<Bk.Def>, +base: List<&2, Cd.Body>,
  +eifs: {ifs == Bd.Defs.ifaces(ds, fd, sg, t) : Nm.Trie<Bd.Iface>},
  hbase: BodiesLe(base, Nat.add(Nat.mul(64n, Pg.Form.size.defs(ds)), 8192n))) ->
  BodiesLe(Ls.Parts.bodies(Ss.Parts.native(Bup.Homes.parts(hs, Bd.Defs.of(ds), Bd.Known{0n, sg, ifs, fd})), base), Nat.add(Nat.mul(64n, Pg.Form.size.defs(ds)), 8192n)):
  match hs:
    case Nil{}:
      hbase
    case Con{Nt.Home.rt{}, +rest}:
      parts.bodies.le(rest, ds, sg, ifs, fd, t, base, eifs, hbase)
    case Con{Nt.Home.def{+s, +k}, +rest}:
      part.con.le(Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), ds, sg, ifs, fd, t, Nt.Home.def{s, k}, s, Bup.Homes.parts(rest, Bd.Defs.of(ds), Bd.Known{0n, sg, ifs, fd}), base,
        eifs, defs.get.size(ds, k), parts.bodies.le(rest, ds, sg, ifs, fd, t, base, eifs, hbase))

def start.bodies.le(+sg: Nm.Trie<Nv.Sig>, +ifs: Nm.Trie<Bd.Iface>, +fd: Bool, +S: Nat) ->
  BodiesLe(Ls.Funs.bodies(Sl.Home.funs(Bup.Start.blocks(Bd.Known{0n, sg, ifs, fd})), Nil{}), Nat.add(Nat.mul(64n, S), 8192n)):
  +M = Nat.add(Nat.mul(64n, S), 8192n)
  +ns = Bd.Scope.infos(Bd.Scope.of([Pg.Program.name.main()], ifs))
  +c = Nv.Book.start(sg, Pg.Program.name.main())
  +bs = Fa.Start.flat(Rt.Rt.start(), ns, c)
  %Equal.sym(List<&2, Nt.Fun>, Sl.Home.funs(bs), Sl.Blocks.each(bs), Pe.start(Rt.Rt.start(), ns, c)) : BodiesLe(Ls.Funs.bodies(_, Nil{}), M)
  +raw = K.p2.snd(Le(8n, 64n), BodiesLe.raw(Ls.Funs.bodies(Sl.Blocks.each(bs), Nil{}), 64n),
    bodies.le.top(Ls.Funs.bodies(Sl.Blocks.each(bs), Nil{}), 8n, 64n, start.ref.top(Nm.Trie.get(Nv.Sig, Pg.Program.name.main(), sg), ns)))
  bodies.raw.to.le(Ls.Funs.bodies(Sl.Blocks.each(bs), Nil{}), 64n, M, raw,
    Li.lin([S], Nil{}, Li.Ex.k{1024n}, Li.Ex.add{Li.Ex.mul{64n, Li.Ex.v{0n}}, Li.Ex.k{8192n}}, {==}, {==}))

def base.bodies.le(+rs: List<&2, Nt.Fun>, +sg: Nm.Trie<Nv.Sig>, +ifs: Nm.Trie<Bd.Iface>, +fd: Bool, +S: Nat,
  hrt0: Le(Lk.Bodies.top(Ls.Funs.bodies(rs, Nil{}), 8n), 64n)) ->
  BodiesLe(Ls.Funs.bodies(rs, Ls.Funs.bodies(Sl.Home.funs(Bup.Start.blocks(Bd.Known{0n, sg, ifs, fd})), Nil{})), Nat.add(Nat.mul(64n, S), 8192n)):
  +M = Nat.add(Nat.mul(64n, S), 8192n)
  +st = Ls.Funs.bodies(Sl.Home.funs(Bup.Start.blocks(Bd.Known{0n, sg, ifs, fd})), Nil{})
  %Equal.sym(List<&2, Cd.Body>, Ls.Funs.bodies(rs, st), List.append(&2, Cd.Body, Ls.Funs.bodies(rs, Nil{}), st), funs.bodies.app(rs, st)) : BodiesLe(_, M)
  +raw = K.p2.snd(Le(8n, 64n), BodiesLe.raw(Ls.Funs.bodies(rs, Nil{}), 64n),
    bodies.le.top(Ls.Funs.bodies(rs, Nil{}), 8n, 64n, hrt0))
  +hrt : BodiesLe(Ls.Funs.bodies(rs, Nil{}), M) =
    bodies.raw.to.le(Ls.Funs.bodies(rs, Nil{}), 64n, M, raw,
      Li.lin([S], Nil{}, Li.Ex.k{1024n}, Li.Ex.add{Li.Ex.mul{64n, Li.Ex.v{0n}}, Li.Ex.k{8192n}}, {==}, {==}))
  bodies.le.app(Ls.Funs.bodies(rs, Nil{}), st, M, hrt, start.bodies.le(sg, ifs, fd, S))

def source.top.le.of(+rs: List<&2, Nt.Fun>, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>,
  hrt0: Le(Lk.Bodies.top(Ls.Funs.bodies(rs, Nil{}), 8n), 64n)) ->
  Le(Nat.mul(16n, Lk.Bodies.top(Ls.Source.bodies(Rup.Source{rs, Sl.Home.funs(Bup.Start.blocks(Bd.Known.of(0n, ds))), Ss.Parts.native(Bup.Homes.parts(hs, Bd.Defs.of(ds), Bd.Known.of(0n, ds)))}), 8n)),
     Nat.add(Nat.mul(64n, Pg.Form.size.defs(ds)), 8192n)):
  +S = Pg.Form.size.defs(ds)
  +M = Nat.add(Nat.mul(64n, S), 8192n)
  +t = Bd.Defs.of(ds)
  +fd = Fx.Book.is_found_whole(Bd.Known.work(t), ds)
  +sg = Nv.Sigs.of(ds)
  +ifs = Bd.Defs.ifaces(ds, fd, sg, t)
  +base = Ls.Funs.bodies(rs, Ls.Funs.bodies(Sl.Home.funs(Bup.Start.blocks(Bd.Known{0n, sg, ifs, fd})), Nil{}))
  +bs = Ls.Parts.bodies(Ss.Parts.native(Bup.Homes.parts(hs, t, Bd.Known{0n, sg, ifs, fd})), base)
  +hbs : BodiesLe(bs, M) =
    parts.bodies.le(hs, ds, sg, ifs, fd, t, base, {==}, base.bodies.le(rs, sg, ifs, fd, S, hrt0))
  bodies.top.le(bs, 8n, M, Li.lin([S], Nil{}, Li.Ex.k{128n}, Li.Ex.add{Li.Ex.mul{64n, Li.Ex.v{0n}}, Li.Ex.k{8192n}}, {==}, {==}), hbs)

def prog.source.eq(+ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>) ->
  {Ss.Prog.source(Bup.Book.prog(0n, ds, hs)) == Rup.Source{Rt.Runtime.funs.of(Rt.Layout.main()), Sl.Home.funs(Bup.Start.blocks(Bd.Known.of(0n, ds))), Ss.Parts.native(Bup.Homes.parts(hs, Bd.Defs.of(ds), Bd.Known.of(0n, ds)))} : Rup.Source}:
  Se.source.same(
    Ss.Prog.source(Bup.Book.prog(0n, ds, hs)),
    Rup.Source{Rt.Runtime.funs.of(Rt.Layout.main()), Sl.Home.funs(Bup.Start.blocks(Bd.Known.of(0n, ds))), Ss.Parts.native(Bup.Homes.parts(hs, Bd.Defs.of(ds), Bd.Known.of(0n, ds)))},
    (Se.runtime.eq(), ({==}, {==})))

def source.top.le.lay(+y: Rt.Layout, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>) ->
  Le(Nat.mul(16n, Lk.Bodies.top(Ls.Source.bodies(Rup.Source{Rt.Runtime.funs.of(y), Sl.Home.funs(Bup.Start.blocks(Bd.Known.of(0n, ds))), Ss.Parts.native(Bup.Homes.parts(hs, Bd.Defs.of(ds), Bd.Known.of(0n, ds)))}), 8n)),
     Nat.add(Nat.mul(64n, Pg.Form.size.defs(ds)), 8192n)):
  source.top.le.of(Rt.Runtime.funs.of(y), ds, hs, rt.bodies.top(y))

def program.plain.frames.lay(+y: Rt.Layout, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +L: Nat, +m: Word(64n),
  big: {Nat.is_le(Nat.add(Nat.add(Nat.mul(64n, Nat.add(Pg.Form.size.defs(ds), L)), 16777216n), Nat.mul(960n, Pg.Form.size.defs(ds))), Nat.mul(65536n, Ls.Pages(m))) == True{} : Bool}) ->
  {Nat.is_le(U32.to_nat(Lk.Frames.pages(U32.from_nat(Lk.Bodies.top(Ls.Source.bodies(Rup.Source{Rt.Runtime.funs.of(y), Sl.Home.funs(Bup.Start.blocks(Bd.Known.of(0n, ds))), Ss.Parts.native(Bup.Homes.parts(hs, Bd.Defs.of(ds), Bd.Known.of(0n, ds)))}), 8n)))), Ls.Pages(m)) == True{} : Bool}:
  frames.pages.le(Pg.Form.size.defs(ds), L, m,
    Lk.Bodies.top(Ls.Source.bodies(Rup.Source{Rt.Runtime.funs.of(y), Sl.Home.funs(Bup.Start.blocks(Bd.Known.of(0n, ds))), Ss.Parts.native(Bup.Homes.parts(hs, Bd.Defs.of(ds), Bd.Known.of(0n, ds)))}), 8n),
    source.top.le.lay(y, ds, hs), big)

# FACT: Spb.program.plain.frames
def Spb.program.plain.frames(ds, hs, hs.ok, L, m, big):
  %Equal.sym(Rup.Source,
    Ss.Prog.source(Bup.Book.prog(0n, ds, hs)),
    Rup.Source{Rt.Runtime.funs.of(Rt.Layout.main()), Sl.Home.funs(Bup.Start.blocks(Bd.Known.of(0n, ds))), Ss.Parts.native(Bup.Homes.parts(hs, Bd.Defs.of(ds), Bd.Known.of(0n, ds)))},
    prog.source.eq(ds, hs)) :
    {Nat.is_le(U32.to_nat(Lk.Frames.pages(U32.from_nat(Lk.Bodies.top(Ls.Source.bodies(_), 8n)))), Ls.Pages(m)) == True{} : Bool}
  program.plain.frames.lay(Rt.Layout.main(), ds, hs, L, m, big)
