# SPIR-V Build: the frames of a plain-code program fit in the pages granted by Spirv.need
# =======================================================================================
#
# Proves Spb.program.plain.frames by reusing plain_code.bend's stronger local-count bound
# 16 * Bodies.top(bs, 8n) <= 64 * Pg.Form.size.defs(ds) + 5256 <= 64 * Pg.Form.size.defs(ds) + 8192,
# then converting to Lk.Frames.pages without unfolding large runtime or memory constants.

import Base
import ../../tuning.bend as Tune
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/sums.bend as U
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Book/impl.bend as Bk
import ../../../../Program/impl.bend as Pg
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Compiler/Native/impl.bend as Nt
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
import ../../Code/impl.bend as Cd
import ../../Link/impl.bend as Lk
import ../../Link/spec.bend as Ls
import ../program.bend as Spb
import ./status.bend as St
import ./plain_code.bend as Plc
import ../../../../Shared/proofs/nums.bend as Nu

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

def mul.le.r(k: Nat, +a: Nat, +b: Nat, +h: Le(a, b)) -> Le(Nat.mul(k, a), Nat.mul(k, b)):
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      Li.lin([a, b, Nat.mul(p, a), Nat.mul(p, b)],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{3n}}],
        Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{3n}}, {==}, (h, (mul.le.r(p, a, b, h), {==})))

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

def times2.thirteen(+n: Nat) -> {Q.times2(13n, n) == Nat.mul(Nu.n8192(), n) : Nat}:
  %K.add.zero(n) : {Q.times2(13n, _) == Nat.mul(Nu.n8192(), n) : Nat}
  times2.mul.step(13n, 1n, n)

def fits.times2(k: Nat, +w: Nat, +n: Nat, h: {N.fits(w, n) == True{} : Bool}) -> {N.fits(Nat.add(k, w), Q.times2(k, n)) == True{} : Bool}:
  match k:
    case 0n:
      h
    case 1n+(+p):
      %Q.times2.out(p, n) : {N.fits(1n+Nat.add(p, w), _) == True{} : Bool}
      Q.fits.double(Q.times2(p, n), Nat.add(p, w), fits.times2(p, w, n, h))

def fill16.eq() -> {N.to(Nu.n16(), Sd.Word.fill(Nu.n16(), True{})) == Nu.n65535() : Nat}:
  +w16 = Sd.Word.fill(Nu.n16(), True{})
  +w32 = Sd.Word.pad(Nu.n16(), Nu.n16(), w16)
  +einc : {U32.to_nat(65536) == 1n+N.to(Nu.n32(), w32) : Nat} = N.inc.nat(Nu.n32(), w32)
  +epad : {N.to(Nu.n32(), w32) == N.to(Nu.n16(), w16) : Nat} = N.to.pad(Nu.n16(), Nu.n16(), w16)
  +e1 : {1n+N.to(Nu.n16(), w16) == 1n+Nu.n65535() : Nat} =
    Equal.trans(Nat, 1n+N.to(Nu.n16(), w16), 1n+N.to(Nu.n32(), w32), 1n+Nu.n65535(),
      Equal.cong(Nat, Nat, x => 1n+x, N.to(Nu.n16(), w16), N.to(Nu.n32(), w32), Equal.sym(Nat, N.to(Nu.n32(), w32), N.to(Nu.n16(), w16), epad)),
      Equal.trans(Nat, 1n+N.to(Nu.n32(), w32), U32.to_nat(65536), 1n+Nu.n65535(),
        Equal.sym(Nat, U32.to_nat(65536), 1n+N.to(Nu.n32(), w32), einc),
        K.most.number()))
  K.succ.inj(N.to(Nu.n16(), w16), Nu.n65535(), e1)

def fits16.max() -> {N.fits(Nu.n16(), Nu.n65535()) == True{} : Bool}:
  +w16 = Sd.Word.fill(Nu.n16(), True{})
  +h : {N.fits(Nu.n16(), N.to(Nu.n16(), w16)) == True{} : Bool} =
    N.eq.fits(Nu.n16(), N.to(Nu.n16(), w16), Equal.cong(Word(Nu.n16()), Nat, x => N.to(Nu.n16(), x), N.from(Nu.n16(), N.to(Nu.n16(), w16)), w16, Q.inc.to(Nu.n16(), w16)))
  %Equal.sym(Nat, N.to(Nu.n16(), w16), Nu.n65535(), fill16.eq()) : {N.fits(Nu.n16(), _) == True{} : Bool}
  h

def fits32.pages(+m: Word(Nu.n64())) -> {N.fits(Nu.n32(), Nat.mul(Nu.n8192(), Ls.Pages(m))) == True{} : Bool}:
  +p = Ls.Pages(m)
  +hp16 : {N.fits(Nu.n16(), p) == True{} : Bool} = N.fits.le(Nu.n16(), p, Nu.n65535(), min.le.r(Word.to_nat(Nu.n64(), m), Nu.n65535()), fits16.max())
  +ht29 : {N.fits(Nu.n29(), Q.times2(13n, p)) == True{} : Bool} = fits.times2(13n, Nu.n16(), p, hp16)
  +hm29 : {N.fits(Nu.n29(), Nat.mul(Nu.n8192(), p)) == True{} : Bool} =
    (%times2.thirteen(p) : {N.fits(Nu.n29(), _) == True{} : Bool}; ht29)
  N.fits.more(Nu.n29(), 3n, Nat.mul(Nu.n8192(), p), hm29)

def const.budget.u32() -> Li.Le(Nat.add(Nu.n8192(), Nat.add(Nu.n63(), Nat.mul(2n, Nu.n8192()))), U32.to_nat(1051000)):
  +e8192 : {U32.to_nat(8192) == Nu.n8192() : Nat} = {==}
  +e63 : {U32.to_nat(63) == Nu.n63() : Nat} = {==}
  +u1 = Gn.Times(2n, 8192)
  +u2 = U32.add(63, u1)
  +u3 = U32.add(8192, u2)
  %e8192 : Li.Le(Nat.add(_, Nat.add(Nu.n63(), Nat.mul(2n, _))), U32.to_nat(1051000))
  %e63 : Li.Le(Nat.add(U32.to_nat(8192), Nat.add(_, Nat.mul(2n, U32.to_nat(8192)))), U32.to_nat(1051000))
  %Equal.sym(Nat, Nat.mul(2n, U32.to_nat(8192)), U32.to_nat(u1), Gn.lit.mul(2n, 8192, {==})) : Li.Le(Nat.add(U32.to_nat(8192), Nat.add(U32.to_nat(63), _)), U32.to_nat(1051000))
  %Equal.sym(Nat, Nat.add(U32.to_nat(63), U32.to_nat(u1)), U32.to_nat(u2), Gn.lit.add(63, u1, {==})) : Li.Le(Nat.add(U32.to_nat(8192), _), U32.to_nat(1051000))
  %Equal.sym(Nat, Nat.add(U32.to_nat(8192), U32.to_nat(u2)), U32.to_nat(u3), Gn.lit.add(8192, u2, {==})) : Li.Le(_, U32.to_nat(1051000))
  Gn.lit.le(u3, 1051000, {==})

def const.budget.go(+a: Nat, +u262: Nat, +u1051: Nat, +c: Nat,
  h1: Li.Le(a, u1051),
  h2: Li.Le(Nat.mul(8n, Nat.add(Nu.n24(), Nat.add(Nat.mul(2n, u262), u1051))), c)) -> Li.Le(Nat.mul(8n, a), c):
  +b = Nat.add(Nu.n24(), Nat.add(Nat.mul(2n, u262), u1051))
  +hab : Li.Le(a, b) =
    Li.lin([a, u262, u1051],
      [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{2n}}],
      Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{Nu.n24()}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.v{1n}}, Li.Ex.v{2n}}}, {==}, (h1, {==}))
  Me.le.of(Nat.mul(8n, a), c,
    K.le.trans(Nat.mul(8n, a), Nat.mul(8n, b), c, mul.le.r(8n, a, b, Me.le.to(a, b, hab)), Me.le.to(Nat.mul(8n, b), c, h2)))

def const.budget() -> Li.Le(Nat.mul(8n, Nat.add(Nu.n8192(), Nat.add(Nu.n63(), Nat.mul(2n, Nu.n8192())))), Nu.n16777216()):
  const.budget.go(Nat.add(Nu.n8192(), Nat.add(Nu.n63(), Nat.mul(2n, Nu.n8192()))), U32.to_nat(262144), U32.to_nat(1051000), Nu.n16777216(), const.budget.u32(), Bg.enough())

def big.to.frames.ineq(+S: Nat, +L: Nat, +P: Nat, +top: Nat, +C16: Nat, +Y: Nat, +Z: Nat, +W: Nat,
  hconst: Li.Le(Nat.mul(8n, Nat.add(W, Nat.add(Nu.n63(), Nat.mul(2n, W)))), C16),
  htop: Li.Le(Nat.mul(Nu.n16(), top), Nat.add(Nat.mul(Nu.n64(), S), W)),
  hbig: Li.Le(Nat.add(Nat.add(Nat.mul(Nu.n64(), Nat.add(S, L)), C16), Nat.mul(Nu.n960(), S)), Y),
  hY: Li.Le(Y, Nat.mul(8n, Z))) ->
  Li.Le(Nat.add(W, Nat.add(Nu.n63(), Nat.mul(Nu.n32(), top))), Z):
  +h8 : Li.Le(Nat.mul(8n, Nat.add(W, Nat.add(Nu.n63(), Nat.mul(Nu.n32(), top)))), Nat.mul(8n, Z)) =
    Li.lin([S, L, P, top, C16, W, Y, Z],
      [Li.Hy{1n, Li.Ex.mul{8n, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.add{Li.Ex.k{Nu.n63()}, Li.Ex.mul{2n, Li.Ex.v{5n}}}}}, Li.Ex.v{4n}},
       Li.Hy{Nu.n16(), Li.Ex.mul{Nu.n16(), Li.Ex.v{3n}}, Li.Ex.add{Li.Ex.mul{Nu.n64(), Li.Ex.v{0n}}, Li.Ex.v{5n}}},
       Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.mul{Nu.n64(), Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.v{4n}}, Li.Ex.mul{Nu.n960(), Li.Ex.v{0n}}}, Li.Ex.v{6n}},
       Li.Hy{1n, Li.Ex.v{6n}, Li.Ex.mul{8n, Li.Ex.v{7n}}}],
      Li.Ex.mul{8n, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.add{Li.Ex.k{Nu.n63()}, Li.Ex.mul{Nu.n32(), Li.Ex.v{3n}}}}},
      Li.Ex.mul{8n, Li.Ex.v{7n}}, {==}, (hconst, (htop, (hbig, (hY, {==})))))
  Me.le.of(Nat.add(W, Nat.add(Nu.n63(), Nat.mul(Nu.n32(), top))), Z,
    cancel.mul(7n, Nat.add(W, Nat.add(Nu.n63(), Nat.mul(Nu.n32(), top))), Z, Me.le.to(Nat.mul(8n, Nat.add(W, Nat.add(Nu.n63(), Nat.mul(Nu.n32(), top)))), Nat.mul(8n, Z), h8)))

def u32.mul.k32(+top: Nat) -> {U32.mul(32, U32.from_nat(top)) == U32.from_nat(Nat.mul(Nu.n32(), top)) : U32}:
  %Equal.sym(U32, U32.from_nat(top), U32{N.from(Nu.n32(), top)}, N.u32.from(top)) : {U32.mul(32, _) == U32.from_nat(Nat.mul(Nu.n32(), top)) : U32}
  %Equal.sym(U32, U32.from_nat(Nat.mul(Nu.n32(), top)), U32{N.from(Nu.n32(), Nat.mul(Nu.n32(), top))}, N.u32.from(Nat.mul(Nu.n32(), top))) : {U32.mul(32, U32{N.from(Nu.n32(), top)}) == _ : U32}
  Equal.cong(Word(Nu.n32()), U32, w => U32{w}, Word.mul(Nu.n32(), N.from(Nu.n32(), Nu.n32()), N.from(Nu.n32(), top)), N.from(Nu.n32(), Nat.mul(Nu.n32(), top)), U.mul(Nu.n32(), Nu.n32(), top, {==}))

def frames.pages.eq(+top: Nat, hx: {N.fits(Nu.n32(), Nat.add(Nu.n63(), Nat.mul(Nu.n32(), top))) == True{} : Bool}) ->
  {Lk.Frames.pages(U32.from_nat(top)) == U32.from_nat(1n+Q.halved(13n, Nat.add(Nu.n63(), Nat.mul(Nu.n32(), top)))) : U32}:
  +x = Nat.add(Nu.n63(), Nat.mul(Nu.n32(), top))
  +em : {U32.mul(32, U32.from_nat(top)) == U32.from_nat(Nat.mul(Nu.n32(), top)) : U32} = u32.mul.k32(top)
  +ea : {U32.add(63, U32.from_nat(Nat.mul(Nu.n32(), top))) == U32.from_nat(x) : U32} = U.add(Nu.n63(), Nat.mul(Nu.n32(), top))
  +es : {U32.shrn(U32.from_nat(x), 13n) == U32.from_nat(Q.halved(13n, x)) : U32} = U321.shrn(13n, x, hx)
  %Equal.sym(U32, U32.mul(32, U32.from_nat(top)), U32.from_nat(Nat.mul(Nu.n32(), top)), em) :
    {U32.inc(U32.shrn(U32.add(63, _), 13n)) == U32.from_nat(1n+Q.halved(13n, x)) : U32}
  %Equal.sym(U32, U32.add(63, U32.from_nat(Nat.mul(Nu.n32(), top))), U32.from_nat(x), ea) :
    {U32.inc(U32.shrn(_, 13n)) == U32.from_nat(1n+Q.halved(13n, x)) : U32}
  %Equal.sym(U32, U32.shrn(U32.from_nat(x), 13n), U32.from_nat(Q.halved(13n, x)), es) :
    {U32.inc(_) == U32.from_nat(1n+Q.halved(13n, x)) : U32}
  {==}

def frames.pages.le(+S: Nat, +L: Nat, +m: Word(Nu.n64()), +top: Nat,
  htop: Le(Nat.mul(Nu.n16(), top), Nat.add(Nat.mul(Nu.n64(), S), Nu.n8192())),
  big: {Nat.is_le(Nat.add(Nat.add(Nat.mul(Nu.n64(), Nat.add(S, L)), Nu.n16777216()), Nat.mul(Nu.n960(), S)), Nat.mul(Nu.n65536(), Ls.Pages(m))) == True{} : Bool}) ->
  {Nat.is_le(U32.to_nat(Lk.Frames.pages(U32.from_nat(top))), Ls.Pages(m)) == True{} : Bool}:
  +P = Ls.Pages(m)
  +hbig = Me.le.of(Nat.add(Nat.add(Nat.mul(Nu.n64(), Nat.add(S, L)), Nu.n16777216()), Nat.mul(Nu.n960(), S)), Nat.mul(Nu.n65536(), P), big)
  +hineq0 : Li.Le(Nat.add(Nu.n8192(), Nat.add(Nu.n63(), Nat.mul(Nu.n32(), top))), Nat.mul(P, Nu.n8192())) =
    big.to.frames.ineq(S, L, P, top, Nu.n16777216(), Nat.mul(Nu.n65536(), P), Nat.mul(P, Nu.n8192()), Nu.n8192(),
      const.budget(), Me.le.of(Nat.mul(Nu.n16(), top), Nat.add(Nat.mul(Nu.n64(), S), Nu.n8192()), htop), hbig,
      Me.pages.words(P, Nu.n65536(), Nt.Page.words(), Me.page()))
  +hineq : Le(Nat.add(Nu.n8192(), Nat.add(Nu.n63(), Nat.mul(Nu.n32(), top))), Nat.mul(Nu.n8192(), P)) =
    (%Li.mul.flip(P, Nu.n8192()) : Le(Nat.add(Nu.n8192(), Nat.add(Nu.n63(), Nat.mul(Nu.n32(), top))), _);
     Me.le.to(Nat.add(Nu.n8192(), Nat.add(Nu.n63(), Nat.mul(Nu.n32(), top))), Nat.mul(P, Nu.n8192()), hineq0))
  +x = Nat.add(Nu.n63(), Nat.mul(Nu.n32(), top))
  +hxle : Le(x, Nat.mul(Nu.n8192(), P)) =
    K.le.trans(x, Nat.add(Nu.n8192(), x), Nat.mul(Nu.n8192(), P), Li.lin([x, Nu.n8192()], Nil{}, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{0n}}, {==}, {==}), hineq)
  +hxfits : {N.fits(Nu.n32(), x) == True{} : Bool} = N.fits.le(Nu.n32(), x, Nat.mul(Nu.n8192(), P), hxle, fits32.pages(m))
  +q = Q.halved(13n, x)
  +hqle1 : Le(Nat.mul(Nu.n8192(), q), x) =
    (%times2.thirteen(q) : Le(_, x); times2.halved(13n, x))
  +h8192q : Le(Nat.mul(Nu.n8192(), 1n+q), Nat.mul(Nu.n8192(), P)) =
    (%Equal.sym(Nat, Nat.mul(Nu.n8192(), 1n+q), Nat.add(Nu.n8192(), Nat.mul(Nu.n8192(), q)), Li.mul.succ(Nu.n8192(), q)) : Le(_, Nat.mul(Nu.n8192(), P));
     K.le.trans(Nat.add(Nu.n8192(), Nat.mul(Nu.n8192(), q)), Nat.add(Nu.n8192(), x), Nat.mul(Nu.n8192(), P), K.le.mono(Nu.n8192(), Nat.mul(Nu.n8192(), q), x, hqle1), hineq))
  +hle : Le(1n+q, P) = cancel.mul(Nu.n8191(), 1n+q, P, h8192q)
  +hPfits : {N.fits(Nu.n32(), P) == True{} : Bool} = N.fits.more(Nu.n16(), Nu.n16(), P, N.fits.le(Nu.n16(), P, Nu.n65535(), min.le.r(Word.to_nat(Nu.n64(), m), Nu.n65535()), fits16.max()))
  +hqfits : {N.fits(Nu.n32(), 1n+q) == True{} : Bool} = N.fits.le(Nu.n32(), 1n+q, P, hle, hPfits)
  %Equal.sym(U32, Lk.Frames.pages(U32.from_nat(top)), U32.from_nat(1n+q), frames.pages.eq(top, hxfits)) : Le(U32.to_nat(_), P)
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(1n+q)), 1n+q, U321.to.from(1n+q, hqfits)) : Le(_, P)
  hle

# Section 2: Reuse plain_code.bend's source.len.top for Spb.program.plain.frames
# ------------------------------------------------------------------------------

def prog.source.eq(+ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>) ->
  {Ss.Prog.source(~Tune.layout(), ~Tune.limits(), Bup.Book.prog(~Tune.limits(), 0n, ds, hs)) == Rup.Source{Rt.Runtime.funs.of(Tune.layout()), Sl.Home.funs(~Tune.limits(), Bup.Start.blocks(~Tune.limits(), Bd.Known.of(~Tune.limits(), 0n, ds))), Ss.Parts.native(~Tune.limits(), Bup.Homes.parts(~Tune.limits(), hs, Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), 0n, ds)))} : Rup.Source}:
  Se.source.same(
    Ss.Prog.source(~Tune.layout(), ~Tune.limits(), Bup.Book.prog(~Tune.limits(), 0n, ds, hs)),
    Rup.Source{Rt.Runtime.funs.of(Tune.layout()), Sl.Home.funs(~Tune.limits(), Bup.Start.blocks(~Tune.limits(), Bd.Known.of(~Tune.limits(), 0n, ds))), Ss.Parts.native(~Tune.limits(), Bup.Homes.parts(~Tune.limits(), hs, Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), 0n, ds)))},
    (Se.runtime.eq.at(~Tune.layout(), Tune.layout(), {==}), ({==}, {==})))

def le.tight() -> Le(Nu.n5256(), Nu.n8192()):
  {==}

def source.top.le.of(+rs: List<&2, Nt.Fun>, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>,
  hrst: Plc.Le(Lk.Bodies.top(Ls.Funs.bodies(rs, Nil{}), 0n), Nu.n328())) ->
  Le(Nat.mul(Nu.n16(), Lk.Bodies.top(Ls.Source.bodies(Rup.Source{rs, Sl.Home.funs(~Tune.limits(), Bup.Start.blocks(~Tune.limits(), Bd.Known.of(~Tune.limits(), 0n, ds))), Ss.Parts.native(~Tune.limits(), Bup.Homes.parts(~Tune.limits(), hs, Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), 0n, ds)))}), 8n)),
     Nat.add(Nat.mul(Nu.n64(), Pg.Form.size.defs(ds)), Nu.n8192())):
  +sf = Sl.Home.funs(~Tune.limits(), Bup.Start.blocks(~Tune.limits(), Bd.Known.of(~Tune.limits(), 0n, ds)))
  +base = Ls.Funs.bodies(rs, Ls.Funs.bodies(sf, Nil{}))
  +pb = Ls.Parts.bodies(Ss.Parts.native(~Tune.limits(), Bup.Homes.parts(~Tune.limits(), hs, Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), 0n, ds))), base)
  +hp = Plc.parts.both(ds, hs, base, 8n,
    Li.lin([Pg.Form.size.defs(ds)], Nil{}, Li.Ex.k{Nu.n128()}, Li.Ex.add{Li.Ex.mul{Nu.n64(), Li.Ex.v{0n}}, Li.Ex.k{Nu.n5256()}}, {==}, {==}),
    +a0 => ha0 => Plc.base.top.le(rs, ds, a0, hrst, ha0))
  +h5256 = K.p2.snd({St.Bodies.len(pb) == Nat.add(Plc.Homes.w(ds, hs, Bd.Defs.of(ds)), St.Bodies.len(base)) : Nat},
    Plc.Le(Nat.mul(Nu.n16(), Lk.Bodies.top(pb, 8n)), Nat.add(Nat.mul(Nu.n64(), Pg.Form.size.defs(ds)), Nu.n5256())), hp)
  K.le.trans(Nat.mul(Nu.n16(), Lk.Bodies.top(pb, 8n)),
    Nat.add(Nat.mul(Nu.n64(), Pg.Form.size.defs(ds)), Nu.n5256()),
    Nat.add(Nat.mul(Nu.n64(), Pg.Form.size.defs(ds)), Nu.n8192()),
    h5256,
    K.le.mono(Nat.mul(Nu.n64(), Pg.Form.size.defs(ds)), Nu.n5256(), Nu.n8192(), le.tight()))

def program.plain.frames.of(+rs: List<&2, Nt.Fun>, +ds: List<&2, Bk.Def>, +hs: List<&2, Nt.Home>, +L: Nat, +m: Word(Nu.n64()),
  hrst: Plc.Le(Lk.Bodies.top(Ls.Funs.bodies(rs, Nil{}), 0n), Nu.n328()),
  big: {Nat.is_le(Nat.add(Nat.add(Nat.mul(Nu.n64(), Nat.add(Pg.Form.size.defs(ds), L)), Nu.n16777216()), Nat.mul(Nu.n960(), Pg.Form.size.defs(ds))), Nat.mul(Nu.n65536(), Ls.Pages(m))) == True{} : Bool}) ->
  {Nat.is_le(U32.to_nat(Lk.Frames.pages(U32.from_nat(Lk.Bodies.top(Ls.Source.bodies(Rup.Source{rs, Sl.Home.funs(~Tune.limits(), Bup.Start.blocks(~Tune.limits(), Bd.Known.of(~Tune.limits(), 0n, ds))), Ss.Parts.native(~Tune.limits(), Bup.Homes.parts(~Tune.limits(), hs, Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), 0n, ds)))}), 8n)))), Ls.Pages(m)) == True{} : Bool}:
  frames.pages.le(Pg.Form.size.defs(ds), L, m,
    Lk.Bodies.top(Ls.Source.bodies(Rup.Source{rs, Sl.Home.funs(~Tune.limits(), Bup.Start.blocks(~Tune.limits(), Bd.Known.of(~Tune.limits(), 0n, ds))), Ss.Parts.native(~Tune.limits(), Bup.Homes.parts(~Tune.limits(), hs, Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), 0n, ds)))}), 8n),
    source.top.le.of(rs, ds, hs, hrst), big)

# FACT: Spb.program.plain.frames
def Spb.program.plain.frames(ds, hs, hs.ok, L, m, big):
  %Equal.sym(Rup.Source,
    Ss.Prog.source(~Tune.layout(), ~Tune.limits(), Bup.Book.prog(~Tune.limits(), 0n, ds, hs)),
    Rup.Source{Rt.Runtime.funs.of(Tune.layout()), Sl.Home.funs(~Tune.limits(), Bup.Start.blocks(~Tune.limits(), Bd.Known.of(~Tune.limits(), 0n, ds))), Ss.Parts.native(~Tune.limits(), Bup.Homes.parts(~Tune.limits(), hs, Bd.Defs.of(ds), Bd.Known.of(~Tune.limits(), 0n, ds)))},
    prog.source.eq(ds, hs)) :
    {Nat.is_le(U32.to_nat(Lk.Frames.pages(U32.from_nat(Lk.Bodies.top(Ls.Source.bodies(_), 8n)))), Ls.Pages(m)) == True{} : Bool}
  program.plain.frames.of(Rt.Runtime.funs.of(Tune.layout()), ds, hs, L, m, Plc.rt.top.le(Tune.layout()), big)
