import Base
import ../../../../../Shared/shared.bend as Sd
import ../../../../../Shared/num/float.bend as Fl
import ../../../../../Shared/f32.bend as F32
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Shared/proofs/num.bend as N
import ../../../../../Shared/proofs/numop.bend as Q
import ../../../../../Shared/proofs/word.bend as W
import ../../../../../Shared/proofs/double.bend as D
import ../../../../../Shared/proofs/sums.bend as Su
import ../../../../../Spirv/shared/memory.bend as Mm
import ../../../Shader/impl.bend as Sh
import ../../../Shader/proofs/meaning.bend as Me
import ../../impl.bend as Ma
import ../run.bend as R
import ../operand.bend as O
import ../words.bend as Wo
import ../../../../../Shared/proofs/lin.bend as L
import ./group.bend as Gr
import ./digits.bend as Dg
import ./numbers.bend as Nu
import ./nearest.bend as Ne
import ./finish.bend as Fi
import ./length.bend as Le
import ./round.bend as Ro
import ./rounded.bend as Rd
import ./meet.bend as Mt
import ./class.bend as Cl
import ./view.bend as Vi
import ./state.bend as St
import ./rround.bend as Rr
import ./times.bend as Ti
import ./law.bend as Lw
import ./floats.bend as Fls
import ../../../../../Shared/proofs/split.bend as By
import ../../../../../Shared/proofs/digits.bend as Dg1
import ../../../../../Shared/proofs/arith.bend as A
import ../../../../../Shared/proofs/divide.bend as Dv
import ../../../../../Shared/proofs/logic.bend as Lo
import ./div.bend as Sdiv
import ./add.bend as Sadd
import ../../../Link/proofs/terms.bend as Te

# Multiplication of F32
# =====================

# Pure model of Float.times(d) with d = 0 (mul)
# ---------------------------------------------


def Out.class(x: U32, y: U32) -> U32:
  Mt.Out(48n, Fl.Float.mul.class(24n, Cl.Class(F32.Float32.bits(x)), Cl.Class(F32.Float32.bits(y))))

def Mul.u(+x: U32, +y: U32) -> U32:
  U32.mul(x, U32.and(y, 255))

def Mul.w(+x: U32, +y: U32) -> U32:
  U32.add(O.Right(Mul.u(x, y), 8n), U32.mul(x, U32.and(O.Right(y, 8n), 255)))

def Mul.m(+x: U32, +y: U32) -> U32:
  U32.or(U32.add(O.Right(Mul.w(x, y), 8n), U32.mul(x, O.Right(y, 16n))),
    Me.Bit(U32.is_ne(U32.and(U32.or(Mul.u(x, y), Mul.w(x, y)), 255), 0)))

def Mul.e(+ex: U32, +ey: U32) -> U32:
  U32.sub(U32.add(ex, ey), 126)

def Mul.num(+x: U32, +y: U32) -> U32:
  Ro.Round(Ti.Sign.xor(x, y), Mul.e(Ti.AllE(Vi.Abs(x)), Ti.AllE(Vi.Abs(y))), Mul.m(Ti.AllV(Vi.Abs(x)), Ti.AllV(Vi.Abs(y))))

def pick.Abs(+x: U32, +y: U32) -> U32:
  Bool.pick(U32, U32.is_ne(Ti.Is.inf(Vi.Abs(x), Vi.Abs(y)), 0), Ro.Round(Ti.Sign.xor(x, y), 1000, 1), Bool.pick(U32, U32.is_ne(Ti.Both.nz(Vi.Abs(x), Vi.Abs(y)), 0), Mul.num(x, y), Ti.Sign.xor(x, y)))


def Mul(+x: U32, +y: U32) -> U32:
  Ti.Out.of(Mul.num(x, y), Ti.Sign.xor(x, y), Vi.Abs(x), Vi.Abs(y))

# Run of Float.times for mul
# --------------------------

# Bit, Word and U32 helpers
# -------------------------

def xor.sign.go(n: Nat, a: Word(n), b: Word(n), +sa: Bool, +sb: Bool) ->
  {Word.and(Nat.add(n, 1n), Word.xor(Nat.add(n, 1n), Sd.Word.cat(n, 1n, a, WCon{sa, WNil{}}), Sd.Word.cat(n, 1n, b, WCon{sb, WNil{}})), Sd.Word.cat(n, 1n, Word.zero(n), WCon{True{}, WNil{}})) == Sd.Word.cat(n, 1n, Word.zero(n), WCon{Bool.xor(sa, sb), WNil{}}) : Word(Nat.add(n, 1n))}:
  match n a b:
    case 0n WNil{} WNil{}:
      W.con2.eq(0n, Bool.and(Bool.xor(sa, sb), True{}), Bool.xor(sa, sb), a, a, K.and.t(Bool.xor(sa, sb)), {==})
    case 1n++p WCon{+x, +t} WCon{+y, +u}:
      W.con2.eq(Nat.add(p, 1n), Bool.and(Bool.xor(x, y), False{}), False{},
        Word.and(Nat.add(p, 1n), Word.xor(Nat.add(p, 1n), Sd.Word.cat(p, 1n, t, WCon{sa, WNil{}}), Sd.Word.cat(p, 1n, u, WCon{sb, WNil{}})), Sd.Word.cat(p, 1n, Word.zero(p), WCon{True{}, WNil{}})),
        Sd.Word.cat(p, 1n, Word.zero(p), WCon{Bool.xor(sa, sb), WNil{}}),
        K.and.f(Bool.xor(x, y)), xor.sign.go(p, t, u, sa, sb))

def xor.sign(+a: Word(31n), +b: Word(31n), +sa: Bool, +sb: Bool) ->
  {Ti.Sign.xor(U32{Sd.Word.cat(31n, 1n, a, WCon{sa, WNil{}})}, U32{Sd.Word.cat(31n, 1n, b, WCon{sb, WNil{}})}) == Ro.Sign(Bool.xor(sa, sb)) : U32}:
  %xor.sign.go(31n, a, b, sa, sb) : {U32{Word.and(32n, Word.xor(32n, Sd.Word.cat(31n, 1n, a, WCon{sa, WNil{}}), Sd.Word.cat(31n, 1n, b, WCon{sb, WNil{}})), Sd.Word.cat(31n, 1n, Word.zero(31n), WCon{True{}, WNil{}}))} == U32{_} : U32}
  {==}

def fin.tf(c: Cmp) -> K.No(Cmp.is_eq(Word.cmp.fin(True{}, False{}, c))):
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def nat.cmp.lt.gt(a: Nat, b: Nat, h: {Nat.cmp(a, b) == LT{} : Cmp}) -> {Nat.cmp(b, a) == GT{} : Cmp}:
  match a b:
    case 0n 0n:
      K.ff({EQ{} == GT{} : Cmp}, (%h : {Cmp.is_lt(EQ{}) == Cmp.is_lt(_) : Bool}; {==}))
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      K.ff({LT{} == GT{} : Cmp}, (%h : {Cmp.is_lt(GT{}) == Cmp.is_lt(_) : Bool}; {==}))
    case 1n+p 1n+q:
      nat.cmp.lt.gt(p, q, h)

def u32.lt.nlt(a: U32, b: U32, h: {U32.cmp(a, b) == LT{} : Cmp}) -> K.No(U32.is_lt(b, a)):
  match a b:
    case U32{+x} U32{+y}:
      %Equal.sym(Cmp, Word.cmp(32n, y, x), Nat.cmp(N.to(32n, y), N.to(32n, x)), Q.cmp.to(32n, y, x)) : K.No(Cmp.is_lt(_))
      %nat.cmp.lt.gt(N.to(32n, x), N.to(32n, y), (%Q.cmp.to(32n, x, y) : {_ == LT{} : Cmp}; h)) : {Cmp.is_lt(Nat.cmp(N.to(32n, y), N.to(32n, x))) == Cmp.is_lt(_) : Bool}
      {==}

def is_zero.con(+p: Nat, b: Bool, +t: Word(p)) -> {Sd.Word.is_zero(1n+p, WCon{b, t}) == Bool.and(Bool.not(b), Sd.Word.is_zero(p, t)) : Bool}:
  match b:
    case True{}:
      fin.tf(Word.cmp(p, t, Word.zero(p)))
    case False{}:
      %Q.fin.same(b, Word.cmp(p, t, Word.zero(p))) : {Cmp.is_eq(Word.cmp.fin(b, b, Word.cmp(p, t, Word.zero(p)))) == Cmp.is_eq(_) : Bool}
      {==}

def is_zero.or(n: Nat, a: Word(n), b: Word(n)) -> {Sd.Word.is_zero(n, Word.or(n, a, b)) == Bool.and(Sd.Word.is_zero(n, a), Sd.Word.is_zero(n, b)) : Bool}:
  match n a b:
    case 0n WNil{} WNil{}:
      {==}
    case 1n++p WCon{+x, +t} WCon{+y, +u}:
      -t5 = Sd.Word.is_zero(1n+p, b)
      -t3 = Sd.Word.is_zero(p, u)
      +t2 = Sd.Word.is_zero(p, t)
      -t4 = Bool.and(Bool.not(x), t2)
      -t1 = Bool.and(Bool.not(Bool.or(x, y)), Sd.Word.is_zero(p, Word.or(p, t, u)))
      %Equal.sym(Bool, Sd.Word.is_zero(1n+p, WCon{Bool.or(x, y), Word.or(p, t, u)}), t1, is_zero.con(p, Bool.or(x, y), Word.or(p, t, u))) :
        {_ == Bool.and(Sd.Word.is_zero(1n+p, a), t5) : Bool}
      %Equal.sym(Bool, Sd.Word.is_zero(1n+p, a), t4, is_zero.con(p, x, t)) :
        {t1 == Bool.and(_, t5) : Bool}
      %Equal.sym(Bool, t5, Bool.and(Bool.not(y), t3), is_zero.con(p, y, u)) :
        {t1 == Bool.and(t4, _) : Bool}
      %Equal.sym(Bool, Sd.Word.is_zero(p, Word.or(p, t, u)), Bool.and(t2, t3), is_zero.or(p, t, u)) :
        {Bool.and(Bool.not(Bool.or(x, y)), _) == Bool.and(t4, Bool.and(Bool.not(y), t3)) : Bool}
      {\{False: \{False: {==}; \{True: Equal.sym(Bool, Bool.and(t2, False{}), False{}, K.and.f(t2)); \{}}}; \{True: \{False: {==}; \{True: {==}; \{}}}; \{}}} : @x2: Bool -> @y2: Bool -> {Bool.and(Bool.not(Bool.or(x2, y2)), Bool.and(t2, t3)) == Bool.and(Bool.and(Bool.not(x2), t2), Bool.and(Bool.not(y2), t3)) : Bool}}(x, y)

# Nat arithmetic and 8-bit decomposition
# --------------------------------------

def mul.nonzero(x: Nat, y: Nat, hx: K.No(Nat.is_eq(x, 0n)), hy: K.No(Nat.is_eq(y, 0n))) -> K.No(Nat.is_eq(Nat.mul(x, y), 0n)):
  match x y:
    case 0n _:
      K.ft(K.No(Nat.is_eq(0n, 0n)), hx)
    case 1n+_ 0n:
      K.ft(K.No(Nat.is_eq(Nat.mul(x, 0n), 0n)), hy)
    case 1n+_ 1n+_:
      {==}

def halved.mul.l(u: Nat, +a: Nat, +b: Nat) -> L.Le(Nat.mul(Q.halved(u, a), b), Q.halved(u, Nat.mul(a, b))):
  match u:
    case 0n:
      K.le.refl(Nat.mul(a, b))
    case 1n++p:
      K.le.trans(Nat.mul(Q.halved(p, Q.half(a)), b), Q.halved(p, Nat.mul(Q.half(a), b)), Q.halved(p, Q.half(Nat.mul(a, b))),
        halved.mul.l(p, Q.half(a), b), Dg.halved.mono(p, Nat.mul(Q.half(a), b), Q.half(Nat.mul(a, b)), (%D.half.double(Nat.mul(Q.half(a), b)) : L.Le(_, Q.half(Nat.mul(a, b))); Dg.half.mono(Nat.double(Nat.mul(Q.half(a), b)), Nat.mul(a, b), (%D.mul.even(Q.half(a), b) : L.Le(_, Nat.mul(a, b)); L.le.mul(Nat.double(Q.half(a)), a, b, (%Q.halves(a) : L.Le(Nat.double(Q.half(a)), _); By.bool(Q.odd(a), o => L.Le(Nat.double(Q.half(a)), Q.bit(o, Q.half(a))), K.le.succ(Nat.double(Q.half(a)), Nat.double(Q.half(a)), K.le.refl(Nat.double(Q.half(a)))), K.le.refl(Nat.double(Q.half(a)))))))))))

# Decomposition mod 2^k
# -------------------

def Rem(+k: Nat, +n: Nat) -> Nat:
  N.to(k, N.from(k, n))

def u32.mask8(+n: Nat) -> {U32.and(Gr.U(n), 255) == Gr.U(Rem(8n, n)) : U32}:
  %Dg1.parts.high(8n, n) : {U32.and(Gr.U(_), 255) == Gr.U(Rem(8n, n)) : U32}
  %Vi.mask(8n, 24n, Q.halved(8n, n), Rem(8n, n), D.fits.to(8n, Sd.Word.from_nat(8n, n))) : {U32{Word.and(32n, N.from(32n, Nat.add(Q.times2(8n, Q.halved(8n, n)), Rem(8n, n))), W.cat(8n, 24n, W.ones(8n), Word.zero(24n)))} == U32{_} : U32}
  {==}

def u32.mul(+x: Nat, +y: Nat, +hx: Nu.Fits(x)) -> {U32.mul(Gr.U(x), Gr.U(y)) == Gr.U(Nat.mul(x, y)) : U32}:
  %Su.mul(32n, x, y, hx) : {U32{Word.mul(32n, N.from(32n, x), N.from(32n, y))} == U32{_} : U32}
  {==}

def eq.add.zero(a: Nat, b: Nat) -> {Nat.is_eq(Nat.add(a, b), 0n) == Bool.and(Nat.is_eq(a, 0n), Nat.is_eq(b, 0n)) : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case _ 1n+_:
      {==}
    case 1n+_ 0n:
      {==}

# Normalizing digits to 24 bits (Digits.all)
# ------------------------------------------

def shift24.eq(+x: U32, +g: Nat, +k: Nat, +d: Nat, +hv: {Vi.DigV(x) == Gr.U(g) : U32}, +top: Dg.Top(k, g), +kd: Dg.Eq(Nat.add(d, k), 23n)) ->
  {Ti.Shift24(x) == Gr.U(d) : U32}:
  %Equal.sym(U32, Vi.DigV(x), Gr.U(g), hv) : {U32.sub(24, Le.Len(_)) == Gr.U(d) : U32}
  %Equal.sym(U32, Le.Len(Gr.U(g)), Gr.U(1n+k), Le.len(k, g, top, L.le([k, d], [L.F{L.P{L.V{1n}, L.V{0n}}, L.C{23n}}], L.P{L.C{1n}, L.V{0n}}, L.C{32n}, (L.eq.le(L.Ev(L.P{L.V{1n}, L.V{0n}}, [k, d]), L.Ev(L.C{23n}, [k, d]), kd), {==})))) : {U32.sub(24, _) == Gr.U(d) : U32}
  %(Gr.eq([d, k], [], Gr.G.s{Gr.G.n{L.p.P2()}, Gr.G.n{L.P{L.C{1n}, L.V{1n}}}}, Gr.G.n{L.V{0n}}, {==})) : {U32.sub(24, Gr.U(1n+k)) == _ : U32}
  %Equal.sym(Nat, Nat.add(d, k), 23n, kd) : {U32.sub(24, Gr.U(1n+k)) == U32.sub(Gr.U(1n+_), Gr.U(1n+k)) : U32}
  {==}

def allv.eq(+x: U32, +g: Nat, +k: Nat, +d: Nat, +hv: {Vi.DigV(x) == Gr.U(g) : U32}, +top: Dg.Top(k, g), +kd: Dg.Eq(Nat.add(d, k), 23n)) ->
  {Ti.AllV(x) == Gr.U(Q.times2(d, g)) : U32}:
  %Equal.sym(U32, Ti.Shift24(x), Gr.U(d), shift24.eq(x, g, k, d, hv, top, kd)) : {O.Left(Vi.DigV(x), Wo.Bits(_)) == Gr.U(Q.times2(d, g)) : U32}
  %Equal.sym(U32, Vi.DigV(x), Gr.U(g), hv) : {O.Left(_, Wo.Bits(Gr.U(d))) == Gr.U(Q.times2(d, g)) : U32}
  %Equal.sym(Nat, Wo.Bits(Gr.U(d)), d, Ro.amount(d, K.le.lt(d, 32n, L.le([d, k], [L.F{L.P{L.V{0n}, L.V{1n}}, L.C{23n}}], L.P{L.C{1n}, L.V{0n}}, L.C{32n}, (L.eq.le(L.Ev(L.P{L.V{0n}, L.V{1n}}, [d, k]), L.Ev(L.C{23n}, [d, k]), kd), {==}))))) : {O.Left(Gr.U(g), _) == Gr.U(Q.times2(d, g)) : U32}
  Nu.left(d, g)

def alle.eq(+x: U32, +g: Nat, +e: Nat, +k: Nat, +d: Nat, +hv: {Vi.DigV(x) == Gr.U(g) : U32}, +he: {Vi.DigE(x) == Gr.U(1n+e) : U32}, +top: Dg.Top(k, g), +kd: Dg.Eq(Nat.add(d, k), 23n)) ->
  {Ti.AllE(x) == U32.sub(Gr.U(1n+e), Gr.U(d)) : U32}:
  %Equal.sym(U32, Vi.DigE(x), Gr.U(1n+e), he) : {U32.sub(_, Ti.Shift24(x)) == U32.sub(Gr.U(1n+e), Gr.U(d)) : U32}
  Equal.cong(U32, U32, u => U32.sub(Gr.U(1n+e), u), Ti.Shift24(x), Gr.U(d), shift24.eq(x, g, k, d, hv, top, kd))

def some.nz(w: Nat, n: Nat, +f: Ne.Fits(w, n), +z: K.No(Nat.is_eq(n, 0n))) -> Dg.Some(w, n):
  match n:
    case 0n:
      K.ft(Dg.Some(w, 0n), z)
    case 1n+p:
      Dg.some(w, p, f)

def num.open(+x: U32, +y: U32, +sx: Bool, +ex: Nat, +gx: Nat, +sy: Bool, +ey: Nat, +gy: Nat,
  +mex: L.Le(ex, 253n), +mey: L.Le(ey, 253n), +fgx: Ne.Fits(24n, gx), +fgy: Ne.Fits(24n, gy),
  +digx: K.P2({Vi.DigV(Vi.Abs(x)) == Gr.U(gx) : U32}, {Vi.DigE(Vi.Abs(x)) == Gr.U(1n+ex) : U32}),
  +digy: K.P2({Vi.DigV(Vi.Abs(y)) == Gr.U(gy) : U32}, {Vi.DigE(Vi.Abs(y)) == Gr.U(1n+ey) : U32}),
  +hs: {Ti.Sign.xor(x, y) == Ro.Sign(Bool.xor(sx, sy)) : U32},
  sx0: Dg.Some(24n, gx), sy0: Dg.Some(24n, gy), sg0: Dg.Some(48n, Nat.mul(gx, gy))) ->
  {Mul.num(x, y) == Mt.Out(48n, Mt.Num(47n, Bool.xor(sx, sy), Nat.mul(gx, gy), U32.sub(U32.add(Vi.Low(ex), Vi.Low(ey)), 65536))) : U32}:
  (+kx, rx) = sx0
  (+tkx, lkx) = rx
  (+ky, ry) = sy0
  (+tky, lky) = ry
  (+k, rg) = sg0
  (+tk, +lk) = rg
  -t24 = Gr.U(U32.to_nat(65238))
  +t22: L.E = L.P{L.V{0n}, L.V{1n}}
  +t15: L.E = L.P{L.C{16n}, L.V{0n}}
  -t11 = Mul.e(Ti.AllE(Vi.Abs(x)), Ti.AllE(Vi.Abs(y)))
  {\{Tuple: +hvx => hex => \{Tuple: +hvy => hey => (+s = Bool.xor(sx, sy); +g = Nat.mul(gx, gy); +fg = {Su.fits.mul(24n, 24n, gx, gy, fgx, fgy) : Ne.Fits(48n, g)}; +dx = Nat.sub(23n, kx); +dy = Nat.sub(23n, ky); -t13 = U32.sub(U32.add(65238, U32.add(Gr.U(ex), Gr.U(ey))), U32.add(Gr.U(dx), Gr.U(dy))); +kdx = {Rd.sum.is(kx, dx, 23n, K.le.sub(kx, 23n, lkx)) : Dg.Eq(Nat.add(dx, kx), 23n)}; +kdy = {Rd.sum.is(ky, dy, 23n, K.le.sub(ky, 23n, lky)) : Dg.Eq(Nat.add(dy, ky), 23n)}; +a = Q.times2(dx, gx); +b = Q.times2(dy, gy); -t26 = Nat.mul(Q.halved(23n, b), Q.halved(23n, a)); -t25 = Mul.m(Gr.U(a), Gr.U(b)); -t21 = U32.mul(Gr.U(a), U32.and(O.Right(Gr.U(b), 8n), 255)); -t17 = Gr.U(Dg.Lose(16n, Nat.mul(a, b))); -t16 = Mul.u(Gr.U(a), Gr.U(b)); -t8 = U32.mul(Gr.U(a), O.Right(Gr.U(b), 16n)); -t5 = Mul.w(Gr.U(a), Gr.U(b)); -t7 = U32.is_ne(U32.and(U32.or(t16, t5), 255), 0); +t1 = Dg.Lost(16n, Nat.mul(a, b)); +ta = {(%kdx : Dg.Top(_, a); %K.add.comm(kx, dx) : Dg.Top(_, a); Dg.top.times2(kx, dx, gx, tkx)) : Dg.Top(23n, a)}; +tb = {(%kdy : Dg.Top(_, b); %K.add.comm(ky, dy) : Dg.Top(_, b); Dg.top.times2(ky, dy, gy, tky)) : Dg.Top(23n, b)}; +fa = {Dg.fits.of(23n, a, ta) : Ne.Fits(24n, a)}; +fb = {Dg.fits.of(23n, b, tb) : Ne.Fits(24n, b)}; +dxy = Nat.add(dx, dy); +ab_eq = {(%Equal.sym(Nat, Nat.mul(Q.times2(dx, gx), Q.times2(dy, gy)), Q.times2(dx, Nat.mul(gx, Q.times2(dy, gy))), D.mul.times2.l(dx, gx, Q.times2(dy, gy))) : Dg.Eq(_, Q.times2(Nat.add(dx, dy), Nat.mul(gx, gy))); %Equal.sym(Nat, Nat.mul(gx, Q.times2(dy, gy)), Q.times2(dy, Nat.mul(gx, gy)), D.mul.times2.r(dy, gx, gy)) : Dg.Eq(Q.times2(dx, _), Q.times2(Nat.add(dx, dy), Nat.mul(gx, gy))); %D.times2.add(dy, dx, Nat.mul(gx, gy)) : Dg.Eq(_, Q.times2(Nat.add(dx, dy), Nat.mul(gx, gy))); Equal.cong(Nat, Nat, k2 => Q.times2(k2, Nat.mul(gx, gy)), Nat.add(dy, dx), Nat.add(dx, dy), K.add.comm(dy, dx))) : Dg.Eq(Nat.mul(a, b), Q.times2(dxy, g))}; +p = Nat.add(k, dxy); +tp_q = {Dg.top.times2(k, dxy, g, tk) : Dg.Top(p, Q.times2(dxy, g))}; +tp = {(%Equal.sym(Nat, Nat.mul(a, b), Q.times2(dxy, g), ab_eq) : Dg.Top(p, _); tp_q) : Dg.Top(p, Nat.mul(a, b))}; +p_ge = {(+h1 = {(%ta : L.Le(Nat.mul(_, 1n), Q.halved(46n, Nat.mul(a, b))); %tb : L.Le(Nat.mul(Q.halved(23n, a), _), Q.halved(46n, Nat.mul(a, b))); (%Equal.sym(Nat, Q.halved(Nat.add(23n, 23n), Nat.mul(a, b)), Q.halved(23n, Q.halved(23n, Nat.mul(a, b))), Dg.halved.add(23n, 23n, Nat.mul(a, b))) : L.Le(Nat.mul(Q.halved(23n, a), Q.halved(23n, b)), _); K.le.trans(Nat.mul(Q.halved(23n, a), Q.halved(23n, b)), Q.halved(23n, Nat.mul(Q.halved(23n, a), b)), Q.halved(23n, Q.halved(23n, Nat.mul(a, b))), (%Equal.sym(Nat, Nat.mul(Q.halved(23n, a), Q.halved(23n, b)), t26, L.mul.flip(Q.halved(23n, a), Q.halved(23n, b))) : L.Le(_, Q.halved(23n, Nat.mul(Q.halved(23n, a), b))); %Equal.sym(Nat, Nat.mul(Q.halved(23n, a), b), Nat.mul(b, Q.halved(23n, a)), L.mul.flip(Q.halved(23n, a), b)) : L.Le(t26, Q.halved(23n, _)); halved.mul.l(23n, b, Q.halved(23n, a))), Dg.halved.mono(23n, Nat.mul(Q.halved(23n, a), b), Q.halved(23n, Nat.mul(a, b)), halved.mul.l(23n, a, b))))) : L.Le(1n, Q.halved(46n, Nat.mul(a, b)))}; By.bool.of(Nat.is_lt(p, 46n), c => L.Le(46n, p), +e => (+d = Nat.sub(46n, 1n+p); +eq = {K.le.sub(1n+p, 46n, K.lt.le(p, 46n, e)) : Dg.Eq(Nat.add(1n+p, d), 46n)}; +z = {(%eq : Dg.Eq(Q.halved(_, Nat.mul(a, b)), 0n); %K.add.succ(p, d) : Dg.Eq(Q.halved(_, Nat.mul(a, b)), 0n); %Equal.sym(Nat, Q.halved(Nat.add(p, 1n+d), Nat.mul(a, b)), Q.halved(1n+d, Q.halved(p, Nat.mul(a, b))), Dg.halved.add(p, 1n+d, Nat.mul(a, b))) : Dg.Eq(_, 0n); %Equal.sym(Nat, Q.halved(p, Nat.mul(a, b)), 1n, tp) : Dg.Eq(Q.halved(1n+d, _), 0n); Dg.halved.zero(d)) : Dg.Eq(Q.halved(46n, Nat.mul(a, b)), 0n)}; K.ff(L.Le(46n, p), (%z : L.Le(1n, _); h1))), e => K.lt.not(p, 46n, e))) : L.Le(46n, p)}; +ab_nz = {mul.nonzero(a, b, Vi.some.of(a, ta), Vi.some.of(b, tb)) : K.No(Nat.is_eq(Nat.mul(a, b), 0n))}; +p_le = {{\{Tuple: +q2 => \{Tuple: tq => lq => (%Equal.sym(Nat, p, q2, Dg.top.same(p, q2, Nat.mul(a, b), tp, tq)) : L.Le(1n+_, 48n); lq); \{}}; \{}} : @s2: Dg.Some(48n, Nat.mul(a, b)) -> L.Le(1n+p, 48n)}(some.nz(48n, Nat.mul(a, b), Su.fits.mul(24n, 24n, a, b, fa, fb), ab_nz)) : L.Le(1n+p, 48n)}; +j = Nat.sub(p, 16n); +j1 = Nat.sub(p, 17n); +r = Nat.sub(j, 25n); +pj = {K.le.sub(16n, p, L.le([p], [L.F{L.C{46n}, L.V{0n}}], L.C{16n}, L.V{0n}, (p_ge, {==}))) : Dg.Eq(Nat.add(16n, j), p)}; +pj1 = {K.le.sub(17n, p, L.le([p], [L.F{L.C{46n}, L.V{0n}}], L.C{17n}, L.V{0n}, (p_ge, {==}))) : Dg.Eq(Nat.add(17n, j1), p)}; +jr = {K.le.sub(25n, j, L.le([j, p], [L.F{L.C{46n}, L.V{1n}}, L.F{L.V{1n}, t15}], L.C{25n}, L.V{0n}, (p_ge, (L.eq.le(L.Ev(L.V{1n}, [j, p]), L.Ev(t15, [j, p]), L.flip(t15, L.V{1n}, [j, p], pj)), {==})))) : Dg.Eq(Nat.add(25n, r), j)}; +m = Dg.Lose(16n, Nat.mul(a, b)); +hm = {(%L.eq([j1, j, p], [L.F{L.V{2n}, L.P{L.C{16n}, L.V{1n}}}, L.F{L.P{L.C{17n}, L.V{0n}}, L.V{2n}}], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, (L.flip(L.P{L.C{16n}, L.V{1n}}, L.V{2n}, [j1, j, p], pj), (pj1, {==}))) : Dg.Top(_, m); Dg.top.lose(j1, 16n, Nat.mul(a, b), (%Equal.sym(Nat, 1n+Nat.add(j1, 16n), p, L.eq([j1, p], [L.F{L.P{L.C{17n}, L.V{0n}}, L.V{1n}}], L.P{L.C{1n}, L.P{L.V{0n}, L.C{16n}}}, L.V{1n}, (pj1, {==}))) : Dg.Top(_, Nat.mul(a, b)); tp))) : Dg.Top(j, m)}; +lm = {L.le([j, p], [L.F{t15, L.V{1n}}, L.F{L.P{L.C{1n}, L.V{1n}}, L.C{48n}}], L.V{0n}, L.C{31n}, (L.eq.le(L.Ev(t15, [j, p]), L.Ev(L.V{1n}, [j, p]), pj), (p_le, {==}))) : L.Le(j, 31n)}; +q = U32.sub(U32.add(Vi.Low(ex), Vi.Low(ey)), 65536); -t6 = Mt.Out(48n, Mt.Num(47n, s, g, q)); +fe = Mul.e(U32.sub(Gr.U(1n+ex), Gr.U(dx)), U32.sub(Gr.U(1n+ey), Gr.U(dy))); +exeyk = Nat.add(Nat.add(ex, ey), k); -t9 = U32.add(65238, Gr.U(exeyk)); +x_exp = Nat.add(U32.to_nat(65238), exeyk); +fx = {Su.fits.sum(U32.to_nat(65238), exeyk, 30n, (%Equal.sym(Nat, U32.to_nat(65238), U32.to_nat(65238), {==}) : Ne.Fits(30n, _); Dg.fits.halved(30n, 0n, U32.to_nat(65238), (%Rd.zero.of(Q.halved(30n, U32.to_nat(65238)), N.fits.le(32n, Q.halved(30n, U32.to_nat(65238)), U32.to_nat(65238), D.halved.le(30n, U32.to_nat(65238)), D.fits.u32(65238)), (%Nu.right(30n, U32.to_nat(65238), D.fits.u32(65238)) : {0 == _ : U32}; %Dv.U32.nat(65238) : {0 == O.Right(_, 30n) : U32}; {==})) : Ne.Fits(0n, _); {==}))), N.fits.le(30n, exeyk, 553n, L.le([ex, ey, k], [L.F{L.V{0n}, L.C{253n}}, L.F{L.V{1n}, L.C{253n}}, L.F{L.P{L.C{1n}, L.V{2n}}, L.C{48n}}], L.p.P3(), L.C{553n}, (mex, (mey, (lk, {==})))), N.fits.more(10n, 20n, 553n, {==}))) : Ne.Fits(31n, x_exp)}; +hc0u = {(%Equal.sym(Nat, U32.to_nat(65238), U32.to_nat(65238), {==}) : {65238 == Gr.U(_) : U32}; Dv.U32.nat(65238)) : {65238 == t24 : U32}}; +c0sum = {(%Equal.sym(U32, 65238, t24, hc0u) : {U32.add(_, Gr.U(exeyk)) == Gr.U(x_exp) : U32}; Equal.sym(U32, Gr.U(x_exp), U32.add(t24, Gr.U(exeyk)), Gr.nat(U32.to_nat(65238), exeyk))) : {t9 == Gr.U(x_exp) : U32}}; +eq_q = {Equal.trans(U32, U32.add(q, Gr.U(k)), t9, Gr.U(x_exp), Gr.eq([ex, ey, k], [], Gr.G.a{Gr.G.s{Gr.G.a{Gr.a.n(), Gr.G.a{Gr.G.n{L.V{1n}}, Gr.G.k{65387}}}, Gr.G.k{65536}}, Gr.G.n{L.V{2n}}}, Gr.G.a{Gr.G.k{65238}, Gr.G.n{L.p.P3()}}, {==}), c0sum) : {U32.add(q, Gr.U(k)) == Gr.U(x_exp) : U32}}; +eq_fe = {Equal.trans(U32, Gr.add.of2(fe, j), t9, Gr.U(x_exp), Equal.trans(U32, Gr.add.of2(fe, j), U32.add(t13, Gr.U(Nat.add(16n, j))), t9, Gr.eq([ex, dx, ey, dy, j], [], Gr.G.a{Gr.G.a{Gr.G.s{Gr.G.a{Gr.G.s{Gr.G.n{L.P{L.C{1n}, L.V{0n}}}, Gr.G.n{L.V{1n}}}, Gr.G.s{Gr.G.n{L.P{L.C{1n}, L.V{2n}}}, Gr.G.n{L.V{3n}}}}, Gr.G.k{126}}, Gr.G.k{65378}}, Gr.G.n{L.V{4n}}}, Gr.G.a{Gr.G.s{Gr.G.a{Gr.G.k{65238}, Gr.G.a{Gr.G.n{L.V{0n}}, Gr.G.n{L.V{2n}}}}, Gr.G.a{Gr.G.n{L.V{1n}}, Gr.G.n{L.V{3n}}}}, Gr.G.n{L.P{L.C{16n}, L.V{4n}}}}, {==}), (%Equal.sym(Nat, Nat.add(16n, j), Nat.add(k, Nat.add(dx, dy)), pj) : {U32.add(t13, Gr.U(_)) == t9 : U32}; Gr.eq([ex, ey, dx, dy, k], [], Gr.G.a{Gr.G.s{Gr.G.a{Gr.G.k{65238}, Gr.G.a{Gr.G.n{L.V{0n}}, Gr.G.n{L.V{1n}}}}, Gr.G.a{Gr.G.n{L.V{2n}}, Gr.G.n{L.V{3n}}}}, Gr.G.n{L.P{L.V{4n}, L.P{L.V{2n}, L.V{3n}}}}}, Gr.G.a{Gr.G.k{65238}, Gr.G.n{L.P{t22, L.V{4n}}}}, {==}))), c0sum) : {Gr.add.of2(fe, j) == Gr.U(x_exp) : U32}}; +hd = {(%Equal.sym(Nat, Nat.mul(a, b), Q.times2(dxy, g), ab_eq) : Dg.Eq(Mt.Digits(k, g), Mt.Digits(j, Dg.Lose(16n, _))); (+m3 = Dg.Lose(16n, Q.times2(dxy, g)); %jr : Dg.Eq(Dg.Lose(k, Q.times2(25n, g)), Dg.Lose(_, Q.times2(25n, m3))); %Equal.sym(Nat, Dg.Lose(Nat.add(25n, r), Q.times2(25n, m3)), Dg.Lose(r, m3), Dg.lose.scale(r, 25n, m3)) : Dg.Eq(Dg.Lose(k, Q.times2(25n, g)), _); %Dg.lose.add(16n, r, Q.times2(dxy, g)) : Dg.Eq(Dg.Lose(k, Q.times2(25n, g)), _); Dg.lose.move(k, 25n, Nat.add(16n, r), dxy, g, L.eq([k, dxy, r, j], [L.F{L.V{3n}, L.P{L.C{25n}, L.V{2n}}}, L.F{t22, L.P{L.C{16n}, L.V{3n}}}], t22, L.P{L.P{L.C{16n}, L.V{2n}}, L.C{25n}}, (L.flip(L.P{L.C{25n}, L.V{2n}}, L.V{3n}, [k, dxy, r, j], jr), (L.flip(L.P{L.C{16n}, L.V{3n}}, t22, [k, dxy, r, j], pj), {==})))))) : Dg.Eq(Mt.Digits(k, g), Mt.Digits(j, m))}; %Equal.sym(U32, Ti.Sign.xor(x, y), Ro.Sign(s), hs) : {Ro.Round(_, t11, Mul.m(Ti.AllV(Vi.Abs(x)), Ti.AllV(Vi.Abs(y)))) == t6 : U32}; %Equal.sym(U32, Ti.AllV(Vi.Abs(x)), Gr.U(a), allv.eq(Vi.Abs(x), gx, kx, dx, hvx, tkx, kdx)) : {Ro.Round(Ro.Sign(s), t11, Mul.m(_, Ti.AllV(Vi.Abs(y)))) == t6 : U32}; %Equal.sym(U32, Ti.AllV(Vi.Abs(y)), Gr.U(b), allv.eq(Vi.Abs(y), gy, ky, dy, hvy, tky, kdy)) : {Ro.Round(Ro.Sign(s), t11, Mul.m(Gr.U(a), _)) == t6 : U32}; %Equal.sym(U32, Ti.AllE(Vi.Abs(x)), U32.sub(Gr.U(1n+ex), Gr.U(dx)), alle.eq(Vi.Abs(x), gx, ex, kx, dx, hvx, hex, tkx, kdx)) : {Ro.Round(Ro.Sign(s), Mul.e(_, Ti.AllE(Vi.Abs(y))), t25) == t6 : U32}; %Equal.sym(U32, Ti.AllE(Vi.Abs(y)), U32.sub(Gr.U(1n+ey), Gr.U(dy)), alle.eq(Vi.Abs(y), gy, ey, ky, dy, hvy, hey, tky, kdy)) : {Ro.Round(Ro.Sign(s), Mul.e(U32.sub(Gr.U(1n+ex), Gr.U(dx)), _), t25) == t6 : U32}; %Equal.sym(U32, t25, Gr.U(m), (+fa32 = {N.fits.more(24n, 8n, a, fa) : Nu.Fits(a)}; +fb32 = {N.fits.more(24n, 8n, b, fb) : Nu.Fits(b)}; +b_hi = Q.halved(8n, b); +fb_hi = {Dg.halved.fits(8n, 16n, b, fb) : Ne.Fits(16n, b_hi)}; +b0 = Rem(8n, b); -t19 = Nat.add(Q.times2(8n, b_hi), b0); +fb0 = {D.fits.to(8n, Sd.Word.from_nat(8n, b)) : Ne.Fits(8n, b0)}; +b1 = Rem(8n, b_hi); +fb1 = {D.fits.to(8n, Sd.Word.from_nat(8n, b_hi)) : Ne.Fits(8n, b1)}; +b2 = Q.halved(8n, b_hi); +fb2 = {Dg.halved.fits(8n, 8n, b_hi, fb_hi) : Ne.Fits(8n, b2)}; +b01 = Nat.add(Q.times2(8n, b1), b0); -t4 = Nat.add(Q.times2(16n, b2), b01); +fb01 = {Cl.fits.join(8n, 8n, b1, b0, fb0, fb1) : Ne.Fits(16n, b01)}; +eb = {(%Dg1.parts.high(8n, b_hi) : Dg.Eq(Nat.add(Q.times2(8n, _), b0), t4); %Equal.sym(Nat, Q.times2(8n, Nat.add(Q.times2(8n, b2), b1)), Nat.add(Q.times2(8n, Q.times2(8n, b2)), Q.times2(8n, b1)), D.times2.sum(8n, Q.times2(8n, b2), b1)) : Dg.Eq(Nat.add(_, b0), t4); %D.times2.add(8n, 8n, b2) : Dg.Eq(Nat.add(Nat.add(_, Q.times2(8n, b1)), b0), t4); K.add.assoc(Q.times2(16n, b2), Q.times2(8n, b1), b0)) : Dg.Eq(t19, t4)}; +b_eq = {Equal.trans(Nat, t4, t19, b, Equal.sym(Nat, t19, t4, eb), Dg1.parts.high(8n, b)) : Dg.Eq(t4, b)}; +u = Nat.mul(a, b0); +fu = {Su.fits.mul(24n, 8n, a, b0, fa, fb0) : Nu.Fits(u)}; +u_hi = Q.halved(8n, u); -t20 = Nat.add(Q.times2(8n, u_hi), Q.times2(8n, Nat.mul(a, b1))); +u_lo = Rem(8n, u); +t23 = N.from(32n, u_lo); +fu_lo = {D.fits.to(8n, Sd.Word.from_nat(8n, u)) : Ne.Fits(8n, u_lo)}; +hu = {(%Equal.sym(U32, U32.and(Gr.U(b), 255), Gr.U(b0), u32.mask8(b)) : {U32.mul(Gr.U(a), _) == Gr.U(u) : U32}; u32.mul(a, b0, fa32)) : {t16 == Gr.U(u) : U32}}; +w = Nat.add(u_hi, Nat.mul(a, b1)); -t27 = U32.and(Gr.U(w), 255); -t12 = Nat.add(Q.times2(8n, w), u_lo); +ab01 = {(%Equal.sym(Nat, Nat.mul(a, b01), Nat.add(Nat.mul(a, Q.times2(8n, b1)), u), L.mul.sum(a, Q.times2(8n, b1), b0)) : Dg.Eq(t12, _); %Equal.sym(Nat, Nat.mul(a, Q.times2(8n, b1)), Q.times2(8n, Nat.mul(a, b1)), D.mul.times2.r(8n, a, b1)) : Dg.Eq(t12, Nat.add(_, u)); %Equal.sym(Nat, Q.times2(8n, w), t20, D.times2.sum(8n, u_hi, Nat.mul(a, b1))) : Dg.Eq(Nat.add(_, u_lo), Nat.add(Q.times2(8n, Nat.mul(a, b1)), u)); %Dg1.parts.high(8n, u) : Dg.Eq(Nat.add(t20, u_lo), Nat.add(Q.times2(8n, Nat.mul(a, b1)), _)); L.eq([Q.times2(8n, u_hi), Q.times2(8n, Nat.mul(a, b1)), u_lo], [], L.p.P3(), L.p.V8(), {==})) : Dg.Eq(t12, Nat.mul(a, b01))}; +fw = {(%Cl.upper(8n, w, u_lo, fu_lo) : Ne.Fits(32n, _); %Equal.sym(Nat, t12, Nat.mul(a, b01), ab01) : Ne.Fits(32n, Q.halved(8n, _)); Dg.halved.fits(8n, 32n, Nat.mul(a, b01), Su.fits.mul(24n, 16n, a, b01, fa, fb01))) : Nu.Fits(w)}; +hw = {(%Equal.sym(U32, t16, Gr.U(u), hu) : {U32.add(O.Right(_, 8n), t21) == Gr.U(w) : U32}; %Equal.sym(U32, O.Right(Gr.U(u), 8n), Gr.U(u_hi), Nu.right(8n, u, fu)) : {U32.add(_, t21) == Gr.U(w) : U32}; %Equal.sym(U32, O.Right(Gr.U(b), 8n), Gr.U(b_hi), Nu.right(8n, b, fb32)) : {U32.add(Gr.U(u_hi), U32.mul(Gr.U(a), U32.and(_, 255))) == Gr.U(w) : U32}; %Equal.sym(U32, U32.and(Gr.U(b_hi), 255), Gr.U(b1), u32.mask8(b_hi)) : {U32.add(Gr.U(u_hi), U32.mul(Gr.U(a), _)) == Gr.U(w) : U32}; %Equal.sym(U32, U32.mul(Gr.U(a), Gr.U(b1)), Gr.U(Nat.mul(a, b1)), u32.mul(a, b1, fa32)) : {U32.add(Gr.U(u_hi), _) == Gr.U(w) : U32}; Equal.sym(U32, Gr.U(w), U32.add(Gr.U(u_hi), Gr.U(Nat.mul(a, b1))), Gr.nat(u_hi, Nat.mul(a, b1)))) : {t5 == Gr.U(w) : U32}}; +w_hi = Q.halved(8n, w); +w_lo = Rem(8n, w); -t14 = Sd.Word.is_zero(32n, N.from(32n, w_lo)); -t3 = Bool.and(Nat.is_eq(u_lo, 0n), Nat.is_eq(w_lo, 0n)); +fw_lo = {D.fits.to(8n, Sd.Word.from_nat(8n, w)) : Ne.Fits(8n, w_lo)}; +hi = Nat.add(w_hi, Nat.mul(a, b2)); +rem16 = Nat.add(Q.times2(8n, w_lo), u_lo); -t10 = Nat.is_eq(rem16, 0n); -t2 = Nat.add(Q.times2(16n, hi), rem16); -t18 = Nat.is_eq(Q.times2(16n, hi), t2); +frem16 = {Cl.fits.join(8n, 8n, w_lo, u_lo, fu_lo, fw_lo) : Ne.Fits(16n, rem16)}; +ab_eq2 = {(%b_eq : Dg.Eq(t2, Nat.mul(a, _)); %Equal.sym(Nat, Nat.mul(a, t4), Nat.add(Nat.mul(a, Q.times2(16n, b2)), Nat.mul(a, b01)), L.mul.sum(a, Q.times2(16n, b2), b01)) : Dg.Eq(t2, _); %Equal.sym(Nat, Nat.mul(a, Q.times2(16n, b2)), Q.times2(16n, Nat.mul(a, b2)), D.mul.times2.r(16n, a, b2)) : Dg.Eq(t2, Nat.add(_, Nat.mul(a, b01))); %ab01 : Dg.Eq(t2, Nat.add(Q.times2(16n, Nat.mul(a, b2)), _)); %Dg1.parts.high(8n, w) : Dg.Eq(t2, Nat.add(Q.times2(16n, Nat.mul(a, b2)), Nat.add(Q.times2(8n, _), u_lo))); %Equal.sym(Nat, Q.times2(8n, Nat.add(Q.times2(8n, w_hi), w_lo)), Nat.add(Q.times2(8n, Q.times2(8n, w_hi)), Q.times2(8n, w_lo)), D.times2.sum(8n, Q.times2(8n, w_hi), w_lo)) : Dg.Eq(t2, Nat.add(Q.times2(16n, Nat.mul(a, b2)), Nat.add(_, u_lo))); %D.times2.add(8n, 8n, w_hi) : Dg.Eq(t2, Nat.add(Q.times2(16n, Nat.mul(a, b2)), Nat.add(Nat.add(_, Q.times2(8n, w_lo)), u_lo))); %Equal.sym(Nat, Q.times2(16n, hi), Nat.add(Q.times2(16n, w_hi), Q.times2(16n, Nat.mul(a, b2))), D.times2.sum(16n, w_hi, Nat.mul(a, b2))) : Dg.Eq(Nat.add(_, rem16), Nat.add(Q.times2(16n, Nat.mul(a, b2)), Nat.add(Nat.add(Q.times2(16n, w_hi), Q.times2(8n, w_lo)), u_lo))); L.eq([Q.times2(16n, w_hi), Q.times2(16n, Nat.mul(a, b2)), Q.times2(8n, w_lo), u_lo], [], L.p.P11(), L.P{L.V{1n}, L.P{L.P{L.V{0n}, L.V{2n}}, L.V{3n}}}, {==})) : Dg.Eq(t2, Nat.mul(a, b))}; +h_hi_nat = {(%ab_eq2 : Dg.Eq(Q.halved(16n, _), hi); Cl.upper(16n, hi, rem16, frem16)) : Dg.Eq(Q.halved(16n, Nat.mul(a, b)), hi)}; +b2_eq = {Equal.sym(Nat, Q.halved(16n, b), b2, Dg.halved.add(8n, 8n, b)) : Dg.Eq(b2, Q.halved(16n, b))}; +h_hi = {(%Equal.sym(U32, t5, Gr.U(w), hw) : {U32.add(O.Right(_, 8n), t8) == Gr.U(hi) : U32}; %Equal.sym(U32, O.Right(Gr.U(w), 8n), Gr.U(w_hi), Nu.right(8n, w, fw)) : {U32.add(_, t8) == Gr.U(hi) : U32}; %Equal.sym(U32, O.Right(Gr.U(b), 16n), Gr.U(Q.halved(16n, b)), Nu.right(16n, b, fb32)) : {U32.add(Gr.U(w_hi), U32.mul(Gr.U(a), _)) == Gr.U(hi) : U32}; %b2_eq : {U32.add(Gr.U(w_hi), U32.mul(Gr.U(a), Gr.U(_))) == Gr.U(hi) : U32}; %Equal.sym(U32, U32.mul(Gr.U(a), Gr.U(b2)), Gr.U(Nat.mul(a, b2)), u32.mul(a, b2, fa32)) : {U32.add(Gr.U(w_hi), _) == Gr.U(hi) : U32}; Equal.sym(U32, Gr.U(hi), U32.add(Gr.U(w_hi), Gr.U(Nat.mul(a, b2))), Gr.nat(w_hi, Nat.mul(a, b2)))) : {U32.add(O.Right(t5, 8n), t8) == Gr.U(hi) : U32}}; +h_rem_eq = {(%Equal.sym(Bool, t10, Bool.and(Nat.is_eq(Q.times2(8n, w_lo), 0n), Nat.is_eq(u_lo, 0n)), eq.add.zero(Q.times2(8n, w_lo), u_lo)) : {_ == t3 : Bool}; %Equal.sym(Bool, Nat.is_eq(Q.times2(8n, w_lo), 0n), Nat.is_eq(w_lo, 0n), D.times2.none(8n, w_lo)) : {Bool.and(_, Nat.is_eq(u_lo, 0n)) == t3 : Bool}; {\{False: \{False: {==}; \{True: {==}; \{}}}; \{True: \{False: {==}; \{True: {==}; \{}}}; \{}}} : @a2: Bool -> @b3: Bool -> {Bool.and(a2, b3) == Bool.and(b3, a2) : Bool}}(Nat.is_eq(w_lo, 0n), Nat.is_eq(u_lo, 0n))) : {t10 == t3 : Bool}}; +h_lost = {(%Equal.sym(U32, t16, Gr.U(u), hu) : {U32.is_ne(U32.and(U32.or(_, t5), 255), 0) == t1 : Bool}; %Equal.sym(U32, t5, Gr.U(w), hw) : {U32.is_ne(U32.and(U32.or(Gr.U(u), _), 255), 0) == t1 : Bool}; %Equal.sym(U32, U32.and(U32.or(Gr.U(u), Gr.U(w)), 255), U32.or(U32.and(Gr.U(u), 255), t27), {\{U32: +x2 => \{U32: +y2 => \{U32: +z3 => (%Lo.and.or(32n, x2, y2, z3) : {U32{Word.and(32n, Word.or(32n, x2, y2), z3)} == U32{_} : U32}; {==}); \{}}; \{}}; \{}} : @a3: U32 -> @b4: U32 -> @m2: U32 -> {U32.and(U32.or(a3, b4), m2) == U32.or(U32.and(a3, m2), U32.and(b4, m2)) : U32}}(Gr.U(u), Gr.U(w), 255)) : {U32.is_ne(_, 0) == t1 : Bool}; %Equal.sym(U32, U32.and(Gr.U(u), 255), Gr.U(u_lo), u32.mask8(u)) : {U32.is_ne(U32.or(_, t27), 0) == t1 : Bool}; %Equal.sym(U32, t27, Gr.U(w_lo), u32.mask8(w)) : {U32.is_ne(U32.or(Gr.U(u_lo), _), 0) == t1 : Bool}; %Equal.sym(Bool, U32.is_eq(U32.or(Gr.U(u_lo), Gr.U(w_lo)), 0), t3, (%Equal.sym(Bool, Sd.Word.is_zero(32n, Word.or(32n, t23, N.from(32n, w_lo))), Bool.and(Sd.Word.is_zero(32n, t23), t14), is_zero.or(32n, t23, N.from(32n, w_lo))) : {_ == t3 : Bool}; %Equal.sym(Bool, Sd.Word.is_zero(32n, t23), Nat.is_eq(u_lo, 0n), Cl.zero.nat(32n, u_lo, N.fits.more(8n, 24n, u_lo, fu_lo))) : {Bool.and(_, t14) == t3 : Bool}; Equal.cong(Bool, Bool, z2 => Bool.and(Nat.is_eq(u_lo, 0n), z2), t14, Nat.is_eq(w_lo, 0n), Cl.zero.nat(32n, w_lo, N.fits.more(8n, 24n, w_lo, fw_lo))))) : {Bool.not(_) == t1 : Bool}; %h_rem_eq : {Bool.not(_) == t1 : Bool}; Equal.sym(Bool, t1, Bool.not(t10), (+hh = {(%ab_eq2 : Dg.Eq(Q.halved(16n, _), hi); Cl.upper(16n, hi, rem16, frem16)) : Dg.Eq(Q.halved(16n, Nat.mul(a, b)), hi)}; +nl = {(%Equal.sym(Nat, t2, Nat.mul(a, b), ab_eq2) : {Nat.is_eq(Q.times2(16n, hi), _) == Bool.not(t1) : Bool}; %hh : {Nat.is_eq(Q.times2(16n, _), Nat.mul(a, b)) == Bool.not(t1) : Bool}; Ro.lost(16n, Nat.mul(a, b))) : {t18 == Bool.not(t1) : Bool}}; +bl = {Equal.trans(Bool, Bool.not(t1), t18, t10, Equal.sym(Bool, t18, Bool.not(t1), nl), A.eq.add(Q.times2(16n, hi), rem16)) : {Bool.not(t1) == t10 : Bool}}; %Su.not.not(t1) : {_ == Bool.not(t10) : Bool}; %bl : {Bool.not(Bool.not(t1)) == Bool.not(_) : Bool}; {==}))) : {t7 == t1 : Bool}}; %Equal.sym(U32, U32.add(O.Right(t5, 8n), t8), Gr.U(hi), h_hi) : {U32.or(_, Me.Bit(t7)) == t17 : U32}; %Equal.sym(Bool, t7, t1, h_lost) : {U32.or(Gr.U(hi), Me.Bit(_)) == t17 : U32}; %h_hi_nat : {U32.or(Gr.U(_), Me.Bit(t1)) == t17 : U32}; %Equal.sym(Nat, Dg.Lose(16n, Nat.mul(a, b)), Dg.Jam(t1, Q.halved(16n, Nat.mul(a, b))), Dg.lose.is(15n, Nat.mul(a, b))) : {U32.or(Gr.U(Q.halved(16n, Nat.mul(a, b))), Me.Bit(t1)) == Gr.U(_) : U32}; Ro.or.bit(t1, Q.halved(16n, Nat.mul(a, b))))) : {Ro.Round(Ro.Sign(s), fe, _) == t6 : U32}; Mt.meet(47n, s, g, q, k, x_exp, m, fe, j, tk, fg, lk, fx, eq_q, hm, lm, eq_fe, hd)); \{}}; \{}} : @+digx2: K.P2({Vi.DigV(Vi.Abs(x)) == Gr.U(gx) : U32}, {Vi.DigE(Vi.Abs(x)) == Gr.U(1n+ex) : U32}) -> @+digy2: K.P2({Vi.DigV(Vi.Abs(y)) == Gr.U(gy) : U32}, {Vi.DigE(Vi.Abs(y)) == Gr.U(1n+ey) : U32}) -> {Mul.num(x, y) == Mt.Out(48n, Mt.Num(47n, Bool.xor(sx, sy), Nat.mul(gx, gy), U32.sub(U32.add(Vi.Low(ex), Vi.Low(ey)), 65536))) : U32}}(digx, digy)

# All 16 cases of View x View
# ---------------------------

def zero.class(s: Bool) -> {Cl.Class(F32.Float32.bits(Ro.Sign(s))) == Fl.Float.Class.zero{s} : Fl.Float.Class<24n>}:
  match s:
    case True{}:
      {==}
    case False{}:
      {==}

def inf.class(s: Bool) -> {Cl.Class(F32.Float32.bits(U32{Fi.Inf(s)})) == Fl.Float.Class.inf{s} : Fl.Float.Class<24n>}:
  match s:
    case True{}:
      {==}
    case False{}:
      {==}

def round.inf(s: Bool) -> {Ro.Round(Ro.Sign(s), 1000, 1) == U32.or(2139095040, Ro.Sign(s)) : U32}:
  match s:
    case True{}:
      {==}
    case False{}:
      {==}

def pure.num.num(+x: U32, +sx: Bool, +ex: Nat, +gx: Nat, +hx: Vi.Number<x, sx, ex, gx>, +y: U32, +sy: Bool, +ey: Nat, +gy: Nat, +hy: Vi.Number<y, sy, ey, gy>) ->
  {Mul(x, y) == U32{F32.Float32.mul(F32.Float32.bits(x), F32.Float32.bits(y))} : U32}:
  match hx hy:
    case Vi.Number{+szx, +clx, +fgx, +mex, +allx, +somex, _, _, +digx, +lessx} Vi.Number{+szy, +cly, +fgy, +mey, +ally, +somey, _, _, +digy, +lessy}:
      -t6 = Out.class(x, y)
      -t5 = N.from(48n, Nat.mul(gx, gy))
      -t3 = Ti.Sign.xor(x, y)
      -t7 = Ro.Round(t3, 1000, 1)
      -t4 = Bool.pick(U32, U32.is_ne(Ti.Both.nz(Vi.Abs(x), Vi.Abs(y)), 0), Mul.num(x, y), t3)
      -t2 = Bool.xor(sx, sy)
      -t1 = U32.sub(U32.add(Vi.Low(ex), Vi.Low(ey)), 65536)
      +hs = {(%Equal.sym(U32, x, Vi.X(sx, Cl.Size(ex, gx)), szx) : {Ti.Sign.xor(_, y) == Ro.Sign(t2) : U32};
              %Equal.sym(U32, y, Vi.X(sy, Cl.Size(ey, gy)), szy) : {Ti.Sign.xor(Vi.X(sx, Cl.Size(ex, gx)), _) == Ro.Sign(t2) : U32};
              xor.sign(N.from(31n, Cl.Size(ex, gx)), N.from(31n, Cl.Size(ey, gy)), sx, sy)) : {t3 == Ro.Sign(t2) : U32}}
      %Equal.sym(Bool, Vi.is_lt.of2(x), False{}, u32.lt.nlt(Vi.Abs(x), 2139095040, lessx)) :
        {Bool.pick(U32, U32.is_ne(U32.or(Me.Bit(_), U32.or(Me.Bit(Vi.is_lt.of2(y)), Vi.or.Abs2(x, y))), 0), 2143289344, pick.Abs(x, y)) == t6 : U32}
      %Equal.sym(Bool, Vi.is_lt.of2(y), False{}, u32.lt.nlt(Vi.Abs(y), 2139095040, lessy)) :
        {Bool.pick(U32, U32.is_ne(U32.or(0, U32.or(Me.Bit(_), Vi.or.Abs2(x, y))), 0), 2143289344, pick.Abs(x, y)) == t6 : U32}
      %Equal.sym(Bool, U32.is_eq(Vi.Abs(x), 2139095040), False{}, K.u32.lt.ne(Vi.Abs(x), 2139095040, lessx)) :
        {Bool.pick(U32, U32.is_ne(U32.or(0, U32.or(0, U32.or(U32.and(Me.Bit(_), Vi.Bit.Abs2(y)), U32.and(Vi.Bit.Abs2(x), Vi.Bit.Abs(y))))), 0), 2143289344, Bool.pick(U32, U32.is_ne(U32.or(Me.Bit(_), Vi.Bit.Abs(y)), 0), t7, t4)) == t6 : U32}
      %Equal.sym(Bool, U32.is_eq(Vi.Abs(y), 2139095040), False{}, K.u32.lt.ne(Vi.Abs(y), 2139095040, lessy)) :
        {Bool.pick(U32, U32.is_ne(U32.or(0, U32.or(0, U32.or(U32.and(0, Vi.Bit.Abs2(y)), U32.and(Vi.Bit.Abs2(x), Me.Bit(_))))), 0), 2143289344, Bool.pick(U32, U32.is_ne(U32.or(0, Me.Bit(_)), 0), t7, t4)) == t6 : U32}
      %Equal.sym(Bool, U32.is_eq(Vi.Abs(x), 0), False{}, Sdiv.num.abs.nz2(x, sx, ex, gx, szx, allx, somex)) :
        {Bool.pick(U32, U32.is_ne(U32.or(0, U32.or(0, U32.or(U32.and(0, Vi.Bit.Abs2(y)), U32.and(Me.Bit(_), 0)))), 0), 2143289344, Bool.pick(U32, False{}, t7, Bool.pick(U32, U32.is_ne(U32.and(Me.Bit(Bool.not(_)), Vi.Bit.Abs3(y)), 0), Mul.num(x, y), t3))) == t6 : U32}
      %Equal.sym(Bool, U32.is_eq(Vi.Abs(y), 0), False{}, Sdiv.num.abs.nz2(y, sy, ey, gy, szy, ally, somey)) :
        {Bool.pick(U32, U32.is_ne(U32.or(0, U32.or(0, U32.or(U32.and(0, Me.Bit(_)), 0))), 0), 2143289344, Bool.pick(U32, False{}, t7, Bool.pick(U32, U32.is_ne(U32.and(1, Me.Bit(Bool.not(_))), 0), Mul.num(x, y), t3))) == t6 : U32}
      %Equal.sym(Fl.Float.Class<24n>, Cl.Class(F32.Float32.bits(x)), Mt.Num(23n, sx, gx, Vi.Low(ex)), clx) :
        {Mul.num(x, y) == Mt.Out(48n, Fl.Float.mul.class(24n, _, Cl.Class(F32.Float32.bits(y)))) : U32}
      %Equal.sym(Fl.Float.Class<24n>, Cl.Class(F32.Float32.bits(y)), Mt.Num(23n, sy, gy, Vi.Low(ey)), cly) :
        {Mul.num(x, y) == Mt.Out(48n, Fl.Float.mul.class(24n, Mt.Num(23n, sx, gx, Vi.Low(ex)), _)) : U32}
      %Equal.sym(Fl.Float.Real<48n>, Fl.Float.Real.mul(24n, t2, Fl.Float.Real{sx, N.from(24n, gx), Vi.Low(ex)}, Fl.Float.Real{sy, N.from(24n, gy), Vi.Low(ey)}),
        Fl.Float.Real{t2, t5, t1},
        (%Equal.sym(Word(48n), Sd.Word.resize(24n, 48n, N.from(24n, gx)), N.from(48n, gx), Ne.pad(24n, 48n, gx, fgx, {==})) : {Fl.Float.Real{t2, Word.mul(48n, _, Sd.Word.resize(24n, 48n, N.from(24n, gy))), t1} == Fl.Float.Real{t2, t5, t1} : Fl.Float.Real<48n>}; %Equal.sym(Word(48n), Sd.Word.resize(24n, 48n, N.from(24n, gy)), N.from(48n, gy), Ne.pad(24n, 48n, gy, fgy, {==})) : {Fl.Float.Real{t2, Word.mul(48n, N.from(48n, gx), _), t1} == Fl.Float.Real{t2, t5, t1} : Fl.Float.Real<48n>}; Equal.cong(Word(48n), Fl.Float.Real<48n>, w => Fl.Float.Real{t2, w, t1}, Word.mul(48n, N.from(48n, gx), N.from(48n, gy)), t5, Su.mul(48n, gx, gy, N.fits.more(24n, 24n, gx, fgx))))) :
        {Mul.num(x, y) == Mt.Out(48n, Fl.Float.Class.num{_}) : U32}
      num.open(x, y, sx, ex, gx, sy, ey, gy, mex, mey, fgx, fgy, digx, digy, hs,
        some.nz(24n, gx, fgx, somex), some.nz(24n, gy, fgy, somey),
        some.nz(48n, Nat.mul(gx, gy), Su.fits.mul(24n, 24n, gx, gy, fgx, fgy), mul.nonzero(gx, gy, somex, somey)))

def pure.view(+x: U32, +y: U32, vx: Vi.View<x>, vy: Vi.View<y>) ->
  {Mul(x, y) == U32{F32.Float32.mul(F32.Float32.bits(x), F32.Float32.bits(y))} : U32}:
  match vx vy:
    case Vi.View.nan{+cx, +clx, +gtx} _:
      -t2 = U32.is_ne(Ti.Is.nan(Vi.Abs(x), Vi.Abs(y)), 0)
      +t1 = Cl.Class(F32.Float32.bits(y))
      +ylt = {Sadd.cmp.gt.lt(Vi.Abs(x), 2139095040, gtx) : K.Yes(Vi.is_lt.of2(x))}
      +rest = U32.or(Me.Bit(Vi.is_lt.of2(y)), Vi.or.Abs2(x, y))
      +ynan = {(%Equal.sym(Bool, Vi.is_lt.of2(x), True{}, ylt) : K.Yes(U32.is_ne(U32.or(Me.Bit(_), rest), 0)); Sdiv.or.one.l(rest)) : K.Yes(t2)}
      %Equal.sym(Bool, t2, True{}, ynan) : {Bool.pick(U32, _, 2143289344, pick.Abs(x, y)) == Out.class(x, y) : U32}
      %Equal.sym(Fl.Float.Class<24n>, Cl.Class(F32.Float32.bits(x)), Fl.Float.Class.nan{cx}, clx) : {2143289344 == Mt.Out(48n, Fl.Float.mul.class(24n, _, t1)) : U32}
      Equal.sym(U32, Mt.Out(48n, Fl.Float.mul.class(24n, Fl.Float.Class.nan{cx}, t1)), 2143289344, {\{Fl.Float.Class.nan: _ => {==}; \{Fl.Float.Class.inf: _ => {==}; \{Fl.Float.Class.zero: _ => {==}; \{Fl.Float.Class.num: _ => {==}; \{}}}}} : @b2: Fl.Float.Class<24n> -> {Mt.Out(48n, Fl.Float.mul.class(24n, Fl.Float.Class.nan{cx}, b2)) == 2143289344 : U32}}(t1))
    case _ Vi.View.nan{+cy, +cly, +gty}:
      -t4 = U32.is_ne(Ti.Is.nan(Vi.Abs(x), Vi.Abs(y)), 0)
      +t3 = Cl.Class(F32.Float32.bits(x))
      +ylt2 = {Sadd.cmp.gt.lt(Vi.Abs(y), 2139095040, gty) : K.Yes(Vi.is_lt.of2(y))}
      +rest2 = Vi.or.Abs2(x, y)
      +ynan2 = {(%Equal.sym(Bool, Vi.is_lt.of2(y), True{}, ylt2) : K.Yes(U32.is_ne(U32.or(Me.Bit(Vi.is_lt.of2(x)), U32.or(Me.Bit(_), rest2)), 0)); {\{U32: \{WCon: +x2 => +t => \{U32: \{WCon: _ => +u => (%Equal.sym(Bool, Bool.or(x2, True{}), True{}, K.or.t(x2)) : K.Yes(Bool.not(Cmp.is_eq(Word.cmp.fin(_, False{}, Word.cmp(31n, Word.or(31n, t, Word.or(31n, Word.zero(31n), u)), Word.zero(31n)))))); (%fin.tf(Word.cmp(31n, Word.or(31n, t, Word.or(31n, Word.zero(31n), u)), Word.zero(31n))) : {Bool.not(Cmp.is_eq(Word.cmp.fin(True{}, False{}, Word.cmp(31n, Word.or(31n, t, Word.or(31n, Word.zero(31n), u)), Word.zero(31n))))) == Bool.not(_) : Bool}; {==})); \{}}; \{}}; \{}}; \{}} : @a2: U32 -> @c2: U32 -> K.Yes(U32.is_ne(U32.or(a2, U32.or(1, c2)), 0))}(Me.Bit(Vi.is_lt.of2(x)), rest2)) : K.Yes(t4)}
      %Equal.sym(Bool, t4, True{}, ynan2) : {Bool.pick(U32, _, 2143289344, pick.Abs(x, y)) == Out.class(x, y) : U32}
      %Equal.sym(Fl.Float.Class<24n>, Cl.Class(F32.Float32.bits(y)), Fl.Float.Class.nan{cy}, cly) : {2143289344 == Mt.Out(48n, Fl.Float.mul.class(24n, t3, _)) : U32}
      Equal.sym(U32, Mt.Out(48n, Fl.Float.mul.class(24n, t3, Fl.Float.Class.nan{cy})), 2143289344, {\{Fl.Float.Class.nan: _ => {==}; \{Fl.Float.Class.inf: _ => {==}; \{Fl.Float.Class.zero: _ => {==}; \{Fl.Float.Class.num: _ => {==}; \{}}}}} : @a3: Fl.Float.Class<24n> -> {Mt.Out(48n, Fl.Float.mul.class(24n, a3, Fl.Float.Class.nan{cy})) == 2143289344 : U32}}(t3))
    case Vi.View.zero{+sx, +hx} Vi.View.zero{+sy, +hy}:
      %Equal.sym(U32, x, Ro.Sign(sx), hx) : {Mul(_, y) == U32{F32.Float32.mul(F32.Float32.bits(_), F32.Float32.bits(y))} : U32}
      %Equal.sym(U32, y, Ro.Sign(sy), hy) : {Mul(Ro.Sign(sx), _) == U32{F32.Float32.mul(F32.Float32.bits(Ro.Sign(sx)), F32.Float32.bits(_))} : U32}
      {\{False: \{False: {==}; \{True: {==}; \{}}}; \{True: \{False: {==}; \{True: {==}; \{}}}; \{}}} : @sx2: Bool -> @sy2: Bool -> {Mul(Ro.Sign(sx2), Ro.Sign(sy2)) == U32{F32.Float32.mul(F32.Float32.bits(Ro.Sign(sx2)), F32.Float32.bits(Ro.Sign(sy2)))} : U32}}(sx, sy)
    case Vi.View.inf{+sx, +hx} Vi.View.inf{+sy, +hy}:
      %Equal.sym(U32, x, U32{Fi.Inf(sx)}, hx) : {Mul(_, y) == U32{F32.Float32.mul(F32.Float32.bits(_), F32.Float32.bits(y))} : U32}
      %Equal.sym(U32, y, U32{Fi.Inf(sy)}, hy) : {Mul(U32{Fi.Inf(sx)}, _) == U32{F32.Float32.mul(F32.Float32.bits(U32{Fi.Inf(sx)}), F32.Float32.bits(_))} : U32}
      {\{False: \{False: {==}; \{True: {==}; \{}}}; \{True: \{False: {==}; \{True: {==}; \{}}}; \{}}} : @sx3: Bool -> @sy3: Bool -> {Mul(U32{Fi.Inf(sx3)}, U32{Fi.Inf(sy3)}) == U32{F32.Float32.mul(F32.Float32.bits(U32{Fi.Inf(sx3)}), F32.Float32.bits(U32{Fi.Inf(sy3)}))} : U32}}(sx, sy)
    case Vi.View.inf{+sx, +hx} Vi.View.zero{+sy, +hy}:
      %Equal.sym(U32, x, U32{Fi.Inf(sx)}, hx) : {Mul(_, y) == U32{F32.Float32.mul(F32.Float32.bits(_), F32.Float32.bits(y))} : U32}
      %Equal.sym(U32, y, Ro.Sign(sy), hy) : {Mul(U32{Fi.Inf(sx)}, _) == U32{F32.Float32.mul(F32.Float32.bits(U32{Fi.Inf(sx)}), F32.Float32.bits(_))} : U32}
      {\{False: \{False: {==}; \{True: {==}; \{}}}; \{True: \{False: {==}; \{True: {==}; \{}}}; \{}}} : @sx4: Bool -> @sy4: Bool -> {Mul(U32{Fi.Inf(sx4)}, Ro.Sign(sy4)) == U32{F32.Float32.mul(F32.Float32.bits(U32{Fi.Inf(sx4)}), F32.Float32.bits(Ro.Sign(sy4)))} : U32}}(sx, sy)
    case Vi.View.zero{+sx, +hx} Vi.View.inf{+sy, +hy}:
      %Equal.sym(U32, x, Ro.Sign(sx), hx) : {Mul(_, y) == U32{F32.Float32.mul(F32.Float32.bits(_), F32.Float32.bits(y))} : U32}
      %Equal.sym(U32, y, U32{Fi.Inf(sy)}, hy) : {Mul(Ro.Sign(sx), _) == U32{F32.Float32.mul(F32.Float32.bits(Ro.Sign(sx)), F32.Float32.bits(_))} : U32}
      {\{False: \{False: {==}; \{True: {==}; \{}}}; \{True: \{False: {==}; \{True: {==}; \{}}}; \{}}} : @sx5: Bool -> @sy5: Bool -> {Mul(Ro.Sign(sx5), U32{Fi.Inf(sy5)}) == U32{F32.Float32.mul(F32.Float32.bits(Ro.Sign(sx5)), F32.Float32.bits(U32{Fi.Inf(sy5)}))} : U32}}(sx, sy)
    case Vi.View.zero{+sx, +hx} Vi.View.number{+sy, +ey, +gy, +hy}:
      -t12 = Mul.num(Ro.Sign(sx), y)
      -t11 = Ro.Sign(Bool.xor(sx, sy))
      -t10 = U32.and(0, Vi.Bit.Abs2(y))
      -t9 = F32.Float32.bits(y)
      -t8 = Mt.Out(48n, Fl.Float.mul.class(24n, Cl.Class(F32.Float32.bits(Ro.Sign(sx))), Cl.Class(F32.Float32.bits(y))))
      -t5 = Ti.Sign.xor(Ro.Sign(sx), y)
      -t7 = Ro.Round(t5, 1000, 1)
      -t6 = Bool.pick(U32, U32.is_ne(U32.and(0, Vi.Bit.Abs3(y)), 0), t12, t5)
      %Equal.sym(U32, x, Ro.Sign(sx), hx) : {Mul(_, y) == U32{F32.Float32.mul(F32.Float32.bits(_), t9)} : U32}
      {\{Vi.Number: szy => cly2 => _ => _ => _ => _ => _ => _ => _ => +lessy => (+hs = {(%Equal.sym(U32, y, Vi.X(sy, Cl.Size(ey, gy)), szy) : {Ti.Sign.xor(Ro.Sign(sx), _) == t11 : U32}; xor.sign(Word.zero(31n), N.from(31n, Cl.Size(ey, gy)), sx, sy)) : {t5 == t11 : U32}}; %Equal.sym(U32, Vi.Abs(Ro.Sign(sx)), 0, Sadd.zero.abs(sx)) : {Bool.pick(U32, U32.is_ne(Ti.Is.nan(_, Vi.Abs(y)), 0), 2143289344, Bool.pick(U32, U32.is_ne(Ti.Is.inf(_, Vi.Abs(y)), 0), t7, Bool.pick(U32, U32.is_ne(Ti.Both.nz(_, Vi.Abs(y)), 0), t12, t5))) == t8 : U32}; %Equal.sym(Bool, Vi.is_lt.of2(y), False{}, u32.lt.nlt(Vi.Abs(y), 2139095040, lessy)) : {Bool.pick(U32, U32.is_ne(U32.or(0, U32.or(Me.Bit(_), U32.or(t10, U32.and(1, Vi.Bit.Abs(y))))), 0), 2143289344, Bool.pick(U32, U32.is_ne(U32.or(0, Vi.Bit.Abs(y)), 0), t7, t6)) == t8 : U32}; %Equal.sym(Bool, U32.is_eq(Vi.Abs(y), 2139095040), False{}, K.u32.lt.ne(Vi.Abs(y), 2139095040, lessy)) : {Bool.pick(U32, U32.is_ne(U32.or(0, U32.or(0, U32.or(t10, U32.and(1, Me.Bit(_))))), 0), 2143289344, Bool.pick(U32, U32.is_ne(U32.or(0, Me.Bit(_)), 0), t7, t6)) == t8 : U32}; %Equal.sym(U32, t10, 0, Lo.u32.zero.and(Vi.Bit.Abs2(y))) : {Bool.pick(U32, U32.is_ne(U32.or(0, U32.or(0, U32.or(_, 0))), 0), 2143289344, Bool.pick(U32, False{}, t7, t6)) == t8 : U32}; %Equal.sym(U32, U32.and(0, Vi.Bit.Abs3(y)), 0, Lo.u32.zero.and(Vi.Bit.Abs3(y))) : {Bool.pick(U32, U32.is_ne(_, 0), t12, t5) == t8 : U32}; %Equal.sym(Fl.Float.Class<24n>, Cl.Class(F32.Float32.bits(Ro.Sign(sx))), Fl.Float.Class.zero{sx}, zero.class(sx)) : {t5 == Mt.Out(48n, Fl.Float.mul.class(24n, _, Cl.Class(t9))) : U32}; %Equal.sym(Fl.Float.Class<24n>, Cl.Class(t9), Mt.Num(23n, sy, gy, Vi.Low(ey)), cly2) : {t5 == Mt.Out(48n, Fl.Float.mul.class(24n, Fl.Float.Class.zero{sx}, _)) : U32}; (%Equal.sym(U32, Mt.Out(48n, Fl.Float.Class.zero{Bool.xor(sx, sy)}), t11, Mt.out.zero(48n, Bool.xor(sx, sy))) : {t5 == _ : U32}; hs)); \{}} : @+hy2: Vi.Number<y, sy, ey, gy> -> {Mul(Ro.Sign(sx), y) == U32{F32.Float32.mul(F32.Float32.bits(Ro.Sign(sx)), t9)} : U32}}(hy)
    case Vi.View.number{+sx, +ex, +gx, +hx} Vi.View.zero{+sy, +hy}:
      -t20 = Mul.num(x, Ro.Sign(sy))
      -t19 = Ro.Sign(Bool.xor(sx, sy))
      -t18 = F32.Float32.bits(x)
      -t16 = F32.Float32.bits(Ro.Sign(sy))
      -t14 = Ti.Sign.xor(x, Ro.Sign(sy))
      -t17 = Ro.Round(t14, 1000, 1)
      -t15 = Bool.pick(U32, U32.is_ne(U32.and(Vi.Bit.Abs3(x), 0), 0), t20, t14)
      -t13 = Mt.Out(48n, Fl.Float.mul.class(24n, Cl.Class(t18), Cl.Class(t16)))
      %Equal.sym(U32, y, Ro.Sign(sy), hy) : {Mul(x, _) == U32{F32.Float32.mul(t18, F32.Float32.bits(_))} : U32}
      {\{Vi.Number: +szx => clx2 => _ => _ => allx => somex => _ => _ => _ => +lessx => (+hs2 = {(%Equal.sym(U32, x, Vi.X(sx, Cl.Size(ex, gx)), szx) : {Ti.Sign.xor(_, Ro.Sign(sy)) == t19 : U32}; xor.sign(N.from(31n, Cl.Size(ex, gx)), Word.zero(31n), sx, sy)) : {t14 == t19 : U32}}; %Equal.sym(U32, Vi.Abs(Ro.Sign(sy)), 0, Sadd.zero.abs(sy)) : {Bool.pick(U32, U32.is_ne(Ti.Is.nan(Vi.Abs(x), _), 0), 2143289344, Bool.pick(U32, U32.is_ne(Ti.Is.inf(Vi.Abs(x), _), 0), t17, Bool.pick(U32, U32.is_ne(Ti.Both.nz(Vi.Abs(x), _), 0), t20, t14))) == t13 : U32}; %Equal.sym(Bool, Vi.is_lt.of2(x), False{}, u32.lt.nlt(Vi.Abs(x), 2139095040, lessx)) : {Bool.pick(U32, U32.is_ne(U32.or(Me.Bit(_), U32.or(0, U32.or(U32.and(Vi.Bit.Abs(x), 1), U32.and(Vi.Bit.Abs2(x), 0)))), 0), 2143289344, Bool.pick(U32, U32.is_ne(U32.or(Vi.Bit.Abs(x), 0), 0), t17, t15)) == t13 : U32}; %Equal.sym(Bool, U32.is_eq(Vi.Abs(x), 2139095040), False{}, K.u32.lt.ne(Vi.Abs(x), 2139095040, lessx)) : {Bool.pick(U32, U32.is_ne(U32.or(0, U32.or(0, U32.or(U32.and(Me.Bit(_), 1), U32.and(Vi.Bit.Abs2(x), 0)))), 0), 2143289344, Bool.pick(U32, U32.is_ne(U32.or(Me.Bit(_), 0), 0), t17, t15)) == t13 : U32}; %Equal.sym(Bool, U32.is_eq(Vi.Abs(x), 0), False{}, Sdiv.num.abs.nz2(x, sx, ex, gx, szx, allx, somex)) : {Bool.pick(U32, U32.is_ne(U32.or(0, U32.or(0, U32.or(0, U32.and(Me.Bit(_), 0)))), 0), 2143289344, Bool.pick(U32, False{}, t17, Bool.pick(U32, U32.is_ne(U32.and(Me.Bit(Bool.not(_)), 0), 0), t20, t14))) == t13 : U32}; %Equal.sym(Fl.Float.Class<24n>, Cl.Class(t18), Mt.Num(23n, sx, gx, Vi.Low(ex)), clx2) : {t14 == Mt.Out(48n, Fl.Float.mul.class(24n, _, Cl.Class(t16))) : U32}; %Equal.sym(Fl.Float.Class<24n>, Cl.Class(t16), Fl.Float.Class.zero{sy}, zero.class(sy)) : {t14 == Mt.Out(48n, Fl.Float.mul.class(24n, Mt.Num(23n, sx, gx, Vi.Low(ex)), _)) : U32}; (%Equal.sym(U32, Mt.Out(48n, Fl.Float.Class.zero{Bool.xor(sx, sy)}), t19, Mt.out.zero(48n, Bool.xor(sx, sy))) : {t14 == _ : U32}; hs2)); \{}} : @+hx2: Vi.Number<x, sx, ex, gx> -> {Mul(x, Ro.Sign(sy)) == U32{F32.Float32.mul(t18, t16)} : U32}}(hx)
    case Vi.View.inf{+sx, +hx} Vi.View.number{+sy, +ey, +gy, +hy}:
      -t31 = U32.and(0, Vi.Bit.Abs(y))
      -t30 = Mt.Out(48n, Fl.Float.Class.inf{Bool.xor(sx, sy)})
      -t29 = F32.Float32.bits(U32{Fi.Inf(sx)})
      -t28 = F32.Float32.bits(y)
      +t27 = Sd.Word.cat(23n, 8n, Word.zero(23n), W.ones(8n))
      -t32 = Sd.Word.cat(31n, 1n, t27, WCon{sx, WNil{}})
      -t26 = Mul.num(U32{Fi.Inf(sx)}, y)
      -t25 = U32.is_ne(U32.or(1, Vi.Bit.Abs(y)), 0)
      -t24 = Ro.Sign(Bool.xor(sx, sy))
      -t22 = Ti.Sign.xor(U32{Fi.Inf(sx)}, y)
      -t23 = Ro.Round(t22, 1000, 1)
      -t21 = Mt.Out(48n, Fl.Float.mul.class(24n, Cl.Class(t29), Cl.Class(t28)))
      %Equal.sym(U32, x, U32{Fi.Inf(sx)}, hx) : {Mul(_, y) == U32{F32.Float32.mul(F32.Float32.bits(_), t28)} : U32}
      {\{Vi.Number: +szy2 => cly3 => _ => _ => ally => somey => _ => _ => _ => lessy2 => (+hs3 = {(%Equal.sym(U32, U32{Fi.Inf(sx)}, U32{t32}, Equal.sym(U32, U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{sx, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{sx, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, {==})) : {Ti.Sign.xor(_, y) == t24 : U32}; %Equal.sym(U32, y, Vi.X(sy, Cl.Size(ey, gy)), szy2) : {Ti.Sign.xor(U32{t32}, _) == t24 : U32}; xor.sign(t27, N.from(31n, Cl.Size(ey, gy)), sx, sy)) : {t22 == t24 : U32}}; %Equal.sym(U32, Vi.Abs(U32{Fi.Inf(sx)}), 2139095040, Sadd.inf.abs(sx)) : {Bool.pick(U32, U32.is_ne(Ti.Is.nan(_, Vi.Abs(y)), 0), 2143289344, Bool.pick(U32, U32.is_ne(Ti.Is.inf(_, Vi.Abs(y)), 0), t23, Bool.pick(U32, U32.is_ne(Ti.Both.nz(_, Vi.Abs(y)), 0), t26, t22))) == t21 : U32}; %Equal.sym(Bool, Vi.is_lt.of2(y), False{}, u32.lt.nlt(Vi.Abs(y), 2139095040, lessy2)) : {Bool.pick(U32, U32.is_ne(U32.or(0, U32.or(Me.Bit(_), U32.or(U32.and(1, Vi.Bit.Abs2(y)), t31))), 0), 2143289344, Bool.pick(U32, t25, t23, Bool.pick(U32, U32.is_ne(U32.and(1, Vi.Bit.Abs3(y)), 0), t26, t22))) == t21 : U32}; %Equal.sym(Bool, U32.is_eq(Vi.Abs(y), 0), False{}, Sdiv.num.abs.nz2(y, sy, ey, gy, szy2, ally, somey)) : {Bool.pick(U32, U32.is_ne(U32.or(0, U32.or(0, U32.or(U32.and(1, Me.Bit(_)), t31))), 0), 2143289344, Bool.pick(U32, t25, t23, Bool.pick(U32, U32.is_ne(U32.and(1, Me.Bit(Bool.not(_))), 0), t26, t22))) == t21 : U32}; %Equal.sym(U32, t31, 0, Lo.u32.zero.and(Vi.Bit.Abs(y))) : {Bool.pick(U32, U32.is_ne(U32.or(0, U32.or(0, U32.or(0, _))), 0), 2143289344, Bool.pick(U32, t25, t23, Bool.pick(U32, True{}, t26, t22))) == t21 : U32}; %Equal.sym(Bool, t25, True{}, Sdiv.or.one.l(Vi.Bit.Abs(y))) : {Bool.pick(U32, _, t23, t26) == t21 : U32}; %Equal.sym(Fl.Float.Class<24n>, Cl.Class(t29), Fl.Float.Class.inf{sx}, inf.class(sx)) : {t23 == Mt.Out(48n, Fl.Float.mul.class(24n, _, Cl.Class(t28))) : U32}; %Equal.sym(Fl.Float.Class<24n>, Cl.Class(t28), Mt.Num(23n, sy, gy, Vi.Low(ey)), cly3) : {t23 == Mt.Out(48n, Fl.Float.mul.class(24n, Fl.Float.Class.inf{sx}, _)) : U32}; %Equal.sym(U32, t22, t24, hs3) : {Ro.Round(_, 1000, 1) == t30 : U32}; (%Equal.sym(U32, t30, U32.or(2139095040, t24), Mt.out.inf(48n, Bool.xor(sx, sy))) : {Ro.Round(t24, 1000, 1) == _ : U32}; round.inf(Bool.xor(sx, sy)))); \{}} : @+hy3: Vi.Number<y, sy, ey, gy> -> {Mul(U32{Fi.Inf(sx)}, y) == U32{F32.Float32.mul(t29, t28)} : U32}}(hy)
    case Vi.View.number{+sx, +ex, +gx, +hx} Vi.View.inf{+sy, +hy}:
      -t42 = Mt.Out(48n, Fl.Float.Class.inf{Bool.xor(sx, sy)})
      -t41 = Mul.num(x, U32{Fi.Inf(sy)})
      -t40 = F32.Float32.bits(x)
      +t38 = Sd.Word.cat(23n, 8n, Word.zero(23n), W.ones(8n))
      -t43 = Sd.Word.cat(31n, 1n, t38, WCon{sy, WNil{}})
      -t37 = F32.Float32.bits(U32{Fi.Inf(sy)})
      -t35 = Ro.Sign(Bool.xor(sx, sy))
      -t34 = Ti.Sign.xor(x, U32{Fi.Inf(sy)})
      -t39 = Bool.pick(U32, U32.is_ne(U32.and(Vi.Bit.Abs3(x), 1), 0), t41, t34)
      -t36 = Ro.Round(t34, 1000, 1)
      -t33 = Mt.Out(48n, Fl.Float.mul.class(24n, Cl.Class(t40), Cl.Class(t37)))
      %Equal.sym(U32, y, U32{Fi.Inf(sy)}, hy) : {Mul(x, _) == U32{F32.Float32.mul(t40, F32.Float32.bits(_))} : U32}
      {\{Vi.Number: +szx2 => clx3 => _ => _ => allx2 => somex2 => _ => _ => _ => +lessx2 => (+hs4 = {(%Equal.sym(U32, U32{Fi.Inf(sy)}, U32{t43}, Equal.sym(U32, U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{sy, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{sy, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, {==})) : {Ti.Sign.xor(x, _) == t35 : U32}; %Equal.sym(U32, x, Vi.X(sx, Cl.Size(ex, gx)), szx2) : {Ti.Sign.xor(_, U32{t43}) == t35 : U32}; xor.sign(N.from(31n, Cl.Size(ex, gx)), t38, sx, sy)) : {t34 == t35 : U32}}; %Equal.sym(U32, Vi.Abs(U32{Fi.Inf(sy)}), 2139095040, Sadd.inf.abs(sy)) : {Bool.pick(U32, U32.is_ne(Ti.Is.nan(Vi.Abs(x), _), 0), 2143289344, Bool.pick(U32, U32.is_ne(Ti.Is.inf(Vi.Abs(x), _), 0), t36, Bool.pick(U32, U32.is_ne(Ti.Both.nz(Vi.Abs(x), _), 0), t41, t34))) == t33 : U32}; %Equal.sym(Bool, Vi.is_lt.of2(x), False{}, u32.lt.nlt(Vi.Abs(x), 2139095040, lessx2)) : {Bool.pick(U32, U32.is_ne(U32.or(Me.Bit(_), U32.or(0, U32.or(U32.and(Vi.Bit.Abs(x), 0), U32.and(Vi.Bit.Abs2(x), 1)))), 0), 2143289344, Bool.pick(U32, U32.is_ne(U32.or(Vi.Bit.Abs(x), 1), 0), t36, t39)) == t33 : U32}; %Equal.sym(Bool, U32.is_eq(Vi.Abs(x), 2139095040), False{}, K.u32.lt.ne(Vi.Abs(x), 2139095040, lessx2)) : {Bool.pick(U32, U32.is_ne(U32.or(0, U32.or(0, U32.or(U32.and(Me.Bit(_), 0), U32.and(Vi.Bit.Abs2(x), 1)))), 0), 2143289344, Bool.pick(U32, U32.is_ne(U32.or(Me.Bit(_), 1), 0), t36, t39)) == t33 : U32}; %Equal.sym(Bool, U32.is_eq(Vi.Abs(x), 0), False{}, Sdiv.num.abs.nz2(x, sx, ex, gx, szx2, allx2, somex2)) : {Bool.pick(U32, U32.is_ne(U32.or(0, U32.or(0, U32.or(0, U32.and(Me.Bit(_), 1)))), 0), 2143289344, Bool.pick(U32, True{}, t36, Bool.pick(U32, U32.is_ne(U32.and(Me.Bit(Bool.not(_)), 1), 0), t41, t34))) == t33 : U32}; %Equal.sym(Fl.Float.Class<24n>, Cl.Class(t40), Mt.Num(23n, sx, gx, Vi.Low(ex)), clx3) : {t36 == Mt.Out(48n, Fl.Float.mul.class(24n, _, Cl.Class(t37))) : U32}; %Equal.sym(Fl.Float.Class<24n>, Cl.Class(t37), Fl.Float.Class.inf{sy}, inf.class(sy)) : {t36 == Mt.Out(48n, Fl.Float.mul.class(24n, Mt.Num(23n, sx, gx, Vi.Low(ex)), _)) : U32}; %Equal.sym(U32, t34, t35, hs4) : {Ro.Round(_, 1000, 1) == t42 : U32}; (%Equal.sym(U32, t42, U32.or(2139095040, t35), Mt.out.inf(48n, Bool.xor(sx, sy))) : {Ro.Round(t35, 1000, 1) == _ : U32}; round.inf(Bool.xor(sx, sy)))); \{}} : @+hx3: Vi.Number<x, sx, ex, gx> -> {Mul(x, U32{Fi.Inf(sy)}) == U32{F32.Float32.mul(t40, t37)} : U32}}(hx)
    case Vi.View.number{+sx, +ex, +gx, +hx} Vi.View.number{+sy, +ey, +gy, +hy}:
      pure.num.num(x, sx, ex, gx, hx, y, sy, ey, gy, hy)

# LAW: mul gives Float32.mul
def mul() -> Lw.Law(F32.Flo.mul{}):
  Fls.turn(F32.Flo.mul{}, +o => +m => +x1 => +x2 => +y1 => +y2 => +u => +w => fs => +fe => +fm => +hc =>
    (+t1 = Lw.Bits(F32.Flo.mul{}, x1, y1); (+a = Vi.Abs(x1); +b = Vi.Abs(y1); +s = Ti.Sign.xor(x1, y1); Ti.run(o, m, x1, x2, y1, y2, x1, u, w, fs, fe, fm, t1, b, Mul.num(x1, y1), (%Equal.sym(U32, St.Frame.code(o), 73, hc) : {b == Ti.Turned(_, b) : U32}; %Equal.sym(U32, U32.and(0, Me.Bit(U32.is_eq(b, 0))), 0, Lo.u32.zero.and(Me.Bit(U32.is_eq(b, 0)))) : {b == Me.Pick(_, 2139095040, Me.Pick(U32.and(0, Me.Bit.of2(b)), 0, b)) : U32}; %Equal.sym(U32, U32.and(0, Me.Bit.of2(b)), 0, Lo.u32.zero.and(Me.Bit.of2(b))) : {b == Me.Pick(_, 0, b) : U32}; {==}), h => _ => _ => _ => Ti.both(z => St.Ends(o, m, t1, z), o, m, a, x2, b, y2, x1, u, w, s, fe, fm, R.if.no(z => St.Ends(o, m, t1, z), Ma.Eq(Ma.V(Ma.Code()), Ma.K(74)), Ma.Digits.div(), Ma.Digits.mul(), Ma.Float.round(), 0, 0, St.V(o, Ti.AllV(a), Ti.AllE(a), Ti.AllV(b), Ti.AllE(b), x1, Ti.Shift24(b), w, s, fe, fm), m, 0, (%Equal.sym(U32, St.Frame.code(o), 73, hc) : {Some{Me.Bit(U32.is_eq(_, 74))} == Some{0} : Maybe<&2, U32>}; {==}), {==}, Rr.round(o, m, Ti.AllV(a), Ti.AllE(a), Ti.AllV(b), Ti.AllE(b), x1, Mul.u(Ti.AllV(a), Ti.AllV(b)), Mul.w(Ti.AllV(a), Ti.AllV(b)), s, Mul.e(Ti.AllE(a), Ti.AllE(b)), Mul.m(Ti.AllV(a), Ti.AllV(b)), t1, h))), pure.view(x1, y1, Vi.view(x1), Vi.view(y1))))))
