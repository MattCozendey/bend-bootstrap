import Base
import ../../../../../Shared/shared.bend as Sd
import ../../../../../Shared/num/float.bend as Fl
import ../../../../../Shared/f32.bend as F32
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Shared/proofs/num.bend as N
import ../../../../../Shared/proofs/numop.bend as Q
import ../../../../../Shared/proofs/word.bend as W
import ../../../../../Shared/proofs/sums.bend as Su
import ../../../../../Shared/proofs/lin.bend as Li
import ../../../../../Shared/proofs/u32_group.bend as Gr
import ../../../Model/shared/memory.bend as Mm
import ../../../Shader/impl.bend as Sh
import ../../../Shader/proofs/meaning.bend as Me
import ../../impl.bend as Ma
import ../run.bend as R
import ../operand.bend as O
import ./digits.bend as Dg
import ./numbers.bend as Nu
import ./nearest.bend as Ne
import ./finish.bend as Fi
import ./round.bend as Ro
import ./rounded.bend as Rd
import ./meet.bend as Mt
import ./class.bend as Cl
import ./view.bend as Vi
import ./state.bend as St
import ./rround.bend as Rr
import ./law.bend as Lw
import ./floats.bend as Fls
import ./common.bend as Cm
import ../../../../../Shared/proofs/nums.bend as Nms

# Multiplication of F32
# =====================

def Mul.u(+x: U32, +y: U32) -> U32:
  U32.mul(x, U32.and(y, 255))

def Mul.w(+x: U32, +y: U32) -> U32:
  U32.add(O.Right(Mul.u(x, y), 8n), U32.mul(x, U32.and(O.Right(y, 8n), 255)))

def Mul.m(+x: U32, +y: U32) -> U32:
  U32.or(U32.add(O.Right(Mul.w(x, y), 8n), U32.mul(x, O.Right(y, Nms.n16()))),
    Me.Bit(U32.is_ne(U32.and(U32.or(Mul.u(x, y), Mul.w(x, y)), 255), 0)))

def Mul.e(+ex: U32, +ey: U32) -> U32:
  U32.sub(U32.add(ex, ey), 126)

def Mul.num(+x: U32, +y: U32) -> U32:
  Ro.Round(Cm.Sign.xor(x, y), Mul.e(Cm.AllE(Vi.Abs(x)), Cm.AllE(Vi.Abs(y))), Mul.m(Cm.AllV(Vi.Abs(x)), Cm.AllV(Vi.Abs(y))))

def Mul(+x: U32, +y: U32) -> U32:
  Cm.Times.at(Cm.Sign.xor(x, y), Vi.Abs(x), Vi.Abs(y), Mul.num(x, y))

# Run of Float.times for mul
# --------------------------

def d.zero(+o: St.Frame, +m: Mm.Buffers, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32,
  hc: {St.Frame.code(o) == 73 : U32}) ->
  R.Is(Ma.Eq(Ma.V(Ma.Code()), Ma.K(74)), St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, 0):
  %Equal.sym(U32, St.Frame.code(o), 73, hc) : {Some{Me.Bit(U32.is_eq(_, 74))} == Some{0} : Maybe<&2, U32>}
  {==}

def run(+o: St.Frame, +m: Mm.Buffers, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32, +r: U32,
  +hc: {St.Frame.code(o) == 73 : U32}, +e: {Mul(xl, yl) == r : U32}) ->
  St.Ends(o, m, r, R.Run(Ma.Float.times(Ma.Eq(Ma.V(Ma.Code()), Ma.K(74))), 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m)):
  +ax = Vi.Abs(xl)
  +ay = Vi.Abs(yl)
  +sf = Cm.Sign.xor(xl, yl)
  Cm.times.start(o, m, xl, xh, yl, yh, rl, u, w, fs, fe, fm, r,
  R.set(e0 => St.Ends(o, m, r, e0), Ma.YL(),
    Ma.Pick(Ma.And(Ma.Eq(Ma.V(Ma.Code()), Ma.K(74)), Ma.Eq(Ma.Y(), Ma.K(0))), Ma.Inf(),
      Ma.Pick(Ma.And(Ma.Eq(Ma.V(Ma.Code()), Ma.K(74)), Ma.Eq(Ma.Y(), Ma.Inf())), Ma.K(0), Ma.Y())),
    Cm.C.times.if.nan(), 0, 0, St.V(o, ax, xh, ay, yh, rl, u, w, sf, fe, fm), m, ay,
    R.pick(Ma.And(Ma.Eq(Ma.V(Ma.Code()), Ma.K(74)), Ma.Eq(Ma.Y(), Ma.K(0))), Ma.Inf(),
      Ma.Pick(Ma.And(Ma.Eq(Ma.V(Ma.Code()), Ma.K(74)), Ma.Eq(Ma.Y(), Ma.Inf())), Ma.K(0), Ma.Y()),
      St.V(o, ax, xh, ay, yh, rl, u, w, sf, fe, fm), m, 0, 2139095040, ay,
      R.bin(Sh.Bin.and{}, Ma.Eq(Ma.V(Ma.Code()), Ma.K(74)), Ma.Eq(Ma.Y(), Ma.K(0)), St.V(o, ax, xh, ay, yh, rl, u, w, sf, fe, fm), m, 0, Me.Bit(U32.is_eq(ay, 0)), 0,
        d.zero(o, m, ax, xh, ay, yh, rl, u, w, sf, fe, fm, hc), {==}, R.some(U32.and(0, Me.Bit(U32.is_eq(ay, 0))), 0, Cm.zero.and(Me.Bit(U32.is_eq(ay, 0))))),
      {==},
      R.pick(Ma.And(Ma.Eq(Ma.V(Ma.Code()), Ma.K(74)), Ma.Eq(Ma.Y(), Ma.Inf())), Ma.K(0), Ma.Y(),
        St.V(o, ax, xh, ay, yh, rl, u, w, sf, fe, fm), m, 0, 0, ay,
        R.bin(Sh.Bin.and{}, Ma.Eq(Ma.V(Ma.Code()), Ma.K(74)), Ma.Eq(Ma.Y(), Ma.Inf()), St.V(o, ax, xh, ay, yh, rl, u, w, sf, fe, fm), m, 0, Me.Bit(U32.is_eq(ay, 2139095040)), 0,
          d.zero(o, m, ax, xh, ay, yh, rl, u, w, sf, fe, fm, hc), {==}, R.some(U32.and(0, Me.Bit(U32.is_eq(ay, 2139095040))), 0, Cm.zero.and(Me.Bit(U32.is_eq(ay, 2139095040))))),
        {==}, {==})),
    St.with.yl(e0 => St.Ends(o, m, r, e0), o, ax, xh, ay, yh, rl, u, w, sf, fe, fm, ay, m, Cm.C.times.if.nan(),
      Cm.run.times.core(o, m, ax, xh, ay, yh, rl, u, w, sf, fe, fm, Mul.num(xl, yl), r, e,
      _ => _ => _ => +em =>
        R.if.no(e0 => St.Ends(o, m, r, R.Then(R.Then(R.Then(e0, Ma.End(), 0, 0), Ma.End(), 0, 0), Ma.End(), 0, 0)),
          Ma.Eq(Ma.V(Ma.Code()), Ma.K(74)), Ma.Digits.div(), Ma.Digits.mul(), Ma.Float.round(), 0, 0,
          St.V(o, Cm.AllV(ax), Cm.AllE(ax), Cm.AllV(ay), Cm.AllE(ay), rl, Cm.Shift24(ay), w, sf, fe, fm), m, 0,
          d.zero(o, m, Cm.AllV(ax), Cm.AllE(ax), Cm.AllV(ay), Cm.AllE(ay), rl, Cm.Shift24(ay), w, sf, fe, fm, hc), {==},
          St.after(e0 => St.Ends(o, m, r, R.Then(R.Then(R.Then(e0, Ma.End(), 0, 0), Ma.End(), 0, 0), Ma.End(), 0, 0)), o, m, r,
            R.Run(Ma.Float.round(), 0, 0, St.V(o, Cm.AllV(ax), Cm.AllE(ax), Cm.AllV(ay), Cm.AllE(ay), rl,
              Mul.u(Cm.AllV(ax), Cm.AllV(ay)), Mul.w(Cm.AllV(ax), Cm.AllV(ay)), sf, Mul.e(Cm.AllE(ax), Cm.AllE(ay)), Mul.m(Cm.AllV(ax), Cm.AllV(ay))), m),
            Rr.round(o, m, Cm.AllV(ax), Cm.AllE(ax), Cm.AllV(ay), Cm.AllE(ay), rl,
              Mul.u(Cm.AllV(ax), Cm.AllV(ay)), Mul.w(Cm.AllV(ax), Cm.AllV(ay)), sf, Mul.e(Cm.AllE(ax), Cm.AllE(ay)), Mul.m(Cm.AllV(ax), Cm.AllV(ay)), r, em),
            +xl2 => +xh2 => +yl2 => +yh2 => +u2 => +w2 => +fs2 => +fe2 => +fm2 =>
              St.ends(o, m, xl2, xh2, yl2, yh2, r, u2, w2, fs2, fe2, fm2, r, {==})))))))

# Mul-specific arithmetic & 8-bit decomposition
# ---------------------------------------------

def word.and.or(n: Nat, a: Word(n), b: Word(n), m: Word(n)) -> {Word.and(n, Word.or(n, a, b), m) == Word.or(n, Word.and(n, a, m), Word.and(n, b, m)) : Word(n)}:
  match n a b m:
    case 0n WNil{} WNil{} WNil{}: {==}
    case 1n++p WCon{+x, +t} WCon{+y, +u} WCon{+z, +v}:
      W.con2.eq(p, Bool.and(Bool.or(x, y), z), Bool.or(Bool.and(x, z), Bool.and(y, z)),
        Word.and(p, Word.or(p, t, u), v), Word.or(p, Word.and(p, t, v), Word.and(p, u, v)),
        Cm.bool.and.or(x, y, z), word.and.or(p, t, u, v))

def u32.and.or(a: U32, b: U32, m: U32) -> {U32.and(U32.or(a, b), m) == U32.or(U32.and(a, m), U32.and(b, m)) : U32}:
  match a b m:
    case U32{+x} U32{+y} U32{+z}:
      Equal.cong(Word(Nms.n32()), U32, v => U32{v}, Word.and(Nms.n32(), Word.or(Nms.n32(), x, y), z), Word.or(Nms.n32(), Word.and(Nms.n32(), x, z), Word.and(Nms.n32(), y, z)), word.and.or(Nms.n32(), x, y, z))

def fin.tf(c: Cmp) -> {Cmp.is_eq(Word.cmp.fin(True{}, False{}, c)) == False{} : Bool}:
  match c:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def is_zero.con(+p: Nat, b: Bool, +t: Word(p)) -> {Sd.Word.is_zero(1n+p, WCon{b, t}) == Bool.and(Bool.not(b), Sd.Word.is_zero(p, t)) : Bool}:
  match b:
    case True{}: fin.tf(Word.cmp(p, t, Word.zero(p)))
    case False{}: Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), Word.cmp.fin(False{}, False{}, Word.cmp(p, t, Word.zero(p))), Word.cmp(p, t, Word.zero(p)), Q.fin.same(False{}, Word.cmp(p, t, Word.zero(p))))

def bool.zero.or(x: Bool, y: Bool, a: Bool, b: Bool) ->
  {Bool.and(Bool.not(Bool.or(x, y)), Bool.and(a, b)) == Bool.and(Bool.and(Bool.not(x), a), Bool.and(Bool.not(y), b)) : Bool}:
  match x y:
    case False{} False{}: {==}
    case False{} True{}: Equal.sym(Bool, Bool.and(a, False{}), False{}, K.and.f(a))
    case True{} False{}: {==}
    case True{} True{}: {==}

def is_zero.or(n: Nat, a: Word(n), b: Word(n)) -> {Sd.Word.is_zero(n, Word.or(n, a, b)) == Bool.and(Sd.Word.is_zero(n, a), Sd.Word.is_zero(n, b)) : Bool}:
  match n a b:
    case 0n WNil{} WNil{}: {==}
    case 1n++p WCon{+x, +t} WCon{+y, +u}:
      %Equal.sym(Bool, Sd.Word.is_zero(1n+p, WCon{Bool.or(x, y), Word.or(p, t, u)}), Bool.and(Bool.not(Bool.or(x, y)), Sd.Word.is_zero(p, Word.or(p, t, u))), is_zero.con(p, Bool.or(x, y), Word.or(p, t, u))) :
        {_ == Bool.and(Sd.Word.is_zero(1n+p, WCon{x, t}), Sd.Word.is_zero(1n+p, WCon{y, u})) : Bool}
      %Equal.sym(Bool, Sd.Word.is_zero(1n+p, WCon{x, t}), Bool.and(Bool.not(x), Sd.Word.is_zero(p, t)), is_zero.con(p, x, t)) :
        {Bool.and(Bool.not(Bool.or(x, y)), Sd.Word.is_zero(p, Word.or(p, t, u))) == Bool.and(_, Sd.Word.is_zero(1n+p, WCon{y, u})) : Bool}
      %Equal.sym(Bool, Sd.Word.is_zero(1n+p, WCon{y, u}), Bool.and(Bool.not(y), Sd.Word.is_zero(p, u)), is_zero.con(p, y, u)) :
        {Bool.and(Bool.not(Bool.or(x, y)), Sd.Word.is_zero(p, Word.or(p, t, u))) == Bool.and(Bool.and(Bool.not(x), Sd.Word.is_zero(p, t)), _) : Bool}
      %Equal.sym(Bool, Sd.Word.is_zero(p, Word.or(p, t, u)), Bool.and(Sd.Word.is_zero(p, t), Sd.Word.is_zero(p, u)), is_zero.or(p, t, u)) :
        {Bool.and(Bool.not(Bool.or(x, y)), _) == Bool.and(Bool.and(Bool.not(x), Sd.Word.is_zero(p, t)), Bool.and(Bool.not(y), Sd.Word.is_zero(p, u))) : Bool}
      bool.zero.or(x, y, Sd.Word.is_zero(p, t), Sd.Word.is_zero(p, u))

def u32.or.zero(+a: Nat, +b: Nat, +ha: Nu.Fits(a), +hb: Nu.Fits(b)) ->
  {U32.is_eq(U32.or(Gr.U(a), Gr.U(b)), 0) == Bool.and(Nat.is_eq(a, 0n), Nat.is_eq(b, 0n)) : Bool}:
  %Equal.sym(Bool, Sd.Word.is_zero(Nms.n32(), Word.or(Nms.n32(), N.from(Nms.n32(), a), N.from(Nms.n32(), b))), Bool.and(Sd.Word.is_zero(Nms.n32(), N.from(Nms.n32(), a)), Sd.Word.is_zero(Nms.n32(), N.from(Nms.n32(), b))), is_zero.or(Nms.n32(), N.from(Nms.n32(), a), N.from(Nms.n32(), b))) :
    {_ == Bool.and(Nat.is_eq(a, 0n), Nat.is_eq(b, 0n)) : Bool}
  %Equal.sym(Bool, Sd.Word.is_zero(Nms.n32(), N.from(Nms.n32(), a)), Nat.is_eq(a, 0n), Cl.zero.nat(Nms.n32(), a, ha)) : {Bool.and(_, Sd.Word.is_zero(Nms.n32(), N.from(Nms.n32(), b))) == Bool.and(Nat.is_eq(a, 0n), Nat.is_eq(b, 0n)) : Bool}
  Equal.cong(Bool, Bool, z => Bool.and(Nat.is_eq(a, 0n), z), Sd.Word.is_zero(Nms.n32(), N.from(Nms.n32(), b)), Nat.is_eq(b, 0n), Cl.zero.nat(Nms.n32(), b, hb))

def mul.add.r(+x: Nat, +a: Nat, +b: Nat) -> Dg.Eq(Nat.mul(x, Nat.add(a, b)), Nat.add(Nat.mul(x, a), Nat.mul(x, b))):
  %Equal.sym(Nat, Nat.mul(x, Nat.add(a, b)), Nat.mul(Nat.add(a, b), x), Li.mul.flip(x, Nat.add(a, b))) : Dg.Eq(_, Nat.add(Nat.mul(x, a), Nat.mul(x, b)))
  %Equal.sym(Nat, Nat.mul(Nat.add(a, b), x), Nat.add(Nat.mul(a, x), Nat.mul(b, x)), Li.mul.add.l(a, b, x)) : Dg.Eq(_, Nat.add(Nat.mul(x, a), Nat.mul(x, b)))
  %Equal.sym(Nat, Nat.mul(a, x), Nat.mul(x, a), Li.mul.flip(a, x)) : Dg.Eq(Nat.add(_, Nat.mul(b, x)), Nat.add(Nat.mul(x, a), Nat.mul(x, b)))
  Equal.cong(Nat, Nat, n => Nat.add(Nat.mul(x, a), n), Nat.mul(b, x), Nat.mul(x, b), Li.mul.flip(b, x))

def le.double.bit(o: Bool, +m: Nat) -> Li.Le(Nat.double(m), Q.bit(o, m)):
  match o:
    case False{}: K.le.refl(Nat.double(m))
    case True{}: K.le.succ(Nat.double(m), Nat.double(m), K.le.refl(Nat.double(m)))

def half.mul.l(+a: Nat, +b: Nat) -> Li.Le(Nat.mul(Q.half(a), b), Q.half(Nat.mul(a, b))):
  %Dg.half.double(Nat.mul(Q.half(a), b)) : Li.Le(_, Q.half(Nat.mul(a, b)))
  Dg.half.mono(Nat.double(Nat.mul(Q.half(a), b)), Nat.mul(a, b),
    (%Su.mul.even(Q.half(a), b) : Li.Le(_, Nat.mul(a, b));
     Cm.mul.mono.l(Nat.double(Q.half(a)), a, b, (%Q.halves(a) : Li.Le(Nat.double(Q.half(a)), _); le.double.bit(Q.odd(a), Q.half(a))))))

def halved.mul.l(u: Nat, +a: Nat, +b: Nat) -> Li.Le(Nat.mul(Q.halved(u, a), b), Q.halved(u, Nat.mul(a, b))):
  match u:
    case 0n: K.le.refl(Nat.mul(a, b))
    case 1n++p:
      K.le.trans(Nat.mul(Q.halved(p, Q.half(a)), b), Q.halved(p, Nat.mul(Q.half(a), b)), Q.halved(p, Q.half(Nat.mul(a, b))),
        halved.mul.l(p, Q.half(a), b), Dg.halved.mono(p, Nat.mul(Q.half(a), b), Q.half(Nat.mul(a, b)), half.mul.l(a, b)))

def halved.mul(+u: Nat, +v: Nat, +a: Nat, +b: Nat) -> Li.Le(Nat.mul(Q.halved(u, a), Q.halved(v, b)), Q.halved(Nat.add(u, v), Nat.mul(a, b))):
  %Equal.sym(Nat, Q.halved(Nat.add(u, v), Nat.mul(a, b)), Q.halved(v, Q.halved(u, Nat.mul(a, b))), Dg.halved.add(u, v, Nat.mul(a, b))) : Li.Le(Nat.mul(Q.halved(u, a), Q.halved(v, b)), _)
  K.le.trans(Nat.mul(Q.halved(u, a), Q.halved(v, b)), Q.halved(v, Nat.mul(Q.halved(u, a), b)), Q.halved(v, Q.halved(u, Nat.mul(a, b))),
    (%Equal.sym(Nat, Nat.mul(Q.halved(u, a), Q.halved(v, b)), Nat.mul(Q.halved(v, b), Q.halved(u, a)), Li.mul.flip(Q.halved(u, a), Q.halved(v, b))) : Li.Le(_, Q.halved(v, Nat.mul(Q.halved(u, a), b)));
     %Equal.sym(Nat, Nat.mul(Q.halved(u, a), b), Nat.mul(b, Q.halved(u, a)), Li.mul.flip(Q.halved(u, a), b)) : Li.Le(Nat.mul(Q.halved(v, b), Q.halved(u, a)), Q.halved(v, _));
     halved.mul.l(v, b, Q.halved(u, a))),
    Dg.halved.mono(v, Nat.mul(Q.halved(u, a), b), Q.halved(u, Nat.mul(a, b)), halved.mul.l(u, a, b)))

def top.le.if(c: Bool, +p: Nat, +n: Nat, +q: Nat, +top: Dg.Top(p, n), +h: Li.Le(1n, Q.halved(q, n)), +e: {Nat.is_lt(p, q) == c : Bool}) -> Li.Le(q, p):
  match c:
    case False{}: K.lt.not(p, q, e)
    case True{}:
      +d = Nat.sub(q, 1n+p)
      +z : Dg.Eq(Q.halved(q, n), 0n) =
        (%K.le.sub(1n+p, q, K.lt.le(p, q, e)) : Dg.Eq(Q.halved(_, n), 0n);
         %K.add.succ(p, d) : Dg.Eq(Q.halved(_, n), 0n);
         %Equal.sym(Nat, Q.halved(Nat.add(p, 1n+d), n), Q.halved(1n+d, Q.halved(p, n)), Dg.halved.add(p, 1n+d, n)) : Dg.Eq(_, 0n);
         %Equal.sym(Nat, Q.halved(p, n), 1n, top) : Dg.Eq(Q.halved(1n+d, _), 0n);
         Dg.halved.zero(d))
      K.ff(Li.Le(q, p), (%z : Li.Le(1n, _); h))

def top.mul.ge(+a: Nat, +b: Nat, +p: Nat, +ha: Dg.Top(Nms.n23(), a), +hb: Dg.Top(Nms.n23(), b), +hp: Dg.Top(p, Nat.mul(a, b))) -> Li.Le(Nms.n46(), p):
  top.le.if(Nat.is_lt(p, Nms.n46()), p, Nat.mul(a, b), Nms.n46(), hp,
    (%ha : Li.Le(Nat.mul(_, 1n), Q.halved(Nms.n46(), Nat.mul(a, b))); %hb : Li.Le(Nat.mul(Q.halved(Nms.n23(), a), _), Q.halved(Nms.n46(), Nat.mul(a, b))); halved.mul(Nms.n23(), Nms.n23(), a, b)), {==})

def u32.mask8(+n: Nat) -> {U32.and(Gr.U(n), 255) == Gr.U(Cm.Rem(8n, n)) : U32}:
  %Cm.split(8n, n) : {U32.and(Gr.U(_), 255) == Gr.U(Cm.Rem(8n, n)) : U32}
  Equal.cong(Word(Nms.n32()), U32, w => U32{w}, Word.and(Nms.n32(), N.from(Nms.n32(), Nat.add(Q.times2(8n, Q.halved(8n, n)), Cm.Rem(8n, n))), W.cat(8n, Nms.n24(), W.ones(8n), Word.zero(Nms.n24()))), N.from(Nms.n32(), Cm.Rem(8n, n)),
    Vi.mask(8n, Nms.n24(), Q.halved(8n, n), Cm.Rem(8n, n), Cm.rem.fits(8n, n)))

def u32.mul(+x: Nat, +y: Nat, +hx: Nu.Fits(x)) -> {U32.mul(Gr.U(x), Gr.U(y)) == Gr.U(Nat.mul(x, y)) : U32}:
  Equal.cong(Word(Nms.n32()), U32, w => U32{w}, Word.mul(Nms.n32(), N.from(Nms.n32(), x), N.from(Nms.n32(), y)), N.from(Nms.n32(), Nat.mul(x, y)), Su.mul(Nms.n32(), x, y, hx))

# Correctness of Digits.mul on 24-bit inputs
# ------------------------------------------

def mul.m.eq(+a: Nat, +b: Nat, +fa: Ne.Fits(Nms.n24(), a), +fb: Ne.Fits(Nms.n24(), b)) ->
  {Mul.m(Gr.U(a), Gr.U(b)) == Gr.U(Dg.Lose(Nms.n16(), Nat.mul(a, b))) : U32}:
  +fa32 = N.fits.more(Nms.n24(), 8n, a, fa)
  +fb32 = N.fits.more(Nms.n24(), 8n, b, fb)
  +b_hi = Q.halved(8n, b)
  +fb_hi = Dg.halved.fits(8n, Nms.n16(), b, fb)
  +b0 = Cm.Rem(8n, b)
  +fb0 = Cm.rem.fits(8n, b)
  +b1 = Cm.Rem(8n, b_hi)
  +fb1 = Cm.rem.fits(8n, b_hi)
  +b2 = Q.halved(8n, b_hi)
  +b01 = Nat.add(Q.times2(8n, b1), b0)
  +fb01 = Cl.fits.join(8n, 8n, b1, b0, fb0, fb1)
  +eb : Dg.Eq(Nat.add(Q.times2(8n, b_hi), b0), Nat.add(Q.times2(Nms.n16(), b2), b01)) =
    (%Cm.split(8n, b_hi) : Dg.Eq(Nat.add(Q.times2(8n, _), b0), Nat.add(Q.times2(Nms.n16(), b2), b01));
     %Equal.sym(Nat, Q.times2(8n, Nat.add(Q.times2(8n, b2), b1)), Nat.add(Q.times2(8n, Q.times2(8n, b2)), Q.times2(8n, b1)), Cl.times2.sum(8n, Q.times2(8n, b2), b1)) : Dg.Eq(Nat.add(_, b0), Nat.add(Q.times2(Nms.n16(), b2), b01));
     %Dg.times2.add(8n, 8n, b2) : Dg.Eq(Nat.add(Nat.add(_, Q.times2(8n, b1)), b0), Nat.add(Q.times2(Nms.n16(), b2), b01));
     K.add.assoc(Q.times2(Nms.n16(), b2), Q.times2(8n, b1), b0))
  +b_eq = Equal.trans(Nat, Nat.add(Q.times2(Nms.n16(), b2), b01), Nat.add(Q.times2(8n, b_hi), b0), b, Equal.sym(Nat, Nat.add(Q.times2(8n, b_hi), b0), Nat.add(Q.times2(Nms.n16(), b2), b01), eb), Cm.split(8n, b))
  +u = Nat.mul(a, b0)
  +fu = Su.fits.mul(Nms.n24(), 8n, a, b0, fa, fb0)
  +u_hi = Q.halved(8n, u)
  +u_lo = Cm.Rem(8n, u)
  +fu_lo = Cm.rem.fits(8n, u)
  +hu : {Mul.u(Gr.U(a), Gr.U(b)) == Gr.U(u) : U32} =
    (%Equal.sym(U32, U32.and(Gr.U(b), 255), Gr.U(b0), u32.mask8(b)) : {U32.mul(Gr.U(a), _) == Gr.U(u) : U32}; u32.mul(a, b0, fa32))
  +w = Nat.add(u_hi, Nat.mul(a, b1))
  +ab01 : Dg.Eq(Nat.add(Q.times2(8n, w), u_lo), Nat.mul(a, b01)) =
    (%Equal.sym(Nat, Nat.mul(a, b01), Nat.add(Nat.mul(a, Q.times2(8n, b1)), u), mul.add.r(a, Q.times2(8n, b1), b0)) : Dg.Eq(Nat.add(Q.times2(8n, w), u_lo), _);
     %Equal.sym(Nat, Nat.mul(a, Q.times2(8n, b1)), Q.times2(8n, Nat.mul(a, b1)), Cm.mul.times2.r(8n, a, b1)) : Dg.Eq(Nat.add(Q.times2(8n, w), u_lo), Nat.add(_, u));
     %Equal.sym(Nat, Q.times2(8n, w), Nat.add(Q.times2(8n, u_hi), Q.times2(8n, Nat.mul(a, b1))), Cl.times2.sum(8n, u_hi, Nat.mul(a, b1))) : Dg.Eq(Nat.add(_, u_lo), Nat.add(Q.times2(8n, Nat.mul(a, b1)), u));
     %Cm.split(8n, u) : Dg.Eq(Nat.add(Nat.add(Q.times2(8n, u_hi), Q.times2(8n, Nat.mul(a, b1))), u_lo), Nat.add(Q.times2(8n, Nat.mul(a, b1)), _));
     Li.eq([Q.times2(8n, u_hi), Q.times2(8n, Nat.mul(a, b1)), u_lo], [], Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.v{2n}}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{2n}}}, Unit{}, {==}, {==}))
  +fw : Nu.Fits(w) = (%Cl.upper(8n, w, u_lo, fu_lo) : Ne.Fits(Nms.n32(), _); %Equal.sym(Nat, Nat.add(Q.times2(8n, w), u_lo), Nat.mul(a, b01), ab01) : Ne.Fits(Nms.n32(), Q.halved(8n, _)); Dg.halved.fits(8n, Nms.n32(), Nat.mul(a, b01), Su.fits.mul(Nms.n24(), Nms.n16(), a, b01, fa, fb01)))
  +hw : {Mul.w(Gr.U(a), Gr.U(b)) == Gr.U(w) : U32} =
    (%Equal.sym(U32, Mul.u(Gr.U(a), Gr.U(b)), Gr.U(u), hu) : {U32.add(O.Right(_, 8n), U32.mul(Gr.U(a), U32.and(O.Right(Gr.U(b), 8n), 255))) == Gr.U(w) : U32};
     %Equal.sym(U32, O.Right(Gr.U(u), 8n), Gr.U(u_hi), Nu.right(8n, u, fu)) : {U32.add(_, U32.mul(Gr.U(a), U32.and(O.Right(Gr.U(b), 8n), 255))) == Gr.U(w) : U32};
     %Equal.sym(U32, O.Right(Gr.U(b), 8n), Gr.U(b_hi), Nu.right(8n, b, fb32)) : {U32.add(Gr.U(u_hi), U32.mul(Gr.U(a), U32.and(_, 255))) == Gr.U(w) : U32};
     %Equal.sym(U32, U32.and(Gr.U(b_hi), 255), Gr.U(b1), u32.mask8(b_hi)) : {U32.add(Gr.U(u_hi), U32.mul(Gr.U(a), _)) == Gr.U(w) : U32};
     %Equal.sym(U32, U32.mul(Gr.U(a), Gr.U(b1)), Gr.U(Nat.mul(a, b1)), u32.mul(a, b1, fa32)) : {U32.add(Gr.U(u_hi), _) == Gr.U(w) : U32};
     Equal.sym(U32, Gr.U(w), U32.add(Gr.U(u_hi), Gr.U(Nat.mul(a, b1))), Gr.nat(u_hi, Nat.mul(a, b1))))
  +w_hi = Q.halved(8n, w)
  +w_lo = Cm.Rem(8n, w)
  +fw_lo = Cm.rem.fits(8n, w)
  +hi = Nat.add(w_hi, Nat.mul(a, b2))
  +rem16 = Nat.add(Q.times2(8n, w_lo), u_lo)
  +frem16 = Cl.fits.join(8n, 8n, w_lo, u_lo, fu_lo, fw_lo)
  +ab_eq : Dg.Eq(Nat.add(Q.times2(Nms.n16(), hi), rem16), Nat.mul(a, b)) =
    (%b_eq : Dg.Eq(Nat.add(Q.times2(Nms.n16(), hi), rem16), Nat.mul(a, _));
     %Equal.sym(Nat, Nat.mul(a, Nat.add(Q.times2(Nms.n16(), b2), b01)), Nat.add(Nat.mul(a, Q.times2(Nms.n16(), b2)), Nat.mul(a, b01)), mul.add.r(a, Q.times2(Nms.n16(), b2), b01)) : Dg.Eq(Nat.add(Q.times2(Nms.n16(), hi), rem16), _);
     %Equal.sym(Nat, Nat.mul(a, Q.times2(Nms.n16(), b2)), Q.times2(Nms.n16(), Nat.mul(a, b2)), Cm.mul.times2.r(Nms.n16(), a, b2)) : Dg.Eq(Nat.add(Q.times2(Nms.n16(), hi), rem16), Nat.add(_, Nat.mul(a, b01)));
     %ab01 : Dg.Eq(Nat.add(Q.times2(Nms.n16(), hi), rem16), Nat.add(Q.times2(Nms.n16(), Nat.mul(a, b2)), _));
     %Cm.split(8n, w) : Dg.Eq(Nat.add(Q.times2(Nms.n16(), hi), rem16), Nat.add(Q.times2(Nms.n16(), Nat.mul(a, b2)), Nat.add(Q.times2(8n, _), u_lo)));
     %Equal.sym(Nat, Q.times2(8n, Nat.add(Q.times2(8n, w_hi), w_lo)), Nat.add(Q.times2(8n, Q.times2(8n, w_hi)), Q.times2(8n, w_lo)), Cl.times2.sum(8n, Q.times2(8n, w_hi), w_lo)) :
       Dg.Eq(Nat.add(Q.times2(Nms.n16(), hi), rem16), Nat.add(Q.times2(Nms.n16(), Nat.mul(a, b2)), Nat.add(_, u_lo)));
     %Dg.times2.add(8n, 8n, w_hi) : Dg.Eq(Nat.add(Q.times2(Nms.n16(), hi), rem16), Nat.add(Q.times2(Nms.n16(), Nat.mul(a, b2)), Nat.add(Nat.add(_, Q.times2(8n, w_lo)), u_lo)));
     %Equal.sym(Nat, Q.times2(Nms.n16(), hi), Nat.add(Q.times2(Nms.n16(), w_hi), Q.times2(Nms.n16(), Nat.mul(a, b2))), Cl.times2.sum(Nms.n16(), w_hi, Nat.mul(a, b2))) :
       Dg.Eq(Nat.add(_, rem16), Nat.add(Q.times2(Nms.n16(), Nat.mul(a, b2)), Nat.add(Nat.add(Q.times2(Nms.n16(), w_hi), Q.times2(8n, w_lo)), u_lo)));
     Li.eq([Q.times2(Nms.n16(), w_hi), Q.times2(Nms.n16(), Nat.mul(a, b2)), Q.times2(8n, w_lo), u_lo], [], Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.a{Li.E.v{2n}, Li.E.v{3n}}}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.v{3n}}}, Unit{}, {==}, {==}))
  +h_hi_nat : Dg.Eq(Q.halved(Nms.n16(), Nat.mul(a, b)), hi) = (%ab_eq : Dg.Eq(Q.halved(Nms.n16(), _), hi); Cl.upper(Nms.n16(), hi, rem16, frem16))
  +h_hi : {U32.add(O.Right(Mul.w(Gr.U(a), Gr.U(b)), 8n), U32.mul(Gr.U(a), O.Right(Gr.U(b), Nms.n16()))) == Gr.U(hi) : U32} =
    (%Equal.sym(U32, Mul.w(Gr.U(a), Gr.U(b)), Gr.U(w), hw) : {U32.add(O.Right(_, 8n), U32.mul(Gr.U(a), O.Right(Gr.U(b), Nms.n16()))) == Gr.U(hi) : U32};
     %Equal.sym(U32, O.Right(Gr.U(w), 8n), Gr.U(w_hi), Nu.right(8n, w, fw)) : {U32.add(_, U32.mul(Gr.U(a), O.Right(Gr.U(b), Nms.n16()))) == Gr.U(hi) : U32};
     %Equal.sym(U32, O.Right(Gr.U(b), Nms.n16()), Gr.U(Q.halved(Nms.n16(), b)), Nu.right(Nms.n16(), b, fb32)) : {U32.add(Gr.U(w_hi), U32.mul(Gr.U(a), _)) == Gr.U(hi) : U32};
     %Equal.sym(Nat, Q.halved(Nms.n16(), b), b2, Dg.halved.add(8n, 8n, b)) : {U32.add(Gr.U(w_hi), U32.mul(Gr.U(a), Gr.U(_))) == Gr.U(hi) : U32};
     %Equal.sym(U32, U32.mul(Gr.U(a), Gr.U(b2)), Gr.U(Nat.mul(a, b2)), u32.mul(a, b2, fa32)) : {U32.add(Gr.U(w_hi), _) == Gr.U(hi) : U32};
     Equal.sym(U32, Gr.U(hi), U32.add(Gr.U(w_hi), Gr.U(Nat.mul(a, b2))), Gr.nat(w_hi, Nat.mul(a, b2))))
  +h_rem_eq : {Nat.is_eq(rem16, 0n) == Bool.and(Nat.is_eq(u_lo, 0n), Nat.is_eq(w_lo, 0n)) : Bool} =
    (%Equal.sym(Bool, Nat.is_eq(rem16, 0n), Bool.and(Nat.is_eq(Q.times2(8n, w_lo), 0n), Nat.is_eq(u_lo, 0n)), Cm.eq.add.zero(Q.times2(8n, w_lo), u_lo)) : {_ == Bool.and(Nat.is_eq(u_lo, 0n), Nat.is_eq(w_lo, 0n)) : Bool};
     %Equal.sym(Bool, Nat.is_eq(Q.times2(8n, w_lo), 0n), Nat.is_eq(w_lo, 0n), Cm.times2.is.zero(8n, w_lo)) : {Bool.and(_, Nat.is_eq(u_lo, 0n)) == Bool.and(Nat.is_eq(u_lo, 0n), Nat.is_eq(w_lo, 0n)) : Bool};
     Cm.bool.and.comm(Nat.is_eq(w_lo, 0n), Nat.is_eq(u_lo, 0n)))
  +h_lost : {U32.is_ne(U32.and(U32.or(Mul.u(Gr.U(a), Gr.U(b)), Mul.w(Gr.U(a), Gr.U(b))), 255), 0) == Dg.Lost(Nms.n16(), Nat.mul(a, b)) : Bool} =
    (%Equal.sym(U32, Mul.u(Gr.U(a), Gr.U(b)), Gr.U(u), hu) : {U32.is_ne(U32.and(U32.or(_, Mul.w(Gr.U(a), Gr.U(b))), 255), 0) == Dg.Lost(Nms.n16(), Nat.mul(a, b)) : Bool};
     %Equal.sym(U32, Mul.w(Gr.U(a), Gr.U(b)), Gr.U(w), hw) : {U32.is_ne(U32.and(U32.or(Gr.U(u), _), 255), 0) == Dg.Lost(Nms.n16(), Nat.mul(a, b)) : Bool};
     %Equal.sym(U32, U32.and(U32.or(Gr.U(u), Gr.U(w)), 255), U32.or(U32.and(Gr.U(u), 255), U32.and(Gr.U(w), 255)), u32.and.or(Gr.U(u), Gr.U(w), 255)) : {U32.is_ne(_, 0) == Dg.Lost(Nms.n16(), Nat.mul(a, b)) : Bool};
     %Equal.sym(U32, U32.and(Gr.U(u), 255), Gr.U(u_lo), u32.mask8(u)) : {U32.is_ne(U32.or(_, U32.and(Gr.U(w), 255)), 0) == Dg.Lost(Nms.n16(), Nat.mul(a, b)) : Bool};
     %Equal.sym(U32, U32.and(Gr.U(w), 255), Gr.U(w_lo), u32.mask8(w)) : {U32.is_ne(U32.or(Gr.U(u_lo), _), 0) == Dg.Lost(Nms.n16(), Nat.mul(a, b)) : Bool};
     %Equal.sym(Bool, U32.is_eq(U32.or(Gr.U(u_lo), Gr.U(w_lo)), 0), Bool.and(Nat.is_eq(u_lo, 0n), Nat.is_eq(w_lo, 0n)), u32.or.zero(u_lo, w_lo, N.fits.more(8n, Nms.n24(), u_lo, fu_lo), N.fits.more(8n, Nms.n24(), w_lo, fw_lo))) :
       {Bool.not(_) == Dg.Lost(Nms.n16(), Nat.mul(a, b)) : Bool};
     %h_rem_eq : {Bool.not(_) == Dg.Lost(Nms.n16(), Nat.mul(a, b)) : Bool};
     Equal.sym(Bool, Dg.Lost(Nms.n16(), Nat.mul(a, b)), Bool.not(Nat.is_eq(rem16, 0n)), Cm.lost.rem(Nms.n16(), Nat.mul(a, b), hi, rem16, frem16, ab_eq)))
  %Equal.sym(U32, U32.add(O.Right(Mul.w(Gr.U(a), Gr.U(b)), 8n), U32.mul(Gr.U(a), O.Right(Gr.U(b), Nms.n16()))), Gr.U(hi), h_hi) :
    {U32.or(_, Me.Bit(U32.is_ne(U32.and(U32.or(Mul.u(Gr.U(a), Gr.U(b)), Mul.w(Gr.U(a), Gr.U(b))), 255), 0))) == Gr.U(Dg.Lose(Nms.n16(), Nat.mul(a, b))) : U32}
  %Equal.sym(Bool, U32.is_ne(U32.and(U32.or(Mul.u(Gr.U(a), Gr.U(b)), Mul.w(Gr.U(a), Gr.U(b))), 255), 0), Dg.Lost(Nms.n16(), Nat.mul(a, b)), h_lost) :
    {U32.or(Gr.U(hi), Me.Bit(_)) == Gr.U(Dg.Lose(Nms.n16(), Nat.mul(a, b))) : U32}
  %h_hi_nat : {U32.or(Gr.U(_), Me.Bit(Dg.Lost(Nms.n16(), Nat.mul(a, b)))) == Gr.U(Dg.Lose(Nms.n16(), Nat.mul(a, b))) : U32}
  %Equal.sym(Nat, Dg.Lose(Nms.n16(), Nat.mul(a, b)), Dg.Jam(Dg.Lost(Nms.n16(), Nat.mul(a, b)), Q.halved(Nms.n16(), Nat.mul(a, b))), Dg.lose.is(15n, Nat.mul(a, b))) :
    {U32.or(Gr.U(Q.halved(Nms.n16(), Nat.mul(a, b))), Me.Bit(Dg.Lost(Nms.n16(), Nat.mul(a, b)))) == Gr.U(_) : U32}
  Ro.or.bit(Dg.Lost(Nms.n16(), Nat.mul(a, b)), Q.halved(Nms.n16(), Nat.mul(a, b)))

# Product of two numbers
# ----------------------

def digits.eq(+k: Nat, +g: Nat, +dxy: Nat, +j: Nat, +r: Nat, +jr: Dg.Eq(Nat.add(Nms.n25(), r), j), +pk: Dg.Eq(Nat.add(Nms.n16(), j), Nat.add(k, dxy))) ->
  Dg.Eq(Mt.Digits(k, g), Mt.Digits(j, Dg.Lose(Nms.n16(), Q.times2(dxy, g)))):
  +m = Dg.Lose(Nms.n16(), Q.times2(dxy, g))
  %jr : Dg.Eq(Dg.Lose(k, Q.times2(Nms.n25(), g)), Dg.Lose(_, Q.times2(Nms.n25(), m)))
  %Equal.sym(Nat, Dg.Lose(Nat.add(Nms.n25(), r), Q.times2(Nms.n25(), m)), Dg.Lose(r, m), Dg.lose.scale(r, Nms.n25(), m)) : Dg.Eq(Dg.Lose(k, Q.times2(Nms.n25(), g)), _)
  %Dg.lose.add(Nms.n16(), r, Q.times2(dxy, g)) : Dg.Eq(Dg.Lose(k, Q.times2(Nms.n25(), g)), _)
  Dg.lose.move(k, Nms.n25(), Nat.add(Nms.n16(), r), dxy, g, Li.eq([k, dxy, r, j], [Li.Two{Li.E.v{3n}, Li.E.a{Li.E.k{Nms.n25()}, Li.E.v{2n}}}, Li.Two{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.a{Li.E.k{Nms.n16()}, Li.E.v{3n}}}], Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.a{Li.E.a{Li.E.k{Nms.n16()}, Li.E.v{2n}}, Li.E.k{Nms.n25()}}, (Li.flip(Li.E.a{Li.E.k{Nms.n25()}, Li.E.v{2n}}, Li.E.v{3n}, [k, dxy, r, j], jr), (Li.flip(Li.E.a{Li.E.k{Nms.n16()}, Li.E.v{3n}}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, [k, dxy, r, j], pk), Unit{})), {==}, {==}))

def num.at(+x: U32, +y: U32, +sx: Bool, +ex: Nat, +gx: Nat, +sy: Bool, +ey: Nat, +gy: Nat,
  +mex: Li.Le(ex, Nms.n253()), +mey: Li.Le(ey, Nms.n253()), +fgx: Ne.Fits(Nms.n24(), gx), +fgy: Ne.Fits(Nms.n24(), gy),
  +digx: K.P2({Vi.DigV(Vi.Abs(x)) == Gr.U(gx) : U32}, {Vi.DigE(Vi.Abs(x)) == Gr.U(1n+ex) : U32}),
  +digy: K.P2({Vi.DigV(Vi.Abs(y)) == Gr.U(gy) : U32}, {Vi.DigE(Vi.Abs(y)) == Gr.U(1n+ey) : U32}),
  +hs: {Cm.Sign.xor(x, y) == Ro.Sign(Bool.xor(sx, sy)) : U32},
  +kx: Nat, +tkx: Dg.Top(kx, gx), +lkx: Li.Le(1n+kx, Nms.n24()),
  +ky: Nat, +tky: Dg.Top(ky, gy), +lky: Li.Le(1n+ky, Nms.n24()),
  +k: Nat, +tk: Dg.Top(k, Nat.mul(gx, gy)), +lk: Li.Le(1n+k, Nms.n48()),
  +c0: Nat, +hc0: {c0 == U32.to_nat(65238) : Nat}) ->
  {Mul.num(x, y) == Mt.Out(Nms.n48(), Mt.Num(Nms.n47(), Bool.xor(sx, sy), Nat.mul(gx, gy), U32.sub(U32.add(Vi.Low(ex), Vi.Low(ey)), 65536))) : U32}:
  (+hvx, +hex) = digx
  (+hvy, +hey) = digy
  +s = Bool.xor(sx, sy)
  +g = Nat.mul(gx, gy)
  +fg = Su.fits.mul(Nms.n24(), Nms.n24(), gx, gy, fgx, fgy)
  +dx = Nat.sub(Nms.n23(), kx)
  +dy = Nat.sub(Nms.n23(), ky)
  +kdx = Rd.sum.is(kx, dx, Nms.n23(), K.le.sub(kx, Nms.n23(), lkx))
  +kdy = Rd.sum.is(ky, dy, Nms.n23(), K.le.sub(ky, Nms.n23(), lky))
  +a = Q.times2(dx, gx)
  +b = Q.times2(dy, gy)
  +ta : Dg.Top(Nms.n23(), a) = (%kdx : Dg.Top(_, a); %K.add.comm(kx, dx) : Dg.Top(_, a); Dg.top.times2(kx, dx, gx, tkx))
  +tb : Dg.Top(Nms.n23(), b) = (%kdy : Dg.Top(_, b); %K.add.comm(ky, dy) : Dg.Top(_, b); Dg.top.times2(ky, dy, gy, tky))
  +fa = Dg.fits.of(Nms.n23(), a, ta)
  +fb = Dg.fits.of(Nms.n23(), b, tb)
  +dxy = Nat.add(dx, dy)
  +ab_eq = Cm.mul.times2.both(dx, dy, gx, gy)
  +p = Nat.add(k, dxy)
  +tp : Dg.Top(p, Nat.mul(a, b)) = (%Equal.sym(Nat, Nat.mul(a, b), Q.times2(dxy, g), ab_eq) : Dg.Top(p, _); Dg.top.times2(k, dxy, g, tk))
  +p_ge = top.mul.ge(a, b, p, ta, tb, tp)
  +p_le = Cm.top.le.of(Nms.n48(), Nat.mul(a, b), p, tp, Cm.some.nz(Nms.n48(), Nat.mul(a, b), Su.fits.mul(Nms.n24(), Nms.n24(), a, b, fa, fb), Cm.mul.nonzero(a, b, Vi.some.of(a, ta), Vi.some.of(b, tb))))
  +j = Nat.sub(p, Nms.n16())
  +j1 = Nat.sub(p, Nms.n17())
  +r = Nat.sub(j, Nms.n25())
  +pj = K.le.sub(Nms.n16(), p, Li.le([p], [Li.Two{Li.E.k{Nms.n46()}, Li.E.v{0n}}], Li.E.k{Nms.n16()}, Li.E.v{0n}, (p_ge, Unit{}), {==}))
  +pj1 = K.le.sub(Nms.n17(), p, Li.le([p], [Li.Two{Li.E.k{Nms.n46()}, Li.E.v{0n}}], Li.E.k{Nms.n17()}, Li.E.v{0n}, (p_ge, Unit{}), {==}))
  +jr = K.le.sub(Nms.n25(), j, Li.le([j, p], [Li.Two{Li.E.k{Nms.n46()}, Li.E.v{1n}}, Li.Two{Li.E.v{1n}, Li.E.a{Li.E.k{Nms.n16()}, Li.E.v{0n}}}], Li.E.k{Nms.n25()}, Li.E.v{0n}, (p_ge, (Li.eq.le(Li.Ev(Li.E.v{1n}, [j, p]), Li.Ev(Li.E.a{Li.E.k{Nms.n16()}, Li.E.v{0n}}, [j, p]), Li.flip(Li.E.a{Li.E.k{Nms.n16()}, Li.E.v{0n}}, Li.E.v{1n}, [j, p], pj)), Unit{})), {==}))
  +m = Dg.Lose(Nms.n16(), Nat.mul(a, b))
  +hm : Dg.Top(j, m) =
    (%Li.eq([j1, j, p], [Li.Two{Li.E.v{2n}, Li.E.a{Li.E.k{Nms.n16()}, Li.E.v{1n}}}, Li.Two{Li.E.a{Li.E.k{Nms.n17()}, Li.E.v{0n}}, Li.E.v{2n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (Li.flip(Li.E.a{Li.E.k{Nms.n16()}, Li.E.v{1n}}, Li.E.v{2n}, [j1, j, p], pj), (pj1, Unit{})), {==}, {==}) : Dg.Top(_, m);
     Dg.top.lose(j1, Nms.n16(), Nat.mul(a, b), (%Equal.sym(Nat, 1n+Nat.add(j1, Nms.n16()), p, Li.eq([j1, p], [Li.Two{Li.E.a{Li.E.k{Nms.n17()}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.k{Nms.n16()}}}, Li.E.v{1n}, (pj1, Unit{}), {==}, {==})) : Dg.Top(_, Nat.mul(a, b)); tp)))
  +lm = Li.le([j, p], [Li.Two{Li.E.a{Li.E.k{Nms.n16()}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.k{Nms.n48()}}], Li.E.v{0n}, Li.E.k{Nms.n31()}, (Li.eq.le(Li.Ev(Li.E.a{Li.E.k{Nms.n16()}, Li.E.v{0n}}, [j, p]), Li.Ev(Li.E.v{1n}, [j, p]), pj), (p_le, Unit{})), {==})
  +q = U32.sub(U32.add(Vi.Low(ex), Vi.Low(ey)), 65536)
  +fe = Mul.e(U32.sub(Gr.U(1n+ex), Gr.U(dx)), U32.sub(Gr.U(1n+ey), Gr.U(dy)))
  +exeyk = Nat.add(Nat.add(ex, ey), k)
  +x_exp = Nat.add(c0, exeyk)
  +fx = Su.fits.sum(c0, exeyk, Nms.n30(), Cm.k.fits30(65238, c0, hc0, {==}), N.fits.le(Nms.n30(), exeyk, Nms.n553(), Li.le([ex, ey, k], [Li.Two{Li.E.v{0n}, Li.E.k{Nms.n253()}}, Li.Two{Li.E.v{1n}, Li.E.k{Nms.n253()}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{2n}}, Li.E.k{Nms.n48()}}], Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.v{2n}}, Li.E.k{Nms.n553()}, (mex, (mey, (lk, Unit{}))), {==}), N.fits.more(10n, Nms.n20(), Nms.n553(), {==})))
  +c0sum : {U32.add(65238, Gr.U(exeyk)) == Gr.U(x_exp) : U32} =
    (%Equal.sym(U32, 65238, Gr.U(c0), Cm.k.eq(65238, c0, hc0)) : {U32.add(_, Gr.U(exeyk)) == Gr.U(x_exp) : U32};
     Equal.sym(U32, Gr.U(x_exp), U32.add(Gr.U(c0), Gr.U(exeyk)), Gr.nat(c0, exeyk)))
  +eq_q = Equal.trans(U32, U32.add(q, Gr.U(k)), U32.add(65238, Gr.U(exeyk)), Gr.U(x_exp),
    Gr.eq([ex, ey, k], [], Gr.G.a{Gr.G.s{Gr.G.a{Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.k{65387}}, Gr.G.a{Gr.G.n{Li.E.v{1n}}, Gr.G.k{65387}}}, Gr.G.k{65536}}, Gr.G.n{Li.E.v{2n}}}, Gr.G.a{Gr.G.k{65238}, Gr.G.n{Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.v{2n}}}}, {==}), c0sum)
  +eq_fe = Equal.trans(U32, U32.add(U32.add(fe, 65378), Gr.U(j)), U32.add(65238, Gr.U(exeyk)), Gr.U(x_exp),
    Equal.trans(U32, U32.add(U32.add(fe, 65378), Gr.U(j)),
      U32.add(U32.sub(U32.add(65238, U32.add(Gr.U(ex), Gr.U(ey))), U32.add(Gr.U(dx), Gr.U(dy))), Gr.U(Nat.add(Nms.n16(), j))),
      U32.add(65238, Gr.U(exeyk)),
      Gr.eq([ex, dx, ey, dy, j], [], Gr.G.a{Gr.G.a{Gr.G.s{Gr.G.a{Gr.G.s{Gr.G.n{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}}, Gr.G.n{Li.E.v{1n}}}, Gr.G.s{Gr.G.n{Li.E.a{Li.E.k{1n}, Li.E.v{2n}}}, Gr.G.n{Li.E.v{3n}}}}, Gr.G.k{126}}, Gr.G.k{65378}}, Gr.G.n{Li.E.v{4n}}}, Gr.G.a{Gr.G.s{Gr.G.a{Gr.G.k{65238}, Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.n{Li.E.v{2n}}}}, Gr.G.a{Gr.G.n{Li.E.v{1n}}, Gr.G.n{Li.E.v{3n}}}}, Gr.G.n{Li.E.a{Li.E.k{Nms.n16()}, Li.E.v{4n}}}}, {==}),
      (%Equal.sym(Nat, Nat.add(Nms.n16(), j), Nat.add(k, Nat.add(dx, dy)), pj) :
        {U32.add(U32.sub(U32.add(65238, U32.add(Gr.U(ex), Gr.U(ey))), U32.add(Gr.U(dx), Gr.U(dy))), Gr.U(_)) == U32.add(65238, Gr.U(exeyk)) : U32};
       Gr.eq([ex, ey, dx, dy, k], [], Gr.G.a{Gr.G.s{Gr.G.a{Gr.G.k{65238}, Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.n{Li.E.v{1n}}}}, Gr.G.a{Gr.G.n{Li.E.v{2n}}, Gr.G.n{Li.E.v{3n}}}}, Gr.G.n{Li.E.a{Li.E.v{4n}, Li.E.a{Li.E.v{2n}, Li.E.v{3n}}}}}, Gr.G.a{Gr.G.k{65238}, Gr.G.n{Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.v{4n}}}}, {==}))),
    c0sum)
  +hd : Dg.Eq(Mt.Digits(k, g), Mt.Digits(j, m)) = (%Equal.sym(Nat, Nat.mul(a, b), Q.times2(dxy, g), ab_eq) : Dg.Eq(Mt.Digits(k, g), Mt.Digits(j, Dg.Lose(Nms.n16(), _))); digits.eq(k, g, dxy, j, r, jr, pj))
  %Equal.sym(U32, Cm.Sign.xor(x, y), Ro.Sign(s), hs) : {Ro.Round(_, Mul.e(Cm.AllE(Vi.Abs(x)), Cm.AllE(Vi.Abs(y))), Mul.m(Cm.AllV(Vi.Abs(x)), Cm.AllV(Vi.Abs(y)))) == Mt.Out(Nms.n48(), Mt.Num(Nms.n47(), s, g, q)) : U32}
  %Equal.sym(U32, Cm.AllV(Vi.Abs(x)), Gr.U(a), Cm.allv.eq(Vi.Abs(x), gx, kx, dx, hvx, tkx, kdx)) : {Ro.Round(Ro.Sign(s), Mul.e(Cm.AllE(Vi.Abs(x)), Cm.AllE(Vi.Abs(y))), Mul.m(_, Cm.AllV(Vi.Abs(y)))) == Mt.Out(Nms.n48(), Mt.Num(Nms.n47(), s, g, q)) : U32}
  %Equal.sym(U32, Cm.AllV(Vi.Abs(y)), Gr.U(b), Cm.allv.eq(Vi.Abs(y), gy, ky, dy, hvy, tky, kdy)) : {Ro.Round(Ro.Sign(s), Mul.e(Cm.AllE(Vi.Abs(x)), Cm.AllE(Vi.Abs(y))), Mul.m(Gr.U(a), _)) == Mt.Out(Nms.n48(), Mt.Num(Nms.n47(), s, g, q)) : U32}
  %Equal.sym(U32, Cm.AllE(Vi.Abs(x)), U32.sub(Gr.U(1n+ex), Gr.U(dx)), Cm.alle.eq(Vi.Abs(x), gx, ex, kx, dx, hvx, hex, tkx, kdx)) : {Ro.Round(Ro.Sign(s), Mul.e(_, Cm.AllE(Vi.Abs(y))), Mul.m(Gr.U(a), Gr.U(b))) == Mt.Out(Nms.n48(), Mt.Num(Nms.n47(), s, g, q)) : U32}
  %Equal.sym(U32, Cm.AllE(Vi.Abs(y)), U32.sub(Gr.U(1n+ey), Gr.U(dy)), Cm.alle.eq(Vi.Abs(y), gy, ey, ky, dy, hvy, hey, tky, kdy)) : {Ro.Round(Ro.Sign(s), Mul.e(U32.sub(Gr.U(1n+ex), Gr.U(dx)), _), Mul.m(Gr.U(a), Gr.U(b))) == Mt.Out(Nms.n48(), Mt.Num(Nms.n47(), s, g, q)) : U32}
  %Equal.sym(U32, Mul.m(Gr.U(a), Gr.U(b)), Gr.U(m), mul.m.eq(a, b, fa, fb)) : {Ro.Round(Ro.Sign(s), fe, _) == Mt.Out(Nms.n48(), Mt.Num(Nms.n47(), s, g, q)) : U32}
  Mt.meet(Nms.n47(), s, g, q, k, x_exp, m, fe, j, tk, fg, lk, fx, eq_q, hm, lm, eq_fe, hd)

def num.open(+x: U32, +y: U32, +sx: Bool, +ex: Nat, +gx: Nat, +sy: Bool, +ey: Nat, +gy: Nat,
  +mex: Li.Le(ex, Nms.n253()), +mey: Li.Le(ey, Nms.n253()), +fgx: Ne.Fits(Nms.n24(), gx), +fgy: Ne.Fits(Nms.n24(), gy),
  +digx: K.P2({Vi.DigV(Vi.Abs(x)) == Gr.U(gx) : U32}, {Vi.DigE(Vi.Abs(x)) == Gr.U(1n+ex) : U32}),
  +digy: K.P2({Vi.DigV(Vi.Abs(y)) == Gr.U(gy) : U32}, {Vi.DigE(Vi.Abs(y)) == Gr.U(1n+ey) : U32}),
  +hs: {Cm.Sign.xor(x, y) == Ro.Sign(Bool.xor(sx, sy)) : U32},
  sx0: Dg.Some(Nms.n24(), gx), sy0: Dg.Some(Nms.n24(), gy), sg0: Dg.Some(Nms.n48(), Nat.mul(gx, gy))) ->
  {Mul.num(x, y) == Mt.Out(Nms.n48(), Mt.Num(Nms.n47(), Bool.xor(sx, sy), Nat.mul(gx, gy), U32.sub(U32.add(Vi.Low(ex), Vi.Low(ey)), 65536))) : U32}:
  (+kx, rx) = sx0
  (+tkx, +lkx) = rx
  (+ky, ry) = sy0
  (+tky, +lky) = ry
  (+k, rg) = sg0
  (+tk, +lk) = rg
  num.at(x, y, sx, ex, gx, sy, ey, gy, mex, mey, fgx, fgy, digx, digy, hs, kx, tkx, lkx, ky, tky, lky, k, tk, lk, U32.to_nat(65238), {==})

def real.mul.eq(+s: Bool, +sx: Bool, +gx: Nat, +qx: U32, +sy: Bool, +gy: Nat, +qy: U32, +fgx: Ne.Fits(Nms.n24(), gx), +fgy: Ne.Fits(Nms.n24(), gy)) ->
  {Fl.Float.Real.mul(Nms.n24(), s, Fl.Float.Real{sx, N.from(Nms.n24(), gx), qx}, Fl.Float.Real{sy, N.from(Nms.n24(), gy), qy}) == Fl.Float.Real{s, N.from(Nms.n48(), Nat.mul(gx, gy)), U32.sub(U32.add(qx, qy), 65536)} : Fl.Float.Real<Nms.n48()>}:
  %Equal.sym(Word(Nms.n48()), Sd.Word.resize(Nms.n24(), Nms.n48(), N.from(Nms.n24(), gx)), N.from(Nms.n48(), gx), Ne.pad(Nms.n24(), Nms.n48(), gx, fgx, {==})) :
    {Fl.Float.Real{s, Word.mul(Nms.n48(), _, Sd.Word.resize(Nms.n24(), Nms.n48(), N.from(Nms.n24(), gy))), U32.sub(U32.add(qx, qy), 65536)} == Fl.Float.Real{s, N.from(Nms.n48(), Nat.mul(gx, gy)), U32.sub(U32.add(qx, qy), 65536)} : Fl.Float.Real<Nms.n48()>}
  %Equal.sym(Word(Nms.n48()), Sd.Word.resize(Nms.n24(), Nms.n48(), N.from(Nms.n24(), gy)), N.from(Nms.n48(), gy), Ne.pad(Nms.n24(), Nms.n48(), gy, fgy, {==})) :
    {Fl.Float.Real{s, Word.mul(Nms.n48(), N.from(Nms.n48(), gx), _), U32.sub(U32.add(qx, qy), 65536)} == Fl.Float.Real{s, N.from(Nms.n48(), Nat.mul(gx, gy)), U32.sub(U32.add(qx, qy), 65536)} : Fl.Float.Real<Nms.n48()>}
  Equal.cong(Word(Nms.n48()), Fl.Float.Real<Nms.n48()>, w => Fl.Float.Real{s, w, U32.sub(U32.add(qx, qy), 65536)},
    Word.mul(Nms.n48(), N.from(Nms.n48(), gx), N.from(Nms.n48(), gy)), N.from(Nms.n48(), Nat.mul(gx, gy)), Su.mul(Nms.n48(), gx, gy, N.fits.more(Nms.n24(), Nms.n24(), gx, fgx)))

# All 16 cases of View x View
# ---------------------------

def mul.class.nan.l(+cx: Bool, b: Fl.Float.Class<Nms.n24()>) -> {Mt.Out(Nms.n48(), Fl.Float.mul.class(Nms.n24(), Fl.Float.Class.nan{cx}, b)) == 2143289344 : U32}:
  match b:
    case Fl.Float.Class.nan{_}: {==}
    case Fl.Float.Class.inf{_}: {==}
    case Fl.Float.Class.zero{_}: {==}
    case Fl.Float.Class.num{_}: {==}

def mul.class.nan.r(a: Fl.Float.Class<Nms.n24()>, +cy: Bool) -> {Mt.Out(Nms.n48(), Fl.Float.mul.class(Nms.n24(), a, Fl.Float.Class.nan{cy})) == 2143289344 : U32}:
  match a:
    case Fl.Float.Class.nan{_}: {==}
    case Fl.Float.Class.inf{_}: {==}
    case Fl.Float.Class.zero{_}: {==}
    case Fl.Float.Class.num{_}: {==}

def pure.const(sx: Bool, sy: Bool, -x: Bool -> U32, -y: Bool -> U32,
  h00: {Mul(x(False{}), y(False{})) == U32{F32.Float32.mul(Me.Word.of(x(False{})), Me.Word.of(y(False{})))} : U32},
  h01: {Mul(x(False{}), y(True{})) == U32{F32.Float32.mul(Me.Word.of(x(False{})), Me.Word.of(y(True{})))} : U32},
  h10: {Mul(x(True{}), y(False{})) == U32{F32.Float32.mul(Me.Word.of(x(True{})), Me.Word.of(y(False{})))} : U32},
  h11: {Mul(x(True{}), y(True{})) == U32{F32.Float32.mul(Me.Word.of(x(True{})), Me.Word.of(y(True{})))} : U32}) ->
  {Mul(x(sx), y(sy)) == U32{F32.Float32.mul(Me.Word.of(x(sx)), Me.Word.of(y(sy)))} : U32}:
  match sx sy:
    case False{} False{}: h00
    case False{} True{}: h01
    case True{} False{}: h10
    case True{} True{}: h11

def pure.view(+x: U32, +y: U32, vx: Vi.View<x>, vy: Vi.View<y>) ->
  {Mul(x, y) == U32{F32.Float32.mul(Me.Word.of(x), Me.Word.of(y))} : U32}:
  match vx vy:
    case Vi.View.nan{+cx, +clx, +gtx} _:
      %Equal.sym(U32, Mul(x, y), 2143289344, Cm.times.at.nan.l(Cm.Sign.xor(x, y), Vi.Abs(x), Vi.Abs(y), Mul.num(x, y), gtx)) : {_ == Mt.Out(Nms.n48(), Fl.Float.mul.class(Nms.n24(), Cl.Class(Me.Word.of(x)), Cl.Class(Me.Word.of(y)))) : U32}
      %Equal.sym(Fl.Float.Class<Nms.n24()>, Cl.Class(Me.Word.of(x)), Fl.Float.Class.nan{cx}, clx) : {2143289344 == Mt.Out(Nms.n48(), Fl.Float.mul.class(Nms.n24(), _, Cl.Class(Me.Word.of(y)))) : U32}
      Equal.sym(U32, Mt.Out(Nms.n48(), Fl.Float.mul.class(Nms.n24(), Fl.Float.Class.nan{cx}, Cl.Class(Me.Word.of(y)))), 2143289344, mul.class.nan.l(cx, Cl.Class(Me.Word.of(y))))
    case _ Vi.View.nan{+cy, +cly, +gty}:
      %Equal.sym(U32, Mul(x, y), 2143289344, Cm.times.at.nan.r(Cm.Sign.xor(x, y), Vi.Abs(x), Vi.Abs(y), Mul.num(x, y), gty)) : {_ == Mt.Out(Nms.n48(), Fl.Float.mul.class(Nms.n24(), Cl.Class(Me.Word.of(x)), Cl.Class(Me.Word.of(y)))) : U32}
      %Equal.sym(Fl.Float.Class<Nms.n24()>, Cl.Class(Me.Word.of(y)), Fl.Float.Class.nan{cy}, cly) : {2143289344 == Mt.Out(Nms.n48(), Fl.Float.mul.class(Nms.n24(), Cl.Class(Me.Word.of(x)), _)) : U32}
      Equal.sym(U32, Mt.Out(Nms.n48(), Fl.Float.mul.class(Nms.n24(), Cl.Class(Me.Word.of(x)), Fl.Float.Class.nan{cy})), 2143289344, mul.class.nan.r(Cl.Class(Me.Word.of(x)), cy))
    case Vi.View.zero{+sx, +hx} Vi.View.zero{+sy, +hy}:
      %Equal.sym(U32, x, Ro.Sign(sx), hx) : {Mul(_, y) == U32{F32.Float32.mul(Me.Word.of(_), Me.Word.of(y))} : U32}
      %Equal.sym(U32, y, Ro.Sign(sy), hy) : {Mul(Ro.Sign(sx), _) == U32{F32.Float32.mul(Me.Word.of(Ro.Sign(sx)), Me.Word.of(_))} : U32}
      pure.const(sx, sy, s => Ro.Sign(s), s => Ro.Sign(s), {==}, {==}, {==}, {==})
    case Vi.View.inf{+sx, +hx} Vi.View.inf{+sy, +hy}:
      %Equal.sym(U32, x, U32{Fi.Inf(sx)}, hx) : {Mul(_, y) == U32{F32.Float32.mul(Me.Word.of(_), Me.Word.of(y))} : U32}
      %Equal.sym(U32, y, U32{Fi.Inf(sy)}, hy) : {Mul(U32{Fi.Inf(sx)}, _) == U32{F32.Float32.mul(Me.Word.of(U32{Fi.Inf(sx)}), Me.Word.of(_))} : U32}
      pure.const(sx, sy, s => U32{Fi.Inf(s)}, s => U32{Fi.Inf(s)}, {==}, {==}, {==}, {==})
    case Vi.View.inf{+sx, +hx} Vi.View.zero{+sy, +hy}:
      %Equal.sym(U32, x, U32{Fi.Inf(sx)}, hx) : {Mul(_, y) == U32{F32.Float32.mul(Me.Word.of(_), Me.Word.of(y))} : U32}
      %Equal.sym(U32, y, Ro.Sign(sy), hy) : {Mul(U32{Fi.Inf(sx)}, _) == U32{F32.Float32.mul(Me.Word.of(U32{Fi.Inf(sx)}), Me.Word.of(_))} : U32}
      pure.const(sx, sy, s => U32{Fi.Inf(s)}, s => Ro.Sign(s), {==}, {==}, {==}, {==})
    case Vi.View.zero{+sx, +hx} Vi.View.inf{+sy, +hy}:
      %Equal.sym(U32, x, Ro.Sign(sx), hx) : {Mul(_, y) == U32{F32.Float32.mul(Me.Word.of(_), Me.Word.of(y))} : U32}
      %Equal.sym(U32, y, U32{Fi.Inf(sy)}, hy) : {Mul(Ro.Sign(sx), _) == U32{F32.Float32.mul(Me.Word.of(Ro.Sign(sx)), Me.Word.of(_))} : U32}
      pure.const(sx, sy, s => Ro.Sign(s), s => U32{Fi.Inf(s)}, {==}, {==}, {==}, {==})
    case Vi.View.zero{+sx, +hx} Vi.View.number{+sy, +ey, +gy, Vi.Number{+szy, +cly, _, _, _, _, _, _, _, +lessy}}:
      %Equal.sym(U32, x, Ro.Sign(sx), hx) : {Mul(_, y) == U32{F32.Float32.mul(Me.Word.of(_), Me.Word.of(y))} : U32}
      +sf = Cm.Sign.xor(Ro.Sign(sx), y)
      %Equal.sym(U32, Vi.Abs(Ro.Sign(sx)), 0, Cm.abs.zero(sx)) : {Cm.Times.at(sf, _, Vi.Abs(y), Mul.num(Ro.Sign(sx), y)) == Mt.Out(Nms.n48(), Fl.Float.mul.class(Nms.n24(), Cl.Class(Me.Word.of(Ro.Sign(sx))), Cl.Class(Me.Word.of(y)))) : U32}
      %Equal.sym(U32, Cm.Times.at(sf, 0, Vi.Abs(y), Mul.num(Ro.Sign(sx), y)), sf, Cm.times.at.zero.num(sf, Vi.Abs(y), Mul.num(Ro.Sign(sx), y), Cm.u32.lt.nlt(Vi.Abs(y), 2139095040, lessy), Cm.u32.cmp.ne.lt(Vi.Abs(y), 2139095040, lessy))) : {_ == Mt.Out(Nms.n48(), Fl.Float.mul.class(Nms.n24(), Cl.Class(Me.Word.of(Ro.Sign(sx))), Cl.Class(Me.Word.of(y)))) : U32}
      %Equal.sym(Fl.Float.Class<Nms.n24()>, Cl.Class(Me.Word.of(Ro.Sign(sx))), Fl.Float.Class.zero{sx}, Cm.zero.class(sx)) : {sf == Mt.Out(Nms.n48(), Fl.Float.mul.class(Nms.n24(), _, Cl.Class(Me.Word.of(y)))) : U32}
      %Equal.sym(Fl.Float.Class<Nms.n24()>, Cl.Class(Me.Word.of(y)), Mt.Num(Nms.n23(), sy, gy, Vi.Low(ey)), cly) : {sf == Mt.Out(Nms.n48(), Fl.Float.mul.class(Nms.n24(), Fl.Float.Class.zero{sx}, _)) : U32}
      Equal.trans(U32, sf, Ro.Sign(Bool.xor(sx, sy)), Mt.Out(Nms.n48(), Fl.Float.Class.zero{Bool.xor(sx, sy)}),
        Cm.sign.eq(Ro.Sign(sx), y, sx, sy, Cm.sig.zero(sx), Cm.num.sig(y, sy, ey, gy, szy)),
        Equal.sym(U32, Mt.Out(Nms.n48(), Fl.Float.Class.zero{Bool.xor(sx, sy)}), Ro.Sign(Bool.xor(sx, sy)), Mt.out.zero(Nms.n48(), Bool.xor(sx, sy))))
    case Vi.View.number{+sx, +ex, +gx, Vi.Number{+szx, +clx, _, _, +allx, +somex, _, _, _, +lessx}} Vi.View.zero{+sy, +hy}:
      %Equal.sym(U32, y, Ro.Sign(sy), hy) : {Mul(x, _) == U32{F32.Float32.mul(Me.Word.of(x), Me.Word.of(_))} : U32}
      +sf = Cm.Sign.xor(x, Ro.Sign(sy))
      %Equal.sym(U32, Vi.Abs(Ro.Sign(sy)), 0, Cm.abs.zero(sy)) : {Cm.Times.at(sf, Vi.Abs(x), _, Mul.num(x, Ro.Sign(sy))) == Mt.Out(Nms.n48(), Fl.Float.mul.class(Nms.n24(), Cl.Class(Me.Word.of(x)), Cl.Class(Me.Word.of(Ro.Sign(sy))))) : U32}
      %Equal.sym(U32, Cm.Times.at(sf, Vi.Abs(x), 0, Mul.num(x, Ro.Sign(sy))), sf, Cm.times.at.num.zero(sf, Vi.Abs(x), Mul.num(x, Ro.Sign(sy)), Cm.u32.lt.nlt(Vi.Abs(x), 2139095040, lessx), Cm.u32.cmp.ne.lt(Vi.Abs(x), 2139095040, lessx), Cm.num.abs.nz(x, sx, ex, gx, szx, allx, somex))) : {_ == Mt.Out(Nms.n48(), Fl.Float.mul.class(Nms.n24(), Cl.Class(Me.Word.of(x)), Cl.Class(Me.Word.of(Ro.Sign(sy))))) : U32}
      %Equal.sym(Fl.Float.Class<Nms.n24()>, Cl.Class(Me.Word.of(x)), Mt.Num(Nms.n23(), sx, gx, Vi.Low(ex)), clx) : {sf == Mt.Out(Nms.n48(), Fl.Float.mul.class(Nms.n24(), _, Cl.Class(Me.Word.of(Ro.Sign(sy))))) : U32}
      %Equal.sym(Fl.Float.Class<Nms.n24()>, Cl.Class(Me.Word.of(Ro.Sign(sy))), Fl.Float.Class.zero{sy}, Cm.zero.class(sy)) : {sf == Mt.Out(Nms.n48(), Fl.Float.mul.class(Nms.n24(), Mt.Num(Nms.n23(), sx, gx, Vi.Low(ex)), _)) : U32}
      Equal.trans(U32, sf, Ro.Sign(Bool.xor(sx, sy)), Mt.Out(Nms.n48(), Fl.Float.Class.zero{Bool.xor(sx, sy)}),
        Cm.sign.eq(x, Ro.Sign(sy), sx, sy, Cm.num.sig(x, sx, ex, gx, szx), Cm.sig.zero(sy)),
        Equal.sym(U32, Mt.Out(Nms.n48(), Fl.Float.Class.zero{Bool.xor(sx, sy)}), Ro.Sign(Bool.xor(sx, sy)), Mt.out.zero(Nms.n48(), Bool.xor(sx, sy))))
    case Vi.View.inf{+sx, +hx} Vi.View.number{+sy, +ey, +gy, Vi.Number{+szy, +cly, _, _, +ally, +somey, _, _, _, +lessy}}:
      %Equal.sym(U32, x, U32{Fi.Inf(sx)}, hx) : {Mul(_, y) == U32{F32.Float32.mul(Me.Word.of(_), Me.Word.of(y))} : U32}
      +sf = Cm.Sign.xor(U32{Fi.Inf(sx)}, y)
      %Equal.sym(U32, Vi.Abs(U32{Fi.Inf(sx)}), 2139095040, Cm.abs.inf(sx)) : {Cm.Times.at(sf, _, Vi.Abs(y), Mul.num(U32{Fi.Inf(sx)}, y)) == Mt.Out(Nms.n48(), Fl.Float.mul.class(Nms.n24(), Cl.Class(Me.Word.of(U32{Fi.Inf(sx)})), Cl.Class(Me.Word.of(y)))) : U32}
      %Equal.sym(U32, Cm.Times.at(sf, 2139095040, Vi.Abs(y), Mul.num(U32{Fi.Inf(sx)}, y)), Ro.Round(sf, 1000, 1), Cm.times.at.inf.num(sf, Vi.Abs(y), Mul.num(U32{Fi.Inf(sx)}, y), Cm.u32.lt.nlt(Vi.Abs(y), 2139095040, lessy), Cm.num.abs.nz(y, sy, ey, gy, szy, ally, somey))) : {_ == Mt.Out(Nms.n48(), Fl.Float.mul.class(Nms.n24(), Cl.Class(Me.Word.of(U32{Fi.Inf(sx)})), Cl.Class(Me.Word.of(y)))) : U32}
      %Equal.sym(Fl.Float.Class<Nms.n24()>, Cl.Class(Me.Word.of(U32{Fi.Inf(sx)})), Fl.Float.Class.inf{sx}, Cm.inf.class(sx)) : {Ro.Round(sf, 1000, 1) == Mt.Out(Nms.n48(), Fl.Float.mul.class(Nms.n24(), _, Cl.Class(Me.Word.of(y)))) : U32}
      %Equal.sym(Fl.Float.Class<Nms.n24()>, Cl.Class(Me.Word.of(y)), Mt.Num(Nms.n23(), sy, gy, Vi.Low(ey)), cly) : {Ro.Round(sf, 1000, 1) == Mt.Out(Nms.n48(), Fl.Float.mul.class(Nms.n24(), Fl.Float.Class.inf{sx}, _)) : U32}
      %Equal.sym(U32, sf, Ro.Sign(Bool.xor(sx, sy)), Cm.sign.eq(U32{Fi.Inf(sx)}, y, sx, sy, Cm.sig.inf(sx), Cm.num.sig(y, sy, ey, gy, szy))) : {Ro.Round(_, 1000, 1) == Mt.Out(Nms.n48(), Fl.Float.Class.inf{Bool.xor(sx, sy)}) : U32}
      Equal.trans(U32, Ro.Round(Ro.Sign(Bool.xor(sx, sy)), 1000, 1), U32.or(2139095040, Ro.Sign(Bool.xor(sx, sy))), Mt.Out(Nms.n48(), Fl.Float.Class.inf{Bool.xor(sx, sy)}),
        Cm.round.inf(Bool.xor(sx, sy)), Equal.sym(U32, Mt.Out(Nms.n48(), Fl.Float.Class.inf{Bool.xor(sx, sy)}), U32.or(2139095040, Ro.Sign(Bool.xor(sx, sy))), Mt.out.inf(Nms.n48(), Bool.xor(sx, sy))))
    case Vi.View.number{+sx, +ex, +gx, Vi.Number{+szx, +clx, _, _, +allx, +somex, _, _, _, +lessx}} Vi.View.inf{+sy, +hy}:
      %Equal.sym(U32, y, U32{Fi.Inf(sy)}, hy) : {Mul(x, _) == U32{F32.Float32.mul(Me.Word.of(x), Me.Word.of(_))} : U32}
      +sf = Cm.Sign.xor(x, U32{Fi.Inf(sy)})
      %Equal.sym(U32, Vi.Abs(U32{Fi.Inf(sy)}), 2139095040, Cm.abs.inf(sy)) : {Cm.Times.at(sf, Vi.Abs(x), _, Mul.num(x, U32{Fi.Inf(sy)})) == Mt.Out(Nms.n48(), Fl.Float.mul.class(Nms.n24(), Cl.Class(Me.Word.of(x)), Cl.Class(Me.Word.of(U32{Fi.Inf(sy)})))) : U32}
      %Equal.sym(U32, Cm.Times.at(sf, Vi.Abs(x), 2139095040, Mul.num(x, U32{Fi.Inf(sy)})), Ro.Round(sf, 1000, 1), Cm.times.at.num.inf(sf, Vi.Abs(x), Mul.num(x, U32{Fi.Inf(sy)}), Cm.u32.lt.nlt(Vi.Abs(x), 2139095040, lessx), Cm.u32.cmp.ne.lt(Vi.Abs(x), 2139095040, lessx), Cm.num.abs.nz(x, sx, ex, gx, szx, allx, somex))) : {_ == Mt.Out(Nms.n48(), Fl.Float.mul.class(Nms.n24(), Cl.Class(Me.Word.of(x)), Cl.Class(Me.Word.of(U32{Fi.Inf(sy)})))) : U32}
      %Equal.sym(Fl.Float.Class<Nms.n24()>, Cl.Class(Me.Word.of(x)), Mt.Num(Nms.n23(), sx, gx, Vi.Low(ex)), clx) : {Ro.Round(sf, 1000, 1) == Mt.Out(Nms.n48(), Fl.Float.mul.class(Nms.n24(), _, Cl.Class(Me.Word.of(U32{Fi.Inf(sy)})))) : U32}
      %Equal.sym(Fl.Float.Class<Nms.n24()>, Cl.Class(Me.Word.of(U32{Fi.Inf(sy)})), Fl.Float.Class.inf{sy}, Cm.inf.class(sy)) : {Ro.Round(sf, 1000, 1) == Mt.Out(Nms.n48(), Fl.Float.mul.class(Nms.n24(), Mt.Num(Nms.n23(), sx, gx, Vi.Low(ex)), _)) : U32}
      %Equal.sym(U32, sf, Ro.Sign(Bool.xor(sx, sy)), Cm.sign.eq(x, U32{Fi.Inf(sy)}, sx, sy, Cm.num.sig(x, sx, ex, gx, szx), Cm.sig.inf(sy))) : {Ro.Round(_, 1000, 1) == Mt.Out(Nms.n48(), Fl.Float.Class.inf{Bool.xor(sx, sy)}) : U32}
      Equal.trans(U32, Ro.Round(Ro.Sign(Bool.xor(sx, sy)), 1000, 1), U32.or(2139095040, Ro.Sign(Bool.xor(sx, sy))), Mt.Out(Nms.n48(), Fl.Float.Class.inf{Bool.xor(sx, sy)}),
        Cm.round.inf(Bool.xor(sx, sy)), Equal.sym(U32, Mt.Out(Nms.n48(), Fl.Float.Class.inf{Bool.xor(sx, sy)}), U32.or(2139095040, Ro.Sign(Bool.xor(sx, sy))), Mt.out.inf(Nms.n48(), Bool.xor(sx, sy))))
    case Vi.View.number{+sx, +ex, +gx, Vi.Number{+szx, +clx, +fgx, +mex, +allx, +somex, _, _, +digx, +lessx}} Vi.View.number{+sy, +ey, +gy, Vi.Number{+szy, +cly, +fgy, +mey, +ally, +somey, _, _, +digy, +lessy}}:
      %Equal.sym(U32, Mul(x, y), Mul.num(x, y), Cm.times.at.num.num(Cm.Sign.xor(x, y), Vi.Abs(x), Vi.Abs(y), Mul.num(x, y),
        Cm.u32.lt.nlt(Vi.Abs(x), 2139095040, lessx), Cm.u32.lt.nlt(Vi.Abs(y), 2139095040, lessy),
        Cm.u32.cmp.ne.lt(Vi.Abs(x), 2139095040, lessx), Cm.u32.cmp.ne.lt(Vi.Abs(y), 2139095040, lessy),
        Cm.num.abs.nz(x, sx, ex, gx, szx, allx, somex), Cm.num.abs.nz(y, sy, ey, gy, szy, ally, somey))) : {_ == Mt.Out(Nms.n48(), Fl.Float.mul.class(Nms.n24(), Cl.Class(Me.Word.of(x)), Cl.Class(Me.Word.of(y)))) : U32}
      %Equal.sym(Fl.Float.Class<Nms.n24()>, Cl.Class(Me.Word.of(x)), Mt.Num(Nms.n23(), sx, gx, Vi.Low(ex)), clx) : {Mul.num(x, y) == Mt.Out(Nms.n48(), Fl.Float.mul.class(Nms.n24(), _, Cl.Class(Me.Word.of(y)))) : U32}
      %Equal.sym(Fl.Float.Class<Nms.n24()>, Cl.Class(Me.Word.of(y)), Mt.Num(Nms.n23(), sy, gy, Vi.Low(ey)), cly) : {Mul.num(x, y) == Mt.Out(Nms.n48(), Fl.Float.mul.class(Nms.n24(), Mt.Num(Nms.n23(), sx, gx, Vi.Low(ex)), _)) : U32}
      %Equal.sym(Fl.Float.Real<Nms.n48()>, Fl.Float.Real.mul(Nms.n24(), Bool.xor(sx, sy), Fl.Float.Real{sx, N.from(Nms.n24(), gx), Vi.Low(ex)}, Fl.Float.Real{sy, N.from(Nms.n24(), gy), Vi.Low(ey)}),
        Fl.Float.Real{Bool.xor(sx, sy), N.from(Nms.n48(), Nat.mul(gx, gy)), U32.sub(U32.add(Vi.Low(ex), Vi.Low(ey)), 65536)},
        real.mul.eq(Bool.xor(sx, sy), sx, gx, Vi.Low(ex), sy, gy, Vi.Low(ey), fgx, fgy)) : {Mul.num(x, y) == Mt.Out(Nms.n48(), Fl.Float.Class.num{_}) : U32}
      num.open(x, y, sx, ex, gx, sy, ey, gy, mex, mey, fgx, fgy, digx, digy,
        Cm.sign.eq(x, y, sx, sy, Cm.num.sig(x, sx, ex, gx, szx), Cm.num.sig(y, sy, ey, gy, szy)),
        Cm.some.nz(Nms.n24(), gx, fgx, somex), Cm.some.nz(Nms.n24(), gy, fgy, somey),
        Cm.some.nz(Nms.n48(), Nat.mul(gx, gy), Su.fits.mul(Nms.n24(), Nms.n24(), gx, gy, fgx, fgy), Cm.mul.nonzero(gx, gy, somex, somey)))

# LAW: mul gives Float32.mul
def mul() -> Lw.Law(F32.Flo.mul{}):
  Fls.turn(F32.Flo.mul{}, +o => +m => +x1 => +x2 => +y1 => +y2 => +u => +w => +fs => +fe => +fm => +hc =>
    run(o, m, x1, x2, y1, y2, x1, u, w, fs, fe, fm, Lw.Bits(F32.Flo.mul{}, x1, y1), hc, pure.view(x1, y1, Vi.view(x1), Vi.view(y1))))
