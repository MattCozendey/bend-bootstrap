import Base
import ../../../../../Shared/shared.bend as Sd
import ../../../../../Shared/num/float.bend as Fl
import ../../../../../Shared/f32.bend as F32
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Shared/proofs/num.bend as N
import ../../../../../Shared/proofs/numop.bend as Q
import ../../../../../Shared/proofs/word.bend as W
import ../../../../../Shared/proofs/half.bend as H
import ../../../../../Shared/proofs/double.bend as D
import ../../../../../Shared/proofs/divide.bend as Dv
import ../../../../../Shared/proofs/sums.bend as Su
import ../../../../../Spirv/shared/memory.bend as Mm
import ../../../Shader/impl.bend as Sh
import ../../../Shader/proofs/meaning.bend as Me
import ../../impl.bend as Ma
import ../run.bend as R
import ../operand.bend as O
import ../words.bend as Wo
import ./linear.bend as Li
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
import ./law.bend as Lw
import ./floats.bend as Fls

# Division of two F32s
# ====================

# Pure machine functions
# ----------------------

def SignOf(x: U32, y: U32) -> U32:
  U32.and(U32.xor(x, y), 2147483648)

def Swap(+y: U32) -> U32:
  Me.Pick(U32.and(1, Me.Bit(U32.is_eq(y, 0))), 2139095040, Me.Pick(U32.and(1, Me.Bit(U32.is_eq(y, 2139095040))), 0, y))

def NormV(+v: U32) -> U32:
  O.Left(Vi.DigV(v), Wo.Bits(U32.sub(24, Le.Len(Vi.DigV(v)))))

def NormE(+v: U32) -> U32:
  U32.sub(Vi.DigE(v), U32.sub(24, Le.Len(Vi.DigV(v))))

def StepQ(+n: Nat, fm: U32, x: U32, y: U32) -> U32:
  U32.add(O.Left(fm, n), U32.div(O.Left(x, n), y))

def StepR(+n: Nat, x: U32, y: U32) -> U32:
  U32.mod(O.Left(x, n), y)

def DivFM(+a: U32, +b: U32) -> U32:
  +fm1 = StepQ(0n, 0, a, b)
  +x1 = StepR(0n, a, b)
  +fm2 = StepQ(8n, fm1, x1, b)
  +x2 = StepR(8n, x1, b)
  +fm3 = StepQ(8n, fm2, x2, b)
  +x3 = StepR(8n, x2, b)
  +fm4 = StepQ(8n, fm3, x3, b)
  +x4 = StepR(8n, x3, b)
  +fm5 = StepQ(2n, fm4, x4, b)
  +x5 = StepR(2n, x4, b)
  U32.or(fm5, Me.Bit(U32.is_ne(x5, 0)))

def DivFE(ea: U32, eb: U32) -> U32:
  U32.add(U32.sub(ea, eb), 132)

def CondNan(+x: U32, +y: U32) -> U32:
  U32.or(Me.Bit(U32.is_lt(2139095040, x)), U32.or(Me.Bit(U32.is_lt(2139095040, y)),
    U32.or(U32.and(Me.Bit(U32.is_eq(x, 2139095040)), Me.Bit(U32.is_eq(y, 0))),
      U32.and(Me.Bit(U32.is_eq(x, 0)), Me.Bit(U32.is_eq(y, 2139095040))))))

def CondInf(+x: U32, +y: U32) -> U32:
  U32.or(Me.Bit(U32.is_eq(x, 2139095040)), Me.Bit(U32.is_eq(y, 2139095040)))

def CondNum(+x: U32, +y: U32) -> U32:
  U32.and(Me.Bit(U32.is_ne(x, 0)), Me.Bit(U32.is_ne(y, 0)))

def Div(+x: U32, +y: U32) -> U32:
  +fs = SignOf(x, y)
  +ax = Vi.Abs(x)
  +ay = Swap(Vi.Abs(y))
  Bool.pick(U32, U32.is_ne(CondNan(ax, ay), 0), 2143289344,
    Bool.pick(U32, U32.is_ne(CondInf(ax, ay), 0), Ro.Round(fs, 1000, 1),
      Bool.pick(U32, U32.is_ne(CondNum(ax, ay), 0),
        Ro.Round(fs, DivFE(NormE(ax), NormE(ay)), DivFM(NormV(ax), NormV(ay))), fs)))

# Bitwise and order helpers
# -------------------------

def and.xor.b(a: Bool, b: Bool, c: Bool) -> {Bool.and(Bool.xor(a, b), c) == Bool.xor(Bool.and(a, c), Bool.and(b, c)) : Bool}:
  match a b c:
    case True{} True{} True{}:
      {==}
    case True{} True{} False{}:
      {==}
    case True{} False{} True{}:
      {==}
    case True{} False{} False{}:
      {==}
    case False{} True{} True{}:
      {==}
    case False{} True{} False{}:
      {==}
    case False{} False{} True{}:
      {==}
    case False{} False{} False{}:
      {==}

def and.xor.w(n: Nat, a: Word(n), b: Word(n), c: Word(n)) -> {Word.and(n, Word.xor(n, a, b), c) == Word.xor(n, Word.and(n, a, c), Word.and(n, b, c)) : Word(n)}:
  match n a b c:
    case 0n WNil{} WNil{} WNil{}:
      {==}
    case 1n++p WCon{+x, +ta} WCon{+y, +tb} WCon{+z, +tc}:
      W.con2.eq(p, Bool.and(Bool.xor(x, y), z), Bool.xor(Bool.and(x, z), Bool.and(y, z)),
        Word.and(p, Word.xor(p, ta, tb), tc), Word.xor(p, Word.and(p, ta, tc), Word.and(p, tb, tc)),
        and.xor.b(x, y, z), and.xor.w(p, ta, tb, tc))

def sign.dist(x: U32, y: U32) -> {SignOf(x, y) == U32.xor(Vi.Sig(x), Vi.Sig(y)) : U32}:
  match x y:
    case U32{+wx} U32{+wy}:
      Equal.cong(Word(32n), U32, w => U32{w},
        Word.and(32n, Word.xor(32n, wx, wy), Me.Word.of(2147483648)),
        Word.xor(32n, Word.and(32n, wx, Me.Word.of(2147483648)), Word.and(32n, wy, Me.Word.of(2147483648))),
        and.xor.w(32n, wx, wy, Me.Word.of(2147483648)))

def sign.xor(a: Bool, b: Bool) -> {U32.xor(Ro.Sign(a), Ro.Sign(b)) == Ro.Sign(Bool.xor(a, b)) : U32}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def sig.zero(s: Bool) -> {Vi.Sig(Ro.Sign(s)) == Ro.Sign(s) : U32}:
  match s:
    case True{}:
      {==}
    case False{}:
      {==}

def sig.inf(s: Bool) -> {Vi.Sig(U32{Fi.Inf(s)}) == Ro.Sign(s) : U32}:
  match s:
    case True{}:
      {==}
    case False{}:
      {==}

def abs.zero(s: Bool) -> {Vi.Abs(Ro.Sign(s)) == 0 : U32}:
  match s:
    case True{}:
      {==}
    case False{}:
      {==}

def abs.inf(s: Bool) -> {Vi.Abs(U32{Fi.Inf(s)}) == 2139095040 : U32}:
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

def sign.eq(+x: U32, +y: U32, +sx: Bool, +sy: Bool, hx: {Vi.Sig(x) == Ro.Sign(sx) : U32}, hy: {Vi.Sig(y) == Ro.Sign(sy) : U32}) ->
  {SignOf(x, y) == Ro.Sign(Bool.xor(sx, sy)) : U32}:
  %Equal.sym(U32, SignOf(x, y), U32.xor(Vi.Sig(x), Vi.Sig(y)), sign.dist(x, y)) : {_ == Ro.Sign(Bool.xor(sx, sy)) : U32}
  %Equal.sym(U32, Vi.Sig(x), Ro.Sign(sx), hx) : {U32.xor(_, Vi.Sig(y)) == Ro.Sign(Bool.xor(sx, sy)) : U32}
  %Equal.sym(U32, Vi.Sig(y), Ro.Sign(sy), hy) : {U32.xor(Ro.Sign(sx), _) == Ro.Sign(Bool.xor(sx, sy)) : U32}
  sign.xor(sx, sy)

def u32.lt.flip.nat(+a: Nat, +b: Nat, h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_lt(b, a) == False{} : Bool}:
  Q.nle(a, b, K.lt.weak(a, b, h))

def u32.lt.flip(+a: U32, +b: U32, h: {U32.is_lt(a, b) == True{} : Bool}) -> {U32.is_lt(b, a) == False{} : Bool}:
  %Equal.sym(U32, a, Gr.U(U32.to_nat(a)), Nu.of(a)) : {U32.is_lt(b, _) == False{} : Bool}
  %Equal.sym(U32, b, Gr.U(U32.to_nat(b)), Nu.of(b)) : {U32.is_lt(_, Gr.U(U32.to_nat(a))) == False{} : Bool}
  %Equal.sym(Bool, U32.is_lt(Gr.U(U32.to_nat(b)), Gr.U(U32.to_nat(a))), Nat.is_lt(U32.to_nat(b), U32.to_nat(a)), Nu.lt(U32.to_nat(b), U32.to_nat(a), Nu.to.fits(b), Nu.to.fits(a))) : {_ == False{} : Bool}
  u32.lt.flip.nat(U32.to_nat(a), U32.to_nat(b),
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), U32.is_lt(Gr.U(U32.to_nat(a)), Gr.U(U32.to_nat(b))), True{},
      Equal.sym(Bool, U32.is_lt(Gr.U(U32.to_nat(a)), Gr.U(U32.to_nat(b))), Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), Nu.lt(U32.to_nat(a), U32.to_nat(b), Nu.to.fits(a), Nu.to.fits(b))),
      (%Nu.of(a) : {U32.is_lt(_, Gr.U(U32.to_nat(b))) == True{} : Bool}; %Nu.of(b) : {U32.is_lt(a, _) == True{} : Bool}; h)))

def nat.lt.gt(a: Nat, b: Nat) -> {Nat.is_lt(a, b) == Cmp.is_gt(Nat.cmp(b, a)) : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+q:
      nat.lt.gt(p, q)

def u32.gt.lt(+a: U32, +b: U32, h: {U32.cmp(a, b) == GT{} : Cmp}) -> {U32.is_lt(b, a) == True{} : Bool}:
  %Equal.sym(U32, a, Gr.U(U32.to_nat(a)), Nu.of(a)) : {U32.is_lt(b, _) == True{} : Bool}
  %Equal.sym(U32, b, Gr.U(U32.to_nat(b)), Nu.of(b)) : {U32.is_lt(_, Gr.U(U32.to_nat(a))) == True{} : Bool}
  %Equal.sym(Bool, U32.is_lt(Gr.U(U32.to_nat(b)), Gr.U(U32.to_nat(a))), Nat.is_lt(U32.to_nat(b), U32.to_nat(a)), Nu.lt(U32.to_nat(b), U32.to_nat(a), Nu.to.fits(b), Nu.to.fits(a))) : {_ == True{} : Bool}
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(b), U32.to_nat(a)), Cmp.is_gt(Nat.cmp(U32.to_nat(a), U32.to_nat(b))), True{},
    nat.lt.gt(U32.to_nat(b), U32.to_nat(a)),
    Equal.cong(Cmp, Bool, q => Cmp.is_gt(q), Nat.cmp(U32.to_nat(a), U32.to_nat(b)), GT{},
      Equal.trans(Cmp, Nat.cmp(U32.to_nat(a), U32.to_nat(b)), U32.cmp(Gr.U(U32.to_nat(a)), Gr.U(U32.to_nat(b))), GT{},
        Equal.sym(Cmp, U32.cmp(Gr.U(U32.to_nat(a)), Gr.U(U32.to_nat(b))), Nat.cmp(U32.to_nat(a), U32.to_nat(b)), Nu.cmp(U32.to_nat(a), U32.to_nat(b), Nu.to.fits(a), Nu.to.fits(b))),
        (%Nu.of(a) : {U32.cmp(_, Gr.U(U32.to_nat(b))) == GT{} : Cmp}; %Nu.of(b) : {U32.cmp(a, _) == GT{} : Cmp}; h))))

def u32.cmp.ne.gt(+a: U32, +b: U32, h: {U32.cmp(a, b) == GT{} : Cmp}) -> {U32.is_eq(a, b) == False{} : Bool}:
  Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), U32.cmp(a, b), GT{}, h)

def u32.cmp.ne.lt(+a: U32, +b: U32, h: {U32.cmp(a, b) == LT{} : Cmp}) -> {U32.is_eq(a, b) == False{} : Bool}:
  Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), U32.cmp(a, b), LT{}, h)

def u32.gt.nz(+a: U32, h: {U32.cmp(a, 2139095040) == GT{} : Cmp}) -> {U32.is_eq(a, 0) == False{} : Bool}:
  +lt = u32.gt.lt(a, 2139095040, h)
  +na = Nu.of(a)
  +fa = Nu.to.fits(a)
  +c2 = Nu.of(2139095040)
  +f2 = Nu.to.fits(2139095040)
  +nlt = Equal.trans(Bool, Nat.is_lt(U32.to_nat(2139095040), U32.to_nat(a)), U32.is_lt(Gr.U(U32.to_nat(2139095040)), Gr.U(U32.to_nat(a))), True{},
    Equal.sym(Bool, U32.is_lt(Gr.U(U32.to_nat(2139095040)), Gr.U(U32.to_nat(a))), Nat.is_lt(U32.to_nat(2139095040), U32.to_nat(a)), Nu.lt(U32.to_nat(2139095040), U32.to_nat(a), f2, fa)),
    (%c2 : {U32.is_lt(_, Gr.U(U32.to_nat(a))) == True{} : Bool}; %na : {U32.is_lt(2139095040, _) == True{} : Bool}; lt))
  %Equal.sym(U32, a, Gr.U(U32.to_nat(a)), na) : {U32.is_eq(_, 0) == False{} : Bool}
  %Equal.sym(Bool, U32.is_eq(Gr.U(U32.to_nat(a)), 0), Nat.is_eq(U32.to_nat(a), 0n), Nu.eq(U32.to_nat(a), 0n, fa, {==})) : {_ == False{} : Bool}
  Vi.is.zero.no(U32.to_nat(a), K.le.trans(1n, 1n+U32.to_nat(2139095040), U32.to_nat(a), K.le.of_zero(U32.to_nat(2139095040)), K.lt.le(U32.to_nat(2139095040), U32.to_nat(a), nlt)))

def size.nz(+e: Nat, g: Nat, +nz: {Nat.is_eq(g, 0n) == False{} : Bool}) -> {Nat.is_eq(Cl.Size(e, g), 0n) == False{} : Bool}:
  match g:
    case 0n:
      K.ft({Nat.is_eq(Cl.Size(e, 0n), 0n) == False{} : Bool}, nz)
    case 1n+p:
      %Equal.sym(Nat, Nat.add(Q.times2(23n, e), 1n+p), 1n+Nat.add(Q.times2(23n, e), p), K.add.succ(Q.times2(23n, e), p)) : {Nat.is_eq(_, 0n) == False{} : Bool}
      {==}

def num.abs.nz(+x: U32, +s: Bool, +e: Nat, +g: Nat, +h: Vi.Number<x, s, e, g>) -> {U32.is_eq(Vi.Abs(x), 0) == False{} : Bool}:
  match h:
    case Vi.Number{+sz, _, _, _, +all, +some, _, _, _, _}:
      %Equal.sym(U32, x, Vi.X(s, Cl.Size(e, g)), sz) : {U32.is_eq(Vi.Abs(_), 0) == False{} : Bool}
      %Equal.sym(U32, Vi.Abs(Vi.X(s, Cl.Size(e, g))), Gr.U(Cl.Size(e, g)), Vi.abs(s, Cl.Size(e, g), all)) : {U32.is_eq(_, 0) == False{} : Bool}
      Equal.trans(Bool, U32.is_eq(Gr.U(Cl.Size(e, g)), 0), Nat.is_eq(Cl.Size(e, g), 0n), False{}, Nu.eq(Cl.Size(e, g), 0n, Nu.small(31n, Cl.Size(e, g), {==}, all), {==}), size.nz(e, g, some))

def num.abs.nz2(+x: U32, +s: Bool, +e: Nat, +g: Nat, +sz: {x == Vi.X(s, Cl.Size(e, g)) : U32}, +all: Ne.Fits(31n, Cl.Size(e, g)), +some: {Nat.is_eq(g, 0n) == False{} : Bool}) -> {U32.is_eq(Vi.Abs(x), 0) == False{} : Bool}:
  %Equal.sym(U32, x, Vi.X(s, Cl.Size(e, g)), sz) : {U32.is_eq(Vi.Abs(_), 0) == False{} : Bool}
  %Equal.sym(U32, Vi.Abs(Vi.X(s, Cl.Size(e, g))), Gr.U(Cl.Size(e, g)), Vi.abs(s, Cl.Size(e, g), all)) : {U32.is_eq(_, 0) == False{} : Bool}
  Equal.trans(Bool, U32.is_eq(Gr.U(Cl.Size(e, g)), 0), Nat.is_eq(Cl.Size(e, g), 0n), False{}, Nu.eq(Cl.Size(e, g), 0n, Nu.small(31n, Cl.Size(e, g), {==}, all), {==}), size.nz(e, g, some))

def swap.keep(+y: U32, hz: {U32.is_eq(y, 0) == False{} : Bool}, hi: {U32.is_eq(y, 2139095040) == False{} : Bool}) -> {Swap(y) == y : U32}:
  %Equal.sym(Bool, U32.is_eq(y, 0), False{}, hz) : {Me.Pick(U32.and(1, Me.Bit(_)), 2139095040, Me.Pick(U32.and(1, Me.Bit(U32.is_eq(y, 2139095040))), 0, y)) == y : U32}
  %Equal.sym(Bool, U32.is_eq(y, 2139095040), False{}, hi) : {Me.Pick(U32.and(1, Me.Bit(_)), 0, y) == y : U32}
  {==}

def cmp.con.t(c: Cmp) -> {Bool.not(Cmp.is_eq(Word.cmp.fin(True{}, False{}, c))) == True{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def ne.odd(t: Word(31n)) -> {U32.is_ne(U32{WCon{True{}, t}}, 0) == True{} : Bool}:
  cmp.con.t(Word.cmp(31n, t, Word.zero(31n)))

def or.one.l(b: U32) -> {U32.is_ne(U32.or(1, b), 0) == True{} : Bool}:
  match b:
    case U32{WCon{_, +t}}:
      ne.odd(Word.or(31n, Word.zero(31n), t))

def or.one.r(a: U32) -> {U32.is_ne(U32.or(a, 1), 0) == True{} : Bool}:
  match a:
    case U32{WCon{+b, +t}}:
      %Equal.sym(Bool, Bool.or(b, True{}), True{}, K.or.t(b)) : {U32.is_ne(U32{WCon{_, Word.or(31n, t, Word.zero(31n))}}, 0) == True{} : Bool}
      ne.odd(Word.or(31n, t, Word.zero(31n)))

def or.zero.l(b: U32) -> {U32.or(0, b) == b : U32}:
  match b:
    case U32{+w}:
      Equal.cong(Word(32n), U32, v => U32{v}, Word.or(32n, Word.zero(32n), w), w, W.zero.or(32n, w))

# Clean bool/word helpers
def not.false(b: Bool, h: {Bool.not(b) == False{} : Bool}) -> {b == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      K.ft({False{} == True{} : Bool}, h)

def not.true(b: Bool, h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      K.ff({True{} == False{} : Bool}, h)
    case False{}:
      {==}

def bit.ne.zero(b: Bool, h: {U32.is_eq(Me.Bit(b), 0) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      K.ff({True{} == False{} : Bool}, h)
    case False{}:
      {==}

def bit.eq.one(b: Bool, h: {U32.is_eq(Me.Bit(b), 0) == False{} : Bool}) -> {b == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      K.ft({False{} == True{} : Bool}, h)

def or.eq.zero.b(b: Bool, +x: U32, h: {U32.is_ne(U32.or(Me.Bit(b), x), 0) == False{} : Bool}) -> K.P2({b == False{} : Bool}, {U32.is_ne(x, 0) == False{} : Bool}):
  match b:
    case True{}:
      K.ft(K.P2({True{} == False{} : Bool}, {U32.is_ne(x, 0) == False{} : Bool}), (%or.one.l(x) : {_ == False{} : Bool}; h))
    case False{}:
      ({==}, (%or.zero.l(x) : {U32.is_ne(_, 0) == False{} : Bool}; h))

def and.ne.zero.b(a: Bool, b: Bool, h: {U32.is_ne(U32.and(Me.Bit(a), Me.Bit(b)), 0) == True{} : Bool}) -> K.P2({a == True{} : Bool}, {b == True{} : Bool}):
  match a b:
    case True{} True{}:
      ({==}, {==})
    case True{} False{}:
      K.ff(K.P2({True{} == True{} : Bool}, {False{} == True{} : Bool}), h)
    case False{} True{}:
      K.ff(K.P2({False{} == True{} : Bool}, {True{} == True{} : Bool}), h)
    case False{} False{}:
      K.ff(K.P2({False{} == True{} : Bool}, {False{} == True{} : Bool}), h)

def abs.idem.bit(y: Bool, x: Bool) -> {Bool.and(Bool.and(x, y), y) == Bool.and(x, y) : Bool}:
  match y x:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def abs.idem.w(n: Nat, a: Word(n), m: Word(n)) -> {Word.and(n, Word.and(n, a, m), m) == Word.and(n, a, m) : Word(n)}:
  match n a m:
    case 0n WNil{} WNil{}:
      {==}
    case 1n++p WCon{+x, +ta} WCon{+y, +tm}:
      W.con2.eq(p, Bool.and(Bool.and(x, y), y), Bool.and(x, y), Word.and(p, Word.and(p, ta, tm), tm), Word.and(p, ta, tm),
        abs.idem.bit(y, x), abs.idem.w(p, ta, tm))

def abs.idem(x: U32) -> {Vi.Abs(Vi.Abs(x)) == Vi.Abs(x) : U32}:
  match x:
    case U32{+w}:
      Equal.cong(Word(32n), U32, v => U32{v},
        Word.and(32n, Word.and(32n, w, Me.Word.of(2147483647)), Me.Word.of(2147483647)),
        Word.and(32n, w, Me.Word.of(2147483647)),
        abs.idem.w(32n, w, Me.Word.of(2147483647)))

def swap.abs.of(z: Bool, i: Bool, +y: U32, ez: {U32.is_eq(Vi.Abs(y), 0) == z : Bool}, ei: {U32.is_eq(Vi.Abs(y), 2139095040) == i : Bool}) ->
  {Vi.Abs(Swap(Vi.Abs(y))) == Swap(Vi.Abs(y)) : U32}:
  match z i:
    case True{} _:
      %Equal.sym(Bool, U32.is_eq(Vi.Abs(y), 0), True{}, ez) : {Vi.Abs(Me.Pick(U32.and(1, Me.Bit(_)), 2139095040, Me.Pick(U32.and(1, Me.Bit(U32.is_eq(Vi.Abs(y), 2139095040))), 0, Vi.Abs(y)))) == Me.Pick(U32.and(1, Me.Bit(_)), 2139095040, Me.Pick(U32.and(1, Me.Bit(U32.is_eq(Vi.Abs(y), 2139095040))), 0, Vi.Abs(y))) : U32}
      {==}
    case False{} True{}:
      %Equal.sym(Bool, U32.is_eq(Vi.Abs(y), 0), False{}, ez) : {Vi.Abs(Me.Pick(U32.and(1, Me.Bit(_)), 2139095040, Me.Pick(U32.and(1, Me.Bit(U32.is_eq(Vi.Abs(y), 2139095040))), 0, Vi.Abs(y)))) == Me.Pick(U32.and(1, Me.Bit(_)), 2139095040, Me.Pick(U32.and(1, Me.Bit(U32.is_eq(Vi.Abs(y), 2139095040))), 0, Vi.Abs(y))) : U32}
      %Equal.sym(Bool, U32.is_eq(Vi.Abs(y), 2139095040), True{}, ei) : {Vi.Abs(Me.Pick(U32.and(1, Me.Bit(_)), 0, Vi.Abs(y))) == Me.Pick(U32.and(1, Me.Bit(_)), 0, Vi.Abs(y)) : U32}
      {==}
    case False{} False{}:
      %Equal.sym(Bool, U32.is_eq(Vi.Abs(y), 0), False{}, ez) : {Vi.Abs(Me.Pick(U32.and(1, Me.Bit(_)), 2139095040, Me.Pick(U32.and(1, Me.Bit(U32.is_eq(Vi.Abs(y), 2139095040))), 0, Vi.Abs(y)))) == Me.Pick(U32.and(1, Me.Bit(_)), 2139095040, Me.Pick(U32.and(1, Me.Bit(U32.is_eq(Vi.Abs(y), 2139095040))), 0, Vi.Abs(y))) : U32}
      %Equal.sym(Bool, U32.is_eq(Vi.Abs(y), 2139095040), False{}, ei) : {Vi.Abs(Me.Pick(U32.and(1, Me.Bit(_)), 0, Vi.Abs(y))) == Me.Pick(U32.and(1, Me.Bit(_)), 0, Vi.Abs(y)) : U32}
      abs.idem(y)

def swap.abs(+y: U32) -> {Vi.Abs(Swap(Vi.Abs(y))) == Swap(Vi.Abs(y)) : U32}:
  swap.abs.of(U32.is_eq(Vi.Abs(y), 0), U32.is_eq(Vi.Abs(y), 2139095040), y, {==}, {==})

# Normalization (Digits.all)
# --------------------------

def pos.pred(g: Nat, h: {Nat.is_eq(g, 0n) == False{} : Bool}) -> Dg.Eq(1n+K.pred(g), g):
  match g:
    case 0n:
      K.ft(Dg.Eq(1n+0n, 0n), h)
    case 1n+_:
      {==}

def norm.of(+v: U32, +e: Nat, +g: Nat, +fits: Ne.Fits(24n, g), +some: {Nat.is_eq(g, 0n) == False{} : Bool},
  +dv: {Vi.DigV(v) == Gr.U(g) : U32}, +de: {Vi.DigE(v) == Gr.U(1n+e) : U32},
  +sm: Dg.Some(24n, 1n+K.pred(g))) ->
  Sigma<&2, &2, Nat, sh => K.P2(Li.Le(sh, 23n), K.P2(Dg.Top(23n, Q.times2(sh, g)), K.P2({NormV(v) == Gr.U(Q.times2(sh, g)) : U32}, {NormE(v) == U32.sub(Gr.U(1n+e), Gr.U(sh)) : U32})))>:
  (+k, r) = sm
  (+top0, +le) = r
  +ep = pos.pred(g, some)
  +top = {(%ep : Dg.Top(k, _); top0) : Dg.Top(k, g)}
  +sh = Nat.sub(23n, k)
  +esh = {K.le.sub(k, 23n, le) : Dg.Eq(Nat.add(k, sh), 23n)}
  +lsh = {Li.le([sh, k], [Li.Two{Li.E.a{Li.E.v{1n}, Li.E.v{0n}}, Li.E.k{23n}}], Li.E.v{0n}, Li.E.k{23n}, (Li.eq.le(Li.Ev(Li.E.a{Li.E.v{1n}, Li.E.v{0n}}, [sh, k]), Li.Ev(Li.E.k{23n}, [sh, k]), esh), Unit{}), {==}) : Li.Le(sh, 23n)}
  +hlen = {(%Equal.sym(U32, Vi.DigV(v), Gr.U(g), dv) : {Le.Len(_) == Gr.U(1n+k) : U32}; Le.len(k, g, top, Li.le([k], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{24n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{32n}, (le, Unit{}), {==}))) : {Le.Len(Vi.DigV(v)) == Gr.U(1n+k) : U32}}
  +esub = {(%Equal.sym(U32, Le.Len(Vi.DigV(v)), Gr.U(1n+k), hlen) : {U32.sub(24, _) == Gr.U(sh) : U32};
    %esh : {U32.sub(Gr.U(1n+_), Gr.U(1n+k)) == Gr.U(sh) : U32};
    Gr.eq([k, sh], [], Gr.G.s{Gr.G.n{Li.E.a{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}}, Gr.G.n{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}}}, Gr.G.n{Li.E.v{1n}}, {==})) : {U32.sub(24, Le.Len(Vi.DigV(v))) == Gr.U(sh) : U32}}
  +ebits = Ro.amount(sh, K.le.lt(sh, 32n, Li.le([sh], [Li.Two{Li.E.v{0n}, Li.E.k{23n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{32n}, (lsh, Unit{}), {==})))
  +ev = {(%Equal.sym(U32, Vi.DigV(v), Gr.U(g), dv) : {O.Left(_, Wo.Bits(U32.sub(24, Le.Len(Vi.DigV(v))))) == Gr.U(Q.times2(sh, g)) : U32};
    %Equal.sym(U32, U32.sub(24, Le.Len(Vi.DigV(v))), Gr.U(sh), esub) : {O.Left(Gr.U(g), Wo.Bits(_)) == Gr.U(Q.times2(sh, g)) : U32};
    %Equal.sym(Nat, Wo.Bits(Gr.U(sh)), sh, ebits) : {O.Left(Gr.U(g), _) == Gr.U(Q.times2(sh, g)) : U32};
    Nu.left(sh, g)) : {NormV(v) == Gr.U(Q.times2(sh, g)) : U32}}
  +ee = {(%Equal.sym(U32, Vi.DigE(v), Gr.U(1n+e), de) : {U32.sub(_, U32.sub(24, Le.Len(Vi.DigV(v)))) == U32.sub(Gr.U(1n+e), Gr.U(sh)) : U32};
    %Equal.sym(U32, U32.sub(24, Le.Len(Vi.DigV(v))), Gr.U(sh), esub) : {U32.sub(Gr.U(1n+e), _) == U32.sub(Gr.U(1n+e), Gr.U(sh)) : U32};
    {==}) : {NormE(v) == U32.sub(Gr.U(1n+e), Gr.U(sh)) : U32}}
  +top2 = {(%esh : Dg.Top(_, Q.times2(sh, g)); Dg.top.times2(k, sh, g, top)) : Dg.Top(23n, Q.times2(sh, g))}
  (sh, (lsh, (top2, (ev, ee))))

def norm.num(+x: U32, +s: Bool, +e: Nat, +g: Nat, +h: Vi.Number<x, s, e, g>) ->
  Sigma<&2, &2, Nat, sh => K.P2(Li.Le(sh, 23n), K.P2(Dg.Top(23n, Q.times2(sh, g)), K.P2({NormV(Vi.Abs(x)) == Gr.U(Q.times2(sh, g)) : U32}, {NormE(Vi.Abs(x)) == U32.sub(Gr.U(1n+e), Gr.U(sh)) : U32})))>:
  match h:
    case Vi.Number{_, _, +fits, _, _, +some, _, _, +diga, _}:
      (+dv, +de) = diga
      +ep = pos.pred(g, some)
      norm.of(Vi.Abs(x), e, g, fits, some, dv, de, Dg.some(24n, K.pred(g), (%Equal.sym(Nat, 1n+K.pred(g), g, ep) : Ne.Fits(24n, _); fits)))

def top23.nz(+b: Nat, +hb: Dg.Top(23n, b)) -> {U32.is_eq(Gr.U(b), 0) == False{} : Bool}:
  +fb = Nu.small(24n, b, {==}, Dg.fits.of(23n, b, hb))
  Equal.trans(Bool, U32.is_eq(Gr.U(b), 0), Nat.is_eq(b, 0n), False{}, Nu.eq(b, 0n, fb, {==}), Vi.some.of(b, hb))

def norm.nz.num(+y: U32, +e: Nat, +g: Nat, hpos: {Vi.Abs(y) == y : U32},
  nm: Sigma<&2, &2, Nat, sh => K.P2(Li.Le(sh, 23n), K.P2(Dg.Top(23n, Q.times2(sh, g)), K.P2({NormV(Vi.Abs(y)) == Gr.U(Q.times2(sh, g)) : U32}, {NormE(Vi.Abs(y)) == U32.sub(Gr.U(1n+e), Gr.U(sh)) : U32})))>) ->
  {U32.is_eq(NormV(y), 0) == False{} : Bool}:
  (+sh, r0) = nm
  (_, r1) = r0
  (+top2, r2) = r1
  (+ev, _) = r2
  %hpos : {U32.is_eq(NormV(_), 0) == False{} : Bool}
  %Equal.sym(U32, NormV(Vi.Abs(y)), Gr.U(Q.times2(sh, g)), ev) : {U32.is_eq(_, 0) == False{} : Bool}
  top23.nz(Q.times2(sh, g), top2)

def norm.nz.view(+y: U32, v: Vi.View<y>, hnan: {U32.is_lt(2139095040, y) == False{} : Bool}, hinf: {U32.is_eq(y, 2139095040) == False{} : Bool}, hz: {U32.is_eq(y, 0) == False{} : Bool}, hpos: {Vi.Abs(y) == y : U32}) ->
  {U32.is_eq(NormV(y), 0) == False{} : Bool}:
  match v:
    case Vi.View.zero{+s, +hy}:
      +y0 = Equal.trans(U32, y, Vi.Abs(y), 0, Equal.sym(U32, Vi.Abs(y), y, hpos), (%Equal.sym(U32, y, Ro.Sign(s), hy) : {Vi.Abs(_) == 0 : U32}; abs.zero(s)))
      K.ft({U32.is_eq(NormV(y), 0) == False{} : Bool}, (%y0 : {U32.is_eq(_, 0) == False{} : Bool}; hz))
    case Vi.View.inf{+s, +hy}:
      +yi = Equal.trans(U32, y, Vi.Abs(y), 2139095040, Equal.sym(U32, Vi.Abs(y), y, hpos), (%Equal.sym(U32, y, U32{Fi.Inf(s)}, hy) : {Vi.Abs(_) == 2139095040 : U32}; abs.inf(s)))
      K.ft({U32.is_eq(NormV(y), 0) == False{} : Bool}, (%yi : {U32.is_eq(_, 2139095040) == False{} : Bool}; hinf))
    case Vi.View.nan{_, _, +gt}:
      +lt = u32.gt.lt(y, 2139095040, (%hpos : {U32.cmp(_, 2139095040) == GT{} : Cmp}; gt))
      K.ft({U32.is_eq(NormV(y), 0) == False{} : Bool}, (%lt : {_ == False{} : Bool}; hnan))
    case Vi.View.number{+s, +e, +g, +h}:
      norm.nz.num(y, e, g, hpos, norm.num(y, s, e, g, h))

def norm.nz.from(+ax: U32, +ay: U32, hpos: {Vi.Abs(ay) == ay : U32}, h0: {U32.is_ne(CondNan(ax, ay), 0) == False{} : Bool}, h1: {U32.is_ne(CondInf(ax, ay), 0) == False{} : Bool}, h2: {U32.is_ne(CondNum(ax, ay), 0) == True{} : Bool}) ->
  {U32.is_eq(NormV(ay), 0) == False{} : Bool}:
  +t0 = U32.or(U32.and(Me.Bit(U32.is_eq(ax, 2139095040)), Me.Bit(U32.is_eq(ay, 0))), U32.and(Me.Bit(U32.is_eq(ax, 0)), Me.Bit(U32.is_eq(ay, 2139095040))))
  +h0r = K.p2.snd({U32.is_lt(2139095040, ax) == False{} : Bool}, {U32.is_ne(U32.or(Me.Bit(U32.is_lt(2139095040, ay)), t0), 0) == False{} : Bool},
    or.eq.zero.b(U32.is_lt(2139095040, ax), U32.or(Me.Bit(U32.is_lt(2139095040, ay)), t0), h0))
  +hnan = K.p2.fst({U32.is_lt(2139095040, ay) == False{} : Bool}, {U32.is_ne(t0, 0) == False{} : Bool},
    or.eq.zero.b(U32.is_lt(2139095040, ay), t0, h0r))
  +h1r = K.p2.snd({U32.is_eq(ax, 2139095040) == False{} : Bool}, {U32.is_ne(Me.Bit(U32.is_eq(ay, 2139095040)), 0) == False{} : Bool},
    or.eq.zero.b(U32.is_eq(ax, 2139095040), Me.Bit(U32.is_eq(ay, 2139095040)), h1))
  +hinf = bit.ne.zero(U32.is_eq(ay, 2139095040), not.false(U32.is_eq(Me.Bit(U32.is_eq(ay, 2139095040)), 0), h1r))
  +hnz = K.p2.snd({U32.is_ne(ax, 0) == True{} : Bool}, {U32.is_ne(ay, 0) == True{} : Bool},
    and.ne.zero.b(U32.is_ne(ax, 0), U32.is_ne(ay, 0), h2))
  norm.nz.view(ay, Vi.view(ay), hnan, hinf, not.true(U32.is_eq(ay, 0), hnz), hpos)

# Run of Digits.all, Digits.div and Float.times (for div)
# -------------------------------------------------------

def code.eq(-P: R.End() -> Data, +c1: Sh.Code, +c2: Sh.Code, +vs: List<&2, U32>, +m: Mm.Buffers,
  e: {c1 == c2 : Sh.Code}, h: P(R.Run(c1, 0, 0, vs, m))) -> P(R.Run(c2, 0, 0, vs, m)):
  %e : P(R.Run(_, 0, 0, vs, m))
  h

def set.xl(-P: R.End() -> Data, +o: St.Frame, +m: Mm.Buffers, +e: Sh.Exp, +c: Sh.Code,
  +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32,
  +x: U32, h: R.Is(e, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, x),
  next: P(R.Run(c, 0, 0, St.V(o, x, xh, yl, yh, rl, u, w, fs, fe, fm), m))) ->
  P(R.Run(Ma.Let(Ma.XL(), e, c), 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m)):
  R.set(P, Ma.XL(), e, c, 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, x, h, next)

def set.xh(-P: R.End() -> Data, +o: St.Frame, +m: Mm.Buffers, +e: Sh.Exp, +c: Sh.Code,
  +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32,
  +x: U32, h: R.Is(e, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, x),
  next: P(R.Run(c, 0, 0, St.V(o, xl, x, yl, yh, rl, u, w, fs, fe, fm), m))) ->
  P(R.Run(Ma.Let(Ma.XHi(), e, c), 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m)):
  R.set(P, Ma.XHi(), e, c, 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, x, h, next)

def set.yl(-P: R.End() -> Data, +o: St.Frame, +m: Mm.Buffers, +e: Sh.Exp, +c: Sh.Code,
  +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32,
  +x: U32, h: R.Is(e, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, x),
  next: P(R.Run(c, 0, 0, St.V(o, xl, xh, x, yh, rl, u, w, fs, fe, fm), m))) ->
  P(R.Run(Ma.Let(Ma.YL(), e, c), 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m)):
  R.set(P, Ma.YL(), e, c, 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, x, h, next)

def set.yh(-P: R.End() -> Data, +o: St.Frame, +m: Mm.Buffers, +e: Sh.Exp, +c: Sh.Code,
  +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32,
  +x: U32, h: R.Is(e, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, x),
  next: P(R.Run(c, 0, 0, St.V(o, xl, xh, yl, x, rl, u, w, fs, fe, fm), m))) ->
  P(R.Run(Ma.Let(Ma.YHi(), e, c), 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m)):
  R.set(P, Ma.YHi(), e, c, 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, x, h, next)

def set.rl(-P: R.End() -> Data, +o: St.Frame, +m: Mm.Buffers, +e: Sh.Exp, +c: Sh.Code,
  +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32,
  +x: U32, h: R.Is(e, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, x),
  next: P(R.Run(c, 0, 0, St.V(o, xl, xh, yl, yh, x, u, w, fs, fe, fm), m))) ->
  P(R.Run(Ma.Let(Ma.RL(), e, c), 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m)):
  R.set(P, Ma.RL(), e, c, 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, x, h, next)

def set.u(-P: R.End() -> Data, +o: St.Frame, +m: Mm.Buffers, +e: Sh.Exp, +c: Sh.Code,
  +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32,
  +x: U32, h: R.Is(e, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, x),
  next: P(R.Run(c, 0, 0, St.V(o, xl, xh, yl, yh, rl, x, w, fs, fe, fm), m))) ->
  P(R.Run(Ma.Let(Ma.U(), e, c), 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m)):
  R.set(P, Ma.U(), e, c, 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, x, h, next)

def set.fs(-P: R.End() -> Data, +o: St.Frame, +m: Mm.Buffers, +e: Sh.Exp, +c: Sh.Code,
  +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32,
  +x: U32, h: R.Is(e, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, x),
  next: P(R.Run(c, 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, x, fe, fm), m))) ->
  P(R.Run(Ma.Let(Ma.FS(), e, c), 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m)):
  R.set(P, Ma.FS(), e, c, 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, x, h, next)

def set.fe(-P: R.End() -> Data, +o: St.Frame, +m: Mm.Buffers, +e: Sh.Exp, +c: Sh.Code,
  +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32,
  +x: U32, h: R.Is(e, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, x),
  next: P(R.Run(c, 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, x, fm), m))) ->
  P(R.Run(Ma.Let(Ma.FE(), e, c), 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m)):
  R.set(P, Ma.FE(), e, c, 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, x, h, next)

def set.fm(-P: R.End() -> Data, +o: St.Frame, +m: Mm.Buffers, +e: Sh.Exp, +c: Sh.Code,
  +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32,
  +x: U32, h: R.Is(e, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, x),
  next: P(R.Run(c, 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, x), m))) ->
  P(R.Run(Ma.Let(Ma.FM(), e, c), 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m)):
  R.set(P, Ma.FM(), e, c, 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, x, h, next)

def run.nan(-P: R.End() -> Data, +o: St.Frame, +m: Mm.Buffers,
  +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32,
  next: P(R.Run(Ma.End(), 0, 0, St.V(o, xl, xh, yl, yh, 2143289344, u, w, fs, fe, fm), m))) ->
  P(R.Run(Ma.Float.nan(), 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m)):
  code.eq(P, Ma.Let(Ma.RL(), Ma.K(2143289344), Ma.End()), Ma.Float.nan(),
    St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, {==},
    set.rl(P, o, m, Ma.K(2143289344), Ma.End(), xl, xh, yl, yh, rl, u, w, fs, fe, fm, 2143289344, {==}, next))

def run.inf(-P: R.End() -> Data, +o: St.Frame, +m: Mm.Buffers,
  +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32,
  next: P(R.Run(Ma.Float.round(), 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, 1000, 1), m))) ->
  P(R.Run(Ma.Float.inf(), 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m)):
  code.eq(P, Ma.Let(Ma.FE(), Ma.K(1000), Ma.Let(Ma.FM(), Ma.K(1), Ma.Float.round())), Ma.Float.inf(),
    St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, {==},
    set.fe(P, o, m, Ma.K(1000), Ma.Let(Ma.FM(), Ma.K(1), Ma.Float.round()), xl, xh, yl, yh, rl, u, w, fs, fe, fm, 1000, {==},
      set.fm(P, o, m, Ma.K(1), Ma.Float.round(), xl, xh, yl, yh, rl, u, w, fs, 1000, fm, 1, {==}, next)))

def C.nz.body() -> Sh.Code:
  Ma.Digits.all(Ma.XL(), Ma.XHi(), Ma.Digits.all(Ma.YL(), Ma.YHi(), Sh.Code.if{Ma.Eq(Ma.V(Ma.Code()), Ma.K(74)), Ma.Digits.div(), Ma.Digits.mul(), Ma.Float.round()}))

def C.if.nz() -> Sh.Code:
  Sh.Code.if{Ma.And(Ma.Ne(Ma.X(), Ma.K(0)), Ma.Ne(Ma.Y(), Ma.K(0))), C.nz.body(), Ma.Let(Ma.RL(), Ma.V(Ma.FS()), Ma.End()), Ma.End()}

def C.if.inf() -> Sh.Code:
  Sh.Code.if{Ma.Join(Ma.Eq(Ma.X(), Ma.Inf()), Ma.Eq(Ma.Y(), Ma.Inf())), Ma.Float.inf(), C.if.nz(), Ma.End()}

def C.if.nan() -> Sh.Code:
  Sh.Code.if{Ma.Join(Ma.Lt(Ma.Inf(), Ma.X()), Ma.Join(Ma.Lt(Ma.Inf(), Ma.Y()), Ma.Join(Ma.And(Ma.Eq(Ma.X(), Ma.Inf()), Ma.Eq(Ma.Y(), Ma.K(0))), Ma.And(Ma.Eq(Ma.X(), Ma.K(0)), Ma.Eq(Ma.Y(), Ma.Inf()))))), Ma.Float.nan(), C.if.inf(), Ma.End()}

def norm.v.eq(+v: U32, +sh: U32, hsh: {U32.sub(24, Le.Len(Vi.DigV(v))) == sh : U32}) ->
  {O.Left(Vi.DigV(v), Wo.Bits(sh)) == NormV(v) : U32}:
  %hsh : {O.Left(Vi.DigV(v), Wo.Bits(_)) == NormV(v) : U32}
  {==}

def norm.e.eq(+v: U32, +sh: U32, hsh: {U32.sub(24, Le.Len(Vi.DigV(v))) == sh : U32}) ->
  {U32.sub(Vi.DigE(v), sh) == NormE(v) : U32}:
  %hsh : {U32.sub(Vi.DigE(v), _) == NormE(v) : U32}
  {==}

def run.digits.all.xl.of(-P: R.End() -> Data, +o: St.Frame, +m: Mm.Buffers, +c: Sh.Code, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32,
  +sh: U32, +hsh: {U32.sub(24, Le.Len(Vi.DigV(xl))) == sh : U32},
  next: @+u2: U32 -> P(R.Run(c, 0, 0, St.V(o, NormV(xl), NormE(xl), yl, yh, rl, u2, w, fs, fe, fm), m))) ->
  P(R.Run(Ma.Digits.all(Ma.XL(), Ma.XHi(), c), 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m)):
  code.eq(P,
    Ma.Let(Ma.XHi(), Ma.And(Ma.Shr(Ma.V(Ma.XL()), 23), Ma.K(255)),
      Ma.Let(Ma.XL(), Ma.Join(Ma.And(Ma.V(Ma.XL()), Ma.K(8388607)), Ma.Shl(Ma.Ne(Ma.V(Ma.XHi()), Ma.K(0)), 23)),
        Ma.Let(Ma.XHi(), Ma.Or1(Ma.V(Ma.XHi())),
          Ma.Length(Ma.XL(), Ma.Let(Ma.U(), Ma.Sub(Ma.K(24), Ma.V(Ma.U())),
            Ma.Let(Ma.XL(), Ma.Shift(Sh.Bin.shl{}, Ma.V(Ma.XL()), Ma.V(Ma.U())),
              Ma.Let(Ma.XHi(), Ma.Sub(Ma.V(Ma.XHi()), Ma.V(Ma.U())), c))))))),
    Ma.Digits.all(Ma.XL(), Ma.XHi(), c), St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, {==},
  set.xh(P, o, m, Ma.And(Ma.Shr(Ma.V(Ma.XL()), 23), Ma.K(255)),
    Ma.Let(Ma.XL(), Ma.Join(Ma.And(Ma.V(Ma.XL()), Ma.K(8388607)), Ma.Shl(Ma.Ne(Ma.V(Ma.XHi()), Ma.K(0)), 23)),
      Ma.Let(Ma.XHi(), Ma.Or1(Ma.V(Ma.XHi())),
        Ma.Length(Ma.XL(), Ma.Let(Ma.U(), Ma.Sub(Ma.K(24), Ma.V(Ma.U())),
          Ma.Let(Ma.XL(), Ma.Shift(Sh.Bin.shl{}, Ma.V(Ma.XL()), Ma.V(Ma.U())),
            Ma.Let(Ma.XHi(), Ma.Sub(Ma.V(Ma.XHi()), Ma.V(Ma.U())), c)))))),
    xl, xh, yl, yh, rl, u, w, fs, fe, fm, Vi.Field(xl), {==},
  set.xl(P, o, m, Ma.Join(Ma.And(Ma.V(Ma.XL()), Ma.K(8388607)), Ma.Shl(Ma.Ne(Ma.V(Ma.XHi()), Ma.K(0)), 23)),
    Ma.Let(Ma.XHi(), Ma.Or1(Ma.V(Ma.XHi())),
      Ma.Length(Ma.XL(), Ma.Let(Ma.U(), Ma.Sub(Ma.K(24), Ma.V(Ma.U())),
        Ma.Let(Ma.XL(), Ma.Shift(Sh.Bin.shl{}, Ma.V(Ma.XL()), Ma.V(Ma.U())),
          Ma.Let(Ma.XHi(), Ma.Sub(Ma.V(Ma.XHi()), Ma.V(Ma.U())), c))))),
    xl, Vi.Field(xl), yl, yh, rl, u, w, fs, fe, fm, Vi.DigV(xl), {==},
  set.xh(P, o, m, Ma.Or1(Ma.V(Ma.XHi())),
    Ma.Length(Ma.XL(), Ma.Let(Ma.U(), Ma.Sub(Ma.K(24), Ma.V(Ma.U())),
      Ma.Let(Ma.XL(), Ma.Shift(Sh.Bin.shl{}, Ma.V(Ma.XL()), Ma.V(Ma.U())),
        Ma.Let(Ma.XHi(), Ma.Sub(Ma.V(Ma.XHi()), Ma.V(Ma.U())), c)))),
    Vi.DigV(xl), Vi.Field(xl), yl, yh, rl, u, w, fs, fe, fm, Vi.DigE(xl), {==},
  Rr.length.xl(P, o, m,
    Ma.Let(Ma.U(), Ma.Sub(Ma.K(24), Ma.V(Ma.U())),
      Ma.Let(Ma.XL(), Ma.Shift(Sh.Bin.shl{}, Ma.V(Ma.XL()), Ma.V(Ma.U())),
        Ma.Let(Ma.XHi(), Ma.Sub(Ma.V(Ma.XHi()), Ma.V(Ma.U())), c))),
    Vi.DigV(xl), Vi.DigE(xl), yl, yh, rl, u, w, fs, fe, fm,
  set.u(P, o, m, Ma.Sub(Ma.K(24), Ma.V(Ma.U())),
    Ma.Let(Ma.XL(), Ma.Shift(Sh.Bin.shl{}, Ma.V(Ma.XL()), Ma.V(Ma.U())),
      Ma.Let(Ma.XHi(), Ma.Sub(Ma.V(Ma.XHi()), Ma.V(Ma.U())), c)),
    Vi.DigV(xl), Vi.DigE(xl), yl, yh, rl, Le.Len(Vi.DigV(xl)), w, fs, fe, fm, sh,
    R.some(U32.sub(24, Le.Len(Vi.DigV(xl))), sh, hsh),
  set.xl(P, o, m, Ma.Shift(Sh.Bin.shl{}, Ma.V(Ma.XL()), Ma.V(Ma.U())),
    Ma.Let(Ma.XHi(), Ma.Sub(Ma.V(Ma.XHi()), Ma.V(Ma.U())), c),
    Vi.DigV(xl), Vi.DigE(xl), yl, yh, rl, sh, w, fs, fe, fm, NormV(xl),
    R.bin(Sh.Bin.shl{}, Ma.V(Ma.XL()), Ma.And(Ma.V(Ma.U()), Ma.K(31)),
      St.V(o, Vi.DigV(xl), Vi.DigE(xl), yl, yh, rl, sh, w, fs, fe, fm), m,
      Vi.DigV(xl), U32.and(sh, 31), NormV(xl), {==}, {==},
      Equal.trans(Maybe<&2, U32>, Me.Bin.eval(Sh.Bin.shl{}, Vi.DigV(xl), U32.and(sh, 31)), Some{O.Left(Vi.DigV(xl), Wo.Bits(sh))}, Some{NormV(xl)},
        Wo.shl(Vi.DigV(xl), sh), R.some(O.Left(Vi.DigV(xl), Wo.Bits(sh)), NormV(xl), norm.v.eq(xl, sh, hsh)))),
  set.xh(P, o, m, Ma.Sub(Ma.V(Ma.XHi()), Ma.V(Ma.U())), c,
    NormV(xl), Vi.DigE(xl), yl, yh, rl, sh, w, fs, fe, fm, NormE(xl),
    R.some(U32.sub(Vi.DigE(xl), sh), NormE(xl), norm.e.eq(xl, sh, hsh)),
  next(sh)))))))))

def run.digits.all.xl(-P: R.End() -> Data, +o: St.Frame, +m: Mm.Buffers, +c: Sh.Code, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32,
  next: @+u2: U32 -> P(R.Run(c, 0, 0, St.V(o, NormV(xl), NormE(xl), yl, yh, rl, u2, w, fs, fe, fm), m))) ->
  P(R.Run(Ma.Digits.all(Ma.XL(), Ma.XHi(), c), 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m)):
  run.digits.all.xl.of(P, o, m, c, xl, xh, yl, yh, rl, u, w, fs, fe, fm, U32.sub(24, Le.Len(Vi.DigV(xl))), {==}, next)

def run.digits.all.yl.of(-P: R.End() -> Data, +o: St.Frame, +m: Mm.Buffers, +c: Sh.Code, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32,
  +sh: U32, +hsh: {U32.sub(24, Le.Len(Vi.DigV(yl))) == sh : U32},
  next: @+u2: U32 -> P(R.Run(c, 0, 0, St.V(o, xl, xh, NormV(yl), NormE(yl), rl, u2, w, fs, fe, fm), m))) ->
  P(R.Run(Ma.Digits.all(Ma.YL(), Ma.YHi(), c), 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m)):
  code.eq(P,
    Ma.Let(Ma.YHi(), Ma.And(Ma.Shr(Ma.V(Ma.YL()), 23), Ma.K(255)),
      Ma.Let(Ma.YL(), Ma.Join(Ma.And(Ma.V(Ma.YL()), Ma.K(8388607)), Ma.Shl(Ma.Ne(Ma.V(Ma.YHi()), Ma.K(0)), 23)),
        Ma.Let(Ma.YHi(), Ma.Or1(Ma.V(Ma.YHi())),
          Ma.Length(Ma.YL(), Ma.Let(Ma.U(), Ma.Sub(Ma.K(24), Ma.V(Ma.U())),
            Ma.Let(Ma.YL(), Ma.Shift(Sh.Bin.shl{}, Ma.V(Ma.YL()), Ma.V(Ma.U())),
              Ma.Let(Ma.YHi(), Ma.Sub(Ma.V(Ma.YHi()), Ma.V(Ma.U())), c))))))),
    Ma.Digits.all(Ma.YL(), Ma.YHi(), c), St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, {==},
  set.yh(P, o, m, Ma.And(Ma.Shr(Ma.V(Ma.YL()), 23), Ma.K(255)),
    Ma.Let(Ma.YL(), Ma.Join(Ma.And(Ma.V(Ma.YL()), Ma.K(8388607)), Ma.Shl(Ma.Ne(Ma.V(Ma.YHi()), Ma.K(0)), 23)),
      Ma.Let(Ma.YHi(), Ma.Or1(Ma.V(Ma.YHi())),
        Ma.Length(Ma.YL(), Ma.Let(Ma.U(), Ma.Sub(Ma.K(24), Ma.V(Ma.U())),
          Ma.Let(Ma.YL(), Ma.Shift(Sh.Bin.shl{}, Ma.V(Ma.YL()), Ma.V(Ma.U())),
            Ma.Let(Ma.YHi(), Ma.Sub(Ma.V(Ma.YHi()), Ma.V(Ma.U())), c)))))),
    xl, xh, yl, yh, rl, u, w, fs, fe, fm, Vi.Field(yl), {==},
  set.yl(P, o, m, Ma.Join(Ma.And(Ma.V(Ma.YL()), Ma.K(8388607)), Ma.Shl(Ma.Ne(Ma.V(Ma.YHi()), Ma.K(0)), 23)),
    Ma.Let(Ma.YHi(), Ma.Or1(Ma.V(Ma.YHi())),
      Ma.Length(Ma.YL(), Ma.Let(Ma.U(), Ma.Sub(Ma.K(24), Ma.V(Ma.U())),
        Ma.Let(Ma.YL(), Ma.Shift(Sh.Bin.shl{}, Ma.V(Ma.YL()), Ma.V(Ma.U())),
          Ma.Let(Ma.YHi(), Ma.Sub(Ma.V(Ma.YHi()), Ma.V(Ma.U())), c))))),
    xl, xh, yl, Vi.Field(yl), rl, u, w, fs, fe, fm, Vi.DigV(yl), {==},
  set.yh(P, o, m, Ma.Or1(Ma.V(Ma.YHi())),
    Ma.Length(Ma.YL(), Ma.Let(Ma.U(), Ma.Sub(Ma.K(24), Ma.V(Ma.U())),
      Ma.Let(Ma.YL(), Ma.Shift(Sh.Bin.shl{}, Ma.V(Ma.YL()), Ma.V(Ma.U())),
        Ma.Let(Ma.YHi(), Ma.Sub(Ma.V(Ma.YHi()), Ma.V(Ma.U())), c)))),
    xl, xh, Vi.DigV(yl), Vi.Field(yl), rl, u, w, fs, fe, fm, Vi.DigE(yl), {==},
  Rr.length.yl(P, o, m,
    Ma.Let(Ma.U(), Ma.Sub(Ma.K(24), Ma.V(Ma.U())),
      Ma.Let(Ma.YL(), Ma.Shift(Sh.Bin.shl{}, Ma.V(Ma.YL()), Ma.V(Ma.U())),
        Ma.Let(Ma.YHi(), Ma.Sub(Ma.V(Ma.YHi()), Ma.V(Ma.U())), c))),
    xl, xh, Vi.DigV(yl), Vi.DigE(yl), rl, u, w, fs, fe, fm,
  set.u(P, o, m, Ma.Sub(Ma.K(24), Ma.V(Ma.U())),
    Ma.Let(Ma.YL(), Ma.Shift(Sh.Bin.shl{}, Ma.V(Ma.YL()), Ma.V(Ma.U())),
      Ma.Let(Ma.YHi(), Ma.Sub(Ma.V(Ma.YHi()), Ma.V(Ma.U())), c)),
    xl, xh, Vi.DigV(yl), Vi.DigE(yl), rl, Le.Len(Vi.DigV(yl)), w, fs, fe, fm, sh,
    R.some(U32.sub(24, Le.Len(Vi.DigV(yl))), sh, hsh),
  set.yl(P, o, m, Ma.Shift(Sh.Bin.shl{}, Ma.V(Ma.YL()), Ma.V(Ma.U())),
    Ma.Let(Ma.YHi(), Ma.Sub(Ma.V(Ma.YHi()), Ma.V(Ma.U())), c),
    xl, xh, Vi.DigV(yl), Vi.DigE(yl), rl, sh, w, fs, fe, fm, NormV(yl),
    R.bin(Sh.Bin.shl{}, Ma.V(Ma.YL()), Ma.And(Ma.V(Ma.U()), Ma.K(31)),
      St.V(o, xl, xh, Vi.DigV(yl), Vi.DigE(yl), rl, sh, w, fs, fe, fm), m,
      Vi.DigV(yl), U32.and(sh, 31), NormV(yl), {==}, {==},
      Equal.trans(Maybe<&2, U32>, Me.Bin.eval(Sh.Bin.shl{}, Vi.DigV(yl), U32.and(sh, 31)), Some{O.Left(Vi.DigV(yl), Wo.Bits(sh))}, Some{NormV(yl)},
        Wo.shl(Vi.DigV(yl), sh), R.some(O.Left(Vi.DigV(yl), Wo.Bits(sh)), NormV(yl), norm.v.eq(yl, sh, hsh)))),
  set.yh(P, o, m, Ma.Sub(Ma.V(Ma.YHi()), Ma.V(Ma.U())), c,
    xl, xh, NormV(yl), Vi.DigE(yl), rl, sh, w, fs, fe, fm, NormE(yl),
    R.some(U32.sub(Vi.DigE(yl), sh), NormE(yl), norm.e.eq(yl, sh, hsh)),
  next(sh)))))))))

def run.digits.all.yl(-P: R.End() -> Data, +o: St.Frame, +m: Mm.Buffers, +c: Sh.Code, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32,
  next: @+u2: U32 -> P(R.Run(c, 0, 0, St.V(o, xl, xh, NormV(yl), NormE(yl), rl, u2, w, fs, fe, fm), m))) ->
  P(R.Run(Ma.Digits.all(Ma.YL(), Ma.YHi(), c), 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m)):
  run.digits.all.yl.of(P, o, m, c, xl, xh, yl, yh, rl, u, w, fs, fe, fm, U32.sub(24, Le.Len(Vi.DigV(yl))), {==}, next)

def run.next0.of(-P: R.End() -> Data, +o: St.Frame, +m: Mm.Buffers, +c: Sh.Code,
  +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32,
  +u1: U32, +fm1: U32, +x1: U32,
  hu1: {O.Left(xl, 0n) == u1 : U32},
  hfm1: {U32.add(O.Left(fm, 0n), U32.div(u1, yl)) == fm1 : U32},
  hx1: {U32.mod(u1, yl) == x1 : U32},
  +hb: {U32.is_eq(yl, 0) == False{} : Bool},
  next: P(R.Run(c, 0, 0, St.V(o, x1, xh, yl, yh, rl, u1, w, fs, fe, fm1), m))) ->
  P(R.Run(Ma.Digits.next(0, c), 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m)):
  code.eq(P,
    Ma.Let(Ma.U(), Ma.Shl(Ma.X(), 0),
      Ma.Let(Ma.FM(), Ma.Add(Ma.Shl(Ma.V(Ma.FM()), 0), Ma.Div(Ma.V(Ma.U()), Ma.Y())),
        Ma.Let(Ma.XL(), Ma.Mod(Ma.V(Ma.U()), Ma.Y()), c))),
    Ma.Digits.next(0, c), St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, {==},
  set.u(P, o, m, Ma.Shl(Ma.X(), 0),
    Ma.Let(Ma.FM(), Ma.Add(Ma.Shl(Ma.V(Ma.FM()), 0), Ma.Div(Ma.V(Ma.U()), Ma.Y())),
      Ma.Let(Ma.XL(), Ma.Mod(Ma.V(Ma.U()), Ma.Y()), c)),
    xl, xh, yl, yh, rl, u, w, fs, fe, fm, u1, R.some(O.Left(xl, 0n), u1, hu1),
  set.fm(P, o, m, Ma.Add(Ma.Shl(Ma.V(Ma.FM()), 0), Ma.Div(Ma.V(Ma.U()), Ma.Y())),
    Ma.Let(Ma.XL(), Ma.Mod(Ma.V(Ma.U()), Ma.Y()), c),
    xl, xh, yl, yh, rl, u1, w, fs, fe, fm, fm1,
    R.bin(Sh.Bin.add{}, Ma.Shl(Ma.V(Ma.FM()), 0), Ma.Div(Ma.V(Ma.U()), Ma.Y()),
      St.V(o, xl, xh, yl, yh, rl, u1, w, fs, fe, fm), m, O.Left(fm, 0n), U32.div(u1, yl), fm1, {==},
      R.bin(Sh.Bin.div{}, Ma.V(Ma.U()), Ma.Y(), St.V(o, xl, xh, yl, yh, rl, u1, w, fs, fe, fm), m, u1, yl, U32.div(u1, yl), {==}, {==}, Wo.quot(u1, yl, hb)),
      R.some(U32.add(O.Left(fm, 0n), U32.div(u1, yl)), fm1, hfm1)),
  set.xl(P, o, m, Ma.Mod(Ma.V(Ma.U()), Ma.Y()), c,
    xl, xh, yl, yh, rl, u1, w, fs, fe, fm1, x1,
    R.bin(Sh.Bin.mod{}, Ma.V(Ma.U()), Ma.Y(), St.V(o, xl, xh, yl, yh, rl, u1, w, fs, fe, fm1), m, u1, yl, x1, {==}, {==},
      Equal.trans(Maybe<&2, U32>, Me.Bin.eval(Sh.Bin.mod{}, u1, yl), Some{U32.mod(u1, yl)}, Some{x1},
        Wo.rest(u1, yl, hb), R.some(U32.mod(u1, yl), x1, hx1))),
  next))))

def run.next0(-P: R.End() -> Data, +o: St.Frame, +m: Mm.Buffers, +c: Sh.Code, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32,
  +hb: {U32.is_eq(yl, 0) == False{} : Bool},
  next: P(R.Run(c, 0, 0, St.V(o, StepR(0n, xl, yl), xh, yl, yh, rl, O.Left(xl, 0n), w, fs, fe, StepQ(0n, fm, xl, yl)), m))) ->
  P(R.Run(Ma.Digits.next(0, c), 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m)):
  run.next0.of(P, o, m, c, xl, xh, yl, yh, rl, u, w, fs, fe, fm, O.Left(xl, 0n), StepQ(0n, fm, xl, yl), StepR(0n, xl, yl), {==}, {==}, {==}, hb, next)

def run.next8.of(-P: R.End() -> Data, +o: St.Frame, +m: Mm.Buffers, +c: Sh.Code,
  +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32,
  +u1: U32, +fm1: U32, +x1: U32,
  hu1: {O.Left(xl, 8n) == u1 : U32},
  hfm1: {U32.add(O.Left(fm, 8n), U32.div(u1, yl)) == fm1 : U32},
  hx1: {U32.mod(u1, yl) == x1 : U32},
  +hb: {U32.is_eq(yl, 0) == False{} : Bool},
  next: P(R.Run(c, 0, 0, St.V(o, x1, xh, yl, yh, rl, u1, w, fs, fe, fm1), m))) ->
  P(R.Run(Ma.Digits.next(8, c), 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m)):
  code.eq(P,
    Ma.Let(Ma.U(), Ma.Shl(Ma.X(), 8),
      Ma.Let(Ma.FM(), Ma.Add(Ma.Shl(Ma.V(Ma.FM()), 8), Ma.Div(Ma.V(Ma.U()), Ma.Y())),
        Ma.Let(Ma.XL(), Ma.Mod(Ma.V(Ma.U()), Ma.Y()), c))),
    Ma.Digits.next(8, c), St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, {==},
  set.u(P, o, m, Ma.Shl(Ma.X(), 8),
    Ma.Let(Ma.FM(), Ma.Add(Ma.Shl(Ma.V(Ma.FM()), 8), Ma.Div(Ma.V(Ma.U()), Ma.Y())),
      Ma.Let(Ma.XL(), Ma.Mod(Ma.V(Ma.U()), Ma.Y()), c)),
    xl, xh, yl, yh, rl, u, w, fs, fe, fm, u1, R.some(O.Left(xl, 8n), u1, hu1),
  set.fm(P, o, m, Ma.Add(Ma.Shl(Ma.V(Ma.FM()), 8), Ma.Div(Ma.V(Ma.U()), Ma.Y())),
    Ma.Let(Ma.XL(), Ma.Mod(Ma.V(Ma.U()), Ma.Y()), c),
    xl, xh, yl, yh, rl, u1, w, fs, fe, fm, fm1,
    R.bin(Sh.Bin.add{}, Ma.Shl(Ma.V(Ma.FM()), 8), Ma.Div(Ma.V(Ma.U()), Ma.Y()),
      St.V(o, xl, xh, yl, yh, rl, u1, w, fs, fe, fm), m, O.Left(fm, 8n), U32.div(u1, yl), fm1, {==},
      R.bin(Sh.Bin.div{}, Ma.V(Ma.U()), Ma.Y(), St.V(o, xl, xh, yl, yh, rl, u1, w, fs, fe, fm), m, u1, yl, U32.div(u1, yl), {==}, {==}, Wo.quot(u1, yl, hb)),
      R.some(U32.add(O.Left(fm, 8n), U32.div(u1, yl)), fm1, hfm1)),
  set.xl(P, o, m, Ma.Mod(Ma.V(Ma.U()), Ma.Y()), c,
    xl, xh, yl, yh, rl, u1, w, fs, fe, fm1, x1,
    R.bin(Sh.Bin.mod{}, Ma.V(Ma.U()), Ma.Y(), St.V(o, xl, xh, yl, yh, rl, u1, w, fs, fe, fm1), m, u1, yl, x1, {==}, {==},
      Equal.trans(Maybe<&2, U32>, Me.Bin.eval(Sh.Bin.mod{}, u1, yl), Some{U32.mod(u1, yl)}, Some{x1},
        Wo.rest(u1, yl, hb), R.some(U32.mod(u1, yl), x1, hx1))),
  next))))

def run.next8(-P: R.End() -> Data, +o: St.Frame, +m: Mm.Buffers, +c: Sh.Code, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32,
  +hb: {U32.is_eq(yl, 0) == False{} : Bool},
  next: P(R.Run(c, 0, 0, St.V(o, StepR(8n, xl, yl), xh, yl, yh, rl, O.Left(xl, 8n), w, fs, fe, StepQ(8n, fm, xl, yl)), m))) ->
  P(R.Run(Ma.Digits.next(8, c), 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m)):
  run.next8.of(P, o, m, c, xl, xh, yl, yh, rl, u, w, fs, fe, fm, O.Left(xl, 8n), StepQ(8n, fm, xl, yl), StepR(8n, xl, yl), {==}, {==}, {==}, hb, next)

def run.next2.of(-P: R.End() -> Data, +o: St.Frame, +m: Mm.Buffers, +c: Sh.Code,
  +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32,
  +u1: U32, +fm1: U32, +x1: U32,
  hu1: {O.Left(xl, 2n) == u1 : U32},
  hfm1: {U32.add(O.Left(fm, 2n), U32.div(u1, yl)) == fm1 : U32},
  hx1: {U32.mod(u1, yl) == x1 : U32},
  +hb: {U32.is_eq(yl, 0) == False{} : Bool},
  next: P(R.Run(c, 0, 0, St.V(o, x1, xh, yl, yh, rl, u1, w, fs, fe, fm1), m))) ->
  P(R.Run(Ma.Digits.next(2, c), 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m)):
  code.eq(P,
    Ma.Let(Ma.U(), Ma.Shl(Ma.X(), 2),
      Ma.Let(Ma.FM(), Ma.Add(Ma.Shl(Ma.V(Ma.FM()), 2), Ma.Div(Ma.V(Ma.U()), Ma.Y())),
        Ma.Let(Ma.XL(), Ma.Mod(Ma.V(Ma.U()), Ma.Y()), c))),
    Ma.Digits.next(2, c), St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, {==},
  set.u(P, o, m, Ma.Shl(Ma.X(), 2),
    Ma.Let(Ma.FM(), Ma.Add(Ma.Shl(Ma.V(Ma.FM()), 2), Ma.Div(Ma.V(Ma.U()), Ma.Y())),
      Ma.Let(Ma.XL(), Ma.Mod(Ma.V(Ma.U()), Ma.Y()), c)),
    xl, xh, yl, yh, rl, u, w, fs, fe, fm, u1, R.some(O.Left(xl, 2n), u1, hu1),
  set.fm(P, o, m, Ma.Add(Ma.Shl(Ma.V(Ma.FM()), 2), Ma.Div(Ma.V(Ma.U()), Ma.Y())),
    Ma.Let(Ma.XL(), Ma.Mod(Ma.V(Ma.U()), Ma.Y()), c),
    xl, xh, yl, yh, rl, u1, w, fs, fe, fm, fm1,
    R.bin(Sh.Bin.add{}, Ma.Shl(Ma.V(Ma.FM()), 2), Ma.Div(Ma.V(Ma.U()), Ma.Y()),
      St.V(o, xl, xh, yl, yh, rl, u1, w, fs, fe, fm), m, O.Left(fm, 2n), U32.div(u1, yl), fm1, {==},
      R.bin(Sh.Bin.div{}, Ma.V(Ma.U()), Ma.Y(), St.V(o, xl, xh, yl, yh, rl, u1, w, fs, fe, fm), m, u1, yl, U32.div(u1, yl), {==}, {==}, Wo.quot(u1, yl, hb)),
      R.some(U32.add(O.Left(fm, 2n), U32.div(u1, yl)), fm1, hfm1)),
  set.xl(P, o, m, Ma.Mod(Ma.V(Ma.U()), Ma.Y()), c,
    xl, xh, yl, yh, rl, u1, w, fs, fe, fm1, x1,
    R.bin(Sh.Bin.mod{}, Ma.V(Ma.U()), Ma.Y(), St.V(o, xl, xh, yl, yh, rl, u1, w, fs, fe, fm1), m, u1, yl, x1, {==}, {==},
      Equal.trans(Maybe<&2, U32>, Me.Bin.eval(Sh.Bin.mod{}, u1, yl), Some{U32.mod(u1, yl)}, Some{x1},
        Wo.rest(u1, yl, hb), R.some(U32.mod(u1, yl), x1, hx1))),
  next))))

def run.next2(-P: R.End() -> Data, +o: St.Frame, +m: Mm.Buffers, +c: Sh.Code, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32,
  +hb: {U32.is_eq(yl, 0) == False{} : Bool},
  next: P(R.Run(c, 0, 0, St.V(o, StepR(2n, xl, yl), xh, yl, yh, rl, O.Left(xl, 2n), w, fs, fe, StepQ(2n, fm, xl, yl)), m))) ->
  P(R.Run(Ma.Digits.next(2, c), 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m)):
  run.next2.of(P, o, m, c, xl, xh, yl, yh, rl, u, w, fs, fe, fm, O.Left(xl, 2n), StepQ(2n, fm, xl, yl), StepR(2n, xl, yl), {==}, {==}, {==}, hb, next)

def DivFM.s5(+fm5: U32, +x5: U32) -> U32:
  U32.or(fm5, Me.Bit(U32.is_ne(x5, 0)))

def DivFM.s4(+fm4: U32, +x4: U32, +b: U32) -> U32:
  DivFM.s5(StepQ(2n, fm4, x4, b), StepR(2n, x4, b))

def DivFM.s3(+fm3: U32, +x3: U32, +b: U32) -> U32:
  DivFM.s4(StepQ(8n, fm3, x3, b), StepR(8n, x3, b), b)

def DivFM.s2(+fm2: U32, +x2: U32, +b: U32) -> U32:
  DivFM.s3(StepQ(8n, fm2, x2, b), StepR(8n, x2, b), b)

def DivFM.s1(+fm1: U32, +x1: U32, +b: U32) -> U32:
  DivFM.s2(StepQ(8n, fm1, x1, b), StepR(8n, x1, b), b)

def div.fm.s1.eq(+a: U32, +b: U32) -> {DivFM.s1(StepQ(0n, 0, a, b), StepR(0n, a, b), b) == DivFM(a, b) : U32}:
  {==}

def run.digits.div.s5(-P: R.End() -> Data, +o: St.Frame, +m: Mm.Buffers,
  +x5: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u5: U32, +w: U32, +fs: U32, +fe: U32, +fm5: U32, +res: U32,
  hres: {DivFM.s5(fm5, x5) == res : U32},
  next: @+x0: U32 -> @+u0: U32 -> P(R.Run(Ma.End(), 0, 0, St.V(o, x0, xh, yl, yh, rl, u0, w, fs, DivFE(xh, yh), res), m))) ->
  P(R.Run(Ma.Let(Ma.FM(), Ma.Join(Ma.V(Ma.FM()), Ma.Ne(Ma.X(), Ma.K(0))), Ma.Let(Ma.FE(), Ma.Add(Ma.Sub(Ma.XH(), Ma.YH()), Ma.K(132)), Ma.End())),
    0, 0, St.V(o, x5, xh, yl, yh, rl, u5, w, fs, fe, fm5), m)):
  set.fm(P, o, m, Ma.Join(Ma.V(Ma.FM()), Ma.Ne(Ma.X(), Ma.K(0))),
    Ma.Let(Ma.FE(), Ma.Add(Ma.Sub(Ma.XH(), Ma.YH()), Ma.K(132)), Ma.End()),
    x5, xh, yl, yh, rl, u5, w, fs, fe, fm5, res, R.some(DivFM.s5(fm5, x5), res, hres),
  set.fe(P, o, m, Ma.Add(Ma.Sub(Ma.XH(), Ma.YH()), Ma.K(132)), Ma.End(),
    x5, xh, yl, yh, rl, u5, w, fs, fe, res, DivFE(xh, yh), {==},
  next(x5)(u5)))

def run.digits.div.s4(-P: R.End() -> Data, +o: St.Frame, +m: Mm.Buffers,
  +x4: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u4: U32, +w: U32, +fs: U32, +fe: U32, +fm4: U32, +res: U32,
  +hb: {U32.is_eq(yl, 0) == False{} : Bool},
  hres: {DivFM.s4(fm4, x4, yl) == res : U32},
  next: @+x0: U32 -> @+u0: U32 -> P(R.Run(Ma.End(), 0, 0, St.V(o, x0, xh, yl, yh, rl, u0, w, fs, DivFE(xh, yh), res), m))) ->
  P(R.Run(Ma.Digits.next(2, Ma.Let(Ma.FM(), Ma.Join(Ma.V(Ma.FM()), Ma.Ne(Ma.X(), Ma.K(0))), Ma.Let(Ma.FE(), Ma.Add(Ma.Sub(Ma.XH(), Ma.YH()), Ma.K(132)), Ma.End()))),
    0, 0, St.V(o, x4, xh, yl, yh, rl, u4, w, fs, fe, fm4), m)):
  run.next2(P, o, m, Ma.Let(Ma.FM(), Ma.Join(Ma.V(Ma.FM()), Ma.Ne(Ma.X(), Ma.K(0))), Ma.Let(Ma.FE(), Ma.Add(Ma.Sub(Ma.XH(), Ma.YH()), Ma.K(132)), Ma.End())),
    x4, xh, yl, yh, rl, u4, w, fs, fe, fm4, hb,
    run.digits.div.s5(P, o, m, StepR(2n, x4, yl), xh, yl, yh, rl, O.Left(x4, 2n), w, fs, fe, StepQ(2n, fm4, x4, yl), res, hres, next))

def run.digits.div.s3(-P: R.End() -> Data, +o: St.Frame, +m: Mm.Buffers,
  +x3: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u3: U32, +w: U32, +fs: U32, +fe: U32, +fm3: U32, +res: U32,
  +hb: {U32.is_eq(yl, 0) == False{} : Bool},
  hres: {DivFM.s3(fm3, x3, yl) == res : U32},
  next: @+x0: U32 -> @+u0: U32 -> P(R.Run(Ma.End(), 0, 0, St.V(o, x0, xh, yl, yh, rl, u0, w, fs, DivFE(xh, yh), res), m))) ->
  P(R.Run(Ma.Digits.next(8, Ma.Digits.next(2, Ma.Let(Ma.FM(), Ma.Join(Ma.V(Ma.FM()), Ma.Ne(Ma.X(), Ma.K(0))), Ma.Let(Ma.FE(), Ma.Add(Ma.Sub(Ma.XH(), Ma.YH()), Ma.K(132)), Ma.End())))),
    0, 0, St.V(o, x3, xh, yl, yh, rl, u3, w, fs, fe, fm3), m)):
  run.next8(P, o, m, Ma.Digits.next(2, Ma.Let(Ma.FM(), Ma.Join(Ma.V(Ma.FM()), Ma.Ne(Ma.X(), Ma.K(0))), Ma.Let(Ma.FE(), Ma.Add(Ma.Sub(Ma.XH(), Ma.YH()), Ma.K(132)), Ma.End()))),
    x3, xh, yl, yh, rl, u3, w, fs, fe, fm3, hb,
    run.digits.div.s4(P, o, m, StepR(8n, x3, yl), xh, yl, yh, rl, O.Left(x3, 8n), w, fs, fe, StepQ(8n, fm3, x3, yl), res, hb, hres, next))

def run.digits.div.s2(-P: R.End() -> Data, +o: St.Frame, +m: Mm.Buffers,
  +x2: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u2: U32, +w: U32, +fs: U32, +fe: U32, +fm2: U32, +res: U32,
  +hb: {U32.is_eq(yl, 0) == False{} : Bool},
  hres: {DivFM.s2(fm2, x2, yl) == res : U32},
  next: @+x0: U32 -> @+u0: U32 -> P(R.Run(Ma.End(), 0, 0, St.V(o, x0, xh, yl, yh, rl, u0, w, fs, DivFE(xh, yh), res), m))) ->
  P(R.Run(Ma.Digits.next(8, Ma.Digits.next(8, Ma.Digits.next(2, Ma.Let(Ma.FM(), Ma.Join(Ma.V(Ma.FM()), Ma.Ne(Ma.X(), Ma.K(0))), Ma.Let(Ma.FE(), Ma.Add(Ma.Sub(Ma.XH(), Ma.YH()), Ma.K(132)), Ma.End()))))),
    0, 0, St.V(o, x2, xh, yl, yh, rl, u2, w, fs, fe, fm2), m)):
  run.next8(P, o, m, Ma.Digits.next(8, Ma.Digits.next(2, Ma.Let(Ma.FM(), Ma.Join(Ma.V(Ma.FM()), Ma.Ne(Ma.X(), Ma.K(0))), Ma.Let(Ma.FE(), Ma.Add(Ma.Sub(Ma.XH(), Ma.YH()), Ma.K(132)), Ma.End())))),
    x2, xh, yl, yh, rl, u2, w, fs, fe, fm2, hb,
    run.digits.div.s3(P, o, m, StepR(8n, x2, yl), xh, yl, yh, rl, O.Left(x2, 8n), w, fs, fe, StepQ(8n, fm2, x2, yl), res, hb, hres, next))

def run.digits.div.s1(-P: R.End() -> Data, +o: St.Frame, +m: Mm.Buffers,
  +x1: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u1: U32, +w: U32, +fs: U32, +fe: U32, +fm1: U32, +res: U32,
  +hb: {U32.is_eq(yl, 0) == False{} : Bool},
  hres: {DivFM.s1(fm1, x1, yl) == res : U32},
  next: @+x0: U32 -> @+u0: U32 -> P(R.Run(Ma.End(), 0, 0, St.V(o, x0, xh, yl, yh, rl, u0, w, fs, DivFE(xh, yh), res), m))) ->
  P(R.Run(Ma.Digits.next(8, Ma.Digits.next(8, Ma.Digits.next(8, Ma.Digits.next(2, Ma.Let(Ma.FM(), Ma.Join(Ma.V(Ma.FM()), Ma.Ne(Ma.X(), Ma.K(0))), Ma.Let(Ma.FE(), Ma.Add(Ma.Sub(Ma.XH(), Ma.YH()), Ma.K(132)), Ma.End())))))),
    0, 0, St.V(o, x1, xh, yl, yh, rl, u1, w, fs, fe, fm1), m)):
  run.next8(P, o, m, Ma.Digits.next(8, Ma.Digits.next(8, Ma.Digits.next(2, Ma.Let(Ma.FM(), Ma.Join(Ma.V(Ma.FM()), Ma.Ne(Ma.X(), Ma.K(0))), Ma.Let(Ma.FE(), Ma.Add(Ma.Sub(Ma.XH(), Ma.YH()), Ma.K(132)), Ma.End()))))),
    x1, xh, yl, yh, rl, u1, w, fs, fe, fm1, hb,
    run.digits.div.s2(P, o, m, StepR(8n, x1, yl), xh, yl, yh, rl, O.Left(x1, 8n), w, fs, fe, StepQ(8n, fm1, x1, yl), res, hb, hres, next))

def run.digits.div(-P: R.End() -> Data, +o: St.Frame, +m: Mm.Buffers, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32,
  +hb: {U32.is_eq(yl, 0) == False{} : Bool},
  next: @+x5: U32 -> @+u5: U32 -> P(R.Run(Ma.End(), 0, 0, St.V(o, x5, xh, yl, yh, rl, u5, w, fs, DivFE(xh, yh), DivFM(xl, yl)), m))) ->
  P(R.Run(Ma.Digits.div(), 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m)):
  code.eq(P,
    Ma.Let(Ma.FM(), Ma.K(0), Ma.Digits.next(0, Ma.Digits.next(8, Ma.Digits.next(8, Ma.Digits.next(8, Ma.Digits.next(2, Ma.Let(Ma.FM(), Ma.Join(Ma.V(Ma.FM()), Ma.Ne(Ma.X(), Ma.K(0))), Ma.Let(Ma.FE(), Ma.Add(Ma.Sub(Ma.XH(), Ma.YH()), Ma.K(132)), Ma.End())))))))),
    Ma.Digits.div(), St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, {==},
  set.fm(P, o, m, Ma.K(0), Ma.Digits.next(0, Ma.Digits.next(8, Ma.Digits.next(8, Ma.Digits.next(8, Ma.Digits.next(2, Ma.Let(Ma.FM(), Ma.Join(Ma.V(Ma.FM()), Ma.Ne(Ma.X(), Ma.K(0))), Ma.Let(Ma.FE(), Ma.Add(Ma.Sub(Ma.XH(), Ma.YH()), Ma.K(132)), Ma.End()))))))),
    xl, xh, yl, yh, rl, u, w, fs, fe, fm, 0, {==},
  run.next0(P, o, m, Ma.Digits.next(8, Ma.Digits.next(8, Ma.Digits.next(8, Ma.Digits.next(2, Ma.Let(Ma.FM(), Ma.Join(Ma.V(Ma.FM()), Ma.Ne(Ma.X(), Ma.K(0))), Ma.Let(Ma.FE(), Ma.Add(Ma.Sub(Ma.XH(), Ma.YH()), Ma.K(132)), Ma.End())))))),
    xl, xh, yl, yh, rl, u, w, fs, fe, 0, hb,
  run.digits.div.s1(P, o, m, StepR(0n, xl, yl), xh, yl, yh, rl, O.Left(xl, 0n), w, fs, fe, StepQ(0n, 0, xl, yl), DivFM(xl, yl), hb, div.fm.s1.eq(xl, yl), next))))

def code74.is(+o: St.Frame, +m: Mm.Buffers, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32, hc: {St.Frame.code(o) == 74 : U32}) ->
  R.Is(Ma.Eq(Ma.V(Ma.Code()), Ma.K(74)), St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, 1):
  %Equal.sym(U32, St.Frame.code(o), 74, hc) : {Some{Me.Bit(U32.is_eq(_, 74))} == Some{1} : Maybe<&2, U32>}
  {==}

def div.pick.eq(+xl: U32, +yl: U32, +fs1: U32, +ax: U32, +ay0: U32, +ay: U32,
  hfs: {SignOf(xl, yl) == fs1 : U32}, hax: {Vi.Abs(xl) == ax : U32},
  hay0: {Vi.Abs(yl) == ay0 : U32}, hay: {Swap(ay0) == ay : U32}) ->
  {Bool.pick(U32, U32.is_ne(CondNan(ax, ay), 0), 2143289344,
    Bool.pick(U32, U32.is_ne(CondInf(ax, ay), 0), Ro.Round(fs1, 1000, 1),
      Bool.pick(U32, U32.is_ne(CondNum(ax, ay), 0),
        Ro.Round(fs1, DivFE(NormE(ax), NormE(ay)), DivFM(NormV(ax), NormV(ay))), fs1))) == Div(xl, yl) : U32}:
  %hfs : {Bool.pick(U32, U32.is_ne(CondNan(ax, ay), 0), 2143289344,
    Bool.pick(U32, U32.is_ne(CondInf(ax, ay), 0), Ro.Round(_, 1000, 1),
      Bool.pick(U32, U32.is_ne(CondNum(ax, ay), 0),
        Ro.Round(_, DivFE(NormE(ax), NormE(ay)), DivFM(NormV(ax), NormV(ay))), _))) == Div(xl, yl) : U32}
  %hax : {Bool.pick(U32, U32.is_ne(CondNan(_, ay), 0), 2143289344,
    Bool.pick(U32, U32.is_ne(CondInf(_, ay), 0), Ro.Round(SignOf(xl, yl), 1000, 1),
      Bool.pick(U32, U32.is_ne(CondNum(_, ay), 0),
        Ro.Round(SignOf(xl, yl), DivFE(NormE(_), NormE(ay)), DivFM(NormV(_), NormV(ay))), SignOf(xl, yl)))) == Div(xl, yl) : U32}
  %hay : {Bool.pick(U32, U32.is_ne(CondNan(Vi.Abs(xl), _), 0), 2143289344,
    Bool.pick(U32, U32.is_ne(CondInf(Vi.Abs(xl), _), 0), Ro.Round(SignOf(xl, yl), 1000, 1),
      Bool.pick(U32, U32.is_ne(CondNum(Vi.Abs(xl), _), 0),
        Ro.Round(SignOf(xl, yl), DivFE(NormE(Vi.Abs(xl)), NormE(_)), DivFM(NormV(Vi.Abs(xl)), NormV(_))), SignOf(xl, yl)))) == Div(xl, yl) : U32}
  %hay0 : {Bool.pick(U32, U32.is_ne(CondNan(Vi.Abs(xl), Swap(_)), 0), 2143289344,
    Bool.pick(U32, U32.is_ne(CondInf(Vi.Abs(xl), Swap(_)), 0), Ro.Round(SignOf(xl, yl), 1000, 1),
      Bool.pick(U32, U32.is_ne(CondNum(Vi.Abs(xl), Swap(_)), 0),
        Ro.Round(SignOf(xl, yl), DivFE(NormE(Vi.Abs(xl)), NormE(Swap(_))), DivFM(NormV(Vi.Abs(xl)), NormV(Swap(_)))), SignOf(xl, yl)))) == Div(xl, yl) : U32}
  {==}

def run.nz.yes.of(+o: St.Frame, +m: Mm.Buffers,
  +xv: U32, +xe: U32, +yv: U32, +ye: U32, +rl: U32, +u: U32, +w: U32, +fs1: U32, +fe: U32, +fm: U32, +r: U32,
  +hc: {St.Frame.code(o) == 74 : U32},
  +hb: {U32.is_eq(yv, 0) == False{} : Bool},
  +e: {Ro.Round(fs1, DivFE(xe, ye), DivFM(xv, yv)) == r : U32}) ->
  St.Ends(o, m, r, R.Then(R.Then(R.Then(R.Run(Sh.Code.if{Ma.Eq(Ma.V(Ma.Code()), Ma.K(74)), Ma.Digits.div(), Ma.Digits.mul(), Ma.Float.round()},
    0, 0, St.V(o, xv, xe, yv, ye, rl, u, w, fs1, fe, fm), m), Ma.End(), 0, 0), Ma.End(), 0, 0), Ma.End(), 0, 0)):
  R.if.yes(e3 => St.Ends(o, m, r, R.Then(R.Then(R.Then(e3, Ma.End(), 0, 0), Ma.End(), 0, 0), Ma.End(), 0, 0)),
    Ma.Eq(Ma.V(Ma.Code()), Ma.K(74)), Ma.Digits.div(), Ma.Digits.mul(), Ma.Float.round(), 0, 0,
    St.V(o, xv, xe, yv, ye, rl, u, w, fs1, fe, fm), m, 1,
    code74.is(o, m, xv, xe, yv, ye, rl, u, w, fs1, fe, fm, hc), {==},
  run.digits.div(e4 => St.Ends(o, m, r, R.Then(R.Then(R.Then(R.Then(e4, Ma.Float.round(), 0, 0), Ma.End(), 0, 0), Ma.End(), 0, 0), Ma.End(), 0, 0)),
    o, m, xv, xe, yv, ye, rl, u, w, fs1, fe, fm, hb, +x5 => +u5 =>
  St.after(e4 => St.Ends(o, m, r, R.Then(R.Then(R.Then(e4, Ma.End(), 0, 0), Ma.End(), 0, 0), Ma.End(), 0, 0)),
    o, m, r, R.Run(Ma.Float.round(), 0, 0, St.V(o, x5, xe, yv, ye, rl, u5, w, fs1, DivFE(xe, ye), DivFM(xv, yv)), m),
    Rr.round(o, m, x5, xe, yv, ye, rl, u5, w, fs1, DivFE(xe, ye), DivFM(xv, yv), r, e),
    +xl2 => +xh2 => +yl2 => +yh2 => +u2 => +w2 => +fs2 => +fe2 => +fm2 =>
      St.ends(o, m, xl2, xh2, yl2, yh2, r, u2, w2, fs2, fe2, fm2, r, {==}))))

def run.nz.yes(+o: St.Frame, +m: Mm.Buffers,
  +ax: U32, +xh: U32, +ay: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs1: U32, +fe: U32, +fm: U32, +r: U32,
  +hc: {St.Frame.code(o) == 74 : U32},
  +hb: {U32.is_eq(NormV(ay), 0) == False{} : Bool},
  +e: {Ro.Round(fs1, DivFE(NormE(ax), NormE(ay)), DivFM(NormV(ax), NormV(ay))) == r : U32}) ->
  St.Ends(o, m, r, R.Then(R.Then(R.Then(R.Run(C.nz.body(), 0, 0, St.V(o, ax, xh, ay, yh, rl, u, w, fs1, fe, fm), m), Ma.End(), 0, 0), Ma.End(), 0, 0), Ma.End(), 0, 0)):
  code.eq(e3 => St.Ends(o, m, r, R.Then(R.Then(R.Then(e3, Ma.End(), 0, 0), Ma.End(), 0, 0), Ma.End(), 0, 0)),
    Ma.Digits.all(Ma.XL(), Ma.XHi(), Ma.Digits.all(Ma.YL(), Ma.YHi(), Sh.Code.if{Ma.Eq(Ma.V(Ma.Code()), Ma.K(74)), Ma.Digits.div(), Ma.Digits.mul(), Ma.Float.round()})),
    C.nz.body(), St.V(o, ax, xh, ay, yh, rl, u, w, fs1, fe, fm), m, {==},
  run.digits.all.xl(e3 => St.Ends(o, m, r, R.Then(R.Then(R.Then(e3, Ma.End(), 0, 0), Ma.End(), 0, 0), Ma.End(), 0, 0)),
    o, m, Ma.Digits.all(Ma.YL(), Ma.YHi(), Sh.Code.if{Ma.Eq(Ma.V(Ma.Code()), Ma.K(74)), Ma.Digits.div(), Ma.Digits.mul(), Ma.Float.round()}),
    ax, xh, ay, yh, rl, u, w, fs1, fe, fm, +u3 =>
  run.digits.all.yl(e3 => St.Ends(o, m, r, R.Then(R.Then(R.Then(e3, Ma.End(), 0, 0), Ma.End(), 0, 0), Ma.End(), 0, 0)),
    o, m, Sh.Code.if{Ma.Eq(Ma.V(Ma.Code()), Ma.K(74)), Ma.Digits.div(), Ma.Digits.mul(), Ma.Float.round()},
    NormV(ax), NormE(ax), ay, yh, rl, u3, w, fs1, fe, fm, +u4 =>
  run.nz.yes.of(o, m, NormV(ax), NormE(ax), NormV(ay), NormE(ay), rl, u4, w, fs1, fe, fm, r, hc, hb, e))))

def run.nz(+o: St.Frame, +m: Mm.Buffers,
  +ax: U32, +xh: U32, +ay: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs1: U32, +fe: U32, +fm: U32, +r: U32,
  +hpos: {Vi.Abs(ay) == ay : U32},
  +y0: {U32.is_ne(CondNan(ax, ay), 0) == False{} : Bool},
  +y1: {U32.is_ne(CondInf(ax, ay), 0) == False{} : Bool},
  +hc: {St.Frame.code(o) == 74 : U32},
  +e: {Bool.pick(U32, U32.is_ne(CondNum(ax, ay), 0), Ro.Round(fs1, DivFE(NormE(ax), NormE(ay)), DivFM(NormV(ax), NormV(ay))), fs1) == r : U32}) ->
  St.Ends(o, m, r, R.Then(R.Then(R.Run(C.if.nz(), 0, 0, St.V(o, ax, xh, ay, yh, rl, u, w, fs1, fe, fm), m), Ma.End(), 0, 0), Ma.End(), 0, 0)):
  code.eq(e2 => St.Ends(o, m, r, R.Then(R.Then(e2, Ma.End(), 0, 0), Ma.End(), 0, 0)),
    Sh.Code.if{Ma.And(Ma.Ne(Ma.X(), Ma.K(0)), Ma.Ne(Ma.Y(), Ma.K(0))), C.nz.body(), Ma.Let(Ma.RL(), Ma.V(Ma.FS()), Ma.End()), Ma.End()},
    C.if.nz(), St.V(o, ax, xh, ay, yh, rl, u, w, fs1, fe, fm), m, {==},
  St.if.word(e2 => St.Ends(o, m, r, R.Then(R.Then(e2, Ma.End(), 0, 0), Ma.End(), 0, 0)),
    Ma.And(Ma.Ne(Ma.X(), Ma.K(0)), Ma.Ne(Ma.Y(), Ma.K(0))), C.nz.body(), Ma.Let(Ma.RL(), Ma.V(Ma.FS()), Ma.End()), Ma.End(),
    St.V(o, ax, xh, ay, yh, rl, u, w, fs1, fe, fm), m, CondNum(ax, ay), {==},
    +y2 =>
      run.nz.yes(o, m, ax, xh, ay, yh, rl, u, w, fs1, fe, fm, r, hc,
        norm.nz.from(ax, ay, hpos, y0, y1, y2),
        St.pick.yes(U32.is_ne(CondNum(ax, ay), 0), Ro.Round(fs1, DivFE(NormE(ax), NormE(ay)), DivFM(NormV(ax), NormV(ay))), fs1, r, y2, e)),
    +y2 =>
      set.rl(e3 => St.Ends(o, m, r, R.Then(R.Then(R.Then(e3, Ma.End(), 0, 0), Ma.End(), 0, 0), Ma.End(), 0, 0)), o, m,
        Ma.V(Ma.FS()), Ma.End(), ax, xh, ay, yh, rl, u, w, fs1, fe, fm, fs1, {==},
        St.ends(o, m, ax, xh, ay, yh, fs1, u, w, fs1, fe, fm, r,
          St.pick.no(U32.is_ne(CondNum(ax, ay), 0), Ro.Round(fs1, DivFE(NormE(ax), NormE(ay)), DivFM(NormV(ax), NormV(ay))), fs1, r, y2, e)))))

def run.inf.or(+o: St.Frame, +m: Mm.Buffers,
  +ax: U32, +xh: U32, +ay: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs1: U32, +fe: U32, +fm: U32, +r: U32,
  +hpos: {Vi.Abs(ay) == ay : U32},
  +y0: {U32.is_ne(CondNan(ax, ay), 0) == False{} : Bool},
  +hc: {St.Frame.code(o) == 74 : U32},
  +e: {Bool.pick(U32, U32.is_ne(CondInf(ax, ay), 0), Ro.Round(fs1, 1000, 1),
    Bool.pick(U32, U32.is_ne(CondNum(ax, ay), 0), Ro.Round(fs1, DivFE(NormE(ax), NormE(ay)), DivFM(NormV(ax), NormV(ay))), fs1)) == r : U32}) ->
  St.Ends(o, m, r, R.Then(R.Run(C.if.inf(), 0, 0, St.V(o, ax, xh, ay, yh, rl, u, w, fs1, fe, fm), m), Ma.End(), 0, 0)):
  code.eq(e1 => St.Ends(o, m, r, R.Then(e1, Ma.End(), 0, 0)),
    Sh.Code.if{Ma.Join(Ma.Eq(Ma.X(), Ma.Inf()), Ma.Eq(Ma.Y(), Ma.Inf())), Ma.Float.inf(), C.if.nz(), Ma.End()},
    C.if.inf(), St.V(o, ax, xh, ay, yh, rl, u, w, fs1, fe, fm), m, {==},
  St.if.word(e1 => St.Ends(o, m, r, R.Then(e1, Ma.End(), 0, 0)),
    Ma.Join(Ma.Eq(Ma.X(), Ma.Inf()), Ma.Eq(Ma.Y(), Ma.Inf())), Ma.Float.inf(), C.if.nz(), Ma.End(),
    St.V(o, ax, xh, ay, yh, rl, u, w, fs1, fe, fm), m, CondInf(ax, ay), {==},
    +y1 =>
      run.inf(e2 => St.Ends(o, m, r, R.Then(R.Then(e2, Ma.End(), 0, 0), Ma.End(), 0, 0)), o, m,
        ax, xh, ay, yh, rl, u, w, fs1, fe, fm,
        St.after(e2 => St.Ends(o, m, r, R.Then(R.Then(e2, Ma.End(), 0, 0), Ma.End(), 0, 0)), o, m, r,
          R.Run(Ma.Float.round(), 0, 0, St.V(o, ax, xh, ay, yh, rl, u, w, fs1, 1000, 1), m),
          Rr.round(o, m, ax, xh, ay, yh, rl, u, w, fs1, 1000, 1, r,
            St.pick.yes(U32.is_ne(CondInf(ax, ay), 0), Ro.Round(fs1, 1000, 1),
              Bool.pick(U32, U32.is_ne(CondNum(ax, ay), 0), Ro.Round(fs1, DivFE(NormE(ax), NormE(ay)), DivFM(NormV(ax), NormV(ay))), fs1), r, y1, e)),
          +xl2 => +xh2 => +yl2 => +yh2 => +u2 => +w2 => +fs2 => +fe2 => +fm2 =>
            St.ends(o, m, xl2, xh2, yl2, yh2, r, u2, w2, fs2, fe2, fm2, r, {==}))),
    +y1 =>
      run.nz(o, m, ax, xh, ay, yh, rl, u, w, fs1, fe, fm, r, hpos, y0, y1, hc,
        St.pick.no(U32.is_ne(CondInf(ax, ay), 0), Ro.Round(fs1, 1000, 1),
          Bool.pick(U32, U32.is_ne(CondNum(ax, ay), 0), Ro.Round(fs1, DivFE(NormE(ax), NormE(ay)), DivFM(NormV(ax), NormV(ay))), fs1), r, y1, e))))

def run.nan.or(+o: St.Frame, +m: Mm.Buffers,
  +ax: U32, +xh: U32, +ay: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs1: U32, +fe: U32, +fm: U32, +r: U32,
  +hpos: {Vi.Abs(ay) == ay : U32},
  +hc: {St.Frame.code(o) == 74 : U32},
  +e: {Bool.pick(U32, U32.is_ne(CondNan(ax, ay), 0), 2143289344,
    Bool.pick(U32, U32.is_ne(CondInf(ax, ay), 0), Ro.Round(fs1, 1000, 1),
      Bool.pick(U32, U32.is_ne(CondNum(ax, ay), 0), Ro.Round(fs1, DivFE(NormE(ax), NormE(ay)), DivFM(NormV(ax), NormV(ay))), fs1))) == r : U32}) ->
  St.Ends(o, m, r, R.Run(C.if.nan(), 0, 0, St.V(o, ax, xh, ay, yh, rl, u, w, fs1, fe, fm), m)):
  code.eq(e0 => St.Ends(o, m, r, e0),
    Sh.Code.if{Ma.Join(Ma.Lt(Ma.Inf(), Ma.X()), Ma.Join(Ma.Lt(Ma.Inf(), Ma.Y()), Ma.Join(Ma.And(Ma.Eq(Ma.X(), Ma.Inf()), Ma.Eq(Ma.Y(), Ma.K(0))), Ma.And(Ma.Eq(Ma.X(), Ma.K(0)), Ma.Eq(Ma.Y(), Ma.Inf()))))),
      Ma.Float.nan(), C.if.inf(), Ma.End()},
    C.if.nan(), St.V(o, ax, xh, ay, yh, rl, u, w, fs1, fe, fm), m, {==},
  St.if.word(e0 => St.Ends(o, m, r, e0),
    Ma.Join(Ma.Lt(Ma.Inf(), Ma.X()), Ma.Join(Ma.Lt(Ma.Inf(), Ma.Y()), Ma.Join(Ma.And(Ma.Eq(Ma.X(), Ma.Inf()), Ma.Eq(Ma.Y(), Ma.K(0))), Ma.And(Ma.Eq(Ma.X(), Ma.K(0)), Ma.Eq(Ma.Y(), Ma.Inf()))))),
    Ma.Float.nan(), C.if.inf(), Ma.End(),
    St.V(o, ax, xh, ay, yh, rl, u, w, fs1, fe, fm), m, CondNan(ax, ay), {==},
    +y0 =>
      run.nan(e1 => St.Ends(o, m, r, R.Then(e1, Ma.End(), 0, 0)), o, m,
        ax, xh, ay, yh, rl, u, w, fs1, fe, fm,
        St.ends(o, m, ax, xh, ay, yh, 2143289344, u, w, fs1, fe, fm, r,
          St.pick.yes(U32.is_ne(CondNan(ax, ay), 0), 2143289344,
            Bool.pick(U32, U32.is_ne(CondInf(ax, ay), 0), Ro.Round(fs1, 1000, 1),
              Bool.pick(U32, U32.is_ne(CondNum(ax, ay), 0), Ro.Round(fs1, DivFE(NormE(ax), NormE(ay)), DivFM(NormV(ax), NormV(ay))), fs1)), r, y0, e))),
    +y0 =>
      run.inf.or(o, m, ax, xh, ay, yh, rl, u, w, fs1, fe, fm, r, hpos, y0, hc,
        St.pick.no(U32.is_ne(CondNan(ax, ay), 0), 2143289344,
          Bool.pick(U32, U32.is_ne(CondInf(ax, ay), 0), Ro.Round(fs1, 1000, 1),
            Bool.pick(U32, U32.is_ne(CondNum(ax, ay), 0), Ro.Round(fs1, DivFE(NormE(ax), NormE(ay)), DivFM(NormV(ax), NormV(ay))), fs1)), r, y0, e))))

def run.times.prep(-P: R.End() -> Data, +o: St.Frame, +m: Mm.Buffers, +c: Sh.Code,
  +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32,
  +fs1: U32, +ax: U32, +ay0: U32, +ay: U32,
  hfs: {SignOf(xl, yl) == fs1 : U32}, hax: {Vi.Abs(xl) == ax : U32},
  hay0: {Vi.Abs(yl) == ay0 : U32}, hay: {Swap(ay0) == ay : U32},
  +hc: {St.Frame.code(o) == 74 : U32},
  next: P(R.Run(c, 0, 0, St.V(o, ax, xh, ay, yh, rl, u, w, fs1, fe, fm), m))) ->
  P(R.Run(
    Ma.Let(Ma.FS(), Ma.And(Ma.Xor(Ma.X(), Ma.Y()), Ma.Sign()),
    Ma.Let(Ma.XL(), Ma.Abs(Ma.X()),
    Ma.Let(Ma.YL(), Ma.Abs(Ma.Y()),
    Ma.Let(Ma.YL(), Ma.Pick(Ma.And(Ma.Eq(Ma.V(Ma.Code()), Ma.K(74)), Ma.Eq(Ma.Y(), Ma.K(0))), Ma.Inf(),
      Ma.Pick(Ma.And(Ma.Eq(Ma.V(Ma.Code()), Ma.K(74)), Ma.Eq(Ma.Y(), Ma.Inf())), Ma.K(0), Ma.Y())), c)))),
    0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m)):
  set.fs(P, o, m, Ma.And(Ma.Xor(Ma.X(), Ma.Y()), Ma.Sign()),
    Ma.Let(Ma.XL(), Ma.Abs(Ma.X()), Ma.Let(Ma.YL(), Ma.Abs(Ma.Y()), Ma.Let(Ma.YL(), Ma.Pick(Ma.And(Ma.Eq(Ma.V(Ma.Code()), Ma.K(74)), Ma.Eq(Ma.Y(), Ma.K(0))), Ma.Inf(), Ma.Pick(Ma.And(Ma.Eq(Ma.V(Ma.Code()), Ma.K(74)), Ma.Eq(Ma.Y(), Ma.Inf())), Ma.K(0), Ma.Y())), c))),
    xl, xh, yl, yh, rl, u, w, fs, fe, fm, fs1, R.some(SignOf(xl, yl), fs1, hfs),
  set.xl(P, o, m, Ma.Abs(Ma.X()),
    Ma.Let(Ma.YL(), Ma.Abs(Ma.Y()), Ma.Let(Ma.YL(), Ma.Pick(Ma.And(Ma.Eq(Ma.V(Ma.Code()), Ma.K(74)), Ma.Eq(Ma.Y(), Ma.K(0))), Ma.Inf(), Ma.Pick(Ma.And(Ma.Eq(Ma.V(Ma.Code()), Ma.K(74)), Ma.Eq(Ma.Y(), Ma.Inf())), Ma.K(0), Ma.Y())), c)),
    xl, xh, yl, yh, rl, u, w, fs1, fe, fm, ax, R.some(Vi.Abs(xl), ax, hax),
  set.yl(P, o, m, Ma.Abs(Ma.Y()),
    Ma.Let(Ma.YL(), Ma.Pick(Ma.And(Ma.Eq(Ma.V(Ma.Code()), Ma.K(74)), Ma.Eq(Ma.Y(), Ma.K(0))), Ma.Inf(), Ma.Pick(Ma.And(Ma.Eq(Ma.V(Ma.Code()), Ma.K(74)), Ma.Eq(Ma.Y(), Ma.Inf())), Ma.K(0), Ma.Y())), c),
    ax, xh, yl, yh, rl, u, w, fs1, fe, fm, ay0, R.some(Vi.Abs(yl), ay0, hay0),
  set.yl(P, o, m, Ma.Pick(Ma.And(Ma.Eq(Ma.V(Ma.Code()), Ma.K(74)), Ma.Eq(Ma.Y(), Ma.K(0))), Ma.Inf(), Ma.Pick(Ma.And(Ma.Eq(Ma.V(Ma.Code()), Ma.K(74)), Ma.Eq(Ma.Y(), Ma.Inf())), Ma.K(0), Ma.Y())),
    c, ax, xh, ay0, yh, rl, u, w, fs1, fe, fm, ay,
    Equal.trans(Maybe<&2, U32>,
      Me.Exp.eval(Ma.Pick(Ma.And(Ma.Eq(Ma.V(Ma.Code()), Ma.K(74)), Ma.Eq(Ma.Y(), Ma.K(0))), Ma.Inf(), Ma.Pick(Ma.And(Ma.Eq(Ma.V(Ma.Code()), Ma.K(74)), Ma.Eq(Ma.Y(), Ma.Inf())), Ma.K(0), Ma.Y())), 0, St.V(o, ax, xh, ay0, yh, rl, u, w, fs1, fe, fm), m),
      Some{Swap(ay0)}, Some{ay},
      R.pick(Ma.And(Ma.Eq(Ma.V(Ma.Code()), Ma.K(74)), Ma.Eq(Ma.Y(), Ma.K(0))), Ma.Inf(), Ma.Pick(Ma.And(Ma.Eq(Ma.V(Ma.Code()), Ma.K(74)), Ma.Eq(Ma.Y(), Ma.Inf())), Ma.K(0), Ma.Y()),
        St.V(o, ax, xh, ay0, yh, rl, u, w, fs1, fe, fm), m, U32.and(1, Me.Bit(U32.is_eq(ay0, 0))), 2139095040, Me.Pick(U32.and(1, Me.Bit(U32.is_eq(ay0, 2139095040))), 0, ay0),
        R.bin(Sh.Bin.and{}, Ma.Eq(Ma.V(Ma.Code()), Ma.K(74)), Ma.Eq(Ma.Y(), Ma.K(0)), St.V(o, ax, xh, ay0, yh, rl, u, w, fs1, fe, fm), m, 1, Me.Bit(U32.is_eq(ay0, 0)), U32.and(1, Me.Bit(U32.is_eq(ay0, 0))),
          code74.is(o, m, ax, xh, ay0, yh, rl, u, w, fs1, fe, fm, hc), {==}, {==}), {==},
        R.pick(Ma.And(Ma.Eq(Ma.V(Ma.Code()), Ma.K(74)), Ma.Eq(Ma.Y(), Ma.Inf())), Ma.K(0), Ma.Y(),
          St.V(o, ax, xh, ay0, yh, rl, u, w, fs1, fe, fm), m, U32.and(1, Me.Bit(U32.is_eq(ay0, 2139095040))), 0, ay0,
          R.bin(Sh.Bin.and{}, Ma.Eq(Ma.V(Ma.Code()), Ma.K(74)), Ma.Eq(Ma.Y(), Ma.Inf()), St.V(o, ax, xh, ay0, yh, rl, u, w, fs1, fe, fm), m, 1, Me.Bit(U32.is_eq(ay0, 2139095040)), U32.and(1, Me.Bit(U32.is_eq(ay0, 2139095040))),
            code74.is(o, m, ax, xh, ay0, yh, rl, u, w, fs1, fe, fm, hc), {==}, {==}), {==}, {==})),
      R.some(Swap(ay0), ay, hay)),
  next))))

def run.of(+o: St.Frame, +m: Mm.Buffers, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32,
  +fs1: U32, +ax: U32, +ay0: U32, +ay: U32, +r: U32,
  +hfs: {SignOf(xl, yl) == fs1 : U32}, +hax: {Vi.Abs(xl) == ax : U32},
  +hay0: {Vi.Abs(yl) == ay0 : U32}, +hay: {Swap(ay0) == ay : U32},
  +hpos: {Vi.Abs(ay) == ay : U32},
  +hc: {St.Frame.code(o) == 74 : U32}, +e: {Div(xl, yl) == r : U32}) ->
  St.Ends(o, m, r, R.Run(Ma.Float.times(Ma.Eq(Ma.V(Ma.Code()), Ma.K(74))), 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m)):
  code.eq(e0 => St.Ends(o, m, r, e0),
    Ma.Let(Ma.FS(), Ma.And(Ma.Xor(Ma.X(), Ma.Y()), Ma.Sign()),
    Ma.Let(Ma.XL(), Ma.Abs(Ma.X()),
    Ma.Let(Ma.YL(), Ma.Abs(Ma.Y()),
    Ma.Let(Ma.YL(), Ma.Pick(Ma.And(Ma.Eq(Ma.V(Ma.Code()), Ma.K(74)), Ma.Eq(Ma.Y(), Ma.K(0))), Ma.Inf(),
      Ma.Pick(Ma.And(Ma.Eq(Ma.V(Ma.Code()), Ma.K(74)), Ma.Eq(Ma.Y(), Ma.Inf())), Ma.K(0), Ma.Y())), C.if.nan())))),
    Ma.Float.times(Ma.Eq(Ma.V(Ma.Code()), Ma.K(74))), St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, {==},
  run.times.prep(e0 => St.Ends(o, m, r, e0), o, m, C.if.nan(), xl, xh, yl, yh, rl, u, w, fs, fe, fm, fs1, ax, ay0, ay, hfs, hax, hay0, hay, hc,
    run.nan.or(o, m, ax, xh, ay, yh, rl, u, w, fs1, fe, fm, r, hpos, hc,
      Equal.trans(U32,
        Bool.pick(U32, U32.is_ne(CondNan(ax, ay), 0), 2143289344,
          Bool.pick(U32, U32.is_ne(CondInf(ax, ay), 0), Ro.Round(fs1, 1000, 1),
            Bool.pick(U32, U32.is_ne(CondNum(ax, ay), 0),
              Ro.Round(fs1, DivFE(NormE(ax), NormE(ay)), DivFM(NormV(ax), NormV(ay))), fs1))),
        Div(xl, yl), r, div.pick.eq(xl, yl, fs1, ax, ay0, ay, hfs, hax, hay0, hay), e))))

def run(+o: St.Frame, +m: Mm.Buffers, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32, +r: U32,
  +hc: {St.Frame.code(o) == 74 : U32}, +e: {Div(xl, yl) == r : U32}) ->
  St.Ends(o, m, r, R.Run(Ma.Float.times(Ma.Eq(Ma.V(Ma.Code()), Ma.K(74))), 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m)):
  run.of(o, m, xl, xh, yl, yh, rl, u, w, fs, fe, fm, SignOf(xl, yl), Vi.Abs(xl), Vi.Abs(yl), Swap(Vi.Abs(yl)), r, {==}, {==}, {==}, {==}, swap.abs(yl), hc, e)

# Division arithmetic on Nat
# --------------------------

def mul.dist.r(a: Nat, +b: Nat, +c: Nat) -> Dg.Eq(Nat.mul(Nat.add(a, b), c), Nat.add(Nat.mul(a, c), Nat.mul(b, c))):
  match a:
    case 0n:
      {==}
    case 1n++p:
      %Equal.sym(Nat, Nat.mul(Nat.add(p, b), c), Nat.add(Nat.mul(p, c), Nat.mul(b, c)), mul.dist.r(p, b, c)) : Dg.Eq(Nat.add(c, _), Nat.add(Nat.add(c, Nat.mul(p, c)), Nat.mul(b, c)))
      Li.eq([c, Nat.mul(p, c), Nat.mul(b, c)], [], Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}}, Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.v{2n}}, Unit{}, {==}, {==})

def mul.double.l(a: Nat, +b: Nat) -> Dg.Eq(Nat.mul(Nat.double(a), b), Nat.double(Nat.mul(a, b))):
  match a:
    case 0n:
      {==}
    case 1n++p:
      %Equal.sym(Nat, Nat.mul(Nat.double(p), b), Nat.double(Nat.mul(p, b)), mul.double.l(p, b)) : Dg.Eq(Nat.add(b, Nat.add(b, _)), Nat.double(Nat.add(b, Nat.mul(p, b))))
      Li.eq([b, Nat.mul(p, b)], [], Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{0n}, Li.E.d{Li.E.v{1n}}}}, Li.E.d{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Unit{}, {==}, {==})

def mul.double.r(a: Nat, +b: Nat) -> Dg.Eq(Nat.mul(a, Nat.double(b)), Nat.double(Nat.mul(a, b))):
  match a:
    case 0n:
      {==}
    case 1n++p:
      %Equal.sym(Nat, Nat.mul(p, Nat.double(b)), Nat.double(Nat.mul(p, b)), mul.double.r(p, b)) : Dg.Eq(Nat.add(Nat.double(b), _), Nat.double(Nat.add(b, Nat.mul(p, b))))
      Li.eq([b, Nat.mul(p, b)], [], Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.d{Li.E.v{1n}}}, Li.E.d{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Unit{}, {==}, {==})

def mul.times2.l(n: Nat, +a: Nat, +b: Nat) -> Dg.Eq(Nat.mul(Q.times2(n, a), b), Q.times2(n, Nat.mul(a, b))):
  match n:
    case 0n:
      {==}
    case 1n++p:
      %Q.times2.out(p, a) : Dg.Eq(Nat.mul(_, b), Q.times2(1n+p, Nat.mul(a, b)))
      %Q.times2.out(p, Nat.mul(a, b)) : Dg.Eq(Nat.mul(Nat.double(Q.times2(p, a)), b), _)
      %Equal.sym(Nat, Nat.mul(Nat.double(Q.times2(p, a)), b), Nat.double(Nat.mul(Q.times2(p, a), b)), mul.double.l(Q.times2(p, a), b)) : Dg.Eq(_, Nat.double(Q.times2(p, Nat.mul(a, b))))
      Equal.cong(Nat, Nat, x => Nat.double(x), Nat.mul(Q.times2(p, a), b), Q.times2(p, Nat.mul(a, b)), mul.times2.l(p, a, b))

def mul.times2.r(n: Nat, +a: Nat, +b: Nat) -> Dg.Eq(Nat.mul(a, Q.times2(n, b)), Q.times2(n, Nat.mul(a, b))):
  match n:
    case 0n:
      {==}
    case 1n++p:
      %Q.times2.out(p, b) : Dg.Eq(Nat.mul(a, _), Q.times2(1n+p, Nat.mul(a, b)))
      %Q.times2.out(p, Nat.mul(a, b)) : Dg.Eq(Nat.mul(a, Nat.double(Q.times2(p, b))), _)
      %Equal.sym(Nat, Nat.mul(a, Nat.double(Q.times2(p, b))), Nat.double(Nat.mul(a, Q.times2(p, b))), mul.double.r(a, Q.times2(p, b))) : Dg.Eq(_, Nat.double(Q.times2(p, Nat.mul(a, b))))
      Equal.cong(Nat, Nat, x => Nat.double(x), Nat.mul(a, Q.times2(p, b)), Q.times2(p, Nat.mul(a, b)), mul.times2.r(p, a, b))

def u32.div.gr(+a: Nat, +b: Nat, +fa: Nu.Fits(a), +fb: Nu.Fits(b)) -> {U32.div(Gr.U(a), Gr.U(b)) == Gr.U(Nat.div(a, b)) : U32}:
  %Dv.bits.u(a) : {U32.div(_, Gr.U(b)) == Gr.U(Nat.div(a, b)) : U32}
  %Dv.bits.u(b) : {U32.div(Su.U(a), _) == Gr.U(Nat.div(a, b)) : U32}
  %Dv.bits.u(Nat.div(a, b)) : {U32.div(Su.U(a), Su.U(b)) == _ : U32}
  Dv.u32.div(a, b, fa, fb)

def u32.mod.gr(+a: Nat, +b: Nat, +fa: Nu.Fits(a), +fb: Nu.Fits(b)) -> {U32.mod(Gr.U(a), Gr.U(b)) == Gr.U(Nat.mod(a, b)) : U32}:
  %Dv.bits.u(a) : {U32.mod(_, Gr.U(b)) == Gr.U(Nat.mod(a, b)) : U32}
  %Dv.bits.u(b) : {U32.mod(Su.U(a), _) == Gr.U(Nat.mod(a, b)) : U32}
  %Dv.bits.u(Nat.mod(a, b)) : {U32.mod(Su.U(a), Su.U(b)) == _ : U32}
  Dv.u32.mod(a, b, fa, fb)

# One step of Digits.next(n)
def step.eq(+n: Nat, +fm: Nat, +x: Nat, +a: Nat, +c: Nat, +k: Nat, +ln: Li.Le(n, 8n), +fb: Ne.Fits(24n, 1n+c), +fx: Ne.Fits(24n, x),
  +hinv: Dg.Eq(Q.times2(k, a), Nat.add(Nat.mul(fm, 1n+c), x))) ->
  K.P2(Dg.Eq(Q.times2(Nat.add(k, n), a), Nat.add(Nat.mul(Nat.add(Q.times2(n, fm), Nat.div(Q.times2(n, x), 1n+c)), 1n+c), Nat.mod(Q.times2(n, x), 1n+c))),
  K.P2(Li.Le(Nat.mod(Q.times2(n, x), 1n+c), c),
  K.P2(Ne.Fits(24n, Nat.mod(Q.times2(n, x), 1n+c)),
  K.P2({StepQ(n, Gr.U(fm), Gr.U(x), Gr.U(1n+c)) == Gr.U(Nat.add(Q.times2(n, fm), Nat.div(Q.times2(n, x), 1n+c))) : U32},
       {StepR(n, Gr.U(x), Gr.U(1n+c)) == Gr.U(Nat.mod(Q.times2(n, x), 1n+c)) : U32})))):
  +nx = Q.times2(n, x)
  +fnx = Nu.small(Nat.add(n, 24n), nx, Li.le([n], [Li.Two{Li.E.v{0n}, Li.E.k{8n}}], Li.E.a{Li.E.v{0n}, Li.E.k{24n}}, Li.E.k{32n}, (ln, Unit{}), {==}), D.fits.times2(n, 24n, x, fx))
  +fb32 = Nu.small(24n, 1n+c, {==}, fb)
  +qd = Nat.div(nx, 1n+c)
  +rd = Nat.mod(nx, 1n+c)
  +dis = Dv.divmod.is(nx, c)
  +ed = K.p2.fst(Dg.Eq(nx, Nat.add(Nat.mul(qd, 1n+c), rd)), Li.Le(rd, c), dis)
  +hrd = K.p2.snd(Dg.Eq(nx, Nat.add(Nat.mul(qd, 1n+c), rd)), Li.Le(rd, c), dis)
  +frd = N.fits.le(24n, rd, 1n+c, Li.le([rd, c], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, (hrd, Unit{}), {==}), fb)
  +einv = {(%Equal.sym(Nat, Q.times2(Nat.add(k, n), a), Q.times2(n, Q.times2(k, a)), Dg.times2.add(k, n, a)) : Dg.Eq(_, Nat.add(Nat.mul(Nat.add(Q.times2(n, fm), qd), 1n+c), rd));
    %Equal.sym(Nat, Q.times2(k, a), Nat.add(Nat.mul(fm, 1n+c), x), hinv) : Dg.Eq(Q.times2(n, _), Nat.add(Nat.mul(Nat.add(Q.times2(n, fm), qd), 1n+c), rd));
    %Equal.sym(Nat, Q.times2(n, Nat.add(Nat.mul(fm, 1n+c), x)), Nat.add(Q.times2(n, Nat.mul(fm, 1n+c)), nx), Cl.times2.sum(n, Nat.mul(fm, 1n+c), x)) : Dg.Eq(_, Nat.add(Nat.mul(Nat.add(Q.times2(n, fm), qd), 1n+c), rd));
    %mul.times2.l(n, fm, 1n+c) : Dg.Eq(Nat.add(_, nx), Nat.add(Nat.mul(Nat.add(Q.times2(n, fm), qd), 1n+c), rd));
    %Equal.sym(Nat, nx, Nat.add(Nat.mul(qd, 1n+c), rd), ed) : Dg.Eq(Nat.add(Nat.mul(Q.times2(n, fm), 1n+c), _), Nat.add(Nat.mul(Nat.add(Q.times2(n, fm), qd), 1n+c), rd));
    %Equal.sym(Nat, Nat.mul(Nat.add(Q.times2(n, fm), qd), 1n+c), Nat.add(Nat.mul(Q.times2(n, fm), 1n+c), Nat.mul(qd, 1n+c)), mul.dist.r(Q.times2(n, fm), qd, 1n+c)) : Dg.Eq(Nat.add(Nat.mul(Q.times2(n, fm), 1n+c), Nat.add(Nat.mul(qd, 1n+c), rd)), Nat.add(_, rd));
    Li.eq([Nat.mul(Q.times2(n, fm), 1n+c), Nat.mul(qd, 1n+c), rd], [], Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}}, Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.v{2n}}, Unit{}, {==}, {==})) : Dg.Eq(Q.times2(Nat.add(k, n), a), Nat.add(Nat.mul(Nat.add(Q.times2(n, fm), qd), 1n+c), rd))}
  +eqq = {(%Equal.sym(U32, O.Left(Gr.U(fm), n), Gr.U(Q.times2(n, fm)), Nu.left(n, fm)) : {U32.add(_, U32.div(O.Left(Gr.U(x), n), Gr.U(1n+c))) == Gr.U(Nat.add(Q.times2(n, fm), qd)) : U32};
    %Equal.sym(U32, O.Left(Gr.U(x), n), Gr.U(nx), Nu.left(n, x)) : {U32.add(Gr.U(Q.times2(n, fm)), U32.div(_, Gr.U(1n+c))) == Gr.U(Nat.add(Q.times2(n, fm), qd)) : U32};
    %Equal.sym(U32, U32.div(Gr.U(nx), Gr.U(1n+c)), Gr.U(qd), u32.div.gr(nx, 1n+c, fnx, fb32)) : {U32.add(Gr.U(Q.times2(n, fm)), _) == Gr.U(Nat.add(Q.times2(n, fm), qd)) : U32};
    Equal.sym(U32, Gr.U(Nat.add(Q.times2(n, fm), qd)), U32.add(Gr.U(Q.times2(n, fm)), Gr.U(qd)), Gr.nat(Q.times2(n, fm), qd))) : {StepQ(n, Gr.U(fm), Gr.U(x), Gr.U(1n+c)) == Gr.U(Nat.add(Q.times2(n, fm), qd)) : U32}}
  +eqr = {(%Equal.sym(U32, O.Left(Gr.U(x), n), Gr.U(nx), Nu.left(n, x)) : {U32.mod(_, Gr.U(1n+c)) == Gr.U(rd) : U32};
    u32.mod.gr(nx, 1n+c, fnx, fb32)) : {StepR(n, Gr.U(x), Gr.U(1n+c)) == Gr.U(rd) : U32}}
  (einv, (hrd, (frd, (eqq, eqr))))

def u32.or.jam(b: Bool, +q: Nat) -> {U32.or(Gr.U(q), Me.Bit(b)) == Gr.U(Dg.Jam(b, q)) : U32}:
  match b:
    case False{}:
      H.u32.or.zero(Gr.U(q))
    case True{}:
      %Equal.sym(Word(32n), N.from(32n, q), WCon{Q.odd(q), N.from(31n, Q.half(q))}, Q.from.half(q, 31n)) : {U32.or(U32{_}, 1) == Gr.U(Q.bit(True{}, Q.half(q))) : U32}
      %Equal.sym(Word(32n), N.from(32n, Q.bit(True{}, Q.half(q))), WCon{True{}, N.from(31n, Q.half(q))}, Q.from.bit(True{}, Q.half(q), 31n)) : {U32{WCon{Bool.or(Q.odd(q), True{}), Word.or(31n, N.from(31n, Q.half(q)), Word.zero(31n))}} == U32{_} : U32}
      Equal.cong(Word(32n), U32, w => U32{w},
        WCon{Bool.or(Q.odd(q), True{}), Word.or(31n, N.from(31n, Q.half(q)), Word.zero(31n))},
        WCon{True{}, N.from(31n, Q.half(q))},
        W.con2.eq(31n, Bool.or(Q.odd(q), True{}), True{}, Word.or(31n, N.from(31n, Q.half(q)), Word.zero(31n)), N.from(31n, Q.half(q)), K.or.t(Q.odd(q)), W.or.zero(31n, N.from(31n, Q.half(q)))))

def div.fm.step.fin(+n: Nat, +fm: Nat, +x: Nat, +a: Nat, +c: Nat, +k: Nat, +q: Nat, +r: Nat,
  +i: Dg.Eq(Q.times2(Nat.add(k, n), a), Nat.add(Nat.mul(q, 1n+c), r)),
  +hr: Li.Le(r, c), +fr: Ne.Fits(24n, r),
  +eq: {StepQ(n, Gr.U(fm), Gr.U(x), Gr.U(1n+c)) == Gr.U(q) : U32},
  +er: {StepR(n, Gr.U(x), Gr.U(1n+c)) == Gr.U(r) : U32},
  -G: Data,
  go: @+q0: Nat -> @+r0: Nat ->
    @+hi: Dg.Eq(Q.times2(Nat.add(k, n), a), Nat.add(Nat.mul(q0, 1n+c), r0)) ->
    @+hr: Li.Le(r0, c) -> @+fr: Ne.Fits(24n, r0) ->
    @+eq: {StepQ(n, Gr.U(fm), Gr.U(x), Gr.U(1n+c)) == Gr.U(q0) : U32} ->
    @+er: {StepR(n, Gr.U(x), Gr.U(1n+c)) == Gr.U(r0) : U32} -> G) -> G:
  go(q)(r)(i)(hr)(fr)(eq)(er)

def div.fm.step.go(+n: Nat, +fm: Nat, +x: Nat, +a: Nat, +c: Nat, +k: Nat, +q: Nat, +r: Nat,
  s: K.P2(Dg.Eq(Q.times2(Nat.add(k, n), a), Nat.add(Nat.mul(q, 1n+c), r)), K.P2(Li.Le(r, c), K.P2(Ne.Fits(24n, r), K.P2({StepQ(n, Gr.U(fm), Gr.U(x), Gr.U(1n+c)) == Gr.U(q) : U32}, {StepR(n, Gr.U(x), Gr.U(1n+c)) == Gr.U(r) : U32})))),
  -G: Data,
  go: @+q0: Nat -> @+r0: Nat ->
    @+hi: Dg.Eq(Q.times2(Nat.add(k, n), a), Nat.add(Nat.mul(q0, 1n+c), r0)) ->
    @+hr: Li.Le(r0, c) -> @+fr: Ne.Fits(24n, r0) ->
    @+eq: {StepQ(n, Gr.U(fm), Gr.U(x), Gr.U(1n+c)) == Gr.U(q0) : U32} ->
    @+er: {StepR(n, Gr.U(x), Gr.U(1n+c)) == Gr.U(r0) : U32} -> G) -> G:
  match s:
    case Tuple{+i, Tuple{+hr, Tuple{+fr, Tuple{+eq, er}}}}:
      div.fm.step.fin(n, fm, x, a, c, k, q, r, i, hr, fr, eq, er, G, go)

def div.fm.step(+n: Nat, +fm: Nat, +x: Nat, +a: Nat, +c: Nat, +k: Nat, +ln: Li.Le(n, 8n), +fb: Ne.Fits(24n, 1n+c), +fx: Ne.Fits(24n, x),
  +hinv: Dg.Eq(Q.times2(k, a), Nat.add(Nat.mul(fm, 1n+c), x)),
  -G: Data,
  go: @+q: Nat -> @+r: Nat ->
    @+hi: Dg.Eq(Q.times2(Nat.add(k, n), a), Nat.add(Nat.mul(q, 1n+c), r)) ->
    @+hr: Li.Le(r, c) -> @+fr: Ne.Fits(24n, r) ->
    @+eq: {StepQ(n, Gr.U(fm), Gr.U(x), Gr.U(1n+c)) == Gr.U(q) : U32} ->
    @+er: {StepR(n, Gr.U(x), Gr.U(1n+c)) == Gr.U(r) : U32} -> G) -> G:
  div.fm.step.go(n, fm, x, a, c, k, Nat.add(Q.times2(n, fm), Nat.div(Q.times2(n, x), 1n+c)), Nat.mod(Q.times2(n, x), 1n+c),
    step.eq(n, fm, x, a, c, k, ln, fb, fx, hinv), G, go)

def div.fm.eq(+a: Nat, +c: Nat, +fa: Ne.Fits(24n, a), +fb: Ne.Fits(24n, 1n+c)) ->
  {DivFM(Gr.U(a), Gr.U(1n+c)) == Gr.U(Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Q.times2(26n, a), 1n+c), 0n)), Nat.div(Q.times2(26n, a), 1n+c))) : U32}:
  div.fm.step(0n, 0n, a, a, c, 0n, {==}, fb, fa, {==},
    {DivFM(Gr.U(a), Gr.U(1n+c)) == Gr.U(Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Q.times2(26n, a), 1n+c), 0n)), Nat.div(Q.times2(26n, a), 1n+c))) : U32},
    +q1 => +r1 => +i1 => _ => +fr1 => +eq1 => +er1 =>
  div.fm.step(8n, q1, r1, a, c, 0n, {==}, fb, fr1, i1,
    {DivFM(Gr.U(a), Gr.U(1n+c)) == Gr.U(Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Q.times2(26n, a), 1n+c), 0n)), Nat.div(Q.times2(26n, a), 1n+c))) : U32},
    +q2 => +r2 => +i2 => _ => +fr2 => +eq2 => +er2 =>
  div.fm.step(8n, q2, r2, a, c, 8n, {==}, fb, fr2, i2,
    {DivFM(Gr.U(a), Gr.U(1n+c)) == Gr.U(Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Q.times2(26n, a), 1n+c), 0n)), Nat.div(Q.times2(26n, a), 1n+c))) : U32},
    +q3 => +r3 => +i3 => _ => +fr3 => +eq3 => +er3 =>
  div.fm.step(8n, q3, r3, a, c, 16n, {==}, fb, fr3, i3,
    {DivFM(Gr.U(a), Gr.U(1n+c)) == Gr.U(Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Q.times2(26n, a), 1n+c), 0n)), Nat.div(Q.times2(26n, a), 1n+c))) : U32},
    +q4 => +r4 => +i4 => _ => +fr4 => +eq4 => +er4 =>
  div.fm.step(2n, q4, r4, a, c, 24n, {==}, fb, fr4, i4,
    {DivFM(Gr.U(a), Gr.U(1n+c)) == Gr.U(Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Q.times2(26n, a), 1n+c), 0n)), Nat.div(Q.times2(26n, a), 1n+c))) : U32},
    +q5 => +r5 => +i5 => +hr5 => +fr5 => +eq5 => +er5 =>
    +dm = Dv.divmod.of(Q.times2(26n, a), q5, c, r5, (i5, hr5))
    +dq = K.p2.fst(Dg.Eq(Nat.div(Q.times2(26n, a), 1n+c), q5), Dg.Eq(Nat.mod(Q.times2(26n, a), 1n+c), r5), dm)
    +dr = K.p2.snd(Dg.Eq(Nat.div(Q.times2(26n, a), 1n+c), q5), Dg.Eq(Nat.mod(Q.times2(26n, a), 1n+c), r5), dm)
    +eqf1 = {(%Equal.sym(U32, StepQ(0n, 0, Gr.U(a), Gr.U(1n+c)), Gr.U(q1), eq1) : {StepQ(8n, _, StepR(0n, Gr.U(a), Gr.U(1n+c)), Gr.U(1n+c)) == Gr.U(q2) : U32};
      %Equal.sym(U32, StepR(0n, Gr.U(a), Gr.U(1n+c)), Gr.U(r1), er1) : {StepQ(8n, Gr.U(q1), _, Gr.U(1n+c)) == Gr.U(q2) : U32}; eq2) : {StepQ(8n, StepQ(0n, 0, Gr.U(a), Gr.U(1n+c)), StepR(0n, Gr.U(a), Gr.U(1n+c)), Gr.U(1n+c)) == Gr.U(q2) : U32}}
    +erf1 = {(%Equal.sym(U32, StepR(0n, Gr.U(a), Gr.U(1n+c)), Gr.U(r1), er1) : {StepR(8n, _, Gr.U(1n+c)) == Gr.U(r2) : U32}; er2) : {StepR(8n, StepR(0n, Gr.U(a), Gr.U(1n+c)), Gr.U(1n+c)) == Gr.U(r2) : U32}}
    +eqf2 = {(%Equal.sym(U32, StepQ(8n, StepQ(0n, 0, Gr.U(a), Gr.U(1n+c)), StepR(0n, Gr.U(a), Gr.U(1n+c)), Gr.U(1n+c)), Gr.U(q2), eqf1) : {StepQ(8n, _, StepR(8n, StepR(0n, Gr.U(a), Gr.U(1n+c)), Gr.U(1n+c)), Gr.U(1n+c)) == Gr.U(q3) : U32};
      %Equal.sym(U32, StepR(8n, StepR(0n, Gr.U(a), Gr.U(1n+c)), Gr.U(1n+c)), Gr.U(r2), erf1) : {StepQ(8n, Gr.U(q2), _, Gr.U(1n+c)) == Gr.U(q3) : U32}; eq3) : {StepQ(8n, StepQ(8n, StepQ(0n, 0, Gr.U(a), Gr.U(1n+c)), StepR(0n, Gr.U(a), Gr.U(1n+c)), Gr.U(1n+c)), StepR(8n, StepR(0n, Gr.U(a), Gr.U(1n+c)), Gr.U(1n+c)), Gr.U(1n+c)) == Gr.U(q3) : U32}}
    +erf2 = {(%Equal.sym(U32, StepR(8n, StepR(0n, Gr.U(a), Gr.U(1n+c)), Gr.U(1n+c)), Gr.U(r2), erf1) : {StepR(8n, _, Gr.U(1n+c)) == Gr.U(r3) : U32}; er3) : {StepR(8n, StepR(8n, StepR(0n, Gr.U(a), Gr.U(1n+c)), Gr.U(1n+c)), Gr.U(1n+c)) == Gr.U(r3) : U32}}
    +eqf3 = {(%Equal.sym(U32, StepQ(8n, StepQ(8n, StepQ(0n, 0, Gr.U(a), Gr.U(1n+c)), StepR(0n, Gr.U(a), Gr.U(1n+c)), Gr.U(1n+c)), StepR(8n, StepR(0n, Gr.U(a), Gr.U(1n+c)), Gr.U(1n+c)), Gr.U(1n+c)), Gr.U(q3), eqf2) : {StepQ(8n, _, StepR(8n, StepR(8n, StepR(0n, Gr.U(a), Gr.U(1n+c)), Gr.U(1n+c)), Gr.U(1n+c)), Gr.U(1n+c)) == Gr.U(q4) : U32};
      %Equal.sym(U32, StepR(8n, StepR(8n, StepR(0n, Gr.U(a), Gr.U(1n+c)), Gr.U(1n+c)), Gr.U(1n+c)), Gr.U(r3), erf2) : {StepQ(8n, Gr.U(q3), _, Gr.U(1n+c)) == Gr.U(q4) : U32}; eq4) : {StepQ(8n, StepQ(8n, StepQ(8n, StepQ(0n, 0, Gr.U(a), Gr.U(1n+c)), StepR(0n, Gr.U(a), Gr.U(1n+c)), Gr.U(1n+c)), StepR(8n, StepR(0n, Gr.U(a), Gr.U(1n+c)), Gr.U(1n+c)), Gr.U(1n+c)), StepR(8n, StepR(8n, StepR(0n, Gr.U(a), Gr.U(1n+c)), Gr.U(1n+c)), Gr.U(1n+c)), Gr.U(1n+c)) == Gr.U(q4) : U32}}
    +erf3 = {(%Equal.sym(U32, StepR(8n, StepR(8n, StepR(0n, Gr.U(a), Gr.U(1n+c)), Gr.U(1n+c)), Gr.U(1n+c)), Gr.U(r3), erf2) : {StepR(8n, _, Gr.U(1n+c)) == Gr.U(r4) : U32}; er4) : {StepR(8n, StepR(8n, StepR(8n, StepR(0n, Gr.U(a), Gr.U(1n+c)), Gr.U(1n+c)), Gr.U(1n+c)), Gr.U(1n+c)) == Gr.U(r4) : U32}}
    +eqf4 = {(%Equal.sym(U32, StepQ(8n, StepQ(8n, StepQ(8n, StepQ(0n, 0, Gr.U(a), Gr.U(1n+c)), StepR(0n, Gr.U(a), Gr.U(1n+c)), Gr.U(1n+c)), StepR(8n, StepR(0n, Gr.U(a), Gr.U(1n+c)), Gr.U(1n+c)), Gr.U(1n+c)), StepR(8n, StepR(8n, StepR(0n, Gr.U(a), Gr.U(1n+c)), Gr.U(1n+c)), Gr.U(1n+c)), Gr.U(1n+c)), Gr.U(q4), eqf3) : {StepQ(2n, _, StepR(8n, StepR(8n, StepR(8n, StepR(0n, Gr.U(a), Gr.U(1n+c)), Gr.U(1n+c)), Gr.U(1n+c)), Gr.U(1n+c)), Gr.U(1n+c)) == Gr.U(q5) : U32};
      %Equal.sym(U32, StepR(8n, StepR(8n, StepR(8n, StepR(0n, Gr.U(a), Gr.U(1n+c)), Gr.U(1n+c)), Gr.U(1n+c)), Gr.U(1n+c)), Gr.U(r4), erf3) : {StepQ(2n, Gr.U(q4), _, Gr.U(1n+c)) == Gr.U(q5) : U32}; eq5) : {StepQ(2n, StepQ(8n, StepQ(8n, StepQ(8n, StepQ(0n, 0, Gr.U(a), Gr.U(1n+c)), StepR(0n, Gr.U(a), Gr.U(1n+c)), Gr.U(1n+c)), StepR(8n, StepR(0n, Gr.U(a), Gr.U(1n+c)), Gr.U(1n+c)), Gr.U(1n+c)), StepR(8n, StepR(8n, StepR(0n, Gr.U(a), Gr.U(1n+c)), Gr.U(1n+c)), Gr.U(1n+c)), Gr.U(1n+c)), StepR(8n, StepR(8n, StepR(8n, StepR(0n, Gr.U(a), Gr.U(1n+c)), Gr.U(1n+c)), Gr.U(1n+c)), Gr.U(1n+c)), Gr.U(1n+c)) == Gr.U(q5) : U32}}
    +erf4 = {(%Equal.sym(U32, StepR(8n, StepR(8n, StepR(8n, StepR(0n, Gr.U(a), Gr.U(1n+c)), Gr.U(1n+c)), Gr.U(1n+c)), Gr.U(1n+c)), Gr.U(r4), erf3) : {StepR(2n, _, Gr.U(1n+c)) == Gr.U(r5) : U32}; er5) : {StepR(2n, StepR(8n, StepR(8n, StepR(8n, StepR(0n, Gr.U(a), Gr.U(1n+c)), Gr.U(1n+c)), Gr.U(1n+c)), Gr.U(1n+c)), Gr.U(1n+c)) == Gr.U(r5) : U32}}
    %Equal.sym(U32, StepQ(2n, StepQ(8n, StepQ(8n, StepQ(8n, StepQ(0n, 0, Gr.U(a), Gr.U(1n+c)), StepR(0n, Gr.U(a), Gr.U(1n+c)), Gr.U(1n+c)), StepR(8n, StepR(0n, Gr.U(a), Gr.U(1n+c)), Gr.U(1n+c)), Gr.U(1n+c)), StepR(8n, StepR(8n, StepR(0n, Gr.U(a), Gr.U(1n+c)), Gr.U(1n+c)), Gr.U(1n+c)), Gr.U(1n+c)), StepR(8n, StepR(8n, StepR(8n, StepR(0n, Gr.U(a), Gr.U(1n+c)), Gr.U(1n+c)), Gr.U(1n+c)), Gr.U(1n+c)), Gr.U(1n+c)), Gr.U(q5), eqf4) :
      {U32.or(_, Me.Bit(U32.is_ne(StepR(2n, StepR(8n, StepR(8n, StepR(8n, StepR(0n, Gr.U(a), Gr.U(1n+c)), Gr.U(1n+c)), Gr.U(1n+c)), Gr.U(1n+c)), Gr.U(1n+c)), 0))) == Gr.U(Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Q.times2(26n, a), 1n+c), 0n)), Nat.div(Q.times2(26n, a), 1n+c))) : U32}
    %Equal.sym(U32, StepR(2n, StepR(8n, StepR(8n, StepR(8n, StepR(0n, Gr.U(a), Gr.U(1n+c)), Gr.U(1n+c)), Gr.U(1n+c)), Gr.U(1n+c)), Gr.U(1n+c)), Gr.U(r5), erf4) :
      {U32.or(Gr.U(q5), Me.Bit(U32.is_ne(_, 0))) == Gr.U(Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Q.times2(26n, a), 1n+c), 0n)), Nat.div(Q.times2(26n, a), 1n+c))) : U32}
    %Equal.sym(Bool, U32.is_eq(Gr.U(r5), 0), Nat.is_eq(r5, 0n), Nu.eq(r5, 0n, Nu.small(24n, r5, {==}, fr5), {==})) :
      {U32.or(Gr.U(q5), Me.Bit(Bool.not(_))) == Gr.U(Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Q.times2(26n, a), 1n+c), 0n)), Nat.div(Q.times2(26n, a), 1n+c))) : U32}
    %Equal.sym(Nat, Nat.div(Q.times2(26n, a), 1n+c), q5, dq) : {U32.or(Gr.U(q5), Me.Bit(Bool.not(Nat.is_eq(r5, 0n)))) == Gr.U(Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Q.times2(26n, a), 1n+c), 0n)), _)) : U32}
    %Equal.sym(Nat, Nat.mod(Q.times2(26n, a), 1n+c), r5, dr) : {U32.or(Gr.U(q5), Me.Bit(Bool.not(Nat.is_eq(r5, 0n)))) == Gr.U(Dg.Jam(Bool.not(Nat.is_eq(_, 0n)), q5)) : U32}
    u32.or.jam(Bool.not(Nat.is_eq(r5, 0n)), q5))))))

# Scaling and losing bits of a quotient
# -------------------------------------

def double.is.zero(m: Nat) -> {Nat.is_eq(Nat.double(m), 0n) == Nat.is_eq(m, 0n) : Bool}:
  match m:
    case 0n:
      {==}
    case 1n+_:
      {==}

def times2.is.zero(k: Nat, +n: Nat) -> {Nat.is_eq(Q.times2(k, n), 0n) == Nat.is_eq(n, 0n) : Bool}:
  match k:
    case 0n:
      {==}
    case 1n++p:
      %Q.times2.out(p, n) : {Nat.is_eq(_, 0n) == Nat.is_eq(n, 0n) : Bool}
      Equal.trans(Bool, Nat.is_eq(Nat.double(Q.times2(p, n)), 0n), Nat.is_eq(Q.times2(p, n), 0n), Nat.is_eq(n, 0n),
        double.is.zero(Q.times2(p, n)), times2.is.zero(p, n))

def times2.pos(k: Nat, +c: Nat) -> Dg.Eq(Q.times2(k, 1n+c), 1n+K.pred(Q.times2(k, 1n+c))):
  Dv.top.pred(k, c)

def times2.lt(k: Nat, +a: Nat, +b: Nat, h: Li.Le(1n+a, b)) -> Li.Le(1n+Q.times2(k, a), Q.times2(k, b)):
  match k:
    case 0n:
      h
    case 1n++p:
      +ih = times2.lt(p, a, b, h)
      %Q.times2.out(p, a) : Li.Le(1n+_, Q.times2(1n+p, b))
      %Q.times2.out(p, b) : Li.Le(1n+Nat.double(Q.times2(p, a)), _)
      Li.le([Q.times2(p, a), Q.times2(p, b)], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.d{Li.E.v{0n}}}, Li.E.d{Li.E.v{1n}}, (ih, (ih, Unit{})), {==})

def times2.le(k: Nat, +a: Nat, +b: Nat, h: Li.Le(a, b)) -> Li.Le(Q.times2(k, a), Q.times2(k, b)):
  match k:
    case 0n:
      h
    case 1n++p:
      +ih = times2.le(p, a, b, h)
      %Q.times2.out(p, a) : Li.Le(_, Q.times2(1n+p, b))
      %Q.times2.out(p, b) : Li.Le(Nat.double(Q.times2(p, a)), _)
      Li.le([Q.times2(p, a), Q.times2(p, b)], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.v{0n}, Li.E.v{1n}}], Li.E.d{Li.E.v{0n}}, Li.E.d{Li.E.v{1n}}, (ih, (ih, Unit{})), {==})

def div.scale(+k: Nat, +a: Nat, +c: Nat) ->
  K.P2(Dg.Eq(Nat.div(Q.times2(k, a), Q.times2(k, 1n+c)), Nat.div(a, 1n+c)),
       Dg.Eq(Nat.mod(Q.times2(k, a), Q.times2(k, 1n+c)), Q.times2(k, Nat.mod(a, 1n+c)))):
  +q = Nat.div(a, 1n+c)
  +r = Nat.mod(a, 1n+c)
  +dis = Dv.divmod.is(a, c)
  +ea = K.p2.fst(Dg.Eq(a, Nat.add(Nat.mul(q, 1n+c), r)), Li.Le(r, c), dis)
  +hr = K.p2.snd(Dg.Eq(a, Nat.add(Nat.mul(q, 1n+c), r)), Li.Le(r, c), dis)
  +d = K.pred(Q.times2(k, 1n+c))
  +ed = times2.pos(k, c)
  +e1 = {(%Equal.sym(Nat, a, Nat.add(Nat.mul(q, 1n+c), r), ea) : Dg.Eq(Q.times2(k, _), Nat.add(Nat.mul(q, 1n+d), Q.times2(k, r)));
    %Equal.sym(Nat, Q.times2(k, Nat.add(Nat.mul(q, 1n+c), r)), Nat.add(Q.times2(k, Nat.mul(q, 1n+c)), Q.times2(k, r)), Cl.times2.sum(k, Nat.mul(q, 1n+c), r)) : Dg.Eq(_, Nat.add(Nat.mul(q, 1n+d), Q.times2(k, r)));
    %mul.times2.r(k, q, 1n+c) : Dg.Eq(Nat.add(_, Q.times2(k, r)), Nat.add(Nat.mul(q, 1n+d), Q.times2(k, r)));
    Equal.cong(Nat, Nat, x => Nat.add(Nat.mul(q, x), Q.times2(k, r)), Q.times2(k, 1n+c), 1n+d, ed)) : Dg.Eq(Q.times2(k, a), Nat.add(Nat.mul(q, 1n+d), Q.times2(k, r)))}
  +hlt = times2.lt(k, r, 1n+c, hr)
  +hr2 = {(%ed : Li.Le(1n+Q.times2(k, r), _); hlt) : Li.Le(Q.times2(k, r), d)}
  %Equal.sym(Nat, Q.times2(k, 1n+c), 1n+d, ed) : K.P2(Dg.Eq(Nat.div(Q.times2(k, a), _), q), Dg.Eq(Nat.mod(Q.times2(k, a), _), Q.times2(k, r)))
  Dv.divmod.of(Q.times2(k, a), q, d, Q.times2(k, r), (e1, hr2))

def dbl.ge.one(r: Nat, +c: Nat, h: Li.Le(1n+c, Nat.double(r))) -> Li.Le(1n, r):
  match r:
    case 0n:
      K.ff(Li.Le(1n, 0n), h)
    case 1n+p:
      K.le.of_zero(p)

def lose.div.if(ge: Bool, +a: Nat, +c: Nat, +q: Nat, +r: Nat, +ea: Dg.Eq(a, Nat.add(Nat.mul(q, 1n+c), r)), +hr: Li.Le(r, c),
  +ege: {Nat.is_le(1n+c, Nat.double(r)) == ge : Bool}) ->
  Dg.Eq(Dg.Lose(1n, Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Nat.double(a), 1n+c), 0n)), Nat.div(Nat.double(a), 1n+c))),
        Dg.Jam(Bool.not(Nat.is_eq(r, 0n)), q)):
  match ge:
    case False{}:
      +hlt = Dv.le.less(c, Nat.double(r), ege)
      +e2 = {(%Equal.sym(Nat, a, Nat.add(Nat.mul(q, 1n+c), r), ea) : Dg.Eq(Nat.double(_), Nat.add(Nat.mul(Nat.double(q), 1n+c), Nat.double(r)));
        %Equal.sym(Nat, Nat.mul(Nat.double(q), 1n+c), Nat.double(Nat.mul(q, 1n+c)), mul.double.l(q, 1n+c)) : Dg.Eq(Nat.double(Nat.add(Nat.mul(q, 1n+c), r)), Nat.add(_, Nat.double(r)));
        D.double.add(Nat.mul(q, 1n+c), r)) : Dg.Eq(Nat.double(a), Nat.add(Nat.mul(Nat.double(q), 1n+c), Nat.double(r)))}
      +dm = Dv.divmod.of(Nat.double(a), Nat.double(q), c, Nat.double(r), (e2, hlt))
      +dq = K.p2.fst(Dg.Eq(Nat.div(Nat.double(a), 1n+c), Nat.double(q)), Dg.Eq(Nat.mod(Nat.double(a), 1n+c), Nat.double(r)), dm)
      +dr = K.p2.snd(Dg.Eq(Nat.div(Nat.double(a), 1n+c), Nat.double(q)), Dg.Eq(Nat.mod(Nat.double(a), 1n+c), Nat.double(r)), dm)
      %Equal.sym(Nat, Nat.div(Nat.double(a), 1n+c), Nat.double(q), dq) : Dg.Eq(Dg.Lose(1n, Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Nat.double(a), 1n+c), 0n)), _)), Dg.Jam(Bool.not(Nat.is_eq(r, 0n)), q))
      %Equal.sym(Nat, Nat.mod(Nat.double(a), 1n+c), Nat.double(r), dr) : Dg.Eq(Dg.Lose(1n, Dg.Jam(Bool.not(Nat.is_eq(_, 0n)), Nat.double(q))), Dg.Jam(Bool.not(Nat.is_eq(r, 0n)), q))
      %Equal.sym(Bool, Nat.is_eq(Nat.double(r), 0n), Nat.is_eq(r, 0n), double.is.zero(r)) : Dg.Eq(Dg.Lose(1n, Dg.Jam(Bool.not(_), Nat.double(q))), Dg.Jam(Bool.not(Nat.is_eq(r, 0n)), q))
      +b = Bool.not(Nat.is_eq(r, 0n))
      %Equal.sym(Bool, Q.odd(Dg.Jam(b, Nat.double(q))), Bool.or(b, Q.odd(Nat.double(q))), Dg.jam.odd(b, Nat.double(q))) : Dg.Eq(Dg.Jam(_, Q.half(Dg.Jam(b, Nat.double(q)))), Dg.Jam(b, q))
      %Equal.sym(Bool, Q.odd(Nat.double(q)), False{}, Dg.odd.double(q)) : Dg.Eq(Dg.Jam(Bool.or(b, _), Q.half(Dg.Jam(b, Nat.double(q)))), Dg.Jam(b, q))
      %Equal.sym(Bool, Bool.or(b, False{}), b, K.or.f(b)) : Dg.Eq(Dg.Jam(_, Q.half(Dg.Jam(b, Nat.double(q)))), Dg.Jam(b, q))
      %Equal.sym(Nat, Q.half(Dg.Jam(b, Nat.double(q))), Q.half(Nat.double(q)), Dg.half.jam(b, Nat.double(q))) : Dg.Eq(Dg.Jam(b, _), Dg.Jam(b, q))
      %Equal.sym(Nat, Q.half(Nat.double(q)), q, Dg.half.double(q)) : Dg.Eq(Dg.Jam(b, _), Dg.Jam(b, q))
      {==}
    case True{}:
      +r2 = Nat.sub(Nat.double(r), 1n+c)
      +es = K.le.sub(1n+c, Nat.double(r), ege)
      +e2 = {(%Equal.sym(Nat, a, Nat.add(Nat.mul(q, 1n+c), r), ea) : Dg.Eq(Nat.double(_), Nat.add(Nat.mul(1n+Nat.double(q), 1n+c), r2));
        %Equal.sym(Nat, Nat.double(Nat.add(Nat.mul(q, 1n+c), r)), Nat.add(Nat.double(Nat.mul(q, 1n+c)), Nat.double(r)), D.double.add(Nat.mul(q, 1n+c), r)) : Dg.Eq(_, Nat.add(Nat.mul(1n+Nat.double(q), 1n+c), r2));
        %mul.double.l(q, 1n+c) : Dg.Eq(Nat.add(_, Nat.double(r)), Nat.add(Nat.mul(1n+Nat.double(q), 1n+c), r2));
        Li.eq([Nat.mul(Nat.double(q), 1n+c), r, c, r2], [Li.Two{Li.E.d{Li.E.v{1n}}, Li.E.a{Li.E.a{Li.E.k{1n}, Li.E.v{2n}}, Li.E.v{3n}}}], Li.E.a{Li.E.v{0n}, Li.E.d{Li.E.v{1n}}}, Li.E.a{Li.E.a{Li.E.a{Li.E.k{1n}, Li.E.v{2n}}, Li.E.v{0n}}, Li.E.v{3n}}, (Li.flip(Li.E.a{Li.E.a{Li.E.k{1n}, Li.E.v{2n}}, Li.E.v{3n}}, Li.E.d{Li.E.v{1n}}, [Nat.mul(Nat.double(q), 1n+c), r, c, r2], es), Unit{}), {==}, {==})) : Dg.Eq(Nat.double(a), Nat.add(Nat.mul(1n+Nat.double(q), 1n+c), r2))}
      +hr2 = {Li.le([r2, c, r], [Li.Two{Li.E.v{2n}, Li.E.v{1n}}, Li.Two{Li.E.v{2n}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{0n}}, Li.E.d{Li.E.v{2n}}}], Li.E.v{0n}, Li.E.v{1n}, (hr, (hr, (Li.eq.le(Li.Ev(Li.E.a{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{0n}}, [r2, c, r]), Li.Ev(Li.E.d{Li.E.v{2n}}, [r2, c, r]), es), Unit{}))), {==}) : Li.Le(r2, c)}
      +dm = Dv.divmod.of(Nat.double(a), 1n+Nat.double(q), c, r2, (e2, hr2))
      +dq = K.p2.fst(Dg.Eq(Nat.div(Nat.double(a), 1n+c), 1n+Nat.double(q)), Dg.Eq(Nat.mod(Nat.double(a), 1n+c), r2), dm)
      +dr = K.p2.snd(Dg.Eq(Nat.div(Nat.double(a), 1n+c), 1n+Nat.double(q)), Dg.Eq(Nat.mod(Nat.double(a), 1n+c), r2), dm)
      +rnz = Vi.is.zero.no(r, dbl.ge.one(r, c, ege))
      +b2 = Bool.not(Nat.is_eq(r2, 0n))
      %Equal.sym(Nat, Nat.div(Nat.double(a), 1n+c), 1n+Nat.double(q), dq) : Dg.Eq(Dg.Lose(1n, Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Nat.double(a), 1n+c), 0n)), _)), Dg.Jam(Bool.not(Nat.is_eq(r, 0n)), q))
      %Equal.sym(Nat, Nat.mod(Nat.double(a), 1n+c), r2, dr) : Dg.Eq(Dg.Lose(1n, Dg.Jam(Bool.not(Nat.is_eq(_, 0n)), 1n+Nat.double(q))), Dg.Jam(Bool.not(Nat.is_eq(r, 0n)), q))
      %Equal.sym(Bool, Nat.is_eq(r, 0n), False{}, rnz) : Dg.Eq(Dg.Lose(1n, Dg.Jam(b2, 1n+Nat.double(q))), Dg.Jam(Bool.not(_), q))
      %Equal.sym(Bool, Q.odd(Dg.Jam(b2, 1n+Nat.double(q))), Bool.or(b2, Q.odd(1n+Nat.double(q))), Dg.jam.odd(b2, 1n+Nat.double(q))) : Dg.Eq(Dg.Jam(_, Q.half(Dg.Jam(b2, 1n+Nat.double(q)))), Dg.Jam(True{}, q))
      %Equal.sym(Bool, Q.odd(1n+Nat.double(q)), True{}, Dg.odd.more(q)) : Dg.Eq(Dg.Jam(Bool.or(b2, _), Q.half(Dg.Jam(b2, 1n+Nat.double(q)))), Dg.Jam(True{}, q))
      %Equal.sym(Bool, Bool.or(b2, True{}), True{}, K.or.t(b2)) : Dg.Eq(Dg.Jam(_, Q.half(Dg.Jam(b2, 1n+Nat.double(q)))), Dg.Jam(True{}, q))
      %Equal.sym(Nat, Q.half(Dg.Jam(b2, 1n+Nat.double(q))), Q.half(1n+Nat.double(q)), Dg.half.jam(b2, 1n+Nat.double(q))) : Dg.Eq(Dg.Jam(True{}, _), Dg.Jam(True{}, q))
      %Equal.sym(Nat, Q.half(1n+Nat.double(q)), q, Q.bit.half(True{}, q)) : Dg.Eq(Dg.Jam(True{}, _), Dg.Jam(True{}, q))
      {==}

def lose.div.one(+a: Nat, +c: Nat) ->
  Dg.Eq(Dg.Lose(1n, Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Nat.double(a), 1n+c), 0n)), Nat.div(Nat.double(a), 1n+c))),
        Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(a, 1n+c), 0n)), Nat.div(a, 1n+c))):
  +dis = Dv.divmod.is(a, c)
  +ea = K.p2.fst(Dg.Eq(a, Nat.add(Nat.mul(Nat.div(a, 1n+c), 1n+c), Nat.mod(a, 1n+c))), Li.Le(Nat.mod(a, 1n+c), c), dis)
  +hr = K.p2.snd(Dg.Eq(a, Nat.add(Nat.mul(Nat.div(a, 1n+c), 1n+c), Nat.mod(a, 1n+c))), Li.Le(Nat.mod(a, 1n+c), c), dis)
  lose.div.if(Nat.is_le(1n+c, Nat.double(Nat.mod(a, 1n+c))), a, c, Nat.div(a, 1n+c), Nat.mod(a, 1n+c), ea, hr, {==})

def lose.div(k: Nat, +a: Nat, +c: Nat) ->
  Dg.Eq(Dg.Lose(k, Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Q.times2(k, a), 1n+c), 0n)), Nat.div(Q.times2(k, a), 1n+c))),
        Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(a, 1n+c), 0n)), Nat.div(a, 1n+c))):
  match k:
    case 0n:
      {==}
    case 1n++p:
      %Q.times2.out(p, a) : Dg.Eq(Dg.Lose(1n+p, Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(_, 1n+c), 0n)), Nat.div(_, 1n+c))), Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(a, 1n+c), 0n)), Nat.div(a, 1n+c)))
      %Equal.sym(Nat, Dg.Lose(Nat.add(1n, p), Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Nat.double(Q.times2(p, a)), 1n+c), 0n)), Nat.div(Nat.double(Q.times2(p, a)), 1n+c))),
        Dg.Lose(p, Dg.Lose(1n, Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Nat.double(Q.times2(p, a)), 1n+c), 0n)), Nat.div(Nat.double(Q.times2(p, a)), 1n+c)))),
        Dg.lose.add(1n, p, Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Nat.double(Q.times2(p, a)), 1n+c), 0n)), Nat.div(Nat.double(Q.times2(p, a)), 1n+c)))) :
        Dg.Eq(_, Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(a, 1n+c), 0n)), Nat.div(a, 1n+c)))
      %Equal.sym(Nat, Dg.Lose(1n, Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Nat.double(Q.times2(p, a)), 1n+c), 0n)), Nat.div(Nat.double(Q.times2(p, a)), 1n+c))),
        Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Q.times2(p, a), 1n+c), 0n)), Nat.div(Q.times2(p, a), 1n+c)),
        lose.div.one(Q.times2(p, a), c)) : Dg.Eq(Dg.Lose(p, _), Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(a, 1n+c), 0n)), Nat.div(a, 1n+c)))
      lose.div(p, a, c)

# Bounds on the quotient q = div(a * 2^26, 1+c)
# ---------------------------------------------

def dbl.le.bit(b: Bool, +x: Nat, +y: Nat, +h: Li.Le(x, y)) -> Li.Le(Nat.double(x), Q.bit(b, y)):
  match b:
    case False{}:
      Li.le([x, y], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.v{0n}, Li.E.v{1n}}], Li.E.d{Li.E.v{0n}}, Li.E.d{Li.E.v{1n}}, (h, (h, Unit{})), {==})
    case True{}:
      Li.le([x, y], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.v{0n}, Li.E.v{1n}}], Li.E.d{Li.E.v{0n}}, Li.E.a{Li.E.k{1n}, Li.E.d{Li.E.v{1n}}}, (h, (h, Unit{})), {==})

def top.ge(k: Nat, +n: Nat, +b1: Nat, +hb1: Dg.Eq(1n, b1), +h: Dg.Top(k, n)) -> Li.Le(Q.times2(k, b1), n):
  match k:
    case 0n:
      %hb1 : Li.Le(_, n)
      %Equal.sym(Nat, n, 1n, h) : Li.Le(1n, _)
      {==}
    case 1n++p:
      %Q.times2.out(p, b1) : Li.Le(_, n)
      %Q.halves(n) : Li.Le(Nat.double(Q.times2(p, b1)), _)
      dbl.le.bit(Q.odd(n), Q.times2(p, b1), Q.half(n), top.ge(p, Q.half(n), b1, hb1, h))

def mul.one.r(a: Nat, +b1: Nat, +hb1: Dg.Eq(1n, b1)) -> Dg.Eq(Nat.mul(a, b1), a):
  match a:
    case 0n:
      {==}
    case 1n++p:
      %Equal.sym(Nat, Nat.mul(p, b1), p, mul.one.r(p, b1, hb1)) : Dg.Eq(Nat.add(b1, _), 1n+p)
      %hb1 : Dg.Eq(Nat.add(_, p), 1n+p)
      {==}

def fits.lt.pow(+k: Nat, +n: Nat, +b1: Nat, +hb1: Dg.Eq(1n, b1), +h: Ne.Fits(k, n)) -> Li.Le(1n+n, Q.times2(k, b1)):
  %mul.one.r(1n+n, b1, hb1) : Li.Le(_, Q.times2(k, b1))
  Su.mul.le(k, n, b1, h)

def mul.le.l(a: Nat, +x: Nat, +y: Nat, +h: Li.Le(x, y)) -> Li.Le(Nat.mul(a, x), Nat.mul(a, y)):
  match a:
    case 0n:
      {==}
    case 1n++p:
      +ih = mul.le.l(p, x, y, h)
      Li.le([x, Nat.mul(p, x), y, Nat.mul(p, y)], [Li.Two{Li.E.v{0n}, Li.E.v{2n}}, Li.Two{Li.E.v{1n}, Li.E.v{3n}}], Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.a{Li.E.v{2n}, Li.E.v{3n}}, (h, (ih, Unit{})), {==})

def mul.le.r(a: Nat, b: Nat, +c: Nat, h: Li.Le(a, b)) -> Li.Le(Nat.mul(a, c), Nat.mul(b, c)):
  match a b:
    case 0n _:
      K.le.of_zero(Nat.mul(b, c))
    case 1n+_ 0n:
      K.ff(Li.Le(Nat.mul(a, c), 0n), h)
    case 1n++p 1n++q:
      +ih = mul.le.r(p, q, c, h)
      Li.le([c, Nat.mul(p, c), Nat.mul(q, c)], [Li.Two{Li.E.v{1n}, Li.E.v{2n}}], Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, (ih, Unit{}), {==})

def times2.le.cancel(+k: Nat, +a: Nat, +b: Nat, h: Li.Le(Q.times2(k, a), Q.times2(k, b))) -> Li.Le(a, b):
  %Dg.halved.times2(k, a) : Li.Le(_, b)
  %Dg.halved.times2(k, b) : Li.Le(Q.halved(k, Q.times2(k, a)), _)
  Dg.halved.mono(k, Q.times2(k, a), Q.times2(k, b), h)

def dbl.lt.cancel(a: Nat, b: Nat, h: Li.Le(1n+Nat.double(a), Nat.double(b))) -> Li.Le(1n+a, b):
  match a b:
    case 0n 0n:
      K.ff(Li.Le(1n, 0n), h)
    case 0n 1n+q:
      K.le.of_zero(q)
    case 1n+_ 0n:
      K.ff(Li.Le(1n+a, 0n), h)
    case 1n+p 1n+q:
      dbl.lt.cancel(p, q, h)

def times2.lt.cancel(k: Nat, +a: Nat, +b: Nat, h: Li.Le(1n+Q.times2(k, a), Q.times2(k, b))) -> Li.Le(1n+a, b):
  match k:
    case 0n:
      h
    case 1n++p:
      +h1 = {(%Equal.sym(Nat, Nat.double(Q.times2(p, a)), Q.times2(1n+p, a), Q.times2.out(p, a)) : Li.Le(1n+_, Nat.double(Q.times2(p, b))); %Equal.sym(Nat, Nat.double(Q.times2(p, b)), Q.times2(1n+p, b), Q.times2.out(p, b)) : Li.Le(1n+Q.times2(1n+p, a), _); h) : Li.Le(1n+Nat.double(Q.times2(p, a)), Nat.double(Q.times2(p, b)))}
      times2.lt.cancel(p, a, b, dbl.lt.cancel(Q.times2(p, a), Q.times2(p, b), h1))

def div.q.lo.of(+a: Nat, +c: Nat, +b1: Nat, +hb1: Dg.Eq(1n, b1), +q: Nat, +r: Nat, +q1: Nat, +hq1: Dg.Eq(1n+q, q1),
  +ea: Dg.Eq(Q.times2(26n, a), Nat.add(Nat.mul(q, 1n+c), r)), +hr: Li.Le(r, c),
  +hl1: Li.Le(Q.times2(49n, b1), Q.times2(26n, a)), +hlt: Li.Le(1n+(1n+c), Q.times2(24n, b1))) ->
  Li.Le(1n, Q.halved(25n, q)):
  +hl2 = {(%hq1 : Li.Le(1n+Q.times2(49n, b1), Nat.mul(_, 1n+c)); Li.le([Q.times2(49n, b1), c, Nat.mul(q, 1n+c), Q.times2(26n, a), r], [Li.Two{Li.E.v{0n}, Li.E.v{3n}}, Li.Two{Li.E.v{3n}, Li.E.a{Li.E.v{2n}, Li.E.v{4n}}}, Li.Two{Li.E.v{4n}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{2n}}, (hl1, (Li.eq.le(Li.Ev(Li.E.v{3n}, [Q.times2(49n, b1), c, Nat.mul(q, 1n+c), Q.times2(26n, a), r]), Li.Ev(Li.E.a{Li.E.v{2n}, Li.E.v{4n}}, [Q.times2(49n, b1), c, Nat.mul(q, 1n+c), Q.times2(26n, a), r]), ea), (hr, Unit{}))), {==})) : Li.Le(1n+Q.times2(49n, b1), Nat.mul(q1, 1n+c))}
  +hl3 = {(%Equal.trans(Nat, Nat.mul(q1, Q.times2(24n, b1)), Q.times2(24n, Nat.mul(q1, b1)), Q.times2(24n, q1), mul.times2.r(24n, q1, b1), Equal.cong(Nat, Nat, x => Q.times2(24n, x), Nat.mul(q1, b1), q1, mul.one.r(q1, b1, hb1))) : Li.Le(Nat.mul(q1, 1n+c), _);
    mul.le.l(q1, 1n+c, Q.times2(24n, b1), Li.le([c, Q.times2(24n, b1)], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.k{1n}, Li.E.v{0n}}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (hlt, Unit{}), {==}))) : Li.Le(Nat.mul(q1, 1n+c), Q.times2(24n, q1))}
  +hl4 = {(%Dg.times2.add(25n, 24n, b1) : Li.Le(1n+_, Q.times2(24n, q1)); K.le.trans(1n+Q.times2(49n, b1), Nat.mul(q1, 1n+c), Q.times2(24n, q1), hl2, hl3)) : Li.Le(1n+Q.times2(24n, Q.times2(25n, b1)), Q.times2(24n, q1))}
  +hl5 = {(%Equal.sym(Nat, 1n+q, q1, hq1) : Li.Le(1n+Q.times2(25n, b1), _); times2.lt.cancel(24n, Q.times2(25n, b1), q1, hl4)) : Li.Le(Q.times2(25n, b1), q)}
  %Equal.sym(Nat, 1n, b1, hb1) : Li.Le(_, Q.halved(25n, q))
  %Dg.halved.times2(25n, b1) : Li.Le(_, Q.halved(25n, q))
  Dg.halved.mono(25n, Q.times2(25n, b1), q, hl5)

def div.q.lo(+a: Nat, +c: Nat, +b1: Nat, +hb1: Dg.Eq(1n, b1), +ha: Dg.Top(23n, a), +hb: Dg.Top(23n, 1n+c)) ->
  Li.Le(1n, Q.halved(25n, Nat.div(Q.times2(26n, a), 1n+c))):
  +q = Nat.div(Q.times2(26n, a), 1n+c)
  +r = Nat.mod(Q.times2(26n, a), 1n+c)
  +dis = Dv.divmod.is(Q.times2(26n, a), c)
  +ea = K.p2.fst(Dg.Eq(Q.times2(26n, a), Nat.add(Nat.mul(q, 1n+c), r)), Li.Le(r, c), dis)
  +hr = K.p2.snd(Dg.Eq(Q.times2(26n, a), Nat.add(Nat.mul(q, 1n+c), r)), Li.Le(r, c), dis)
  +hge = top.ge(23n, a, b1, hb1, ha)
  +hlt = fits.lt.pow(24n, 1n+c, b1, hb1, Dg.fits.of(23n, 1n+c, hb))
  +hl1 = {(%Equal.sym(Nat, Q.times2(49n, b1), Q.times2(26n, Q.times2(23n, b1)), Dg.times2.add(23n, 26n, b1)) : Li.Le(_, Q.times2(26n, a)); times2.le(26n, Q.times2(23n, b1), a, hge)) : Li.Le(Q.times2(49n, b1), Q.times2(26n, a))}
  div.q.lo.of(a, c, b1, hb1, q, r, 1n+q, {==}, ea, hr, hl1, hlt)

# Strict bound: if 1n+n <= Q.times2(k, m) then 1n+Q.halved(k, n) <= m
def halved.lt(k: Nat, +n: Nat, +m: Nat, h: Li.Le(1n+n, Q.times2(k, m))) -> Li.Le(1n+Q.halved(k, n), m):
  match k:
    case 0n:
      h
    case 1n++p:
      +h1 = {(%Equal.sym(Nat, Nat.double(Q.times2(p, m)), Q.times2(1n+p, m), Q.times2.out(p, m)) : Li.Le(1n+n, _); h) : Li.Le(1n+n, Nat.double(Q.times2(p, m)))}
      +h2 = K.lt.le(Q.half(n), Q.times2(p, m), D.lt.unbit(Q.odd(n), Q.half(n), Q.times2(p, m), (%Equal.sym(Nat, Q.bit(Q.odd(n), Q.half(n)), n, Q.halves(n)) : {Nat.is_lt(_, Nat.double(Q.times2(p, m))) == True{} : Bool}; K.le.lt(n, Nat.double(Q.times2(p, m)), h1))))
      halved.lt(p, Q.half(n), m, h2)

def div.q.top.of(h25: Nat, +q: Nat, +eq: Dg.Eq(Q.halved(25n, q), h25), +lo: Li.Le(1n, h25), +hi: Li.Le(1n+h25, 4n)) ->
  Sigma<&2, &2, Nat, j => K.P2(Li.Le(25n, j), K.P2(Li.Le(j, 26n), Dg.Top(j, q)))>:
  match h25:
    case 0n:
      K.ff(Sigma<&2, &2, Nat, j => K.P2(Li.Le(25n, j), K.P2(Li.Le(j, 26n), Dg.Top(j, q)))>, lo)
    case 1n:
      (25n, ({==}, ({==}, eq)))
    case 2n:
      (26n, ({==}, ({==}, (%Equal.sym(Nat, Q.halved(26n, q), Q.half(Q.halved(25n, q)), Dg.halved.add(25n, 1n, q)) : Dg.Eq(_, 1n); %Equal.sym(Nat, Q.halved(25n, q), 2n, eq) : Dg.Eq(Q.half(_), 1n); {==}))))
    case 3n:
      (26n, ({==}, ({==}, (%Equal.sym(Nat, Q.halved(26n, q), Q.half(Q.halved(25n, q)), Dg.halved.add(25n, 1n, q)) : Dg.Eq(_, 1n); %Equal.sym(Nat, Q.halved(25n, q), 3n, eq) : Dg.Eq(Q.half(_), 1n); {==}))))
    case 4n+_:
      K.ff(Sigma<&2, &2, Nat, j => K.P2(Li.Le(25n, j), K.P2(Li.Le(j, 26n), Dg.Top(j, q)))>, hi)

def div.q.top(+a: Nat, +c: Nat, +b1: Nat, +hb1: Dg.Eq(1n, b1), +ha: Dg.Top(23n, a), +hb: Dg.Top(23n, 1n+c)) ->
  Sigma<&2, &2, Nat, j => K.P2(Li.Le(25n, j), K.P2(Li.Le(j, 26n), Dg.Top(j, Nat.div(Q.times2(26n, a), 1n+c))))>:
  +q = Nat.div(Q.times2(26n, a), 1n+c)
  +r = Nat.mod(Q.times2(26n, a), 1n+c)
  +ea = K.p2.fst(Dg.Eq(Q.times2(26n, a), Nat.add(Nat.mul(q, 1n+c), r)), Li.Le(r, c), Dv.divmod.is(Q.times2(26n, a), c))
  +hge = top.ge(23n, 1n+c, b1, hb1, hb)
  +hlt = fits.lt.pow(24n, a, b1, hb1, Dg.fits.of(23n, a, ha))
  +hu1 = {(%Equal.trans(Nat, Nat.mul(q, Q.times2(23n, b1)), Q.times2(23n, Nat.mul(q, b1)), Q.times2(23n, q), mul.times2.r(23n, q, b1), Equal.cong(Nat, Nat, x => Q.times2(23n, x), Nat.mul(q, b1), q, mul.one.r(q, b1, hb1))) : Li.Le(_, Nat.mul(q, 1n+c));
    mul.le.l(q, Q.times2(23n, b1), 1n+c, hge)) : Li.Le(Q.times2(23n, q), Nat.mul(q, 1n+c))}
  +hu2 = {Li.le([Q.times2(23n, q), Q.times2(26n, a), Nat.mul(q, 1n+c), r], [Li.Two{Li.E.v{0n}, Li.E.v{2n}}, Li.Two{Li.E.a{Li.E.v{2n}, Li.E.v{3n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hu1, (Li.eq.le(Li.Ev(Li.E.a{Li.E.v{2n}, Li.E.v{3n}}, [Q.times2(23n, q), Q.times2(26n, a), Nat.mul(q, 1n+c), r]), Li.Ev(Li.E.v{1n}, [Q.times2(23n, q), Q.times2(26n, a), Nat.mul(q, 1n+c), r]), Li.flip(Li.E.v{1n}, Li.E.a{Li.E.v{2n}, Li.E.v{3n}}, [Q.times2(23n, q), Q.times2(26n, a), Nat.mul(q, 1n+c), r], ea)), Unit{})), {==}) : Li.Le(Q.times2(23n, q), Q.times2(26n, a))}
  +hu3 = {(%Equal.sym(Nat, Q.times2(50n, b1), Q.times2(26n, Q.times2(24n, b1)), Dg.times2.add(24n, 26n, b1)) : Li.Le(1n+Q.times2(26n, a), _); times2.lt(26n, a, Q.times2(24n, b1), hlt)) : Li.Le(1n+Q.times2(26n, a), Q.times2(50n, b1))}
  +hu4 = {(%Dg.times2.add(27n, 23n, b1) : Li.Le(1n+Q.times2(23n, q), _); Li.le([Q.times2(23n, q), Q.times2(50n, b1), Q.times2(26n, a)], [Li.Two{Li.E.v{0n}, Li.E.v{2n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{2n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (hu2, (hu3, Unit{})), {==})) : Li.Le(1n+Q.times2(23n, q), Q.times2(23n, Q.times2(27n, b1)))}
  +hu5 = times2.lt.cancel(23n, q, Q.times2(27n, b1), hu4)
  +hu6 = {(%Dg.times2.add(2n, 25n, b1) : Li.Le(1n+q, _); hu5) : Li.Le(1n+q, Q.times2(25n, Q.times2(2n, b1)))}
  +hi = {(%Equal.sym(Nat, 1n, b1, hb1) : Li.Le(1n+Q.halved(25n, q), Q.times2(2n, _)); halved.lt(25n, q, Q.times2(2n, b1), hu6)) : Li.Le(1n+Q.halved(25n, q), 4n)}
  div.q.top.of(Q.halved(25n, q), q, {==}, div.q.lo(a, c, b1, hb1, ha, hb), hi)

def top.jam(+j: Nat, +b: Bool, +q: Nat, +lj: Li.Le(1n, j), h: Dg.Top(j, q)) -> Dg.Top(j, Dg.Jam(b, q)):
  +p = Nat.sub(j, 1n)
  +ep = K.le.sub(1n, j, lj)
  %ep : Dg.Top(_, Dg.Jam(b, q))
  %Equal.sym(Nat, Q.half(Dg.Jam(b, q)), Q.half(q), Dg.half.jam(b, q)) : Dg.Eq(Q.halved(p, _), 1n)
  %Equal.sym(Nat, 1n+p, j, ep) : Dg.Eq(Q.halved(_, q), 1n)
  h

def top.unlose(+diff: Nat, +j: Nat, +g: Nat, +lj: Li.Le(1n, j), h: Dg.Top(j, Dg.Lose(diff, g))) -> Dg.Top(Nat.add(j, diff), g):
  +p = Nat.sub(j, 1n)
  +ep = K.le.sub(1n, j, lj)
  %ep : Dg.Top(Nat.add(_, diff), g)
  %Dg.halved.lose(p, diff, g) : Dg.Eq(_, 1n)
  %Equal.sym(Nat, 1n+p, j, ep) : Dg.Eq(Q.halved(_, Dg.Lose(diff, g)), 1n)
  h

# Relating Float.Real.div to Nat.div/mod and Mt.Num
# -------------------------------------------------

def word.jam.from(+n: Nat, +b: Bool, +m: Nat) -> {Fl.Float.jam(1n+n, N.from(1n+n, m), b) == N.from(1n+n, Dg.Jam(b, m)) : Word(1n+n)}:
  match b:
    case False{}:
      %Equal.sym(Word(1n+n), N.from(1n+n, m), WCon{Q.odd(m), N.from(n, Q.half(m))}, Q.from.half(m, n)) : {Fl.Float.jam(1n+n, _, False{}) == _ : Word(1n+n)}
      W.con2.eq(n, Bool.or(Q.odd(m), False{}), Q.odd(m), N.from(n, Q.half(m)), N.from(n, Q.half(m)), K.or.f(Q.odd(m)), {==})
    case True{}:
      %Equal.sym(Word(1n+n), N.from(1n+n, m), WCon{Q.odd(m), N.from(n, Q.half(m))}, Q.from.half(m, n)) : {Fl.Float.jam(1n+n, _, True{}) == N.from(1n+n, Q.bit(True{}, Q.half(m))) : Word(1n+n)}
      %Equal.sym(Word(1n+n), N.from(1n+n, Q.bit(True{}, Q.half(m))), WCon{True{}, N.from(n, Q.half(m))}, Q.from.bit(True{}, Q.half(m), n)) : {WCon{Bool.or(Q.odd(m), True{}), N.from(n, Q.half(m))} == _ : Word(1n+n)}
      W.con2.eq(n, Bool.or(Q.odd(m), True{}), True{}, N.from(n, Q.half(m)), N.from(n, Q.half(m)), K.or.t(Q.odd(m)), {==})

def word.is_zero.from(+w: Nat, +n: Nat, +h: Ne.Fits(w, n)) -> {Sd.Word.is_zero(w, N.from(w, n)) == Nat.is_eq(n, 0n) : Bool}:
  %Equal.sym(Cmp, Word.cmp(w, N.from(w, n), N.from(w, 0n)), Nat.cmp(n, 0n), Q.cmp(w, n, 0n, h, N.eq.fits(w, 0n, N.to.zero(w)))) : {Cmp.is_eq(_) == Nat.is_eq(n, 0n) : Bool}
  {==}

def real.div.eq(+s: Bool, +gx: Nat, +gy: Nat, +qx: U32, +qy: U32, +fx: Ne.Fits(24n, gx), +fy: Ne.Fits(24n, gy), +nz: {Nat.is_eq(gy, 0n) == False{} : Bool}) ->
  {Fl.Float.Real.div(23n, 24n, s, Fl.Float.Real{s, N.from(24n, gx), qx}, Fl.Float.Real{s, N.from(24n, gy), qy}) ==
    Fl.Float.Real{s, N.from(73n, Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Q.times2(49n, gx), gy), 0n)), Nat.div(Q.times2(49n, gx), gy))), U32.add(U32.sub(U32.sub(qx, qy), 49), 65536)} : Fl.Float.Real<73n>}:
  +cy = K.pred(gy)
  +ey = pos.pred(gy, nz)
  +fcat = D.fits.times2(49n, 24n, gx, fx)
  +ecat = {(%K.add.zero(Q.times2(49n, gx)) : {Sd.Word.cat(49n, 24n, Word.zero(49n), N.from(24n, gx)) == N.from(73n, _) : Word(73n)};
    Equal.sym(Word(73n), N.from(73n, Nat.add(Q.times2(49n, gx), 0n)), Sd.Word.cat(49n, 24n, N.from(49n, 0n), N.from(24n, gx)), Cl.join(49n, 24n, gx, 0n, N.eq.fits(49n, 0n, N.to.zero(49n))))) : {Sd.Word.cat(49n, 24n, Word.zero(49n), N.from(24n, gx)) == N.from(73n, Q.times2(49n, gx)) : Word(73n)}}
  +fcy = {(%Equal.sym(Nat, 1n+cy, gy, ey) : Ne.Fits(24n, _); fy) : Ne.Fits(24n, 1n+cy)}
  +edv = Dv.words(24n, 73n, Q.times2(49n, gx), cy, fcat, fcy)
  +q = Nat.div(Q.times2(49n, gx), 1n+cy)
  +r = Nat.mod(Q.times2(49n, gx), 1n+cy)
  +hr = K.p2.snd(Dg.Eq(Q.times2(49n, gx), Nat.add(Nat.mul(q, 1n+cy), r)), Li.Le(r, cy), Dv.divmod.is(Q.times2(49n, gx), cy))
  +fr2 = N.fits.le(24n, r, 1n+cy, Li.le([r, cy], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, (hr, Unit{}), {==}), fcy)
  %Equal.sym(Word(73n), Sd.Word.cat(49n, 24n, Word.zero(49n), N.from(24n, gx)), N.from(73n, Q.times2(49n, gx)), ecat) :
    {Fl.Float.Real.div.of(73n, 24n, s, Sd.Word.divmod(24n, 73n, _, N.from(24n, gy)), U32.add(U32.sub(U32.sub(qx, qy), 49), 65536)) ==
      Fl.Float.Real{s, N.from(73n, Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Q.times2(49n, gx), gy), 0n)), Nat.div(Q.times2(49n, gx), gy))), U32.add(U32.sub(U32.sub(qx, qy), 49), 65536)} : Fl.Float.Real<73n>}
  %ey : {Fl.Float.Real.div.of(73n, 24n, s, Sd.Word.divmod(24n, 73n, N.from(73n, Q.times2(49n, gx)), N.from(24n, _)), U32.add(U32.sub(U32.sub(qx, qy), 49), 65536)) ==
      Fl.Float.Real{s, N.from(73n, Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Q.times2(49n, gx), _), 0n)), Nat.div(Q.times2(49n, gx), _))), U32.add(U32.sub(U32.sub(qx, qy), 49), 65536)} : Fl.Float.Real<73n>}
  %Equal.sym(Word(73n) & Word(24n), Sd.Word.divmod(24n, 73n, N.from(73n, Q.times2(49n, gx)), N.from(24n, 1n+cy)), (N.from(73n, q), N.from(24n, r)), edv) :
    {Fl.Float.Real.div.of(73n, 24n, s, _, U32.add(U32.sub(U32.sub(qx, qy), 49), 65536)) == Fl.Float.Real{s, N.from(73n, Dg.Jam(Bool.not(Nat.is_eq(r, 0n)), q)), U32.add(U32.sub(U32.sub(qx, qy), 49), 65536)} : Fl.Float.Real<73n>}
  %Equal.sym(Bool, Sd.Word.is_zero(24n, N.from(24n, r)), Nat.is_eq(r, 0n), word.is_zero.from(24n, r, fr2)) :
    {Fl.Float.Real{s, Fl.Float.jam(73n, N.from(73n, q), Bool.not(_)), U32.add(U32.sub(U32.sub(qx, qy), 49), 65536)} == Fl.Float.Real{s, N.from(73n, Dg.Jam(Bool.not(Nat.is_eq(r, 0n)), q)), U32.add(U32.sub(U32.sub(qx, qy), 49), 65536)} : Fl.Float.Real<73n>}
  Equal.cong(Word(73n), Fl.Float.Real<73n>, w => Fl.Float.Real{s, w, U32.add(U32.sub(U32.sub(qx, qy), 49), 65536)},
    Fl.Float.jam(73n, N.from(73n, q), Bool.not(Nat.is_eq(r, 0n))),
    N.from(73n, Dg.Jam(Bool.not(Nat.is_eq(r, 0n)), q)),
    word.jam.from(72n, Bool.not(Nat.is_eq(r, 0n)), q))

def real.div.eq2(+s: Bool, +sx: Bool, +sy: Bool, +gx: Nat, +gy: Nat, +qx: U32, +qy: U32, +fx: Ne.Fits(24n, gx), +fy: Ne.Fits(24n, gy), +nz: {Nat.is_eq(gy, 0n) == False{} : Bool}) ->
  {Fl.Float.Real.div(23n, 24n, s, Fl.Float.Real{sx, N.from(24n, gx), qx}, Fl.Float.Real{sy, N.from(24n, gy), qy}) ==
    Fl.Float.Real{s, N.from(73n, Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Q.times2(49n, gx), gy), 0n)), Nat.div(Q.times2(49n, gx), gy))), U32.add(U32.sub(U32.sub(qx, qy), 49), 65536)} : Fl.Float.Real<73n>}:
  real.div.eq(s, gx, gy, qx, qy, fx, fy, nz)

# Exponent offset 65234 fits in 30 bits
def off65234.fits.of(+c: Nat, +fc: Nu.Fits(c), +e: {65234 == Gr.U(c) : U32}) -> Ne.Fits(30n, c):
  Dg.fits.halved(30n, 0n, c,
    (%Rd.zero.of(Q.halved(30n, c), N.fits.le(32n, Q.halved(30n, c), c, Ro.halved.le(30n, c), fc),
      (%Nu.right(30n, c, fc) : {0 == _ : U32};
       %e : {0 == O.Right(_, 30n) : U32};
       {==})) : Ne.Fits(0n, _); {==}))

def off65234.eq(+c: Nat, h: {c == U32.to_nat(65234) : Nat}) -> {65234 == Gr.U(c) : U32}:
  %Equal.sym(Nat, c, U32.to_nat(65234), h) : {65234 == Gr.U(_) : U32}
  Nu.of(65234)

def off65234.fits(+c: Nat, h: {c == U32.to_nat(65234) : Nat}) -> Ne.Fits(30n, c):
  %Equal.sym(Nat, c, U32.to_nat(65234), h) : Ne.Fits(30n, _)
  off65234.fits.of(U32.to_nat(65234), Nu.to.fits(65234), Nu.of(65234))

def fits.bound578() -> Ne.Fits(30n, 578n):
  {==}

def digits.div.eq(+diff: Nat, +j: Nat, +g: Nat, +lj25: Li.Le(25n, j)) ->
  Dg.Eq(Mt.Digits(Nat.add(j, diff), g), Mt.Digits(j, Dg.Lose(diff, g))):
  +r = Nat.sub(j, 25n)
  +ej = K.le.sub(25n, j, lj25)
  +lhs = {(%Equal.sym(Nat, Nat.add(j, diff), Nat.add(25n, Nat.add(diff, r)), Li.eq([j, diff, r], [Li.Two{Li.E.v{0n}, Li.E.a{Li.E.k{25n}, Li.E.v{2n}}}], Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.a{Li.E.k{25n}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}}, (Li.flip(Li.E.a{Li.E.k{25n}, Li.E.v{2n}}, Li.E.v{0n}, [j, diff, r], ej), Unit{}), {==}, {==})) : Dg.Eq(Dg.Lose(_, Q.times2(25n, g)), Dg.Lose(Nat.add(diff, r), g));
    Dg.lose.scale(Nat.add(diff, r), 25n, g)) : Dg.Eq(Mt.Digits(Nat.add(j, diff), g), Dg.Lose(Nat.add(diff, r), g))}
  +rhs = {(%ej : Dg.Eq(Dg.Lose(_, Q.times2(25n, Dg.Lose(diff, g))), Dg.Lose(Nat.add(diff, r), g));
    Equal.trans(Nat, Dg.Lose(Nat.add(25n, r), Q.times2(25n, Dg.Lose(diff, g))), Dg.Lose(r, Dg.Lose(diff, g)), Dg.Lose(Nat.add(diff, r), g),
      Dg.lose.scale(r, 25n, Dg.Lose(diff, g)), Equal.sym(Nat, Dg.Lose(Nat.add(diff, r), g), Dg.Lose(r, Dg.Lose(diff, g)), Dg.lose.add(diff, r, g)))) : Dg.Eq(Mt.Digits(j, Dg.Lose(diff, g)), Dg.Lose(Nat.add(diff, r), g))}
  Equal.trans(Nat, Mt.Digits(Nat.add(j, diff), g), Dg.Lose(Nat.add(diff, r), g), Mt.Digits(j, Dg.Lose(diff, g)), lhs, Equal.sym(Nat, Mt.Digits(j, Dg.Lose(diff, g)), Dg.Lose(Nat.add(diff, r), g), rhs))

# Pure numeric case
# -----------------

def pure.num.at(+sx: Bool, +ex: Nat, +gx: Nat, +shx: Nat, +sy: Bool, +ey: Nat, +gy: Nat, +shy: Nat, +c0: Nat,
  +hc0: {c0 == U32.to_nat(65234) : Nat},
  +fx: Ne.Fits(24n, gx), +mx: Li.Le(ex, 253n), +lshx: Li.Le(shx, 23n), +ta: Dg.Top(23n, Q.times2(shx, gx)),
  +fy: Ne.Fits(24n, gy), +my: Li.Le(ey, 253n), +lshy: Li.Le(shy, 23n), +tb: Dg.Top(23n, Q.times2(shy, gy)),
  +nzy: {Nat.is_eq(gy, 0n) == False{} : Bool},
  qt: Sigma<&2, &2, Nat, j => K.P2(Li.Le(25n, j), K.P2(Li.Le(j, 26n), Dg.Top(j, Nat.div(Q.times2(26n, Q.times2(shx, gx)), 1n+K.pred(Q.times2(shy, gy))))))>) ->
  {Ro.Round(Ro.Sign(Bool.xor(sx, sy)), DivFE(U32.sub(Gr.U(1n+ex), Gr.U(shx)), U32.sub(Gr.U(1n+ey), Gr.U(shy))), DivFM(Gr.U(Q.times2(shx, gx)), Gr.U(Q.times2(shy, gy)))) ==
    Mt.Out(73n, Fl.Float.Class.num{Fl.Float.Real.div(23n, 24n, Bool.xor(sx, sy), Fl.Float.Real{sx, N.from(24n, gx), Vi.Low(ex)}, Fl.Float.Real{sy, N.from(24n, gy), Vi.Low(ey)})}) : U32}:
  (+j, jt) = qt
  (+lj25, jt2) = jt
  (+lj26, topq) = jt2
  +s = Bool.xor(sx, sy)
  +a = Q.times2(shx, gx)
  +b = Q.times2(shy, gy)
  +cb = K.pred(b)
  +eb = pos.pred(b, Vi.some.of(b, tb))
  +tb1 = {(%Equal.sym(Nat, 1n+cb, b, eb) : Dg.Top(23n, _); tb) : Dg.Top(23n, 1n+cb)}
  +q = Nat.div(Q.times2(26n, a), 1n+cb)
  +r = Nat.mod(Q.times2(26n, a), 1n+cb)
  +m = Dg.Jam(Bool.not(Nat.is_eq(r, 0n)), q)
  +efm = {(%eb : {DivFM(Gr.U(a), Gr.U(_)) == Gr.U(m) : U32}; div.fm.eq(a, cb, Dg.fits.of(23n, a, ta), Dg.fits.of(23n, 1n+cb, tb1))) : {DivFM(Gr.U(a), Gr.U(b)) == Gr.U(m) : U32}}
  +topm = top.jam(j, Bool.not(Nat.is_eq(r, 0n)), q, Li.le([j], [Li.Two{Li.E.k{25n}, Li.E.v{0n}}], Li.E.k{1n}, Li.E.v{0n}, (lj25, Unit{}), {==}), topq)
  +gspec = Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Q.times2(49n, gx), gy), 0n)), Nat.div(Q.times2(49n, gx), gy))
  +qspec = U32.add(U32.sub(U32.sub(Vi.Low(ex), Vi.Low(ey)), 49), 65536)
  +diff = Nat.sub(Nat.add(23n, shy), shx)
  +ediff = K.le.sub(shx, Nat.add(23n, shy), Li.le([shx, shy], [Li.Two{Li.E.v{0n}, Li.E.k{23n}}], Li.E.v{0n}, Li.E.a{Li.E.k{23n}, Li.E.v{1n}}, (lshx, Unit{}), {==}))
  +cy = K.pred(gy)
  +ecy = pos.pred(gy, nzy)
  +esc1 = div.scale(shy, Q.times2(49n, gx), cy)
  +e49 = {(%Dg.times2.add(49n, shy, gx) : Dg.Eq(_, Q.times2(diff, Q.times2(26n, a)));
    %Dg.times2.add(26n, diff, a) : Dg.Eq(Q.times2(Nat.add(49n, shy), gx), _);
    %Dg.times2.add(shx, Nat.add(26n, diff), gx) : Dg.Eq(Q.times2(Nat.add(49n, shy), gx), _);
    Equal.cong(Nat, Nat, k => Q.times2(k, gx), Nat.add(49n, shy), Nat.add(shx, Nat.add(26n, diff)), Li.eq([shy, shx, diff], [Li.Two{Li.E.a{Li.E.k{23n}, Li.E.v{0n}}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}}], Li.E.a{Li.E.k{49n}, Li.E.v{0n}}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.k{26n}, Li.E.v{2n}}}, (Li.flip(Li.E.a{Li.E.v{1n}, Li.E.v{2n}}, Li.E.a{Li.E.k{23n}, Li.E.v{0n}}, [shy, shx, diff], ediff), Unit{}), {==}, {==}))) : Dg.Eq(Q.times2(shy, Q.times2(49n, gx)), Q.times2(diff, Q.times2(26n, a)))}
  +egspec = {(%ecy : Dg.Eq(Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Q.times2(49n, gx), _), 0n)), Nat.div(Q.times2(49n, gx), _)), Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Q.times2(diff, Q.times2(26n, a)), 1n+cb), 0n)), Nat.div(Q.times2(diff, Q.times2(26n, a)), 1n+cb)));
    %K.p2.fst(Dg.Eq(Nat.div(Q.times2(shy, Q.times2(49n, gx)), Q.times2(shy, 1n+cy)), Nat.div(Q.times2(49n, gx), 1n+cy)), Dg.Eq(Nat.mod(Q.times2(shy, Q.times2(49n, gx)), Q.times2(shy, 1n+cy)), Q.times2(shy, Nat.mod(Q.times2(49n, gx), 1n+cy))), esc1) :
      Dg.Eq(Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Q.times2(49n, gx), 1n+cy), 0n)), _), Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Q.times2(diff, Q.times2(26n, a)), 1n+cb), 0n)), Nat.div(Q.times2(diff, Q.times2(26n, a)), 1n+cb)));
    %times2.is.zero(shy, Nat.mod(Q.times2(49n, gx), 1n+cy)) : Dg.Eq(Dg.Jam(Bool.not(_), Nat.div(Q.times2(shy, Q.times2(49n, gx)), Q.times2(shy, 1n+cy))), Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Q.times2(diff, Q.times2(26n, a)), 1n+cb), 0n)), Nat.div(Q.times2(diff, Q.times2(26n, a)), 1n+cb)));
    %K.p2.snd(Dg.Eq(Nat.div(Q.times2(shy, Q.times2(49n, gx)), Q.times2(shy, 1n+cy)), Nat.div(Q.times2(49n, gx), 1n+cy)), Dg.Eq(Nat.mod(Q.times2(shy, Q.times2(49n, gx)), Q.times2(shy, 1n+cy)), Q.times2(shy, Nat.mod(Q.times2(49n, gx), 1n+cy))), esc1) :
      Dg.Eq(Dg.Jam(Bool.not(Nat.is_eq(_, 0n)), Nat.div(Q.times2(shy, Q.times2(49n, gx)), Q.times2(shy, 1n+cy))), Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Q.times2(diff, Q.times2(26n, a)), 1n+cb), 0n)), Nat.div(Q.times2(diff, Q.times2(26n, a)), 1n+cb)));
    %Equal.sym(Nat, 1n+cy, gy, ecy) : Dg.Eq(Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Q.times2(shy, Q.times2(49n, gx)), Q.times2(shy, _)), 0n)), Nat.div(Q.times2(shy, Q.times2(49n, gx)), Q.times2(shy, _))), Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Q.times2(diff, Q.times2(26n, a)), 1n+cb), 0n)), Nat.div(Q.times2(diff, Q.times2(26n, a)), 1n+cb)));
    %Equal.sym(Nat, Q.times2(shy, Q.times2(49n, gx)), Q.times2(diff, Q.times2(26n, a)), e49) : Dg.Eq(Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(_, b), 0n)), Nat.div(_, b)), Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Q.times2(diff, Q.times2(26n, a)), 1n+cb), 0n)), Nat.div(Q.times2(diff, Q.times2(26n, a)), 1n+cb)));
    %eb : Dg.Eq(Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Q.times2(diff, Q.times2(26n, a)), _), 0n)), Nat.div(Q.times2(diff, Q.times2(26n, a)), _)), Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Q.times2(diff, Q.times2(26n, a)), 1n+cb), 0n)), Nat.div(Q.times2(diff, Q.times2(26n, a)), 1n+cb)));
    {==}) : Dg.Eq(gspec, Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Q.times2(diff, Q.times2(26n, a)), 1n+cb), 0n)), Nat.div(Q.times2(diff, Q.times2(26n, a)), 1n+cb)))}
  +elose = {(%Equal.sym(Nat, gspec, Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Q.times2(diff, Q.times2(26n, a)), 1n+cb), 0n)), Nat.div(Q.times2(diff, Q.times2(26n, a)), 1n+cb)), egspec) : Dg.Eq(Dg.Lose(diff, _), m);
    lose.div(diff, Q.times2(26n, a), cb)) : Dg.Eq(Dg.Lose(diff, gspec), m)}
  +k = Nat.add(j, diff)
  +topg = top.unlose(diff, j, gspec, Li.le([j], [Li.Two{Li.E.k{25n}, Li.E.v{0n}}], Li.E.k{1n}, Li.E.v{0n}, (lj25, Unit{}), {==}), (%Equal.sym(Nat, Dg.Lose(diff, gspec), m, elose) : Dg.Top(j, _); topm))
  +lk72 = {Li.le([j, diff, shy, shx], [Li.Two{Li.E.v{0n}, Li.E.k{26n}}, Li.Two{Li.E.v{2n}, Li.E.k{23n}}, Li.Two{Li.E.a{Li.E.v{3n}, Li.E.v{1n}}, Li.E.a{Li.E.k{23n}, Li.E.v{2n}}}], Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.k{72n}, (lj26, (lshy, (Li.eq.le(Li.Ev(Li.E.a{Li.E.v{3n}, Li.E.v{1n}}, [j, diff, shy, shx]), Li.Ev(Li.E.a{Li.E.k{23n}, Li.E.v{2n}}, [j, diff, shy, shx]), ediff), Unit{}))), {==}) : Li.Le(k, 72n)}
  +fg = {(%K.le.sub(1n+k, 73n, lk72) : Ne.Fits(_, gspec); N.fits.more(1n+k, Nat.sub(73n, 1n+k), gspec, Dg.fits.of(k, gspec, topg))) : Ne.Fits(73n, gspec)}
  +edig = {(%elose : Dg.Eq(Mt.Digits(k, gspec), Mt.Digits(j, _)); digits.div.eq(diff, j, gspec, lj25)) : Dg.Eq(Mt.Digits(k, gspec), Mt.Digits(j, m))}
  +fe = DivFE(U32.sub(Gr.U(1n+ex), Gr.U(shx)), U32.sub(Gr.U(1n+ey), Gr.U(shy)))
  +rem = Nat.sub(276n, Nat.add(ey, shx))
  +erem = K.le.sub(Nat.add(ey, shx), 276n, Li.le([ey, shx], [Li.Two{Li.E.v{0n}, Li.E.k{253n}}, Li.Two{Li.E.v{1n}, Li.E.k{23n}}], Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.k{276n}, (my, (lshx, Unit{})), {==}))
  +off = Nat.add(Nat.add(ex, shy), Nat.add(j, rem))
  +xexp = Nat.add(c0, off)
  +fxexp = Su.fits.sum(c0, off, 30n, off65234.fits(c0, hc0), N.fits.le(30n, off, 578n, Li.le([ex, shy, j, rem, ey, shx], [Li.Two{Li.E.v{0n}, Li.E.k{253n}}, Li.Two{Li.E.v{1n}, Li.E.k{23n}}, Li.Two{Li.E.v{2n}, Li.E.k{26n}}, Li.Two{Li.E.a{Li.E.a{Li.E.v{4n}, Li.E.v{5n}}, Li.E.v{3n}}, Li.E.k{276n}}], Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.a{Li.E.v{2n}, Li.E.v{3n}}}, Li.E.k{578n}, (mx, (lshy, (lj26, (Li.eq.le(Li.Ev(Li.E.a{Li.E.a{Li.E.v{4n}, Li.E.v{5n}}, Li.E.v{3n}}, [ex, shy, j, rem, ey, shx]), Li.Ev(Li.E.k{276n}, [ex, shy, j, rem, ey, shx]), erem), Unit{})))), {==}), fits.bound578()))
  +ec0 = off65234.eq(c0, hc0)
  +ec0sum = {(%Equal.sym(U32, 65234, Gr.U(c0), ec0) : {U32.add(_, Gr.U(off)) == Gr.U(xexp) : U32};
    Equal.sym(U32, Gr.U(xexp), U32.add(Gr.U(c0), Gr.U(off)), Gr.nat(c0, off))) : {U32.add(65234, Gr.U(off)) == Gr.U(xexp) : U32}}
  +eu276 = {(%erem : {U32.add(65234, Gr.U(off)) == U32.add(U32.sub(U32.add(65234, Gr.U(_)), U32.add(Gr.U(ey), Gr.U(shx))), U32.add(U32.add(Gr.U(ex), Gr.U(shy)), Gr.U(j))) : U32};
    Gr.eq([ex, shy, j, rem, ey, shx], [], Gr.G.a{Gr.G.k{65234}, Gr.G.n{Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.a{Li.E.v{2n}, Li.E.v{3n}}}}}, Gr.G.a{Gr.G.s{Gr.G.a{Gr.G.k{65234}, Gr.G.n{Li.E.a{Li.E.a{Li.E.v{4n}, Li.E.v{5n}}, Li.E.v{3n}}}}, Gr.G.a{Gr.G.n{Li.E.v{4n}}, Gr.G.n{Li.E.v{5n}}}}, Gr.G.a{Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.n{Li.E.v{1n}}}, Gr.G.n{Li.E.v{2n}}}}, {==})) :
    {U32.add(65234, Gr.U(off)) == U32.add(U32.sub(U32.add(65234, 276), U32.add(Gr.U(ey), Gr.U(shx))), U32.add(U32.add(Gr.U(ex), Gr.U(shy)), Gr.U(j))) : U32}}
  +eq_fe = {Equal.trans(U32, U32.add(U32.add(fe, 65378), Gr.U(j)), U32.add(65234, Gr.U(off)), Gr.U(xexp),
    Equal.trans(U32, U32.add(U32.add(fe, 65378), Gr.U(j)), U32.add(U32.sub(U32.add(65234, 276), U32.add(Gr.U(ey), Gr.U(shx))), U32.add(U32.add(Gr.U(ex), Gr.U(shy)), Gr.U(j))), U32.add(65234, Gr.U(off)),
      Gr.eq([ex, shx, ey, shy, j], [], Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.s{Gr.G.s{Gr.G.n{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}}, Gr.G.n{Li.E.v{1n}}}, Gr.G.s{Gr.G.n{Li.E.a{Li.E.k{1n}, Li.E.v{2n}}}, Gr.G.n{Li.E.v{3n}}}}, Gr.G.k{132}}, Gr.G.k{65378}}, Gr.G.n{Li.E.v{4n}}}, Gr.G.a{Gr.G.s{Gr.G.a{Gr.G.k{65234}, Gr.G.k{276}}, Gr.G.a{Gr.G.n{Li.E.v{2n}}, Gr.G.n{Li.E.v{1n}}}}, Gr.G.a{Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.n{Li.E.v{3n}}}, Gr.G.n{Li.E.v{4n}}}}, {==}),
      Equal.sym(U32, U32.add(65234, Gr.U(off)), U32.add(U32.sub(U32.add(65234, 276), U32.add(Gr.U(ey), Gr.U(shx))), U32.add(U32.add(Gr.U(ex), Gr.U(shy)), Gr.U(j))), eu276)),
    ec0sum) : {U32.add(U32.add(fe, 65378), Gr.U(j)) == Gr.U(xexp) : U32}}
  +eq_q = {Equal.trans(U32, U32.add(qspec, Gr.U(k)), U32.add(U32.add(fe, 65378), Gr.U(j)), Gr.U(xexp),
    Equal.trans(U32, U32.add(qspec, Gr.U(k)),
      U32.add(U32.sub(U32.add(U32.sub(U32.sub(Vi.Low(ex), Vi.Low(ey)), 49), 65536), Gr.U(shx)), U32.add(Gr.U(j), Gr.U(Nat.add(shx, diff)))),
      U32.add(U32.add(fe, 65378), Gr.U(j)),
      Gr.eq([ex, ey, j, diff, shx], [], Gr.G.a{Gr.G.a{Gr.G.s{Gr.G.s{Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.k{65387}}, Gr.G.a{Gr.G.n{Li.E.v{1n}}, Gr.G.k{65387}}}, Gr.G.k{49}}, Gr.G.k{65536}}, Gr.G.n{Li.E.a{Li.E.v{2n}, Li.E.v{3n}}}}, Gr.G.a{Gr.G.s{Gr.G.a{Gr.G.s{Gr.G.s{Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.k{65387}}, Gr.G.a{Gr.G.n{Li.E.v{1n}}, Gr.G.k{65387}}}, Gr.G.k{49}}, Gr.G.k{65536}}, Gr.G.n{Li.E.v{4n}}}, Gr.G.a{Gr.G.n{Li.E.v{2n}}, Gr.G.n{Li.E.a{Li.E.v{4n}, Li.E.v{3n}}}}}, {==}),
      (%Equal.sym(Nat, Nat.add(shx, diff), Nat.add(23n, shy), ediff) :
        {U32.add(U32.sub(U32.add(U32.sub(U32.sub(Vi.Low(ex), Vi.Low(ey)), 49), 65536), Gr.U(shx)), U32.add(Gr.U(j), Gr.U(_))) == U32.add(U32.add(fe, 65378), Gr.U(j)) : U32};
       Gr.eq([ex, ey, shx, j, shy], [], Gr.G.a{Gr.G.s{Gr.G.a{Gr.G.s{Gr.G.s{Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.k{65387}}, Gr.G.a{Gr.G.n{Li.E.v{1n}}, Gr.G.k{65387}}}, Gr.G.k{49}}, Gr.G.k{65536}}, Gr.G.n{Li.E.v{2n}}}, Gr.G.a{Gr.G.n{Li.E.v{3n}}, Gr.G.n{Li.E.a{Li.E.k{23n}, Li.E.v{4n}}}}}, Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.s{Gr.G.s{Gr.G.n{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}}, Gr.G.n{Li.E.v{2n}}}, Gr.G.s{Gr.G.n{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}}, Gr.G.n{Li.E.v{4n}}}}, Gr.G.k{132}}, Gr.G.k{65378}}, Gr.G.n{Li.E.v{3n}}}, {==}))),
    eq_fe) : {U32.add(qspec, Gr.U(k)) == Gr.U(xexp) : U32}}
  %Equal.sym(Fl.Float.Real<73n>, Fl.Float.Real.div(23n, 24n, s, Fl.Float.Real{sx, N.from(24n, gx), Vi.Low(ex)}, Fl.Float.Real{sy, N.from(24n, gy), Vi.Low(ey)}),
    Fl.Float.Real{s, N.from(73n, gspec), qspec}, real.div.eq2(s, sx, sy, gx, gy, Vi.Low(ex), Vi.Low(ey), fx, fy, nzy)) :
    {Ro.Round(Ro.Sign(s), fe, DivFM(Gr.U(a), Gr.U(b))) == Mt.Out(73n, Fl.Float.Class.num{_}) : U32}
  %Equal.sym(U32, DivFM(Gr.U(a), Gr.U(b)), Gr.U(m), efm) : {Ro.Round(Ro.Sign(s), fe, _) == Mt.Out(73n, Mt.Num(72n, s, gspec, qspec)) : U32}
  Mt.meet(72n, s, gspec, qspec, k, xexp, m, fe, j, topg, fg, lk72, fxexp, eq_q, topm, Li.le([j], [Li.Two{Li.E.v{0n}, Li.E.k{26n}}], Li.E.v{0n}, Li.E.k{31n}, (lj26, Unit{}), {==}), eq_fe, edig)

def pure.num.core(+sx: Bool, +ex: Nat, +gx: Nat, +shx: Nat, +sy: Bool, +ey: Nat, +gy: Nat, +shy: Nat, +c0: Nat,
  +hc0: {c0 == U32.to_nat(65234) : Nat},
  +fx: Ne.Fits(24n, gx), +mx: Li.Le(ex, 253n), +lshx: Li.Le(shx, 23n), +ta: Dg.Top(23n, Q.times2(shx, gx)),
  +fy: Ne.Fits(24n, gy), +my: Li.Le(ey, 253n), +lshy: Li.Le(shy, 23n), +tb: Dg.Top(23n, Q.times2(shy, gy)),
  +nzy: {Nat.is_eq(gy, 0n) == False{} : Bool}) ->
  {Ro.Round(Ro.Sign(Bool.xor(sx, sy)), DivFE(U32.sub(Gr.U(1n+ex), Gr.U(shx)), U32.sub(Gr.U(1n+ey), Gr.U(shy))), DivFM(Gr.U(Q.times2(shx, gx)), Gr.U(Q.times2(shy, gy)))) ==
    Mt.Out(73n, Fl.Float.Class.num{Fl.Float.Real.div(23n, 24n, Bool.xor(sx, sy), Fl.Float.Real{sx, N.from(24n, gx), Vi.Low(ex)}, Fl.Float.Real{sy, N.from(24n, gy), Vi.Low(ey)})}) : U32}:
  +a = Q.times2(shx, gx)
  +b = Q.times2(shy, gy)
  +cb = K.pred(b)
  +eb = pos.pred(b, Vi.some.of(b, tb))
  +tb1 = {(%Equal.sym(Nat, 1n+cb, b, eb) : Dg.Top(23n, _); tb) : Dg.Top(23n, 1n+cb)}
  pure.num.at(sx, ex, gx, shx, sy, ey, gy, shy, c0, hc0, fx, mx, lshx, ta, fy, my, lshy, tb, nzy, div.q.top(a, cb, 1n, {==}, ta, tb1))

# Wait: in eq_q above, ediff has (shx + diff = 23n + shy), which is not in the U32 expression unless we rewrite U(shx + diff) first!
# Let's do eq_q cleanly via U(shx + diff) = U(23n + shy) -> U(diff) = U(23n + shy) - U(shx)!

# All 16 cases of View x View
# ---------------------------

def zero.class(s: Bool) -> {Cl.Class(Me.Word.of(Ro.Sign(s))) == Fl.Float.Class.zero{s} : Fl.Float.Class<24n>}:
  match s:
    case True{}:
      {==}
    case False{}:
      {==}

def inf.class(s: Bool) -> {Cl.Class(Me.Word.of(U32{Fi.Inf(s)})) == Fl.Float.Class.inf{s} : Fl.Float.Class<24n>}:
  match s:
    case True{}:
      {==}
    case False{}:
      {==}

def div.class.nan.l(+cx: Bool, b: Fl.Float.Class<24n>) -> {Mt.Out(73n, Fl.Float.div.class(23n, 24n, Fl.Float.Class.nan{cx}, b)) == 2143289344 : U32}:
  match b:
    case Fl.Float.Class.nan{_}:
      {==}
    case Fl.Float.Class.inf{_}:
      {==}
    case Fl.Float.Class.zero{_}:
      {==}
    case Fl.Float.Class.num{_}:
      {==}

def div.class.nan.r(a: Fl.Float.Class<24n>, +cy: Bool) -> {Mt.Out(73n, Fl.Float.div.class(23n, 24n, a, Fl.Float.Class.nan{cy})) == 2143289344 : U32}:
  match a:
    case Fl.Float.Class.nan{_}:
      {==}
    case Fl.Float.Class.inf{_}:
      {==}
    case Fl.Float.Class.zero{_}:
      {==}
    case Fl.Float.Class.num{_}:
      {==}

def or.mid.one(a: U32, b: U32) -> {U32.is_ne(U32.or(a, U32.or(1, b)), 0) == True{} : Bool}:
  match a b:
    case U32{WCon{+ba, +ta}} U32{WCon{_, +tb}}:
      %Equal.sym(Bool, Bool.or(ba, True{}), True{}, K.or.t(ba)) : {U32.is_ne(U32{WCon{_, Word.or(31n, ta, Word.or(31n, Word.zero(31n), tb))}}, 0) == True{} : Bool}
      ne.odd(Word.or(31n, ta, Word.or(31n, Word.zero(31n), tb)))

def word.zero.and(n: Nat, w: Word(n)) -> {Word.and(n, Word.zero(n), w) == Word.zero(n) : Word(n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{_, +t}:
      W.con.eq(p, False{}, Word.and(p, Word.zero(p), t), Word.zero(p), word.zero.and(p, t))

def zero.and(b: U32) -> {U32.and(0, b) == 0 : U32}:
  match b:
    case U32{+w}:
      Equal.cong(Word(32n), U32, v => U32{v}, Word.and(32n, Word.zero(32n), w), Word.zero(32n), word.zero.and(32n, w))

def pure.nan.l(+x: U32, +y: U32, +cx: Bool, +clx: {Cl.Class(Me.Word.of(x)) == Fl.Float.Class.nan{cx} : Fl.Float.Class<24n>}, +gtx: {U32.cmp(Vi.Abs(x), 2139095040) == GT{} : Cmp}) ->
  {Div(x, y) == U32{F32.Float32.div(Me.Word.of(x), Me.Word.of(y))} : U32}:
  +ylt = u32.gt.lt(Vi.Abs(x), 2139095040, gtx)
  +ay = Swap(Vi.Abs(y))
  +rest = U32.or(Me.Bit(U32.is_lt(2139095040, ay)), U32.or(U32.and(Me.Bit(U32.is_eq(Vi.Abs(x), 2139095040)), Me.Bit(U32.is_eq(ay, 0))), U32.and(Me.Bit(U32.is_eq(Vi.Abs(x), 0)), Me.Bit(U32.is_eq(ay, 2139095040)))))
  +ynan = {(%Equal.sym(Bool, U32.is_lt(2139095040, Vi.Abs(x)), True{}, ylt) : {U32.is_ne(U32.or(Me.Bit(_), rest), 0) == True{} : Bool}; or.one.l(rest)) : {U32.is_ne(CondNan(Vi.Abs(x), ay), 0) == True{} : Bool}}
  %Equal.sym(Bool, U32.is_ne(CondNan(Vi.Abs(x), ay), 0), True{}, ynan) :
    {Bool.pick(U32, _, 2143289344, Bool.pick(U32, U32.is_ne(CondInf(Vi.Abs(x), ay), 0), Ro.Round(SignOf(x, y), 1000, 1), Bool.pick(U32, U32.is_ne(CondNum(Vi.Abs(x), ay), 0), Ro.Round(SignOf(x, y), DivFE(NormE(Vi.Abs(x)), NormE(ay)), DivFM(NormV(Vi.Abs(x)), NormV(ay))), SignOf(x, y)))) == Mt.Out(73n, Fl.Float.div.class(23n, 24n, Cl.Class(Me.Word.of(x)), Cl.Class(Me.Word.of(y)))) : U32}
  %Equal.sym(Fl.Float.Class<24n>, Cl.Class(Me.Word.of(x)), Fl.Float.Class.nan{cx}, clx) : {2143289344 == Mt.Out(73n, Fl.Float.div.class(23n, 24n, _, Cl.Class(Me.Word.of(y)))) : U32}
  Equal.sym(U32, Mt.Out(73n, Fl.Float.div.class(23n, 24n, Fl.Float.Class.nan{cx}, Cl.Class(Me.Word.of(y)))), 2143289344, div.class.nan.l(cx, Cl.Class(Me.Word.of(y))))

def pure.nan.r(+x: U32, +y: U32, +cy: Bool, +cly: {Cl.Class(Me.Word.of(y)) == Fl.Float.Class.nan{cy} : Fl.Float.Class<24n>}, +gty: {U32.cmp(Vi.Abs(y), 2139095040) == GT{} : Cmp}) ->
  {Div(x, y) == U32{F32.Float32.div(Me.Word.of(x), Me.Word.of(y))} : U32}:
  +eswap = swap.keep(Vi.Abs(y), u32.gt.nz(Vi.Abs(y), gty), u32.cmp.ne.gt(Vi.Abs(y), 2139095040, gty))
  +ylt = u32.gt.lt(Vi.Abs(y), 2139095040, gty)
  +ax = Vi.Abs(x)
  +ay = Swap(Vi.Abs(y))
  +rest = U32.or(U32.and(Me.Bit(U32.is_eq(ax, 2139095040)), Me.Bit(U32.is_eq(Vi.Abs(y), 0))), U32.and(Me.Bit(U32.is_eq(ax, 0)), Me.Bit(U32.is_eq(Vi.Abs(y), 2139095040))))
  +ynan = {(%Equal.sym(U32, ay, Vi.Abs(y), eswap) : {U32.is_ne(CondNan(ax, _), 0) == True{} : Bool};
    %Equal.sym(Bool, U32.is_lt(2139095040, Vi.Abs(y)), True{}, ylt) : {U32.is_ne(U32.or(Me.Bit(U32.is_lt(2139095040, ax)), U32.or(Me.Bit(_), rest)), 0) == True{} : Bool};
    or.mid.one(Me.Bit(U32.is_lt(2139095040, ax)), rest)) : {U32.is_ne(CondNan(ax, ay), 0) == True{} : Bool}}
  %Equal.sym(Bool, U32.is_ne(CondNan(ax, ay), 0), True{}, ynan) :
    {Bool.pick(U32, _, 2143289344, Bool.pick(U32, U32.is_ne(CondInf(ax, ay), 0), Ro.Round(SignOf(x, y), 1000, 1), Bool.pick(U32, U32.is_ne(CondNum(ax, ay), 0), Ro.Round(SignOf(x, y), DivFE(NormE(ax), NormE(ay)), DivFM(NormV(ax), NormV(ay))), SignOf(x, y)))) == Mt.Out(73n, Fl.Float.div.class(23n, 24n, Cl.Class(Me.Word.of(x)), Cl.Class(Me.Word.of(y)))) : U32}
  %Equal.sym(Fl.Float.Class<24n>, Cl.Class(Me.Word.of(y)), Fl.Float.Class.nan{cy}, cly) : {2143289344 == Mt.Out(73n, Fl.Float.div.class(23n, 24n, Cl.Class(Me.Word.of(x)), _)) : U32}
  Equal.sym(U32, Mt.Out(73n, Fl.Float.div.class(23n, 24n, Cl.Class(Me.Word.of(x)), Fl.Float.Class.nan{cy})), 2143289344, div.class.nan.r(Cl.Class(Me.Word.of(x)), cy))

def pure.zero.zero(sx: Bool, sy: Bool) ->
  {Div(Ro.Sign(sx), Ro.Sign(sy)) == U32{F32.Float32.div(Me.Word.of(Ro.Sign(sx)), Me.Word.of(Ro.Sign(sy)))} : U32}:
  match sx sy:
    case False{} False{}:
      {==}
    case False{} True{}:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      {==}

def pure.inf.inf(sx: Bool, sy: Bool) ->
  {Div(U32{Fi.Inf(sx)}, U32{Fi.Inf(sy)}) == U32{F32.Float32.div(Me.Word.of(U32{Fi.Inf(sx)}), Me.Word.of(U32{Fi.Inf(sy)}))} : U32}:
  match sx sy:
    case False{} False{}:
      {==}
    case False{} True{}:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      {==}

def pure.inf.zero(sx: Bool, sy: Bool) ->
  {Div(U32{Fi.Inf(sx)}, Ro.Sign(sy)) == U32{F32.Float32.div(Me.Word.of(U32{Fi.Inf(sx)}), Me.Word.of(Ro.Sign(sy)))} : U32}:
  match sx sy:
    case False{} False{}:
      {==}
    case False{} True{}:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      {==}

def pure.zero.inf(sx: Bool, sy: Bool) ->
  {Div(Ro.Sign(sx), U32{Fi.Inf(sy)}) == U32{F32.Float32.div(Me.Word.of(Ro.Sign(sx)), Me.Word.of(U32{Fi.Inf(sy)}))} : U32}:
  match sx sy:
    case False{} False{}:
      {==}
    case False{} True{}:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      {==}

def num.sig(+x: U32, +s: Bool, +e: Nat, +g: Nat, +sz: {x == Vi.X(s, Cl.Size(e, g)) : U32}) -> {Vi.Sig(x) == Ro.Sign(s) : U32}:
  %Equal.sym(U32, x, Vi.X(s, Cl.Size(e, g)), sz) : {Vi.Sig(_) == Ro.Sign(s) : U32}
  Vi.sign(s, Cl.Size(e, g))

def pure.zero.num(+sx: Bool, +y: U32, +sy: Bool, +ey: Nat, +gy: Nat, +hy: Vi.Number<y, sy, ey, gy>) ->
  {Div(Ro.Sign(sx), y) == U32{F32.Float32.div(Me.Word.of(Ro.Sign(sx)), Me.Word.of(y))} : U32}:
  match hy:
    case Vi.Number{+szy, +cly, +fgy, +mey, +ally, +somey, _, _, _, +lessy}:
      +hs = sign.eq(Ro.Sign(sx), y, sx, sy, sig.zero(sx), num.sig(y, sy, ey, gy, szy))
      +ynz = num.abs.nz2(y, sy, ey, gy, szy, ally, somey)
      +yninf = u32.cmp.ne.lt(Vi.Abs(y), 2139095040, lessy)
      +ynlt = u32.lt.flip(Vi.Abs(y), 2139095040, Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), U32.cmp(Vi.Abs(y), 2139095040), LT{}, lessy))
      +esw = swap.keep(Vi.Abs(y), ynz, yninf)
      %Equal.sym(U32, Vi.Abs(Ro.Sign(sx)), 0, abs.zero(sx)) :
        {Bool.pick(U32, U32.is_ne(CondNan(_, Swap(Vi.Abs(y))), 0), 2143289344, Bool.pick(U32, U32.is_ne(CondInf(_, Swap(Vi.Abs(y))), 0), Ro.Round(SignOf(Ro.Sign(sx), y), 1000, 1), Bool.pick(U32, U32.is_ne(CondNum(_, Swap(Vi.Abs(y))), 0), Ro.Round(SignOf(Ro.Sign(sx), y), DivFE(NormE(_), NormE(Swap(Vi.Abs(y)))), DivFM(NormV(_), NormV(Swap(Vi.Abs(y))))), SignOf(Ro.Sign(sx), y)))) == Mt.Out(73n, Fl.Float.div.class(23n, 24n, Cl.Class(Me.Word.of(Ro.Sign(sx))), Cl.Class(Me.Word.of(y)))) : U32}
      %Equal.sym(U32, Swap(Vi.Abs(y)), Vi.Abs(y), esw) :
        {Bool.pick(U32, U32.is_ne(CondNan(0, _), 0), 2143289344, Bool.pick(U32, U32.is_ne(CondInf(0, _), 0), Ro.Round(SignOf(Ro.Sign(sx), y), 1000, 1), Bool.pick(U32, U32.is_ne(CondNum(0, _), 0), Ro.Round(SignOf(Ro.Sign(sx), y), DivFE(NormE(0), NormE(_)), DivFM(NormV(0), NormV(_))), SignOf(Ro.Sign(sx), y)))) == Mt.Out(73n, Fl.Float.div.class(23n, 24n, Cl.Class(Me.Word.of(Ro.Sign(sx))), Cl.Class(Me.Word.of(y)))) : U32}
      %Equal.sym(Bool, U32.is_lt(2139095040, Vi.Abs(y)), False{}, ynlt) :
        {Bool.pick(U32, U32.is_ne(U32.or(0, U32.or(Me.Bit(_), U32.or(U32.and(0, Me.Bit(U32.is_eq(Vi.Abs(y), 0))), U32.and(1, Me.Bit(U32.is_eq(Vi.Abs(y), 2139095040)))))), 0), 2143289344, Bool.pick(U32, U32.is_ne(U32.or(0, Me.Bit(U32.is_eq(Vi.Abs(y), 2139095040))), 0), Ro.Round(SignOf(Ro.Sign(sx), y), 1000, 1), Bool.pick(U32, U32.is_ne(U32.and(0, Me.Bit(U32.is_ne(Vi.Abs(y), 0))), 0), Ro.Round(SignOf(Ro.Sign(sx), y), DivFE(NormE(0), NormE(Vi.Abs(y))), DivFM(NormV(0), NormV(Vi.Abs(y)))), SignOf(Ro.Sign(sx), y)))) == Mt.Out(73n, Fl.Float.div.class(23n, 24n, Cl.Class(Me.Word.of(Ro.Sign(sx))), Cl.Class(Me.Word.of(y)))) : U32}
      %Equal.sym(Bool, U32.is_eq(Vi.Abs(y), 2139095040), False{}, yninf) :
        {Bool.pick(U32, U32.is_ne(U32.or(0, U32.or(0, U32.or(U32.and(0, Me.Bit(U32.is_eq(Vi.Abs(y), 0))), U32.and(1, Me.Bit(_))))), 0), 2143289344, Bool.pick(U32, U32.is_ne(U32.or(0, Me.Bit(_)), 0), Ro.Round(SignOf(Ro.Sign(sx), y), 1000, 1), Bool.pick(U32, U32.is_ne(U32.and(0, Me.Bit(U32.is_ne(Vi.Abs(y), 0))), 0), Ro.Round(SignOf(Ro.Sign(sx), y), DivFE(NormE(0), NormE(Vi.Abs(y))), DivFM(NormV(0), NormV(Vi.Abs(y)))), SignOf(Ro.Sign(sx), y)))) == Mt.Out(73n, Fl.Float.div.class(23n, 24n, Cl.Class(Me.Word.of(Ro.Sign(sx))), Cl.Class(Me.Word.of(y)))) : U32}
      %Equal.sym(U32, U32.and(0, Me.Bit(U32.is_eq(Vi.Abs(y), 0))), 0, zero.and(Me.Bit(U32.is_eq(Vi.Abs(y), 0)))) :
        {Bool.pick(U32, U32.is_ne(U32.or(0, U32.or(0, U32.or(_, 0))), 0), 2143289344, Bool.pick(U32, False{}, Ro.Round(SignOf(Ro.Sign(sx), y), 1000, 1), Bool.pick(U32, U32.is_ne(U32.and(0, Me.Bit(U32.is_ne(Vi.Abs(y), 0))), 0), Ro.Round(SignOf(Ro.Sign(sx), y), DivFE(NormE(0), NormE(Vi.Abs(y))), DivFM(NormV(0), NormV(Vi.Abs(y)))), SignOf(Ro.Sign(sx), y)))) == Mt.Out(73n, Fl.Float.div.class(23n, 24n, Cl.Class(Me.Word.of(Ro.Sign(sx))), Cl.Class(Me.Word.of(y)))) : U32}
      %Equal.sym(U32, U32.and(0, Me.Bit(U32.is_ne(Vi.Abs(y), 0))), 0, zero.and(Me.Bit(U32.is_ne(Vi.Abs(y), 0)))) :
        {Bool.pick(U32, U32.is_ne(_, 0), Ro.Round(SignOf(Ro.Sign(sx), y), DivFE(NormE(0), NormE(Vi.Abs(y))), DivFM(NormV(0), NormV(Vi.Abs(y)))), SignOf(Ro.Sign(sx), y)) == Mt.Out(73n, Fl.Float.div.class(23n, 24n, Cl.Class(Me.Word.of(Ro.Sign(sx))), Cl.Class(Me.Word.of(y)))) : U32}
      %Equal.sym(Fl.Float.Class<24n>, Cl.Class(Me.Word.of(Ro.Sign(sx))), Fl.Float.Class.zero{sx}, zero.class(sx)) :
        {SignOf(Ro.Sign(sx), y) == Mt.Out(73n, Fl.Float.div.class(23n, 24n, _, Cl.Class(Me.Word.of(y)))) : U32}
      %Equal.sym(Fl.Float.Class<24n>, Cl.Class(Me.Word.of(y)), Mt.Num(23n, sy, gy, Vi.Low(ey)), cly) :
        {SignOf(Ro.Sign(sx), y) == Mt.Out(73n, Fl.Float.div.class(23n, 24n, Fl.Float.Class.zero{sx}, _)) : U32}
      Equal.trans(U32, SignOf(Ro.Sign(sx), y), Ro.Sign(Bool.xor(sx, sy)), Mt.Out(73n, Fl.Float.Class.zero{Bool.xor(sx, sy)}),
        hs, Equal.sym(U32, Mt.Out(73n, Fl.Float.Class.zero{Bool.xor(sx, sy)}), Ro.Sign(Bool.xor(sx, sy)), Mt.out.zero(73n, Bool.xor(sx, sy))))

def Div.at(+fs: U32, +ax: U32, +ay: U32, +rn: U32) -> U32:
  Bool.pick(U32, U32.is_ne(CondNan(ax, ay), 0), 2143289344,
    Bool.pick(U32, U32.is_ne(CondInf(ax, ay), 0), Ro.Round(fs, 1000, 1),
      Bool.pick(U32, U32.is_ne(CondNum(ax, ay), 0), rn, fs)))

def div.at.num.zero(+fs: U32, +ax: U32, +rn: U32,
  +xnlt: {U32.is_lt(2139095040, ax) == False{} : Bool},
  +xninf: {U32.is_eq(ax, 2139095040) == False{} : Bool},
  +xnz: {U32.is_eq(ax, 0) == False{} : Bool}) ->
  {Div.at(fs, ax, 2139095040, rn) == Ro.Round(fs, 1000, 1) : U32}:
  %Equal.sym(Bool, U32.is_lt(2139095040, ax), False{}, xnlt) :
    {Bool.pick(U32, U32.is_ne(U32.or(Me.Bit(_), U32.or(0, U32.or(U32.and(Me.Bit(U32.is_eq(ax, 2139095040)), 0), U32.and(Me.Bit(U32.is_eq(ax, 0)), 1)))), 0), 2143289344, Bool.pick(U32, U32.is_ne(U32.or(Me.Bit(U32.is_eq(ax, 2139095040)), 1), 0), Ro.Round(fs, 1000, 1), Bool.pick(U32, U32.is_ne(U32.and(Me.Bit(U32.is_ne(ax, 0)), 1), 0), rn, fs))) == Ro.Round(fs, 1000, 1) : U32}
  %Equal.sym(Bool, U32.is_eq(ax, 2139095040), False{}, xninf) :
    {Bool.pick(U32, U32.is_ne(U32.or(0, U32.or(0, U32.or(U32.and(Me.Bit(_), 0), U32.and(Me.Bit(U32.is_eq(ax, 0)), 1)))), 0), 2143289344, Bool.pick(U32, U32.is_ne(U32.or(Me.Bit(_), 1), 0), Ro.Round(fs, 1000, 1), Bool.pick(U32, U32.is_ne(U32.and(Me.Bit(U32.is_ne(ax, 0)), 1), 0), rn, fs))) == Ro.Round(fs, 1000, 1) : U32}
  %Equal.sym(Bool, U32.is_eq(ax, 0), False{}, xnz) :
    {Bool.pick(U32, U32.is_ne(U32.or(0, U32.or(0, U32.or(0, U32.and(Me.Bit(_), 1)))), 0), 2143289344, Bool.pick(U32, True{}, Ro.Round(fs, 1000, 1), Bool.pick(U32, U32.is_ne(U32.and(Me.Bit(Bool.not(_)), 1), 0), rn, fs))) == Ro.Round(fs, 1000, 1) : U32}
  {==}

def div.at.num.inf(+fs: U32, +ax: U32, +rn: U32,
  +xnlt: {U32.is_lt(2139095040, ax) == False{} : Bool},
  +xninf: {U32.is_eq(ax, 2139095040) == False{} : Bool},
  +xnz: {U32.is_eq(ax, 0) == False{} : Bool}) ->
  {Div.at(fs, ax, 0, rn) == fs : U32}:
  %Equal.sym(Bool, U32.is_lt(2139095040, ax), False{}, xnlt) :
    {Bool.pick(U32, U32.is_ne(U32.or(Me.Bit(_), U32.or(0, U32.or(U32.and(Me.Bit(U32.is_eq(ax, 2139095040)), 1), U32.and(Me.Bit(U32.is_eq(ax, 0)), 0)))), 0), 2143289344, Bool.pick(U32, U32.is_ne(U32.or(Me.Bit(U32.is_eq(ax, 2139095040)), 0), 0), Ro.Round(fs, 1000, 1), Bool.pick(U32, U32.is_ne(U32.and(Me.Bit(U32.is_ne(ax, 0)), 0), 0), rn, fs))) == fs : U32}
  %Equal.sym(Bool, U32.is_eq(ax, 2139095040), False{}, xninf) :
    {Bool.pick(U32, U32.is_ne(U32.or(0, U32.or(0, U32.or(U32.and(Me.Bit(_), 1), U32.and(Me.Bit(U32.is_eq(ax, 0)), 0)))), 0), 2143289344, Bool.pick(U32, U32.is_ne(U32.or(Me.Bit(_), 0), 0), Ro.Round(fs, 1000, 1), Bool.pick(U32, U32.is_ne(U32.and(Me.Bit(U32.is_ne(ax, 0)), 0), 0), rn, fs))) == fs : U32}
  %Equal.sym(Bool, U32.is_eq(ax, 0), False{}, xnz) :
    {Bool.pick(U32, U32.is_ne(U32.or(0, U32.or(0, U32.or(0, U32.and(Me.Bit(_), 0)))), 0), 2143289344, Bool.pick(U32, False{}, Ro.Round(fs, 1000, 1), Bool.pick(U32, U32.is_ne(U32.and(Me.Bit(Bool.not(_)), 0), 0), rn, fs))) == fs : U32}
  {==}

def pure.num.zero(+x: U32, +sx: Bool, +ex: Nat, +gx: Nat, +hx: Vi.Number<x, sx, ex, gx>, +sy: Bool) ->
  {Div(x, Ro.Sign(sy)) == U32{F32.Float32.div(Me.Word.of(x), Me.Word.of(Ro.Sign(sy)))} : U32}:
  match hx:
    case Vi.Number{+szx, +clx, +fgx, +mex, +allx, +somex, _, _, _, +lessx}:
      +hs = sign.eq(x, Ro.Sign(sy), sx, sy, num.sig(x, sx, ex, gx, szx), sig.zero(sy))
      +xnz = num.abs.nz2(x, sx, ex, gx, szx, allx, somex)
      +xninf = u32.cmp.ne.lt(Vi.Abs(x), 2139095040, lessx)
      +xnlt = u32.lt.flip(Vi.Abs(x), 2139095040, Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), U32.cmp(Vi.Abs(x), 2139095040), LT{}, lessx))
      +esw : {Swap(Vi.Abs(Ro.Sign(sy))) == 2139095040 : U32} =
        Equal.cong(U32, U32, a => Swap(a), Vi.Abs(Ro.Sign(sy)), 0, abs.zero(sy))
      +fs = SignOf(x, Ro.Sign(sy))
      +ax = Vi.Abs(x)
      +rn = Ro.Round(fs, DivFE(NormE(ax), NormE(Swap(Vi.Abs(Ro.Sign(sy))))), DivFM(NormV(ax), NormV(Swap(Vi.Abs(Ro.Sign(sy))))))
      +ediv : {Div(x, Ro.Sign(sy)) == Ro.Round(fs, 1000, 1) : U32} =
        (%Equal.sym(U32, Swap(Vi.Abs(Ro.Sign(sy))), 2139095040, esw) : {Div.at(fs, ax, _, rn) == Ro.Round(fs, 1000, 1) : U32};
         div.at.num.zero(fs, ax, rn, xnlt, xninf, xnz))
      %Equal.sym(U32, Div(x, Ro.Sign(sy)), Ro.Round(fs, 1000, 1), ediv) :
        {_ == Mt.Out(73n, Fl.Float.div.class(23n, 24n, Cl.Class(Me.Word.of(x)), Cl.Class(Me.Word.of(Ro.Sign(sy))))) : U32}
      %Equal.sym(Fl.Float.Class<24n>, Cl.Class(Me.Word.of(x)), Mt.Num(23n, sx, gx, Vi.Low(ex)), clx) :
        {Ro.Round(fs, 1000, 1) == Mt.Out(73n, Fl.Float.div.class(23n, 24n, _, Cl.Class(Me.Word.of(Ro.Sign(sy))))) : U32}
      %Equal.sym(Fl.Float.Class<24n>, Cl.Class(Me.Word.of(Ro.Sign(sy))), Fl.Float.Class.zero{sy}, zero.class(sy)) :
        {Ro.Round(fs, 1000, 1) == Mt.Out(73n, Fl.Float.div.class(23n, 24n, Mt.Num(23n, sx, gx, Vi.Low(ex)), _)) : U32}
      %Equal.sym(U32, fs, Ro.Sign(Bool.xor(sx, sy)), hs) :
        {Ro.Round(_, 1000, 1) == Mt.Out(73n, Fl.Float.Class.inf{Bool.xor(sx, sy)}) : U32}
      Equal.trans(U32, Ro.Round(Ro.Sign(Bool.xor(sx, sy)), 1000, 1), U32.or(2139095040, Ro.Sign(Bool.xor(sx, sy))), Mt.Out(73n, Fl.Float.Class.inf{Bool.xor(sx, sy)}),
        round.inf(Bool.xor(sx, sy)), Equal.sym(U32, Mt.Out(73n, Fl.Float.Class.inf{Bool.xor(sx, sy)}), U32.or(2139095040, Ro.Sign(Bool.xor(sx, sy))), Mt.out.inf(73n, Bool.xor(sx, sy))))

def pure.inf.num(+sx: Bool, +y: U32, +sy: Bool, +ey: Nat, +gy: Nat, +hy: Vi.Number<y, sy, ey, gy>) ->
  {Div(U32{Fi.Inf(sx)}, y) == U32{F32.Float32.div(Me.Word.of(U32{Fi.Inf(sx)}), Me.Word.of(y))} : U32}:
  match hy:
    case Vi.Number{+szy, +cly, +fgy, +mey, +ally, +somey, _, _, _, +lessy}:
      +hs = sign.eq(U32{Fi.Inf(sx)}, y, sx, sy, sig.inf(sx), num.sig(y, sy, ey, gy, szy))
      +ynz = num.abs.nz2(y, sy, ey, gy, szy, ally, somey)
      +yninf = u32.cmp.ne.lt(Vi.Abs(y), 2139095040, lessy)
      +ynlt = u32.lt.flip(Vi.Abs(y), 2139095040, Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), U32.cmp(Vi.Abs(y), 2139095040), LT{}, lessy))
      +esw = swap.keep(Vi.Abs(y), ynz, yninf)
      %Equal.sym(U32, Vi.Abs(U32{Fi.Inf(sx)}), 2139095040, abs.inf(sx)) :
        {Bool.pick(U32, U32.is_ne(CondNan(_, Swap(Vi.Abs(y))), 0), 2143289344, Bool.pick(U32, U32.is_ne(CondInf(_, Swap(Vi.Abs(y))), 0), Ro.Round(SignOf(U32{Fi.Inf(sx)}, y), 1000, 1), Bool.pick(U32, U32.is_ne(CondNum(_, Swap(Vi.Abs(y))), 0), Ro.Round(SignOf(U32{Fi.Inf(sx)}, y), DivFE(NormE(_), NormE(Swap(Vi.Abs(y)))), DivFM(NormV(_), NormV(Swap(Vi.Abs(y))))), SignOf(U32{Fi.Inf(sx)}, y)))) == Mt.Out(73n, Fl.Float.div.class(23n, 24n, Cl.Class(Me.Word.of(U32{Fi.Inf(sx)})), Cl.Class(Me.Word.of(y)))) : U32}
      %Equal.sym(U32, Swap(Vi.Abs(y)), Vi.Abs(y), esw) :
        {Bool.pick(U32, U32.is_ne(CondNan(2139095040, _), 0), 2143289344, Bool.pick(U32, U32.is_ne(CondInf(2139095040, _), 0), Ro.Round(SignOf(U32{Fi.Inf(sx)}, y), 1000, 1), Bool.pick(U32, U32.is_ne(CondNum(2139095040, _), 0), Ro.Round(SignOf(U32{Fi.Inf(sx)}, y), DivFE(NormE(2139095040), NormE(_)), DivFM(NormV(2139095040), NormV(_))), SignOf(U32{Fi.Inf(sx)}, y)))) == Mt.Out(73n, Fl.Float.div.class(23n, 24n, Cl.Class(Me.Word.of(U32{Fi.Inf(sx)})), Cl.Class(Me.Word.of(y)))) : U32}
      %Equal.sym(Bool, U32.is_lt(2139095040, Vi.Abs(y)), False{}, ynlt) :
        {Bool.pick(U32, U32.is_ne(U32.or(0, U32.or(Me.Bit(_), U32.or(U32.and(1, Me.Bit(U32.is_eq(Vi.Abs(y), 0))), U32.and(0, Me.Bit(U32.is_eq(Vi.Abs(y), 2139095040)))))), 0), 2143289344, Bool.pick(U32, U32.is_ne(U32.or(1, Me.Bit(U32.is_eq(Vi.Abs(y), 2139095040))), 0), Ro.Round(SignOf(U32{Fi.Inf(sx)}, y), 1000, 1), Bool.pick(U32, U32.is_ne(U32.and(1, Me.Bit(U32.is_ne(Vi.Abs(y), 0))), 0), Ro.Round(SignOf(U32{Fi.Inf(sx)}, y), DivFE(NormE(2139095040), NormE(Vi.Abs(y))), DivFM(NormV(2139095040), NormV(Vi.Abs(y)))), SignOf(U32{Fi.Inf(sx)}, y)))) == Mt.Out(73n, Fl.Float.div.class(23n, 24n, Cl.Class(Me.Word.of(U32{Fi.Inf(sx)})), Cl.Class(Me.Word.of(y)))) : U32}
      %Equal.sym(Bool, U32.is_eq(Vi.Abs(y), 0), False{}, ynz) :
        {Bool.pick(U32, U32.is_ne(U32.or(0, U32.or(0, U32.or(U32.and(1, Me.Bit(_)), U32.and(0, Me.Bit(U32.is_eq(Vi.Abs(y), 2139095040)))))), 0), 2143289344, Bool.pick(U32, U32.is_ne(U32.or(1, Me.Bit(U32.is_eq(Vi.Abs(y), 2139095040))), 0), Ro.Round(SignOf(U32{Fi.Inf(sx)}, y), 1000, 1), Bool.pick(U32, U32.is_ne(U32.and(1, Me.Bit(Bool.not(_))), 0), Ro.Round(SignOf(U32{Fi.Inf(sx)}, y), DivFE(NormE(2139095040), NormE(Vi.Abs(y))), DivFM(NormV(2139095040), NormV(Vi.Abs(y)))), SignOf(U32{Fi.Inf(sx)}, y)))) == Mt.Out(73n, Fl.Float.div.class(23n, 24n, Cl.Class(Me.Word.of(U32{Fi.Inf(sx)})), Cl.Class(Me.Word.of(y)))) : U32}
      %Equal.sym(U32, U32.and(0, Me.Bit(U32.is_eq(Vi.Abs(y), 2139095040))), 0, zero.and(Me.Bit(U32.is_eq(Vi.Abs(y), 2139095040)))) :
        {Bool.pick(U32, U32.is_ne(U32.or(0, U32.or(0, U32.or(0, _))), 0), 2143289344, Bool.pick(U32, U32.is_ne(U32.or(1, Me.Bit(U32.is_eq(Vi.Abs(y), 2139095040))), 0), Ro.Round(SignOf(U32{Fi.Inf(sx)}, y), 1000, 1), Bool.pick(U32, True{}, Ro.Round(SignOf(U32{Fi.Inf(sx)}, y), DivFE(NormE(2139095040), NormE(Vi.Abs(y))), DivFM(NormV(2139095040), NormV(Vi.Abs(y)))), SignOf(U32{Fi.Inf(sx)}, y)))) == Mt.Out(73n, Fl.Float.div.class(23n, 24n, Cl.Class(Me.Word.of(U32{Fi.Inf(sx)})), Cl.Class(Me.Word.of(y)))) : U32}
      %Equal.sym(Bool, U32.is_ne(U32.or(1, Me.Bit(U32.is_eq(Vi.Abs(y), 2139095040))), 0), True{}, or.one.l(Me.Bit(U32.is_eq(Vi.Abs(y), 2139095040)))) :
        {Bool.pick(U32, _, Ro.Round(SignOf(U32{Fi.Inf(sx)}, y), 1000, 1), Ro.Round(SignOf(U32{Fi.Inf(sx)}, y), DivFE(NormE(2139095040), NormE(Vi.Abs(y))), DivFM(NormV(2139095040), NormV(Vi.Abs(y))))) == Mt.Out(73n, Fl.Float.div.class(23n, 24n, Cl.Class(Me.Word.of(U32{Fi.Inf(sx)})), Cl.Class(Me.Word.of(y)))) : U32}
      %Equal.sym(Fl.Float.Class<24n>, Cl.Class(Me.Word.of(U32{Fi.Inf(sx)})), Fl.Float.Class.inf{sx}, inf.class(sx)) :
        {Ro.Round(SignOf(U32{Fi.Inf(sx)}, y), 1000, 1) == Mt.Out(73n, Fl.Float.div.class(23n, 24n, _, Cl.Class(Me.Word.of(y)))) : U32}
      %Equal.sym(Fl.Float.Class<24n>, Cl.Class(Me.Word.of(y)), Mt.Num(23n, sy, gy, Vi.Low(ey)), cly) :
        {Ro.Round(SignOf(U32{Fi.Inf(sx)}, y), 1000, 1) == Mt.Out(73n, Fl.Float.div.class(23n, 24n, Fl.Float.Class.inf{sx}, _)) : U32}
      %Equal.sym(U32, SignOf(U32{Fi.Inf(sx)}, y), Ro.Sign(Bool.xor(sx, sy)), hs) :
        {Ro.Round(_, 1000, 1) == Mt.Out(73n, Fl.Float.Class.inf{Bool.xor(sx, sy)}) : U32}
      Equal.trans(U32, Ro.Round(Ro.Sign(Bool.xor(sx, sy)), 1000, 1), U32.or(2139095040, Ro.Sign(Bool.xor(sx, sy))), Mt.Out(73n, Fl.Float.Class.inf{Bool.xor(sx, sy)}),
        round.inf(Bool.xor(sx, sy)), Equal.sym(U32, Mt.Out(73n, Fl.Float.Class.inf{Bool.xor(sx, sy)}), U32.or(2139095040, Ro.Sign(Bool.xor(sx, sy))), Mt.out.inf(73n, Bool.xor(sx, sy))))

def pure.num.inf(+x: U32, +sx: Bool, +ex: Nat, +gx: Nat, +hx: Vi.Number<x, sx, ex, gx>, +sy: Bool) ->
  {Div(x, U32{Fi.Inf(sy)}) == U32{F32.Float32.div(Me.Word.of(x), Me.Word.of(U32{Fi.Inf(sy)}))} : U32}:
  match hx:
    case Vi.Number{+szx, +clx, +fgx, +mex, +allx, +somex, _, _, _, +lessx}:
      +hs = sign.eq(x, U32{Fi.Inf(sy)}, sx, sy, num.sig(x, sx, ex, gx, szx), sig.inf(sy))
      +xnz = num.abs.nz2(x, sx, ex, gx, szx, allx, somex)
      +xninf = u32.cmp.ne.lt(Vi.Abs(x), 2139095040, lessx)
      +xnlt = u32.lt.flip(Vi.Abs(x), 2139095040, Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), U32.cmp(Vi.Abs(x), 2139095040), LT{}, lessx))
      +esw : {Swap(Vi.Abs(U32{Fi.Inf(sy)})) == 0 : U32} =
        Equal.cong(U32, U32, a => Swap(a), Vi.Abs(U32{Fi.Inf(sy)}), 2139095040, abs.inf(sy))
      +fs = SignOf(x, U32{Fi.Inf(sy)})
      +ax = Vi.Abs(x)
      +rn = Ro.Round(fs, DivFE(NormE(ax), NormE(Swap(Vi.Abs(U32{Fi.Inf(sy)})))), DivFM(NormV(ax), NormV(Swap(Vi.Abs(U32{Fi.Inf(sy)})))))
      +ediv : {Div(x, U32{Fi.Inf(sy)}) == fs : U32} =
        (%Equal.sym(U32, Swap(Vi.Abs(U32{Fi.Inf(sy)})), 0, esw) : {Div.at(fs, ax, _, rn) == fs : U32};
         div.at.num.inf(fs, ax, rn, xnlt, xninf, xnz))
      %Equal.sym(U32, Div(x, U32{Fi.Inf(sy)}), fs, ediv) :
        {_ == Mt.Out(73n, Fl.Float.div.class(23n, 24n, Cl.Class(Me.Word.of(x)), Cl.Class(Me.Word.of(U32{Fi.Inf(sy)})))) : U32}
      %Equal.sym(Fl.Float.Class<24n>, Cl.Class(Me.Word.of(x)), Mt.Num(23n, sx, gx, Vi.Low(ex)), clx) :
        {fs == Mt.Out(73n, Fl.Float.div.class(23n, 24n, _, Cl.Class(Me.Word.of(U32{Fi.Inf(sy)})))) : U32}
      %Equal.sym(Fl.Float.Class<24n>, Cl.Class(Me.Word.of(U32{Fi.Inf(sy)})), Fl.Float.Class.inf{sy}, inf.class(sy)) :
        {fs == Mt.Out(73n, Fl.Float.div.class(23n, 24n, Mt.Num(23n, sx, gx, Vi.Low(ex)), _)) : U32}
      Equal.trans(U32, fs, Ro.Sign(Bool.xor(sx, sy)), Mt.Out(73n, Fl.Float.Class.zero{Bool.xor(sx, sy)}),
        hs, Equal.sym(U32, Mt.Out(73n, Fl.Float.Class.zero{Bool.xor(sx, sy)}), Ro.Sign(Bool.xor(sx, sy)), Mt.out.zero(73n, Bool.xor(sx, sy))))

def pure.num.norm.do(+x: U32, +sx: Bool, +ex: Nat, +gx: Nat, +shx: Nat, +fgx: Ne.Fits(24n, gx), +mex: Li.Le(ex, 253n),
  +lshx: Li.Le(shx, 23n), +ta: Dg.Top(23n, Q.times2(shx, gx)),
  +evx: {NormV(Vi.Abs(x)) == Gr.U(Q.times2(shx, gx)) : U32}, +eex: {NormE(Vi.Abs(x)) == U32.sub(Gr.U(1n+ex), Gr.U(shx)) : U32},
  +y: U32, +sy: Bool, +ey: Nat, +gy: Nat, +shy: Nat, +fgy: Ne.Fits(24n, gy), +mey: Li.Le(ey, 253n), +somey: {Nat.is_eq(gy, 0n) == False{} : Bool},
  +lshy: Li.Le(shy, 23n), +tb: Dg.Top(23n, Q.times2(shy, gy)),
  +evy: {NormV(Vi.Abs(y)) == Gr.U(Q.times2(shy, gy)) : U32}, +eey: {NormE(Vi.Abs(y)) == U32.sub(Gr.U(1n+ey), Gr.U(shy)) : U32}) ->
  {Ro.Round(Ro.Sign(Bool.xor(sx, sy)), DivFE(NormE(Vi.Abs(x)), NormE(Vi.Abs(y))), DivFM(NormV(Vi.Abs(x)), NormV(Vi.Abs(y)))) ==
    Mt.Out(73n, Fl.Float.Class.num{Fl.Float.Real.div(23n, 24n, Bool.xor(sx, sy), Fl.Float.Real{sx, N.from(24n, gx), Vi.Low(ex)}, Fl.Float.Real{sy, N.from(24n, gy), Vi.Low(ey)})}) : U32}:
  %Equal.sym(U32, NormV(Vi.Abs(x)), Gr.U(Q.times2(shx, gx)), evx) :
    {Ro.Round(Ro.Sign(Bool.xor(sx, sy)), DivFE(NormE(Vi.Abs(x)), NormE(Vi.Abs(y))), DivFM(_, NormV(Vi.Abs(y)))) == Mt.Out(73n, Fl.Float.Class.num{Fl.Float.Real.div(23n, 24n, Bool.xor(sx, sy), Fl.Float.Real{sx, N.from(24n, gx), Vi.Low(ex)}, Fl.Float.Real{sy, N.from(24n, gy), Vi.Low(ey)})}) : U32}
  %Equal.sym(U32, NormV(Vi.Abs(y)), Gr.U(Q.times2(shy, gy)), evy) :
    {Ro.Round(Ro.Sign(Bool.xor(sx, sy)), DivFE(NormE(Vi.Abs(x)), NormE(Vi.Abs(y))), DivFM(Gr.U(Q.times2(shx, gx)), _)) == Mt.Out(73n, Fl.Float.Class.num{Fl.Float.Real.div(23n, 24n, Bool.xor(sx, sy), Fl.Float.Real{sx, N.from(24n, gx), Vi.Low(ex)}, Fl.Float.Real{sy, N.from(24n, gy), Vi.Low(ey)})}) : U32}
  %Equal.sym(U32, NormE(Vi.Abs(x)), U32.sub(Gr.U(1n+ex), Gr.U(shx)), eex) :
    {Ro.Round(Ro.Sign(Bool.xor(sx, sy)), DivFE(_, NormE(Vi.Abs(y))), DivFM(Gr.U(Q.times2(shx, gx)), Gr.U(Q.times2(shy, gy)))) == Mt.Out(73n, Fl.Float.Class.num{Fl.Float.Real.div(23n, 24n, Bool.xor(sx, sy), Fl.Float.Real{sx, N.from(24n, gx), Vi.Low(ex)}, Fl.Float.Real{sy, N.from(24n, gy), Vi.Low(ey)})}) : U32}
  %Equal.sym(U32, NormE(Vi.Abs(y)), U32.sub(Gr.U(1n+ey), Gr.U(shy)), eey) :
    {Ro.Round(Ro.Sign(Bool.xor(sx, sy)), DivFE(U32.sub(Gr.U(1n+ex), Gr.U(shx)), _), DivFM(Gr.U(Q.times2(shx, gx)), Gr.U(Q.times2(shy, gy)))) == Mt.Out(73n, Fl.Float.Class.num{Fl.Float.Real.div(23n, 24n, Bool.xor(sx, sy), Fl.Float.Real{sx, N.from(24n, gx), Vi.Low(ex)}, Fl.Float.Real{sy, N.from(24n, gy), Vi.Low(ey)})}) : U32}
  pure.num.core(sx, ex, gx, shx, sy, ey, gy, shy, U32.to_nat(65234), {==}, fgx, mex, lshx, ta, fgy, mey, lshy, tb, somey)

def pure.num.norm(+x: U32, +sx: Bool, +ex: Nat, +gx: Nat, +fgx: Ne.Fits(24n, gx), +mex: Li.Le(ex, 253n),
  +y: U32, +sy: Bool, +ey: Nat, +gy: Nat, +fgy: Ne.Fits(24n, gy), +mey: Li.Le(ey, 253n), +somey: {Nat.is_eq(gy, 0n) == False{} : Bool},
  nx: Sigma<&2, &2, Nat, sh => K.P2(Li.Le(sh, 23n), K.P2(Dg.Top(23n, Q.times2(sh, gx)), K.P2({NormV(Vi.Abs(x)) == Gr.U(Q.times2(sh, gx)) : U32}, {NormE(Vi.Abs(x)) == U32.sub(Gr.U(1n+ex), Gr.U(sh)) : U32})))>,
  ny: Sigma<&2, &2, Nat, sh => K.P2(Li.Le(sh, 23n), K.P2(Dg.Top(23n, Q.times2(sh, gy)), K.P2({NormV(Vi.Abs(y)) == Gr.U(Q.times2(sh, gy)) : U32}, {NormE(Vi.Abs(y)) == U32.sub(Gr.U(1n+ey), Gr.U(sh)) : U32})))>) ->
  {Ro.Round(Ro.Sign(Bool.xor(sx, sy)), DivFE(NormE(Vi.Abs(x)), NormE(Vi.Abs(y))), DivFM(NormV(Vi.Abs(x)), NormV(Vi.Abs(y)))) ==
    Mt.Out(73n, Fl.Float.Class.num{Fl.Float.Real.div(23n, 24n, Bool.xor(sx, sy), Fl.Float.Real{sx, N.from(24n, gx), Vi.Low(ex)}, Fl.Float.Real{sy, N.from(24n, gy), Vi.Low(ey)})}) : U32}:
  match nx ny:
    case Tuple{+shx, Tuple{+lshx, Tuple{+ta, Tuple{+evx, eex}}}} Tuple{+shy, Tuple{+lshy, Tuple{+tb, Tuple{+evy, eey}}}}:
      pure.num.norm.do(x, sx, ex, gx, shx, fgx, mex, lshx, ta, evx, eex, y, sy, ey, gy, shy, fgy, mey, somey, lshy, tb, evy, eey)

def pure.num.num(+x: U32, +sx: Bool, +ex: Nat, +gx: Nat, +hx: Vi.Number<x, sx, ex, gx>, +y: U32, +sy: Bool, +ey: Nat, +gy: Nat, +hy: Vi.Number<y, sy, ey, gy>) ->
  {Div(x, y) == U32{F32.Float32.div(Me.Word.of(x), Me.Word.of(y))} : U32}:
  match hx hy:
    case Vi.Number{+szx, +clx, +fgx, +mex, +allx, +somex, _, _, +digx, +lessx} Vi.Number{+szy, +cly, +fgy, +mey, +ally, +somey, _, _, +digy, +lessy}:
      +hs = sign.eq(x, y, sx, sy, num.sig(x, sx, ex, gx, szx), num.sig(y, sy, ey, gy, szy))
      +xnz = num.abs.nz2(x, sx, ex, gx, szx, allx, somex)
      +ynz = num.abs.nz2(y, sy, ey, gy, szy, ally, somey)
      +xninf = u32.cmp.ne.lt(Vi.Abs(x), 2139095040, lessx)
      +yninf = u32.cmp.ne.lt(Vi.Abs(y), 2139095040, lessy)
      +xnlt = u32.lt.flip(Vi.Abs(x), 2139095040, Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), U32.cmp(Vi.Abs(x), 2139095040), LT{}, lessx))
      +ynlt = u32.lt.flip(Vi.Abs(y), 2139095040, Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), U32.cmp(Vi.Abs(y), 2139095040), LT{}, lessy))
      +esw = swap.keep(Vi.Abs(y), ynz, yninf)
      +dvx = K.p2.fst({Vi.DigV(Vi.Abs(x)) == Gr.U(gx) : U32}, {Vi.DigE(Vi.Abs(x)) == Gr.U(1n+ex) : U32}, digx)
      +dex = K.p2.snd({Vi.DigV(Vi.Abs(x)) == Gr.U(gx) : U32}, {Vi.DigE(Vi.Abs(x)) == Gr.U(1n+ex) : U32}, digx)
      +dvy = K.p2.fst({Vi.DigV(Vi.Abs(y)) == Gr.U(gy) : U32}, {Vi.DigE(Vi.Abs(y)) == Gr.U(1n+ey) : U32}, digy)
      +dey = K.p2.snd({Vi.DigV(Vi.Abs(y)) == Gr.U(gy) : U32}, {Vi.DigE(Vi.Abs(y)) == Gr.U(1n+ey) : U32}, digy)
      +epx = pos.pred(gx, somex)
      +epy = pos.pred(gy, somey)
      %Equal.sym(U32, Swap(Vi.Abs(y)), Vi.Abs(y), esw) :
        {Bool.pick(U32, U32.is_ne(CondNan(Vi.Abs(x), _), 0), 2143289344, Bool.pick(U32, U32.is_ne(CondInf(Vi.Abs(x), _), 0), Ro.Round(SignOf(x, y), 1000, 1), Bool.pick(U32, U32.is_ne(CondNum(Vi.Abs(x), _), 0), Ro.Round(SignOf(x, y), DivFE(NormE(Vi.Abs(x)), NormE(_)), DivFM(NormV(Vi.Abs(x)), NormV(_))), SignOf(x, y)))) == Mt.Out(73n, Fl.Float.div.class(23n, 24n, Cl.Class(Me.Word.of(x)), Cl.Class(Me.Word.of(y)))) : U32}
      %Equal.sym(Bool, U32.is_lt(2139095040, Vi.Abs(x)), False{}, xnlt) :
        {Bool.pick(U32, U32.is_ne(U32.or(Me.Bit(_), U32.or(Me.Bit(U32.is_lt(2139095040, Vi.Abs(y))), U32.or(U32.and(Me.Bit(U32.is_eq(Vi.Abs(x), 2139095040)), Me.Bit(U32.is_eq(Vi.Abs(y), 0))), U32.and(Me.Bit(U32.is_eq(Vi.Abs(x), 0)), Me.Bit(U32.is_eq(Vi.Abs(y), 2139095040)))))), 0), 2143289344, Bool.pick(U32, U32.is_ne(CondInf(Vi.Abs(x), Vi.Abs(y)), 0), Ro.Round(SignOf(x, y), 1000, 1), Bool.pick(U32, U32.is_ne(CondNum(Vi.Abs(x), Vi.Abs(y)), 0), Ro.Round(SignOf(x, y), DivFE(NormE(Vi.Abs(x)), NormE(Vi.Abs(y))), DivFM(NormV(Vi.Abs(x)), NormV(Vi.Abs(y)))), SignOf(x, y)))) == Mt.Out(73n, Fl.Float.div.class(23n, 24n, Cl.Class(Me.Word.of(x)), Cl.Class(Me.Word.of(y)))) : U32}
      %Equal.sym(Bool, U32.is_lt(2139095040, Vi.Abs(y)), False{}, ynlt) :
        {Bool.pick(U32, U32.is_ne(U32.or(0, U32.or(Me.Bit(_), U32.or(U32.and(Me.Bit(U32.is_eq(Vi.Abs(x), 2139095040)), Me.Bit(U32.is_eq(Vi.Abs(y), 0))), U32.and(Me.Bit(U32.is_eq(Vi.Abs(x), 0)), Me.Bit(U32.is_eq(Vi.Abs(y), 2139095040)))))), 0), 2143289344, Bool.pick(U32, U32.is_ne(CondInf(Vi.Abs(x), Vi.Abs(y)), 0), Ro.Round(SignOf(x, y), 1000, 1), Bool.pick(U32, U32.is_ne(CondNum(Vi.Abs(x), Vi.Abs(y)), 0), Ro.Round(SignOf(x, y), DivFE(NormE(Vi.Abs(x)), NormE(Vi.Abs(y))), DivFM(NormV(Vi.Abs(x)), NormV(Vi.Abs(y)))), SignOf(x, y)))) == Mt.Out(73n, Fl.Float.div.class(23n, 24n, Cl.Class(Me.Word.of(x)), Cl.Class(Me.Word.of(y)))) : U32}
      %Equal.sym(Bool, U32.is_eq(Vi.Abs(x), 2139095040), False{}, xninf) :
        {Bool.pick(U32, U32.is_ne(U32.or(0, U32.or(0, U32.or(U32.and(Me.Bit(_), Me.Bit(U32.is_eq(Vi.Abs(y), 0))), U32.and(Me.Bit(U32.is_eq(Vi.Abs(x), 0)), Me.Bit(U32.is_eq(Vi.Abs(y), 2139095040)))))), 0), 2143289344, Bool.pick(U32, U32.is_ne(U32.or(Me.Bit(_), Me.Bit(U32.is_eq(Vi.Abs(y), 2139095040))), 0), Ro.Round(SignOf(x, y), 1000, 1), Bool.pick(U32, U32.is_ne(CondNum(Vi.Abs(x), Vi.Abs(y)), 0), Ro.Round(SignOf(x, y), DivFE(NormE(Vi.Abs(x)), NormE(Vi.Abs(y))), DivFM(NormV(Vi.Abs(x)), NormV(Vi.Abs(y)))), SignOf(x, y)))) == Mt.Out(73n, Fl.Float.div.class(23n, 24n, Cl.Class(Me.Word.of(x)), Cl.Class(Me.Word.of(y)))) : U32}
      %Equal.sym(Bool, U32.is_eq(Vi.Abs(y), 2139095040), False{}, yninf) :
        {Bool.pick(U32, U32.is_ne(U32.or(0, U32.or(0, U32.or(U32.and(0, Me.Bit(U32.is_eq(Vi.Abs(y), 0))), U32.and(Me.Bit(U32.is_eq(Vi.Abs(x), 0)), Me.Bit(_))))), 0), 2143289344, Bool.pick(U32, U32.is_ne(U32.or(0, Me.Bit(_)), 0), Ro.Round(SignOf(x, y), 1000, 1), Bool.pick(U32, U32.is_ne(CondNum(Vi.Abs(x), Vi.Abs(y)), 0), Ro.Round(SignOf(x, y), DivFE(NormE(Vi.Abs(x)), NormE(Vi.Abs(y))), DivFM(NormV(Vi.Abs(x)), NormV(Vi.Abs(y)))), SignOf(x, y)))) == Mt.Out(73n, Fl.Float.div.class(23n, 24n, Cl.Class(Me.Word.of(x)), Cl.Class(Me.Word.of(y)))) : U32}
      %Equal.sym(Bool, U32.is_eq(Vi.Abs(x), 0), False{}, xnz) :
        {Bool.pick(U32, U32.is_ne(U32.or(0, U32.or(0, U32.or(U32.and(0, Me.Bit(U32.is_eq(Vi.Abs(y), 0))), U32.and(Me.Bit(_), 0)))), 0), 2143289344, Bool.pick(U32, False{}, Ro.Round(SignOf(x, y), 1000, 1), Bool.pick(U32, U32.is_ne(U32.and(Me.Bit(Bool.not(_)), Me.Bit(U32.is_ne(Vi.Abs(y), 0))), 0), Ro.Round(SignOf(x, y), DivFE(NormE(Vi.Abs(x)), NormE(Vi.Abs(y))), DivFM(NormV(Vi.Abs(x)), NormV(Vi.Abs(y)))), SignOf(x, y)))) == Mt.Out(73n, Fl.Float.div.class(23n, 24n, Cl.Class(Me.Word.of(x)), Cl.Class(Me.Word.of(y)))) : U32}
      %Equal.sym(Bool, U32.is_eq(Vi.Abs(y), 0), False{}, ynz) :
        {Bool.pick(U32, U32.is_ne(U32.or(0, U32.or(0, U32.or(U32.and(0, Me.Bit(_)), 0))), 0), 2143289344, Bool.pick(U32, False{}, Ro.Round(SignOf(x, y), 1000, 1), Bool.pick(U32, U32.is_ne(U32.and(1, Me.Bit(Bool.not(_))), 0), Ro.Round(SignOf(x, y), DivFE(NormE(Vi.Abs(x)), NormE(Vi.Abs(y))), DivFM(NormV(Vi.Abs(x)), NormV(Vi.Abs(y)))), SignOf(x, y)))) == Mt.Out(73n, Fl.Float.div.class(23n, 24n, Cl.Class(Me.Word.of(x)), Cl.Class(Me.Word.of(y)))) : U32}
      %Equal.sym(Fl.Float.Class<24n>, Cl.Class(Me.Word.of(x)), Mt.Num(23n, sx, gx, Vi.Low(ex)), clx) :
        {Ro.Round(SignOf(x, y), DivFE(NormE(Vi.Abs(x)), NormE(Vi.Abs(y))), DivFM(NormV(Vi.Abs(x)), NormV(Vi.Abs(y)))) == Mt.Out(73n, Fl.Float.div.class(23n, 24n, _, Cl.Class(Me.Word.of(y)))) : U32}
      %Equal.sym(Fl.Float.Class<24n>, Cl.Class(Me.Word.of(y)), Mt.Num(23n, sy, gy, Vi.Low(ey)), cly) :
        {Ro.Round(SignOf(x, y), DivFE(NormE(Vi.Abs(x)), NormE(Vi.Abs(y))), DivFM(NormV(Vi.Abs(x)), NormV(Vi.Abs(y)))) == Mt.Out(73n, Fl.Float.div.class(23n, 24n, Mt.Num(23n, sx, gx, Vi.Low(ex)), _)) : U32}
      %Equal.sym(U32, SignOf(x, y), Ro.Sign(Bool.xor(sx, sy)), hs) :
        {Ro.Round(_, DivFE(NormE(Vi.Abs(x)), NormE(Vi.Abs(y))), DivFM(NormV(Vi.Abs(x)), NormV(Vi.Abs(y)))) == Mt.Out(73n, Fl.Float.Class.num{Fl.Float.Real.div(23n, 24n, Bool.xor(sx, sy), Fl.Float.Real{sx, N.from(24n, gx), Vi.Low(ex)}, Fl.Float.Real{sy, N.from(24n, gy), Vi.Low(ey)})}) : U32}
      pure.num.norm(x, sx, ex, gx, fgx, mex, y, sy, ey, gy, fgy, mey, somey,
        norm.of(Vi.Abs(x), ex, gx, fgx, somex, dvx, dex, Dg.some(24n, K.pred(gx), (%Equal.sym(Nat, 1n+K.pred(gx), gx, epx) : Ne.Fits(24n, _); fgx))),
        norm.of(Vi.Abs(y), ey, gy, fgy, somey, dvy, dey, Dg.some(24n, K.pred(gy), (%Equal.sym(Nat, 1n+K.pred(gy), gy, epy) : Ne.Fits(24n, _); fgy))))

def pure.view(+x: U32, +y: U32, vx: Vi.View<x>, vy: Vi.View<y>) ->
  {Div(x, y) == U32{F32.Float32.div(Me.Word.of(x), Me.Word.of(y))} : U32}:
  match vx vy:
    case Vi.View.nan{+cx, +clx, +gtx} _:
      pure.nan.l(x, y, cx, clx, gtx)
    case _ Vi.View.nan{+cy, +cly, +gty}:
      pure.nan.r(x, y, cy, cly, gty)
    case Vi.View.zero{+sx, +hx} Vi.View.zero{+sy, +hy}:
      %Equal.sym(U32, x, Ro.Sign(sx), hx) : {Div(_, y) == U32{F32.Float32.div(Me.Word.of(_), Me.Word.of(y))} : U32}
      %Equal.sym(U32, y, Ro.Sign(sy), hy) : {Div(Ro.Sign(sx), _) == U32{F32.Float32.div(Me.Word.of(Ro.Sign(sx)), Me.Word.of(_))} : U32}
      pure.zero.zero(sx, sy)
    case Vi.View.inf{+sx, +hx} Vi.View.inf{+sy, +hy}:
      %Equal.sym(U32, x, U32{Fi.Inf(sx)}, hx) : {Div(_, y) == U32{F32.Float32.div(Me.Word.of(_), Me.Word.of(y))} : U32}
      %Equal.sym(U32, y, U32{Fi.Inf(sy)}, hy) : {Div(U32{Fi.Inf(sx)}, _) == U32{F32.Float32.div(Me.Word.of(U32{Fi.Inf(sx)}), Me.Word.of(_))} : U32}
      pure.inf.inf(sx, sy)
    case Vi.View.inf{+sx, +hx} Vi.View.zero{+sy, +hy}:
      %Equal.sym(U32, x, U32{Fi.Inf(sx)}, hx) : {Div(_, y) == U32{F32.Float32.div(Me.Word.of(_), Me.Word.of(y))} : U32}
      %Equal.sym(U32, y, Ro.Sign(sy), hy) : {Div(U32{Fi.Inf(sx)}, _) == U32{F32.Float32.div(Me.Word.of(U32{Fi.Inf(sx)}), Me.Word.of(_))} : U32}
      pure.inf.zero(sx, sy)
    case Vi.View.zero{+sx, +hx} Vi.View.inf{+sy, +hy}:
      %Equal.sym(U32, x, Ro.Sign(sx), hx) : {Div(_, y) == U32{F32.Float32.div(Me.Word.of(_), Me.Word.of(y))} : U32}
      %Equal.sym(U32, y, U32{Fi.Inf(sy)}, hy) : {Div(Ro.Sign(sx), _) == U32{F32.Float32.div(Me.Word.of(Ro.Sign(sx)), Me.Word.of(_))} : U32}
      pure.zero.inf(sx, sy)
    case Vi.View.zero{+sx, +hx} Vi.View.number{+sy, +ey, +gy, +hy}:
      %Equal.sym(U32, x, Ro.Sign(sx), hx) : {Div(_, y) == U32{F32.Float32.div(Me.Word.of(_), Me.Word.of(y))} : U32}
      pure.zero.num(sx, y, sy, ey, gy, hy)
    case Vi.View.number{+sx, +ex, +gx, +hx} Vi.View.zero{+sy, +hy}:
      %Equal.sym(U32, y, Ro.Sign(sy), hy) : {Div(x, _) == U32{F32.Float32.div(Me.Word.of(x), Me.Word.of(_))} : U32}
      pure.num.zero(x, sx, ex, gx, hx, sy)
    case Vi.View.inf{+sx, +hx} Vi.View.number{+sy, +ey, +gy, +hy}:
      %Equal.sym(U32, x, U32{Fi.Inf(sx)}, hx) : {Div(_, y) == U32{F32.Float32.div(Me.Word.of(_), Me.Word.of(y))} : U32}
      pure.inf.num(sx, y, sy, ey, gy, hy)
    case Vi.View.number{+sx, +ex, +gx, +hx} Vi.View.inf{+sy, +hy}:
      %Equal.sym(U32, y, U32{Fi.Inf(sy)}, hy) : {Div(x, _) == U32{F32.Float32.div(Me.Word.of(x), Me.Word.of(_))} : U32}
      pure.num.inf(x, sx, ex, gx, hx, sy)
    case Vi.View.number{+sx, +ex, +gx, +hx} Vi.View.number{+sy, +ey, +gy, +hy}:
      pure.num.num(x, sx, ex, gx, hx, y, sy, ey, gy, hy)

def pure(+x: U32, +y: U32) -> {Div(x, y) == U32{F32.Float32.div(Me.Word.of(x), Me.Word.of(y))} : U32}:
  pure.view(x, y, Vi.view(x), Vi.view(y))

# LAW: div gives Float32.div
def div() -> Lw.Law(F32.Flo.div{}):
  Fls.turn(F32.Flo.div{}, +o => +m => +x1 => +x2 => +y1 => +y2 => +u => +w => +fs => +fe => +fm => +hc =>
    code.eq(e0 => St.Ends(o, m, Lw.Bits(F32.Flo.div{}, x1, y1), e0),
      Ma.Float.times(Ma.Eq(Ma.V(Ma.Code()), Ma.K(74))),
      Fls.Body(F32.Flo.div{}), St.V(o, x1, x2, y1, y2, x1, u, w, fs, fe, fm), m, {==},
      run(o, m, x1, x2, y1, y2, x1, u, w, fs, fe, fm, Lw.Bits(F32.Flo.div{}, x1, y1), hc, pure(x1, y1))))
