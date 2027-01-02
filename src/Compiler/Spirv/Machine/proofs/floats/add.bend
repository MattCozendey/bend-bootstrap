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
import ../../../../../Shared/proofs/amount.bend as Am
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
import ./round.bend as Ro
import ./put.bend as Pu
import ./rounded.bend as Rd
import ./meet.bend as Mt
import ./class.bend as Cl
import ./view.bend as Vi
import ./state.bend as St
import ./rround.bend as Rr
import ./law.bend as Lw
import ./floats.bend as Fls
import ../../../../../Shared/proofs/split.bend as By

# Addition and subtraction of F32
# ===============================

# What Float.add computes
# -----------------------

def Add.fin.of(+fs0: U32, +diff: U32, +ax: U32, +ae: U32, +bx: U32, +be: U32) -> U32:
  +by = Ro.Lose(O.Left(bx, 6n), U32.sub(ae, be))
  +fm = Me.Pick(diff, U32.sub(O.Left(ax, 6n), by), U32.add(O.Left(ax, 6n), by))
  +fe = U32.add(ae, 2)
  +fs = Me.Pick(U32.or(fm, Me.Bit(U32.is_eq(diff, 0))), fs0, 0)
  Ro.Round(fs, fe, fm)

def Add.fin(+a: U32, +b: U32) -> U32:
  Add.fin.of(Vi.Sig(a), O.Right(U32.xor(a, b), 31n), Vi.DigV(a), Vi.DigE(a), Vi.DigV(b), Vi.DigE(b))

def Add.big(+a: U32, +b: U32) -> U32:
  Bool.pick(U32,
    U32.is_ne(U32.or(Me.Bit(U32.is_lt(2139095040, Vi.Abs(a))), U32.and(Me.Bit(U32.is_eq(Vi.Abs(b), 2139095040)), Me.Bit(U32.is_ne(a, b)))), 0),
    2143289344,
    Ro.Round(Vi.Sig(a), 1000, 1))

def Add.ord(+a: U32, +b: U32) -> U32:
  Bool.pick(U32, U32.is_lt(Vi.Abs(a), 2139095040), Add.fin(a, b), Add.big(a, b))

def Add(+x: U32, +y: U32) -> U32:
  +sw = Me.Bit(U32.is_lt(O.Left(x, 1n), O.Left(y, 1n)))
  Add.ord(Me.Pick(sw, y, x), Me.Pick(sw, x, y))

# Run of Float.add
# ----------------

def Tail() -> Sh.Code:
  Ma.Let(Ma.FM(), Ma.Pick(Ma.XH(), Ma.Sub(Ma.Shl(Ma.X(), 6), Ma.Y()), Ma.Add(Ma.Shl(Ma.X(), 6), Ma.Y())),
    Ma.Let(Ma.FE(), Ma.Add(Ma.V(Ma.FE()), Ma.K(2)), Ma.Let(Ma.FS(), Ma.Pick(Ma.Join(Ma.V(Ma.FM()), Ma.Eq(Ma.XH(), Ma.K(0))), Ma.V(Ma.FS()), Ma.K(0)), Ma.Float.round())))

def Finite() -> Sh.Code:
  Ma.Let(Ma.XHi(), Ma.Shr(Ma.Xor(Ma.X(), Ma.Y()), 31), Ma.Digits(Ma.XL(), Ma.FE(), Ma.Digits(Ma.YL(), Ma.YHi(), Ma.Let(Ma.YL(), Ma.Shl(Ma.Y(), 6), Ma.Lose(Ma.YL(), Ma.Sub(Ma.V(Ma.FE()), Ma.YH()), Tail())))))

def Other() -> Sh.Code:
  Sh.Code.if{Ma.Join(Ma.Lt(Ma.Inf(), Ma.Abs(Ma.X())), Ma.And(Ma.Eq(Ma.Abs(Ma.Y()), Ma.Inf()), Ma.Ne(Ma.X(), Ma.Y()))), Ma.Float.nan(), Ma.Float.inf(), Ma.End()}

# when a has the greater magnitude
def run.ord(+o: St.Frame, +m: Mm.Buffers, +a: U32, +xh: U32, +b: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fe: U32, +fm: U32, +r: U32, +e: {Add.ord(a, b) == r : U32}) ->
  St.Ends(o, m, r, R.Run(Sh.Code.if{Ma.Lt(Ma.Abs(Ma.X()), Ma.Inf()), Finite(), Other(), Ma.End()}, 0, 0, St.V(o, a, xh, b, yh, rl, u, w, Vi.Sig(a), fe, fm), m)):
  +vs = St.V(o, a, xh, b, yh, rl, u, w, Vi.Sig(a), fe, fm)
  +odd = U32.or(Me.Bit(U32.is_lt(2139095040, Vi.Abs(a))), U32.and(Me.Bit(U32.is_eq(Vi.Abs(b), 2139095040)), Me.Bit(U32.is_ne(a, b))))
  +inf = Ro.Round(Vi.Sig(a), 1000, 1)
  +diff = O.Right(U32.xor(a, b), 31n)
  +ax = Vi.DigV(a)
  +ae = Vi.DigE(a)
  +be = Vi.DigE(b)
  +y6 = O.Left(Vi.DigV(b), 6n)
  +k = Ro.Few(U32.sub(ae, be))
  +by = Ro.Lose.by(y6, Wo.Bits(k))
  +f = Me.Pick(diff, U32.sub(O.Left(ax, 6n), by), U32.add(O.Left(ax, 6n), by))
  St.if.bit(z => St.Ends(o, m, r, z), Ma.Lt(Ma.Abs(Ma.X()), Ma.Inf()), Finite(), Other(), Ma.End(), vs, m, U32.is_lt(Vi.Abs(a), 2139095040), {==},
    +y => St.after.end(o, m, r, R.Run(Finite(), 0, 0, vs, m),
      Rr.lose(z => St.Ends(o, m, r, z), Ma.YL(), Tail(), St.V(o, ax, diff, y6, be, rl, k, w, Vi.Sig(a), ae, fm), m, y6, k, {==}, {==}, {==}, {==}, {==},
      Rr.round(o, m, ax, diff, by, be, rl, k, O.Right(y6, Wo.Bits(k)), Me.Pick(U32.or(f, Me.Bit(U32.is_eq(diff, 0))), Vi.Sig(a), 0), U32.add(ae, 2), f, r,
        St.pick.yes(U32.is_lt(Vi.Abs(a), 2139095040), Add.fin(a, b), Add.big(a, b), r, y, e)))),
    +y =>
      +e1 = St.pick.no(U32.is_lt(Vi.Abs(a), 2139095040), Add.fin(a, b), Add.big(a, b), r, y, e)
      St.after.end(o, m, r, R.Run(Other(), 0, 0, vs, m),
      St.if.word(z => St.Ends(o, m, r, z), Ma.Join(Ma.Lt(Ma.Inf(), Ma.Abs(Ma.X())), Ma.And(Ma.Eq(Ma.Abs(Ma.Y()), Ma.Inf()), Ma.Ne(Ma.X(), Ma.Y()))), Ma.Float.nan(), Ma.Float.inf(), Ma.End(), vs, m, odd, {==},
        +y1 => St.ends(o, m, a, xh, b, yh, 2143289344, u, w, Vi.Sig(a), fe, fm, r, St.pick.yes(U32.is_ne(odd, 0), 2143289344, inf, r, y1, e1)),
        +y1 => St.after.end(o, m, r, R.Run(Ma.Float.inf(), 0, 0, vs, m),
          Rr.round(o, m, a, xh, b, yh, rl, u, w, Vi.Sig(a), 1000, 1, r, St.pick.no(U32.is_ne(odd, 0), 2143289344, inf, r, y1, e1))))))

# Bitwise and word helpers
# ------------------------

def xor.zero.w(n: Nat, w: Word(n)) -> {Word.xor(n, w, Word.zero(n)) == w : Word(n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{False{}, +t}:
      W.con.eq(p, False{}, Word.xor(p, t, Word.zero(p)), t, xor.zero.w(p, t))
    case 1n++p WCon{True{}, +t}:
      W.con.eq(p, True{}, Word.xor(p, t, Word.zero(p)), t, xor.zero.w(p, t))

def cat.assoc23(f: Word(23n), +e: Word(8n), +z: Word(1n)) ->
  {W.cat(23n, 9n, f, W.cat(8n, 1n, e, z)) == W.cat(31n, 1n, W.cat(23n, 8n, f, e), z) : Word(32n)}:
  match f:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def msb.cat31(w: Word(31n), +s: Bool) -> {Sd.Word.msb(32n, W.cat(31n, 1n, w, WCon{s, WNil{}})) == s : Bool}:
  match w:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def neg.sign(b: Word(1n), +f: Word(23n), +e: Word(8n)) ->
  {Word.xor(32n, W.cat(23n, 9n, f, W.cat(8n, 1n, e, b)), W.cat(31n, 1n, Word.zero(31n), WCon{True{}, WNil{}})) ==
    Fl.Float.neg(23n, 8n, W.cat(23n, 9n, f, W.cat(8n, 1n, e, b))) : Word(32n)}:
  match b:
    case WCon{+s, WNil{}}:
      +m = W.cat(23n, 8n, f, e)
      +ca = cat.assoc23(f, e, WCon{s, WNil{}})
      %Equal.sym(Word(32n), W.cat(23n, 9n, f, W.cat(8n, 1n, e, WCon{s, WNil{}})), W.cat(31n, 1n, m, WCon{s, WNil{}}), ca) : {Word.xor(32n, _, W.cat(31n, 1n, Word.zero(31n), WCon{True{}, WNil{}})) == Fl.Float.neg(23n, 8n, W.cat(23n, 9n, f, W.cat(8n, 1n, e, WCon{s, WNil{}}))) : Word(32n)}
      %Equal.sym(Word(32n), Word.xor(32n, W.cat(31n, 1n, m, WCon{s, WNil{}}), W.cat(31n, 1n, Word.zero(31n), WCon{True{}, WNil{}})), W.cat(31n, 1n, Word.xor(31n, m, Word.zero(31n)), WCon{Bool.xor(s, True{}), WNil{}}), W.xor.cat(31n, 1n, m, Word.zero(31n), WCon{s, WNil{}}, WCon{True{}, WNil{}})) : {_ == Fl.Float.neg(23n, 8n, W.cat(23n, 9n, f, W.cat(8n, 1n, e, WCon{s, WNil{}}))) : Word(32n)}
      %Equal.sym(Word(31n), Word.xor(31n, m, Word.zero(31n)), m, xor.zero.w(31n, m)) : {W.cat(31n, 1n, _, WCon{Bool.xor(s, True{}), WNil{}}) == Fl.Float.neg(23n, 8n, W.cat(23n, 9n, f, W.cat(8n, 1n, e, WCon{s, WNil{}}))) : Word(32n)}
      %Equal.sym(Bool, Bool.xor(s, True{}), Bool.not(s), By.bool(s, s2 => {Bool.xor(s2, True{}) == Bool.not(s2) : Bool}, {==}, {==})) : {W.cat(31n, 1n, m, WCon{_, WNil{}}) == Fl.Float.neg(23n, 8n, W.cat(23n, 9n, f, W.cat(8n, 1n, e, WCon{s, WNil{}}))) : Word(32n)}
      %Equal.sym(Word(23n) & Word(9n), Sd.Word.split(23n, 9n, W.cat(23n, 9n, f, W.cat(8n, 1n, e, WCon{s, WNil{}}))), (f, W.cat(8n, 1n, e, WCon{s, WNil{}})), Cl.low.is(23n, 9n, f, W.cat(8n, 1n, e, WCon{s, WNil{}}))) : {W.cat(31n, 1n, m, WCon{Bool.not(s), WNil{}}) == Fl.Float.with_sign(23n, 8n, Fl.Float.unpack.of(23n, 8n, _), Bool.not(Sd.Word.msb(32n, W.cat(23n, 9n, f, W.cat(8n, 1n, e, WCon{s, WNil{}}))))) : Word(32n)}
      %Equal.sym(Word(8n) & Word(1n), Sd.Word.split(8n, 1n, W.cat(8n, 1n, e, WCon{s, WNil{}})), (e, WCon{s, WNil{}}), Cl.low.is(8n, 1n, e, WCon{s, WNil{}})) : {W.cat(31n, 1n, m, WCon{Bool.not(s), WNil{}}) == Fl.Float.with_sign(23n, 8n, Fl.Float.unpack.sign(23n, 8n, f, _), Bool.not(Sd.Word.msb(32n, W.cat(23n, 9n, f, W.cat(8n, 1n, e, WCon{s, WNil{}}))))) : Word(32n)}
      %Equal.sym(Word(32n), W.cat(23n, 9n, f, W.cat(8n, 1n, e, WCon{s, WNil{}})), W.cat(31n, 1n, m, WCon{s, WNil{}}), ca) : {W.cat(31n, 1n, m, WCon{Bool.not(s), WNil{}}) == Fl.Float.pack(23n, 8n, Bool.not(Sd.Word.msb(32n, _)), m) : Word(32n)}
      %Equal.sym(Bool, Sd.Word.msb(32n, W.cat(31n, 1n, m, WCon{s, WNil{}})), s, msb.cat31(m, s)) : {W.cat(31n, 1n, m, WCon{Bool.not(s), WNil{}}) == Fl.Float.pack(23n, 8n, Bool.not(_), m) : Word(32n)}
      Equal.sym(Word(32n), Fl.Float.pack(23n, 8n, Bool.not(s), m), W.cat(31n, 1n, m, WCon{Bool.not(s), WNil{}}), Fi.pack(Bool.not(s), m))

# Shift left by 1 compares magnitudes
def shl1.put31(+c: Bool, lo: Word(31n), +s: Bool) -> {Word.shl.put(32n, c, W.cat(31n, 1n, lo, WCon{s, WNil{}})) == WCon{c, lo} : Word(32n)}:
  match lo:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def shl1.cmp.hi(+lx: Word(31n), bx: Word(1n), +ly: Word(31n), by: Word(1n)) ->
  {U32.is_lt(O.Left(U32{W.cat(31n, 1n, lx, bx)}, 1n), O.Left(U32{W.cat(31n, 1n, ly, by)}, 1n)) ==
    U32.is_lt(Vi.Abs(U32{W.cat(31n, 1n, lx, bx)}), Vi.Abs(U32{W.cat(31n, 1n, ly, by)})) : Bool}:
  match bx by:
    case WCon{+sx, WNil{}} WCon{+sy, WNil{}}:
      %Equal.sym(Word(32n), Word.shl(32n, W.cat(31n, 1n, lx, WCon{sx, WNil{}})), WCon{False{}, lx}, Equal.trans(Word(32n), Word.shl(32n, W.cat(31n, 1n, lx, WCon{sx, WNil{}})), Word.shl.put(32n, False{}, W.cat(31n, 1n, lx, WCon{sx, WNil{}})), WCon{False{}, lx}, Q.shl.put(32n, W.cat(31n, 1n, lx, WCon{sx, WNil{}})), shl1.put31(False{}, lx, sx))) : {U32.is_lt(U32{_}, O.Left(U32{W.cat(31n, 1n, ly, WCon{sy, WNil{}})}, 1n)) == U32.is_lt(Vi.Abs(U32{W.cat(31n, 1n, lx, WCon{sx, WNil{}})}), Vi.Abs(U32{W.cat(31n, 1n, ly, WCon{sy, WNil{}})})) : Bool}
      %Equal.sym(Word(32n), Word.shl(32n, W.cat(31n, 1n, ly, WCon{sy, WNil{}})), WCon{False{}, ly}, Equal.trans(Word(32n), Word.shl(32n, W.cat(31n, 1n, ly, WCon{sy, WNil{}})), Word.shl.put(32n, False{}, W.cat(31n, 1n, ly, WCon{sy, WNil{}})), WCon{False{}, ly}, Q.shl.put(32n, W.cat(31n, 1n, ly, WCon{sy, WNil{}})), shl1.put31(False{}, ly, sy))) : {U32.is_lt(U32{WCon{False{}, lx}}, U32{_}) == U32.is_lt(Vi.Abs(U32{W.cat(31n, 1n, lx, WCon{sx, WNil{}})}), Vi.Abs(U32{W.cat(31n, 1n, ly, WCon{sy, WNil{}})})) : Bool}
      %Equal.sym(Word(32n), Word.and(32n, W.cat(31n, 1n, lx, WCon{sx, WNil{}}), W.cat(31n, 1n, W.ones(31n), WCon{False{}, WNil{}})), W.cat(31n, 1n, lx, WCon{False{}, WNil{}}), W.mask.low(31n, 1n, lx, WCon{sx, WNil{}})) : {Cmp.is_lt(Word.cmp.fin(False{}, False{}, Word.cmp(31n, lx, ly))) == U32.is_lt(U32{_}, Vi.Abs(U32{W.cat(31n, 1n, ly, WCon{sy, WNil{}})})) : Bool}
      %Equal.sym(Word(32n), Word.and(32n, W.cat(31n, 1n, ly, WCon{sy, WNil{}}), W.cat(31n, 1n, W.ones(31n), WCon{False{}, WNil{}})), W.cat(31n, 1n, ly, WCon{False{}, WNil{}}), W.mask.low(31n, 1n, ly, WCon{sy, WNil{}})) : {Cmp.is_lt(Word.cmp.fin(False{}, False{}, Word.cmp(31n, lx, ly))) == U32.is_lt(U32{W.cat(31n, 1n, lx, WCon{False{}, WNil{}})}, U32{_}) : Bool}
      %Equal.sym(Cmp, Word.cmp(32n, W.cat(31n, 1n, lx, WCon{False{}, WNil{}}), W.cat(31n, 1n, ly, WCon{False{}, WNil{}})), W.seq(EQ{}, Word.cmp(31n, lx, ly)), W.cmp.cat(31n, 1n, lx, ly, WCon{False{}, WNil{}}, WCon{False{}, WNil{}})) : {Cmp.is_lt(Word.cmp.fin(False{}, False{}, Word.cmp(31n, lx, ly))) == Cmp.is_lt(_) : Bool}
      Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), Word.cmp.fin(False{}, False{}, Word.cmp(31n, lx, ly)), Word.cmp(31n, lx, ly), Q.fin.same(False{}, Word.cmp(31n, lx, ly)))

# Sign xor shift right 31
def shr31.bit(s: Bool, lo: Word(31n)) -> {O.Right(U32{W.cat(31n, 1n, lo, WCon{s, WNil{}})}, 31n) == Me.Bit(s) : U32}:
  match s lo:
    case True{} WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}
    case False{} WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

# Commutativity of Float32.add
# ----------------------------

def Cmp.flip(c: Cmp) -> Cmp:
  match c:
    case LT{}:
      GT{}
    case EQ{}:
      c
    case GT{}:
      LT{}

def word.cmp.flip(n: Nat, a: Word(n), b: Word(n)) -> {Word.cmp(n, b, a) == Cmp.flip(Word.cmp(n, a, b)) : Cmp}:
  match n a b:
    case 0n WNil{} WNil{}:
      {==}
    case 1n++p WCon{+x, +t} WCon{+y, +u}:
      Equal.trans(Cmp, Word.cmp.fin(y, x, Word.cmp(p, u, t)), Word.cmp.fin(y, x, Cmp.flip(Word.cmp(p, t, u))), Cmp.flip(Word.cmp.fin(x, y, Word.cmp(p, t, u))),
        Equal.cong(Cmp, Cmp, c => Word.cmp.fin(y, x, c), Word.cmp(p, u, t), Cmp.flip(Word.cmp(p, t, u)), word.cmp.flip(p, t, u)),
        {\{False: \{False: \{LT: {==}; \{EQ: {==}; \{GT: {==}; \{}}}}; \{True: \{LT: {==}; \{EQ: {==}; \{GT: {==}; \{}}}}; \{}}}; \{True: \{False: \{LT: {==}; \{EQ: {==}; \{GT: {==}; \{}}}}; \{True: \{LT: {==}; \{EQ: {==}; \{GT: {==}; \{}}}}; \{}}}; \{}}} : @x2: Bool -> @y2: Bool -> @c2: Cmp -> {Word.cmp.fin(y2, x2, Cmp.flip(c2)) == Cmp.flip(Word.cmp.fin(x2, y2, c2)) : Cmp}}(x, y, Word.cmp(p, t, u)))

def u32.cmp.flip(a: U32, b: U32) -> {U32.cmp(b, a) == Cmp.flip(U32.cmp(a, b)) : Cmp}:
  match a b:
    case U32{+x} U32{+y}:
      word.cmp.flip(32n, x, y)

def word.add.comm(+n: Nat, +a: Word(n), +b: Word(n)) -> {Word.add(n, a, b) == Word.add(n, b, a) : Word(n)}:
  %Q.inc.to(n, a) : {Word.add(n, _, b) == Word.add(n, b, _) : Word(n)}
  %Q.inc.to(n, b) : {Word.add(n, N.from(n, N.to(n, a)), _) == Word.add(n, _, N.from(n, N.to(n, a))) : Word(n)}
  %Equal.sym(Word(n), Word.add(n, N.from(n, N.to(n, a)), N.from(n, N.to(n, b))), N.from(n, Nat.add(N.to(n, a), N.to(n, b))), N.add(N.to(n, a), N.to(n, b), n)) : {_ == Word.add(n, N.from(n, N.to(n, b)), N.from(n, N.to(n, a))) : Word(n)}
  %Equal.sym(Word(n), Word.add(n, N.from(n, N.to(n, b)), N.from(n, N.to(n, a))), N.from(n, Nat.add(N.to(n, b), N.to(n, a))), N.add(N.to(n, b), N.to(n, a), n)) : {N.from(n, Nat.add(N.to(n, a), N.to(n, b))) == _ : Word(n)}
  Equal.cong(Nat, Word(n), k => N.from(n, k), Nat.add(N.to(n, a), N.to(n, b)), Nat.add(N.to(n, b), N.to(n, a)), K.add.comm(N.to(n, a), N.to(n, b)))

def sum.diff.comm(+n: Nat, c: Cmp, sa: Bool, sb: Bool, +a: Word(1n+n), +b: Word(1n+n), +q: U32, +hc: {Word.cmp(1n+n, a, b) == c : Cmp}) ->
  {Fl.Float.sum.diff(n, c, sa, sb, a, b, q) == Fl.Float.sum.diff(n, Cmp.flip(c), sb, sa, b, a, q) : Fl.Float.Real<1n+n>}:
  match c:
    case GT{}:
      {==}
    case LT{}:
      {==}
    case EQ{}:
      {==}

def sum.eq.comm(+n: Nat, sa: Bool, sb: Bool, +a: Word(1n+n), +b: Word(1n+n), +q: U32) ->
  {Fl.Float.sum.signed(n, Bool.xor(sa, sb), sa, sb, a, b, q) == Fl.Float.sum.signed(n, Bool.xor(sb, sa), sb, sa, b, a, q) : Fl.Float.Real<1n+n>}:
  match sa sb:
    case False{} False{}:
      Equal.cong(Word(1n+n), Fl.Float.Real<1n+n>, w => Fl.Float.Real{sa, w, q}, Word.add(1n+n, a, b), Word.add(1n+n, b, a), word.add.comm(1n+n, a, b))
    case True{} True{}:
      Equal.cong(Word(1n+n), Fl.Float.Real<1n+n>, w => Fl.Float.Real{sa, w, q}, Word.add(1n+n, a, b), Word.add(1n+n, b, a), word.add.comm(1n+n, a, b))
    case False{} True{}:
      %Equal.sym(Cmp, Word.cmp(1n+n, b, a), Cmp.flip(Word.cmp(1n+n, a, b)), word.cmp.flip(1n+n, a, b)) :
        {Fl.Float.sum.diff(n, Word.cmp(1n+n, a, b), sa, sb, a, b, q) == Fl.Float.sum.diff(n, _, sb, sa, b, a, q) : Fl.Float.Real<1n+n>}
      sum.diff.comm(n, Word.cmp(1n+n, a, b), sa, sb, a, b, q, {==})
    case True{} False{}:
      %Equal.sym(Cmp, Word.cmp(1n+n, b, a), Cmp.flip(Word.cmp(1n+n, a, b)), word.cmp.flip(1n+n, a, b)) :
        {Fl.Float.sum.diff(n, Word.cmp(1n+n, a, b), sa, sb, a, b, q) == Fl.Float.sum.diff(n, _, sb, sa, b, a, q) : Fl.Float.Real<1n+n>}
      sum.diff.comm(n, Word.cmp(1n+n, a, b), sa, sb, a, b, q, {==})

def min0(+u: U32) -> {U32.min(0, u) == 0 : U32}:
  match u:
    case U32{+w}:
      By.bool.of(U32.is_lt(0, u), b => {Bool.pick(U32, b, 0, u) == 0 : U32}, h => {==}, h => (%Equal.sym(U32, u, Gr.U(U32.to_nat(u)), Nu.of(u)) : {_ == 0 : U32}; +h2 = {(%Nu.lt(0n, U32.to_nat(u), {==}, Nu.to.fits(u)) : {_ == False{} : Bool}; %Nu.of(u) : {U32.is_lt(0, _) == False{} : Bool}; h) : {Nat.is_lt(0n, U32.to_nat(u)) == False{} : Bool}}; %Equal.sym(Nat, U32.to_nat(u), 0n, K.le.zero(U32.to_nat(u), K.lt.not(0n, U32.to_nat(u), h2))) : {Gr.U(_) == 0 : U32}; {==}))

def sum.of.comm(+n: Nat, x: Fl.Float.Real<n>, y: Fl.Float.Real<n>) -> {Fl.Float.sum.of(n, x, y) == Fl.Float.sum.of(n, y, x) : Fl.Float.Real<1n+n>}:
  match x y:
    case Fl.Float.Real{+sa, +ga, +qa} Fl.Float.Real{+sb, +gb, +qb}:
      By.cmp.of(U32.cmp(qa, qb), c => {Fl.Float.sum.of(n, Fl.Float.Real{sa, ga, qa}, Fl.Float.Real{sb, gb, qb}) == Fl.Float.sum.of(n, Fl.Float.Real{sb, gb, qb}, Fl.Float.Real{sa, ga, qa}) : Fl.Float.Real<1n+n>}, +hc => (+hf = Equal.trans(Cmp, U32.cmp(qb, qa), Cmp.flip(U32.cmp(qa, qb)), GT{}, u32.cmp.flip(qa, qb), Equal.cong(Cmp, Cmp, k => Cmp.flip(k), U32.cmp(qa, qb), LT{}, hc)); %Equal.sym(Cmp, U32.cmp(qa, qb), LT{}, hc) : {Bool.pick(Fl.Float.Real<1n+n>, Cmp.is_ge(_), Fl.Float.sum.align(n, sa, ga, qa, sb, gb, qb), Fl.Float.sum.align(n, sb, gb, qb, sa, ga, qa)) == Bool.pick(Fl.Float.Real<1n+n>, U32.is_ge(qb, qa), Fl.Float.sum.align(n, sb, gb, qb, sa, ga, qa), Fl.Float.sum.align(n, sa, ga, qa, sb, gb, qb)) : Fl.Float.Real<1n+n>}; %Equal.sym(Cmp, U32.cmp(qb, qa), GT{}, hf) : {Fl.Float.sum.align(n, sb, gb, qb, sa, ga, qa) == Bool.pick(Fl.Float.Real<1n+n>, Cmp.is_ge(_), Fl.Float.sum.align(n, sb, gb, qb, sa, ga, qa), Fl.Float.sum.align(n, sa, ga, qa, sb, gb, qb)) : Fl.Float.Real<1n+n>}; {==}), +hc => (+eq = Q.eq.of(qa, qb, Equal.cong(Cmp, Bool, k => Cmp.is_eq(k), U32.cmp(qa, qb), EQ{}, hc)); %eq : {Fl.Float.sum.of(n, Fl.Float.Real{sa, ga, qa}, Fl.Float.Real{sb, gb, _}) == Fl.Float.sum.of(n, Fl.Float.Real{sb, gb, _}, Fl.Float.Real{sa, ga, qa}) : Fl.Float.Real<1n+n>}; %Equal.sym(Bool, U32.is_ge(qa, qa), True{}, Equal.cong(Cmp, Bool, k => Cmp.is_ge(k), U32.cmp(qa, qa), EQ{}, (%Equal.sym(U32, qa, qb, eq) : {U32.cmp(qa, _) == EQ{} : Cmp}; hc))) : {Bool.pick(Fl.Float.Real<1n+n>, _, Fl.Float.sum.align(n, sa, ga, qa, sb, gb, qa), Fl.Float.sum.align(n, sb, gb, qa, sa, ga, qa)) == Bool.pick(Fl.Float.Real<1n+n>, _, Fl.Float.sum.align(n, sb, gb, qa, sa, ga, qa), Fl.Float.sum.align(n, sa, ga, qa, sb, gb, qa)) : Fl.Float.Real<1n+n>}; %Equal.sym(U32, U32.sub(qa, qa), 0, Gr.eq([], [qa], Gr.G.s{Gr.G.v{0n}, Gr.G.v{0n}}, Gr.G.k{0}, {==})) : {Fl.Float.sum.signed(n, Bool.xor(sa, sb), sa, sb, Sd.Word.resize(n, 1n+n, ga), Fl.Float.shr_jam(U32.to_nat(U32.min(_, U32.from_nat(1n+n))), 1n+n, Sd.Word.resize(n, 1n+n, gb)), qa) == Fl.Float.sum.signed(n, Bool.xor(sb, sa), sb, sa, Sd.Word.resize(n, 1n+n, gb), Fl.Float.shr_jam(U32.to_nat(U32.min(_, U32.from_nat(1n+n))), 1n+n, Sd.Word.resize(n, 1n+n, ga)), qa) : Fl.Float.Real<1n+n>}; %Equal.sym(U32, U32.min(0, U32.from_nat(1n+n)), 0, min0(U32.from_nat(1n+n))) : {Fl.Float.sum.signed(n, Bool.xor(sa, sb), sa, sb, Sd.Word.resize(n, 1n+n, ga), Fl.Float.shr_jam(U32.to_nat(_), 1n+n, Sd.Word.resize(n, 1n+n, gb)), qa) == Fl.Float.sum.signed(n, Bool.xor(sb, sa), sb, sa, Sd.Word.resize(n, 1n+n, gb), Fl.Float.shr_jam(U32.to_nat(_), 1n+n, Sd.Word.resize(n, 1n+n, ga)), qa) : Fl.Float.Real<1n+n>}; sum.eq.comm(n, sa, sb, Sd.Word.resize(n, 1n+n, ga), Sd.Word.resize(n, 1n+n, gb), qa)), +hc => (+hf = Equal.trans(Cmp, U32.cmp(qb, qa), Cmp.flip(U32.cmp(qa, qb)), LT{}, u32.cmp.flip(qa, qb), Equal.cong(Cmp, Cmp, k => Cmp.flip(k), U32.cmp(qa, qb), GT{}, hc)); %Equal.sym(Cmp, U32.cmp(qa, qb), GT{}, hc) : {Bool.pick(Fl.Float.Real<1n+n>, Cmp.is_ge(_), Fl.Float.sum.align(n, sa, ga, qa, sb, gb, qb), Fl.Float.sum.align(n, sb, gb, qb, sa, ga, qa)) == Bool.pick(Fl.Float.Real<1n+n>, U32.is_ge(qb, qa), Fl.Float.sum.align(n, sb, gb, qb, sa, ga, qa), Fl.Float.sum.align(n, sa, ga, qa, sb, gb, qb)) : Fl.Float.Real<1n+n>}; %Equal.sym(Cmp, U32.cmp(qb, qa), LT{}, hf) : {Fl.Float.sum.align(n, sa, ga, qa, sb, gb, qb) == Bool.pick(Fl.Float.Real<1n+n>, Cmp.is_ge(_), Fl.Float.sum.align(n, sb, gb, qb, sa, ga, qa), Fl.Float.sum.align(n, sa, ga, qa, sb, gb, qb)) : Fl.Float.Real<1n+n>}; {==}))

def class.add.comm(a: Fl.Float.Class<24n>, b: Fl.Float.Class<24n>) ->
  {Mt.Out(28n, Fl.Float.add.class(24n, a, b)) == Mt.Out(28n, Fl.Float.add.class(24n, b, a)) : U32}:
  match a b:
    case Fl.Float.Class.nan{_} Fl.Float.Class.nan{_}:
      {==}
    case Fl.Float.Class.nan{_} Fl.Float.Class.inf{_}:
      {==}
    case Fl.Float.Class.nan{_} Fl.Float.Class.zero{_}:
      {==}
    case Fl.Float.Class.nan{_} Fl.Float.Class.num{_}:
      {==}
    case Fl.Float.Class.inf{_} Fl.Float.Class.nan{_}:
      {==}
    case Fl.Float.Class.zero{_} Fl.Float.Class.nan{_}:
      {==}
    case Fl.Float.Class.num{_} Fl.Float.Class.nan{_}:
      {==}
    case Fl.Float.Class.inf{True{}} Fl.Float.Class.inf{True{}}:
      {==}
    case Fl.Float.Class.inf{True{}} Fl.Float.Class.inf{False{}}:
      {==}
    case Fl.Float.Class.inf{False{}} Fl.Float.Class.inf{True{}}:
      {==}
    case Fl.Float.Class.inf{False{}} Fl.Float.Class.inf{False{}}:
      {==}
    case Fl.Float.Class.inf{_} Fl.Float.Class.zero{_}:
      {==}
    case Fl.Float.Class.inf{_} Fl.Float.Class.num{_}:
      {==}
    case Fl.Float.Class.zero{_} Fl.Float.Class.inf{_}:
      {==}
    case Fl.Float.Class.num{_} Fl.Float.Class.inf{_}:
      {==}
    case Fl.Float.Class.zero{True{}} Fl.Float.Class.zero{True{}}:
      {==}
    case Fl.Float.Class.zero{True{}} Fl.Float.Class.zero{False{}}:
      {==}
    case Fl.Float.Class.zero{False{}} Fl.Float.Class.zero{True{}}:
      {==}
    case Fl.Float.Class.zero{False{}} Fl.Float.Class.zero{False{}}:
      {==}
    case Fl.Float.Class.zero{_} Fl.Float.Class.num{_}:
      {==}
    case Fl.Float.Class.num{_} Fl.Float.Class.zero{_}:
      {==}
    case Fl.Float.Class.num{+x} Fl.Float.Class.num{+y}:
      Equal.cong(Fl.Float.Real<28n>, U32, z => Mt.Out(28n, Fl.Float.Class.num{z}),
        Fl.Float.sum(27n, Fl.Float.Real.resize(24n, x, 27n), Fl.Float.Real.resize(24n, y, 27n)),
        Fl.Float.sum(27n, Fl.Float.Real.resize(24n, y, 27n), Fl.Float.Real.resize(24n, x, 27n)),
        {\{Fl.Float.Real: sa => ga => qa => \{Fl.Float.Real: sb => gb => qb => sum.of.comm(27n, Fl.Float.normalize(27n, 27n, sa, ga, qa), Fl.Float.normalize(27n, 27n, sb, gb, qb)); \{}}; \{}} : @x2: Fl.Float.Real<27n> -> @y2: Fl.Float.Real<27n> -> {Fl.Float.sum(27n, x2, y2) == Fl.Float.sum(27n, y2, x2) : Fl.Float.Real<1n+27n>}}(Fl.Float.Real.resize(24n, x, 27n), Fl.Float.Real.resize(24n, y, 27n)))

def k.eq(+k: U32, +c: Nat, h: {c == U32.to_nat(k) : Nat}) -> {k == Gr.U(c) : U32}:
  %Equal.sym(Nat, c, U32.to_nat(k), h) : {k == Gr.U(_) : U32}
  Nu.of(k)

def k.fits30(+k: U32, +c: Nat, h: {c == U32.to_nat(k) : Nat}, r: {O.Right(k, 30n) == 0 : U32}) -> Ne.Fits(30n, c):
  %Equal.sym(Nat, c, U32.to_nat(k), h) : Ne.Fits(30n, _)
  Dg.fits.halved(30n, 0n, U32.to_nat(k), (%Rd.zero.of(Q.halved(30n, U32.to_nat(k)), N.fits.le(32n, Q.halved(30n, U32.to_nat(k)), U32.to_nat(k), Ro.halved.le(30n, U32.to_nat(k)), Nu.to.fits(k)), (%Nu.right(30n, U32.to_nat(k), Nu.to.fits(k)) : {0 == _ : U32}; %Nu.of(k) : {0 == O.Right(_, 30n) : U32}; Equal.sym(U32, O.Right(k, 30n), 0, r))) : Ne.Fits(0n, _); {==}))

def double.sub(a: Nat, b: Nat) -> Dg.Eq(Nat.sub(Nat.double(a), Nat.double(b)), Nat.double(Nat.sub(a, b))):
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+q:
      double.sub(p, q)

def times2.sub(k: Nat, +a: Nat, +b: Nat) -> Dg.Eq(Nat.sub(Q.times2(k, a), Q.times2(k, b)), Q.times2(k, Nat.sub(a, b))):
  match k:
    case 0n:
      {==}
    case 1n++p:
      %double.sub(a, b) : Dg.Eq(Nat.sub(Q.times2(p, Nat.double(a)), Q.times2(p, Nat.double(b))), Q.times2(p, _))
      times2.sub(p, Nat.double(a), Nat.double(b))

def times2.lt(k: Nat, +b: Nat, +a: Nat, +h: L.Le(1n+b, a)) -> L.Le(1n+Q.times2(k, b), Q.times2(k, a)):
  match k:
    case 0n:
      h
    case 1n+p:
      times2.lt(p, Nat.double(b), Nat.double(a), L.le([b, a], [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}], L.P{L.C{1n}, L.T{L.V{0n}}}, L.T{L.V{1n}}, (h, (h, {==}))))

def lose.zero.nat(k: Nat) -> Dg.Eq(Dg.Lose(k, 0n), 0n):
  match k:
    case 0n:
      {==}
    case 1n+p:
      lose.zero.nat(p)

def lose.zero(+d: U32) -> {Ro.Lose(0, d) == 0 : U32}:
  %Equal.sym(U32, d, Gr.U(U32.to_nat(d)), Nu.of(d)) : {Ro.Lose(0, _) == 0 : U32}
  %Equal.sym(U32, Ro.Lose(Gr.U(0n), Gr.U(U32.to_nat(d))), Gr.U(Dg.Lose(Ro.Least(U32.to_nat(d), 31n), 0n)), Ro.lose(0n, U32.to_nat(d), {==}, Nu.to.fits(d))) : {_ == 0 : U32}
  Equal.cong(Nat, U32, x => Gr.U(x), Dg.Lose(Ro.Least(U32.to_nat(d), 31n), 0n), 0n, lose.zero.nat(Ro.Least(U32.to_nat(d), 31n)))

def lost.sum(k: Nat, +a: Nat, +b: Nat) -> {Dg.Lost(k, Nat.add(Q.times2(k, a), b)) == Dg.Lost(k, b) : Bool}:
  match k:
    case 0n:
      {==}
    case 1n++p:
      %Q.times2.out(p, a) : {Bool.or(Q.odd(Nat.add(_, b)), Dg.Lost(p, Q.half(Nat.add(_, b)))) == Bool.or(Q.odd(b), Dg.Lost(p, Q.half(b))) : Bool}
      %Equal.sym(Bool, Q.odd(Nat.add(Nat.double(Q.times2(p, a)), b)), Q.odd(b), Dg.odd.sum(Q.times2(p, a), b)) :
        {Bool.or(_, Dg.Lost(p, Q.half(Nat.add(Nat.double(Q.times2(p, a)), b)))) == Bool.or(Q.odd(b), Dg.Lost(p, Q.half(b))) : Bool}
      %Equal.sym(Nat, Q.half(Nat.add(Nat.double(Q.times2(p, a)), b)), Nat.add(Q.times2(p, a), Q.half(b)), Dg.half.sum(Q.times2(p, a), b)) :
        {Bool.or(Q.odd(b), Dg.Lost(p, _)) == Bool.or(Q.odd(b), Dg.Lost(p, Q.half(b))) : Bool}
      Equal.cong(Bool, Bool, x => Bool.or(Q.odd(b), x), Dg.Lost(p, Nat.add(Q.times2(p, a), Q.half(b))), Dg.Lost(p, Q.half(b)), lost.sum(p, a, Q.half(b)))

def jam.add.even(l: Bool, +a: Nat, +q: Nat) -> Dg.Eq(Dg.Jam(l, Nat.add(Nat.double(a), q)), Nat.add(Nat.double(a), Dg.Jam(l, q))):
  match l:
    case False{}:
      {==}
    case True{}:
      %Equal.sym(Nat, Q.half(Nat.add(Nat.double(a), q)), Nat.add(a, Q.half(q)), Dg.half.sum(a, q)) : Dg.Eq(1n+Nat.double(_), Nat.add(Nat.double(a), 1n+Nat.double(Q.half(q))))
      %Equal.sym(Nat, Nat.double(Nat.add(a, Q.half(q))), Nat.add(Nat.double(a), Nat.double(Q.half(q))), D.double.add(a, Q.half(q))) : Dg.Eq(1n+_, Nat.add(Nat.double(a), 1n+Nat.double(Q.half(q))))
      Equal.sym(Nat, Nat.add(Nat.double(a), 1n+Nat.double(Q.half(q))), 1n+Nat.add(Nat.double(a), Nat.double(Q.half(q))), K.add.succ(Nat.double(a), Nat.double(Q.half(q))))

def lose.add.even(+a: Nat, +b: Nat) -> Dg.Eq(Dg.Lose(3n, Nat.add(Q.times2(3n, Nat.double(a)), b)), Nat.add(Nat.double(a), Dg.Lose(3n, b))):
  %Equal.sym(Nat, Dg.Lose(3n, Nat.add(Q.times2(3n, Nat.double(a)), b)), Dg.Jam(Dg.Lost(3n, Nat.add(Q.times2(3n, Nat.double(a)), b)), Q.halved(3n, Nat.add(Q.times2(3n, Nat.double(a)), b))), Dg.lose.is(2n, Nat.add(Q.times2(3n, Nat.double(a)), b))) :
    Dg.Eq(_, Nat.add(Nat.double(a), Dg.Lose(3n, b)))
  %Equal.sym(Nat, Dg.Lose(3n, b), Dg.Jam(Dg.Lost(3n, b), Q.halved(3n, b)), Dg.lose.is(2n, b)) :
    Dg.Eq(Dg.Jam(Dg.Lost(3n, Nat.add(Q.times2(3n, Nat.double(a)), b)), Q.halved(3n, Nat.add(Q.times2(3n, Nat.double(a)), b))), Nat.add(Nat.double(a), _))
  %Equal.sym(Bool, Dg.Lost(3n, Nat.add(Q.times2(3n, Nat.double(a)), b)), Dg.Lost(3n, b), lost.sum(3n, Nat.double(a), b)) :
    Dg.Eq(Dg.Jam(_, Q.halved(3n, Nat.add(Q.times2(3n, Nat.double(a)), b))), Nat.add(Nat.double(a), Dg.Jam(Dg.Lost(3n, b), Q.halved(3n, b))))
  %Equal.sym(Nat, Q.halved(3n, Nat.add(Q.times2(3n, Nat.double(a)), b)), Nat.add(Nat.double(a), Q.halved(3n, b)), Dg.halved.sum(3n, Nat.double(a), b)) :
    Dg.Eq(Dg.Jam(Dg.Lost(3n, b), _), Nat.add(Nat.double(a), Dg.Jam(Dg.Lost(3n, b), Q.halved(3n, b))))
  jam.add.even(Dg.Lost(3n, b), a, Q.halved(3n, b))

# Subtraction under Lose(3n, -)
def double.lt(x: Nat, y: Nat, h: L.Le(1n+Nat.double(x), Nat.double(y))) -> L.Le(1n+x, y):
  match x y:
    case 0n 0n:
      h
    case 0n 1n+q:
      K.le.of_zero(q)
    case 1n+p 0n:
      h
    case 1n+p 1n+q:
      double.lt(p, q, h)

def double.le(x: Nat, y: Nat, h: L.Le(Nat.double(x), Nat.double(y))) -> L.Le(x, y):
  match x y:
    case 0n +y0:
      K.le.of_zero(y0)
    case 1n+p 0n:
      h
    case 1n+p 1n+q:
      double.le(p, q, h)

def Rem3(b0: Bool, b1: Bool, b2: Bool) -> Nat:
  Q.bit(b0, Q.bit(b1, Q.bit(b2, 0n)))

def rem3.info(r: Nat, h1: L.Le(1n, r), h7: L.Le(r, 7n)) -> K.P2(Dg.Eq(Q.halved(3n, r), 0n), {Dg.Lost(3n, r) == True{} : Bool}):
  match r:
    case 0n:
      K.ff(K.P2(Dg.Eq(0n, 0n), {False{} == True{} : Bool}), h1)
    case 1n:
      ({==}, {==})
    case 2n:
      ({==}, {==})
    case 3n:
      ({==}, {==})
    case 4n:
      ({==}, {==})
    case 5n:
      ({==}, {==})
    case 6n:
      ({==}, {==})
    case 7n:
      ({==}, {==})
    case 8n+p:
      K.ff(K.P2(Dg.Eq(Q.halved(3n, 8n+p), 0n), {Dg.Lost(3n, 8n+p) == True{} : Bool}), h7)

def lose3.pos(+x: Nat, +r: Nat, +h1: L.Le(1n, r), +h7: L.Le(r, 7n)) -> Dg.Eq(Dg.Lose(3n, Nat.add(Q.times2(3n, x), r)), Dg.Jam(True{}, x)):
  +p = rem3.info(r, h1, h7)
  %Equal.sym(Nat, Dg.Lose(3n, Nat.add(Q.times2(3n, x), r)), Dg.Jam(Dg.Lost(3n, Nat.add(Q.times2(3n, x), r)), Q.halved(3n, Nat.add(Q.times2(3n, x), r))), Dg.lose.is(2n, Nat.add(Q.times2(3n, x), r))) :
    Dg.Eq(_, Dg.Jam(True{}, x))
  %Equal.sym(Bool, Dg.Lost(3n, Nat.add(Q.times2(3n, x), r)), Dg.Lost(3n, r), lost.sum(3n, x, r)) :
    Dg.Eq(Dg.Jam(_, Q.halved(3n, Nat.add(Q.times2(3n, x), r))), Dg.Jam(True{}, x))
  %Equal.sym(Bool, Dg.Lost(3n, r), True{}, K.p2.snd(Dg.Eq(Q.halved(3n, r), 0n), {Dg.Lost(3n, r) == True{} : Bool}, p)) :
    Dg.Eq(Dg.Jam(_, Q.halved(3n, Nat.add(Q.times2(3n, x), r))), Dg.Jam(True{}, x))
  %Equal.sym(Nat, Q.halved(3n, Nat.add(Q.times2(3n, x), r)), Nat.add(x, Q.halved(3n, r)), Dg.halved.sum(3n, x, r)) :
    Dg.Eq(Dg.Jam(True{}, _), Dg.Jam(True{}, x))
  %Equal.sym(Nat, Q.halved(3n, r), 0n, K.p2.fst(Dg.Eq(Q.halved(3n, r), 0n), {Dg.Lost(3n, r) == True{} : Bool}, p)) :
    Dg.Eq(Dg.Jam(True{}, Nat.add(x, _)), Dg.Jam(True{}, x))
  Equal.cong(Nat, Nat, z => Dg.Jam(True{}, z), Nat.add(x, 0n), x, K.add.zero(x))

def sub.add.cancel(+x: Nat, +y: Nat) -> Dg.Eq(Nat.sub(Nat.add(y, x), y), x):
  K.sub.add(y, x)

def lose.sub.rem.par(qb: Bool, +a: Nat, +u: Nat, +r: Nat, +h1: L.Le(1n, r), +h7: L.Le(r, 7n), +hl: L.Le(1n+Q.bit(qb, u), Nat.double(a))) ->
  Dg.Eq(Dg.Lose(3n, Nat.sub(Q.times2(3n, Nat.double(a)), Nat.add(Q.times2(3n, Q.bit(qb, u)), r))), Nat.sub(Nat.double(a), Dg.Lose(3n, Nat.add(Q.times2(3n, Q.bit(qb, u)), r)))):
  match qb:
    case False{}:
      +r2 = Nat.sub(8n, r)
      +er = K.le.sub(r, 8n, L.le([r], [L.F{L.V{0n}, L.C{7n}}], L.V{0n}, L.C{8n}, (h7, {==})))
      +hr21 = L.le([r2, r], [L.F{L.C{8n}, L.P{L.V{1n}, L.V{0n}}}, L.F{L.V{1n}, L.C{7n}}], L.C{1n}, L.V{0n}, (L.eq.le(L.Ev(L.C{8n}, [r2, r]), L.Ev(L.P{L.V{1n}, L.V{0n}}, [r2, r]), L.flip(L.P{L.V{1n}, L.V{0n}}, L.C{8n}, [r2, r], er)), (h7, {==})))
      +hr27 = L.le([r2, r], [L.F{L.P{L.V{1n}, L.V{0n}}, L.C{8n}}, L.F{L.C{1n}, L.V{1n}}], L.V{0n}, L.C{7n}, (L.eq.le(L.Ev(L.P{L.V{1n}, L.V{0n}}, [r2, r]), L.Ev(L.C{8n}, [r2, r]), er), (h1, {==})))
      +lu = double.lt(u, a, hl)
      +c = Nat.sub(a, 1n+u)
      +ea = K.le.sub(1n+u, a, lu)
      %ea :
        Dg.Eq(Dg.Lose(3n, Nat.sub(Q.times2(3n, Nat.double(_)), Nat.add(Q.times2(3n, Nat.double(u)), r))), Nat.sub(Nat.double(_), Dg.Lose(3n, Nat.add(Q.times2(3n, Nat.double(u)), r))))
      %Equal.sym(Nat, Dg.Lose(3n, Nat.add(Q.times2(3n, Nat.double(u)), r)), Dg.Jam(True{}, Nat.double(u)), lose3.pos(Nat.double(u), r, h1, h7)) :
        Dg.Eq(Dg.Lose(3n, Nat.sub(Q.times2(3n, Nat.double(Nat.add(1n+u, c))), Nat.add(Q.times2(3n, Nat.double(u)), r))), Nat.sub(Nat.double(Nat.add(1n+u, c)), _))
      %Equal.sym(Nat, Q.half(Nat.double(u)), u, Dg.half.double(u)) :
        Dg.Eq(Dg.Lose(3n, Nat.sub(Q.times2(3n, Nat.double(Nat.add(1n+u, c))), Nat.add(Q.times2(3n, Nat.double(u)), r))), Nat.sub(Nat.double(Nat.add(1n+u, c)), 1n+Nat.double(_)))
      +es1 = L.eq([u, c, r, r2], [L.F{L.C{8n}, L.P{L.V{2n}, L.V{3n}}}], L.T{L.T{L.T{L.T{L.P{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}}}}}, L.P{L.P{L.T{L.T{L.T{L.T{L.V{0n}}}}}, L.V{2n}}, L.P{L.T{L.T{L.T{L.P{L.C{1n}, L.T{L.V{1n}}}}}}, L.V{3n}}}, (L.flip(L.P{L.V{2n}, L.V{3n}}, L.C{8n}, [u, c, r, r2], er), {==}))
      %Equal.sym(Nat, Q.times2(3n, Nat.double(Nat.add(1n+u, c))), Nat.add(Nat.add(Q.times2(3n, Nat.double(u)), r), Nat.add(Q.times2(3n, 1n+Nat.double(c)), r2)), es1) :
        Dg.Eq(Dg.Lose(3n, Nat.sub(_, Nat.add(Q.times2(3n, Nat.double(u)), r))), Nat.sub(Nat.double(Nat.add(1n+u, c)), 1n+Nat.double(u)))
      %Equal.sym(Nat, Nat.sub(Nat.add(Nat.add(Q.times2(3n, Nat.double(u)), r), Nat.add(Q.times2(3n, 1n+Nat.double(c)), r2)), Nat.add(Q.times2(3n, Nat.double(u)), r)), Nat.add(Q.times2(3n, 1n+Nat.double(c)), r2),
        sub.add.cancel(Nat.add(Q.times2(3n, 1n+Nat.double(c)), r2), Nat.add(Q.times2(3n, Nat.double(u)), r))) :
        Dg.Eq(Dg.Lose(3n, _), Nat.sub(Nat.double(Nat.add(1n+u, c)), 1n+Nat.double(u)))
      %Equal.sym(Nat, Dg.Lose(3n, Nat.add(Q.times2(3n, 1n+Nat.double(c)), r2)), Dg.Jam(True{}, 1n+Nat.double(c)), lose3.pos(1n+Nat.double(c), r2, hr21, hr27)) :
        Dg.Eq(_, Nat.sub(Nat.double(Nat.add(1n+u, c)), 1n+Nat.double(u)))
      %Equal.sym(Nat, Q.half(1n+Nat.double(c)), c, Q.bit.half(True{}, c)) :
        Dg.Eq(1n+Nat.double(_), Nat.sub(Nat.double(Nat.add(1n+u, c)), 1n+Nat.double(u)))
      +es2 = L.eq([u, c], [], L.T{L.P{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}}, L.P{L.P{L.C{1n}, L.T{L.V{0n}}}, L.P{L.C{1n}, L.T{L.V{1n}}}}, {==})
      %Equal.sym(Nat, Nat.double(Nat.add(1n+u, c)), Nat.add(1n+Nat.double(u), 1n+Nat.double(c)), es2) :
        Dg.Eq(1n+Nat.double(c), Nat.sub(_, 1n+Nat.double(u)))
      Equal.sym(Nat, Nat.sub(Nat.add(1n+Nat.double(u), 1n+Nat.double(c)), 1n+Nat.double(u)), 1n+Nat.double(c), sub.add.cancel(1n+Nat.double(c), 1n+Nat.double(u)))
    case True{}:
      +r2 = Nat.sub(8n, r)
      +er = K.le.sub(r, 8n, L.le([r], [L.F{L.V{0n}, L.C{7n}}], L.V{0n}, L.C{8n}, (h7, {==})))
      +hr21 = L.le([r2, r], [L.F{L.C{8n}, L.P{L.V{1n}, L.V{0n}}}, L.F{L.V{1n}, L.C{7n}}], L.C{1n}, L.V{0n}, (L.eq.le(L.Ev(L.C{8n}, [r2, r]), L.Ev(L.P{L.V{1n}, L.V{0n}}, [r2, r]), L.flip(L.P{L.V{1n}, L.V{0n}}, L.C{8n}, [r2, r], er)), (h7, {==})))
      +hr27 = L.le([r2, r], [L.F{L.P{L.V{1n}, L.V{0n}}, L.C{8n}}, L.F{L.C{1n}, L.V{1n}}], L.V{0n}, L.C{7n}, (L.eq.le(L.Ev(L.P{L.V{1n}, L.V{0n}}, [r2, r]), L.Ev(L.C{8n}, [r2, r]), er), (h1, {==})))
      +lu = double.le(1n+u, a, L.le([u, a], [L.F{L.P{L.C{1n}, L.P{L.C{1n}, L.T{L.V{0n}}}}, L.T{L.V{1n}}}], L.T{L.P{L.C{1n}, L.V{0n}}}, L.T{L.V{1n}}, (hl, {==})))
      +c = Nat.sub(a, 1n+u)
      +ea = K.le.sub(1n+u, a, lu)
      %ea :
        Dg.Eq(Dg.Lose(3n, Nat.sub(Q.times2(3n, Nat.double(_)), Nat.add(Q.times2(3n, 1n+Nat.double(u)), r))), Nat.sub(Nat.double(_), Dg.Lose(3n, Nat.add(Q.times2(3n, 1n+Nat.double(u)), r))))
      %Equal.sym(Nat, Dg.Lose(3n, Nat.add(Q.times2(3n, 1n+Nat.double(u)), r)), Dg.Jam(qb, 1n+Nat.double(u)), lose3.pos(1n+Nat.double(u), r, h1, h7)) :
        Dg.Eq(Dg.Lose(3n, Nat.sub(Q.times2(3n, Nat.double(Nat.add(1n+u, c))), Nat.add(Q.times2(3n, 1n+Nat.double(u)), r))), Nat.sub(Nat.double(Nat.add(1n+u, c)), _))
      %Equal.sym(Nat, Q.half(1n+Nat.double(u)), u, Q.bit.half(qb, u)) :
        Dg.Eq(Dg.Lose(3n, Nat.sub(Q.times2(3n, Nat.double(Nat.add(1n+u, c))), Nat.add(Q.times2(3n, 1n+Nat.double(u)), r))), Nat.sub(Nat.double(Nat.add(1n+u, c)), 1n+Nat.double(_)))
      +es1 = L.eq([u, c, r, r2], [L.F{L.C{8n}, L.P{L.V{2n}, L.V{3n}}}], L.T{L.T{L.T{L.T{L.P{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}}}}}, L.P{L.P{L.T{L.T{L.T{L.P{L.C{1n}, L.T{L.V{0n}}}}}}, L.V{2n}}, L.P{L.T{L.T{L.T{L.T{L.V{1n}}}}}, L.V{3n}}}, (L.flip(L.P{L.V{2n}, L.V{3n}}, L.C{8n}, [u, c, r, r2], er), {==}))
      %Equal.sym(Nat, Q.times2(3n, Nat.double(Nat.add(1n+u, c))), Nat.add(Nat.add(Q.times2(3n, 1n+Nat.double(u)), r), Nat.add(Q.times2(3n, Nat.double(c)), r2)), es1) :
        Dg.Eq(Dg.Lose(3n, Nat.sub(_, Nat.add(Q.times2(3n, 1n+Nat.double(u)), r))), Nat.sub(Nat.double(Nat.add(1n+u, c)), 1n+Nat.double(u)))
      %Equal.sym(Nat, Nat.sub(Nat.add(Nat.add(Q.times2(3n, 1n+Nat.double(u)), r), Nat.add(Q.times2(3n, Nat.double(c)), r2)), Nat.add(Q.times2(3n, 1n+Nat.double(u)), r)), Nat.add(Q.times2(3n, Nat.double(c)), r2),
        sub.add.cancel(Nat.add(Q.times2(3n, Nat.double(c)), r2), Nat.add(Q.times2(3n, 1n+Nat.double(u)), r))) :
        Dg.Eq(Dg.Lose(3n, _), Nat.sub(Nat.double(Nat.add(1n+u, c)), 1n+Nat.double(u)))
      %Equal.sym(Nat, Dg.Lose(3n, Nat.add(Q.times2(3n, Nat.double(c)), r2)), Dg.Jam(qb, Nat.double(c)), lose3.pos(Nat.double(c), r2, hr21, hr27)) :
        Dg.Eq(_, Nat.sub(Nat.double(Nat.add(1n+u, c)), 1n+Nat.double(u)))
      %Equal.sym(Nat, Q.half(Nat.double(c)), c, Dg.half.double(c)) :
        Dg.Eq(1n+Nat.double(_), Nat.sub(Nat.double(Nat.add(1n+u, c)), 1n+Nat.double(u)))
      +es2 = L.eq([u, c], [], L.T{L.P{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}}, L.P{L.P{L.C{1n}, L.T{L.V{0n}}}, L.P{L.C{1n}, L.T{L.V{1n}}}}, {==})
      %Equal.sym(Nat, Nat.double(Nat.add(1n+u, c)), Nat.add(1n+Nat.double(u), 1n+Nat.double(c)), es2) :
        Dg.Eq(1n+Nat.double(c), Nat.sub(_, 1n+Nat.double(u)))
      Equal.sym(Nat, Nat.sub(Nat.add(1n+Nat.double(u), 1n+Nat.double(c)), 1n+Nat.double(u)), 1n+Nat.double(c), sub.add.cancel(1n+Nat.double(c), 1n+Nat.double(u)))

def lose.sub.rem(+a: Nat, +q: Nat, +r: Nat, +h1: L.Le(1n, r), +h7: L.Le(r, 7n), +h: L.Le(Nat.add(Q.times2(3n, q), r), Q.times2(3n, Nat.double(a)))) ->
  Dg.Eq(Dg.Lose(3n, Nat.sub(Q.times2(3n, Nat.double(a)), Nat.add(Q.times2(3n, q), r))), Nat.sub(Nat.double(a), Dg.Lose(3n, Nat.add(Q.times2(3n, q), r)))):
  +l1 = L.le([q, a, r], [L.F{L.P{L.T{L.T{L.T{L.V{0n}}}}, L.V{2n}}, L.T{L.T{L.T{L.T{L.V{1n}}}}}}, L.F{L.C{1n}, L.V{2n}}], L.P{L.C{1n}, L.T{L.T{L.T{L.V{0n}}}}}, L.T{L.T{L.T{L.T{L.V{1n}}}}}, (h, (h1, {==})))
  +l2 = double.lt(q, Nat.double(a), double.lt(Nat.double(q), Nat.double(Nat.double(a)), double.lt(Nat.double(Nat.double(q)), Nat.double(Nat.double(Nat.double(a))), l1)))
  %Q.halves(q) : Dg.Eq(Dg.Lose(3n, Nat.sub(Q.times2(3n, Nat.double(a)), Nat.add(Q.times2(3n, _), r))), Nat.sub(Nat.double(a), Dg.Lose(3n, Nat.add(Q.times2(3n, _), r))))
  lose.sub.rem.par(Q.odd(q), a, Q.half(q), r, h1, h7, (%Equal.sym(Nat, Q.bit(Q.odd(q), Q.half(q)), q, Q.halves(q)) : L.Le(1n+_, Nat.double(a)); l2))

def lose.sub.even(+a: Nat, +b: Nat, +h: L.Le(b, Q.times2(3n, Nat.double(a)))) ->
  Dg.Eq(Dg.Lose(3n, Nat.sub(Q.times2(3n, Nat.double(a)), b)), Nat.sub(Nat.double(a), Dg.Lose(3n, b))):
  +b0 = Q.odd(b)
  +b1 = Q.odd(Q.half(b))
  +b2 = Q.odd(Q.half(Q.half(b)))
  +q = Q.halved(3n, b)
  +eb = {(%Q.halves(b) : Dg.Eq(_, Nat.add(Q.times2(3n, q), Rem3(b0, b1, b2)));
         %Q.halves(Q.half(b)) : Dg.Eq(Q.bit(b0, _), Nat.add(Q.times2(3n, q), Rem3(b0, b1, b2)));
         %Q.halves(Q.half(Q.half(b))) : Dg.Eq(Q.bit(b0, Q.bit(b1, _)), Nat.add(Q.times2(3n, q), Rem3(b0, b1, b2)));
         {\{False: \{False: \{False: L.eq([q], [], L.T{L.T{L.T{L.V{0n}}}}, L.P{L.T{L.T{L.T{L.V{0n}}}}, L.C{0n}}, {==}); \{True: L.eq([q], [], L.T{L.T{L.P{L.C{1n}, L.T{L.V{0n}}}}}, L.P{L.T{L.T{L.T{L.V{0n}}}}, L.C{4n}}, {==}); \{}}}; \{True: \{False: L.eq([q], [], L.T{L.P{L.C{1n}, L.T{L.T{L.V{0n}}}}}, L.P{L.T{L.T{L.T{L.V{0n}}}}, L.C{2n}}, {==}); \{True: L.eq([q], [], L.T{L.P{L.C{1n}, L.T{L.P{L.C{1n}, L.T{L.V{0n}}}}}}, L.P{L.T{L.T{L.T{L.V{0n}}}}, L.C{6n}}, {==}); \{}}}; \{}}}; \{True: \{False: \{False: L.eq([q], [], L.P{L.C{1n}, L.T{L.T{L.T{L.V{0n}}}}}, L.P{L.T{L.T{L.T{L.V{0n}}}}, L.C{1n}}, {==}); \{True: L.eq([q], [], L.P{L.C{1n}, L.T{L.T{L.P{L.C{1n}, L.T{L.V{0n}}}}}}, L.P{L.T{L.T{L.T{L.V{0n}}}}, L.C{5n}}, {==}); \{}}}; \{True: \{False: L.eq([q], [], L.P{L.C{1n}, L.T{L.P{L.C{1n}, L.T{L.T{L.V{0n}}}}}}, L.P{L.T{L.T{L.T{L.V{0n}}}}, L.C{3n}}, {==}); \{True: L.eq([q], [], L.P{L.C{1n}, L.T{L.P{L.C{1n}, L.T{L.P{L.C{1n}, L.T{L.V{0n}}}}}}}, L.P{L.T{L.T{L.T{L.V{0n}}}}, L.C{7n}}, {==}); \{}}}; \{}}}; \{}}} : @b02: Bool -> @b12: Bool -> @b22: Bool -> Dg.Eq(Q.bit(b02, Q.bit(b12, Q.bit(b22, q))), Nat.add(Q.times2(3n, q), Rem3(b02, b12, b22)))}(b0, b1, b2)) : Dg.Eq(b, Nat.add(Q.times2(3n, q), Rem3(b0, b1, b2)))}
  %Equal.sym(Nat, b, Nat.add(Q.times2(3n, q), Rem3(b0, b1, b2)), eb) :
    Dg.Eq(Dg.Lose(3n, Nat.sub(Q.times2(3n, Nat.double(a)), _)), Nat.sub(Nat.double(a), Dg.Lose(3n, _)))
  {\{False: \{False: \{False: +h2 => (%Equal.sym(Nat, Nat.add(Q.times2(3n, q), 0n), Q.times2(3n, q), K.add.zero(Q.times2(3n, q))) : Dg.Eq(Dg.Lose(3n, Nat.sub(Q.times2(3n, Nat.double(a)), _)), Nat.sub(Nat.double(a), Dg.Lose(3n, _))); %Equal.sym(Nat, Dg.Lose(3n, Q.times2(3n, q)), q, Dg.lose.times2(3n, q)) : Dg.Eq(Dg.Lose(3n, Nat.sub(Q.times2(3n, Nat.double(a)), Q.times2(3n, q))), Nat.sub(Nat.double(a), _)); %Equal.sym(Nat, Nat.sub(Q.times2(3n, Nat.double(a)), Q.times2(3n, q)), Q.times2(3n, Nat.sub(Nat.double(a), q)), times2.sub(3n, Nat.double(a), q)) : Dg.Eq(Dg.Lose(3n, _), Nat.sub(Nat.double(a), q)); Dg.lose.times2(3n, Nat.sub(Nat.double(a), q))); \{True: +h2 => lose.sub.rem(a, q, 4n, {==}, {==}, h2); \{}}}; \{True: \{False: +h2 => lose.sub.rem(a, q, 2n, {==}, {==}, h2); \{True: +h2 => lose.sub.rem(a, q, 6n, {==}, {==}, h2); \{}}}; \{}}}; \{True: \{False: \{False: +h2 => lose.sub.rem(a, q, 1n, {==}, {==}, h2); \{True: +h2 => lose.sub.rem(a, q, 5n, {==}, {==}, h2); \{}}}; \{True: \{False: +h2 => lose.sub.rem(a, q, 3n, {==}, {==}, h2); \{True: +h2 => lose.sub.rem(a, q, 7n, {==}, {==}, h2); \{}}}; \{}}}; \{}}} : @b03: Bool -> @b13: Bool -> @b23: Bool -> @+h2: L.Le(Nat.add(Q.times2(3n, q), Rem3(b03, b13, b23)), Q.times2(3n, Nat.double(a))) -> Dg.Eq(Dg.Lose(3n, Nat.sub(Q.times2(3n, Nat.double(a)), Nat.add(Q.times2(3n, q), Rem3(b03, b13, b23)))), Nat.sub(Nat.double(a), Dg.Lose(3n, Nat.add(Q.times2(3n, q), Rem3(b03, b13, b23)))))}(b0, b1, b2, (%eb : L.Le(_, Q.times2(3n, Nat.double(a))); h))

# Magnitude ordering helpers
# --------------------------

def num.high(+e: Nat, +g: Nat, +h: {Bool.or(Nat.is_eq(e, 0n), Nat.is_eq(Q.halved(23n, g), 1n)) == True{} : Bool}, +l: L.Le(1n, e)) -> Dg.Top(23n, g):
  K.eq.nat(Q.halved(23n, g), 1n, (%Vi.is.zero.no(e, l) : {Bool.or(_, Nat.is_eq(Q.halved(23n, g), 1n)) == True{} : Bool}; h))

def size.eb.le.arith(+eb: Nat, +ea: Nat, +hga: Nat, +x: Nat, +y: Nat, hm: L.Le(x, y), h1: Dg.Eq(x, Nat.add(eb, 1n)), h2: Dg.Eq(y, Nat.add(ea, hga)), h3: L.Le(hga, 1n)) -> L.Le(eb, ea):
  L.le([eb, ea, x, y, hga], [L.F{L.V{2n}, L.V{3n}}, L.F{L.P{L.V{0n}, L.C{1n}}, L.V{2n}}, L.F{L.V{3n}, L.P{L.V{1n}, L.V{4n}}}, L.F{L.V{4n}, L.C{1n}}], L.V{0n}, L.V{1n}, (hm, (L.eq.le(L.Ev(L.P{L.V{0n}, L.C{1n}}, [eb, ea, x, y, hga]), L.Ev(L.V{2n}, [eb, ea, x, y, hga]), L.flip(L.V{2n}, L.P{L.V{0n}, L.C{1n}}, [eb, ea, x, y, hga], h1)), (L.eq.le(L.Ev(L.V{3n}, [eb, ea, x, y, hga]), L.Ev(L.P{L.V{1n}, L.V{4n}}, [eb, ea, x, y, hga]), h2), (h3, {==})))))

def size.eb.le(+ea: Nat, +ga: Nat, +eb: Nat, +gb: Nat, +fa: Ne.Fits(24n, ga), +fullb: {Bool.or(Nat.is_eq(eb, 0n), Nat.is_eq(Q.halved(23n, gb), 1n)) == True{} : Bool}, +le: L.Le(Cl.Size(eb, gb), Cl.Size(ea, ga))) -> L.Le(eb, ea):
  match eb:
    case 0n:
      K.le.of_zero(ea)
    case 1n++p:
      +hm = Dg.halved.mono(23n, Cl.Size(1n+p, gb), Cl.Size(ea, ga), le)
      +h1 = Equal.trans(Nat, Q.halved(23n, Cl.Size(1n+p, gb)), Nat.add(1n+p, Q.halved(23n, gb)), Nat.add(1n+p, 1n), Dg.halved.sum(23n, 1n+p, gb), Equal.cong(Nat, Nat, x => Nat.add(1n+p, x), Q.halved(23n, gb), 1n, num.high(1n+p, gb, fullb, K.le.of_zero(p))))
      +h2 = Dg.halved.sum(23n, ea, ga)
      +h3 = Pu.fits.one(Q.halved(23n, ga), Dg.halved.fits(23n, 1n, ga, fa))
      size.eb.le.arith(1n+p, ea, Q.halved(23n, ga), Q.halved(23n, Cl.Size(1n+p, gb)), Q.halved(23n, Cl.Size(ea, ga)), hm, h1, h2, h3)

def add.le.cancel(x: Nat, +a: Nat, +b: Nat, h: L.Le(Nat.add(x, a), Nat.add(x, b))) -> L.Le(a, b):
  match x:
    case 0n:
      h
    case 1n+p:
      add.le.cancel(p, a, b, h)

def size.same.gb(+e: Nat, +ga: Nat, +gb: Nat, +le: L.Le(Cl.Size(e, gb), Cl.Size(e, ga))) -> L.Le(gb, ga):
  add.le.cancel(Q.times2(23n, e), gb, ga, le)

def top.mono.k(+ka: Nat, +ga: Nat, +kb: Nat, +gb: Nat, +ta: Dg.Top(ka, ga), +tb: Dg.Top(kb, gb), +le: L.Le(gb, ga)) -> L.Le(kb, ka):
  By.bool.of(Nat.is_lt(ka, kb), c => L.Le(kb, ka), +e => (+d = Nat.sub(kb, 1n+ka); +ed = L.eq([ka, d, kb], [L.F{L.P{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.V{2n}}], L.P{L.V{0n}, L.P{L.C{1n}, L.V{1n}}}, L.V{2n}, (K.le.sub(1n+ka, kb, K.lt.le(ka, kb, e)), {==})); +h0 = Dg.halved.mono(kb, gb, ga, le); +hz = {(%ed : Dg.Eq(Q.halved(_, ga), 0n); %Equal.sym(Nat, Q.halved(Nat.add(ka, 1n+d), ga), Q.halved(1n+d, Q.halved(ka, ga)), Dg.halved.add(ka, 1n+d, ga)) : Dg.Eq(_, 0n); %Equal.sym(Nat, Q.halved(ka, ga), 1n, ta) : Dg.Eq(Q.halved(1n+d, _), 0n); Dg.halved.zero(d)) : Dg.Eq(Q.halved(kb, ga), 0n)}; K.ff(L.Le(kb, ka), (%tb : L.Le(_, 0n); %hz : L.Le(Q.halved(kb, gb), _); h0))), +e => K.lt.not(ka, kb, e))

def fits.lt.top(+k: Nat, +a: Nat, +b: Nat, +fb: Ne.Fits(k, b), +ta: Dg.Top(k, a)) -> L.Le(1n+b, a):
  By.bool.of(Nat.is_lt(b, a), c => L.Le(1n+b, a), +e => K.lt.le(b, a, e), +e => (+hm = Dg.halved.mono(k, a, b, K.lt.not(b, a, e)); +hz = Cl.none(k, b, fb); K.ff(L.Le(1n+b, a), (%ta : L.Le(_, 0n); %hz : L.Le(Q.halved(k, a), _); hm))))

def halved.lt.times2(k: Nat, +n: Nat, +m: Nat, h: L.Le(1n+n, Q.times2(k, m))) -> L.Le(1n+Q.halved(k, n), m):
  match k:
    case 0n:
      h
    case 1n++p:
      +h1 = {(%Equal.sym(Nat, Nat.double(Q.times2(p, m)), Q.times2(1n+p, m), Q.times2.out(p, m)) : L.Le(1n+n, _); h) : L.Le(1n+n, Nat.double(Q.times2(p, m)))}
      halved.lt.times2(p, Q.half(n), m, By.bool(Q.odd(n), b => @l: L.Le(1n+Q.bit(b, Q.half(n)), Nat.double(Q.times2(p, m))) -> L.Le(1n+Q.half(n), Q.times2(p, m)), l => double.le(1n+Q.half(n), Q.times2(p, m), L.le([Q.half(n), Q.times2(p, m)], [L.F{L.P{L.C{1n}, L.P{L.C{1n}, L.T{L.V{0n}}}}, L.T{L.V{1n}}}], L.T{L.P{L.C{1n}, L.V{0n}}}, L.T{L.V{1n}}, (l, {==}))), l => double.lt(Q.half(n), Q.times2(p, m), l))((%Equal.sym(Nat, Q.bit(Q.odd(n), Q.half(n)), n, Q.halves(n)) : L.Le(1n+_, Nat.double(Q.times2(p, m))); h1)))

def halved.upper.bit(b: Bool, +h: Nat, +m: Nat, -n: Nat, e: {Q.bit(b, h) == n : Nat}, +l: L.Le(1n+h, m)) -> L.Le(1n+n, Nat.double(m)):
  match b:
    case False{}:
      %e : L.Le(1n+_, Nat.double(m))
      L.le([h, m], [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}], L.P{L.C{1n}, L.T{L.V{0n}}}, L.T{L.V{1n}}, (l, (l, {==})))
    case True{}:
      %e : L.Le(1n+_, Nat.double(m))
      L.le([h, m], [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}], L.P{L.C{1n}, L.P{L.C{1n}, L.T{L.V{0n}}}}, L.T{L.V{1n}}, (l, (l, {==})))

def halved.upper(k: Nat, +n: Nat) -> L.Le(1n+n, Q.times2(k, 1n+Q.halved(k, n))):
  match k:
    case 0n:
      K.le.refl(1n+n)
    case 1n++p:
      %Q.times2.out(p, 1n+Q.halved(p, Q.half(n))) : L.Le(1n+n, _)
      halved.upper.bit(Q.odd(n), Q.half(n), Q.times2(p, 1n+Q.halved(p, Q.half(n))), n, Q.halves(n), halved.upper(p, Q.half(n)))

def halved.add.le.tight(+k: Nat, +a: Nat, +b: Nat) -> L.Le(Q.halved(k, Nat.add(a, b)), 1n+Nat.add(Q.halved(k, a), Q.halved(k, b))):
  +ha = halved.upper(k, a)
  +hb = halved.upper(k, b)
  +hsum = L.le([a, b, Q.times2(k, 1n+Q.halved(k, a)), Q.times2(k, 1n+Q.halved(k, b))], [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{2n}}, L.F{L.P{L.C{1n}, L.V{1n}}, L.V{3n}}], L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}, L.P{L.V{2n}, L.V{3n}}, (ha, (hb, {==})))
  +hlt = halved.lt.times2(k, Nat.add(a, b), Nat.add(1n+Q.halved(k, a), 1n+Q.halved(k, b)),
    (%Equal.sym(Nat, Q.times2(k, Nat.add(1n+Q.halved(k, a), 1n+Q.halved(k, b))), Nat.add(Q.times2(k, 1n+Q.halved(k, a)), Q.times2(k, 1n+Q.halved(k, b))), Cl.times2.sum(k, 1n+Q.halved(k, a), 1n+Q.halved(k, b))) : L.Le(1n+Nat.add(a, b), _); hsum))
  L.le([Q.halved(k, Nat.add(a, b)), Q.halved(k, a), Q.halved(k, b)], [L.F{L.P{L.C{1n}, L.V{0n}}, L.P{L.P{L.C{1n}, L.V{1n}}, L.P{L.C{1n}, L.V{2n}}}}], L.V{0n}, L.P{L.C{1n}, L.P{L.V{1n}, L.V{2n}}}, (hlt, {==}))

def cmp.gt.lt(+x: U32, +y: U32, h: {U32.cmp(x, y) == GT{} : Cmp}) -> {U32.is_lt(y, x) == True{} : Bool}:
  %Equal.sym(Cmp, U32.cmp(y, x), Cmp.flip(U32.cmp(x, y)), u32.cmp.flip(x, y)) : {Cmp.is_lt(_) == True{} : Bool}
  %Equal.sym(Cmp, U32.cmp(x, y), GT{}, h) : {Cmp.is_lt(Cmp.flip(_)) == True{} : Bool}
  {==}

def or.nz.fin(c: Cmp) -> {Bool.not(Cmp.is_eq(Word.cmp.fin(True{}, False{}, c))) == True{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def inf.abs(s: Bool) -> {Vi.Abs(U32{Fi.Inf(s)}) == 2139095040 : U32}:
  match s:
    case True{}:
      {==}
    case False{}:
      {==}

def zero.abs(s: Bool) -> {Vi.Abs(Ro.Sign(s)) == 0 : U32}:
  match s:
    case True{}:
      {==}
    case False{}:
      {==}

def zero.and.w(n: Nat, w: Word(n)) -> {Word.and(n, Word.zero(n), w) == Word.zero(n) : Word(n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{_, +t}:
      W.con.eq(p, False{}, Word.and(p, Word.zero(p), t), Word.zero(p), zero.and.w(p, t))

def pos.lt.zero(g: Nat, h: {Nat.is_eq(g, 0n) == False{} : Bool}) -> L.Le(1n, g):
  match g:
    case 0n:
      K.ft(L.Le(1n, 0n), h)
    case 1n+p:
      K.le.of_zero(p)

def or.nz.w(n: Nat, x: Word(n), y: Word(n), h: {Bool.not(Cmp.is_eq(Word.cmp(n, x, Word.zero(n)))) == True{} : Bool}) ->
  {Bool.not(Cmp.is_eq(Word.cmp(n, Word.or(n, x, y), Word.zero(n)))) == True{} : Bool}:
  match n x y:
    case 0n WNil{} WNil{}:
      h
    case 1n++p WCon{True{}, +tx} WCon{_, +ty}:
      or.nz.fin(Word.cmp(p, Word.or(p, tx, ty), Word.zero(p)))
    case 1n++p WCon{False{}, +tx} WCon{True{}, +ty}:
      or.nz.fin(Word.cmp(p, Word.or(p, tx, ty), Word.zero(p)))
    case 1n++p WCon{False{}, +tx} WCon{False{}, +ty}:
      %Equal.sym(Cmp, Word.cmp.fin(False{}, False{}, Word.cmp(p, Word.or(p, tx, ty), Word.zero(p))), Word.cmp(p, Word.or(p, tx, ty), Word.zero(p)), Q.fin.same(False{}, Word.cmp(p, Word.or(p, tx, ty), Word.zero(p)))) :
        {Bool.not(Cmp.is_eq(_)) == True{} : Bool}
      or.nz.w(p, tx, ty, (%Q.fin.same(False{}, Word.cmp(p, tx, Word.zero(p))) : {Bool.not(Cmp.is_eq(_)) == True{} : Bool}; h))

def nz.top(+k: Nat, +m: Nat, +h: Dg.Top(k, m), +fm: Nu.Fits(m)) -> {U32.is_ne(Gr.U(m), 0) == True{} : Bool}:
  Equal.cong(Bool, Bool, b => Bool.not(b), U32.is_eq(Gr.U(m), 0), False{}, Rd.not.zero(k, m, h, fm))

def low.sum.fits(+c0: Nat, +n: Nat, +hc0: {c0 == U32.to_nat(65387) : Nat}, +ln: L.Le(n, 300n)) -> Ne.Fits(31n, Nat.add(c0, n)):
  Su.fits.sum(c0, n, 30n, k.fits30(65387, c0, hc0, {==}), N.fits.le(30n, n, 300n, ln, {==}))

def meet.scaled.em(+c0: Nat, +ea: Nat, +k0: Nat, +hc0: {65387 == Gr.U(c0) : U32}) ->
  {U32.add(U32.add(U32.add(Gr.U(1n+ea), 2), 65378), Gr.U(Nat.add(k0, 6n))) == Gr.U(Nat.add(c0, Nat.add(ea, k0))) : U32}:
  %Equal.sym(U32, Gr.U(Nat.add(c0, Nat.add(ea, k0))), U32.add(Gr.U(c0), Gr.U(Nat.add(ea, k0))), Gr.nat(c0, Nat.add(ea, k0))) : {U32.add(U32.add(U32.add(Gr.U(1n+ea), 2), 65378), Gr.U(Nat.add(k0, 6n))) == _ : U32}
  %hc0 : {U32.add(U32.add(U32.add(Gr.U(1n+ea), 2), 65378), Gr.U(Nat.add(k0, 6n))) == U32.add(_, Gr.U(Nat.add(ea, k0))) : U32}
  Gr.eq([ea, k0], [], Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.n{L.P{L.C{1n}, L.V{0n}}}, Gr.G.k{2}}, Gr.G.k{65378}}, Gr.G.n{L.P{L.V{1n}, L.C{6n}}}}, Gr.G.a{Gr.G.k{65387}, Gr.G.n{L.P{L.V{0n}, L.V{1n}}}}, {==})

def some.use(-w: Nat, -n: Nat, -G: Type, r: Dg.Some(w, n), f: @+k: Nat -> @+t: Dg.Top(k, n) -> @+l: L.Le(1n+k, w) -> G) -> G:
  (+k, r1) = r
  (+t, +l) = r1
  f(k)(t)(l)

def some.nz(w: Nat, n: Nat, +fn: Ne.Fits(w, n), h: {Nat.is_eq(n, 0n) == False{} : Bool}) -> Dg.Some(w, n):
  match n:
    case 0n:
      K.ft(Dg.Some(w, 0n), h)
    case 1n+p:
      Dg.some(w, p, fn)

def pure.nz(+a: U32, +sa: Bool, +ea: Nat, +ga: Nat, +ha: Vi.Number<a, sa, ea, ga>, +sb: Bool) ->
  {Add.fin(a, Ro.Sign(sb)) == Mt.Out(28n, Fl.Float.add.class(24n, Cl.Class(Me.Word.of(a)), Cl.Class(Me.Word.of(Ro.Sign(sb))))) : U32}:
  match ha:
    case Vi.Number{+sza, +hca, +fa, +ma, _, +somea, _, +diga, _, _}:
      +d = O.Right(U32.xor(a, Ro.Sign(sb)), 31n)
      some.use(24n, ga, {Add.fin(a, Ro.Sign(sb)) == Mt.Out(28n, Fl.Float.add.class(24n, Cl.Class(Me.Word.of(a)), Cl.Class(Me.Word.of(Ro.Sign(sb))))) : U32}, some.nz(24n, ga, fa, somea), +ka0 => +ta0 => +lka0 =>
        +am = Q.times2(6n, ga)
        +fam = Nu.small(30n, am, {==}, D.fits.times2(6n, 24n, ga, fa))
        +hnz = nz.top(Nat.add(ka0, 6n), am, Dg.top.times2(ka0, 6n, ga, ta0), fam)
        %Equal.sym(Fl.Float.Class<24n>, Cl.Class(Me.Word.of(a)), Mt.Num(23n, sa, ga, Vi.Low(ea)), hca) :
          {Add.fin(a, Ro.Sign(sb)) == Mt.Out(28n, Fl.Float.add.class(24n, _, Cl.Class(Me.Word.of(Ro.Sign(sb))))) : U32}
        %Equal.sym(Fl.Float.Class<24n>, Cl.Class(Me.Word.of(Ro.Sign(sb))), Fl.Float.Class.zero{sb}, By.bool(sb, s => {Cl.Class(Me.Word.of(Ro.Sign(s))) == Fl.Float.Class.zero{s} : Fl.Float.Class<24n>}, {==}, {==})) :
          {Add.fin(a, Ro.Sign(sb)) == Mt.Out(28n, Fl.Float.add.class(24n, Mt.Num(23n, sa, ga, Vi.Low(ea)), _)) : U32}
        %Equal.sym(Word(28n), Sd.Word.resize(24n, 28n, N.from(24n, ga)), N.from(28n, ga), Ne.pad(24n, 28n, ga, fa, {==})) :
          {Add.fin(a, Ro.Sign(sb)) == Mt.Out(28n, Fl.Float.Class.num{Fl.Float.Real{sa, _, Vi.Low(ea)}}) : U32}
        %Equal.sym(U32, Vi.Sig(a), Ro.Sign(sa), (%Equal.sym(U32, a, Vi.X(sa, Cl.Size(ea, ga)), sza) : {Vi.Sig(_) == Ro.Sign(sa) : U32}; Vi.sign(sa, Cl.Size(ea, ga)))) :
          {Add.fin.of(_, d, Vi.DigV(a), Vi.DigE(a), Vi.DigV(Ro.Sign(sb)), Vi.DigE(Ro.Sign(sb))) == Mt.Out(28n, Mt.Num(27n, sa, ga, Vi.Low(ea))) : U32}
        %Equal.sym(U32, Vi.DigV(a), Gr.U(ga), K.p2.fst({Vi.DigV(a) == Gr.U(ga) : U32}, {Vi.DigE(a) == Gr.U(1n+ea) : U32}, diga)) :
          {Add.fin.of(Ro.Sign(sa), d, _, Vi.DigE(a), Vi.DigV(Ro.Sign(sb)), Vi.DigE(Ro.Sign(sb))) == Mt.Out(28n, Mt.Num(27n, sa, ga, Vi.Low(ea))) : U32}
        %Equal.sym(U32, Vi.DigE(a), Gr.U(1n+ea), K.p2.snd({Vi.DigV(a) == Gr.U(ga) : U32}, {Vi.DigE(a) == Gr.U(1n+ea) : U32}, diga)) :
          {Add.fin.of(Ro.Sign(sa), d, Gr.U(ga), _, Vi.DigV(Ro.Sign(sb)), Vi.DigE(Ro.Sign(sb))) == Mt.Out(28n, Mt.Num(27n, sa, ga, Vi.Low(ea))) : U32}
        %Equal.sym(U32, Vi.DigV(Ro.Sign(sb)), 0, By.bool(sb, s2 => {Vi.DigV(Ro.Sign(s2)) == 0 : U32}, {==}, {==})) :
          {Add.fin.of(Ro.Sign(sa), d, Gr.U(ga), Gr.U(1n+ea), _, Vi.DigE(Ro.Sign(sb))) == Mt.Out(28n, Mt.Num(27n, sa, ga, Vi.Low(ea))) : U32}
        Equal.trans(U32, Add.fin.of(Ro.Sign(sa), d, Gr.U(ga), Gr.U(1n+ea), 0, Vi.DigE(Ro.Sign(sb))),
          Ro.Round(Ro.Sign(sa), U32.add(Gr.U(1n+ea), 2), Gr.U(am)), Mt.Out(28n, Mt.Num(27n, sa, ga, Vi.Low(ea))),
          (+am2 = Q.times2(6n, ga); +by = Ro.Lose(O.Left(0, 6n), U32.sub(Gr.U(1n+ea), Vi.DigE(Ro.Sign(sb)))); +eby : {by == 0 : U32} = lose.zero(U32.sub(Gr.U(1n+ea), Vi.DigE(Ro.Sign(sb)))); +eax : {O.Left(Gr.U(ga), 6n) == Gr.U(am2) : U32} = Nu.left(6n, ga); +fm = Me.Pick(d, U32.sub(O.Left(Gr.U(ga), 6n), by), U32.add(O.Left(Gr.U(ga), 6n), by)); +efm : {fm == Gr.U(am2) : U32} = (%Equal.sym(U32, by, 0, eby) : {Me.Pick(d, U32.sub(O.Left(Gr.U(ga), 6n), _), U32.add(O.Left(Gr.U(ga), 6n), _)) == Gr.U(am2) : U32}; %Equal.sym(U32, O.Left(Gr.U(ga), 6n), Gr.U(am2), eax) : {Me.Pick(d, U32.sub(_, 0), U32.add(_, 0)) == Gr.U(am2) : U32}; (%Equal.sym(U32, U32.sub(Gr.U(am2), 0), Gr.U(am2), H.u32.sub.zero(Gr.U(am2))) : {Me.Pick(d, _, U32.add(Gr.U(am2), 0)) == Gr.U(am2) : U32}; %Equal.sym(U32, U32.add(Gr.U(am2), 0), Gr.U(am2), H.u32.add.zero(Gr.U(am2))) : {Me.Pick(d, Gr.U(am2), _) == Gr.U(am2) : U32}; By.bool(U32.is_ne(d, 0), b => {Bool.pick(U32, b, Gr.U(am2), Gr.U(am2)) == Gr.U(am2) : U32}, {==}, {==}))); +fs = Me.Pick(U32.or(fm, Me.Bit(U32.is_eq(d, 0))), Ro.Sign(sa), 0); +efs : {fs == Ro.Sign(sa) : U32} = (%Equal.sym(U32, fm, Gr.U(am2), efm) : {Me.Pick(U32.or(_, Me.Bit(U32.is_eq(d, 0))), Ro.Sign(sa), 0) == Ro.Sign(sa) : U32}; %Equal.sym(Bool, U32.is_ne(U32.or(Gr.U(am2), Me.Bit(U32.is_eq(d, 0))), 0), True{}, {\{U32: +wx => \{U32: +wy => h2 => or.nz.w(32n, wx, wy, h2); \{}}; \{}} : @x2: U32 -> @y2: U32 -> @h2: {U32.is_ne(x2, 0) == True{} : Bool} -> {U32.is_ne(U32.or(x2, y2), 0) == True{} : Bool}}(Gr.U(am2), Me.Bit(U32.is_eq(d, 0)), hnz)) : {Bool.pick(U32, _, Ro.Sign(sa), 0) == Ro.Sign(sa) : U32}; {==}); %Equal.sym(U32, fs, Ro.Sign(sa), efs) : {Ro.Round(_, U32.add(Gr.U(1n+ea), 2), fm) == Ro.Round(Ro.Sign(sa), U32.add(Gr.U(1n+ea), 2), Gr.U(am2)) : U32}; %Equal.sym(U32, fm, Gr.U(am2), efm) : {Ro.Round(Ro.Sign(sa), U32.add(Gr.U(1n+ea), 2), _) == Ro.Round(Ro.Sign(sa), U32.add(Gr.U(1n+ea), 2), Gr.U(am2)) : U32}; {==}),
          (+x = Nat.add(U32.to_nat(65387), Nat.add(ea, ka0)); +fx = low.sum.fits(U32.to_nat(65387), Nat.add(ea, ka0), {==}, L.le([ea, ka0], [L.F{L.V{0n}, L.C{253n}}, L.F{L.P{L.C{1n}, L.V{1n}}, L.C{24n}}], L.P{L.V{0n}, L.V{1n}}, L.C{300n}, (ma, (lka0, {==})))); +fe = U32.add(Gr.U(1n+ea), 2); +j = Nat.add(ka0, 6n); +m = Q.times2(6n, ga); Mt.meet(27n, sa, ga, Vi.Low(ea), ka0, x, m, fe, j, ta0, N.fits.more(24n, 4n, ga, fa), L.le([ka0], [L.F{L.P{L.C{1n}, L.V{0n}}, L.C{24n}}], L.V{0n}, L.C{27n}, (lka0, {==})), fx, (%Equal.sym(U32, 65387, Gr.U(U32.to_nat(65387)), k.eq(65387, U32.to_nat(65387), {==})) : {U32.add(U32.add(Gr.U(ea), _), Gr.U(ka0)) == Gr.U(Nat.add(U32.to_nat(65387), Nat.add(ea, ka0))) : U32}; Gr.eq([ea, U32.to_nat(65387), ka0], [], Gr.G.a{Gr.G.a{Gr.G.n{L.V{0n}}, Gr.G.n{L.V{1n}}}, Gr.G.n{L.V{2n}}}, Gr.G.n{L.P{L.V{1n}, L.P{L.V{0n}, L.V{2n}}}}, {==})), Dg.top.times2(ka0, 6n, ga, ta0), L.le([ka0], [L.F{L.P{L.C{1n}, L.V{0n}}, L.C{24n}}], L.P{L.V{0n}, L.C{6n}}, L.C{31n}, (lka0, {==})), meet.scaled.em(U32.to_nat(65387), ea, ka0, k.eq(65387, U32.to_nat(65387), {==})), (%Equal.sym(Nat, Q.times2(25n, Q.times2(6n, ga)), Q.times2(31n, ga), Equal.sym(Nat, Q.times2(31n, ga), Q.times2(25n, Q.times2(6n, ga)), Dg.times2.add(6n, 25n, ga))) : Dg.Eq(Dg.Lose(ka0, Q.times2(25n, ga)), Dg.Lose(j, _)); Dg.lose.move(ka0, 25n, j, 31n, ga, L.eq([ka0], [], L.P{L.V{0n}, L.C{31n}}, L.P{L.P{L.V{0n}, L.C{6n}}, L.C{25n}}, {==})))))))

# Subcase 1d: Number + Number (|b| <= |a|)
# ----------------------------------------

def qa.fits(+c1: Nat, +e: Nat, +k: Nat, +hc1: {c1 == U32.to_nat(65361) : Nat}, +le: L.Le(e, 253n), +lk: L.Le(k, 23n)) -> Ne.Fits(31n, Nat.add(c1, Nat.add(e, k))):
  Su.fits.sum(c1, Nat.add(e, k), 30n, k.fits30(65361, c1, hc1, {==}), N.fits.le(30n, Nat.add(e, k), 276n, L.le([e, k], [L.F{L.V{0n}, L.C{253n}}, L.F{L.V{1n}, L.C{23n}}], L.P{L.V{0n}, L.V{1n}}, L.C{276n}, (le, (lk, {==}))), {==}))

def qa.eq(+c1: Nat, +e: Nat, +k: Nat, +hc1: {c1 == U32.to_nat(65361) : Nat}, +lk: L.Le(k, 26n)) ->
  {U32.sub(Vi.Low(e), Gr.U(Nat.sub(26n, k))) == Gr.U(Nat.add(c1, Nat.add(e, k))) : U32}:
  %Equal.sym(U32, Gr.U(Nat.add(c1, Nat.add(e, k))), U32.add(Gr.U(c1), Gr.U(Nat.add(e, k))), Gr.nat(c1, Nat.add(e, k))) : {U32.sub(U32.add(Gr.U(e), 65387), Gr.U(Nat.sub(26n, k))) == _ : U32}
  %k.eq(65361, c1, hc1) : {U32.sub(U32.add(Gr.U(e), 65387), Gr.U(Nat.sub(26n, k))) == U32.add(_, Gr.U(Nat.add(e, k))) : U32}
  %Equal.sym(U32, U32.add(Gr.U(e), 65387), U32.add(U32.add(65361, Gr.U(e)), Gr.U(26n)), Gr.eq([e], [], Gr.G.a{Gr.G.n{L.V{0n}}, Gr.G.k{65387}}, Gr.G.a{Gr.G.a{Gr.G.k{65361}, Gr.G.n{L.V{0n}}}, Gr.G.n{L.C{26n}}}, {==})) : {U32.sub(_, Gr.U(Nat.sub(26n, k))) == U32.add(65361, Gr.U(Nat.add(e, k))) : U32}
  %K.le.sub(k, 26n, lk) : {U32.sub(U32.add(U32.add(65361, Gr.U(e)), Gr.U(_)), Gr.U(Nat.sub(26n, k))) == U32.add(65361, Gr.U(Nat.add(e, k))) : U32}
  Gr.eq([e, k, Nat.sub(26n, k)], [], Gr.G.s{Gr.G.a{Gr.G.a{Gr.G.k{65361}, Gr.G.n{L.V{0n}}}, Gr.G.n{L.P{L.V{1n}, L.V{2n}}}}, Gr.G.n{L.V{2n}}}, Gr.G.a{Gr.G.k{65361}, Gr.G.n{L.P{L.V{0n}, L.V{1n}}}}, {==})

def nat.cmp.flip(a: Nat, b: Nat) -> {Nat.cmp(b, a) == Cmp.flip(Nat.cmp(a, b)) : Cmp}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+q:
      nat.cmp.flip(p, q)

def sum.signed.add(+sa: Bool, +sb: Bool, +A: Nat, +B: Nat, +q: U32, h: {Bool.xor(sa, sb) == False{} : Bool}) ->
  {Fl.Float.sum.signed(27n, Bool.xor(sa, sb), sa, sb, N.from(28n, A), N.from(28n, B), q) == Fl.Float.Real{sa, N.from(28n, Nat.add(A, B)), q} : Fl.Float.Real<28n>}:
  %Equal.sym(Bool, Bool.xor(sa, sb), False{}, h) : {Fl.Float.sum.signed(27n, _, sa, sb, N.from(28n, A), N.from(28n, B), q) == Fl.Float.Real{sa, N.from(28n, Nat.add(A, B)), q} : Fl.Float.Real<28n>}
  Equal.cong(Word(28n), Fl.Float.Real<28n>, w => Fl.Float.Real{sa, w, q}, Word.add(28n, N.from(28n, A), N.from(28n, B)), N.from(28n, Nat.add(A, B)), N.add(A, B, 28n))

def sum.signed.sub.gt(+sa: Bool, +sb: Bool, +A: Nat, +B: Nat, +q: U32, h: {Bool.xor(sa, sb) == True{} : Bool}, +fa: Ne.Fits(28n, A), +fb: Ne.Fits(28n, B), +lt: L.Le(1n+B, A)) ->
  {Fl.Float.sum.signed(27n, Bool.xor(sa, sb), sa, sb, N.from(28n, A), N.from(28n, B), q) == Fl.Float.Real{sa, N.from(28n, Nat.sub(A, B)), q} : Fl.Float.Real<28n>}:
  %Equal.sym(Bool, Bool.xor(sa, sb), True{}, h) : {Fl.Float.sum.signed(27n, _, sa, sb, N.from(28n, A), N.from(28n, B), q) == Fl.Float.Real{sa, N.from(28n, Nat.sub(A, B)), q} : Fl.Float.Real<28n>}
  %Equal.sym(Cmp, Word.cmp(28n, N.from(28n, A), N.from(28n, B)), Nat.cmp(A, B), Q.cmp(28n, A, B, fa, fb)) :
    {Fl.Float.sum.diff(27n, _, sa, sb, N.from(28n, A), N.from(28n, B), q) == Fl.Float.Real{sa, N.from(28n, Nat.sub(A, B)), q} : Fl.Float.Real<28n>}
  +hgt = {(%Equal.sym(Cmp, Nat.cmp(A, B), Cmp.flip(Nat.cmp(B, A)), nat.cmp.flip(B, A)) : {_ == GT{} : Cmp};
           %Equal.sym(Cmp, Nat.cmp(B, A), LT{}, Vi.lt.cmp(B, A, lt)) : {Cmp.flip(_) == GT{} : Cmp}; {==}) : {Nat.cmp(A, B) == GT{} : Cmp}}
  %Equal.sym(Cmp, Nat.cmp(A, B), GT{}, hgt) :
    {Fl.Float.sum.diff(27n, _, sa, sb, N.from(28n, A), N.from(28n, B), q) == Fl.Float.Real{sa, N.from(28n, Nat.sub(A, B)), q} : Fl.Float.Real<28n>}
  Equal.cong(Word(28n), Fl.Float.Real<28n>, w => Fl.Float.Real{sa, w, q}, Word.sub(28n, N.from(28n, A), N.from(28n, B)), N.from(28n, Nat.sub(A, B)), N.sub.le(A, B, 28n, L.le([B, A], [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}], L.V{0n}, L.V{1n}, (lt, {==}))))

def sum.signed.sub.eq(+sa: Bool, +sb: Bool, +A: Nat, +q: U32, h: {Bool.xor(sa, sb) == True{} : Bool}) ->
  {Fl.Float.sum.signed(27n, Bool.xor(sa, sb), sa, sb, N.from(28n, A), N.from(28n, A), q) == Fl.Float.Real{False{}, Word.zero(28n), q} : Fl.Float.Real<28n>}:
  %Equal.sym(Bool, Bool.xor(sa, sb), True{}, h) : {Fl.Float.sum.signed(27n, _, sa, sb, N.from(28n, A), N.from(28n, A), q) == Fl.Float.Real{False{}, Word.zero(28n), q} : Fl.Float.Real<28n>}
  %Equal.sym(Cmp, Word.cmp(28n, N.from(28n, A), N.from(28n, A)), EQ{}, W.cmp.same(28n, N.from(28n, A))) :
    {Fl.Float.sum.diff(27n, _, sa, sb, N.from(28n, A), N.from(28n, A), q) == Fl.Float.Real{False{}, Word.zero(28n), q} : Fl.Float.Real<28n>}
  {==}

def Add.fin.step(+fs0: U32, +df: Bool, +ax6: U32, +ae: U32, +by: U32) -> U32:
  +diff = Me.Bit(df)
  +fm = Me.Pick(diff, U32.sub(ax6, by), U32.add(ax6, by))
  +fe = U32.add(ae, 2)
  +fs = Me.Pick(U32.or(fm, Me.Bit(U32.is_eq(diff, 0))), fs0, 0)
  Ro.Round(fs, fe, fm)

def Fin.nat(+sa: Bool, +df: Bool, +ea: Nat, +am: Nat, +bm: Nat) -> U32:
  Add.fin.step(Ro.Sign(sa), df, Gr.U(am), Gr.U(1n+ea), Gr.U(bm))

def fin.nat.add(+sa: Bool, +ea: Nat, +am: Nat, +bm: Nat) ->
  {Fin.nat(sa, False{}, ea, am, bm) == Ro.Round(Ro.Sign(sa), U32.add(Gr.U(1n+ea), 2), Gr.U(Nat.add(am, bm))) : U32}:
  %Equal.sym(U32, U32.add(Gr.U(am), Gr.U(bm)), Gr.U(Nat.add(am, bm)), Equal.sym(U32, Gr.U(Nat.add(am, bm)), U32.add(Gr.U(am), Gr.U(bm)), Gr.nat(am, bm))) :
    {Ro.Round(Me.Pick(U32.or(_, 1), Ro.Sign(sa), 0), U32.add(Gr.U(1n+ea), 2), _) == Ro.Round(Ro.Sign(sa), U32.add(Gr.U(1n+ea), 2), Gr.U(Nat.add(am, bm))) : U32}
  %Equal.sym(Bool, U32.is_ne(U32.or(Gr.U(Nat.add(am, bm)), 1), 0), True{}, {\{U32: \{WCon: \{True: t => or.nz.fin(Word.cmp(31n, Word.or(31n, t, Word.zero(31n)), Word.zero(31n))); \{False: t => or.nz.fin(Word.cmp(31n, Word.or(31n, t, Word.zero(31n)), Word.zero(31n))); \{}}}; \{}}; \{}} : @x2: U32 -> {U32.is_ne(U32.or(x2, 1), 0) == True{} : Bool}}(Gr.U(Nat.add(am, bm)))) :
    {Ro.Round(Bool.pick(U32, _, Ro.Sign(sa), 0), U32.add(Gr.U(1n+ea), 2), Gr.U(Nat.add(am, bm))) == Ro.Round(Ro.Sign(sa), U32.add(Gr.U(1n+ea), 2), Gr.U(Nat.add(am, bm))) : U32}
  {==}

def fin.nat.sub.gt(+sa: Bool, +ea: Nat, +am: Nat, +bm: Nat, +k: Nat, +top: Dg.Top(k, Nat.sub(am, bm)), +fm: Nu.Fits(Nat.sub(am, bm)), +le: L.Le(bm, am)) ->
  {Fin.nat(sa, True{}, ea, am, bm) == Ro.Round(Ro.Sign(sa), U32.add(Gr.U(1n+ea), 2), Gr.U(Nat.sub(am, bm))) : U32}:
  %Equal.sym(U32, U32.sub(Gr.U(am), Gr.U(bm)), Gr.U(Nat.sub(am, bm)), Equal.cong(Word(32n), U32, w => U32{w}, Word.sub(32n, N.from(32n, am), N.from(32n, bm)), N.from(32n, Nat.sub(am, bm)), N.sub.le(am, bm, 32n, le))) :
    {Ro.Round(Me.Pick(U32.or(_, 0), Ro.Sign(sa), 0), U32.add(Gr.U(1n+ea), 2), _) == Ro.Round(Ro.Sign(sa), U32.add(Gr.U(1n+ea), 2), Gr.U(Nat.sub(am, bm))) : U32}
  %Equal.sym(U32, U32.or(Gr.U(Nat.sub(am, bm)), 0), Gr.U(Nat.sub(am, bm)), H.u32.or.zero(Gr.U(Nat.sub(am, bm)))) :
    {Ro.Round(Me.Pick(_, Ro.Sign(sa), 0), U32.add(Gr.U(1n+ea), 2), Gr.U(Nat.sub(am, bm))) == Ro.Round(Ro.Sign(sa), U32.add(Gr.U(1n+ea), 2), Gr.U(Nat.sub(am, bm))) : U32}
  %Equal.sym(Bool, U32.is_ne(Gr.U(Nat.sub(am, bm)), 0), True{}, nz.top(k, Nat.sub(am, bm), top, fm)) :
    {Ro.Round(Bool.pick(U32, _, Ro.Sign(sa), 0), U32.add(Gr.U(1n+ea), 2), Gr.U(Nat.sub(am, bm))) == Ro.Round(Ro.Sign(sa), U32.add(Gr.U(1n+ea), 2), Gr.U(Nat.sub(am, bm))) : U32}
  {==}

def fin.nat.sub.eq(+sa: Bool, +ea: Nat, +am: Nat) -> {Fin.nat(sa, True{}, ea, am, am) == Ro.Sign(False{}) : U32}:
  %Equal.sym(U32, U32.sub(Gr.U(am), Gr.U(am)), 0, Gr.eq([am], [], Gr.G.s{Gr.G.n{L.V{0n}}, Gr.G.n{L.V{0n}}}, Gr.G.k{0}, {==})) :
    {Ro.Round(Me.Pick(U32.or(_, 0), Ro.Sign(sa), 0), U32.add(Gr.U(1n+ea), 2), _) == Ro.Sign(False{}) : U32}
  {==}

def top.some(k: Nat, g: Nat, h: Dg.Top(k, g)) -> {Nat.is_eq(g, 0n) == False{} : Bool}:
  match g:
    case 0n:
      K.zero.succ({Nat.is_eq(0n, 0n) == False{} : Bool}, 0n, (%Dg.halved.zero(k) : Dg.Eq(_, 1n); h))
    case 1n+_:
      {==}

def pos.add.nz(a: Nat, +b: Nat, h: L.Le(1n, a)) -> {Nat.is_eq(Nat.add(a, b), 0n) == False{} : Bool}:
  match a:
    case 0n:
      K.ff({Nat.is_eq(b, 0n) == False{} : Bool}, h)
    case 1n+_:
      {==}

def sub.nz(a: Nat, b: Nat, h: L.Le(1n+b, a)) -> {Nat.is_eq(Nat.sub(a, b), 0n) == False{} : Bool}:
  match a b:
    case 0n +b0:
      K.ff({Nat.is_eq(0n, 0n) == False{} : Bool}, h)
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+q:
      sub.nz(p, q, h)

def le.ne.lt(a: Nat, b: Nat, le: L.Le(b, a), ne: {Nat.is_eq(a, b) == False{} : Bool}) -> L.Le(1n+b, a):
  match a b:
    case 0n 0n:
      K.ft(L.Le(1n, 0n), ne)
    case 0n 1n+q:
      K.ff(L.Le(2n+q, 0n), le)
    case 1n+p 0n:
      K.le.of_zero(p)
    case 1n+p 1n+q:
      le.ne.lt(p, q, le, ne)

# Bridge for scaled exact result: spec has (2^ds * M, Low(ea) - ds), machine has (2^6 * M, Low(ea) - 6)
def meet.scaled(+sa: Bool, +ea: Nat, +M: Nat, +ds: Nat, +k0: Nat, +c0: Nat, +hc0: {c0 == U32.to_nat(65387) : Nat},
  +ma: L.Le(ea, 253n), +t0: Dg.Top(k0, M), +ls: L.Le(Nat.add(k0, ds), 27n), +lm: L.Le(Nat.add(k0, 6n), 31n)) ->
  {Ro.Round(Ro.Sign(sa), U32.add(Gr.U(1n+ea), 2), Gr.U(Q.times2(6n, M))) == Mt.Out(28n, Mt.Num(27n, sa, Q.times2(ds, M), U32.sub(Vi.Low(ea), Gr.U(ds)))) : U32}:
  +ks = Nat.add(k0, ds)
  +km = Nat.add(k0, 6n)
  +ts = Dg.top.times2(k0, ds, M, t0)
  +tm = Dg.top.times2(k0, 6n, M, t0)
  +fs = {(%K.le.sub(1n+ks, 28n, ls) : Ne.Fits(_, Q.times2(ds, M)); N.fits.more(1n+ks, Nat.sub(28n, 1n+ks), Q.times2(ds, M), Dg.fits.of(ks, Q.times2(ds, M), ts))) : Ne.Fits(28n, Q.times2(ds, M))}
  +x = Nat.add(c0, Nat.add(ea, k0))
  +fx = low.sum.fits(c0, Nat.add(ea, k0), hc0, L.le([ea, k0], [L.F{L.V{0n}, L.C{253n}}, L.F{L.P{L.V{1n}, L.C{6n}}, L.C{31n}}], L.P{L.V{0n}, L.V{1n}}, L.C{300n}, (ma, (lm, {==}))))
  +fe = U32.add(Gr.U(1n+ea), 2)
  +es = {(%Equal.sym(U32, 65387, Gr.U(c0), k.eq(65387, c0, hc0)) : {U32.add(U32.sub(U32.add(Gr.U(ea), _), Gr.U(ds)), Gr.U(ks)) == Gr.U(x) : U32};
          Gr.eq([ea, c0, ds, k0], [], Gr.G.a{Gr.G.s{Gr.G.a{Gr.G.n{L.V{0n}}, Gr.G.n{L.V{1n}}}, Gr.G.n{L.V{2n}}}, Gr.G.n{L.P{L.V{3n}, L.V{2n}}}}, Gr.G.n{L.P{L.V{1n}, L.P{L.V{0n}, L.V{3n}}}}, {==})) : {U32.add(U32.sub(Vi.Low(ea), Gr.U(ds)), Gr.U(ks)) == Gr.U(x) : U32}}
  +em = meet.scaled.em(c0, ea, k0, k.eq(65387, c0, hc0))
  +edig = {(%Equal.sym(Nat, Q.times2(25n, Q.times2(ds, M)), Q.times2(Nat.add(ds, 25n), M), Equal.sym(Nat, Q.times2(Nat.add(ds, 25n), M), Q.times2(25n, Q.times2(ds, M)), Dg.times2.add(ds, 25n, M))) :
            Dg.Eq(Dg.Lose(ks, _), Dg.Lose(km, Q.times2(25n, Q.times2(6n, M))));
            %Equal.sym(Nat, Q.times2(25n, Q.times2(6n, M)), Q.times2(31n, M), Equal.sym(Nat, Q.times2(31n, M), Q.times2(25n, Q.times2(6n, M)), Dg.times2.add(6n, 25n, M))) :
            Dg.Eq(Dg.Lose(ks, Q.times2(Nat.add(ds, 25n), M)), Dg.Lose(km, _));
            Dg.lose.move(ks, Nat.add(ds, 25n), km, 31n, M, L.eq([k0, ds], [], L.P{L.P{L.V{0n}, L.V{1n}}, L.C{31n}}, L.P{L.P{L.V{0n}, L.C{6n}}, L.P{L.V{1n}, L.C{25n}}}, {==}))) : Dg.Eq(Mt.Digits(ks, Q.times2(ds, M)), Mt.Digits(km, Q.times2(6n, M)))}
  Mt.meet(27n, sa, Q.times2(ds, M), U32.sub(Vi.Low(ea), Gr.U(ds)), ks, x, Q.times2(6n, M), fe, km, ts, fs, ls, fx, es, tm, lm, em, edig)

def meet.lost3.of(+sa: Bool, +ea: Nat, +Rm: Nat, +Rs: Nat, +ks: Nat, +c0: Nat, +r: Nat, +ks1: Nat, +kbase: Nat,
  +hc0: {c0 == U32.to_nat(65387) : Nat}, +ma: L.Le(ea, 253n), +ts: Dg.Top(ks, Rs), +l27: L.Le(ks, 27n),
  +eRs: Dg.Eq(Dg.Lose(3n, Rm), Rs), +er: Dg.Eq(Nat.add(25n, r), ks), +ek1: Dg.Eq(1n+ks1, ks), +ekb: Dg.Eq(Nat.add(3n, kbase), ks),
  +ec0: {65387 == Gr.U(c0) : U32}) ->
  {Ro.Round(Ro.Sign(sa), U32.add(Gr.U(1n+ea), 2), Gr.U(Rm)) == Mt.Out(28n, Mt.Num(27n, sa, Rs, U32.sub(Vi.Low(ea), 3))) : U32}:
  Mt.meet(27n, sa, Rs, U32.sub(Vi.Low(ea), 3), ks, Nat.add(c0, Nat.add(ea, kbase)), Rm, U32.add(Gr.U(1n+ea), 2), Nat.add(ks, 3n),
    ts,
    (%K.le.sub(1n+ks, 28n, l27) : Ne.Fits(_, Rs); N.fits.more(1n+ks, Nat.sub(28n, 1n+ks), Rs, Dg.fits.of(ks, Rs, ts))),
    l27,
    low.sum.fits(c0, Nat.add(ea, kbase), hc0, L.le([ea, kbase], [L.F{L.V{0n}, L.C{253n}}, L.F{L.V{1n}, L.C{27n}}], L.P{L.V{0n}, L.V{1n}}, L.C{300n}, (ma, (K.le.trans(kbase, ks, 27n, (%ekb : L.Le(kbase, _); %K.add.comm(kbase, 3n) : L.Le(kbase, _); K.le.add(kbase, 3n)), l27), {==})))),
    (%ekb : {U32.add(U32.sub(Vi.Low(ea), 3), Gr.U(_)) == Gr.U(Nat.add(c0, Nat.add(ea, kbase))) : U32}; %Equal.sym(U32, Gr.U(Nat.add(c0, Nat.add(ea, kbase))), U32.add(Gr.U(c0), Gr.U(Nat.add(ea, kbase))), Gr.nat(c0, Nat.add(ea, kbase))) : {U32.add(U32.sub(Vi.Low(ea), 3), Gr.U(Nat.add(3n, kbase))) == _ : U32}; %ec0 : {U32.add(U32.sub(Vi.Low(ea), 3), Gr.U(Nat.add(3n, kbase))) == U32.add(_, Gr.U(Nat.add(ea, kbase))) : U32}; Gr.eq([ea, kbase], [], Gr.G.a{Gr.G.s{Gr.G.a{Gr.G.n{L.V{0n}}, Gr.G.k{65387}}, Gr.G.k{3}}, Gr.G.n{L.P{L.C{3n}, L.V{1n}}}}, Gr.G.a{Gr.G.k{65387}, Gr.G.n{L.P{L.V{0n}, L.V{1n}}}}, {==})),
    (%Equal.cong(Nat, Nat, n => Nat.add(n, 3n), 1n+ks1, ks, ek1) : Dg.Eq(Q.halved(_, Rm), 1n); %Dg.halved.lose(ks1, 3n, Rm) : Dg.Eq(_, 1n); %Equal.sym(Nat, 1n+ks1, ks, ek1) : Dg.Eq(Q.halved(_, Dg.Lose(3n, Rm)), 1n); %Equal.sym(Nat, Dg.Lose(3n, Rm), Rs, eRs) : Dg.Eq(Q.halved(ks, _), 1n); ts),
    K.le.trans(Nat.add(ks, 3n), 30n, 31n, (%K.add.comm(3n, ks) : L.Le(_, 30n); K.le.mono(3n, ks, 27n, l27)), {==}),
    (%ekb : {U32.add(U32.add(U32.add(Gr.U(1n+ea), 2), 65378), Gr.U(Nat.add(_, 3n))) == Gr.U(Nat.add(c0, Nat.add(ea, kbase))) : U32}; %K.add.comm(kbase, 3n) : {U32.add(U32.add(U32.add(Gr.U(1n+ea), 2), 65378), Gr.U(Nat.add(_, 3n))) == Gr.U(Nat.add(c0, Nat.add(ea, kbase))) : U32}; %Equal.sym(Nat, Nat.add(Nat.add(kbase, 3n), 3n), Nat.add(kbase, 6n), K.add.assoc(kbase, 3n, 3n)) : {U32.add(U32.add(U32.add(Gr.U(1n+ea), 2), 65378), Gr.U(_)) == Gr.U(Nat.add(c0, Nat.add(ea, kbase))) : U32}; meet.scaled.em(c0, ea, kbase, ec0)),
    (%er : Dg.Eq(Dg.Lose(_, Q.times2(25n, Rs)), Dg.Lose(Nat.add(ks, 3n), Q.times2(25n, Rm))); %Equal.sym(Nat, Dg.Lose(Nat.add(25n, r), Q.times2(25n, Rs)), Dg.Lose(r, Rs), Dg.lose.scale(r, 25n, Rs)) : Dg.Eq(_, Dg.Lose(Nat.add(ks, 3n), Q.times2(25n, Rm))); %eRs : Dg.Eq(Dg.Lose(r, _), Dg.Lose(Nat.add(ks, 3n), Q.times2(25n, Rm))); %Dg.lose.add(3n, r, Rm) : Dg.Eq(_, Dg.Lose(Nat.add(ks, 3n), Q.times2(25n, Rm))); %er : Dg.Eq(Dg.Lose(Nat.add(3n, r), Rm), Dg.Lose(Nat.add(_, 3n), Q.times2(25n, Rm))); %Equal.sym(Nat, Nat.add(Nat.add(25n, r), 3n), Nat.add(25n, Nat.add(r, 3n)), K.add.assoc(25n, r, 3n)) : Dg.Eq(Dg.Lose(Nat.add(3n, r), Rm), Dg.Lose(_, Q.times2(25n, Rm))); %K.add.comm(3n, r) : Dg.Eq(Dg.Lose(Nat.add(3n, r), Rm), Dg.Lose(Nat.add(25n, _), Q.times2(25n, Rm))); Equal.sym(Nat, Dg.Lose(Nat.add(25n, Nat.add(3n, r)), Q.times2(25n, Rm)), Dg.Lose(Nat.add(3n, r), Rm), Dg.lose.scale(Nat.add(3n, r), 25n, Rm))))

def meet.lost3(+sa: Bool, +ea: Nat, +Rm: Nat, +ks: Nat, +c0: Nat, +hc0: {c0 == U32.to_nat(65387) : Nat},
  +ma: L.Le(ea, 253n), +ts: Dg.Top(ks, Dg.Lose(3n, Rm)), +l25: L.Le(25n, ks), +l27: L.Le(ks, 27n)) ->
  {Ro.Round(Ro.Sign(sa), U32.add(Gr.U(1n+ea), 2), Gr.U(Rm)) == Mt.Out(28n, Mt.Num(27n, sa, Dg.Lose(3n, Rm), U32.sub(Vi.Low(ea), 3))) : U32}:
  meet.lost3.of(sa, ea, Rm, Dg.Lose(3n, Rm), ks, c0, Nat.sub(ks, 25n), Nat.sub(ks, 1n), Nat.sub(ks, 3n),
    hc0, ma, ts, l27, {==},
    K.le.sub(25n, ks, l25),
    K.le.sub(1n, ks, K.le.trans(1n, 25n, ks, {==}, l25)),
    K.le.sub(3n, ks, K.le.trans(3n, 25n, ks, {==}, l25)),
    k.eq(65387, c0, hc0))

def pure.nn.zero(+sa: Bool, +ga: Nat, +ka: Nat, +sb: Bool, +gb: Nat, +kb: Nat,
  +fa: Ne.Fits(24n, ga), +fb: Ne.Fits(24n, gb), +ta: Dg.Top(ka, ga), +tb: Dg.Top(kb, gb), +lka: L.Le(ka, 23n), +lkb: L.Le(kb, 23n), +lgb: L.Le(gb, ga)) ->
  {Fin.nat(sa, Bool.xor(sa, sb), 0n, Q.times2(6n, ga), Dg.Lose(Ro.Least(0n, 31n), Q.times2(6n, gb))) ==
    Mt.Out(28n, Fl.Float.Class.num{Fl.Float.sum.signed(27n, Bool.xor(sa, sb), sa, sb,
      N.from(28n, Q.times2(Nat.sub(26n, ka), ga)),
      N.from(28n, Dg.Lose(Ro.Least(Nat.sub(ka, kb), 28n), Q.times2(Nat.sub(26n, kb), gb))),
      U32.sub(Vi.Low(0n), Gr.U(Nat.sub(26n, ka))))}) : U32}:
  +da = Nat.sub(26n, ka)
  +db = Nat.sub(26n, kb)
  +eda = K.le.sub(ka, 26n, L.le([ka], [L.F{L.V{0n}, L.C{23n}}], L.V{0n}, L.C{26n}, (lka, {==})))
  +edb = K.le.sub(kb, 26n, L.le([kb], [L.F{L.V{0n}, L.C{23n}}], L.V{0n}, L.C{26n}, (lkb, {==})))
  +lkba = top.mono.k(ka, ga, kb, gb, ta, tb, lgb)
  +del = Nat.sub(ka, kb)
  +edel = K.le.sub(kb, ka, lkba)
  +hlt28 = K.le.lt(del, 28n, L.le([del, kb, ka], [L.F{L.P{L.V{1n}, L.V{0n}}, L.V{2n}}, L.F{L.V{2n}, L.C{23n}}], L.P{L.C{1n}, L.V{0n}}, L.C{28n}, (L.eq.le(L.Ev(L.P{L.V{1n}, L.V{0n}}, [del, kb, ka]), L.Ev(L.V{2n}, [del, kb, ka]), edel), (lka, {==}))))
  +eBs = {(%Equal.sym(Bool, Nat.is_lt(del, 28n), True{}, hlt28) : Dg.Eq(Dg.Lose(Bool.pick(Nat, _, del, 28n), Q.times2(db, gb)), Q.times2(da, gb));
           Dg.lose.move(del, db, 0n, da, gb, L.eq([del, da, db, kb, ka], [L.F{L.P{L.V{3n}, L.V{0n}}, L.V{4n}}, L.F{L.P{L.V{4n}, L.V{1n}}, L.C{26n}}, L.F{L.C{26n}, L.P{L.V{3n}, L.V{2n}}}], L.P{L.V{0n}, L.V{1n}}, L.P{L.C{0n}, L.V{2n}}, (edel, (eda, (L.flip(L.P{L.V{3n}, L.V{2n}}, L.C{26n}, [del, da, db, kb, ka], edb), {==})))))) :
          Dg.Eq(Dg.Lose(Ro.Least(del, 28n), Q.times2(db, gb)), Q.times2(da, gb))}
  %Equal.sym(Nat, Dg.Lose(Ro.Least(del, 28n), Q.times2(db, gb)), Q.times2(da, gb), eBs) :
    {Fin.nat(sa, Bool.xor(sa, sb), 0n, Q.times2(6n, ga), Q.times2(6n, gb)) ==
     Mt.Out(28n, Fl.Float.Class.num{Fl.Float.sum.signed(27n, Bool.xor(sa, sb), sa, sb, N.from(28n, Q.times2(da, ga)), N.from(28n, _), U32.sub(Vi.Low(0n), Gr.U(da)))}) : U32}
  By.bool.of(Bool.xor(sa, sb), df => {Fin.nat(sa, df, 0n, Q.times2(6n, ga), Q.times2(6n, gb)) == Mt.Out(28n, Fl.Float.Class.num{Fl.Float.sum.signed(27n, Bool.xor(sa, sb), sa, sb, N.from(28n, Q.times2(da, ga)), N.from(28n, Q.times2(da, gb)), U32.sub(Vi.Low(0n), Gr.U(da)))}) : U32}, +hdf => By.bool.of(Nat.is_eq(ga, gb), eq => {Fin.nat(sa, True{}, 0n, Q.times2(6n, ga), Q.times2(6n, gb)) == Mt.Out(28n, Fl.Float.Class.num{Fl.Float.sum.signed(27n, Bool.xor(sa, sb), sa, sb, N.from(28n, Q.times2(da, ga)), N.from(28n, Q.times2(da, gb)), U32.sub(Vi.Low(0n), Gr.U(da)))}) : U32}, +heq => (+eab = K.eq.nat(ga, gb, heq); %eab : {Fin.nat(sa, True{}, 0n, Q.times2(6n, ga), Q.times2(6n, _)) == Mt.Out(28n, Fl.Float.Class.num{Fl.Float.sum.signed(27n, Bool.xor(sa, sb), sa, sb, N.from(28n, Q.times2(da, ga)), N.from(28n, Q.times2(da, _)), U32.sub(Vi.Low(0n), Gr.U(da)))}) : U32}; %Equal.sym(Fl.Float.Real<28n>, Fl.Float.sum.signed(27n, Bool.xor(sa, sb), sa, sb, N.from(28n, Q.times2(da, ga)), N.from(28n, Q.times2(da, ga)), U32.sub(Vi.Low(0n), Gr.U(da))), Fl.Float.Real{False{}, Word.zero(28n), U32.sub(Vi.Low(0n), Gr.U(da))}, sum.signed.sub.eq(sa, sb, Q.times2(da, ga), U32.sub(Vi.Low(0n), Gr.U(da)), hdf)) : {Fin.nat(sa, True{}, 0n, Q.times2(6n, ga), Q.times2(6n, ga)) == Mt.Out(28n, Fl.Float.Class.num{_}) : U32}; %Equal.sym(U32, Mt.Out(28n, Mt.Num(27n, False{}, 0n, U32.sub(Vi.Low(0n), Gr.U(da)))), Ro.Sign(False{}), Mt.out.none(27n, False{}, U32.sub(Vi.Low(0n), Gr.U(da)))) : {Fin.nat(sa, True{}, 0n, Q.times2(6n, ga), Q.times2(6n, ga)) == _ : U32}; fin.nat.sub.eq(sa, 0n, Q.times2(6n, ga))), +heq => (+lt = le.ne.lt(ga, gb, lgb, heq); +M = Nat.sub(ga, gb); +fM2 = N.fits.le(1n+ka, M, ga, L.le([M, ga, gb], [L.F{L.P{L.V{2n}, L.V{0n}}, L.V{1n}}], L.V{0n}, L.V{1n}, (L.eq.le(L.Ev(L.P{L.V{2n}, L.V{0n}}, [M, ga, gb]), L.Ev(L.V{1n}, [M, ga, gb]), K.le.sub(gb, ga, lgb)), {==})), Dg.fits.of(ka, ga, ta)); +sm2 = some.nz(1n+ka, M, fM2, sub.nz(ga, gb, lt)); +fAs = N.fits.more(27n, 1n, Q.times2(da, ga), Dg.fits.of(26n, Q.times2(da, ga), (%eda : Dg.Top(_, Q.times2(da, ga)); Dg.top.times2(ka, da, ga, ta)))); +fBs = N.fits.le(28n, Q.times2(da, gb), Q.times2(da, ga), D.times2.le(da, gb, ga, lgb), fAs); +ltD = times2.lt(da, gb, ga, lt); +hsub = sum.signed.sub.gt(sa, sb, Q.times2(da, ga), Q.times2(da, gb), U32.sub(Vi.Low(0n), Gr.U(da)), hdf, fAs, fBs, ltD); %Equal.sym(Fl.Float.Real<28n>, Fl.Float.sum.signed(27n, Bool.xor(sa, sb), sa, sb, N.from(28n, Q.times2(da, ga)), N.from(28n, Q.times2(da, gb)), U32.sub(Vi.Low(0n), Gr.U(da))), Fl.Float.Real{sa, N.from(28n, Nat.sub(Q.times2(da, ga), Q.times2(da, gb))), U32.sub(Vi.Low(0n), Gr.U(da))}, hsub) : {Fin.nat(sa, True{}, 0n, Q.times2(6n, ga), Q.times2(6n, gb)) == Mt.Out(28n, Fl.Float.Class.num{_}) : U32}; some.use(1n+ka, M, {Fin.nat(sa, True{}, 0n, Q.times2(6n, ga), Q.times2(6n, gb)) == Mt.Out(28n, Mt.Num(27n, sa, Nat.sub(Q.times2(da, ga), Q.times2(da, gb)), U32.sub(Vi.Low(0n), Gr.U(da)))) : U32}, sm2, +k02 => +t02 => +lk02 => (+tm = {(%Equal.sym(Nat, Nat.sub(Q.times2(6n, ga), Q.times2(6n, gb)), Q.times2(6n, M), times2.sub(6n, ga, gb)) : Dg.Top(Nat.add(k02, 6n), _); Dg.top.times2(k02, 6n, M, t02)) : Dg.Top(Nat.add(k02, 6n), Nat.sub(Q.times2(6n, ga), Q.times2(6n, gb)))}; +fm = Nu.small(30n, Nat.sub(Q.times2(6n, ga), Q.times2(6n, gb)), {==}, N.fits.le(30n, Nat.sub(Q.times2(6n, ga), Q.times2(6n, gb)), Q.times2(6n, ga), L.le([Nat.sub(Q.times2(6n, ga), Q.times2(6n, gb)), Q.times2(6n, ga), Q.times2(6n, gb)], [L.F{L.P{L.V{2n}, L.V{0n}}, L.V{1n}}], L.V{0n}, L.V{1n}, (L.eq.le(L.Ev(L.P{L.V{2n}, L.V{0n}}, [Nat.sub(Q.times2(6n, ga), Q.times2(6n, gb)), Q.times2(6n, ga), Q.times2(6n, gb)]), L.Ev(L.V{1n}, [Nat.sub(Q.times2(6n, ga), Q.times2(6n, gb)), Q.times2(6n, ga), Q.times2(6n, gb)]), K.le.sub(Q.times2(6n, gb), Q.times2(6n, ga), D.times2.le(6n, gb, ga, lgb))), {==})), D.fits.times2(6n, 24n, ga, fa))); %Equal.sym(U32, Fin.nat(sa, True{}, 0n, Q.times2(6n, ga), Q.times2(6n, gb)), Ro.Round(Ro.Sign(sa), U32.add(Gr.U(1n), 2), Gr.U(Nat.sub(Q.times2(6n, ga), Q.times2(6n, gb)))), fin.nat.sub.gt(sa, 0n, Q.times2(6n, ga), Q.times2(6n, gb), Nat.add(k02, 6n), tm, fm, D.times2.le(6n, gb, ga, lgb))) : {_ == Mt.Out(28n, Mt.Num(27n, sa, Nat.sub(Q.times2(da, ga), Q.times2(da, gb)), U32.sub(Vi.Low(0n), Gr.U(da)))) : U32}; %Equal.sym(Nat, Nat.sub(Q.times2(6n, ga), Q.times2(6n, gb)), Q.times2(6n, M), times2.sub(6n, ga, gb)) : {Ro.Round(Ro.Sign(sa), U32.add(Gr.U(1n), 2), Gr.U(_)) == Mt.Out(28n, Mt.Num(27n, sa, Nat.sub(Q.times2(da, ga), Q.times2(da, gb)), U32.sub(Vi.Low(0n), Gr.U(da)))) : U32}; %Equal.sym(Nat, Nat.sub(Q.times2(da, ga), Q.times2(da, gb)), Q.times2(da, M), times2.sub(da, ga, gb)) : {Ro.Round(Ro.Sign(sa), U32.add(Gr.U(1n), 2), Gr.U(Q.times2(6n, M))) == Mt.Out(28n, Mt.Num(27n, sa, _, U32.sub(Vi.Low(0n), Gr.U(da)))) : U32}; meet.scaled(sa, 0n, M, da, k02, U32.to_nat(65387), {==}, {==}, t02, L.le([k02, da, ka], [L.F{L.P{L.C{1n}, L.V{0n}}, L.P{L.C{1n}, L.V{2n}}}, L.F{L.P{L.V{2n}, L.V{1n}}, L.C{26n}}], L.P{L.V{0n}, L.V{1n}}, L.C{27n}, (lk02, (L.eq.le(L.Ev(L.P{L.V{2n}, L.V{1n}}, [k02, da, ka]), L.Ev(L.C{26n}, [k02, da, ka]), eda), {==}))), L.le([k02, ka], [L.F{L.P{L.C{1n}, L.V{0n}}, L.P{L.C{1n}, L.V{1n}}}, L.F{L.V{1n}, L.C{23n}}], L.P{L.V{0n}, L.C{6n}}, L.C{31n}, (lk02, (lka, {==})))))))), +hdf => (+M = Nat.add(ga, gb); +hadd = sum.signed.add(sa, sb, Q.times2(da, ga), Q.times2(da, gb), U32.sub(Vi.Low(0n), Gr.U(da)), hdf); %Equal.sym(Fl.Float.Real<28n>, Fl.Float.sum.signed(27n, Bool.xor(sa, sb), sa, sb, N.from(28n, Q.times2(da, ga)), N.from(28n, Q.times2(da, gb)), U32.sub(Vi.Low(0n), Gr.U(da))), Fl.Float.Real{sa, N.from(28n, Nat.add(Q.times2(da, ga), Q.times2(da, gb))), U32.sub(Vi.Low(0n), Gr.U(da))}, hadd) : {Fin.nat(sa, False{}, 0n, Q.times2(6n, ga), Q.times2(6n, gb)) == Mt.Out(28n, Fl.Float.Class.num{_}) : U32}; %Equal.sym(U32, Fin.nat(sa, False{}, 0n, Q.times2(6n, ga), Q.times2(6n, gb)), Ro.Round(Ro.Sign(sa), U32.add(Gr.U(1n), 2), Gr.U(Nat.add(Q.times2(6n, ga), Q.times2(6n, gb)))), fin.nat.add(sa, 0n, Q.times2(6n, ga), Q.times2(6n, gb))) : {_ == Mt.Out(28n, Mt.Num(27n, sa, Nat.add(Q.times2(da, ga), Q.times2(da, gb)), U32.sub(Vi.Low(0n), Gr.U(da)))) : U32}; %Cl.times2.sum(6n, ga, gb) : {Ro.Round(Ro.Sign(sa), U32.add(Gr.U(1n), 2), Gr.U(_)) == Mt.Out(28n, Mt.Num(27n, sa, Nat.add(Q.times2(da, ga), Q.times2(da, gb)), U32.sub(Vi.Low(0n), Gr.U(da)))) : U32}; %Cl.times2.sum(da, ga, gb) : {Ro.Round(Ro.Sign(sa), U32.add(Gr.U(1n), 2), Gr.U(Q.times2(6n, M))) == Mt.Out(28n, Mt.Num(27n, sa, _, U32.sub(Vi.Low(0n), Gr.U(da)))) : U32}; +fM = Su.fits.sum(ga, gb, 1n+ka, Dg.fits.of(ka, ga, ta), N.fits.le(1n+ka, gb, ga, lgb, Dg.fits.of(ka, ga, ta))); +nzM = pos.add.nz(ga, gb, pos.lt.zero(ga, top.some(ka, ga, ta))); +sm = some.nz(2n+ka, M, fM, nzM); some.use(2n+ka, M, {Ro.Round(Ro.Sign(sa), U32.add(Gr.U(1n), 2), Gr.U(Q.times2(6n, M))) == Mt.Out(28n, Mt.Num(27n, sa, Q.times2(da, M), U32.sub(Vi.Low(0n), Gr.U(da)))) : U32}, sm, +k0 => +t0 => +lk0 => meet.scaled(sa, 0n, M, da, k0, U32.to_nat(65387), {==}, {==}, t0, L.le([k0, da, ka], [L.F{L.P{L.C{1n}, L.V{0n}}, L.P{L.C{2n}, L.V{2n}}}, L.F{L.P{L.V{2n}, L.V{1n}}, L.C{26n}}], L.P{L.V{0n}, L.V{1n}}, L.C{27n}, (lk0, (L.eq.le(L.Ev(L.P{L.V{2n}, L.V{1n}}, [k0, da, ka]), L.Ev(L.C{26n}, [k0, da, ka]), eda), {==}))), L.le([k0, ka], [L.F{L.P{L.C{1n}, L.V{0n}}, L.P{L.C{2n}, L.V{1n}}}, L.F{L.V{1n}, L.C{23n}}], L.P{L.V{0n}, L.C{6n}}, L.C{31n}, (lk0, (lka, {==})))))))

def meet.times3(+sa: Bool, +ea: Nat, +M: Nat, +k0: Nat, +ma: L.Le(ea, 253n), +t0: Dg.Top(k0, M), +lk0: L.Le(k0, 27n)) ->
  {Ro.Round(Ro.Sign(sa), U32.add(Gr.U(1n+ea), 2), Gr.U(Q.times2(3n, M))) == Mt.Out(28n, Mt.Num(27n, sa, M, U32.sub(Vi.Low(ea), 3))) : U32}:
  +fM = {(%K.le.sub(1n+k0, 28n, lk0) : Ne.Fits(_, M); N.fits.more(1n+k0, Nat.sub(28n, 1n+k0), M, Dg.fits.of(k0, M, t0))) : Ne.Fits(28n, M)}
  +tm = Dg.top.times2(k0, 3n, M, t0)
  +km = Nat.add(k0, 3n)
  +x = Nat.add(U32.to_nat(65384), Nat.add(ea, k0))
  +fx = Su.fits.sum(U32.to_nat(65384), Nat.add(ea, k0), 30n, k.fits30(65384, U32.to_nat(65384), {==}, {==}), N.fits.le(30n, Nat.add(ea, k0), 280n, L.le([ea, k0], [L.F{L.V{0n}, L.C{253n}}, L.F{L.V{1n}, L.C{27n}}], L.P{L.V{0n}, L.V{1n}}, L.C{280n}, (ma, (lk0, {==}))), {==}))
  +fe = U32.add(Gr.U(1n+ea), 2)
  +ec2 = k.eq(65384, U32.to_nat(65384), {==})
  +es = {(%Equal.sym(U32, Gr.U(x), U32.add(Gr.U(U32.to_nat(65384)), Gr.U(Nat.add(ea, k0))), Gr.nat(U32.to_nat(65384), Nat.add(ea, k0))) : {U32.add(U32.sub(Vi.Low(ea), 3), Gr.U(k0)) == _ : U32}; %ec2 : {U32.add(U32.sub(Vi.Low(ea), 3), Gr.U(k0)) == U32.add(_, Gr.U(Nat.add(ea, k0))) : U32}; Gr.eq([ea, k0], [], Gr.G.a{Gr.G.s{Gr.G.a{Gr.G.n{L.V{0n}}, Gr.G.k{65387}}, Gr.G.k{3}}, Gr.G.n{L.V{1n}}}, Gr.G.a{Gr.G.k{65384}, Gr.G.n{L.P{L.V{0n}, L.V{1n}}}}, {==})) : {U32.add(U32.sub(Vi.Low(ea), 3), Gr.U(k0)) == Gr.U(x) : U32}}
  +em = {(%Equal.sym(U32, Gr.U(x), U32.add(Gr.U(U32.to_nat(65384)), Gr.U(Nat.add(ea, k0))), Gr.nat(U32.to_nat(65384), Nat.add(ea, k0))) : {U32.add(U32.add(fe, 65378), Gr.U(km)) == _ : U32}; %ec2 : {U32.add(U32.add(fe, 65378), Gr.U(km)) == U32.add(_, Gr.U(Nat.add(ea, k0))) : U32}; Gr.eq([ea, k0], [], Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.n{L.P{L.C{1n}, L.V{0n}}}, Gr.G.k{2}}, Gr.G.k{65378}}, Gr.G.n{L.P{L.V{1n}, L.C{3n}}}}, Gr.G.a{Gr.G.k{65384}, Gr.G.n{L.P{L.V{0n}, L.V{1n}}}}, {==})) : {U32.add(U32.add(fe, 65378), Gr.U(km)) == Gr.U(x) : U32}}
  +edig = {(%Equal.sym(Nat, Q.times2(25n, Q.times2(3n, M)), Q.times2(28n, M), Equal.sym(Nat, Q.times2(28n, M), Q.times2(25n, Q.times2(3n, M)), Dg.times2.add(3n, 25n, M))) : Dg.Eq(Dg.Lose(k0, Q.times2(25n, M)), Dg.Lose(km, _)); Dg.lose.move(k0, 25n, km, 28n, M, L.eq([k0], [], L.P{L.V{0n}, L.C{28n}}, L.P{L.P{L.V{0n}, L.C{3n}}, L.C{25n}}, {==}))) : Dg.Eq(Mt.Digits(k0, M), Mt.Digits(km, Q.times2(3n, M)))}
  Mt.meet(27n, sa, M, U32.sub(Vi.Low(ea), 3), k0, x, Q.times2(3n, M), fe, km, t0, fM, lk0, fx, es, tm, L.le([k0], [L.F{L.V{0n}, L.C{27n}}], L.P{L.V{0n}, L.C{3n}}, L.C{31n}, (lk0, {==})), em, edig)

def pure.nn.near.of(df: Bool, +sa: Bool, +ea: Nat, +sb: Bool, +As: Nat, +Bs: Nat, +ma: L.Le(ea, 253n),
  +tAs: Dg.Top(26n, As), +lBA: L.Le(Bs, As), +hdf: {Bool.xor(sa, sb) == df : Bool}) ->
  {Fin.nat(sa, df, ea, Q.times2(3n, As), Q.times2(3n, Bs)) ==
    Mt.Out(28n, Fl.Float.Class.num{Fl.Float.sum.signed(27n, Bool.xor(sa, sb), sa, sb, N.from(28n, As), N.from(28n, Bs), U32.sub(Vi.Low(ea), 3))}) : U32}:
  match df:
    case False{}:
      +fAs27 = Dg.fits.of(26n, As, tAs)
      +fBs27 = N.fits.le(27n, Bs, As, lBA, fAs27)
      +M = Nat.add(As, Bs)
      +hadd = sum.signed.add(sa, sb, As, Bs, U32.sub(Vi.Low(ea), 3), hdf)
      %Equal.sym(Fl.Float.Real<28n>, Fl.Float.sum.signed(27n, Bool.xor(sa, sb), sa, sb, N.from(28n, As), N.from(28n, Bs), U32.sub(Vi.Low(ea), 3)),
        Fl.Float.Real{sa, N.from(28n, M), U32.sub(Vi.Low(ea), 3)}, hadd) :
        {Fin.nat(sa, df, ea, Q.times2(3n, As), Q.times2(3n, Bs)) == Mt.Out(28n, Fl.Float.Class.num{_}) : U32}
      %Equal.sym(U32, Fin.nat(sa, df, ea, Q.times2(3n, As), Q.times2(3n, Bs)), Ro.Round(Ro.Sign(sa), U32.add(Gr.U(1n+ea), 2), Gr.U(Nat.add(Q.times2(3n, As), Q.times2(3n, Bs)))),
        fin.nat.add(sa, ea, Q.times2(3n, As), Q.times2(3n, Bs))) : {_ == Mt.Out(28n, Mt.Num(27n, sa, M, U32.sub(Vi.Low(ea), 3))) : U32}
      %Cl.times2.sum(3n, As, Bs) : {Ro.Round(Ro.Sign(sa), U32.add(Gr.U(1n+ea), 2), Gr.U(_)) == Mt.Out(28n, Mt.Num(27n, sa, M, U32.sub(Vi.Low(ea), 3))) : U32}
      +fM = Su.fits.sum(As, Bs, 27n, fAs27, fBs27)
      +sm = some.nz(28n, M, fM, pos.add.nz(As, Bs, pos.lt.zero(As, top.some(26n, As, tAs))))
      some.use(28n, M, {Ro.Round(Ro.Sign(sa), U32.add(Gr.U(1n+ea), 2), Gr.U(Q.times2(3n, M))) == Mt.Out(28n, Mt.Num(27n, sa, M, U32.sub(Vi.Low(ea), 3))) : U32}, sm, +k0 => +t0 => +lk0 =>
        meet.times3(sa, ea, M, k0, ma, t0, L.le([k0], [L.F{L.P{L.C{1n}, L.V{0n}}, L.C{28n}}], L.V{0n}, L.C{27n}, (lk0, {==}))))
    case True{}:
      +fAs27 = Dg.fits.of(26n, As, tAs)
      +fAs28 = N.fits.more(27n, 1n, As, fAs27)
      +fBs27 = N.fits.le(27n, Bs, As, lBA, fAs27)
      +fBs28 = N.fits.more(27n, 1n, Bs, fBs27)
      By.bool.of(Nat.is_eq(As, Bs), eq => {Fin.nat(sa, True{}, ea, Q.times2(3n, As), Q.times2(3n, Bs)) == Mt.Out(28n, Fl.Float.Class.num{Fl.Float.sum.signed(27n, Bool.xor(sa, sb), sa, sb, N.from(28n, As), N.from(28n, Bs), U32.sub(Vi.Low(ea), 3))}) : U32}, +heq => (+eab = K.eq.nat(As, Bs, heq); %eab : {Fin.nat(sa, True{}, ea, Q.times2(3n, As), Q.times2(3n, _)) == Mt.Out(28n, Fl.Float.Class.num{Fl.Float.sum.signed(27n, Bool.xor(sa, sb), sa, sb, N.from(28n, As), N.from(28n, _), U32.sub(Vi.Low(ea), 3))}) : U32}; %Equal.sym(Fl.Float.Real<28n>, Fl.Float.sum.signed(27n, Bool.xor(sa, sb), sa, sb, N.from(28n, As), N.from(28n, As), U32.sub(Vi.Low(ea), 3)), Fl.Float.Real{False{}, Word.zero(28n), U32.sub(Vi.Low(ea), 3)}, sum.signed.sub.eq(sa, sb, As, U32.sub(Vi.Low(ea), 3), hdf)) : {Fin.nat(sa, True{}, ea, Q.times2(3n, As), Q.times2(3n, As)) == Mt.Out(28n, Fl.Float.Class.num{_}) : U32}; %Equal.sym(U32, Mt.Out(28n, Mt.Num(27n, False{}, 0n, U32.sub(Vi.Low(ea), 3))), Ro.Sign(False{}), Mt.out.none(27n, False{}, U32.sub(Vi.Low(ea), 3))) : {Fin.nat(sa, True{}, ea, Q.times2(3n, As), Q.times2(3n, As)) == _ : U32}; fin.nat.sub.eq(sa, ea, Q.times2(3n, As))), +heq => (+lt = le.ne.lt(As, Bs, lBA, heq); +M = Nat.sub(As, Bs); +fM27 = N.fits.le(27n, M, As, L.le([M, As, Bs], [L.F{L.P{L.V{2n}, L.V{0n}}, L.V{1n}}], L.V{0n}, L.V{1n}, (L.eq.le(L.Ev(L.P{L.V{2n}, L.V{0n}}, [M, As, Bs]), L.Ev(L.V{1n}, [M, As, Bs]), K.le.sub(Bs, As, lBA)), {==})), fAs27); +sm2 = some.nz(27n, M, fM27, sub.nz(As, Bs, lt)); +hsub = sum.signed.sub.gt(sa, sb, As, Bs, U32.sub(Vi.Low(ea), 3), hdf, fAs28, fBs28, lt); %Equal.sym(Fl.Float.Real<28n>, Fl.Float.sum.signed(27n, Bool.xor(sa, sb), sa, sb, N.from(28n, As), N.from(28n, Bs), U32.sub(Vi.Low(ea), 3)), Fl.Float.Real{sa, N.from(28n, M), U32.sub(Vi.Low(ea), 3)}, hsub) : {Fin.nat(sa, True{}, ea, Q.times2(3n, As), Q.times2(3n, Bs)) == Mt.Out(28n, Fl.Float.Class.num{_}) : U32}; some.use(27n, M, {Fin.nat(sa, True{}, ea, Q.times2(3n, As), Q.times2(3n, Bs)) == Mt.Out(28n, Mt.Num(27n, sa, M, U32.sub(Vi.Low(ea), 3))) : U32}, sm2, +k02 => +t02 => +lk02 => (+tm = {(%Equal.sym(Nat, Nat.sub(Q.times2(3n, As), Q.times2(3n, Bs)), Q.times2(3n, M), times2.sub(3n, As, Bs)) : Dg.Top(Nat.add(k02, 3n), _); Dg.top.times2(k02, 3n, M, t02)) : Dg.Top(Nat.add(k02, 3n), Nat.sub(Q.times2(3n, As), Q.times2(3n, Bs)))}; +fm = Nu.small(30n, Nat.sub(Q.times2(3n, As), Q.times2(3n, Bs)), {==}, N.fits.le(30n, Nat.sub(Q.times2(3n, As), Q.times2(3n, Bs)), Q.times2(3n, As), L.le([Nat.sub(Q.times2(3n, As), Q.times2(3n, Bs)), Q.times2(3n, As), Q.times2(3n, Bs)], [L.F{L.P{L.V{2n}, L.V{0n}}, L.V{1n}}], L.V{0n}, L.V{1n}, (L.eq.le(L.Ev(L.P{L.V{2n}, L.V{0n}}, [Nat.sub(Q.times2(3n, As), Q.times2(3n, Bs)), Q.times2(3n, As), Q.times2(3n, Bs)]), L.Ev(L.V{1n}, [Nat.sub(Q.times2(3n, As), Q.times2(3n, Bs)), Q.times2(3n, As), Q.times2(3n, Bs)]), K.le.sub(Q.times2(3n, Bs), Q.times2(3n, As), D.times2.le(3n, Bs, As, lBA))), {==})), D.fits.times2(3n, 27n, As, fAs27))); %Equal.sym(U32, Fin.nat(sa, True{}, ea, Q.times2(3n, As), Q.times2(3n, Bs)), Ro.Round(Ro.Sign(sa), U32.add(Gr.U(1n+ea), 2), Gr.U(Nat.sub(Q.times2(3n, As), Q.times2(3n, Bs)))), fin.nat.sub.gt(sa, ea, Q.times2(3n, As), Q.times2(3n, Bs), Nat.add(k02, 3n), tm, fm, D.times2.le(3n, Bs, As, lBA))) : {_ == Mt.Out(28n, Mt.Num(27n, sa, M, U32.sub(Vi.Low(ea), 3))) : U32}; %Equal.sym(Nat, Nat.sub(Q.times2(3n, As), Q.times2(3n, Bs)), Q.times2(3n, M), times2.sub(3n, As, Bs)) : {Ro.Round(Ro.Sign(sa), U32.add(Gr.U(1n+ea), 2), Gr.U(_)) == Mt.Out(28n, Mt.Num(27n, sa, M, U32.sub(Vi.Low(ea), 3))) : U32}; meet.times3(sa, ea, M, k02, ma, t02, L.le([k02], [L.F{L.P{L.C{1n}, L.V{0n}}, L.C{27n}}], L.V{0n}, L.C{27n}, (lk02, {==})))))))

# Dispatch ea >= 1 by d = ea - eb (0, 1, or >= 2)
def pure.nn.pos.d(d: Nat, +sa: Bool, +ea: Nat, +ga: Nat, +sb: Bool, +eb: Nat, +gb: Nat, +kb: Nat,
  +fa: Ne.Fits(24n, ga), +fb: Ne.Fits(24n, gb), +ma: L.Le(ea, 253n), +ta23: Dg.Top(23n, ga), +tb: Dg.Top(kb, gb), +lkb: L.Le(kb, 23n),
  +leb: L.Le(eb, ea), +le: L.Le(Cl.Size(eb, gb), Cl.Size(ea, ga)), +hd: Dg.Eq(Nat.sub(ea, eb), d)) ->
  {Fin.nat(sa, Bool.xor(sa, sb), ea, Q.times2(6n, ga), Dg.Lose(Ro.Least(d, 31n), Q.times2(6n, gb))) ==
    Mt.Out(28n, Fl.Float.Class.num{Fl.Float.sum.signed(27n, Bool.xor(sa, sb), sa, sb,
      N.from(28n, Q.times2(3n, ga)),
      N.from(28n, Dg.Lose(Ro.Least(Nat.sub(Nat.add(ea, 23n), Nat.add(eb, kb)), 28n), Q.times2(Nat.sub(26n, kb), gb))),
      U32.sub(Vi.Low(ea), 3))}) : U32}:
  match d:
    case 0n:
      +ed = {(%hd : Dg.Eq(Nat.add(eb, _), ea); K.le.sub(eb, ea, leb)) : Dg.Eq(Nat.add(eb, 0n), ea)}
      +db = Nat.sub(26n, kb)
      +edb = K.le.sub(kb, 26n, L.le([kb], [L.F{L.V{0n}, L.C{23n}}], L.V{0n}, L.C{26n}, (lkb, {==})))
      +del = Nat.sub(Nat.add(ea, 23n), Nat.add(eb, kb))
      +edel = K.le.sub(Nat.add(eb, kb), Nat.add(ea, 23n), L.le([eb, kb, ea], [L.F{L.V{0n}, L.V{2n}}, L.F{L.V{1n}, L.C{23n}}], L.P{L.V{0n}, L.V{1n}}, L.P{L.V{2n}, L.C{23n}}, (leb, (lkb, {==}))))
      +edel2 = L.eq([kb, del, eb, ea], [L.F{L.P{L.P{L.V{2n}, L.V{0n}}, L.V{1n}}, L.P{L.V{3n}, L.C{23n}}}, L.F{L.V{3n}, L.P{L.V{2n}, L.C{0n}}}], L.P{L.V{0n}, L.V{1n}}, L.P{L.C{0n}, L.C{23n}}, (edel, (L.flip(L.P{L.V{2n}, L.C{0n}}, L.V{3n}, [kb, del, eb, ea], ed), {==})))
      +tAs = Dg.top.times2(23n, 3n, ga, ta23)
      +eam = Equal.sym(Nat, Q.times2(6n, ga), Q.times2(3n, Q.times2(3n, ga)), Dg.times2.add(3n, 3n, ga))
      +eeb = L.eq([eb, ea], [L.F{L.P{L.V{0n}, L.C{0n}}, L.V{1n}}], L.V{0n}, L.V{1n}, (ed, {==}))
      +lgb = size.same.gb(ea, ga, gb, (%eeb : L.Le(Cl.Size(_, gb), Cl.Size(ea, ga)); le))
      +hlt28 = K.le.lt(del, 28n, L.le([del, kb], [L.F{L.P{L.V{1n}, L.V{0n}}, L.P{L.C{0n}, L.C{23n}}}], L.P{L.C{1n}, L.V{0n}}, L.C{28n}, (L.eq.le(L.Ev(L.P{L.V{1n}, L.V{0n}}, [del, kb]), L.Ev(L.P{L.C{0n}, L.C{23n}}, [del, kb]), edel2), {==})))
      +eBs = {(%Equal.sym(Bool, Nat.is_lt(del, 28n), True{}, hlt28) : Dg.Eq(Dg.Lose(Bool.pick(Nat, _, del, 28n), Q.times2(db, gb)), Q.times2(3n, gb));
               Dg.lose.move(del, db, 0n, 3n, gb, L.eq([del, db, kb], [L.F{L.P{L.V{2n}, L.V{0n}}, L.P{L.C{0n}, L.C{23n}}}, L.F{L.C{26n}, L.P{L.V{2n}, L.V{1n}}}], L.P{L.V{0n}, L.C{3n}}, L.P{L.C{0n}, L.V{1n}}, (edel2, (L.flip(L.P{L.V{2n}, L.V{1n}}, L.C{26n}, [del, db, kb], edb), {==}))))) :
              Dg.Eq(Dg.Lose(Ro.Least(del, 28n), Q.times2(db, gb)), Q.times2(3n, gb))}
      +ebm = Equal.sym(Nat, Q.times2(6n, gb), Q.times2(3n, Q.times2(3n, gb)), Dg.times2.add(3n, 3n, gb))
      %Equal.sym(Nat, Q.times2(6n, ga), Q.times2(3n, Q.times2(3n, ga)), eam) :
        {Fin.nat(sa, Bool.xor(sa, sb), ea, _, Q.times2(6n, gb)) == Mt.Out(28n, Fl.Float.Class.num{Fl.Float.sum.signed(27n, Bool.xor(sa, sb), sa, sb, N.from(28n, Q.times2(3n, ga)), N.from(28n, Dg.Lose(Ro.Least(del, 28n), Q.times2(db, gb))), U32.sub(Vi.Low(ea), 3))}) : U32}
      %Equal.sym(Nat, Q.times2(6n, gb), Q.times2(3n, Q.times2(3n, gb)), ebm) :
        {Fin.nat(sa, Bool.xor(sa, sb), ea, Q.times2(3n, Q.times2(3n, ga)), _) == Mt.Out(28n, Fl.Float.Class.num{Fl.Float.sum.signed(27n, Bool.xor(sa, sb), sa, sb, N.from(28n, Q.times2(3n, ga)), N.from(28n, Dg.Lose(Ro.Least(del, 28n), Q.times2(db, gb))), U32.sub(Vi.Low(ea), 3))}) : U32}
      %Equal.sym(Nat, Dg.Lose(Ro.Least(del, 28n), Q.times2(db, gb)), Q.times2(3n, gb), eBs) :
        {Fin.nat(sa, Bool.xor(sa, sb), ea, Q.times2(3n, Q.times2(3n, ga)), Q.times2(3n, Q.times2(3n, gb))) == Mt.Out(28n, Fl.Float.Class.num{Fl.Float.sum.signed(27n, Bool.xor(sa, sb), sa, sb, N.from(28n, Q.times2(3n, ga)), N.from(28n, _), U32.sub(Vi.Low(ea), 3))}) : U32}
      pure.nn.near.of(Bool.xor(sa, sb), sa, ea, sb, Q.times2(3n, ga), Q.times2(3n, gb), ma, tAs, D.times2.le(3n, gb, ga, lgb), {==})
    case 1n:
      +ed = {(%hd : Dg.Eq(Nat.add(eb, _), ea); K.le.sub(eb, ea, leb)) : Dg.Eq(Nat.add(eb, 1n), ea)}
      +db = Nat.sub(26n, kb)
      +edb = K.le.sub(kb, 26n, L.le([kb], [L.F{L.V{0n}, L.C{23n}}], L.V{0n}, L.C{26n}, (lkb, {==})))
      +del = Nat.sub(Nat.add(ea, 23n), Nat.add(eb, kb))
      +edel = K.le.sub(Nat.add(eb, kb), Nat.add(ea, 23n), L.le([eb, kb, ea], [L.F{L.V{0n}, L.V{2n}}, L.F{L.V{1n}, L.C{23n}}], L.P{L.V{0n}, L.V{1n}}, L.P{L.V{2n}, L.C{23n}}, (leb, (lkb, {==}))))
      +edel2 = L.eq([kb, del, eb, ea], [L.F{L.P{L.P{L.V{2n}, L.V{0n}}, L.V{1n}}, L.P{L.V{3n}, L.C{23n}}}, L.F{L.V{3n}, L.P{L.V{2n}, L.C{1n}}}], L.P{L.V{0n}, L.V{1n}}, L.P{L.C{1n}, L.C{23n}}, (edel, (L.flip(L.P{L.V{2n}, L.C{1n}}, L.V{3n}, [kb, del, eb, ea], ed), {==})))
      +tAs = Dg.top.times2(23n, 3n, ga, ta23)
      +eam = Equal.sym(Nat, Q.times2(6n, ga), Q.times2(3n, Q.times2(3n, ga)), Dg.times2.add(3n, 3n, ga))
      +hlt28 = K.le.lt(del, 28n, L.le([del, kb], [L.F{L.P{L.V{1n}, L.V{0n}}, L.P{L.C{1n}, L.C{23n}}}], L.P{L.C{1n}, L.V{0n}}, L.C{28n}, (L.eq.le(L.Ev(L.P{L.V{1n}, L.V{0n}}, [del, kb]), L.Ev(L.P{L.C{1n}, L.C{23n}}, [del, kb]), edel2), {==})))
      +eBs = {(%Equal.sym(Bool, Nat.is_lt(del, 28n), True{}, hlt28) : Dg.Eq(Dg.Lose(Bool.pick(Nat, _, del, 28n), Q.times2(db, gb)), Q.times2(2n, gb));
               Dg.lose.move(del, db, 0n, 2n, gb, L.eq([del, db, kb], [L.F{L.P{L.V{2n}, L.V{0n}}, L.P{L.C{1n}, L.C{23n}}}, L.F{L.C{26n}, L.P{L.V{2n}, L.V{1n}}}], L.P{L.V{0n}, L.C{2n}}, L.P{L.C{0n}, L.V{1n}}, (edel2, (L.flip(L.P{L.V{2n}, L.V{1n}}, L.C{26n}, [del, db, kb], edb), {==}))))) :
              Dg.Eq(Dg.Lose(Ro.Least(del, 28n), Q.times2(db, gb)), Q.times2(2n, gb))}
      +ebm1 = Dg.lose.move(1n, 6n, 0n, 5n, gb, {==})
      +ebm2 = Equal.sym(Nat, Q.times2(5n, gb), Q.times2(3n, Q.times2(2n, gb)), Dg.times2.add(2n, 3n, gb))
      +ebm = Equal.trans(Nat, Dg.Lose(1n, Q.times2(6n, gb)), Q.times2(5n, gb), Q.times2(3n, Q.times2(2n, gb)), ebm1, ebm2)
      +lBA = L.le([Q.times2(2n, gb), Q.times2(3n, ga)], [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}], L.V{0n}, L.V{1n}, (fits.lt.top(26n, Q.times2(3n, ga), Q.times2(2n, gb), D.fits.times2(2n, 24n, gb, fb), tAs), {==}))
      %Equal.sym(Nat, Q.times2(6n, ga), Q.times2(3n, Q.times2(3n, ga)), eam) :
        {Fin.nat(sa, Bool.xor(sa, sb), ea, _, Dg.Lose(1n, Q.times2(6n, gb))) == Mt.Out(28n, Fl.Float.Class.num{Fl.Float.sum.signed(27n, Bool.xor(sa, sb), sa, sb, N.from(28n, Q.times2(3n, ga)), N.from(28n, Dg.Lose(Ro.Least(del, 28n), Q.times2(db, gb))), U32.sub(Vi.Low(ea), 3))}) : U32}
      %Equal.sym(Nat, Dg.Lose(1n, Q.times2(6n, gb)), Q.times2(3n, Q.times2(2n, gb)), ebm) :
        {Fin.nat(sa, Bool.xor(sa, sb), ea, Q.times2(3n, Q.times2(3n, ga)), _) == Mt.Out(28n, Fl.Float.Class.num{Fl.Float.sum.signed(27n, Bool.xor(sa, sb), sa, sb, N.from(28n, Q.times2(3n, ga)), N.from(28n, Dg.Lose(Ro.Least(del, 28n), Q.times2(db, gb))), U32.sub(Vi.Low(ea), 3))}) : U32}
      %Equal.sym(Nat, Dg.Lose(Ro.Least(del, 28n), Q.times2(db, gb)), Q.times2(2n, gb), eBs) :
        {Fin.nat(sa, Bool.xor(sa, sb), ea, Q.times2(3n, Q.times2(3n, ga)), Q.times2(3n, Q.times2(2n, gb))) == Mt.Out(28n, Fl.Float.Class.num{Fl.Float.sum.signed(27n, Bool.xor(sa, sb), sa, sb, N.from(28n, Q.times2(3n, ga)), N.from(28n, _), U32.sub(Vi.Low(ea), 3))}) : U32}
      pure.nn.near.of(Bool.xor(sa, sb), sa, ea, sb, Q.times2(3n, ga), Q.times2(2n, gb), ma, tAs, lBA, {==})
    case 2n++p:
      +d2 = Nat.add(2n, p)
      +ed = {(%hd : Dg.Eq(Nat.add(eb, _), ea); K.le.sub(eb, ea, leb)) : Dg.Eq(Nat.add(eb, d2), ea)}
      +db = Nat.sub(26n, kb)
      +edb = K.le.sub(kb, 26n, L.le([kb], [L.F{L.V{0n}, L.C{23n}}], L.V{0n}, L.C{26n}, (lkb, {==})))
      +del = Nat.sub(Nat.add(ea, 23n), Nat.add(eb, kb))
      +edel = K.le.sub(Nat.add(eb, kb), Nat.add(ea, 23n), L.le([eb, kb, ea], [L.F{L.V{0n}, L.V{2n}}, L.F{L.V{1n}, L.C{23n}}], L.P{L.V{0n}, L.V{1n}}, L.P{L.V{2n}, L.C{23n}}, (leb, (lkb, {==}))))
      +edel2 = L.eq([kb, del, d2, eb, ea], [L.F{L.P{L.P{L.V{3n}, L.V{0n}}, L.V{1n}}, L.P{L.V{4n}, L.C{23n}}}, L.F{L.V{4n}, L.P{L.V{3n}, L.V{2n}}}], L.P{L.V{0n}, L.V{1n}}, L.P{L.V{2n}, L.C{23n}}, (edel, (L.flip(L.P{L.V{3n}, L.V{2n}}, L.V{4n}, [kb, del, d2, eb, ea], ed), {==})))
      +dm = Ro.Least(d2, 31n)
      +bm = Dg.Lose(dm, Q.times2(6n, gb))
      +eBs = By.bool.of(Nat.is_lt(del, 28n), c => Dg.Eq(Dg.Lose(Ro.Least(del, 28n), Q.times2(db, gb)), Dg.Lose(3n, Dg.Lose(Ro.Least(d2, 31n), Q.times2(6n, gb)))), +hc => (+dm2 = Ro.Least(d2, 31n); %Dg.lose.add(dm2, 3n, Q.times2(6n, gb)) : Dg.Eq(Dg.Lose(Ro.Least(del, 28n), Q.times2(db, gb)), _); %Equal.sym(Bool, Nat.is_lt(del, 28n), True{}, hc) : Dg.Eq(Dg.Lose(Bool.pick(Nat, _, del, 28n), Q.times2(db, gb)), Dg.Lose(Nat.add(dm2, 3n), Q.times2(6n, gb))); +ld31 = K.le.lt(d2, 31n, L.le([d2, kb, del], [L.F{L.P{L.V{0n}, L.C{23n}}, L.P{L.V{1n}, L.V{2n}}}, L.F{L.V{1n}, L.C{23n}}, L.F{L.P{L.C{1n}, L.V{2n}}, L.C{28n}}], L.P{L.C{1n}, L.V{0n}}, L.C{31n}, (L.eq.le(L.Ev(L.P{L.V{0n}, L.C{23n}}, [d2, kb, del]), L.Ev(L.P{L.V{1n}, L.V{2n}}, [d2, kb, del]), L.flip(L.P{L.V{1n}, L.V{2n}}, L.P{L.V{0n}, L.C{23n}}, [d2, kb, del], edel2)), (lkb, (K.lt.le(del, 28n, hc), {==}))))); %Equal.sym(Bool, Nat.is_lt(d2, 31n), True{}, ld31) : Dg.Eq(Dg.Lose(del, Q.times2(db, gb)), Dg.Lose(Nat.add(Bool.pick(Nat, _, d2, 31n), 3n), Q.times2(6n, gb))); Dg.lose.move(del, db, Nat.add(d2, 3n), 6n, gb, L.eq([del, d2, db, kb], [L.F{L.P{L.V{3n}, L.V{0n}}, L.P{L.V{1n}, L.C{23n}}}, L.F{L.C{26n}, L.P{L.V{3n}, L.V{2n}}}], L.P{L.V{0n}, L.C{6n}}, L.P{L.P{L.V{1n}, L.C{3n}}, L.V{2n}}, (edel2, (L.flip(L.P{L.V{3n}, L.V{2n}}, L.C{26n}, [del, d2, db, kb], edb), {==}))))), +hc => (+dm2 = Ro.Least(d2, 31n); %Dg.lose.add(dm2, 3n, Q.times2(6n, gb)) : Dg.Eq(Dg.Lose(Ro.Least(del, 28n), Q.times2(db, gb)), _); %Equal.sym(Bool, Nat.is_lt(del, 28n), False{}, hc) : Dg.Eq(Dg.Lose(Bool.pick(Nat, _, del, 28n), Q.times2(db, gb)), Dg.Lose(Nat.add(dm2, 3n), Q.times2(6n, gb))); +tbn = {(%edb : Dg.Top(_, Q.times2(db, gb)); Dg.top.times2(kb, db, gb, tb)) : Dg.Top(26n, Q.times2(db, gb))}; +e1 = Dg.lose.all(26n, 2n, Q.times2(db, gb), tbn); +ldel = K.lt.not(del, 28n, hc); +ldm = By.bool.of(Nat.is_lt(d2, 31n), b2 => L.Le(Nat.add(kb, 6n), Nat.add(Bool.pick(Nat, b2, d2, 31n), 3n)), +hb2 => L.le([kb, d2, del], [L.F{L.P{L.V{0n}, L.V{2n}}, L.P{L.V{1n}, L.C{23n}}}, L.F{L.C{28n}, L.V{2n}}], L.P{L.V{0n}, L.C{6n}}, L.P{L.V{1n}, L.C{3n}}, (L.eq.le(L.Ev(L.P{L.V{0n}, L.V{2n}}, [kb, d2, del]), L.Ev(L.P{L.V{1n}, L.C{23n}}, [kb, d2, del]), edel2), (ldel, {==}))), +hb2 => L.le([kb], [L.F{L.V{0n}, L.C{23n}}], L.P{L.V{0n}, L.C{6n}}, L.P{L.C{31n}, L.C{3n}}, (lkb, {==}))); +tb6 = Dg.top.times2(kb, 6n, gb, tb); +r = Nat.sub(Nat.add(dm2, 3n), Nat.add(kb, 6n)); +er = K.le.sub(Nat.add(kb, 6n), Nat.add(dm2, 3n), ldm); +e2 = {(%er : Dg.Eq(Dg.Lose(_, Q.times2(6n, gb)), 1n); Dg.lose.all(Nat.add(kb, 6n), r, Q.times2(6n, gb), tb6)) : Dg.Eq(Dg.Lose(Nat.add(dm2, 3n), Q.times2(6n, gb)), 1n)}; Equal.trans(Nat, Dg.Lose(28n, Q.times2(db, gb)), 1n, Dg.Lose(Nat.add(dm2, 3n), Q.times2(6n, gb)), e1, Equal.sym(Nat, Dg.Lose(Nat.add(dm2, 3n), Q.times2(6n, gb)), 1n, e2))))
      +l2 = By.bool.of(Nat.is_lt(d2, 31n), b => L.Le(2n, Bool.pick(Nat, b, d2, 31n)), +hb => K.le.of_zero(p), +hb => {==})
      +fbm28 = {(%K.le.sub(2n, dm, l2) : Ne.Fits(28n, Dg.Lose(_, Q.times2(6n, gb)));
                 %Equal.sym(Nat, Dg.Lose(Nat.add(2n, Nat.sub(dm, 2n)), Q.times2(6n, gb)), Dg.Lose(Nat.sub(dm, 2n), Dg.Lose(2n, Q.times2(6n, gb))), Dg.lose.add(2n, Nat.sub(dm, 2n), Q.times2(6n, gb))) : Ne.Fits(28n, _);
                 Ne.lose.fits(Nat.sub(dm, 2n), 27n, Dg.Lose(2n, Q.times2(6n, gb)), Rd.lose.fits(2n, 27n, Q.times2(6n, gb), D.fits.times2(6n, 24n, gb, fb)))) : Ne.Fits(28n, bm)}
      %Equal.sym(Nat, Dg.Lose(Ro.Least(del, 28n), Q.times2(db, gb)), Dg.Lose(3n, bm), eBs) :
        {Fin.nat(sa, Bool.xor(sa, sb), ea, Q.times2(6n, ga), bm) == Mt.Out(28n, Fl.Float.Class.num{Fl.Float.sum.signed(27n, Bool.xor(sa, sb), sa, sb, N.from(28n, Q.times2(3n, ga)), N.from(28n, _), U32.sub(Vi.Low(ea), 3))}) : U32}
      By.bool.of(Bool.xor(sa, sb), df => {Fin.nat(sa, df, ea, Q.times2(6n, ga), bm) == Mt.Out(28n, Fl.Float.Class.num{Fl.Float.sum.signed(27n, Bool.xor(sa, sb), sa, sb, N.from(28n, Q.times2(3n, ga)), N.from(28n, Dg.Lose(3n, bm)), U32.sub(Vi.Low(ea), 3))}) : U32}, +hdf => (+As = Q.times2(3n, ga); +Bs = Dg.Lose(3n, bm); +tAs2 = Dg.top.times2(23n, 3n, ga, ta23); +fAs27 = Dg.fits.of(26n, As, tAs2); +fAs28 = N.fits.more(27n, 1n, As, fAs27); +fBs25 = Rd.lose.fits(3n, 24n, bm, fbm28); +fBs27 = N.fits.more(25n, 2n, Bs, fBs25); +fBs28 = N.fits.more(27n, 1n, Bs, fBs27); +tam = Dg.top.times2(23n, 6n, ga, ta23); +am = Q.times2(6n, ga); +eam2 = Equal.sym(Nat, Q.times2(6n, ga), Q.times2(3n, Q.times2(3n, ga)), Dg.times2.add(3n, 3n, ga)); +eAs2 = Equal.sym(Nat, Q.times2(3n, ga), Nat.double(Q.times2(2n, ga)), Q.times2.out(2n, ga)); +Rs = Nat.sub(As, Bs); +Rm = Nat.sub(am, bm); +ltS = fits.lt.top(26n, As, Bs, N.fits.more(25n, 1n, Bs, fBs25), tAs2); +ltM = fits.lt.top(29n, am, bm, N.fits.more(28n, 1n, bm, fbm28), tam); +leM = L.le([bm, am], [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}], L.V{0n}, L.V{1n}, (ltM, {==})); +hsub = sum.signed.sub.gt(sa, sb, As, Bs, U32.sub(Vi.Low(ea), 3), hdf, fAs28, fBs28, ltS); %Equal.sym(Fl.Float.Real<28n>, Fl.Float.sum.signed(27n, Bool.xor(sa, sb), sa, sb, N.from(28n, As), N.from(28n, Bs), U32.sub(Vi.Low(ea), 3)), Fl.Float.Real{sa, N.from(28n, Rs), U32.sub(Vi.Low(ea), 3)}, hsub) : {Fin.nat(sa, True{}, ea, am, bm) == Mt.Out(28n, Fl.Float.Class.num{_}) : U32}; +eL = {(%eam2 : Dg.Eq(Dg.Lose(3n, Nat.sub(_, bm)), Rs); %eAs2 : Dg.Eq(Dg.Lose(3n, Nat.sub(Q.times2(3n, _), bm)), Nat.sub(_, Bs)); lose.sub.even(Q.times2(2n, ga), bm, (%Equal.sym(Nat, Nat.double(Q.times2(2n, ga)), Q.times2(3n, ga), eAs2) : L.Le(bm, Q.times2(3n, _)); %Equal.sym(Nat, Q.times2(3n, Q.times2(3n, ga)), Q.times2(6n, ga), eam2) : L.Le(bm, _); leM))) : Dg.Eq(Dg.Lose(3n, Rm), Rs)}; +fRs = N.fits.le(27n, Rs, As, L.le([Rs, As, Bs], [L.F{L.P{L.V{2n}, L.V{0n}}, L.V{1n}}], L.V{0n}, L.V{1n}, (L.eq.le(L.Ev(L.P{L.V{2n}, L.V{0n}}, [Rs, As, Bs]), L.Ev(L.V{1n}, [Rs, As, Bs]), K.le.sub(Bs, As, L.le([Bs, As], [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}], L.V{0n}, L.V{1n}, (ltS, {==})))), {==})), fAs27); +sm = some.nz(27n, Rs, fRs, sub.nz(As, Bs, ltS)); some.use(27n, Rs, {Fin.nat(sa, True{}, ea, am, bm) == Mt.Out(28n, Mt.Num(27n, sa, Rs, U32.sub(Vi.Low(ea), 3))) : U32}, sm, +ks => +ts => +lks => (+h25 = {(+lba = fits.lt.top(26n, As, Bs, N.fits.more(25n, 1n, Bs, fBs25), tAs2); +es = K.le.sub(Bs, As, L.le([Bs, As], [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}], L.V{0n}, L.V{1n}, (lba, {==}))); +ha25 = {(%Dg.halved.add(25n, 1n, As) : Dg.Eq(_, 1n); tAs2) : Dg.Eq(Q.half(Q.halved(25n, As)), 1n)}; +ha25ge = {(%Q.halves(Q.halved(25n, As)) : L.Le(2n, _); %Equal.sym(Nat, Q.half(Q.halved(25n, As)), 1n, ha25) : L.Le(2n, Q.bit(Q.odd(Q.halved(25n, As)), _)); By.bool(Q.odd(Q.halved(25n, As)), b22 => L.Le(2n, Q.bit(b22, 1n)), {==}, {==})) : L.Le(2n, Q.halved(25n, As))}; +hb25 = Cl.none(25n, Bs, fBs25); +hsum = halved.add.le.tight(25n, Bs, Nat.sub(As, Bs)); +ha2 = {(%es : L.Le(Q.halved(25n, _), 1n+Nat.add(Q.halved(25n, Bs), Q.halved(25n, Nat.sub(As, Bs)))); hsum) : L.Le(Q.halved(25n, As), 1n+Nat.add(Q.halved(25n, Bs), Q.halved(25n, Nat.sub(As, Bs))))}; L.le([Q.halved(25n, Nat.sub(As, Bs)), Q.halved(25n, As), Q.halved(25n, Bs)], [L.F{L.C{2n}, L.V{1n}}, L.F{L.V{1n}, L.P{L.C{1n}, L.P{L.V{2n}, L.V{0n}}}}, L.F{L.V{2n}, L.C{0n}}], L.C{1n}, L.V{0n}, (ha25ge, (ha2, (L.eq.le(L.Ev(L.V{2n}, [Q.halved(25n, Nat.sub(As, Bs)), Q.halved(25n, As), Q.halved(25n, Bs)]), L.Ev(L.C{0n}, [Q.halved(25n, Nat.sub(As, Bs)), Q.halved(25n, As), Q.halved(25n, Bs)]), hb25), {==}))))) : L.Le(1n, Q.halved(25n, Nat.sub(As, Bs)))}; +l25 = By.bool.of(Nat.is_lt(ks, 25n), c2 => L.Le(25n, ks), +e => (+d3 = Nat.sub(25n, 1n+ks); +ed2 = L.eq([ks, d3], [L.F{L.P{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.C{25n}}], L.P{L.V{0n}, L.P{L.C{1n}, L.V{1n}}}, L.C{25n}, (K.le.sub(1n+ks, 25n, K.lt.le(ks, 25n, e)), {==})); +hz = {(%ed2 : Dg.Eq(Q.halved(_, Rs), 0n); %Equal.sym(Nat, Q.halved(Nat.add(ks, 1n+d3), Rs), Q.halved(1n+d3, Q.halved(ks, Rs)), Dg.halved.add(ks, 1n+d3, Rs)) : Dg.Eq(_, 0n); %Equal.sym(Nat, Q.halved(ks, Rs), 1n, ts) : Dg.Eq(Q.halved(1n+d3, _), 0n); Dg.halved.zero(d3)) : Dg.Eq(Q.halved(25n, Rs), 0n)}; K.ff(L.Le(25n, ks), (%hz : L.Le(1n, _); h25))), +e => K.lt.not(ks, 25n, e)); +ks1 = Nat.sub(ks, 1n); +ek1 = K.le.sub(1n, ks, L.le([ks], [L.F{L.C{25n}, L.V{0n}}], L.C{1n}, L.V{0n}, (l25, {==}))); +tm = {(%L.eq([ks1, ks], [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}], L.P{L.C{1n}, L.P{L.V{0n}, L.C{3n}}}, L.P{L.V{1n}, L.C{3n}}, (ek1, {==})) : Dg.Eq(Q.halved(_, Rm), 1n); %Dg.halved.lose(ks1, 3n, Rm) : Dg.Eq(_, 1n); %Equal.sym(Nat, 1n+ks1, ks, ek1) : Dg.Eq(Q.halved(_, Dg.Lose(3n, Rm)), 1n); %Equal.sym(Nat, Dg.Lose(3n, Rm), Rs, eL) : Dg.Top(ks, _); ts) : Dg.Top(Nat.add(ks, 3n), Rm)}; +fRm = Nu.small(30n, Rm, {==}, N.fits.le(30n, Rm, am, L.le([Rm, am, bm], [L.F{L.P{L.V{2n}, L.V{0n}}, L.V{1n}}], L.V{0n}, L.V{1n}, (L.eq.le(L.Ev(L.P{L.V{2n}, L.V{0n}}, [Rm, am, bm]), L.Ev(L.V{1n}, [Rm, am, bm]), K.le.sub(bm, am, leM)), {==})), Dg.fits.of(29n, am, tam))); %Equal.sym(U32, Fin.nat(sa, True{}, ea, am, bm), Ro.Round(Ro.Sign(sa), U32.add(Gr.U(1n+ea), 2), Gr.U(Rm)), fin.nat.sub.gt(sa, ea, am, bm, Nat.add(ks, 3n), tm, fRm, leM)) : {_ == Mt.Out(28n, Mt.Num(27n, sa, Rs, U32.sub(Vi.Low(ea), 3))) : U32}; %eL : {Ro.Round(Ro.Sign(sa), U32.add(Gr.U(1n+ea), 2), Gr.U(Rm)) == Mt.Out(28n, Mt.Num(27n, sa, _, U32.sub(Vi.Low(ea), 3))) : U32}; meet.lost3(sa, ea, Rm, ks, U32.to_nat(65387), {==}, ma, (%Equal.sym(Nat, Dg.Lose(3n, Rm), Rs, eL) : Dg.Top(ks, _); ts), l25, L.le([ks], [L.F{L.P{L.C{1n}, L.V{0n}}, L.C{27n}}], L.V{0n}, L.C{27n}, (lks, {==})))))), +hdf => (+As = Q.times2(3n, ga); +Bs = Dg.Lose(3n, bm); +tAs2 = Dg.top.times2(23n, 3n, ga, ta23); +fAs27 = Dg.fits.of(26n, As, tAs2); +fBs25 = Rd.lose.fits(3n, 24n, bm, fbm28); +fBs27 = N.fits.more(25n, 2n, Bs, fBs25); +am = Q.times2(6n, ga); +eam2 = Equal.sym(Nat, Q.times2(6n, ga), Q.times2(3n, Q.times2(3n, ga)), Dg.times2.add(3n, 3n, ga)); +eAs2 = Equal.sym(Nat, Q.times2(3n, ga), Nat.double(Q.times2(2n, ga)), Q.times2.out(2n, ga)); +Rs = Nat.add(As, Bs); +Rm = Nat.add(am, bm); +hadd = sum.signed.add(sa, sb, As, Bs, U32.sub(Vi.Low(ea), 3), hdf); %Equal.sym(Fl.Float.Real<28n>, Fl.Float.sum.signed(27n, Bool.xor(sa, sb), sa, sb, N.from(28n, As), N.from(28n, Bs), U32.sub(Vi.Low(ea), 3)), Fl.Float.Real{sa, N.from(28n, Rs), U32.sub(Vi.Low(ea), 3)}, hadd) : {Fin.nat(sa, False{}, ea, am, bm) == Mt.Out(28n, Fl.Float.Class.num{_}) : U32}; %Equal.sym(U32, Fin.nat(sa, False{}, ea, am, bm), Ro.Round(Ro.Sign(sa), U32.add(Gr.U(1n+ea), 2), Gr.U(Rm)), fin.nat.add(sa, ea, am, bm)) : {_ == Mt.Out(28n, Mt.Num(27n, sa, Rs, U32.sub(Vi.Low(ea), 3))) : U32}; +eL = {(%eam2 : Dg.Eq(Dg.Lose(3n, Nat.add(_, bm)), Rs); %eAs2 : Dg.Eq(Dg.Lose(3n, Nat.add(Q.times2(3n, _), bm)), Nat.add(_, Bs)); lose.add.even(Q.times2(2n, ga), bm)) : Dg.Eq(Dg.Lose(3n, Rm), Rs)}; +fRs = Su.fits.sum(As, Bs, 27n, fAs27, fBs27); +sm = some.nz(28n, Rs, fRs, pos.add.nz(As, Bs, pos.lt.zero(As, top.some(26n, As, tAs2)))); some.use(28n, Rs, {Ro.Round(Ro.Sign(sa), U32.add(Gr.U(1n+ea), 2), Gr.U(Rm)) == Mt.Out(28n, Mt.Num(27n, sa, Rs, U32.sub(Vi.Low(ea), 3))) : U32}, sm, +ks => +ts => +lks => (+l26 = top.mono.k(ks, Rs, 26n, As, ts, tAs2, K.le.add(As, Bs)); %eL : {Ro.Round(Ro.Sign(sa), U32.add(Gr.U(1n+ea), 2), Gr.U(Rm)) == Mt.Out(28n, Mt.Num(27n, sa, _, U32.sub(Vi.Low(ea), 3))) : U32}; meet.lost3(sa, ea, Rm, ks, U32.to_nat(65387), {==}, ma, (%Equal.sym(Nat, Dg.Lose(3n, Rm), Rs, eL) : Dg.Top(ks, _); ts), L.le([ks], [L.F{L.C{26n}, L.V{0n}}], L.C{25n}, L.V{0n}, (l26, {==})), L.le([ks], [L.F{L.P{L.C{1n}, L.V{0n}}, L.C{28n}}], L.V{0n}, L.C{27n}, (lks, {==})))))))

# Ordered case: |b| <= |a|
# ------------------------

def fin.not.big.u(-G: Type, +x: U32, +y: U32, +k: U32, +hlt: {U32.is_lt(x, k) == True{} : Bool}, +hge: {U32.is_lt(y, k) == False{} : Bool}, +hord: {U32.is_lt(x, y) == False{} : Bool}) -> G:
  +ha = K.lt.le(U32.to_nat(x), U32.to_nat(k),
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(x), U32.to_nat(k)), U32.is_lt(Gr.U(U32.to_nat(x)), Gr.U(U32.to_nat(k))), True{},
      Equal.sym(Bool, U32.is_lt(Gr.U(U32.to_nat(x)), Gr.U(U32.to_nat(k))), Nat.is_lt(U32.to_nat(x), U32.to_nat(k)), Nu.lt(U32.to_nat(x), U32.to_nat(k), Nu.to.fits(x), Nu.to.fits(k))),
      (%Nu.of(x) : {U32.is_lt(_, Gr.U(U32.to_nat(k))) == True{} : Bool}; %Nu.of(k) : {U32.is_lt(x, _) == True{} : Bool}; hlt)))
  +hb = K.lt.not(U32.to_nat(y), U32.to_nat(k),
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(y), U32.to_nat(k)), U32.is_lt(Gr.U(U32.to_nat(y)), Gr.U(U32.to_nat(k))), False{},
      Equal.sym(Bool, U32.is_lt(Gr.U(U32.to_nat(y)), Gr.U(U32.to_nat(k))), Nat.is_lt(U32.to_nat(y), U32.to_nat(k)), Nu.lt(U32.to_nat(y), U32.to_nat(k), Nu.to.fits(y), Nu.to.fits(k))),
      (%Nu.of(y) : {U32.is_lt(_, Gr.U(U32.to_nat(k))) == False{} : Bool}; %Nu.of(k) : {U32.is_lt(y, _) == False{} : Bool}; hge)))
  +hba = K.lt.not(U32.to_nat(x), U32.to_nat(y),
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(x), U32.to_nat(y)), U32.is_lt(Gr.U(U32.to_nat(x)), Gr.U(U32.to_nat(y))), False{},
      Equal.sym(Bool, U32.is_lt(Gr.U(U32.to_nat(x)), Gr.U(U32.to_nat(y))), Nat.is_lt(U32.to_nat(x), U32.to_nat(y)), Nu.lt(U32.to_nat(x), U32.to_nat(y), Nu.to.fits(x), Nu.to.fits(y))),
      (%Nu.of(x) : {U32.is_lt(_, Gr.U(U32.to_nat(y))) == False{} : Bool}; %Nu.of(y) : {U32.is_lt(x, _) == False{} : Bool}; hord)))
  K.ff(G, L.le([U32.to_nat(x), U32.to_nat(k), U32.to_nat(y)], [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.F{L.V{1n}, L.V{2n}}, L.F{L.V{2n}, L.V{0n}}], L.C{1n}, L.C{0n}, (ha, (hb, (hba, {==})))))

def fin.not.big(-G: Type, +a: U32, +b: U32, +hlt: {U32.is_lt(Vi.Abs(a), 2139095040) == True{} : Bool}, +hge: {U32.is_lt(Vi.Abs(b), 2139095040) == False{} : Bool}, +hord: {U32.is_lt(Vi.Abs(a), Vi.Abs(b)) == False{} : Bool}) -> G:
  fin.not.big.u(G, Vi.Abs(a), Vi.Abs(b), 2139095040, hlt, hge, hord)

def pure.ord.num(+a: U32, +sa: Bool, +ea: Nat, +ga: Nat, +ha: Vi.Number<a, sa, ea, ga>, +b: U32, vb: Vi.View<b>, +hlt: {U32.is_lt(Vi.Abs(a), 2139095040) == True{} : Bool}, +hord: {U32.is_lt(Vi.Abs(a), Vi.Abs(b)) == False{} : Bool}) ->
  {Add.fin(a, b) == U32{F32.Float32.add(Me.Word.of(a), Me.Word.of(b))} : U32}:
  match vb:
    case Vi.View.zero{sb, hb}:
      %Equal.sym(U32, b, Ro.Sign(sb), hb) : {Add.fin(a, _) == U32{F32.Float32.add(Me.Word.of(a), Me.Word.of(_))} : U32}
      pure.nz(a, sa, ea, ga, ha, sb)
    case Vi.View.number{+sb, +eb, +gb, hb}:
      {\{Vi.Number: +sza => +hca => +fa => +ma => +alla => +somea => +fulla => +diga => _ => _ => \{Vi.Number: +szb => +hcb => +fb => +mb => +allb => +someb => +fullb => +digb => _ => _ => (+absa = {(%Equal.sym(U32, a, Vi.X(sa, Cl.Size(ea, ga)), sza) : {Vi.Abs(_) == Gr.U(Cl.Size(ea, ga)) : U32}; Vi.abs(sa, Cl.Size(ea, ga), alla)) : {Vi.Abs(a) == Gr.U(Cl.Size(ea, ga)) : U32}}; +absb = {(%Equal.sym(U32, b, Vi.X(sb, Cl.Size(eb, gb)), szb) : {Vi.Abs(_) == Gr.U(Cl.Size(eb, gb)) : U32}; Vi.abs(sb, Cl.Size(eb, gb), allb)) : {Vi.Abs(b) == Gr.U(Cl.Size(eb, gb)) : U32}}; +hnlt = {(%absb : {U32.is_lt(Gr.U(Cl.Size(ea, ga)), _) == False{} : Bool}; %absa : {U32.is_lt(_, Vi.Abs(b)) == False{} : Bool}; hord) : {U32.is_lt(Gr.U(Cl.Size(ea, ga)), Gr.U(Cl.Size(eb, gb))) == False{} : Bool}}; +le = K.lt.not(Cl.Size(ea, ga), Cl.Size(eb, gb), Equal.trans(Bool, Nat.is_lt(Cl.Size(ea, ga), Cl.Size(eb, gb)), U32.is_lt(Gr.U(Cl.Size(ea, ga)), Gr.U(Cl.Size(eb, gb))), False{}, Equal.sym(Bool, U32.is_lt(Gr.U(Cl.Size(ea, ga)), Gr.U(Cl.Size(eb, gb))), Nat.is_lt(Cl.Size(ea, ga), Cl.Size(eb, gb)), Nu.lt(Cl.Size(ea, ga), Cl.Size(eb, gb), Nu.small(31n, Cl.Size(ea, ga), {==}, alla), Nu.small(31n, Cl.Size(eb, gb), {==}, allb))), hnlt)); +leb = size.eb.le(ea, ga, eb, gb, fa, fullb, le); +hdiff = {(%Equal.sym(U32, a, Vi.X(sa, Cl.Size(ea, ga)), sza) : {O.Right(U32.xor(_, b), 31n) == Me.Bit(Bool.xor(sa, sb)) : U32}; %Equal.sym(U32, b, Vi.X(sb, Cl.Size(eb, gb)), szb) : {O.Right(U32.xor(Vi.X(sa, Cl.Size(ea, ga)), _), 31n) == Me.Bit(Bool.xor(sa, sb)) : U32}; (%Equal.sym(Word(32n), Word.xor(32n, Fi.Float(sa, Cl.Size(ea, ga)), Fi.Float(sb, Cl.Size(eb, gb))), W.cat(31n, 1n, Word.xor(31n, N.from(31n, Cl.Size(ea, ga)), N.from(31n, Cl.Size(eb, gb))), WCon{Bool.xor(sa, sb), WNil{}}), W.xor.cat(31n, 1n, N.from(31n, Cl.Size(ea, ga)), N.from(31n, Cl.Size(eb, gb)), WCon{sa, WNil{}}, WCon{sb, WNil{}})) : {O.Right(U32{_}, 31n) == Me.Bit(Bool.xor(sa, sb)) : U32}; shr31.bit(Bool.xor(sa, sb), Word.xor(31n, N.from(31n, Cl.Size(ea, ga)), N.from(31n, Cl.Size(eb, gb)))))) : {O.Right(U32.xor(a, b), 31n) == Me.Bit(Bool.xor(sa, sb)) : U32}}; +hsiga = {(%Equal.sym(U32, a, Vi.X(sa, Cl.Size(ea, ga)), sza) : {Vi.Sig(_) == Ro.Sign(sa) : U32}; Vi.sign(sa, Cl.Size(ea, ga))) : {Vi.Sig(a) == Ro.Sign(sa) : U32}}; %Equal.sym(Fl.Float.Class<24n>, Cl.Class(Me.Word.of(a)), Mt.Num(23n, sa, ga, Vi.Low(ea)), hca) : {Add.fin(a, b) == Mt.Out(28n, Fl.Float.add.class(24n, _, Cl.Class(Me.Word.of(b)))) : U32}; %Equal.sym(Fl.Float.Class<24n>, Cl.Class(Me.Word.of(b)), Mt.Num(23n, sb, gb, Vi.Low(eb)), hcb) : {Add.fin(a, b) == Mt.Out(28n, Fl.Float.add.class(24n, Mt.Num(23n, sa, ga, Vi.Low(ea)), _)) : U32}; %Equal.sym(U32, Vi.Sig(a), Ro.Sign(sa), hsiga) : {Add.fin.of(_, O.Right(U32.xor(a, b), 31n), Vi.DigV(a), Vi.DigE(a), Vi.DigV(b), Vi.DigE(b)) == Mt.Out(28n, Fl.Float.Class.num{Fl.Float.sum(27n, Fl.Float.Real.resize(24n, Fl.Float.Real{sa, N.from(24n, ga), Vi.Low(ea)}, 27n), Fl.Float.Real.resize(24n, Fl.Float.Real{sb, N.from(24n, gb), Vi.Low(eb)}, 27n))}) : U32}; %Equal.sym(U32, O.Right(U32.xor(a, b), 31n), Me.Bit(Bool.xor(sa, sb)), hdiff) : {Add.fin.of(Ro.Sign(sa), _, Vi.DigV(a), Vi.DigE(a), Vi.DigV(b), Vi.DigE(b)) == Mt.Out(28n, Fl.Float.Class.num{Fl.Float.sum(27n, Fl.Float.Real.resize(24n, Fl.Float.Real{sa, N.from(24n, ga), Vi.Low(ea)}, 27n), Fl.Float.Real.resize(24n, Fl.Float.Real{sb, N.from(24n, gb), Vi.Low(eb)}, 27n))}) : U32}; %Equal.sym(U32, Vi.DigV(a), Gr.U(ga), K.p2.fst({Vi.DigV(a) == Gr.U(ga) : U32}, {Vi.DigE(a) == Gr.U(1n+ea) : U32}, diga)) : {Add.fin.of(Ro.Sign(sa), Me.Bit(Bool.xor(sa, sb)), _, Vi.DigE(a), Vi.DigV(b), Vi.DigE(b)) == Mt.Out(28n, Fl.Float.Class.num{Fl.Float.sum(27n, Fl.Float.Real.resize(24n, Fl.Float.Real{sa, N.from(24n, ga), Vi.Low(ea)}, 27n), Fl.Float.Real.resize(24n, Fl.Float.Real{sb, N.from(24n, gb), Vi.Low(eb)}, 27n))}) : U32}; %Equal.sym(U32, Vi.DigE(a), Gr.U(1n+ea), K.p2.snd({Vi.DigV(a) == Gr.U(ga) : U32}, {Vi.DigE(a) == Gr.U(1n+ea) : U32}, diga)) : {Add.fin.of(Ro.Sign(sa), Me.Bit(Bool.xor(sa, sb)), Gr.U(ga), _, Vi.DigV(b), Vi.DigE(b)) == Mt.Out(28n, Fl.Float.Class.num{Fl.Float.sum(27n, Fl.Float.Real.resize(24n, Fl.Float.Real{sa, N.from(24n, ga), Vi.Low(ea)}, 27n), Fl.Float.Real.resize(24n, Fl.Float.Real{sb, N.from(24n, gb), Vi.Low(eb)}, 27n))}) : U32}; %Equal.sym(U32, Vi.DigV(b), Gr.U(gb), K.p2.fst({Vi.DigV(b) == Gr.U(gb) : U32}, {Vi.DigE(b) == Gr.U(1n+eb) : U32}, digb)) : {Add.fin.of(Ro.Sign(sa), Me.Bit(Bool.xor(sa, sb)), Gr.U(ga), Gr.U(1n+ea), _, Vi.DigE(b)) == Mt.Out(28n, Fl.Float.Class.num{Fl.Float.sum(27n, Fl.Float.Real.resize(24n, Fl.Float.Real{sa, N.from(24n, ga), Vi.Low(ea)}, 27n), Fl.Float.Real.resize(24n, Fl.Float.Real{sb, N.from(24n, gb), Vi.Low(eb)}, 27n))}) : U32}; %Equal.sym(U32, Vi.DigE(b), Gr.U(1n+eb), K.p2.snd({Vi.DigV(b) == Gr.U(gb) : U32}, {Vi.DigE(b) == Gr.U(1n+eb) : U32}, digb)) : {Add.fin.of(Ro.Sign(sa), Me.Bit(Bool.xor(sa, sb)), Gr.U(ga), Gr.U(1n+ea), Gr.U(gb), _) == Mt.Out(28n, Fl.Float.Class.num{Fl.Float.sum(27n, Fl.Float.Real.resize(24n, Fl.Float.Real{sa, N.from(24n, ga), Vi.Low(ea)}, 27n), Fl.Float.Real.resize(24n, Fl.Float.Real{sb, N.from(24n, gb), Vi.Low(eb)}, 27n))}) : U32}; %Equal.sym(U32, Add.fin.of(Ro.Sign(sa), Me.Bit(Bool.xor(sa, sb)), Gr.U(ga), Gr.U(1n+ea), Gr.U(gb), Gr.U(1n+eb)), Fin.nat(sa, Bool.xor(sa, sb), ea, Q.times2(6n, ga), Dg.Lose(Ro.Least(Nat.sub(ea, eb), 31n), Q.times2(6n, gb))), (+d = Nat.sub(ea, eb); +ed = K.le.sub(eb, ea, leb); +esub2 = {(%ed : {U32.sub(Gr.U(1n+_), Gr.U(1n+eb)) == Gr.U(d) : U32}; Gr.eq([eb, d], [], Gr.G.s{Gr.G.n{L.P{L.C{1n}, L.P{L.V{0n}, L.V{1n}}}}, Gr.G.n{L.P{L.C{1n}, L.V{0n}}}}, Gr.G.n{L.V{1n}}, {==})) : {U32.sub(Gr.U(1n+ea), Gr.U(1n+eb)) == Gr.U(d) : U32}}; +fd = Nu.small(8n, d, {==}, N.fits.le(8n, d, 253n, L.le([d, eb, ea], [L.F{L.P{L.V{1n}, L.V{0n}}, L.V{2n}}, L.F{L.V{2n}, L.C{253n}}], L.V{0n}, L.C{253n}, (L.eq.le(L.Ev(L.P{L.V{1n}, L.V{0n}}, [d, eb, ea]), L.Ev(L.V{2n}, [d, eb, ea]), ed), (ma, {==}))), {==})); +fb6 = Nu.small(30n, Q.times2(6n, gb), {==}, D.fits.times2(6n, 24n, gb, fb)); %Equal.sym(U32, O.Left(Gr.U(ga), 6n), Gr.U(Q.times2(6n, ga)), Nu.left(6n, ga)) : {Add.fin.step(Ro.Sign(sa), Bool.xor(sa, sb), _, Gr.U(1n+ea), Ro.Lose(O.Left(Gr.U(gb), 6n), U32.sub(Gr.U(1n+ea), Gr.U(1n+eb)))) == Fin.nat(sa, Bool.xor(sa, sb), ea, Q.times2(6n, ga), Dg.Lose(Ro.Least(d, 31n), Q.times2(6n, gb))) : U32}; %Equal.sym(U32, O.Left(Gr.U(gb), 6n), Gr.U(Q.times2(6n, gb)), Nu.left(6n, gb)) : {Add.fin.step(Ro.Sign(sa), Bool.xor(sa, sb), Gr.U(Q.times2(6n, ga)), Gr.U(1n+ea), Ro.Lose(_, U32.sub(Gr.U(1n+ea), Gr.U(1n+eb)))) == Fin.nat(sa, Bool.xor(sa, sb), ea, Q.times2(6n, ga), Dg.Lose(Ro.Least(d, 31n), Q.times2(6n, gb))) : U32}; %Equal.sym(U32, U32.sub(Gr.U(1n+ea), Gr.U(1n+eb)), Gr.U(d), esub2) : {Add.fin.step(Ro.Sign(sa), Bool.xor(sa, sb), Gr.U(Q.times2(6n, ga)), Gr.U(1n+ea), Ro.Lose(Gr.U(Q.times2(6n, gb)), _)) == Fin.nat(sa, Bool.xor(sa, sb), ea, Q.times2(6n, ga), Dg.Lose(Ro.Least(d, 31n), Q.times2(6n, gb))) : U32}; %Equal.sym(U32, Ro.Lose(Gr.U(Q.times2(6n, gb)), Gr.U(d)), Gr.U(Dg.Lose(Ro.Least(d, 31n), Q.times2(6n, gb))), Ro.lose(Q.times2(6n, gb), d, fb6, fd)) : {Add.fin.step(Ro.Sign(sa), Bool.xor(sa, sb), Gr.U(Q.times2(6n, ga)), Gr.U(1n+ea), _) == Fin.nat(sa, Bool.xor(sa, sb), ea, Q.times2(6n, ga), Dg.Lose(Ro.Least(d, 31n), Q.times2(6n, gb))) : U32}; {==})) : {_ == Mt.Out(28n, Fl.Float.Class.num{Fl.Float.sum(27n, Fl.Float.Real.resize(24n, Fl.Float.Real{sa, N.from(24n, ga), Vi.Low(ea)}, 27n), Fl.Float.Real.resize(24n, Fl.Float.Real{sb, N.from(24n, gb), Vi.Low(eb)}, 27n))}) : U32}; +sma = some.nz(24n, ga, fa, somea); +smb = some.nz(24n, gb, fb, someb); some.use(24n, ga, {Fin.nat(sa, Bool.xor(sa, sb), ea, Q.times2(6n, ga), Dg.Lose(Ro.Least(Nat.sub(ea, eb), 31n), Q.times2(6n, gb))) == Mt.Out(28n, Fl.Float.Class.num{Fl.Float.sum(27n, Fl.Float.Real.resize(24n, Fl.Float.Real{sa, N.from(24n, ga), Vi.Low(ea)}, 27n), Fl.Float.Real.resize(24n, Fl.Float.Real{sb, N.from(24n, gb), Vi.Low(eb)}, 27n))}) : U32}, sma, +ka => +ta => +lka => some.use(24n, gb, {Fin.nat(sa, Bool.xor(sa, sb), ea, Q.times2(6n, ga), Dg.Lose(Ro.Least(Nat.sub(ea, eb), 31n), Q.times2(6n, gb))) == Mt.Out(28n, Fl.Float.Class.num{Fl.Float.sum(27n, Fl.Float.Real.resize(24n, Fl.Float.Real{sa, N.from(24n, ga), Vi.Low(ea)}, 27n), Fl.Float.Real.resize(24n, Fl.Float.Real{sb, N.from(24n, gb), Vi.Low(eb)}, 27n))}) : U32}, smb, +kb => +tb => +lkb => (+lka23 = L.le([ka], [L.F{L.P{L.C{1n}, L.V{0n}}, L.C{24n}}], L.V{0n}, L.C{23n}, (lka, {==})); +lkb23 = L.le([kb], [L.F{L.P{L.C{1n}, L.V{0n}}, L.C{24n}}], L.V{0n}, L.C{23n}, (lkb, {==})); +lge = By.nat(ea, ea2 => @+fulla2: {Bool.or(Nat.is_eq(ea2, 0n), Nat.is_eq(Q.halved(23n, ga), 1n)) == True{} : Bool} -> @+le2: L.Le(Cl.Size(eb, gb), Cl.Size(ea2, ga)) -> L.Le(Nat.add(eb, kb), Nat.add(ea2, ka)), +fulla2 => +le2 => (+leb2 = size.eb.le(0n, ga, eb, gb, fa, fullb, le2); +ez = K.le.zero(eb, leb2); %Equal.sym(Nat, eb, 0n, ez) : L.Le(Nat.add(_, kb), ka); top.mono.k(ka, ga, kb, gb, ta, tb, size.same.gb(0n, ga, gb, (%ez : L.Le(Cl.Size(_, gb), Cl.Size(0n, ga)); le2)))), +pa => +fulla2 => +le2 => (+leb2 = size.eb.le(1n+pa, ga, eb, gb, fa, fullb, le2); +t23 = num.high(1n+pa, ga, fulla2, K.le.of_zero(pa)); +eka = Dg.top.same(ka, 23n, ga, ta, t23); L.le([eb, kb, pa, ka], [L.F{L.V{0n}, L.P{L.C{1n}, L.V{2n}}}, L.F{L.V{1n}, L.C{23n}}, L.F{L.C{23n}, L.V{3n}}], L.P{L.V{0n}, L.V{1n}}, L.P{L.P{L.C{1n}, L.V{2n}}, L.V{3n}}, (leb2, (lkb23, (L.eq.le(L.Ev(L.C{23n}, [eb, kb, pa, ka]), L.Ev(L.V{3n}, [eb, kb, pa, ka]), L.flip(L.V{3n}, L.C{23n}, [eb, kb, pa, ka], eka)), {==}))))))(fulla)(le); %Equal.sym(Fl.Float.Real<28n>, Fl.Float.sum(27n, Fl.Float.Real.resize(24n, Fl.Float.Real{sa, N.from(24n, ga), Vi.Low(ea)}, 27n), Fl.Float.Real.resize(24n, Fl.Float.Real{sb, N.from(24n, gb), Vi.Low(eb)}, 27n)), Fl.Float.sum.signed(27n, Bool.xor(sa, sb), sa, sb, N.from(28n, Q.times2(Nat.sub(26n, ka), ga)), N.from(28n, Dg.Lose(Ro.Least(Nat.sub(Nat.add(ea, ka), Nat.add(eb, kb)), 28n), Q.times2(Nat.sub(26n, kb), gb))), U32.sub(Vi.Low(ea), Gr.U(Nat.sub(26n, ka)))), (+da = Nat.sub(26n, ka); +db = Nat.sub(26n, kb); +eda = L.eq([da, ka], [L.F{L.P{L.V{1n}, L.V{0n}}, L.C{26n}}], L.P{L.V{0n}, L.V{1n}}, L.C{26n}, (K.le.sub(ka, 26n, L.le([ka], [L.F{L.V{0n}, L.C{23n}}], L.V{0n}, L.C{26n}, (lka23, {==}))), {==})); +edb = L.eq([db, kb], [L.F{L.P{L.V{1n}, L.V{0n}}, L.C{26n}}], L.P{L.V{0n}, L.V{1n}}, L.C{26n}, (K.le.sub(kb, 26n, L.le([kb], [L.F{L.V{0n}, L.C{23n}}], L.V{0n}, L.C{26n}, (lkb23, {==}))), {==})); +na = Ne.normal(da, 1n+ka, 26n, ka, sa, ga, Vi.Low(ea), ta, eda); +nb = Ne.normal(db, 1n+kb, 26n, kb, sb, gb, Vi.Low(eb), tb, edb); +qa = U32.sub(Vi.Low(ea), Gr.U(da)); +qb = U32.sub(Vi.Low(eb), Gr.U(db)); +eqa = qa.eq(U32.to_nat(65361), ea, ka, {==}, L.le([ka], [L.F{L.V{0n}, L.C{23n}}], L.V{0n}, L.C{26n}, (lka23, {==}))); +eqb = qa.eq(U32.to_nat(65361), eb, kb, {==}, L.le([kb], [L.F{L.V{0n}, L.C{23n}}], L.V{0n}, L.C{26n}, (lkb23, {==}))); +fqa = qa.fits(U32.to_nat(65361), ea, ka, {==}, ma, lka23); +fqb = qa.fits(U32.to_nat(65361), eb, kb, {==}, mb, lkb23); +hge2 = {(%Equal.sym(U32, qa, Gr.U(Nat.add(U32.to_nat(65361), Nat.add(ea, ka))), eqa) : {U32.is_ge(_, qb) == True{} : Bool}; %Equal.sym(U32, qb, Gr.U(Nat.add(U32.to_nat(65361), Nat.add(eb, kb))), eqb) : {U32.is_ge(Gr.U(Nat.add(U32.to_nat(65361), Nat.add(ea, ka))), _) == True{} : Bool}; Nu.ge.yes(Nat.add(U32.to_nat(65361), Nat.add(ea, ka)), Nat.add(U32.to_nat(65361), Nat.add(eb, kb)), Nu.small(31n, Nat.add(U32.to_nat(65361), Nat.add(ea, ka)), {==}, fqa), Nu.small(31n, Nat.add(U32.to_nat(65361), Nat.add(eb, kb)), {==}, fqb), L.le([U32.to_nat(65361), eb, kb, ea, ka], [L.F{L.P{L.V{1n}, L.V{2n}}, L.P{L.V{3n}, L.V{4n}}}], L.P{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}, L.P{L.V{0n}, L.P{L.V{3n}, L.V{4n}}}, (lge, {==})))) : {U32.is_ge(qa, qb) == True{} : Bool}}; +del = Nat.sub(Nat.add(ea, ka), Nat.add(eb, kb)); +edel = K.le.sub(Nat.add(eb, kb), Nat.add(ea, ka), lge); +esub = {(%Equal.sym(U32, qa, Gr.U(Nat.add(U32.to_nat(65361), Nat.add(ea, ka))), eqa) : {U32.sub(_, qb) == Gr.U(del) : U32}; %Equal.sym(U32, qb, Gr.U(Nat.add(U32.to_nat(65361), Nat.add(eb, kb))), eqb) : {U32.sub(Gr.U(Nat.add(U32.to_nat(65361), Nat.add(ea, ka))), _) == Gr.U(del) : U32}; %edel : {U32.sub(Gr.U(Nat.add(U32.to_nat(65361), _)), Gr.U(Nat.add(U32.to_nat(65361), Nat.add(eb, kb)))) == Gr.U(del) : U32}; Gr.eq([U32.to_nat(65361), eb, kb, del], [], Gr.G.s{Gr.G.n{L.P{L.V{0n}, L.P{L.P{L.V{1n}, L.V{2n}}, L.V{3n}}}}, Gr.G.n{L.P{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}}}, Gr.G.n{L.V{3n}}, {==})) : {U32.sub(qa, qb) == Gr.U(del) : U32}}; +fdel = Nu.small(31n, del, {==}, N.fits.le(31n, del, 276n, L.le([del, eb, kb, ea, ka], [L.F{L.P{L.P{L.V{1n}, L.V{2n}}, L.V{0n}}, L.P{L.V{3n}, L.V{4n}}}, L.F{L.V{3n}, L.C{253n}}, L.F{L.V{4n}, L.C{23n}}], L.V{0n}, L.C{276n}, (L.eq.le(L.Ev(L.P{L.P{L.V{1n}, L.V{2n}}, L.V{0n}}, [del, eb, kb, ea, ka]), L.Ev(L.P{L.V{3n}, L.V{4n}}, [del, eb, kb, ea, ka]), edel), (ma, (lka23, {==})))), {==})); +fan = Dg.fits.of(26n, Q.times2(da, ga), (%eda : Dg.Top(_, Q.times2(da, ga)); %K.add.comm(ka, da) : Dg.Top(_, Q.times2(da, ga)); Dg.top.times2(ka, da, ga, ta))); +fbn = Dg.fits.of(26n, Q.times2(db, gb), (%edb : Dg.Top(_, Q.times2(db, gb)); %K.add.comm(kb, db) : Dg.Top(_, Q.times2(db, gb)); Dg.top.times2(kb, db, gb, tb))); %Equal.sym(Word(27n), Sd.Word.resize(24n, 27n, N.from(24n, ga)), N.from(27n, ga), Ne.pad(24n, 27n, ga, fa, {==})) : {Fl.Float.sum(27n, Fl.Float.Real{sa, _, Vi.Low(ea)}, Fl.Float.Real.resize(24n, Fl.Float.Real{sb, N.from(24n, gb), Vi.Low(eb)}, 27n)) == Fl.Float.sum.signed(27n, Bool.xor(sa, sb), sa, sb, N.from(28n, Q.times2(da, ga)), N.from(28n, Dg.Lose(Ro.Least(del, 28n), Q.times2(db, gb))), qa) : Fl.Float.Real<28n>}; %Equal.sym(Word(27n), Sd.Word.resize(24n, 27n, N.from(24n, gb)), N.from(27n, gb), Ne.pad(24n, 27n, gb, fb, {==})) : {Fl.Float.sum(27n, Fl.Float.Real{sa, N.from(27n, ga), Vi.Low(ea)}, Fl.Float.Real{sb, _, Vi.Low(eb)}) == Fl.Float.sum.signed(27n, Bool.xor(sa, sb), sa, sb, N.from(28n, Q.times2(da, ga)), N.from(28n, Dg.Lose(Ro.Least(del, 28n), Q.times2(db, gb))), qa) : Fl.Float.Real<28n>}; %(L.eq([da, ka], [L.F{L.P{L.V{0n}, L.V{1n}}, L.C{26n}}], L.P{L.V{0n}, L.P{L.C{1n}, L.V{1n}}}, L.C{27n}, (eda, {==}))) : {Fl.Float.sum.of(27n, Fl.Float.normalize(_, 27n, sa, N.from(27n, ga), Vi.Low(ea)), Fl.Float.normalize(27n, 27n, sb, N.from(27n, gb), Vi.Low(eb))) == Fl.Float.sum.signed(27n, Bool.xor(sa, sb), sa, sb, N.from(28n, Q.times2(da, ga)), N.from(28n, Dg.Lose(Ro.Least(del, 28n), Q.times2(db, gb))), qa) : Fl.Float.Real<28n>}; %(L.eq([db, kb], [L.F{L.P{L.V{0n}, L.V{1n}}, L.C{26n}}], L.P{L.V{0n}, L.P{L.C{1n}, L.V{1n}}}, L.C{27n}, (edb, {==}))) : {Fl.Float.sum.of(27n, Fl.Float.normalize(Nat.add(da, 1n+ka), 27n, sa, N.from(27n, ga), Vi.Low(ea)), Fl.Float.normalize(_, 27n, sb, N.from(27n, gb), Vi.Low(eb))) == Fl.Float.sum.signed(27n, Bool.xor(sa, sb), sa, sb, N.from(28n, Q.times2(da, ga)), N.from(28n, Dg.Lose(Ro.Least(del, 28n), Q.times2(db, gb))), qa) : Fl.Float.Real<28n>}; %Equal.sym(Fl.Float.Real<27n>, Fl.Float.normalize(Nat.add(da, 1n+ka), 27n, sa, N.from(27n, ga), Vi.Low(ea)), Fl.Float.Real{sa, N.from(27n, Q.times2(da, ga)), qa}, na) : {Fl.Float.sum.of(27n, _, Fl.Float.normalize(Nat.add(db, 1n+kb), 27n, sb, N.from(27n, gb), Vi.Low(eb))) == Fl.Float.sum.signed(27n, Bool.xor(sa, sb), sa, sb, N.from(28n, Q.times2(da, ga)), N.from(28n, Dg.Lose(Ro.Least(del, 28n), Q.times2(db, gb))), qa) : Fl.Float.Real<28n>}; %Equal.sym(Fl.Float.Real<27n>, Fl.Float.normalize(Nat.add(db, 1n+kb), 27n, sb, N.from(27n, gb), Vi.Low(eb)), Fl.Float.Real{sb, N.from(27n, Q.times2(db, gb)), qb}, nb) : {Fl.Float.sum.of(27n, Fl.Float.Real{sa, N.from(27n, Q.times2(da, ga)), qa}, _) == Fl.Float.sum.signed(27n, Bool.xor(sa, sb), sa, sb, N.from(28n, Q.times2(da, ga)), N.from(28n, Dg.Lose(Ro.Least(del, 28n), Q.times2(db, gb))), qa) : Fl.Float.Real<28n>}; %Equal.sym(Bool, U32.is_ge(qa, qb), True{}, hge2) : {Bool.pick(Fl.Float.Real<28n>, _, Fl.Float.sum.align(27n, sa, N.from(27n, Q.times2(da, ga)), qa, sb, N.from(27n, Q.times2(db, gb)), qb), Fl.Float.sum.align(27n, sb, N.from(27n, Q.times2(db, gb)), qb, sa, N.from(27n, Q.times2(da, ga)), qa)) == Fl.Float.sum.signed(27n, Bool.xor(sa, sb), sa, sb, N.from(28n, Q.times2(da, ga)), N.from(28n, Dg.Lose(Ro.Least(del, 28n), Q.times2(db, gb))), qa) : Fl.Float.Real<28n>}; %Equal.sym(Word(28n), Sd.Word.resize(27n, 28n, N.from(27n, Q.times2(da, ga))), N.from(28n, Q.times2(da, ga)), Ne.pad(27n, 28n, Q.times2(da, ga), fan, {==})) : {Fl.Float.sum.signed(27n, Bool.xor(sa, sb), sa, sb, _, Fl.Float.shr_jam(U32.to_nat(U32.min(U32.sub(qa, qb), 28)), 28n, Sd.Word.resize(27n, 28n, N.from(27n, Q.times2(db, gb)))), qa) == Fl.Float.sum.signed(27n, Bool.xor(sa, sb), sa, sb, N.from(28n, Q.times2(da, ga)), N.from(28n, Dg.Lose(Ro.Least(del, 28n), Q.times2(db, gb))), qa) : Fl.Float.Real<28n>}; %Equal.sym(Word(28n), Sd.Word.resize(27n, 28n, N.from(27n, Q.times2(db, gb))), N.from(28n, Q.times2(db, gb)), Ne.pad(27n, 28n, Q.times2(db, gb), fbn, {==})) : {Fl.Float.sum.signed(27n, Bool.xor(sa, sb), sa, sb, N.from(28n, Q.times2(da, ga)), Fl.Float.shr_jam(U32.to_nat(U32.min(U32.sub(qa, qb), 28)), 28n, _), qa) == Fl.Float.sum.signed(27n, Bool.xor(sa, sb), sa, sb, N.from(28n, Q.times2(da, ga)), N.from(28n, Dg.Lose(Ro.Least(del, 28n), Q.times2(db, gb))), qa) : Fl.Float.Real<28n>}; %Equal.sym(U32, U32.sub(qa, qb), Gr.U(del), esub) : {Fl.Float.sum.signed(27n, Bool.xor(sa, sb), sa, sb, N.from(28n, Q.times2(da, ga)), Fl.Float.shr_jam(U32.to_nat(U32.min(_, 28)), 28n, N.from(28n, Q.times2(db, gb))), qa) == Fl.Float.sum.signed(27n, Bool.xor(sa, sb), sa, sb, N.from(28n, Q.times2(da, ga)), N.from(28n, Dg.Lose(Ro.Least(del, 28n), Q.times2(db, gb))), qa) : Fl.Float.Real<28n>}; %Equal.sym(Nat, U32.to_nat(U32.min(Gr.U(del), 28)), Ro.Least(del, 28n), (%Equal.sym(Bool, U32.is_lt(Gr.U(del), 28), Nat.is_lt(del, 28n), Nu.lt(del, 28n, fdel, {==})) : {U32.to_nat(Bool.pick(U32, _, Gr.U(del), 28)) == Ro.Least(del, 28n) : Nat}; By.bool(Nat.is_lt(del, 28n), b2 => {U32.to_nat(Bool.pick(U32, b2, Gr.U(del), 28)) == Bool.pick(Nat, b2, del, 28n) : Nat}, Nu.to(del, fdel), {==}))) : {Fl.Float.sum.signed(27n, Bool.xor(sa, sb), sa, sb, N.from(28n, Q.times2(da, ga)), Fl.Float.shr_jam(_, 28n, N.from(28n, Q.times2(db, gb))), qa) == Fl.Float.sum.signed(27n, Bool.xor(sa, sb), sa, sb, N.from(28n, Q.times2(da, ga)), N.from(28n, Dg.Lose(Ro.Least(del, 28n), Q.times2(db, gb))), qa) : Fl.Float.Real<28n>}; %Equal.sym(Word(28n), Fl.Float.shr_jam(Ro.Least(del, 28n), 28n, N.from(28n, Q.times2(db, gb))), N.from(28n, Dg.Lose(Ro.Least(del, 28n), Q.times2(db, gb))), Ne.lose.word(Ro.Least(del, 28n), 27n, Q.times2(db, gb), N.fits.more(27n, 1n, Q.times2(db, gb), fbn))) : {Fl.Float.sum.signed(27n, Bool.xor(sa, sb), sa, sb, N.from(28n, Q.times2(da, ga)), _, qa) == Fl.Float.sum.signed(27n, Bool.xor(sa, sb), sa, sb, N.from(28n, Q.times2(da, ga)), N.from(28n, Dg.Lose(Ro.Least(del, 28n), Q.times2(db, gb))), qa) : Fl.Float.Real<28n>}; {==})) : {Fin.nat(sa, Bool.xor(sa, sb), ea, Q.times2(6n, ga), Dg.Lose(Ro.Least(Nat.sub(ea, eb), 31n), Q.times2(6n, gb))) == Mt.Out(28n, Fl.Float.Class.num{_}) : U32}; By.nat(ea, ea3 => @+ma2: L.Le(ea3, 253n) -> @+fulla3: {Bool.or(Nat.is_eq(ea3, 0n), Nat.is_eq(Q.halved(23n, ga), 1n)) == True{} : Bool} -> @+le3: L.Le(Cl.Size(eb, gb), Cl.Size(ea3, ga)) -> {Fin.nat(sa, Bool.xor(sa, sb), ea3, Q.times2(6n, ga), Dg.Lose(Ro.Least(Nat.sub(ea3, eb), 31n), Q.times2(6n, gb))) == Mt.Out(28n, Fl.Float.Class.num{Fl.Float.sum.signed(27n, Bool.xor(sa, sb), sa, sb, N.from(28n, Q.times2(Nat.sub(26n, ka), ga)), N.from(28n, Dg.Lose(Ro.Least(Nat.sub(Nat.add(ea3, ka), Nat.add(eb, kb)), 28n), Q.times2(Nat.sub(26n, kb), gb))), U32.sub(Vi.Low(ea3), Gr.U(Nat.sub(26n, ka))))}) : U32}, +ma2 => +fulla3 => +le3 => (+leb3 = size.eb.le(0n, ga, eb, gb, fa, fullb, le3); +ez2 = K.le.zero(eb, leb3); %Equal.sym(Nat, eb, 0n, ez2) : {Fin.nat(sa, Bool.xor(sa, sb), 0n, Q.times2(6n, ga), Dg.Lose(Ro.Least(Nat.sub(0n, _), 31n), Q.times2(6n, gb))) == Mt.Out(28n, Fl.Float.Class.num{Fl.Float.sum.signed(27n, Bool.xor(sa, sb), sa, sb, N.from(28n, Q.times2(Nat.sub(26n, ka), ga)), N.from(28n, Dg.Lose(Ro.Least(Nat.sub(ka, Nat.add(_, kb)), 28n), Q.times2(Nat.sub(26n, kb), gb))), U32.sub(Vi.Low(0n), Gr.U(Nat.sub(26n, ka))))}) : U32}; pure.nn.zero(sa, ga, ka, sb, gb, kb, fa, fb, ta, tb, lka23, lkb23, size.same.gb(0n, ga, gb, (%ez2 : L.Le(Cl.Size(_, gb), Cl.Size(0n, ga)); le3)))), +pa2 => +ma2 => +fulla3 => +le3 => (+leb3 = size.eb.le(1n+pa2, ga, eb, gb, fa, fullb, le3); +t232 = num.high(1n+pa2, ga, fulla3, K.le.of_zero(pa2)); +eka2 = Dg.top.same(ka, 23n, ga, ta, t232); %Equal.sym(Nat, ka, 23n, eka2) : {Fin.nat(sa, Bool.xor(sa, sb), 1n+pa2, Q.times2(6n, ga), Dg.Lose(Ro.Least(Nat.sub(1n+pa2, eb), 31n), Q.times2(6n, gb))) == Mt.Out(28n, Fl.Float.Class.num{Fl.Float.sum.signed(27n, Bool.xor(sa, sb), sa, sb, N.from(28n, Q.times2(Nat.sub(26n, _), ga)), N.from(28n, Dg.Lose(Ro.Least(Nat.sub(Nat.add(1n+pa2, _), Nat.add(eb, kb)), 28n), Q.times2(Nat.sub(26n, kb), gb))), U32.sub(Vi.Low(1n+pa2), Gr.U(Nat.sub(26n, _))))}) : U32}; pure.nn.pos.d(Nat.sub(1n+pa2, eb), sa, 1n+pa2, ga, sb, eb, gb, kb, fa, fb, ma2, t232, tb, lkb23, leb3, le3, {==})))(ma)(fulla)(le))))); \{}}; \{}} : @+ha2: Vi.Number<a, sa, ea, ga> -> @+hb2: Vi.Number<b, sb, eb, gb> -> {Add.fin(a, b) == Mt.Out(28n, Fl.Float.add.class(24n, Cl.Class(Me.Word.of(a)), Cl.Class(Me.Word.of(b)))) : U32}}(ha, hb)
    case Vi.View.inf{sb, hb}:
      +hge = {(%Equal.sym(U32, b, U32{Fi.Inf(sb)}, hb) : {U32.is_lt(Vi.Abs(_), 2139095040) == False{} : Bool}; %Equal.sym(U32, Vi.Abs(U32{Fi.Inf(sb)}), 2139095040, inf.abs(sb)) : {U32.is_lt(_, 2139095040) == False{} : Bool}; {==}) : {U32.is_lt(Vi.Abs(b), 2139095040) == False{} : Bool}}
      fin.not.big({Add.fin(a, b) == U32{F32.Float32.add(Me.Word.of(a), Me.Word.of(b))} : U32}, a, b, hlt, hge, hord)
    case Vi.View.nan{_, _, hmore}:
      fin.not.big({Add.fin(a, b) == U32{F32.Float32.add(Me.Word.of(a), Me.Word.of(b))} : U32}, a, b, hlt, Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), U32.cmp(Vi.Abs(b), 2139095040), GT{}, hmore), hord)

def pure.ord(+a: U32, +b: U32, +hord: {U32.is_lt(Vi.Abs(a), Vi.Abs(b)) == False{} : Bool}) ->
  {Add.ord(a, b) == U32{F32.Float32.add(Me.Word.of(a), Me.Word.of(b))} : U32}:
  {\{Vi.View.nan: +ca => hca => +hmore => (+hnlt = Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), U32.cmp(Vi.Abs(a), 2139095040), GT{}, hmore); %Equal.sym(Bool, U32.is_lt(Vi.Abs(a), 2139095040), False{}, hnlt) : {Bool.pick(U32, _, Add.fin(a, b), Add.big(a, b)) == U32{F32.Float32.add(Me.Word.of(a), Me.Word.of(b))} : U32}; %Equal.sym(Fl.Float.Class<24n>, Cl.Class(Me.Word.of(a)), Fl.Float.Class.nan{ca}, hca) : {Add.big(a, b) == Mt.Out(28n, Fl.Float.add.class(24n, _, Cl.Class(Me.Word.of(b)))) : U32}; %Equal.sym(U32, Mt.Out(28n, Fl.Float.add.class(24n, Fl.Float.Class.nan{ca}, Cl.Class(Me.Word.of(b)))), 2143289344, {\{Fl.Float.Class.nan: _ => {==}; \{Fl.Float.Class.inf: _ => {==}; \{Fl.Float.Class.zero: _ => {==}; \{Fl.Float.Class.num: _ => {==}; \{}}}}} : @b2: Fl.Float.Class<24n> -> {Mt.Out(28n, Fl.Float.add.class(24n, Fl.Float.Class.nan{ca}, b2)) == 2143289344 : U32}}(Cl.Class(Me.Word.of(b)))) : {Add.big(a, b) == _ : U32}; %Equal.sym(Bool, U32.is_lt(2139095040, Vi.Abs(a)), True{}, cmp.gt.lt(Vi.Abs(a), 2139095040, hmore)) : {Bool.pick(U32, U32.is_ne(U32.or(Me.Bit(_), U32.and(Me.Bit(U32.is_eq(Vi.Abs(b), 2139095040)), Me.Bit(U32.is_ne(a, b)))), 0), 2143289344, Ro.Round(Vi.Sig(a), 1000, 1)) == 2143289344 : U32}; %Equal.sym(Bool, U32.is_ne(U32.or(1, U32.and(Me.Bit(U32.is_eq(Vi.Abs(b), 2139095040)), Me.Bit(U32.is_ne(a, b)))), 0), True{}, {\{U32: \{WCon: _ => t => or.nz.fin(Word.cmp(31n, Word.or(31n, Word.zero(31n), t), Word.zero(31n))); \{}}; \{}} : @x22: U32 -> {U32.is_ne(U32.or(1, x22), 0) == True{} : Bool}}(U32.and(Me.Bit(U32.is_eq(Vi.Abs(b), 2139095040)), Me.Bit(U32.is_ne(a, b))))) : {Bool.pick(U32, _, 2143289344, Ro.Round(Vi.Sig(a), 1000, 1)) == 2143289344 : U32}; {==}); \{Vi.View.inf: +sa => +ha => (%Equal.sym(U32, a, U32{Fi.Inf(sa)}, ha) : {Add.ord(_, b) == U32{F32.Float32.add(Me.Word.of(_), Me.Word.of(b))} : U32}; %Equal.sym(U32, Vi.Abs(U32{Fi.Inf(sa)}), 2139095040, inf.abs(sa)) : {Bool.pick(U32, U32.is_lt(_, 2139095040), Add.fin(U32{Fi.Inf(sa)}, b), Add.big(U32{Fi.Inf(sa)}, b)) == U32{F32.Float32.add(Fi.Inf(sa), Me.Word.of(b))} : U32}; %Equal.sym(Fl.Float.Class<24n>, Cl.Class(Fi.Inf(sa)), Fl.Float.Class.inf{sa}, By.bool(sa, s => {Cl.Class(Fi.Inf(s)) == Fl.Float.Class.inf{s} : Fl.Float.Class<24n>}, {==}, {==})) : {Add.big(U32{Fi.Inf(sa)}, b) == Mt.Out(28n, Fl.Float.add.class(24n, _, Cl.Class(Me.Word.of(b)))) : U32}; %Equal.sym(U32, Vi.Abs(U32{Fi.Inf(sa)}), 2139095040, inf.abs(sa)) : {Bool.pick(U32, U32.is_ne(U32.or(Me.Bit(U32.is_lt(2139095040, _)), U32.and(Me.Bit(U32.is_eq(Vi.Abs(b), 2139095040)), Me.Bit(U32.is_ne(U32{Fi.Inf(sa)}, b)))), 0), 2143289344, Ro.Round(Vi.Sig(U32{Fi.Inf(sa)}), 1000, 1)) == Mt.Out(28n, Fl.Float.add.class(24n, Fl.Float.Class.inf{sa}, Cl.Class(Me.Word.of(b)))) : U32}; %Equal.sym(U32, Vi.Sig(U32{Fi.Inf(sa)}), Ro.Sign(sa), By.bool(sa, s2 => {Vi.Sig(U32{Fi.Inf(s2)}) == Ro.Sign(s2) : U32}, {==}, {==})) : {Bool.pick(U32, U32.is_ne(U32.or(0, U32.and(Me.Bit(U32.is_eq(Vi.Abs(b), 2139095040)), Me.Bit(U32.is_ne(U32{Fi.Inf(sa)}, b)))), 0), 2143289344, Ro.Round(_, 1000, 1)) == Mt.Out(28n, Fl.Float.add.class(24n, Fl.Float.Class.inf{sa}, Cl.Class(Me.Word.of(b)))) : U32}; %Equal.sym(U32, Ro.Round(Ro.Sign(sa), 1000, 1), U32{Fi.Inf(sa)}, By.bool(sa, s3 => {Ro.Round(Ro.Sign(s3), 1000, 1) == U32{Fi.Inf(s3)} : U32}, {==}, {==})) : {Bool.pick(U32, U32.is_ne(U32.or(0, U32.and(Me.Bit(U32.is_eq(Vi.Abs(b), 2139095040)), Me.Bit(U32.is_ne(U32{Fi.Inf(sa)}, b)))), 0), 2143289344, _) == Mt.Out(28n, Fl.Float.add.class(24n, Fl.Float.Class.inf{sa}, Cl.Class(Me.Word.of(b)))) : U32}; {\{Vi.View.zero: sb => hb => (%Equal.sym(U32, b, Ro.Sign(sb), hb) : {Bool.pick(U32, U32.is_ne(U32.or(0, U32.and(Me.Bit(U32.is_eq(Vi.Abs(_), 2139095040)), Me.Bit(U32.is_ne(U32{Fi.Inf(sa)}, _)))), 0), 2143289344, U32{Fi.Inf(sa)}) == Mt.Out(28n, Fl.Float.add.class(24n, Fl.Float.Class.inf{sa}, Cl.Class(Me.Word.of(_)))) : U32}; {\{True: \{True: {==}; \{False: {==}; \{}}}; \{False: \{True: {==}; \{False: {==}; \{}}}; \{}}} : @sa3: Bool -> @sb2: Bool -> {Bool.pick(U32, U32.is_ne(U32.or(0, U32.and(Me.Bit(U32.is_eq(Vi.Abs(Ro.Sign(sb2)), 2139095040)), Me.Bit(U32.is_ne(U32{Fi.Inf(sa3)}, Ro.Sign(sb2))))), 0), 2143289344, U32{Fi.Inf(sa3)}) == Mt.Out(28n, Fl.Float.add.class(24n, Fl.Float.Class.inf{sa3}, Cl.Class(Me.Word.of(Ro.Sign(sb2))))) : U32}}(sa, sb)); \{Vi.View.inf: sb => hb => (%Equal.sym(U32, b, U32{Fi.Inf(sb)}, hb) : {Bool.pick(U32, U32.is_ne(U32.or(0, U32.and(Me.Bit(U32.is_eq(Vi.Abs(_), 2139095040)), Me.Bit(U32.is_ne(U32{Fi.Inf(sa)}, _)))), 0), 2143289344, U32{Fi.Inf(sa)}) == Mt.Out(28n, Fl.Float.add.class(24n, Fl.Float.Class.inf{sa}, Cl.Class(Me.Word.of(_)))) : U32}; {\{True: \{True: {==}; \{False: {==}; \{}}}; \{False: \{True: {==}; \{False: {==}; \{}}}; \{}}} : @sa4: Bool -> @sb3: Bool -> {Bool.pick(U32, U32.is_ne(U32.or(0, U32.and(Me.Bit(U32.is_eq(Vi.Abs(U32{Fi.Inf(sb3)}), 2139095040)), Me.Bit(U32.is_ne(U32{Fi.Inf(sa4)}, U32{Fi.Inf(sb3)})))), 0), 2143289344, U32{Fi.Inf(sa4)}) == Mt.Out(28n, Fl.Float.add.class(24n, Fl.Float.Class.inf{sa4}, Cl.Class(Me.Word.of(U32{Fi.Inf(sb3)})))) : U32}}(sa, sb)); \{Vi.View.nan: _ => _ => hmore2 => (+hlt2 = cmp.gt.lt(Vi.Abs(b), 2139095040, hmore2); +hcon = {(%inf.abs(sa) : {U32.is_lt(_, Vi.Abs(b)) == False{} : Bool}; (%ha : {U32.is_lt(Vi.Abs(_), Vi.Abs(b)) == False{} : Bool}; hord)) : {U32.is_lt(2139095040, Vi.Abs(b)) == False{} : Bool}}; K.ft({Bool.pick(U32, U32.is_ne(U32.or(0, U32.and(Me.Bit(U32.is_eq(Vi.Abs(b), 2139095040)), Me.Bit(U32.is_ne(U32{Fi.Inf(sa)}, b)))), 0), 2143289344, U32{Fi.Inf(sa)}) == Mt.Out(28n, Fl.Float.add.class(24n, Fl.Float.Class.inf{sa}, Cl.Class(Me.Word.of(b)))) : U32}, Equal.trans(Bool, True{}, U32.is_lt(2139095040, Vi.Abs(b)), False{}, Equal.sym(Bool, U32.is_lt(2139095040, Vi.Abs(b)), True{}, hlt2), hcon))); \{Vi.View.number: sb => eb => gb => \{Vi.Number: _ => hcb => _ => _ => _ => _ => _ => _ => _ => hless => (%Equal.sym(Fl.Float.Class<24n>, Cl.Class(Me.Word.of(b)), Mt.Num(23n, sb, gb, Vi.Low(eb)), hcb) : {Bool.pick(U32, U32.is_ne(U32.or(0, U32.and(Me.Bit(U32.is_eq(Vi.Abs(b), 2139095040)), Me.Bit(U32.is_ne(U32{Fi.Inf(sa)}, b)))), 0), 2143289344, U32{Fi.Inf(sa)}) == Mt.Out(28n, Fl.Float.add.class(24n, Fl.Float.Class.inf{sa}, _)) : U32}; %Equal.sym(Cmp, U32.cmp(Vi.Abs(b), 2139095040), LT{}, hless) : {Bool.pick(U32, U32.is_ne(U32.or(0, U32.and(Me.Bit(Cmp.is_eq(_)), Me.Bit(U32.is_ne(U32{Fi.Inf(sa)}, b)))), 0), 2143289344, U32{Fi.Inf(sa)}) == Mt.Out(28n, Fl.Float.Class.inf{sa}) : U32}; %Equal.sym(U32, U32.and(0, Me.Bit(U32.is_ne(U32{Fi.Inf(sa)}, b))), 0, {\{U32: +w => Equal.cong(Word(32n), U32, v => U32{v}, Word.and(32n, Word.zero(32n), w), Word.zero(32n), zero.and.w(32n, w)); \{}} : @x2: U32 -> {U32.and(0, x2) == 0 : U32}}(Me.Bit(U32.is_ne(U32{Fi.Inf(sa)}, b)))) : {Bool.pick(U32, U32.is_ne(U32.or(0, _), 0), 2143289344, U32{Fi.Inf(sa)}) == Mt.Out(28n, Fl.Float.Class.inf{sa}) : U32}; By.bool(sa, sa2 => {U32{Fi.Inf(sa2)} == Mt.Out(28n, Fl.Float.Class.inf{sa2}) : U32}, {==}, {==})); \{}}; \{}}}}} : @vb2: Vi.View<b> -> {Bool.pick(U32, U32.is_ne(U32.or(0, U32.and(Me.Bit(U32.is_eq(Vi.Abs(b), 2139095040)), Me.Bit(U32.is_ne(U32{Fi.Inf(sa)}, b)))), 0), 2143289344, U32{Fi.Inf(sa)}) == Mt.Out(28n, Fl.Float.add.class(24n, Fl.Float.Class.inf{sa}, Cl.Class(Me.Word.of(b)))) : U32}}(Vi.view(b))); \{Vi.View.zero: +sa => +ha => (%Equal.sym(U32, a, Ro.Sign(sa), ha) : {Add.ord(_, b) == U32{F32.Float32.add(Me.Word.of(_), Me.Word.of(b))} : U32}; +hord2 = {(%ha : {U32.is_lt(Vi.Abs(_), Vi.Abs(b)) == False{} : Bool}; hord) : {U32.is_lt(Vi.Abs(Ro.Sign(sa)), Vi.Abs(b)) == False{} : Bool}}; +hlt = {(%Equal.sym(U32, Vi.Abs(Ro.Sign(sa)), 0, zero.abs(sa)) : {U32.is_lt(_, 2139095040) == True{} : Bool}; {==}) : {U32.is_lt(Vi.Abs(Ro.Sign(sa)), 2139095040) == True{} : Bool}}; %Equal.sym(Bool, U32.is_lt(Vi.Abs(Ro.Sign(sa)), 2139095040), True{}, hlt) : {Bool.pick(U32, _, Add.fin(Ro.Sign(sa), b), Add.big(Ro.Sign(sa), b)) == U32{F32.Float32.add(Me.Word.of(Ro.Sign(sa)), Me.Word.of(b))} : U32}; {\{Vi.View.zero: sb4 => hb2 => (%Equal.sym(U32, b, Ro.Sign(sb4), hb2) : {Add.fin(Ro.Sign(sa), _) == U32{F32.Float32.add(Me.Word.of(Ro.Sign(sa)), Me.Word.of(_))} : U32}; {\{True: \{True: {==}; \{False: {==}; \{}}}; \{False: \{True: {==}; \{False: {==}; \{}}}; \{}}} : @sa22: Bool -> @sb22: Bool -> {Add.fin(Ro.Sign(sa22), Ro.Sign(sb22)) == Mt.Out(28n, Fl.Float.add.class(24n, Cl.Class(Me.Word.of(Ro.Sign(sa22))), Cl.Class(Me.Word.of(Ro.Sign(sb22))))) : U32}}(sa, sb4)); \{Vi.View.number: +sb4 => +eb2 => +gb2 => \{Vi.Number: +szb => _ => _ => _ => +allb => +someb => _ => _ => _ => _ => (+h1 = {(%Equal.sym(U32, b, Vi.X(sb4, Cl.Size(eb2, gb2)), szb) : {Vi.Abs(_) == Gr.U(Cl.Size(eb2, gb2)) : U32}; Vi.abs(sb4, Cl.Size(eb2, gb2), allb)) : {Vi.Abs(b) == Gr.U(Cl.Size(eb2, gb2)) : U32}}; +h2 = {(%h1 : {U32.is_lt(0, _) == False{} : Bool}; %zero.abs(sa) : {U32.is_lt(_, Vi.Abs(b)) == False{} : Bool}; hord2) : {U32.is_lt(0, Gr.U(Cl.Size(eb2, gb2))) == False{} : Bool}}; +hl = L.le([Cl.Size(eb2, gb2), gb2], [L.F{L.C{1n}, L.V{1n}}, L.F{L.V{1n}, L.V{0n}}], L.C{1n}, L.V{0n}, (pos.lt.zero(gb2, someb), (Dv.le.right(Q.times2(23n, eb2), gb2), {==}))); +ht = Nu.lt.yes(0n, Cl.Size(eb2, gb2), {==}, Nu.small(31n, Cl.Size(eb2, gb2), {==}, allb), hl); K.ft({Add.fin(Ro.Sign(sa), b) == U32{F32.Float32.add(Me.Word.of(Ro.Sign(sa)), Me.Word.of(b))} : U32}, Equal.trans(Bool, True{}, U32.is_lt(0, Gr.U(Cl.Size(eb2, gb2))), False{}, Equal.sym(Bool, U32.is_lt(0, Gr.U(Cl.Size(eb2, gb2))), True{}, ht), h2))); \{}}; \{Vi.View.inf: sb4 => hb2 => (+hge = {(%Equal.sym(U32, b, U32{Fi.Inf(sb4)}, hb2) : {U32.is_lt(Vi.Abs(_), 2139095040) == False{} : Bool}; %Equal.sym(U32, Vi.Abs(U32{Fi.Inf(sb4)}), 2139095040, inf.abs(sb4)) : {U32.is_lt(_, 2139095040) == False{} : Bool}; {==}) : {U32.is_lt(Vi.Abs(b), 2139095040) == False{} : Bool}}; fin.not.big({Add.fin(Ro.Sign(sa), b) == U32{F32.Float32.add(Me.Word.of(Ro.Sign(sa)), Me.Word.of(b))} : U32}, Ro.Sign(sa), b, hlt, hge, hord2)); \{Vi.View.nan: _ => _ => hmore3 => fin.not.big({Add.fin(Ro.Sign(sa), b) == U32{F32.Float32.add(Me.Word.of(Ro.Sign(sa)), Me.Word.of(b))} : U32}, Ro.Sign(sa), b, hlt, Equal.cong(Cmp, Bool, c2 => Cmp.is_lt(c2), U32.cmp(Vi.Abs(b), 2139095040), GT{}, hmore3), hord2); \{}}}}} : @vb3: Vi.View<b> -> {Add.fin(Ro.Sign(sa), b) == U32{F32.Float32.add(Me.Word.of(Ro.Sign(sa)), Me.Word.of(b))} : U32}}(Vi.view(b))); \{Vi.View.number: +sa => +ea => +ga => +ha => (+hlt = {\{Vi.Number: _ => _ => _ => _ => _ => _ => _ => _ => _ => hless2 => (%Equal.sym(Cmp, U32.cmp(Vi.Abs(a), 2139095040), LT{}, hless2) : {Cmp.is_lt(_) == True{} : Bool}; {==}); \{}} : @h3: Vi.Number<a, sa, ea, ga> -> {U32.is_lt(Vi.Abs(a), 2139095040) == True{} : Bool}}(ha); %Equal.sym(Bool, U32.is_lt(Vi.Abs(a), 2139095040), True{}, hlt) : {Bool.pick(U32, _, Add.fin(a, b), Add.big(a, b)) == U32{F32.Float32.add(Me.Word.of(a), Me.Word.of(b))} : U32}; pure.ord.num(a, sa, ea, ga, ha, b, Vi.view(b), hlt, hord)); \{}}}}} : @va2: Vi.View<a> -> {Add.ord(a, b) == U32{F32.Float32.add(Me.Word.of(a), Me.Word.of(b))} : U32}}(Vi.view(a))

# Pure theorem: Add matches Float32.add
# -------------------------------------

def pick.bit.false(+y: U32, +x: U32) -> {Me.Pick(Me.Bit(False{}), y, x) == x : U32}:
  {==}

def pick.bit.true(+y: U32, +x: U32) -> {Me.Pick(Me.Bit(True{}), y, x) == y : U32}:
  {==}

def pure.add(+x: U32, +y: U32) -> {Add(x, y) == U32{F32.Float32.add(Me.Word.of(x), Me.Word.of(y))} : U32}:
  %Equal.sym(Bool, U32.is_lt(O.Left(x, 1n), O.Left(y, 1n)), U32.is_lt(Vi.Abs(x), Vi.Abs(y)), {\{U32: +wx => \{U32: +wy => (%W.cat.eta(31n, 1n, wx) : {U32.is_lt(O.Left(U32{_}, 1n), O.Left(U32{wy}, 1n)) == U32.is_lt(Vi.Abs(U32{_}), Vi.Abs(U32{wy})) : Bool}; %W.cat.eta(31n, 1n, wy) : {U32.is_lt(O.Left(U32{W.cat(31n, 1n, Sd.Word.low(31n, 1n, wx), Sd.Word.high(31n, 1n, wx))}, 1n), O.Left(U32{_}, 1n)) == U32.is_lt(Vi.Abs(U32{W.cat(31n, 1n, Sd.Word.low(31n, 1n, wx), Sd.Word.high(31n, 1n, wx))}), Vi.Abs(U32{_})) : Bool}; shl1.cmp.hi(Sd.Word.low(31n, 1n, wx), Sd.Word.high(31n, 1n, wx), Sd.Word.low(31n, 1n, wy), Sd.Word.high(31n, 1n, wy))); \{}}; \{}} : @x2: U32 -> @y2: U32 -> {U32.is_lt(O.Left(x2, 1n), O.Left(y2, 1n)) == U32.is_lt(Vi.Abs(x2), Vi.Abs(y2)) : Bool}}(x, y)) :
    {Add.ord(Me.Pick(Me.Bit(_), y, x), Me.Pick(Me.Bit(_), x, y)) == U32{F32.Float32.add(Me.Word.of(x), Me.Word.of(y))} : U32}
  By.bool.of(U32.is_lt(Vi.Abs(x), Vi.Abs(y)), sw => {Add.ord(Me.Pick(Me.Bit(sw), y, x), Me.Pick(Me.Bit(sw), x, y)) == U32{F32.Float32.add(Me.Word.of(x), Me.Word.of(y))} : U32}, +hsw => (%Equal.sym(U32, Me.Pick(Me.Bit(True{}), y, x), y, pick.bit.true(y, x)) : {Add.ord(_, Me.Pick(Me.Bit(True{}), x, y)) == U32{F32.Float32.add(Me.Word.of(x), Me.Word.of(y))} : U32}; %Equal.sym(U32, Me.Pick(Me.Bit(True{}), x, y), x, pick.bit.true(x, y)) : {Add.ord(y, _) == U32{F32.Float32.add(Me.Word.of(x), Me.Word.of(y))} : U32}; Equal.trans(U32, Add.ord(y, x), U32{F32.Float32.add(Me.Word.of(y), Me.Word.of(x))}, U32{F32.Float32.add(Me.Word.of(x), Me.Word.of(y))}, pure.ord(y, x, Q.lt.not(Vi.Abs(x), Vi.Abs(y), hsw)), class.add.comm(Cl.Class(Me.Word.of(y)), Cl.Class(Me.Word.of(x))))), +hsw => (%Equal.sym(U32, Me.Pick(Me.Bit(False{}), y, x), x, pick.bit.false(y, x)) : {Add.ord(_, Me.Pick(Me.Bit(False{}), x, y)) == U32{F32.Float32.add(Me.Word.of(x), Me.Word.of(y))} : U32}; %Equal.sym(U32, Me.Pick(Me.Bit(False{}), x, y), y, pick.bit.false(x, y)) : {Add.ord(x, _) == U32{F32.Float32.add(Me.Word.of(x), Me.Word.of(y))} : U32}; pure.ord(x, y, hsw)))

# Laws
# ----

def run.body(+o: St.Frame, +m: Mm.Buffers, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32,
  +c: U32, +hc: {St.Frame.code(o) == c : U32}, +r: U32, +e: {Add(x1, U32.xor(y1, O.Left(Me.Bit(U32.is_eq(c, 72)), 31n))) == r : U32}) ->
  St.Ends(o, m, r, R.Run(Ma.Let(Ma.YL(), Ma.Xor(Ma.Y(), Ma.Shl(Ma.Eq(Ma.V(Ma.Code()), Ma.K(72)), 31)), Ma.Float.add()), 0, 0, St.V(o, x1, x2, y1, y2, x1, u, w, fs, fe, fm), m)):
  +sw = Me.Bit(U32.is_lt(O.Left(x1, 1n), O.Left(U32.xor(y1, O.Left(Me.Bit(U32.is_eq(St.Frame.code(o), 72)), 31n)), 1n)))
  run.ord(o, m, Me.Pick(sw, U32.xor(y1, O.Left(Me.Bit(U32.is_eq(St.Frame.code(o), 72)), 31n)), x1), x2, Me.Pick(sw, x1, U32.xor(y1, O.Left(Me.Bit(U32.is_eq(St.Frame.code(o), 72)), 31n))), y2, x1, sw, x1, fe, fm, r, (%Equal.sym(U32, St.Frame.code(o), c, hc) : {Add(x1, U32.xor(y1, O.Left(Me.Bit(U32.is_eq(_, 72)), 31n))) == r : U32}; e))

# LAW: add gives Float32.add
def add() -> Lw.Law(F32.Flo.add{}):
  Fls.turn(F32.Flo.add{}, +o => +m => +x1 => +x2 => +y1 => +y2 => +u => +w => +fs => +fe => +fm => hc =>
    run.body(o, m, x1, x2, y1, y2, u, w, fs, fe, fm, 71, hc, Lw.Bits(F32.Flo.add{}, x1, y1), (%Equal.sym(U32, O.Left(Me.Bit(U32.is_eq(71, 72)), 31n), 0, {==}) : {Add(x1, U32.xor(y1, _)) == Lw.Bits(F32.Flo.add{}, x1, y1) : U32}; %Equal.sym(U32, U32.xor(y1, 0), y1, {\{U32: +w2 => Equal.cong(Word(32n), U32, v => U32{v}, Word.xor(32n, w2, Word.zero(32n)), w2, xor.zero.w(32n, w2)); \{}} : @x22: U32 -> {U32.xor(x22, 0) == x22 : U32}}(y1)) : {Add(x1, _) == Lw.Bits(F32.Flo.add{}, x1, y1) : U32}; Equal.trans(U32, Add(x1, y1), U32{F32.Float32.add(Me.Word.of(x1), Me.Word.of(y1))}, Lw.Bits(F32.Flo.add{}, x1, y1), pure.add(x1, y1), {==}))))

# LAW: sub gives Float32.sub
def sub() -> Lw.Law(F32.Flo.sub{}):
  Fls.turn(F32.Flo.sub{}, +o => +m => +x1 => +x2 => +y1 => +y2 => +u => +w => +fs => +fe => +fm => hc =>
    run.body(o, m, x1, x2, y1, y2, u, w, fs, fe, fm, 72, hc, Lw.Bits(F32.Flo.sub{}, x1, y1), (%Equal.sym(U32, O.Left(Me.Bit(U32.is_eq(72, 72)), 31n), 2147483648, {==}) : {Add(x1, U32.xor(y1, _)) == Lw.Bits(F32.Flo.sub{}, x1, y1) : U32}; Equal.trans(U32, Add(x1, U32.xor(y1, 2147483648)), U32{F32.Float32.add(Me.Word.of(x1), Me.Word.of(U32.xor(y1, 2147483648)))}, Lw.Bits(F32.Flo.sub{}, x1, y1), pure.add(x1, U32.xor(y1, 2147483648)), (%Equal.sym(Word(32n), Me.Word.of(U32.xor(y1, 2147483648)), Fl.Float.neg(23n, 8n, Me.Word.of(y1)), {\{U32: +w2 => (%W.cat.eta(23n, 9n, w2) : {Word.xor(32n, _, W.cat(31n, 1n, Word.zero(31n), WCon{True{}, WNil{}})) == Fl.Float.neg(23n, 8n, _) : Word(32n)}; %W.cat.eta(8n, 1n, Sd.Word.high(23n, 9n, w2)) : {Word.xor(32n, W.cat(23n, 9n, Sd.Word.low(23n, 9n, w2), _), W.cat(31n, 1n, Word.zero(31n), WCon{True{}, WNil{}})) == Fl.Float.neg(23n, 8n, W.cat(23n, 9n, Sd.Word.low(23n, 9n, w2), _)) : Word(32n)}; neg.sign(Sd.Word.high(8n, 1n, Sd.Word.high(23n, 9n, w2)), Sd.Word.low(23n, 9n, w2), Sd.Word.low(8n, 1n, Sd.Word.high(23n, 9n, w2)))); \{}} : @y22: U32 -> {Me.Word.of(U32.xor(y22, 2147483648)) == Fl.Float.neg(23n, 8n, Me.Word.of(y22)) : Word(32n)}}(y1)) : {U32{F32.Float32.add(Me.Word.of(x1), _)} == Lw.Bits(F32.Flo.sub{}, x1, y1) : U32}; {==})))))
