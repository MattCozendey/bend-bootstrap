import Base
import ../../../../../Shared/shared.bend as Sd
import ../../../../../Shared/num/float.bend as Fl
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Shared/proofs/num.bend as N
import ../../../../../Shared/proofs/numop.bend as Q
import ../../../../../Shared/proofs/word.bend as W
import ../../../../../Shared/proofs/double.bend as D
import ../../../../../Shared/proofs/sums.bend as Su
import ../../../../../Shared/proofs/lin.bend as Li
import ../../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../../Shared/proofs/bools.bend as Bo
import ../../../Model/shared/memory.bend as Mm
import ../../../Shader/impl.bend as Sh
import ../../../Shader/proofs/meaning.bend as Me
import ../../impl.bend as Ma
import ../run.bend as R
import ../operand.bend as O
import ../words.bend as Wo
import ./digits.bend as Dg
import ./numbers.bend as Nu
import ./nearest.bend as Ne
import ./finish.bend as Fi
import ./length.bend as Le
import ./round.bend as Ro
import ./rounded.bend as Rd
import ./class.bend as Cl
import ./view.bend as Vi
import ./state.bend as St
import ./rround.bend as Rr
import ../../../../../Shared/proofs/nums.bend as Nms

# Shared helpers and runtime combinators for float operations
# ===========================================================

# Pure model helpers for mul / div
# --------------------------------

def Sign.xor(+x: U32, +y: U32) -> U32:
  U32.and(U32.xor(x, y), 2147483648)

def Is.nan(+ax: U32, +ay: U32) -> U32:
  U32.or(Me.Bit(U32.is_lt(2139095040, ax)),
    U32.or(Me.Bit(U32.is_lt(2139095040, ay)),
      U32.or(U32.and(Me.Bit(U32.is_eq(ax, 2139095040)), Me.Bit(U32.is_eq(ay, 0))),
        U32.and(Me.Bit(U32.is_eq(ax, 0)), Me.Bit(U32.is_eq(ay, 2139095040))))))

def Is.inf(+ax: U32, +ay: U32) -> U32:
  U32.or(Me.Bit(U32.is_eq(ax, 2139095040)), Me.Bit(U32.is_eq(ay, 2139095040)))

def Both.nz(+ax: U32, +ay: U32) -> U32:
  U32.and(Me.Bit(U32.is_ne(ax, 0)), Me.Bit(U32.is_ne(ay, 0)))

def Shift24(+x: U32) -> U32:
  U32.sub(24, Le.Len(Vi.DigV(x)))

def AllV(+x: U32) -> U32:
  O.Left(Vi.DigV(x), Wo.Bits(Shift24(x)))

def AllE(+x: U32) -> U32:
  U32.sub(Vi.DigE(x), Shift24(x))

def Times.at(+fs: U32, +ax: U32, +ay: U32, +rn: U32) -> U32:
  Bool.pick(U32, U32.is_ne(Is.nan(ax, ay), 0), 2143289344,
    Bool.pick(U32, U32.is_ne(Is.inf(ax, ay), 0), Ro.Round(fs, 1000, 1),
      Bool.pick(U32, U32.is_ne(Both.nz(ax, ay), 0), rn, fs)))

# Bitwise, boolean, order and Nat helpers
# ---------------------------------------

def word.zero.and(n: Nat, w: Word(n)) -> {Word.and(n, Word.zero(n), w) == Word.zero(n) : Word(n)}:
  match n w:
    case 0n WNil{}: {==}
    case 1n++p WCon{_, +t}: W.con.eq(p, False{}, Word.and(p, Word.zero(p), t), Word.zero(p), word.zero.and(p, t))

def zero.and(x: U32) -> {U32.and(0, x) == 0 : U32}:
  match x:
    case U32{+w}: Equal.cong(Word(Nms.n32()), U32, v => U32{v}, Word.and(Nms.n32(), Word.zero(Nms.n32()), w), Word.zero(Nms.n32()), word.zero.and(Nms.n32(), w))

def or.zero.l(b: U32) -> {U32.or(0, b) == b : U32}:
  match b:
    case U32{+w}: Equal.cong(Word(Nms.n32()), U32, v => U32{v}, Word.or(Nms.n32(), Word.zero(Nms.n32()), w), w, W.zero.or(Nms.n32(), w))

def cmp.con.t(c: Cmp) -> {Bool.not(Cmp.is_eq(Word.cmp.fin(True{}, False{}, c))) == True{} : Bool}:
  match c:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def ne.odd(t: Word(Nms.n31())) -> {U32.is_ne(U32{WCon{True{}, t}}, 0) == True{} : Bool}:
  cmp.con.t(Word.cmp(Nms.n31(), t, Word.zero(Nms.n31())))

def or.one.l(b: U32) -> {U32.is_ne(U32.or(1, b), 0) == True{} : Bool}:
  match b:
    case U32{WCon{_, +t}}: ne.odd(Word.or(Nms.n31(), Word.zero(Nms.n31()), t))

def or.one.r(a: U32) -> {U32.is_ne(U32.or(a, 1), 0) == True{} : Bool}:
  match a:
    case U32{WCon{+x, +t}}:
      %Equal.sym(Bool, Bool.or(x, True{}), True{}, K.or.t(x)) : {U32.is_ne(U32{WCon{_, Word.or(Nms.n31(), t, Word.zero(Nms.n31()))}}, 0) == True{} : Bool}
      ne.odd(Word.or(Nms.n31(), t, Word.zero(Nms.n31())))

def or.mid.one(a: U32, b: U32) -> {U32.is_ne(U32.or(a, U32.or(1, b)), 0) == True{} : Bool}:
  match a b:
    case U32{WCon{+ba, +ta}} U32{WCon{_, +tb}}:
      %Equal.sym(Bool, Bool.or(ba, True{}), True{}, K.or.t(ba)) : {U32.is_ne(U32{WCon{_, Word.or(Nms.n31(), ta, Word.or(Nms.n31(), Word.zero(Nms.n31()), tb))}}, 0) == True{} : Bool}
      ne.odd(Word.or(Nms.n31(), ta, Word.or(Nms.n31(), Word.zero(Nms.n31()), tb)))

def not.false(b: Bool, h: {Bool.not(b) == False{} : Bool}) -> {b == True{} : Bool}:
  match b:
    case True{}: {==}
    case False{}: K.ft({False{} == True{} : Bool}, h)

def not.true(b: Bool, h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}: K.ff({True{} == False{} : Bool}, h)
    case False{}: {==}

def bool.and.comm(a: Bool, b: Bool) -> {Bool.and(a, b) == Bool.and(b, a) : Bool}:
  match a b:
    case False{} False{}: {==}
    case False{} True{}: {==}
    case True{} False{}: {==}
    case True{} True{}: {==}

def bool.and.or(a: Bool, b: Bool, c: Bool) -> {Bool.and(Bool.or(a, b), c) == Bool.or(Bool.and(a, c), Bool.and(b, c)) : Bool}:
  match a b c:
    case False{} False{} False{}: {==}
    case False{} False{} True{}: {==}
    case False{} True{} False{}: {==}
    case False{} True{} True{}: {==}
    case True{} False{} False{}: {==}
    case True{} False{} True{}: {==}
    case True{} True{} False{}: {==}
    case True{} True{} True{}: {==}

def and.xor.b(a: Bool, b: Bool, c: Bool) -> {Bool.and(Bool.xor(a, b), c) == Bool.xor(Bool.and(a, c), Bool.and(b, c)) : Bool}:
  match a b c:
    case True{} True{} True{}: {==}
    case True{} True{} False{}: {==}
    case True{} False{} True{}: {==}
    case True{} False{} False{}: {==}
    case False{} True{} True{}: {==}
    case False{} True{} False{}: {==}
    case False{} False{} True{}: {==}
    case False{} False{} False{}: {==}

def and.xor.w(n: Nat, a: Word(n), b: Word(n), c: Word(n)) -> {Word.and(n, Word.xor(n, a, b), c) == Word.xor(n, Word.and(n, a, c), Word.and(n, b, c)) : Word(n)}:
  match n a b c:
    case 0n WNil{} WNil{} WNil{}: {==}
    case 1n++p WCon{+x, +ta} WCon{+y, +tb} WCon{+z, +tc}:
      W.con2.eq(p, Bool.and(Bool.xor(x, y), z), Bool.xor(Bool.and(x, z), Bool.and(y, z)),
        Word.and(p, Word.xor(p, ta, tb), tc), Word.xor(p, Word.and(p, ta, tc), Word.and(p, tb, tc)),
        and.xor.b(x, y, z), and.xor.w(p, ta, tb, tc))

def sign.dist(x: U32, y: U32) -> {Sign.xor(x, y) == U32.xor(Vi.Sig(x), Vi.Sig(y)) : U32}:
  match x y:
    case U32{+wx} U32{+wy}:
      Equal.cong(Word(Nms.n32()), U32, w => U32{w},
        Word.and(Nms.n32(), Word.xor(Nms.n32(), wx, wy), Me.Word.of(2147483648)),
        Word.xor(Nms.n32(), Word.and(Nms.n32(), wx, Me.Word.of(2147483648)), Word.and(Nms.n32(), wy, Me.Word.of(2147483648))),
        and.xor.w(Nms.n32(), wx, wy, Me.Word.of(2147483648)))

def sign.xor(a: Bool, b: Bool) -> {U32.xor(Ro.Sign(a), Ro.Sign(b)) == Ro.Sign(Bool.xor(a, b)) : U32}:
  {==}

def sig.zero(s: Bool) -> {Vi.Sig(Ro.Sign(s)) == Ro.Sign(s) : U32}:
  match s:
    case True{}: {==}
    case False{}: {==}

def sig.inf(s: Bool) -> {Vi.Sig(U32{Fi.Inf(s)}) == Ro.Sign(s) : U32}:
  match s:
    case True{}: {==}
    case False{}: {==}

def abs.zero(s: Bool) -> {Vi.Abs(Ro.Sign(s)) == 0 : U32}:
  match s:
    case True{}: {==}
    case False{}: {==}

def abs.inf(s: Bool) -> {Vi.Abs(U32{Fi.Inf(s)}) == 2139095040 : U32}:
  match s:
    case True{}: {==}
    case False{}: {==}

def zero.class(s: Bool) -> {Cl.Class(Me.Word.of(Ro.Sign(s))) == Fl.Float.Class.zero{s} : Fl.Float.Class<Nms.n24()>}:
  {==}

def inf.class(s: Bool) -> {Cl.Class(Me.Word.of(U32{Fi.Inf(s)})) == Fl.Float.Class.inf{s} : Fl.Float.Class<Nms.n24()>}:
  {==}

def round.inf(s: Bool) -> {Ro.Round(Ro.Sign(s), 1000, 1) == U32.or(2139095040, Ro.Sign(s)) : U32}:
  {==}

def num.sig(+x: U32, +s: Bool, +e: Nat, +g: Nat, +sz: {x == Vi.X(s, Cl.Size(e, g)) : U32}) -> {Vi.Sig(x) == Ro.Sign(s) : U32}:
  %Equal.sym(U32, x, Vi.X(s, Cl.Size(e, g)), sz) : {Vi.Sig(_) == Ro.Sign(s) : U32}
  Vi.sign(s, Cl.Size(e, g))

def sign.eq(+x: U32, +y: U32, +sx: Bool, +sy: Bool, hx: {Vi.Sig(x) == Ro.Sign(sx) : U32}, hy: {Vi.Sig(y) == Ro.Sign(sy) : U32}) ->
  {Sign.xor(x, y) == Ro.Sign(Bool.xor(sx, sy)) : U32}:
  %Equal.sym(U32, Sign.xor(x, y), U32.xor(Vi.Sig(x), Vi.Sig(y)), sign.dist(x, y)) : {_ == Ro.Sign(Bool.xor(sx, sy)) : U32}
  %Equal.sym(U32, Vi.Sig(x), Ro.Sign(sx), hx) : {U32.xor(_, Vi.Sig(y)) == Ro.Sign(Bool.xor(sx, sy)) : U32}
  %Equal.sym(U32, Vi.Sig(y), Ro.Sign(sy), hy) : {U32.xor(Ro.Sign(sx), _) == Ro.Sign(Bool.xor(sx, sy)) : U32}
  sign.xor(sx, sy)

def shr31.bit(s: Bool, lo: Word(Nms.n31())) -> {O.Right(U32{W.cat(Nms.n31(), 1n, lo, WCon{s, WNil{}})}, Nms.n31()) == Me.Bit(s) : U32}:
  match s lo:
    case True{} WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}: {==}
    case False{} WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}: {==}

def nat.cmp.gt.lt(a: Nat, b: Nat, h: {Nat.cmp(a, b) == GT{} : Cmp}) -> {Nat.cmp(b, a) == LT{} : Cmp}:
  match a b:
    case 0n 0n: K.ff({EQ{} == LT{} : Cmp}, Equal.cong(Cmp, Bool, c => Cmp.is_gt(c), EQ{}, GT{}, h))
    case 0n 1n+_: K.ff({GT{} == LT{} : Cmp}, Equal.cong(Cmp, Bool, c => Cmp.is_gt(c), LT{}, GT{}, h))
    case 1n+_ 0n: {==}
    case 1n+p 1n+q: nat.cmp.gt.lt(p, q, h)

def nat.cmp.lt.gt(a: Nat, b: Nat, h: {Nat.cmp(a, b) == LT{} : Cmp}) -> {Nat.cmp(b, a) == GT{} : Cmp}:
  match a b:
    case 0n 0n: K.ff({EQ{} == GT{} : Cmp}, Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), EQ{}, LT{}, h))
    case 0n 1n+_: {==}
    case 1n+_ 0n: K.ff({LT{} == GT{} : Cmp}, Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), GT{}, LT{}, h))
    case 1n+p 1n+q: nat.cmp.lt.gt(p, q, h)

def u32.gt.lt(a: U32, b: U32, h: {U32.cmp(a, b) == GT{} : Cmp}) -> {U32.is_lt(b, a) == True{} : Bool}:
  match a b:
    case U32{+x} U32{+y}:
      %Equal.sym(Cmp, Word.cmp(Nms.n32(), y, x), Nat.cmp(N.to(Nms.n32(), y), N.to(Nms.n32(), x)), Q.cmp.to(Nms.n32(), y, x)) : {Cmp.is_lt(_) == True{} : Bool}
      Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), Nat.cmp(N.to(Nms.n32(), y), N.to(Nms.n32(), x)), LT{},
        nat.cmp.gt.lt(N.to(Nms.n32(), x), N.to(Nms.n32(), y), Equal.trans(Cmp, Nat.cmp(N.to(Nms.n32(), x), N.to(Nms.n32(), y)), Word.cmp(Nms.n32(), x, y), GT{}, Equal.sym(Cmp, Word.cmp(Nms.n32(), x, y), Nat.cmp(N.to(Nms.n32(), x), N.to(Nms.n32(), y)), Q.cmp.to(Nms.n32(), x, y)), h)))

def u32.lt.nlt(a: U32, b: U32, h: {U32.cmp(a, b) == LT{} : Cmp}) -> {U32.is_lt(b, a) == False{} : Bool}:
  match a b:
    case U32{+x} U32{+y}:
      %Equal.sym(Cmp, Word.cmp(Nms.n32(), y, x), Nat.cmp(N.to(Nms.n32(), y), N.to(Nms.n32(), x)), Q.cmp.to(Nms.n32(), y, x)) : {Cmp.is_lt(_) == False{} : Bool}
      Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), Nat.cmp(N.to(Nms.n32(), y), N.to(Nms.n32(), x)), GT{},
        nat.cmp.lt.gt(N.to(Nms.n32(), x), N.to(Nms.n32(), y), Equal.trans(Cmp, Nat.cmp(N.to(Nms.n32(), x), N.to(Nms.n32(), y)), Word.cmp(Nms.n32(), x, y), LT{}, Equal.sym(Cmp, Word.cmp(Nms.n32(), x, y), Nat.cmp(N.to(Nms.n32(), x), N.to(Nms.n32(), y)), Q.cmp.to(Nms.n32(), x, y)), h)))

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

def u32.cmp.ne.lt(+a: U32, +b: U32, h: {U32.cmp(a, b) == LT{} : Cmp}) -> {U32.is_eq(a, b) == False{} : Bool}:
  Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), U32.cmp(a, b), LT{}, h)

def u32.cmp.ne.gt(+a: U32, +b: U32, h: {U32.cmp(a, b) == GT{} : Cmp}) -> {U32.is_eq(a, b) == False{} : Bool}:
  Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), U32.cmp(a, b), GT{}, h)

def u32.gt.nz(+a: U32, h: {U32.cmp(a, 2139095040) == GT{} : Cmp}) -> {U32.is_eq(a, 0) == False{} : Bool}:
  +lt = u32.gt.lt(a, 2139095040, h)
  +na = Nu.of(a)
  +fa = Nu.to.fits(a)
  +nlt = Equal.trans(Bool, Nat.is_lt(U32.to_nat(2139095040), U32.to_nat(a)), U32.is_lt(Gr.U(U32.to_nat(2139095040)), Gr.U(U32.to_nat(a))), True{},
    Equal.sym(Bool, U32.is_lt(Gr.U(U32.to_nat(2139095040)), Gr.U(U32.to_nat(a))), Nat.is_lt(U32.to_nat(2139095040), U32.to_nat(a)), Nu.lt(U32.to_nat(2139095040), U32.to_nat(a), Nu.to.fits(2139095040), fa)),
    (%Nu.of(2139095040) : {U32.is_lt(_, Gr.U(U32.to_nat(a))) == True{} : Bool}; %na : {U32.is_lt(2139095040, _) == True{} : Bool}; lt))
  %Equal.sym(U32, a, Gr.U(U32.to_nat(a)), na) : {U32.is_eq(_, 0) == False{} : Bool}
  %Equal.sym(Bool, U32.is_eq(Gr.U(U32.to_nat(a)), 0), Nat.is_eq(U32.to_nat(a), 0n), Nu.eq(U32.to_nat(a), 0n, fa, {==})) : {_ == False{} : Bool}
  Vi.is.zero.no(U32.to_nat(a), K.le.trans(1n, 1n+U32.to_nat(2139095040), U32.to_nat(a), K.le.of_zero(U32.to_nat(2139095040)), K.lt.le(U32.to_nat(2139095040), U32.to_nat(a), nlt)))

def size.nz(+e: Nat, g: Nat, +nz: {Nat.is_eq(g, 0n) == False{} : Bool}) -> {Nat.is_eq(Cl.Size(e, g), 0n) == False{} : Bool}:
  match g:
    case 0n: K.ft({Nat.is_eq(Cl.Size(e, 0n), 0n) == False{} : Bool}, nz)
    case 1n+p:
      %Equal.sym(Nat, Nat.add(Q.times2(Nms.n23(), e), 1n+p), 1n+Nat.add(Q.times2(Nms.n23(), e), p), K.add.succ(Q.times2(Nms.n23(), e), p)) : {Nat.is_eq(_, 0n) == False{} : Bool}
      {==}

def num.abs.nz(+x: U32, +s: Bool, +e: Nat, +g: Nat, +sz: {x == Vi.X(s, Cl.Size(e, g)) : U32}, +all: Ne.Fits(Nms.n31(), Cl.Size(e, g)), +some: {Nat.is_eq(g, 0n) == False{} : Bool}) ->
  {U32.is_eq(Vi.Abs(x), 0) == False{} : Bool}:
  %Equal.sym(U32, x, Vi.X(s, Cl.Size(e, g)), sz) : {U32.is_eq(Vi.Abs(_), 0) == False{} : Bool}
  %Equal.sym(U32, Vi.Abs(Vi.X(s, Cl.Size(e, g))), Gr.U(Cl.Size(e, g)), Vi.abs(s, Cl.Size(e, g), all)) : {U32.is_eq(_, 0) == False{} : Bool}
  Equal.trans(Bool, U32.is_eq(Gr.U(Cl.Size(e, g)), 0), Nat.is_eq(Cl.Size(e, g), 0n), False{}, Nu.eq(Cl.Size(e, g), 0n, N.fits.more(Nms.n31(), 1n, Cl.Size(e, g), all), {==}), size.nz(e, g, some))

def pos.pred(n: Nat, h: {Nat.is_eq(n, 0n) == False{} : Bool}) -> Dg.Eq(1n+K.pred(n), n):
  match n:
    case 0n: K.ft(Dg.Eq(1n, 0n), h)
    case 1n+_: {==}

def some.nz(w: Nat, n: Nat, +f: Ne.Fits(w, n), +z: {Nat.is_eq(n, 0n) == False{} : Bool}) -> Dg.Some(w, n):
  match n:
    case 0n: K.ft(Dg.Some(w, 0n), z)
    case 1n+p: Dg.some(w, p, f)

def top.le.of(+w: Nat, +n: Nat, +p: Nat, +tp: Dg.Top(p, n), s: Dg.Some(w, n)) -> Li.Le(1n+p, w):
  (+q, r0) = s
  (+tq, +lq) = r0
  %Equal.sym(Nat, p, q, Dg.top.same(p, q, n, tp, tq)) : Li.Le(1n+_, w)
  lq

def k.fits30.of(+k: U32, +c: Nat, +fc: Nu.Fits(c), +e: {k == Gr.U(c) : U32}, +r: {O.Right(k, Nms.n30()) == 0 : U32}) -> Ne.Fits(Nms.n30(), c):
  Dg.fits.halved(Nms.n30(), 0n, c,
    (%Rd.zero.of(Q.halved(Nms.n30(), c), N.fits.le(Nms.n32(), Q.halved(Nms.n30(), c), c, Ro.halved.le(Nms.n30(), c), fc),
      (%Nu.right(Nms.n30(), c, fc) : {0 == _ : U32}; %e : {0 == O.Right(_, Nms.n30()) : U32}; Equal.sym(U32, O.Right(k, Nms.n30()), 0, r))) : Ne.Fits(0n, _); {==}))

def k.eq(+k: U32, +c: Nat, h: {c == U32.to_nat(k) : Nat}) -> {k == Gr.U(c) : U32}:
  %Equal.sym(Nat, c, U32.to_nat(k), h) : {k == Gr.U(_) : U32}
  Nu.of(k)

def k.fits30(+k: U32, +c: Nat, h: {c == U32.to_nat(k) : Nat}, r: {O.Right(k, Nms.n30()) == 0 : U32}) -> Ne.Fits(Nms.n30(), c):
  %Equal.sym(Nat, c, U32.to_nat(k), h) : Ne.Fits(Nms.n30(), _)
  k.fits30.of(k, U32.to_nat(k), Nu.to.fits(k), Nu.of(k), r)

def nat.sub(+a: Nat, +b: Nat, +h: Li.Le(b, a)) -> {U32.sub(Gr.U(a), Gr.U(b)) == Gr.U(Nat.sub(a, b)) : U32}:
  %K.le.sub(b, a, h) : {U32.sub(Gr.U(_), Gr.U(b)) == Gr.U(Nat.sub(a, b)) : U32}
  Gr.eq([b, Nat.sub(a, b)], [], Gr.G.s{Gr.G.n{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Gr.G.n{Li.E.v{0n}}}, Gr.G.n{Li.E.v{1n}}, {==})

# Nat arithmetic & powers of 2
# ----------------------------

def eq.add.zero(a: Nat, b: Nat) -> {Nat.is_eq(Nat.add(a, b), 0n) == Bool.and(Nat.is_eq(a, 0n), Nat.is_eq(b, 0n)) : Bool}:
  match a:
    case 0n: {==}
    case 1n+_: {==}

def eq.double.zero(a: Nat) -> {Nat.is_eq(Nat.double(a), 0n) == Nat.is_eq(a, 0n) : Bool}:
  match a:
    case 0n: {==}
    case 1n+_: {==}

def times2.zero(k: Nat) -> Dg.Eq(Q.times2(k, 0n), 0n):
  match k:
    case 0n: {==}
    case 1n+p: times2.zero(p)

def times2.is.zero(k: Nat, +a: Nat) -> {Nat.is_eq(Q.times2(k, a), 0n) == Nat.is_eq(a, 0n) : Bool}:
  match k:
    case 0n: {==}
    case 1n++p:
      Equal.trans(Bool, Nat.is_eq(Q.times2(p, Nat.double(a)), 0n), Nat.is_eq(Nat.double(a), 0n), Nat.is_eq(a, 0n), times2.is.zero(p, Nat.double(a)), eq.double.zero(a))

def eq.self.add(z: Nat, r: Nat) -> {Nat.is_eq(z, Nat.add(z, r)) == Nat.is_eq(r, 0n) : Bool}:
  match z:
    case 0n: Q.neq.sym(0n, r)
    case 1n+p: eq.self.add(p, r)

def mul.times2.l(k: Nat, +x: Nat, +y: Nat) -> Dg.Eq(Nat.mul(Q.times2(k, x), y), Q.times2(k, Nat.mul(x, y))):
  match k:
    case 0n: {==}
    case 1n++p:
      %Equal.sym(Nat, Nat.mul(Q.times2(p, Nat.double(x)), y), Q.times2(p, Nat.mul(Nat.double(x), y)), mul.times2.l(p, Nat.double(x), y)) : Dg.Eq(_, Q.times2(p, Nat.double(Nat.mul(x, y))))
      Equal.cong(Nat, Nat, n => Q.times2(p, n), Nat.mul(Nat.double(x), y), Nat.double(Nat.mul(x, y)), Su.mul.even(x, y))

def mul.times2.r(k: Nat, +x: Nat, +y: Nat) -> Dg.Eq(Nat.mul(x, Q.times2(k, y)), Q.times2(k, Nat.mul(x, y))):
  match k:
    case 0n: {==}
    case 1n++p:
      %Equal.sym(Nat, Nat.mul(x, Q.times2(p, Nat.double(y))), Q.times2(p, Nat.mul(x, Nat.double(y))), mul.times2.r(p, x, Nat.double(y))) : Dg.Eq(_, Q.times2(p, Nat.double(Nat.mul(x, y))))
      Equal.cong(Nat, Nat, n => Q.times2(p, n), Nat.mul(x, Nat.double(y)), Nat.double(Nat.mul(x, y)), D.mul.double(x, y))

def mul.times2.both(+dx: Nat, +dy: Nat, +gx: Nat, +gy: Nat) -> Dg.Eq(Nat.mul(Q.times2(dx, gx), Q.times2(dy, gy)), Q.times2(Nat.add(dx, dy), Nat.mul(gx, gy))):
  %Equal.sym(Nat, Nat.mul(Q.times2(dx, gx), Q.times2(dy, gy)), Q.times2(dx, Nat.mul(gx, Q.times2(dy, gy))), mul.times2.l(dx, gx, Q.times2(dy, gy))) : Dg.Eq(_, Q.times2(Nat.add(dx, dy), Nat.mul(gx, gy)))
  %Equal.sym(Nat, Nat.mul(gx, Q.times2(dy, gy)), Q.times2(dy, Nat.mul(gx, gy)), mul.times2.r(dy, gx, gy)) : Dg.Eq(Q.times2(dx, _), Q.times2(Nat.add(dx, dy), Nat.mul(gx, gy)))
  %Dg.times2.add(dy, dx, Nat.mul(gx, gy)) : Dg.Eq(_, Q.times2(Nat.add(dx, dy), Nat.mul(gx, gy)))
  Equal.cong(Nat, Nat, k => Q.times2(k, Nat.mul(gx, gy)), Nat.add(dy, dx), Nat.add(dx, dy), K.add.comm(dy, dx))

def mul.nonzero(x: Nat, y: Nat, hx: {Nat.is_eq(x, 0n) == False{} : Bool}, hy: {Nat.is_eq(y, 0n) == False{} : Bool}) -> {Nat.is_eq(Nat.mul(x, y), 0n) == False{} : Bool}:
  match x y:
    case 0n _: K.ft({Nat.is_eq(0n, 0n) == False{} : Bool}, hx)
    case 1n+_ 0n: K.ft({Nat.is_eq(Nat.mul(x, 0n), 0n) == False{} : Bool}, hy)
    case 1n+_ 1n+_: {==}

def mul.mono.l(x: Nat, y: Nat, +b: Nat, h: Li.Le(x, y)) -> Li.Le(Nat.mul(x, b), Nat.mul(y, b)):
  match x y:
    case 0n +y0: K.le.of_zero(Nat.mul(y0, b))
    case 1n+_ 0n: K.ff(Li.Le(Nat.mul(x, b), 0n), h)
    case 1n++p 1n++q: K.le.mono(b, Nat.mul(p, b), Nat.mul(q, b), mul.mono.l(p, q, b, h))

def Rem(+k: Nat, +n: Nat) -> Nat:
  N.to(k, N.from(k, n))

def rem.fits(+k: Nat, +n: Nat) -> Ne.Fits(k, Rem(k, n)):
  D.fits.to(k, N.from(k, n))

def add.double.bit(o: Bool, +a: Nat, +b: Nat) -> Dg.Eq(Nat.add(Nat.double(a), Q.bit(o, b)), Q.bit(o, Nat.add(a, b))):
  match o:
    case False{}: Equal.sym(Nat, Nat.double(Nat.add(a, b)), Nat.add(Nat.double(a), Nat.double(b)), D.double.add(a, b))
    case True{}:
      %Equal.sym(Nat, Nat.add(Nat.double(a), 1n+Nat.double(b)), 1n+Nat.add(Nat.double(a), Nat.double(b)), K.add.succ(Nat.double(a), Nat.double(b))) : Dg.Eq(_, 1n+Nat.double(Nat.add(a, b)))
      Equal.cong(Nat, Nat, x => 1n+x, Nat.add(Nat.double(a), Nat.double(b)), Nat.double(Nat.add(a, b)), Equal.sym(Nat, Nat.double(Nat.add(a, b)), Nat.add(Nat.double(a), Nat.double(b)), D.double.add(a, b)))

def split(k: Nat, +n: Nat) -> Dg.Eq(Nat.add(Q.times2(k, Q.halved(k, n)), Rem(k, n)), n):
  match k:
    case 0n: K.add.zero(n)
    case 1n++p:
      %Q.times2.out(p, Q.halved(p, Q.half(n))) : Dg.Eq(Nat.add(_, Rem(1n+p, n)), n)
      %Equal.sym(Word(1n+p), N.from(1n+p, n), WCon{Q.odd(n), N.from(p, Q.half(n))}, Q.from.half(n, p)) : Dg.Eq(Nat.add(Nat.double(Q.times2(p, Q.halved(p, Q.half(n)))), N.to(1n+p, _)), n)
      %Equal.sym(Nat, N.to(1n+p, WCon{Q.odd(n), N.from(p, Q.half(n))}), Q.bit(Q.odd(n), Rem(p, Q.half(n))), Q.to.bit(p, Q.odd(n), N.from(p, Q.half(n)))) : Dg.Eq(Nat.add(Nat.double(Q.times2(p, Q.halved(p, Q.half(n)))), _), n)
      %Equal.sym(Nat, Nat.add(Nat.double(Q.times2(p, Q.halved(p, Q.half(n)))), Q.bit(Q.odd(n), Rem(p, Q.half(n)))), Q.bit(Q.odd(n), Nat.add(Q.times2(p, Q.halved(p, Q.half(n))), Rem(p, Q.half(n)))),
        add.double.bit(Q.odd(n), Q.times2(p, Q.halved(p, Q.half(n))), Rem(p, Q.half(n)))) : Dg.Eq(_, n)
      %Equal.sym(Nat, Nat.add(Q.times2(p, Q.halved(p, Q.half(n))), Rem(p, Q.half(n))), Q.half(n), split(p, Q.half(n))) : Dg.Eq(Q.bit(Q.odd(n), _), n)
      Q.halves(n)

def lost.rem(+k: Nat, +n: Nat, +hi: Nat, +r: Nat, +hr: Ne.Fits(k, r), +e: Dg.Eq(Nat.add(Q.times2(k, hi), r), n)) -> {Dg.Lost(k, n) == Bool.not(Nat.is_eq(r, 0n)) : Bool}:
  +hh = {(%e : Dg.Eq(Q.halved(k, _), hi); Cl.upper(k, hi, r, hr)) : Dg.Eq(Q.halved(k, n), hi)}
  +nl = {(%Equal.sym(Nat, Nat.add(Q.times2(k, hi), r), n, e) : {Nat.is_eq(Q.times2(k, hi), _) == Bool.not(Dg.Lost(k, n)) : Bool};
          %hh : {Nat.is_eq(Q.times2(k, _), n) == Bool.not(Dg.Lost(k, n)) : Bool};
          Ro.lost(k, n)) : {Nat.is_eq(Q.times2(k, hi), Nat.add(Q.times2(k, hi), r)) == Bool.not(Dg.Lost(k, n)) : Bool}}
  +bl = {Equal.trans(Bool, Bool.not(Dg.Lost(k, n)), Nat.is_eq(Q.times2(k, hi), Nat.add(Q.times2(k, hi), r)), Nat.is_eq(r, 0n),
           Equal.sym(Bool, Nat.is_eq(Q.times2(k, hi), Nat.add(Q.times2(k, hi), r)), Bool.not(Dg.Lost(k, n)), nl), eq.self.add(Q.times2(k, hi), r)) :
         {Bool.not(Dg.Lost(k, n)) == Nat.is_eq(r, 0n) : Bool}}
  Equal.trans(Bool, Dg.Lost(k, n), Bool.not(Bool.not(Dg.Lost(k, n))), Bool.not(Nat.is_eq(r, 0n)),
    Equal.sym(Bool, Bool.not(Bool.not(Dg.Lost(k, n))), Dg.Lost(k, n), Bo.not.not(Dg.Lost(k, n))),
    Equal.cong(Bool, Bool, x => Bool.not(x), Bool.not(Dg.Lost(k, n)), Nat.is_eq(r, 0n), bl))

# Normalization lemmas for Shift24 / AllV / AllE
# ----------------------------------------------

def shift24.eq(+x: U32, +g: Nat, +k: Nat, +d: Nat, +hv: {Vi.DigV(x) == Gr.U(g) : U32}, +top: Dg.Top(k, g), +kd: Dg.Eq(Nat.add(d, k), Nms.n23())) ->
  {Shift24(x) == Gr.U(d) : U32}:
  %Equal.sym(U32, Vi.DigV(x), Gr.U(g), hv) : {U32.sub(24, Le.Len(_)) == Gr.U(d) : U32}
  %Equal.sym(U32, Le.Len(Gr.U(g)), Gr.U(1n+k), Le.len(k, g, top, Li.le([k, d], [Li.Two{Li.E.a{Li.E.v{1n}, Li.E.v{0n}}, Li.E.k{Nms.n23()}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{Nms.n32()}, (Li.eq.le(Li.Ev(Li.E.a{Li.E.v{1n}, Li.E.v{0n}}, [k, d]), Li.Ev(Li.E.k{Nms.n23()}, [k, d]), kd), Unit{}), {==}))) : {U32.sub(24, _) == Gr.U(d) : U32}
  %(Gr.eq([d, k], [], Gr.G.s{Gr.G.n{Li.E.a{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}}, Gr.G.n{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}}}, Gr.G.n{Li.E.v{0n}}, {==})) : {U32.sub(24, Gr.U(1n+k)) == _ : U32}
  %Equal.sym(Nat, Nat.add(d, k), Nms.n23(), kd) : {U32.sub(24, Gr.U(1n+k)) == U32.sub(Gr.U(1n+_), Gr.U(1n+k)) : U32}
  {==}

def allv.eq(+x: U32, +g: Nat, +k: Nat, +d: Nat, +hv: {Vi.DigV(x) == Gr.U(g) : U32}, +top: Dg.Top(k, g), +kd: Dg.Eq(Nat.add(d, k), Nms.n23())) ->
  {AllV(x) == Gr.U(Q.times2(d, g)) : U32}:
  %Equal.sym(U32, Shift24(x), Gr.U(d), shift24.eq(x, g, k, d, hv, top, kd)) : {O.Left(Vi.DigV(x), Wo.Bits(_)) == Gr.U(Q.times2(d, g)) : U32}
  %Equal.sym(U32, Vi.DigV(x), Gr.U(g), hv) : {O.Left(_, Wo.Bits(Gr.U(d))) == Gr.U(Q.times2(d, g)) : U32}
  %Equal.sym(Nat, Wo.Bits(Gr.U(d)), d, Ro.amount(d, K.le.lt(d, Nms.n32(), Li.le([d, k], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.k{Nms.n23()}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{Nms.n32()}, (Li.eq.le(Li.Ev(Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, [d, k]), Li.Ev(Li.E.k{Nms.n23()}, [d, k]), kd), Unit{}), {==})))) : {O.Left(Gr.U(g), _) == Gr.U(Q.times2(d, g)) : U32}
  Nu.left(d, g)

def alle.eq(+x: U32, +g: Nat, +e: Nat, +k: Nat, +d: Nat, +hv: {Vi.DigV(x) == Gr.U(g) : U32}, +he: {Vi.DigE(x) == Gr.U(1n+e) : U32}, +top: Dg.Top(k, g), +kd: Dg.Eq(Nat.add(d, k), Nms.n23())) ->
  {AllE(x) == U32.sub(Gr.U(1n+e), Gr.U(d)) : U32}:
  %Equal.sym(U32, Vi.DigE(x), Gr.U(1n+e), he) : {U32.sub(_, Shift24(x)) == U32.sub(Gr.U(1n+e), Gr.U(d)) : U32}
  Equal.cong(U32, U32, u => U32.sub(Gr.U(1n+e), u), Shift24(x), Gr.U(d), shift24.eq(x, g, k, d, hv, top, kd))

# Shared Times.at case reductions (used by BOTH mul and div)
# ----------------------------------------------------------

def times.at.nan.l(+fs: U32, +ax: U32, +ay: U32, +rn: U32, +gtx: {U32.cmp(ax, 2139095040) == GT{} : Cmp}) -> {Times.at(fs, ax, ay, rn) == 2143289344 : U32}:
  +rest = U32.or(Me.Bit(U32.is_lt(2139095040, ay)), U32.or(U32.and(Me.Bit(U32.is_eq(ax, 2139095040)), Me.Bit(U32.is_eq(ay, 0))), U32.and(Me.Bit(U32.is_eq(ax, 0)), Me.Bit(U32.is_eq(ay, 2139095040)))))
  +ynan : {U32.is_ne(Is.nan(ax, ay), 0) == True{} : Bool} = (%Equal.sym(Bool, U32.is_lt(2139095040, ax), True{}, u32.gt.lt(ax, 2139095040, gtx)) : {U32.is_ne(U32.or(Me.Bit(_), rest), 0) == True{} : Bool}; or.one.l(rest))
  %Equal.sym(Bool, U32.is_ne(Is.nan(ax, ay), 0), True{}, ynan) : {Bool.pick(U32, _, 2143289344, Bool.pick(U32, U32.is_ne(Is.inf(ax, ay), 0), Ro.Round(fs, 1000, 1), Bool.pick(U32, U32.is_ne(Both.nz(ax, ay), 0), rn, fs))) == 2143289344 : U32}
  {==}

def times.at.nan.r(+fs: U32, +ax: U32, +ay: U32, +rn: U32, +gty: {U32.cmp(ay, 2139095040) == GT{} : Cmp}) -> {Times.at(fs, ax, ay, rn) == 2143289344 : U32}:
  +rest = U32.or(U32.and(Me.Bit(U32.is_eq(ax, 2139095040)), Me.Bit(U32.is_eq(ay, 0))), U32.and(Me.Bit(U32.is_eq(ax, 0)), Me.Bit(U32.is_eq(ay, 2139095040))))
  +ynan : {U32.is_ne(Is.nan(ax, ay), 0) == True{} : Bool} = (%Equal.sym(Bool, U32.is_lt(2139095040, ay), True{}, u32.gt.lt(ay, 2139095040, gty)) : {U32.is_ne(U32.or(Me.Bit(U32.is_lt(2139095040, ax)), U32.or(Me.Bit(_), rest)), 0) == True{} : Bool}; or.mid.one(Me.Bit(U32.is_lt(2139095040, ax)), rest))
  %Equal.sym(Bool, U32.is_ne(Is.nan(ax, ay), 0), True{}, ynan) : {Bool.pick(U32, _, 2143289344, Bool.pick(U32, U32.is_ne(Is.inf(ax, ay), 0), Ro.Round(fs, 1000, 1), Bool.pick(U32, U32.is_ne(Both.nz(ax, ay), 0), rn, fs))) == 2143289344 : U32}
  {==}

def times.at.zero.num(+fs: U32, +ay: U32, +rn: U32,
  +ynlt: {U32.is_lt(2139095040, ay) == False{} : Bool}, +yninf: {U32.is_eq(ay, 2139095040) == False{} : Bool}) -> {Times.at(fs, 0, ay, rn) == fs : U32}:
  %Equal.sym(Bool, U32.is_lt(2139095040, ay), False{}, ynlt) : {Bool.pick(U32, U32.is_ne(U32.or(0, U32.or(Me.Bit(_), U32.or(U32.and(0, Me.Bit(U32.is_eq(ay, 0))), U32.and(1, Me.Bit(U32.is_eq(ay, 2139095040)))))), 0), 2143289344, Bool.pick(U32, U32.is_ne(U32.or(0, Me.Bit(U32.is_eq(ay, 2139095040))), 0), Ro.Round(fs, 1000, 1), Bool.pick(U32, U32.is_ne(U32.and(0, Me.Bit(U32.is_ne(ay, 0))), 0), rn, fs))) == fs : U32}
  %Equal.sym(Bool, U32.is_eq(ay, 2139095040), False{}, yninf) : {Bool.pick(U32, U32.is_ne(U32.or(0, U32.or(0, U32.or(U32.and(0, Me.Bit(U32.is_eq(ay, 0))), U32.and(1, Me.Bit(_))))), 0), 2143289344, Bool.pick(U32, U32.is_ne(U32.or(0, Me.Bit(_)), 0), Ro.Round(fs, 1000, 1), Bool.pick(U32, U32.is_ne(U32.and(0, Me.Bit(U32.is_ne(ay, 0))), 0), rn, fs))) == fs : U32}
  %Equal.sym(U32, U32.and(0, Me.Bit(U32.is_eq(ay, 0))), 0, zero.and(Me.Bit(U32.is_eq(ay, 0)))) : {Bool.pick(U32, U32.is_ne(U32.or(0, U32.or(0, U32.or(_, 0))), 0), 2143289344, Bool.pick(U32, False{}, Ro.Round(fs, 1000, 1), Bool.pick(U32, U32.is_ne(U32.and(0, Me.Bit(U32.is_ne(ay, 0))), 0), rn, fs))) == fs : U32}
  %Equal.sym(U32, U32.and(0, Me.Bit(U32.is_ne(ay, 0))), 0, zero.and(Me.Bit(U32.is_ne(ay, 0)))) : {Bool.pick(U32, U32.is_ne(_, 0), rn, fs) == fs : U32}
  {==}

def times.at.inf.num(+fs: U32, +ay: U32, +rn: U32,
  +ynlt: {U32.is_lt(2139095040, ay) == False{} : Bool}, +ynz: {U32.is_eq(ay, 0) == False{} : Bool}) -> {Times.at(fs, 2139095040, ay, rn) == Ro.Round(fs, 1000, 1) : U32}:
  %Equal.sym(Bool, U32.is_lt(2139095040, ay), False{}, ynlt) : {Bool.pick(U32, U32.is_ne(U32.or(0, U32.or(Me.Bit(_), U32.or(U32.and(1, Me.Bit(U32.is_eq(ay, 0))), U32.and(0, Me.Bit(U32.is_eq(ay, 2139095040)))))), 0), 2143289344, Bool.pick(U32, U32.is_ne(U32.or(1, Me.Bit(U32.is_eq(ay, 2139095040))), 0), Ro.Round(fs, 1000, 1), Bool.pick(U32, U32.is_ne(U32.and(1, Me.Bit(U32.is_ne(ay, 0))), 0), rn, fs))) == Ro.Round(fs, 1000, 1) : U32}
  %Equal.sym(Bool, U32.is_eq(ay, 0), False{}, ynz) : {Bool.pick(U32, U32.is_ne(U32.or(0, U32.or(0, U32.or(U32.and(1, Me.Bit(_)), U32.and(0, Me.Bit(U32.is_eq(ay, 2139095040)))))), 0), 2143289344, Bool.pick(U32, U32.is_ne(U32.or(1, Me.Bit(U32.is_eq(ay, 2139095040))), 0), Ro.Round(fs, 1000, 1), Bool.pick(U32, U32.is_ne(U32.and(1, Me.Bit(Bool.not(_))), 0), rn, fs))) == Ro.Round(fs, 1000, 1) : U32}
  %Equal.sym(U32, U32.and(0, Me.Bit(U32.is_eq(ay, 2139095040))), 0, zero.and(Me.Bit(U32.is_eq(ay, 2139095040)))) : {Bool.pick(U32, U32.is_ne(U32.or(0, U32.or(0, U32.or(0, _))), 0), 2143289344, Bool.pick(U32, U32.is_ne(U32.or(1, Me.Bit(U32.is_eq(ay, 2139095040))), 0), Ro.Round(fs, 1000, 1), rn)) == Ro.Round(fs, 1000, 1) : U32}
  %Equal.sym(Bool, U32.is_ne(U32.or(1, Me.Bit(U32.is_eq(ay, 2139095040))), 0), True{}, or.one.l(Me.Bit(U32.is_eq(ay, 2139095040)))) : {Bool.pick(U32, _, Ro.Round(fs, 1000, 1), rn) == Ro.Round(fs, 1000, 1) : U32}
  {==}

def times.at.num.inf(+fs: U32, +ax: U32, +rn: U32,
  +xnlt: {U32.is_lt(2139095040, ax) == False{} : Bool}, +xninf: {U32.is_eq(ax, 2139095040) == False{} : Bool}, +xnz: {U32.is_eq(ax, 0) == False{} : Bool}) ->
  {Times.at(fs, ax, 2139095040, rn) == Ro.Round(fs, 1000, 1) : U32}:
  %Equal.sym(Bool, U32.is_lt(2139095040, ax), False{}, xnlt) : {Bool.pick(U32, U32.is_ne(U32.or(Me.Bit(_), U32.or(0, U32.or(U32.and(Me.Bit(U32.is_eq(ax, 2139095040)), 0), U32.and(Me.Bit(U32.is_eq(ax, 0)), 1)))), 0), 2143289344, Bool.pick(U32, U32.is_ne(U32.or(Me.Bit(U32.is_eq(ax, 2139095040)), 1), 0), Ro.Round(fs, 1000, 1), Bool.pick(U32, U32.is_ne(U32.and(Me.Bit(U32.is_ne(ax, 0)), 1), 0), rn, fs))) == Ro.Round(fs, 1000, 1) : U32}
  %Equal.sym(Bool, U32.is_eq(ax, 2139095040), False{}, xninf) : {Bool.pick(U32, U32.is_ne(U32.or(0, U32.or(0, U32.or(U32.and(Me.Bit(_), 0), U32.and(Me.Bit(U32.is_eq(ax, 0)), 1)))), 0), 2143289344, Bool.pick(U32, U32.is_ne(U32.or(Me.Bit(_), 1), 0), Ro.Round(fs, 1000, 1), Bool.pick(U32, U32.is_ne(U32.and(Me.Bit(U32.is_ne(ax, 0)), 1), 0), rn, fs))) == Ro.Round(fs, 1000, 1) : U32}
  %Equal.sym(Bool, U32.is_eq(ax, 0), False{}, xnz) : {Bool.pick(U32, U32.is_ne(U32.or(0, U32.or(0, U32.or(0, U32.and(Me.Bit(_), 1)))), 0), 2143289344, Bool.pick(U32, True{}, Ro.Round(fs, 1000, 1), Bool.pick(U32, U32.is_ne(U32.and(Me.Bit(Bool.not(_)), 1), 0), rn, fs))) == Ro.Round(fs, 1000, 1) : U32}
  {==}

def times.at.num.zero(+fs: U32, +ax: U32, +rn: U32,
  +xnlt: {U32.is_lt(2139095040, ax) == False{} : Bool}, +xninf: {U32.is_eq(ax, 2139095040) == False{} : Bool}, +xnz: {U32.is_eq(ax, 0) == False{} : Bool}) ->
  {Times.at(fs, ax, 0, rn) == fs : U32}:
  %Equal.sym(Bool, U32.is_lt(2139095040, ax), False{}, xnlt) : {Bool.pick(U32, U32.is_ne(U32.or(Me.Bit(_), U32.or(0, U32.or(U32.and(Me.Bit(U32.is_eq(ax, 2139095040)), 1), U32.and(Me.Bit(U32.is_eq(ax, 0)), 0)))), 0), 2143289344, Bool.pick(U32, U32.is_ne(U32.or(Me.Bit(U32.is_eq(ax, 2139095040)), 0), 0), Ro.Round(fs, 1000, 1), Bool.pick(U32, U32.is_ne(U32.and(Me.Bit(U32.is_ne(ax, 0)), 0), 0), rn, fs))) == fs : U32}
  %Equal.sym(Bool, U32.is_eq(ax, 2139095040), False{}, xninf) : {Bool.pick(U32, U32.is_ne(U32.or(0, U32.or(0, U32.or(U32.and(Me.Bit(_), 1), U32.and(Me.Bit(U32.is_eq(ax, 0)), 0)))), 0), 2143289344, Bool.pick(U32, U32.is_ne(U32.or(Me.Bit(_), 0), 0), Ro.Round(fs, 1000, 1), Bool.pick(U32, U32.is_ne(U32.and(Me.Bit(U32.is_ne(ax, 0)), 0), 0), rn, fs))) == fs : U32}
  %Equal.sym(Bool, U32.is_eq(ax, 0), False{}, xnz) : {Bool.pick(U32, U32.is_ne(U32.or(0, U32.or(0, U32.or(0, U32.and(Me.Bit(_), 0)))), 0), 2143289344, Bool.pick(U32, False{}, Ro.Round(fs, 1000, 1), Bool.pick(U32, U32.is_ne(U32.and(Me.Bit(Bool.not(_)), 0), 0), rn, fs))) == fs : U32}
  {==}

def times.at.num.num(+fs: U32, +ax: U32, +ay: U32, +rn: U32,
  +xnlt: {U32.is_lt(2139095040, ax) == False{} : Bool}, +ynlt: {U32.is_lt(2139095040, ay) == False{} : Bool},
  +xninf: {U32.is_eq(ax, 2139095040) == False{} : Bool}, +yninf: {U32.is_eq(ay, 2139095040) == False{} : Bool},
  +xnz: {U32.is_eq(ax, 0) == False{} : Bool}, +ynz: {U32.is_eq(ay, 0) == False{} : Bool}) -> {Times.at(fs, ax, ay, rn) == rn : U32}:
  %Equal.sym(Bool, U32.is_lt(2139095040, ax), False{}, xnlt) : {Bool.pick(U32, U32.is_ne(U32.or(Me.Bit(_), U32.or(Me.Bit(U32.is_lt(2139095040, ay)), U32.or(U32.and(Me.Bit(U32.is_eq(ax, 2139095040)), Me.Bit(U32.is_eq(ay, 0))), U32.and(Me.Bit(U32.is_eq(ax, 0)), Me.Bit(U32.is_eq(ay, 2139095040)))))), 0), 2143289344, Bool.pick(U32, U32.is_ne(Is.inf(ax, ay), 0), Ro.Round(fs, 1000, 1), Bool.pick(U32, U32.is_ne(Both.nz(ax, ay), 0), rn, fs))) == rn : U32}
  %Equal.sym(Bool, U32.is_lt(2139095040, ay), False{}, ynlt) : {Bool.pick(U32, U32.is_ne(U32.or(0, U32.or(Me.Bit(_), U32.or(U32.and(Me.Bit(U32.is_eq(ax, 2139095040)), Me.Bit(U32.is_eq(ay, 0))), U32.and(Me.Bit(U32.is_eq(ax, 0)), Me.Bit(U32.is_eq(ay, 2139095040)))))), 0), 2143289344, Bool.pick(U32, U32.is_ne(Is.inf(ax, ay), 0), Ro.Round(fs, 1000, 1), Bool.pick(U32, U32.is_ne(Both.nz(ax, ay), 0), rn, fs))) == rn : U32}
  %Equal.sym(Bool, U32.is_eq(ax, 2139095040), False{}, xninf) : {Bool.pick(U32, U32.is_ne(U32.or(0, U32.or(0, U32.or(U32.and(Me.Bit(_), Me.Bit(U32.is_eq(ay, 0))), U32.and(Me.Bit(U32.is_eq(ax, 0)), Me.Bit(U32.is_eq(ay, 2139095040)))))), 0), 2143289344, Bool.pick(U32, U32.is_ne(U32.or(Me.Bit(_), Me.Bit(U32.is_eq(ay, 2139095040))), 0), Ro.Round(fs, 1000, 1), Bool.pick(U32, U32.is_ne(Both.nz(ax, ay), 0), rn, fs))) == rn : U32}
  %Equal.sym(Bool, U32.is_eq(ay, 2139095040), False{}, yninf) : {Bool.pick(U32, U32.is_ne(U32.or(0, U32.or(0, U32.or(U32.and(0, Me.Bit(U32.is_eq(ay, 0))), U32.and(Me.Bit(U32.is_eq(ax, 0)), Me.Bit(_))))), 0), 2143289344, Bool.pick(U32, U32.is_ne(U32.or(0, Me.Bit(_)), 0), Ro.Round(fs, 1000, 1), Bool.pick(U32, U32.is_ne(Both.nz(ax, ay), 0), rn, fs))) == rn : U32}
  %Equal.sym(Bool, U32.is_eq(ax, 0), False{}, xnz) : {Bool.pick(U32, U32.is_ne(U32.or(0, U32.or(0, U32.or(U32.and(0, Me.Bit(U32.is_eq(ay, 0))), U32.and(Me.Bit(_), 0)))), 0), 2143289344, Bool.pick(U32, False{}, Ro.Round(fs, 1000, 1), Bool.pick(U32, U32.is_ne(U32.and(Me.Bit(Bool.not(_)), Me.Bit(U32.is_ne(ay, 0))), 0), rn, fs))) == rn : U32}
  %Equal.sym(Bool, U32.is_eq(ay, 0), False{}, ynz) : {Bool.pick(U32, U32.is_ne(U32.or(0, U32.or(0, U32.or(U32.and(0, Me.Bit(_)), 0))), 0), 2143289344, Bool.pick(U32, False{}, Ro.Round(fs, 1000, 1), Bool.pick(U32, U32.is_ne(U32.and(1, Me.Bit(Bool.not(_))), 0), rn, fs))) == rn : U32}
  {==}

# Shared runtime combinators (with definitional Let elision)
# ----------------------------------------------------------

def digits.all.x(-P: R.End() -> Data, +o: St.Frame, +m: Mm.Buffers, +c: Sh.Code, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32,
  next: P(R.Run(c, 0, 0, St.V(o, AllV(xl), AllE(xl), yl, yh, rl, Shift24(xl), w, fs, fe, fm), m))) ->
  P(R.Run(Ma.Digits.all(Ma.XL(), Ma.XHi(), c), 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m)):
  R.set(P, Ma.XL(), Ma.Shift(Sh.Bin.shl{}, Ma.V(Ma.XL()), Ma.V(Ma.U())), Ma.Let(Ma.XHi(), Ma.Sub(Ma.V(Ma.XHi()), Ma.V(Ma.U())), c),
    0, 0, St.V(o, Vi.DigV(xl), Vi.DigE(xl), yl, yh, rl, Shift24(xl), w, fs, fe, fm), m, AllV(xl),
    R.bin(Sh.Bin.shl{}, Ma.V(Ma.XL()), Ma.And(Ma.V(Ma.U()), Ma.K(31)),
      St.V(o, Vi.DigV(xl), Vi.DigE(xl), yl, yh, rl, Shift24(xl), w, fs, fe, fm), m,
      Vi.DigV(xl), U32.and(Shift24(xl), 31), AllV(xl), {==}, {==}, Wo.shl(Vi.DigV(xl), Shift24(xl))),
    next)

def digits.all.y(-P: R.End() -> Data, +o: St.Frame, +m: Mm.Buffers, +c: Sh.Code, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32,
  next: P(R.Run(c, 0, 0, St.V(o, xl, xh, AllV(yl), AllE(yl), rl, Shift24(yl), w, fs, fe, fm), m))) ->
  P(R.Run(Ma.Digits.all(Ma.YL(), Ma.YHi(), c), 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m)):
  R.set(P, Ma.YL(), Ma.Shift(Sh.Bin.shl{}, Ma.V(Ma.YL()), Ma.V(Ma.U())), Ma.Let(Ma.YHi(), Ma.Sub(Ma.V(Ma.YHi()), Ma.V(Ma.U())), c),
    0, 0, St.V(o, xl, xh, Vi.DigV(yl), Vi.DigE(yl), rl, Shift24(yl), w, fs, fe, fm), m, AllV(yl),
    R.bin(Sh.Bin.shl{}, Ma.V(Ma.YL()), Ma.And(Ma.V(Ma.U()), Ma.K(31)),
      St.V(o, xl, xh, Vi.DigV(yl), Vi.DigE(yl), rl, Shift24(yl), w, fs, fe, fm), m,
      Vi.DigV(yl), U32.and(Shift24(yl), 31), AllV(yl), {==}, {==}, Wo.shl(Vi.DigV(yl), Shift24(yl))),
    next)

def C.times.nz() -> Sh.Code:
  Ma.Digits.all(Ma.XL(), Ma.XHi(), Ma.Digits.all(Ma.YL(), Ma.YHi(), Sh.Code.if{Ma.Eq(Ma.V(Ma.Code()), Ma.K(74)), Ma.Digits.div(), Ma.Digits.mul(), Ma.Float.round()}))

def C.times.if.nz() -> Sh.Code:
  Sh.Code.if{Ma.And(Ma.Ne(Ma.X(), Ma.K(0)), Ma.Ne(Ma.Y(), Ma.K(0))), C.times.nz(), Ma.Let(Ma.RL(), Ma.V(Ma.FS()), Ma.End()), Ma.End()}

def C.times.if.inf() -> Sh.Code:
  Sh.Code.if{Ma.Join(Ma.Eq(Ma.X(), Ma.Inf()), Ma.Eq(Ma.Y(), Ma.Inf())), Ma.Float.inf(), C.times.if.nz(), Ma.End()}

def C.times.if.nan() -> Sh.Code:
  Sh.Code.if{Ma.Join(Ma.Lt(Ma.Inf(), Ma.X()), Ma.Join(Ma.Lt(Ma.Inf(), Ma.Y()), Ma.Join(Ma.And(Ma.Eq(Ma.X(), Ma.Inf()), Ma.Eq(Ma.Y(), Ma.K(0))), Ma.And(Ma.Eq(Ma.X(), Ma.K(0)), Ma.Eq(Ma.Y(), Ma.Inf()))))), Ma.Float.nan(), C.times.if.inf(), Ma.End()}

def times.is() -> {Ma.Let(Ma.FS(), Ma.And(Ma.Xor(Ma.X(), Ma.Y()), Ma.Sign()), Ma.Let(Ma.XL(), Ma.Abs(Ma.X()), Ma.Let(Ma.YL(), Ma.Abs(Ma.Y()), Ma.Let(Ma.YL(), Ma.Pick(Ma.And(Ma.Eq(Ma.V(Ma.Code()), Ma.K(74)), Ma.Eq(Ma.Y(), Ma.K(0))), Ma.Inf(), Ma.Pick(Ma.And(Ma.Eq(Ma.V(Ma.Code()), Ma.K(74)), Ma.Eq(Ma.Y(), Ma.Inf())), Ma.K(0), Ma.Y())), C.times.if.nan())))) == Ma.Float.times(Ma.Eq(Ma.V(Ma.Code()), Ma.K(74))) : Sh.Code}:
  {==}

# the first three assignments of times
def times.set(+o: St.Frame, +m: Mm.Buffers, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32, +r: U32, +c: Sh.Code,
  h: St.Ends(o, m, r, R.Run(c, 0, 0, St.V(o, Vi.Abs(xl), xh, Vi.Abs(yl), yh, rl, u, w, Sign.xor(xl, yl), fe, fm), m))) ->
  St.Ends(o, m, r, R.Run(Ma.Let(Ma.FS(), Ma.And(Ma.Xor(Ma.X(), Ma.Y()), Ma.Sign()), Ma.Let(Ma.XL(), Ma.Abs(Ma.X()), Ma.Let(Ma.YL(), Ma.Abs(Ma.Y()), c))), 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m)):
  St.step.set(e => St.Ends(o, m, r, e), Ma.FS(), Ma.And(Ma.Xor(Ma.X(), Ma.Y()), Ma.Sign()), Ma.Let(Ma.XL(), Ma.Abs(Ma.X()), Ma.Let(Ma.YL(), Ma.Abs(Ma.Y()), c)),
    St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), St.V(o, xl, xh, yl, yh, rl, u, w, Sign.xor(xl, yl), fe, fm), m, Sign.xor(xl, yl), {==}, {==},
    St.step.set(e => St.Ends(o, m, r, e), Ma.XL(), Ma.Abs(Ma.X()), Ma.Let(Ma.YL(), Ma.Abs(Ma.Y()), c),
      St.V(o, xl, xh, yl, yh, rl, u, w, Sign.xor(xl, yl), fe, fm), St.V(o, Vi.Abs(xl), xh, yl, yh, rl, u, w, Sign.xor(xl, yl), fe, fm), m, Vi.Abs(xl), {==}, {==},
      St.step.set(e => St.Ends(o, m, r, e), Ma.YL(), Ma.Abs(Ma.Y()), c,
        St.V(o, Vi.Abs(xl), xh, yl, yh, rl, u, w, Sign.xor(xl, yl), fe, fm), St.V(o, Vi.Abs(xl), xh, Vi.Abs(yl), yh, rl, u, w, Sign.xor(xl, yl), fe, fm), m, Vi.Abs(yl), {==}, {==}, h)))

# FACT: times goes on after them
def times.start(+o: St.Frame, +m: Mm.Buffers, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32, +r: U32,
  h: St.Ends(o, m, r, R.Run(Ma.Let(Ma.YL(), Ma.Pick(Ma.And(Ma.Eq(Ma.V(Ma.Code()), Ma.K(74)), Ma.Eq(Ma.Y(), Ma.K(0))), Ma.Inf(), Ma.Pick(Ma.And(Ma.Eq(Ma.V(Ma.Code()), Ma.K(74)), Ma.Eq(Ma.Y(), Ma.Inf())), Ma.K(0), Ma.Y())), C.times.if.nan()), 0, 0, St.V(o, Vi.Abs(xl), xh, Vi.Abs(yl), yh, rl, u, w, Sign.xor(xl, yl), fe, fm), m))) ->
  St.Ends(o, m, r, R.Run(Ma.Float.times(Ma.Eq(Ma.V(Ma.Code()), Ma.K(74))), 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m)):
  %times.is() : St.Ends(o, m, r, R.Run(_, 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m))
  times.set(o, m, xl, xh, yl, yh, rl, u, w, fs, fe, fm, r, Ma.Let(Ma.YL(), Ma.Pick(Ma.And(Ma.Eq(Ma.V(Ma.Code()), Ma.K(74)), Ma.Eq(Ma.Y(), Ma.K(0))), Ma.Inf(), Ma.Pick(Ma.And(Ma.Eq(Ma.V(Ma.Code()), Ma.K(74)), Ma.Eq(Ma.Y(), Ma.Inf())), Ma.K(0), Ma.Y())), C.times.if.nan()), h)

def run.times.core(+o: St.Frame, +m: Mm.Buffers,
  +ax: U32, +xh: U32, +ay: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +sf: U32, +fe: U32, +fm: U32, +rn: U32, +r: U32,
  +e: {Times.at(sf, ax, ay, rn) == r : U32},
  body: {U32.is_ne(Is.nan(ax, ay), 0) == False{} : Bool} -> {U32.is_ne(Is.inf(ax, ay), 0) == False{} : Bool} -> {U32.is_ne(Both.nz(ax, ay), 0) == True{} : Bool} -> {rn == r : U32} ->
    St.Ends(o, m, r, R.Then(R.Then(R.Then(R.Run(Sh.Code.if{Ma.Eq(Ma.V(Ma.Code()), Ma.K(74)), Ma.Digits.div(), Ma.Digits.mul(), Ma.Float.round()},
      0, 0, St.V(o, AllV(ax), AllE(ax), AllV(ay), AllE(ay), rl, Shift24(ay), w, sf, fe, fm), m), Ma.End(), 0, 0), Ma.End(), 0, 0), Ma.End(), 0, 0))) ->
  St.Ends(o, m, r, R.Run(C.times.if.nan(), 0, 0, St.V(o, ax, xh, ay, yh, rl, u, w, sf, fe, fm), m)):
  St.if.word(e0 => St.Ends(o, m, r, e0),
    Ma.Join(Ma.Lt(Ma.Inf(), Ma.X()), Ma.Join(Ma.Lt(Ma.Inf(), Ma.Y()), Ma.Join(Ma.And(Ma.Eq(Ma.X(), Ma.Inf()), Ma.Eq(Ma.Y(), Ma.K(0))), Ma.And(Ma.Eq(Ma.X(), Ma.K(0)), Ma.Eq(Ma.Y(), Ma.Inf()))))),
    Ma.Float.nan(), C.times.if.inf(), Ma.End(), St.V(o, ax, xh, ay, yh, rl, u, w, sf, fe, fm), m, Is.nan(ax, ay), {==},
    +y0 => St.ends(o, m, ax, xh, ay, yh, 2143289344, u, w, sf, fe, fm, r,
      St.pick.yes(U32.is_ne(Is.nan(ax, ay), 0), 2143289344, Bool.pick(U32, U32.is_ne(Is.inf(ax, ay), 0), Ro.Round(sf, 1000, 1), Bool.pick(U32, U32.is_ne(Both.nz(ax, ay), 0), rn, sf)), r, y0, e)),
    +y0 =>
      +e1 = St.pick.no(U32.is_ne(Is.nan(ax, ay), 0), 2143289344, Bool.pick(U32, U32.is_ne(Is.inf(ax, ay), 0), Ro.Round(sf, 1000, 1), Bool.pick(U32, U32.is_ne(Both.nz(ax, ay), 0), rn, sf)), r, y0, e)
      St.if.word(e0 => St.Ends(o, m, r, R.Then(e0, Ma.End(), 0, 0)),
        Ma.Join(Ma.Eq(Ma.X(), Ma.Inf()), Ma.Eq(Ma.Y(), Ma.Inf())), Ma.Float.inf(), C.times.if.nz(), Ma.End(), St.V(o, ax, xh, ay, yh, rl, u, w, sf, fe, fm), m, Is.inf(ax, ay), {==},
        +y1 =>
          St.after(e2 => St.Ends(o, m, r, R.Then(R.Then(e2, Ma.End(), 0, 0), Ma.End(), 0, 0)), o, m, r,
            R.Run(Ma.Float.round(), 0, 0, St.V(o, ax, xh, ay, yh, rl, u, w, sf, 1000, 1), m),
            Rr.round(o, m, ax, xh, ay, yh, rl, u, w, sf, 1000, 1, r,
              St.pick.yes(U32.is_ne(Is.inf(ax, ay), 0), Ro.Round(sf, 1000, 1), Bool.pick(U32, U32.is_ne(Both.nz(ax, ay), 0), rn, sf), r, y1, e1)),
            +xl2 => +xh2 => +yl2 => +yh2 => +u2 => +w2 => +fs2 => +fe2 => +fm2 =>
              St.ends(o, m, xl2, xh2, yl2, yh2, r, u2, w2, fs2, fe2, fm2, r, {==})),
        +y1 =>
          +e2 = St.pick.no(U32.is_ne(Is.inf(ax, ay), 0), Ro.Round(sf, 1000, 1), Bool.pick(U32, U32.is_ne(Both.nz(ax, ay), 0), rn, sf), r, y1, e1)
          St.if.word(e0 => St.Ends(o, m, r, R.Then(R.Then(e0, Ma.End(), 0, 0), Ma.End(), 0, 0)),
            Ma.And(Ma.Ne(Ma.X(), Ma.K(0)), Ma.Ne(Ma.Y(), Ma.K(0))), C.times.nz(), Ma.Let(Ma.RL(), Ma.V(Ma.FS()), Ma.End()), Ma.End(), St.V(o, ax, xh, ay, yh, rl, u, w, sf, fe, fm), m, Both.nz(ax, ay), {==},
            +y2 =>
              digits.all.x(e0 => St.Ends(o, m, r, R.Then(R.Then(R.Then(e0, Ma.End(), 0, 0), Ma.End(), 0, 0), Ma.End(), 0, 0)), o, m,
                Ma.Digits.all(Ma.YL(), Ma.YHi(), Sh.Code.if{Ma.Eq(Ma.V(Ma.Code()), Ma.K(74)), Ma.Digits.div(), Ma.Digits.mul(), Ma.Float.round()}),
                ax, xh, ay, yh, rl, u, w, sf, fe, fm,
              digits.all.y(e0 => St.Ends(o, m, r, R.Then(R.Then(R.Then(e0, Ma.End(), 0, 0), Ma.End(), 0, 0), Ma.End(), 0, 0)), o, m,
                Sh.Code.if{Ma.Eq(Ma.V(Ma.Code()), Ma.K(74)), Ma.Digits.div(), Ma.Digits.mul(), Ma.Float.round()},
                AllV(ax), AllE(ax), ay, yh, rl, Shift24(ax), w, sf, fe, fm,
              body(y0)(y1)(y2)(St.pick.yes(U32.is_ne(Both.nz(ax, ay), 0), rn, sf, r, y2, e2)))),
            +y2 => St.ends(o, m, ax, xh, ay, yh, sf, u, w, sf, fe, fm, r,
              St.pick.no(U32.is_ne(Both.nz(ax, ay), 0), rn, sf, r, y2, e2)))))
