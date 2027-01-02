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
import ../../../../../Shared/proofs/arith.bend as A
import ../../../../../Shared/proofs/logic.bend as Lo
import ./add.bend as Sadd

# Division of two F32s
# ====================

# Pure machine functions
# ----------------------


def u.Jam(+a: Nat, +cb: Nat) -> U32:
  Gr.U(Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Q.times2(26n, a), 1n+cb), 0n)), Nat.div(Q.times2(26n, a), 1n+cb)))

def Out.num(+sx: Bool, +sy: Bool, gx: Nat, ex: Nat, gy: Nat, ey: Nat) -> U32:
  Mt.Out(73n, Fl.Float.Class.num{Fl.Float.Real.div(23n, 24n, Bool.xor(sx, sy), Fl.Float.Real{sx, N.from(24n, gx), Vi.Low(ex)}, Fl.Float.Real{sy, N.from(24n, gy), Vi.Low(ey)})})

def Jam.times2(+diff: Nat, +a: Nat, +cb: Nat) -> Nat:
  Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Q.times2(diff, Q.times2(26n, a)), 1n+cb), 0n)), Nat.div(Q.times2(diff, Q.times2(26n, a)), 1n+cb))

def Swap(+y: U32) -> U32:
  Me.Pick(U32.and(1, Me.Bit(U32.is_eq(y, 0))), 2139095040, Me.Pick(U32.and(1, Me.Bit.of2(y)), 0, y))

def StepQ(+n: Nat, fm: U32, x: U32, y: U32) -> U32:
  U32.add(O.Left(fm, n), U32.div(O.Left(x, n), y))

def StepR(+n: Nat, x: U32, y: U32) -> U32:
  U32.mod(O.Left(x, n), y)

def StepQ.StepQ(+a: Nat, +cb: Nat) -> U32:
  StepQ(8n, StepQ(0n, 0, Gr.U(a), Gr.U(1n+cb)), StepR(0n, Gr.U(a), Gr.U(1n+cb)), Gr.U(1n+cb))


def StepR.StepR(a: Nat, +cb: Nat) -> U32:
  StepR(8n, StepR(0n, Gr.U(a), Gr.U(1n+cb)), Gr.U(1n+cb))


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


def Div(+x: U32, +y: U32) -> U32:
  +fs = Ti.Sign.xor(x, y)
  +ax = Vi.Abs(x)
  +ay = Swap(Vi.Abs(y))
  Bool.pick(U32, U32.is_ne(Ti.Is.nan(ax, ay), 0), 2143289344,
    Bool.pick(U32, U32.is_ne(Ti.Is.inf(ax, ay), 0), Ro.Round(fs, 1000, 1),
      Bool.pick(U32, U32.is_ne(Ti.Both.nz(ax, ay), 0),
        Ro.Round(fs, DivFE(Ti.AllE(ax), Ti.AllE(ay)), DivFM(Ti.AllV(ax), Ti.AllV(ay))), fs)))

def and.xor.w(n: Nat, a: Word(n), b: Word(n), c: Word(n)) -> {Word.and(n, Word.xor(n, a, b), c) == Word.xor(n, Word.and(n, a, c), Word.and(n, b, c)) : Word(n)}:
  match n a b c:
    case 0n WNil{} WNil{} WNil{}:
      {==}
    case 1n++p WCon{+x, +ta} WCon{+y, +tb} WCon{+z, +tc}:
      W.con2.eq(p, Bool.and(Bool.xor(x, y), z), Bool.xor(Bool.and(x, z), Bool.and(y, z)),
        Word.and(p, Word.xor(p, ta, tb), tc), Word.xor(p, Word.and(p, ta, tc), Word.and(p, tb, tc)),
        {\{True: \{True: \{True: {==}; \{False: {==}; \{}}}; \{False: \{True: {==}; \{False: {==}; \{}}}; \{}}}; \{False: \{True: \{True: {==}; \{False: {==}; \{}}}; \{False: \{True: {==}; \{False: {==}; \{}}}; \{}}}; \{}}} : @a2: Bool -> @b2: Bool -> @c2: Bool -> {Bool.and(Bool.xor(a2, b2), c2) == Bool.xor(Bool.and(a2, c2), Bool.and(b2, c2)) : Bool}}(x, y, z), and.xor.w(p, ta, tb, tc))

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

def round.inf(s: Bool) -> {Ro.Round(Ro.Sign(s), 1000, 1) == U32.or(2139095040, Ro.Sign(s)) : U32}:
  match s:
    case True{}:
      {==}
    case False{}:
      {==}

def sign.eq(+x: U32, +y: U32, +sx: Bool, +sy: Bool, hx: {Vi.Sig(x) == Ro.Sign(sx) : U32}, hy: {Vi.Sig(y) == Ro.Sign(sy) : U32}) ->
  {Ti.Sign.xor(x, y) == Ro.Sign(Bool.xor(sx, sy)) : U32}:
  -t1 = Ro.Sign(Bool.xor(sx, sy))
  %Equal.sym(U32, Ti.Sign.xor(x, y), U32.xor(Vi.Sig(x), Vi.Sig(y)), {\{U32: +wx => \{U32: +wy => (%and.xor.w(32n, wx, wy, F32.Float32.bits(2147483648)) : {U32{Word.and(32n, Word.xor(32n, wx, wy), F32.Float32.bits(2147483648))} == U32{_} : U32}; {==}); \{}}; \{}} : @x2: U32 -> @y2: U32 -> {Ti.Sign.xor(x2, y2) == U32.xor(Vi.Sig(x2), Vi.Sig(y2)) : U32}}(x, y)) : {_ == t1 : U32}
  %Equal.sym(U32, Vi.Sig(x), Ro.Sign(sx), hx) : {U32.xor(_, Vi.Sig(y)) == t1 : U32}
  %Equal.sym(U32, Vi.Sig(y), Ro.Sign(sy), hy) : {U32.xor(Ro.Sign(sx), _) == t1 : U32}
  {\{True: \{True: {==}; \{False: {==}; \{}}}; \{False: \{True: {==}; \{False: {==}; \{}}}; \{}}} : @a2: Bool -> @b2: Bool -> {U32.xor(Ro.Sign(a2), Ro.Sign(b2)) == Ro.Sign(Bool.xor(a2, b2)) : U32}}(sx, sy)

def num.abs.nz2(+x: U32, +s: Bool, +e: Nat, +g: Nat, +sz: {x == Vi.X(s, Cl.Size(e, g)) : U32}, +all: Ne.Fits(31n, Cl.Size(e, g)), +some: K.No(Nat.is_eq(g, 0n))) -> K.No(U32.is_eq(Vi.Abs(x), 0)):
  %Equal.sym(U32, x, Vi.X(s, Cl.Size(e, g)), sz) : K.No(U32.is_eq(Vi.Abs(_), 0))
  %Equal.sym(U32, Vi.Abs(Vi.X(s, Cl.Size(e, g))), Gr.U(Cl.Size(e, g)), Vi.abs(s, Cl.Size(e, g), all)) : K.No(U32.is_eq(_, 0))
  %By.nat(g, g2 => @+nz: K.No(Nat.is_eq(g2, 0n)) -> K.No(Nat.is_eq(Cl.Size(e, g2), 0n)), +nz => K.ft(K.No(Nat.is_eq(Cl.Size(e, 0n), 0n)), nz), p => nz => (%Equal.sym(Nat, Nat.add(Q.times2(23n, e), 1n+p), 1n+Nat.add(Q.times2(23n, e), p), K.add.succ(Q.times2(23n, e), p)) : K.No(Nat.is_eq(_, 0n)); {==}))(some) : {U32.is_eq(Gr.U(Cl.Size(e, g)), 0) == _ : Bool}
  Nu.eq(Cl.Size(e, g), 0n, Nu.small(31n, Cl.Size(e, g), {==}, all), {==})

def swap.keep(+y: U32, hz: K.No(U32.is_eq(y, 0)), hi: K.No(U32.is_eq(y, 2139095040))) -> {Swap(y) == y : U32}:
  %Equal.sym(Bool, U32.is_eq(y, 0), False{}, hz) : {Me.Pick(U32.and(1, Me.Bit(_)), 2139095040, Me.Pick(U32.and(1, Me.Bit.of2(y)), 0, y)) == y : U32}
  %Equal.sym(Bool, U32.is_eq(y, 2139095040), False{}, hi) : {Me.Pick(U32.and(1, Me.Bit(_)), 0, y) == y : U32}
  {==}

def ne.odd(t: Word(31n)) -> K.Yes(U32.is_ne(U32{WCon{True{}, t}}, 0)):
  By.cmp(Word.cmp(31n, t, Word.zero(31n)), c => K.Yes(Bool.not(Cmp.is_eq(Word.cmp.fin(True{}, False{}, c)))), {==}, {==}, {==})

def or.one.l(b: U32) -> K.Yes(U32.is_ne(U32.or(1, b), 0)):
  match b:
    case U32{WCon{_, +t}}:
      ne.odd(Word.or(31n, Word.zero(31n), t))

def or.eq.zero.b(b: Bool, +x: U32, h: K.No(U32.is_ne(U32.or(Me.Bit(b), x), 0))) -> K.P2(K.No(b), K.No(U32.is_ne(x, 0))):
  match b:
    case True{}:
      K.ft(K.P2(K.No(b), K.No(U32.is_ne(x, 0))), (%or.one.l(x) : K.No(_); h))
    case False{}:
      ({==}, (%{\{U32: +w => (%W.zero.or(32n, w) : {U32{Word.or(32n, Word.zero(32n), w)} == U32{_} : U32}; {==}); \{}} : @b2: U32 -> {U32.or(0, b2) == b2 : U32}}(x) : {U32.is_ne(_, 0) == b : Bool}; h))

def and.ne.zero.b(a: Bool, b: Bool, h: K.Yes(U32.is_ne(U32.and(Me.Bit(a), Me.Bit(b)), 0))) -> K.P2(K.Yes(a), K.Yes(b)):
  match a b:
    case True{} True{}:
      ({==}, {==})
    case True{} False{}:
      K.ff(K.P2({a == a : Bool}, {b == a : Bool}), h)
    case False{} True{}:
      K.ff(K.P2({a == b : Bool}, {b == b : Bool}), h)
    case False{} False{}:
      K.ff(K.P2(K.Yes(a), K.Yes(a)), h)

def abs.idem.w(n: Nat, a: Word(n), m: Word(n)) -> {Word.and(n, Word.and(n, a, m), m) == Word.and(n, a, m) : Word(n)}:
  match n a m:
    case 0n WNil{} WNil{}:
      {==}
    case 1n++p WCon{+x, +ta} WCon{+y, +tm}:
      W.con2.eq(p, Bool.and(Bool.and(x, y), y), Bool.and(x, y), Word.and(p, Word.and(p, ta, tm), tm), Word.and(p, ta, tm),
        {\{True: \{True: {==}; \{False: {==}; \{}}}; \{False: \{True: {==}; \{False: {==}; \{}}}; \{}}} : @y2: Bool -> @x2: Bool -> {Bool.and(Bool.and(x2, y2), y2) == Bool.and(x2, y2) : Bool}}(y, x), abs.idem.w(p, ta, tm))

# Normalization (Digits.all)
# --------------------------

def pos.pred(g: Nat, h: K.No(Nat.is_eq(g, 0n))) -> Dg.Eq(1n+K.pred(g), g):
  match g:
    case 0n:
      K.ft(Dg.Eq(1n+0n, 0n), h)
    case 1n+_:
      {==}

def norm.of(+v: U32, +e: Nat, +g: Nat, +fits: Ne.Fits(24n, g), +some: K.No(Nat.is_eq(g, 0n)),
  +dv: {Vi.DigV(v) == Gr.U(g) : U32}, +de: {Vi.DigE(v) == Gr.U(1n+e) : U32},
  +sm: Dg.Some(24n, 1n+K.pred(g))) ->
  Sigma<&2, &2, Nat, sh => K.P2(L.Le(sh, 23n), K.P2(Dg.Top(23n, Q.times2(sh, g)), K.P2({Ti.AllV(v) == Gr.U(Q.times2(sh, g)) : U32}, {Ti.AllE(v) == U32.sub(Gr.U(1n+e), Gr.U(sh)) : U32})))>:
  (+k, r) = sm
  (+top0, +le) = r
  +t4: L.E = L.P{L.C{1n}, L.V{0n}}
  -t1 = U32.sub(24, Le.Len(Vi.DigV(v)))
  +ep = pos.pred(g, some)
  +top = {(%ep : Dg.Top(k, _); top0) : Dg.Top(k, g)}
  +sh = Nat.sub(23n, k)
  -t3 = U32.sub(Gr.U(1n+e), Gr.U(sh))
  -t2 = Gr.U(Q.times2(sh, g))
  +esh = {K.le.sub(k, 23n, le) : Dg.Eq(Nat.add(k, sh), 23n)}
  +lsh = {L.le([sh, k], [L.F{L.P{L.V{1n}, L.V{0n}}, L.C{23n}}], L.V{0n}, L.C{23n}, (L.eq.le(L.Ev(L.P{L.V{1n}, L.V{0n}}, [sh, k]), L.Ev(L.C{23n}, [sh, k]), esh), {==})) : L.Le(sh, 23n)}
  +hlen = {(%Equal.sym(U32, Vi.DigV(v), Gr.U(g), dv) : {Le.Len(_) == Gr.U(1n+k) : U32}; Le.len(k, g, top, L.le([k], [L.F{t4, L.C{24n}}], t4, L.C{32n}, (le, {==})))) : {Le.Len(Vi.DigV(v)) == Gr.U(1n+k) : U32}}
  +esub = {(%Equal.sym(U32, Le.Len(Vi.DigV(v)), Gr.U(1n+k), hlen) : {U32.sub(24, _) == Gr.U(sh) : U32};
    %esh : {U32.sub(Gr.U(1n+_), Gr.U(1n+k)) == Gr.U(sh) : U32};
    Gr.eq([k, sh], [], Gr.G.s{Gr.G.n{L.p.P2()}, Gr.G.n{t4}}, Gr.G.n{L.V{1n}}, {==})) : {t1 == Gr.U(sh) : U32}}
  +ebits = Ro.amount(sh, K.le.lt(sh, 32n, L.le([sh], [L.F{L.V{0n}, L.C{23n}}], t4, L.C{32n}, (lsh, {==}))))
  +ev = {(%Equal.sym(U32, Vi.DigV(v), Gr.U(g), dv) : {O.Left(_, Wo.Bits(t1)) == t2 : U32};
    %Equal.sym(U32, t1, Gr.U(sh), esub) : {O.Left(Gr.U(g), Wo.Bits(_)) == t2 : U32};
    %Equal.sym(Nat, Wo.Bits(Gr.U(sh)), sh, ebits) : {O.Left(Gr.U(g), _) == t2 : U32};
    Nu.left(sh, g)) : {Ti.AllV(v) == t2 : U32}}
  +ee = {(%Equal.sym(U32, Vi.DigE(v), Gr.U(1n+e), de) : {U32.sub(_, t1) == t3 : U32};
    %Equal.sym(U32, t1, Gr.U(sh), esub) : {U32.sub(Gr.U(1n+e), _) == t3 : U32};
    {==}) : {Ti.AllE(v) == t3 : U32}}
  +top2 = {(%esh : Dg.Top(_, Q.times2(sh, g)); Dg.top.times2(k, sh, g, top)) : Dg.Top(23n, Q.times2(sh, g))}
  (sh, (lsh, (top2, (ev, ee))))

def norm.num(+x: U32, +s: Bool, +e: Nat, +g: Nat, +h: Vi.Number<x, s, e, g>) ->
  Sigma<&2, &2, Nat, sh => K.P2(L.Le(sh, 23n), K.P2(Dg.Top(23n, Q.times2(sh, g)), K.P2({Ti.AllV(Vi.Abs(x)) == Gr.U(Q.times2(sh, g)) : U32}, {Ti.AllE(Vi.Abs(x)) == U32.sub(Gr.U(1n+e), Gr.U(sh)) : U32})))>:
  match h:
    case Vi.Number{_, _, +fits, _, _, +some, _, _, +diga, _}:
      (+dv, de) = diga
      +ep = pos.pred(g, some)
      norm.of(Vi.Abs(x), e, g, fits, some, dv, de, Dg.some(24n, K.pred(g), (%Equal.sym(Nat, 1n+K.pred(g), g, ep) : Ne.Fits(24n, _); fits)))

def norm.nz.from(+ax: U32, +ay: U32, hpos: {Vi.Abs(ay) == ay : U32}, h0: K.No(U32.is_ne(Ti.Is.nan(ax, ay), 0)), h1: K.No(U32.is_ne(Ti.Is.inf(ax, ay), 0)), h2: K.Yes(U32.is_ne(Ti.Both.nz(ax, ay), 0))) ->
  K.No(U32.is_eq(Ti.AllV(ay), 0)):
  -t1 = K.No(U32.is_eq(Ti.AllV(ay), 0))
  +t0 = U32.or(U32.and(Me.Bit.of2(ax), Me.Bit(U32.is_eq(ay, 0))), U32.and(Me.Bit(U32.is_eq(ax, 0)), Me.Bit.of2(ay)))
  +h0r = K.p2.snd(K.No(U32.is_lt(2139095040, ax)), K.No(U32.is_ne(U32.or(Me.Bit(U32.is_lt(2139095040, ay)), t0), 0)),
    or.eq.zero.b(U32.is_lt(2139095040, ax), U32.or(Me.Bit(U32.is_lt(2139095040, ay)), t0), h0))
  +hnan = K.p2.fst(K.No(U32.is_lt(2139095040, ay)), K.No(U32.is_ne(t0, 0)),
    or.eq.zero.b(U32.is_lt(2139095040, ay), t0, h0r))
  +h1r = K.p2.snd(K.No(U32.is_eq(ax, 2139095040)), K.No(U32.is_ne(Me.Bit.of2(ay), 0)),
    or.eq.zero.b(U32.is_eq(ax, 2139095040), Me.Bit.of2(ay), h1))
  +hinf = By.bool(U32.is_eq(ay, 2139095040), b3 => @h4: K.Yes(U32.is_eq(Me.Bit(b3), 0)) -> K.No(b3), h4 => K.ff(K.No(True{}), h4), h4 => {==})(By.bool(U32.is_eq(Me.Bit.of2(ay), 0), b => @h: K.No(Bool.not(b)) -> K.Yes(b), h => {==}, h => K.ft(K.Yes(False{}), h))(h1r))
  +hnz = K.p2.snd(K.Yes(U32.is_ne(ax, 0)), K.Yes(U32.is_ne(ay, 0)),
    and.ne.zero.b(U32.is_ne(ax, 0), U32.is_ne(ay, 0), h2))
  {\{Vi.View.zero: +s => hy => (+y0 = Equal.trans(U32, ay, Vi.Abs(ay), 0, Equal.sym(U32, Vi.Abs(ay), ay, hpos), (%Equal.sym(U32, ay, Ro.Sign(s), hy) : {Vi.Abs(_) == 0 : U32}; Sadd.zero.abs(s))); K.ft(t1, (%y0 : K.No(U32.is_eq(_, 0)); By.bool(U32.is_eq(ay, 0), b2 => @h3: K.Yes(Bool.not(b2)) -> K.No(b2), h3 => K.ff(K.No(True{}), h3), h3 => {==})(hnz)))); \{Vi.View.inf: +s => hy => (+yi = Equal.trans(U32, ay, Vi.Abs(ay), 2139095040, Equal.sym(U32, Vi.Abs(ay), ay, hpos), (%Equal.sym(U32, ay, U32{Fi.Inf(s)}, hy) : {Vi.Abs(_) == 2139095040 : U32}; Sadd.inf.abs(s))); K.ft(t1, (%yi : K.No(U32.is_eq(_, 2139095040)); hinf))); \{Vi.View.nan: _ => _ => gt => (+lt = Sadd.cmp.gt.lt(ay, 2139095040, (%hpos : {U32.cmp(_, 2139095040) == GT{} : Cmp}; gt)); K.ft(t1, (%lt : K.No(_); hnan))); \{Vi.View.number: s => +e => +g => h5 => {\{Tuple: +sh => \{Tuple: _ => \{Tuple: +top2 => \{Tuple: ev => _ => (%hpos : K.No(U32.is_eq(Ti.AllV(_), 0)); %Equal.sym(U32, Ti.AllV(Vi.Abs(ay)), Gr.U(Q.times2(sh, g)), ev) : K.No(U32.is_eq(_, 0)); +fb = Nu.small(24n, Q.times2(sh, g), {==}, Dg.fits.of(23n, Q.times2(sh, g), top2)); (%Vi.some.of(Q.times2(sh, g), top2) : {U32.is_eq(Gr.U(Q.times2(sh, g)), 0) == _ : Bool}; Nu.eq(Q.times2(sh, g), 0n, fb, {==}))); \{}}; \{}}; \{}}; \{}} : @nm2: Sigma<&2, &2, Nat, sh2 => K.P2(L.Le(sh2, 23n), K.P2(Dg.Top(23n, Q.times2(sh2, g)), K.P2({Ti.AllV(Vi.Abs(ay)) == Gr.U(Q.times2(sh2, g)) : U32}, {Ti.AllE(Vi.Abs(ay)) == U32.sub(Gr.U(1n+e), Gr.U(sh2)) : U32})))> -> t1}(norm.num(ay, s, e, g, h5)); \{}}}}} : @v2: Vi.View<ay> -> t1}(Vi.view(ay))

# Run of Float.times for div
# --------------------------

# k more digits of the quotient
def part(+n: U32, +k: Nat, -P: R.End() -> Data, +o: St.Frame, +m: Mm.Buffers, +c: Sh.Code, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32,
  hx: {Me.Bin.eval(Sh.Bin.shl{}, xl, n) == Some{O.Left(xl, k)} : Maybe<&2, U32>}, hf: {Me.Bin.eval(Sh.Bin.shl{}, fm, n) == Some{O.Left(fm, k)} : Maybe<&2, U32>},
  +hb: K.No(U32.is_eq(yl, 0)),
  next: P(R.Run(c, 0, 0, St.V(o, StepR(k, xl, yl), xh, yl, yh, rl, O.Left(xl, k), w, fs, fe, StepQ(k, fm, xl, yl)), m))) ->
  P(R.Run(Ma.Digits.next(n, c), 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m)):
  +t3 = St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm)
  +t2 = Ma.Mod(Ma.V(Ma.U()), Ma.Y())
  +t1 = Ma.Add(Ma.Shl(Ma.V(Ma.FM()), n), Ma.Div(Ma.V(Ma.U()), Ma.Y()))
  +u1 = O.Left(xl, k)
  +vs = St.V(o, xl, xh, yl, yh, rl, u1, w, fs, fe, fm)
  +v2 = St.V(o, xl, xh, yl, yh, rl, u1, w, fs, fe, StepQ(k, fm, xl, yl))
  R.set(P, Ma.U(), Ma.Shl(Ma.X(), n), Ma.Let(Ma.FM(), t1, Ma.Let(Ma.XL(), t2, c)), 0, 0,
    t3, m, u1, R.bin(Sh.Bin.shl{}, Ma.X(), Ma.K(n), t3, m, xl, n, u1, {==}, {==}, hx),
  R.set(P, Ma.FM(), t1, Ma.Let(Ma.XL(), t2, c), 0, 0, vs, m, StepQ(k, fm, xl, yl),
    R.bin(Sh.Bin.add{}, Ma.Shl(Ma.V(Ma.FM()), n), Ma.Div(Ma.V(Ma.U()), Ma.Y()), vs, m, O.Left(fm, k), U32.div(u1, yl), StepQ(k, fm, xl, yl), R.bin(Sh.Bin.shl{}, Ma.V(Ma.FM()), Ma.K(n), vs, m, fm, n, O.Left(fm, k), {==}, {==}, hf),
      R.bin(Sh.Bin.div{}, Ma.V(Ma.U()), Ma.Y(), vs, m, u1, yl, U32.div(u1, yl), {==}, {==}, Wo.quot(u1, yl, hb)), {==}),
  R.set(P, Ma.XL(), t2, c, 0, 0, v2, m, StepR(k, xl, yl),
    R.bin(Sh.Bin.mod{}, Ma.V(Ma.U()), Ma.Y(), v2, m, u1, yl, StepR(k, xl, yl), {==}, {==}, Wo.rest(u1, yl, hb)),
  next)))

def Last() -> Sh.Code:
  Ma.Let(Ma.FM(), Ma.Join(Ma.V(Ma.FM()), Ma.Ne(Ma.X(), Ma.K(0))), Ma.Let(Ma.FE(), Ma.Add(Ma.Sub(Ma.XH(), Ma.YH()), Ma.K(132)), Ma.End()))

# Division arithmetic on Nat
# --------------------------

def div.fm.step(+n: Nat, +fm: Nat, +x: Nat, +a: Nat, +c: Nat, +k: Nat, +ln: L.Le(n, 8n), +fb: Ne.Fits(24n, 1n+c), +fx: Ne.Fits(24n, x),
  +hinv: Dg.Eq(Q.times2(k, a), Nat.add(Nat.mul(fm, 1n+c), x)),
  -G: Data,
  go: @+q: Nat -> @+r: Nat ->
    @+hi: Dg.Eq(Q.times2(Nat.add(k, n), a), Nat.add(Nat.mul(q, 1n+c), r)) ->
    @+hr: L.Le(r, c) -> @+fr: Ne.Fits(24n, r) ->
    @+eq: {StepQ(n, Gr.U(fm), Gr.U(x), Gr.U(1n+c)) == Gr.U(q) : U32} ->
    @+er: {StepR(n, Gr.U(x), Gr.U(1n+c)) == Gr.U(r) : U32} -> G) -> G:
  -t4 = Gr.U(Q.times2(n, fm))
  {\{Tuple: i => \{Tuple: hr2 => \{Tuple: fr2 => \{Tuple: eq2 => er2 => go(Nat.add(Q.times2(n, fm), Nat.div(Q.times2(n, x), 1n+c)))(Nat.mod(Q.times2(n, x), 1n+c))(i)(hr2)(fr2)(eq2)(er2); \{}}; \{}}; \{}}; \{}} : @s2: K.P2(Dg.Eq(Q.times2(Nat.add(k, n), a), Nat.add(Nat.mul(Nat.add(Q.times2(n, fm), Nat.div(Q.times2(n, x), 1n+c)), 1n+c), Nat.mod(Q.times2(n, x), 1n+c))), K.P2(L.Le(Nat.mod(Q.times2(n, x), 1n+c), c), K.P2(Ne.Fits(24n, Nat.mod(Q.times2(n, x), 1n+c)), K.P2({StepQ(n, Gr.U(fm), Gr.U(x), Gr.U(1n+c)) == Gr.U(Nat.add(Q.times2(n, fm), Nat.div(Q.times2(n, x), 1n+c))) : U32}, {StepR(n, Gr.U(x), Gr.U(1n+c)) == Gr.U(Nat.mod(Q.times2(n, x), 1n+c)) : U32})))) -> G}((+nx = Q.times2(n, x); +fnx = Nu.small(Nat.add(n, 24n), nx, L.le([n], [L.F{L.V{0n}, L.C{8n}}], L.P{L.V{0n}, L.C{24n}}, L.C{32n}, (ln, {==})), D.fits.times2(n, 24n, x, fx)); +fb32 = Nu.small(24n, 1n+c, {==}, fb); +qd = Nat.div(nx, 1n+c); -t1 = Nat.add(Q.times2(n, fm), qd); +rd = Nat.mod(nx, 1n+c); -t3 = Nat.add(Nat.mul(qd, 1n+c), rd); -t2 = Nat.add(Nat.mul(t1, 1n+c), rd); +dis = Dv.divmod.is(nx, c); +ed = K.p2.fst(Dg.Eq(nx, t3), L.Le(rd, c), dis); +hrd = K.p2.snd(Dg.Eq(nx, t3), L.Le(rd, c), dis); +frd = N.fits.le(24n, rd, 1n+c, L.le([rd, c], [L.F{L.V{0n}, L.V{1n}}], L.V{0n}, L.P{L.C{1n}, L.V{1n}}, (hrd, {==})), fb); +einv = {(%Equal.sym(Nat, Q.times2(Nat.add(k, n), a), Q.times2(n, Q.times2(k, a)), D.times2.add(k, n, a)) : Dg.Eq(_, t2); %Equal.sym(Nat, Q.times2(k, a), Nat.add(Nat.mul(fm, 1n+c), x), hinv) : Dg.Eq(Q.times2(n, _), t2); %Equal.sym(Nat, Q.times2(n, Nat.add(Nat.mul(fm, 1n+c), x)), Nat.add(Q.times2(n, Nat.mul(fm, 1n+c)), nx), D.times2.sum(n, Nat.mul(fm, 1n+c), x)) : Dg.Eq(_, t2); %D.mul.times2.l(n, fm, 1n+c) : Dg.Eq(Nat.add(_, nx), t2); %Equal.sym(Nat, nx, t3, ed) : Dg.Eq(Nat.add(Nat.mul(Q.times2(n, fm), 1n+c), _), t2); %Equal.sym(Nat, Nat.mul(t1, 1n+c), Nat.add(Nat.mul(Q.times2(n, fm), 1n+c), Nat.mul(qd, 1n+c)), L.mul.add(Q.times2(n, fm), qd, 1n+c)) : Dg.Eq(Nat.add(Nat.mul(Q.times2(n, fm), 1n+c), t3), Nat.add(_, rd)); L.eq([Nat.mul(Q.times2(n, fm), 1n+c), Nat.mul(qd, 1n+c), rd], [], L.p.V(), L.p.P3(), {==})) : Dg.Eq(Q.times2(Nat.add(k, n), a), t2)}; +eqq = {(%Equal.sym(U32, O.Left(Gr.U(fm), n), t4, Nu.left(n, fm)) : {U32.add(_, U32.div(O.Left(Gr.U(x), n), Gr.U(1n+c))) == Gr.U(t1) : U32}; %Equal.sym(U32, O.Left(Gr.U(x), n), Gr.U(nx), Nu.left(n, x)) : {U32.add(t4, U32.div(_, Gr.U(1n+c))) == Gr.U(t1) : U32}; %Equal.sym(U32, U32.div(Gr.U(nx), Gr.U(1n+c)), Gr.U(qd), (%N.u32.from(nx) : {U32.div(_, Gr.U(1n+c)) == Gr.U(Nat.div(nx, 1n+c)) : U32}; %N.u32.from(1n+c) : {U32.div(Su.U(nx), _) == Gr.U(Nat.div(nx, 1n+c)) : U32}; %N.u32.from(Nat.div(nx, 1n+c)) : {U32.div(Su.U(nx), Su.U(1n+c)) == _ : U32}; Dv.u32.div(nx, 1n+c, fnx, fb32))) : {U32.add(t4, _) == Gr.U(t1) : U32}; Equal.sym(U32, Gr.U(t1), U32.add(t4, Gr.U(qd)), Gr.nat(Q.times2(n, fm), qd))) : {StepQ(n, Gr.U(fm), Gr.U(x), Gr.U(1n+c)) == Gr.U(t1) : U32}}; +eqr = {(%Equal.sym(U32, O.Left(Gr.U(x), n), Gr.U(nx), Nu.left(n, x)) : {U32.mod(_, Gr.U(1n+c)) == Gr.U(rd) : U32}; (%N.u32.from(nx) : {U32.mod(_, Gr.U(1n+c)) == Gr.U(Nat.mod(nx, 1n+c)) : U32}; %N.u32.from(1n+c) : {U32.mod(Su.U(nx), _) == Gr.U(Nat.mod(nx, 1n+c)) : U32}; %N.u32.from(Nat.mod(nx, 1n+c)) : {U32.mod(Su.U(nx), Su.U(1n+c)) == _ : U32}; Dv.u32.mod(nx, 1n+c, fnx, fb32))) : {StepR(n, Gr.U(x), Gr.U(1n+c)) == Gr.U(rd) : U32}}; (einv, (hrd, (frd, (eqq, eqr))))))

# Scaling and losing bits of a quotient
# -------------------------------------

def double.is.zero(m: Nat) -> {Nat.is_eq(Nat.double(m), 0n) == Nat.is_eq(m, 0n) : Bool}:
  match m:
    case 0n:
      {==}
    case 1n+_:
      {==}

def times2.le(k: Nat, +a: Nat, +b: Nat, h: L.Le(a, b)) -> L.Le(Q.times2(k, a), Q.times2(k, b)):
  match k:
    case 0n:
      h
    case 1n++p:
      +ih = times2.le(p, a, b, h)
      %Q.times2.out(p, a) : L.Le(_, Q.times2(1n+p, b))
      %Q.times2.out(p, b) : L.Le(Nat.double(Q.times2(p, a)), _)
      L.le([Q.times2(p, a), Q.times2(p, b)], [L.F{L.V{0n}, L.V{1n}}, L.F{L.V{0n}, L.V{1n}}], L.T{L.V{0n}}, L.T{L.V{1n}}, (ih, (ih, {==})))

def div.scale(+k: Nat, +a: Nat, +c: Nat) ->
  K.P2(Dg.Eq(Nat.div(Q.times2(k, a), Q.times2(k, 1n+c)), Nat.div(a, 1n+c)),
       Dg.Eq(Nat.mod(Q.times2(k, a), Q.times2(k, 1n+c)), Q.times2(k, Nat.mod(a, 1n+c)))):
  +q = Nat.div(a, 1n+c)
  +r = Nat.mod(a, 1n+c)
  -t2 = Nat.add(Nat.mul(q, 1n+c), r)
  +dis = Dv.divmod.is(a, c)
  +ea = K.p2.fst(Dg.Eq(a, t2), L.Le(r, c), dis)
  +hr = K.p2.snd(Dg.Eq(a, t2), L.Le(r, c), dis)
  +d = K.pred(Q.times2(k, 1n+c))
  -t1 = Nat.add(Nat.mul(q, 1n+d), Q.times2(k, r))
  +ed = Dv.top.pred(k, c)
  +e1 = {(%Equal.sym(Nat, a, t2, ea) : Dg.Eq(Q.times2(k, _), t1);
    %Equal.sym(Nat, Q.times2(k, t2), Nat.add(Q.times2(k, Nat.mul(q, 1n+c)), Q.times2(k, r)), D.times2.sum(k, Nat.mul(q, 1n+c), r)) : Dg.Eq(_, t1);
    %D.mul.times2.r(k, q, 1n+c) : Dg.Eq(Nat.add(_, Q.times2(k, r)), t1);
    Equal.cong(Nat, Nat, x => Nat.add(Nat.mul(q, x), Q.times2(k, r)), Q.times2(k, 1n+c), 1n+d, ed)) : Dg.Eq(Q.times2(k, a), t1)}
  +hlt = Sadd.times2.lt(k, r, 1n+c, hr)
  +hr2 = {(%ed : L.Le(1n+Q.times2(k, r), _); hlt) : L.Le(Q.times2(k, r), d)}
  %Equal.sym(Nat, Q.times2(k, 1n+c), 1n+d, ed) : K.P2(Dg.Eq(Nat.div(Q.times2(k, a), _), q), Dg.Eq(Nat.mod(Q.times2(k, a), _), Q.times2(k, r)))
  Dv.divmod.of(Q.times2(k, a), q, d, Q.times2(k, r), (e1, hr2))

def lose.div.if(ge: Bool, +a: Nat, +c: Nat, +q: Nat, +r: Nat, +ea: Dg.Eq(a, Nat.add(Nat.mul(q, 1n+c), r)), +hr: L.Le(r, c),
  +ege: {Nat.is_le(1n+c, Nat.double(r)) == ge : Bool}) ->
  Dg.Eq(Dg.Lose(1n, Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Nat.double(a), 1n+c), 0n)), Nat.div(Nat.double(a), 1n+c))),
        Dg.Jam.of2(r, q)):
  match ge:
    case False{}:
      -t3 = Nat.div(Nat.double(a), 1n+c)
      -t2 = Nat.mul(Nat.double(q), 1n+c)
      -t1 = Nat.mod(Nat.double(a), 1n+c)
      +hlt = Dv.le.less(c, Nat.double(r), ege)
      +e2 = {(%Equal.sym(Nat, a, Nat.add(Nat.mul(q, 1n+c), r), ea) : Dg.Eq(Nat.double(_), Nat.add(t2, Nat.double(r)));
        %Equal.sym(Nat, t2, Nat.double(Nat.mul(q, 1n+c)), D.mul.even(q, 1n+c)) : Dg.Eq(Nat.double(Nat.add(Nat.mul(q, 1n+c), r)), Nat.add(_, Nat.double(r)));
        D.double.add(Nat.mul(q, 1n+c), r)) : Dg.Eq(Nat.double(a), Nat.add(t2, Nat.double(r)))}
      +dm = Dv.divmod.of(Nat.double(a), Nat.double(q), c, Nat.double(r), (e2, hlt))
      +dq = K.p2.fst(Dg.Eq(t3, Nat.double(q)), Dg.Eq(t1, Nat.double(r)), dm)
      +dr = K.p2.snd(Dg.Eq(t3, Nat.double(q)), Dg.Eq(t1, Nat.double(r)), dm)
      %Equal.sym(Nat, t3, Nat.double(q), dq) : Dg.Eq(Dg.Lose(1n, Dg.Jam(Bool.not(Nat.is_eq(t1, 0n)), _)), Dg.Jam.of2(r, q))
      %Equal.sym(Nat, t1, Nat.double(r), dr) : Dg.Eq(Dg.Lose(1n, Dg.Jam(Bool.not(Nat.is_eq(_, 0n)), Nat.double(q))), Dg.Jam.of2(r, q))
      %Equal.sym(Bool, Nat.is_eq(Nat.double(r), 0n), Nat.is_eq(r, 0n), double.is.zero(r)) : Dg.Eq(Dg.Lose(1n, Dg.Jam(Bool.not(_), Nat.double(q))), Dg.Jam.of2(r, q))
      +b = Bool.not(Nat.is_eq(r, 0n))
      %Equal.sym(Bool, Q.odd(Dg.Jam(b, Nat.double(q))), Bool.or(b, Q.odd(Nat.double(q))), Dg.jam.odd(b, Nat.double(q))) : Dg.Eq(Dg.Jam(_, Q.half(Dg.Jam(b, Nat.double(q)))), Dg.Jam(b, q))
      %Equal.sym(Bool, Q.odd(Nat.double(q)), ge, Dg.odd.double(q)) : Dg.Eq(Dg.Jam(Bool.or(b, _), Q.half(Dg.Jam(b, Nat.double(q)))), Dg.Jam(b, q))
      %Equal.sym(Bool, Bool.or(b, ge), b, K.or.f(b)) : Dg.Eq(Dg.Jam(_, Q.half(Dg.Jam(b, Nat.double(q)))), Dg.Jam(b, q))
      %Equal.sym(Nat, Q.half(Dg.Jam(b, Nat.double(q))), Q.half(Nat.double(q)), Dg.half.jam(b, Nat.double(q))) : Dg.Eq(Dg.Jam(b, _), Dg.Jam(b, q))
      %Equal.sym(Nat, Q.half(Nat.double(q)), q, D.half.double(q)) : Dg.Eq(Dg.Jam(b, _), Dg.Jam(b, q))
      {==}
    case True{}:
      -t6 = Nat.div(Nat.double(a), 1n+c)
      -t5 = Nat.mod(Nat.double(a), 1n+c)
      +r2 = Nat.sub(Nat.double(r), 1n+c)
      -t4 = Nat.add(Nat.mul(1n+Nat.double(q), 1n+c), r2)
      +es = K.le.sub(1n+c, Nat.double(r), ege)
      +e2 = {(%Equal.sym(Nat, a, Nat.add(Nat.mul(q, 1n+c), r), ea) : Dg.Eq(Nat.double(_), t4);
        %Equal.sym(Nat, Nat.double(Nat.add(Nat.mul(q, 1n+c), r)), Nat.add(Nat.double(Nat.mul(q, 1n+c)), Nat.double(r)), D.double.add(Nat.mul(q, 1n+c), r)) : Dg.Eq(_, t4);
        %D.mul.even(q, 1n+c) : Dg.Eq(Nat.add(_, Nat.double(r)), t4);
        L.eq([Nat.mul(Nat.double(q), 1n+c), r, c, r2], [L.F{L.T{L.V{1n}}, L.P{L.P{L.C{1n}, L.V{2n}}, L.V{3n}}}], L.P{L.V{0n}, L.T{L.V{1n}}}, L.P{L.P{L.P{L.C{1n}, L.V{2n}}, L.V{0n}}, L.V{3n}}, (L.flip(L.P{L.P{L.C{1n}, L.V{2n}}, L.V{3n}}, L.T{L.V{1n}}, [Nat.mul(Nat.double(q), 1n+c), r, c, r2], es), {==}))) : Dg.Eq(Nat.double(a), t4)}
      +hr2 = {L.le([r2, c, r], [L.F{L.V{2n}, L.V{1n}}, L.F{L.V{2n}, L.V{1n}}, L.F{L.P{L.P{L.C{1n}, L.V{1n}}, L.V{0n}}, L.T{L.V{2n}}}], L.V{0n}, L.V{1n}, (hr, (hr, (L.eq.le(L.Ev(L.P{L.P{L.C{1n}, L.V{1n}}, L.V{0n}}, [r2, c, r]), L.Ev(L.T{L.V{2n}}, [r2, c, r]), es), {==})))) : L.Le(r2, c)}
      +dm = Dv.divmod.of(Nat.double(a), 1n+Nat.double(q), c, r2, (e2, hr2))
      +dq = K.p2.fst(Dg.Eq(t6, 1n+Nat.double(q)), Dg.Eq(t5, r2), dm)
      +dr = K.p2.snd(Dg.Eq(t6, 1n+Nat.double(q)), Dg.Eq(t5, r2), dm)
      +rnz = Vi.is.zero.no(r, By.nat(r, r3 => @h: L.Le(1n+c, Nat.double(r3)) -> L.Le(1n, r3), h => K.ff(L.Le(1n, 0n), h), p => h => K.le.of_zero(p))(ege))
      +b2 = Bool.not(Nat.is_eq(r2, 0n))
      %Equal.sym(Nat, t6, 1n+Nat.double(q), dq) : Dg.Eq(Dg.Lose(1n, Dg.Jam(Bool.not(Nat.is_eq(t5, 0n)), _)), Dg.Jam.of2(r, q))
      %Equal.sym(Nat, t5, r2, dr) : Dg.Eq(Dg.Lose(1n, Dg.Jam(Bool.not(Nat.is_eq(_, 0n)), 1n+Nat.double(q))), Dg.Jam.of2(r, q))
      %Equal.sym(Bool, Nat.is_eq(r, 0n), False{}, rnz) : Dg.Eq(Dg.Lose(1n, Dg.Jam(b2, 1n+Nat.double(q))), Dg.Jam(Bool.not(_), q))
      %Equal.sym(Bool, Q.odd(Dg.Jam(b2, 1n+Nat.double(q))), Bool.or(b2, Q.odd(1n+Nat.double(q))), Dg.jam.odd(b2, 1n+Nat.double(q))) : Dg.Eq(Dg.Jam(_, Q.half(Dg.Jam(b2, 1n+Nat.double(q)))), Dg.Jam(ge, q))
      %Equal.sym(Bool, Q.odd(1n+Nat.double(q)), ge, Q.bit.odd(True{}, q)) : Dg.Eq(Dg.Jam(Bool.or(b2, _), Q.half(Dg.Jam(b2, 1n+Nat.double(q)))), Dg.Jam(ge, q))
      %Equal.sym(Bool, Bool.or(b2, ge), ge, K.or.t(b2)) : Dg.Eq(Dg.Jam(_, Q.half(Dg.Jam(b2, 1n+Nat.double(q)))), Dg.Jam(ge, q))
      %Equal.sym(Nat, Q.half(Dg.Jam(b2, 1n+Nat.double(q))), Q.half(1n+Nat.double(q)), Dg.half.jam(b2, 1n+Nat.double(q))) : Dg.Eq(Dg.Jam(ge, _), Dg.Jam(ge, q))
      %Equal.sym(Nat, Q.half(1n+Nat.double(q)), q, Q.bit.half(ge, q)) : Dg.Eq(Dg.Jam(ge, _), Dg.Jam(ge, q))
      {==}

def lose.div(k: Nat, +a: Nat, +c: Nat) ->
  Dg.Eq(Dg.Lose(k, Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Q.times2(k, a), 1n+c), 0n)), Nat.div(Q.times2(k, a), 1n+c))),
        Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(a, 1n+c), 0n)), Nat.div(a, 1n+c))):
  match k:
    case 0n:
      {==}
    case 1n++p:
      -t2 = Bool.not(Nat.is_eq(Nat.mod(a, 1n+c), 0n))
      -t1 = Dg.Eq(Q.times2(p, a), Nat.add(Nat.mul(Nat.div(Q.times2(p, a), 1n+c), 1n+c), Nat.mod(Q.times2(p, a), 1n+c)))
      %Q.times2.out(p, a) : Dg.Eq(Dg.Lose(1n+p, Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(_, 1n+c), 0n)), Nat.div(_, 1n+c))), Dg.Jam(t2, Nat.div(a, 1n+c)))
      %Equal.sym(Nat, Dg.Lose(Nat.add(1n, p), Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Nat.double(Q.times2(p, a)), 1n+c), 0n)), Nat.div(Nat.double(Q.times2(p, a)), 1n+c))),
        Dg.Lose(p, Dg.Lose(1n, Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Nat.double(Q.times2(p, a)), 1n+c), 0n)), Nat.div(Nat.double(Q.times2(p, a)), 1n+c)))),
        Dg.lose.add(1n, p, Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Nat.double(Q.times2(p, a)), 1n+c), 0n)), Nat.div(Nat.double(Q.times2(p, a)), 1n+c)))) :
        Dg.Eq(_, Dg.Jam(t2, Nat.div(a, 1n+c)))
      %Equal.sym(Nat, Dg.Lose(1n, Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Nat.double(Q.times2(p, a)), 1n+c), 0n)), Nat.div(Nat.double(Q.times2(p, a)), 1n+c))),
        Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Q.times2(p, a), 1n+c), 0n)), Nat.div(Q.times2(p, a), 1n+c)),
        (+dis = Dv.divmod.is(Q.times2(p, a), c); +ea = K.p2.fst(t1, L.Le(Nat.mod(Q.times2(p, a), 1n+c), c), dis); +hr = K.p2.snd(t1, L.Le(Nat.mod(Q.times2(p, a), 1n+c), c), dis); lose.div.if(Nat.is_le(1n+c, Nat.double(Nat.mod(Q.times2(p, a), 1n+c))), Q.times2(p, a), c, Nat.div(Q.times2(p, a), 1n+c), Nat.mod(Q.times2(p, a), 1n+c), ea, hr, {==}))) : Dg.Eq(Dg.Lose(p, _), Dg.Jam(t2, Nat.div(a, 1n+c)))
      lose.div(p, a, c)

def top.ge(k: Nat, +n: Nat, +b1: Nat, +hb1: Dg.Eq(1n, b1), +h: Dg.Top(k, n)) -> L.Le(Q.times2(k, b1), n):
  match k:
    case 0n:
      %hb1 : L.Le(_, n)
      %Equal.sym(Nat, n, 1n, h) : L.Le(1n, _)
      {==}
    case 1n++p:
      +t2: L.Hy = L.F{L.V{0n}, L.V{1n}}
      +t1 = top.ge(p, Q.half(n), b1, hb1, h)
      %Q.times2.out(p, b1) : L.Le(_, n)
      %Q.halves(n) : L.Le(Nat.double(Q.times2(p, b1)), _)
      By.bool(Q.odd(n), b => L.Le(Nat.double(Q.times2(p, b1)), Q.bit(b, Q.half(n))), L.le([Q.times2(p, b1), Q.half(n)], [t2, t2], L.T{L.V{0n}}, L.P{L.C{1n}, L.T{L.V{1n}}}, (t1, (t1, {==}))), L.le([Q.times2(p, b1), Q.half(n)], [t2, t2], L.T{L.V{0n}}, L.T{L.V{1n}}, (t1, (t1, {==}))))

def mul.one.r(a: Nat, +b1: Nat, +hb1: Dg.Eq(1n, b1)) -> Dg.Eq(Nat.mul(a, b1), a):
  match a:
    case 0n:
      {==}
    case 1n++p:
      %Equal.sym(Nat, Nat.mul(p, b1), p, mul.one.r(p, b1, hb1)) : Dg.Eq(Nat.add(b1, _), 1n+p)
      %hb1 : Dg.Eq(Nat.add(_, p), 1n+p)
      {==}

def fits.lt.pow(+k: Nat, +n: Nat, +b1: Nat, +hb1: Dg.Eq(1n, b1), +h: Ne.Fits(k, n)) -> L.Le(1n+n, Q.times2(k, b1)):
  %mul.one.r(1n+n, b1, hb1) : L.Le(_, Q.times2(k, b1))
  Su.mul.le(k, n, b1, h)

def times2.lt.cancel(k: Nat, +a: Nat, +b: Nat, h: L.Le(1n+Q.times2(k, a), Q.times2(k, b))) -> L.Le(1n+a, b):
  match k:
    case 0n:
      h
    case 1n++p:
      -t1 = Nat.double(Q.times2(p, b))
      +h1 = {(%Equal.sym(Nat, Nat.double(Q.times2(p, a)), Q.times2(1n+p, a), Q.times2.out(p, a)) : L.Le(1n+_, t1); %Equal.sym(Nat, t1, Q.times2(1n+p, b), Q.times2.out(p, b)) : L.Le(1n+Q.times2(1n+p, a), _); h) : L.Le(1n+Nat.double(Q.times2(p, a)), t1)}
      times2.lt.cancel(p, a, b, Sadd.double.lt(Q.times2(p, a), Q.times2(p, b), h1))

# Strict bound: if 1n+n <= Q.times2(k, m) then 1n+Q.halved(k, n) <= m
def halved.lt(k: Nat, +n: Nat, +m: Nat, h: L.Le(1n+n, Q.times2(k, m))) -> L.Le(1n+Q.halved(k, n), m):
  match k:
    case 0n:
      h
    case 1n++p:
      +h1 = {(%Equal.sym(Nat, Nat.double(Q.times2(p, m)), Q.times2(1n+p, m), Q.times2.out(p, m)) : L.Le(1n+n, _); h) : L.Le(1n+n, Nat.double(Q.times2(p, m)))}
      +h2 = K.lt.le(Q.half(n), Q.times2(p, m), D.lt.unbit(Q.odd(n), Q.half(n), Q.times2(p, m), (%Equal.sym(Nat, Q.bit(Q.odd(n), Q.half(n)), n, Q.halves(n)) : K.Yes(Nat.is_lt(_, Nat.double(Q.times2(p, m)))); K.le.lt(n, Nat.double(Q.times2(p, m)), h1))))
      halved.lt(p, Q.half(n), m, h2)

def div.q.top.of(h25: Nat, +q: Nat, +eq: Dg.Eq(Q.halved(25n, q), h25), +lo: L.Le(1n, h25), +hi: L.Le(1n+h25, 4n)) ->
  Sigma<&2, &2, Nat, j => K.P2(L.Le(25n, j), K.P2(L.Le(j, 26n), Dg.Top(j, q)))>:
  match h25:
    case 0n:
      K.ff(Sigma<&2, &2, Nat, j => K.P2(L.Le(25n, j), K.P2(L.Le(j, 26n), Dg.Top(j, q)))>, lo)
    case 1n:
      (25n, ({==}, ({==}, eq)))
    case 2n:
      (26n, ({==}, ({==}, (%Equal.sym(Nat, Q.halved(26n, q), Q.half(Q.halved(25n, q)), Dg.halved.add(25n, 1n, q)) : Dg.Eq(_, 1n); %Equal.sym(Nat, Q.halved(25n, q), 2n, eq) : Dg.Eq(Q.half(_), 1n); {==}))))
    case 3n:
      (26n, ({==}, ({==}, (%Equal.sym(Nat, Q.halved(26n, q), Q.half(Q.halved(25n, q)), Dg.halved.add(25n, 1n, q)) : Dg.Eq(_, 1n); %Equal.sym(Nat, Q.halved(25n, q), 3n, eq) : Dg.Eq(Q.half(_), 1n); {==}))))
    case 4n+_:
      K.ff(Sigma<&2, &2, Nat, j => K.P2(L.Le(25n, j), K.P2(L.Le(j, 26n), Dg.Top(j, q)))>, hi)

# Pure numeric case
# -----------------

def pure.num.at(+sx: Bool, +ex: Nat, +gx: Nat, +shx: Nat, +sy: Bool, +ey: Nat, +gy: Nat, +shy: Nat, +c0: Nat,
  +hc0: {c0 == U32.to_nat(65234) : Nat},
  +fx: Ne.Fits(24n, gx), +mx: L.Le(ex, 253n), +lshx: L.Le(shx, 23n), +ta: Dg.Top(23n, Q.times2(shx, gx)),
  +fy: Ne.Fits(24n, gy), +my: L.Le(ey, 253n), +lshy: L.Le(shy, 23n), +tb: Dg.Top(23n, Q.times2(shy, gy)),
  +nzy: K.No(Nat.is_eq(gy, 0n)),
  qt: Sigma<&2, &2, Nat, j => K.P2(L.Le(25n, j), K.P2(L.Le(j, 26n), Dg.Top(j, Nat.div(Q.times2(26n, Q.times2(shx, gx)), 1n+K.pred(Q.times2(shy, gy))))))>) ->
  {Ro.Round(Ro.Sign(Bool.xor(sx, sy)), DivFE(U32.sub(Gr.U(1n+ex), Gr.U(shx)), U32.sub(Gr.U(1n+ey), Gr.U(shy))), DivFM(Gr.U(Q.times2(shx, gx)), Gr.U(Q.times2(shy, gy)))) ==
    Out.num(sx, sy, gx, ex, gy, ey) : U32}:
  (+j, jt) = qt
  (+lj25, jt2) = jt
  (+lj26, topq) = jt2
  +t28: Gr.G = Gr.G.n{L.V{2n}}
  +t27: Gr.G = Gr.G.n{L.V{4n}}
  -t26 = U32.add(U32.add(Gr.U(ex), Gr.U(shy)), Gr.U(j))
  +t22: L.E = L.P{L.P{L.V{4n}, L.V{5n}}, L.V{3n}}
  +t16 = K.le.sub(1n, j, L.le([j], [L.F{L.C{25n}, L.V{0n}}], L.C{1n}, L.V{0n}, (lj25, {==})))
  -t15 = N.from(73n, Q.times2(49n, gx))
  -t11 = Sd.Word.cat(49n, 24n, Word.zero(49n), N.from(24n, gx))
  -t10 = U32.add(U32.sub(U32.add(65234, 276), U32.add(Gr.U(ey), Gr.U(shx))), t26)
  +t5 = U32.add(U32.sub(U32.sub(Vi.Low(ex), Vi.Low(ey)), 49), 65536)
  +t3: Gr.G = Gr.G.a{Gr.G.s{Gr.G.s{Gr.a.n(), Gr.G.a{Gr.G.n{L.V{1n}}, Gr.G.k{65387}}}, Gr.G.k{49}}, Gr.G.k{65536}}
  +s = Bool.xor(sx, sy)
  +a = Q.times2(shx, gx)
  +b = Q.times2(shy, gy)
  -t29 = DivFM(Gr.U(a), Gr.U(b))
  +cb = K.pred(b)
  -t21 = StepR(0n, Gr.U(a), Gr.U(1n+cb))
  -t19 = StepR(8n, StepR.StepR(a, cb), Gr.U(1n+cb))
  -t18 = StepR.StepR(a, cb)
  -t13 = DivFM(Gr.U(a), Gr.U(1n+cb))
  -t2 = StepR(8n, t19, Gr.U(1n+cb))
  -t24 = StepR(2n, t2, Gr.U(1n+cb))
  -t1 = StepQ(8n, StepQ.StepQ(a, cb), t18, Gr.U(1n+cb))
  -t8 = StepQ(8n, t1, t19, Gr.U(1n+cb))
  +eb = pos.pred(b, Vi.some.of(b, tb))
  +tb1 = {(%Equal.sym(Nat, 1n+cb, b, eb) : Dg.Top(23n, _); tb) : Dg.Top(23n, 1n+cb)}
  +t12 = Dg.fits.of(23n, 1n+cb, tb1)
  +q = Nat.div(Q.times2(26n, a), 1n+cb)
  +r = Nat.mod(Q.times2(26n, a), 1n+cb)
  +m = Dg.Jam.of2(r, q)
  +efm = {(%eb : {DivFM(Gr.U(a), Gr.U(_)) == Gr.U(m) : U32}; div.fm.step(0n, 0n, a, a, cb, 0n, {==}, t12, Dg.fits.of(23n, a, ta), {==}, {t13 == u.Jam(a, cb) : U32}, +q1 => +r1 => i1 => _ => fr1 => eq1 => +er1 => div.fm.step(8n, q1, r1, a, cb, 0n, {==}, t12, fr1, i1, {t13 == u.Jam(a, cb) : U32}, +q2 => +r2 => i2 => _ => fr2 => eq2 => er2 => div.fm.step(8n, q2, r2, a, cb, 8n, {==}, t12, fr2, i2, {t13 == u.Jam(a, cb) : U32}, +q3 => +r3 => i3 => _ => fr3 => eq3 => er3 => div.fm.step(8n, q3, r3, a, cb, 16n, {==}, t12, fr3, i3, {t13 == u.Jam(a, cb) : U32}, +q4 => +r4 => i4 => _ => fr4 => eq4 => er4 => div.fm.step(2n, q4, r4, a, cb, 24n, {==}, t12, fr4, i4, {t13 == u.Jam(a, cb) : U32}, +q5 => +r5 => i5 => hr5 => fr5 => eq5 => er5 => (-t33 = Dg.Eq(Nat.mod(Q.times2(26n, a), 1n+cb), r5); (-t32 = Dg.Eq(Nat.div(Q.times2(26n, a), 1n+cb), q5); (-t25 = Bool.or(Q.odd(q5), True{}); (-t23 = U32.or(Gr.U(q5), Me.Bit(Bool.not(Nat.is_eq(r5, 0n)))); (+t7 = N.from(31n, Q.half(q5)); -t20 = Word.or(31n, t7, Word.zero(31n)); (+dm = Dv.divmod.of(Q.times2(26n, a), q5, cb, r5, (i5, hr5)); +dq = K.p2.fst(t32, t33, dm); +dr = K.p2.snd(t32, t33, dm); +eqf1 = {(%Equal.sym(U32, StepQ(0n, 0, Gr.U(a), Gr.U(1n+cb)), Gr.U(q1), eq1) : {StepQ(8n, _, t21, Gr.U(1n+cb)) == Gr.U(q2) : U32}; %Equal.sym(U32, t21, Gr.U(r1), er1) : {StepQ(8n, Gr.U(q1), _, Gr.U(1n+cb)) == Gr.U(q2) : U32}; eq2) : {StepQ.StepQ(a, cb) == Gr.U(q2) : U32}}; +erf1 = {(%Equal.sym(U32, t21, Gr.U(r1), er1) : {StepR(8n, _, Gr.U(1n+cb)) == Gr.U(r2) : U32}; er2) : {t18 == Gr.U(r2) : U32}}; +eqf2 = {(%Equal.sym(U32, StepQ.StepQ(a, cb), Gr.U(q2), eqf1) : {StepQ(8n, _, t18, Gr.U(1n+cb)) == Gr.U(q3) : U32}; %Equal.sym(U32, t18, Gr.U(r2), erf1) : {StepQ(8n, Gr.U(q2), _, Gr.U(1n+cb)) == Gr.U(q3) : U32}; eq3) : {t1 == Gr.U(q3) : U32}}; +erf2 = {(%Equal.sym(U32, t18, Gr.U(r2), erf1) : {StepR(8n, _, Gr.U(1n+cb)) == Gr.U(r3) : U32}; er3) : {t19 == Gr.U(r3) : U32}}; +eqf3 = {(%Equal.sym(U32, t1, Gr.U(q3), eqf2) : {StepQ(8n, _, t19, Gr.U(1n+cb)) == Gr.U(q4) : U32}; %Equal.sym(U32, t19, Gr.U(r3), erf2) : {StepQ(8n, Gr.U(q3), _, Gr.U(1n+cb)) == Gr.U(q4) : U32}; eq4) : {t8 == Gr.U(q4) : U32}}; +erf3 = {(%Equal.sym(U32, t19, Gr.U(r3), erf2) : {StepR(8n, _, Gr.U(1n+cb)) == Gr.U(r4) : U32}; er4) : {t2 == Gr.U(r4) : U32}}; +eqf4 = {(%Equal.sym(U32, t8, Gr.U(q4), eqf3) : {StepQ(2n, _, t2, Gr.U(1n+cb)) == Gr.U(q5) : U32}; %Equal.sym(U32, t2, Gr.U(r4), erf3) : {StepQ(2n, Gr.U(q4), _, Gr.U(1n+cb)) == Gr.U(q5) : U32}; eq5) : {StepQ(2n, t8, t2, Gr.U(1n+cb)) == Gr.U(q5) : U32}}; +erf4 = {(%Equal.sym(U32, t2, Gr.U(r4), erf3) : {StepR(2n, _, Gr.U(1n+cb)) == Gr.U(r5) : U32}; er5) : {t24 == Gr.U(r5) : U32}}; %Equal.sym(U32, StepQ(2n, t8, t2, Gr.U(1n+cb)), Gr.U(q5), eqf4) : {U32.or(_, Me.Bit(U32.is_ne(t24, 0))) == u.Jam(a, cb) : U32}; %Equal.sym(U32, t24, Gr.U(r5), erf4) : {U32.or(Gr.U(q5), Me.Bit(U32.is_ne(_, 0))) == u.Jam(a, cb) : U32}; %Equal.sym(Bool, U32.is_eq(Gr.U(r5), 0), Nat.is_eq(r5, 0n), Nu.eq(r5, 0n, Nu.small(24n, r5, {==}, fr5), {==})) : {U32.or(Gr.U(q5), Me.Bit(Bool.not(_))) == u.Jam(a, cb) : U32}; %Equal.sym(Nat, Nat.div(Q.times2(26n, a), 1n+cb), q5, dq) : {t23 == Gr.U(Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Q.times2(26n, a), 1n+cb), 0n)), _)) : U32}; %Equal.sym(Nat, Nat.mod(Q.times2(26n, a), 1n+cb), r5, dr) : {t23 == Gr.U(Dg.Jam(Bool.not(Nat.is_eq(_, 0n)), q5)) : U32}; By.bool(Bool.not(Nat.is_eq(r5, 0n)), b2 => {U32.or(Gr.U(q5), Me.Bit(b2)) == Gr.U(Dg.Jam(b2, q5)) : U32}, (%Equal.sym(Word(32n), N.from(32n, q5), WCon{Q.odd(q5), t7}, Q.from.half(q5, 31n)) : {U32.or(U32{_}, 1) == Gr.U(Q.bit(True{}, Q.half(q5))) : U32}; %Equal.sym(Word(32n), N.from(32n, Q.bit(True{}, Q.half(q5))), WCon{True{}, t7}, Q.from.bit(True{}, Q.half(q5), 31n)) : {U32{WCon{t25, t20}} == U32{_} : U32}; (%W.con2.eq(31n, t25, True{}, t20, t7, K.or.t(Q.odd(q5)), W.or.zero(31n, t7)) : {U32{WCon{t25, t20}} == U32{_} : U32}; {==})), H.u32.or.zero(Gr.U(q5))))))))))))))) : {t29 == Gr.U(m) : U32}}
  +topm = {(+p = Nat.sub(j, 1n); +ep = t16; %ep : Dg.Top(_, Dg.Jam.of2(r, q)); %Equal.sym(Nat, Q.half(Dg.Jam.of2(r, q)), Q.half(q), Dg.half.jam(Bool.not(Nat.is_eq(r, 0n)), q)) : Dg.Eq(Q.halved(p, _), 1n); %Equal.sym(Nat, 1n+p, j, ep) : Dg.Eq(Q.halved(_, q), 1n); topq) : Dg.Top(j, Dg.Jam.of2(r, q))}
  +gspec = Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Q.times2(49n, gx), gy), 0n)), Nat.div(Q.times2(49n, gx), gy))
  +qspec = t5
  +diff = Nat.sub(Nat.add(23n, shy), shx)
  +ediff = K.le.sub(shx, Nat.add(23n, shy), L.le([shx, shy], [L.F{L.V{0n}, L.C{23n}}], L.V{0n}, L.P{L.C{23n}, L.V{1n}}, (lshx, {==})))
  +cy = K.pred(gy)
  -t9 = Dg.Eq(Nat.mod(Q.times2(shy, Q.times2(49n, gx)), Q.times2(shy, 1n+cy)), Q.times2(shy, Nat.mod(Q.times2(49n, gx), 1n+cy)))
  -t4 = Nat.div(Q.times2(shy, Q.times2(49n, gx)), Q.times2(shy, 1n+cy))
  -t30 = Dg.Eq(t4, Nat.div(Q.times2(49n, gx), 1n+cy))
  +ecy = pos.pred(gy, nzy)
  +esc1 = div.scale(shy, Q.times2(49n, gx), cy)
  +e49 = {(%D.times2.add(49n, shy, gx) : Dg.Eq(_, Q.times2(diff, Q.times2(26n, a)));
    %D.times2.add(26n, diff, a) : Dg.Eq(Q.times2(Nat.add(49n, shy), gx), _);
    %D.times2.add(shx, Nat.add(26n, diff), gx) : Dg.Eq(Q.times2(Nat.add(49n, shy), gx), _);
    (%L.eq([shy, shx, diff], [L.F{L.P{L.C{23n}, L.V{0n}}, L.P{L.V{1n}, L.V{2n}}}], L.P{L.C{49n}, L.V{0n}}, L.P{L.V{1n}, L.P{L.C{26n}, L.V{2n}}}, (L.flip(L.P{L.V{1n}, L.V{2n}}, L.P{L.C{23n}, L.V{0n}}, [shy, shx, diff], ediff), {==})) : {Q.times2(Nat.add(49n, shy), gx) == Q.times2(_, gx) : Nat}; {==})) : Dg.Eq(Q.times2(shy, Q.times2(49n, gx)), Q.times2(diff, Q.times2(26n, a)))}
  +egspec = {(%ecy : Dg.Eq(Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Q.times2(49n, gx), _), 0n)), Nat.div(Q.times2(49n, gx), _)), Jam.times2(diff, a, cb));
    %K.p2.fst(t30, t9, esc1) :
      Dg.Eq(Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Q.times2(49n, gx), 1n+cy), 0n)), _), Jam.times2(diff, a, cb));
    %D.times2.none(shy, Nat.mod(Q.times2(49n, gx), 1n+cy)) : Dg.Eq(Dg.Jam(Bool.not(_), t4), Jam.times2(diff, a, cb));
    %K.p2.snd(t30, t9, esc1) :
      Dg.Eq(Dg.Jam(Bool.not(Nat.is_eq(_, 0n)), t4), Jam.times2(diff, a, cb));
    %Equal.sym(Nat, 1n+cy, gy, ecy) : Dg.Eq(Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Q.times2(shy, Q.times2(49n, gx)), Q.times2(shy, _)), 0n)), Nat.div(Q.times2(shy, Q.times2(49n, gx)), Q.times2(shy, _))), Jam.times2(diff, a, cb));
    %Equal.sym(Nat, Q.times2(shy, Q.times2(49n, gx)), Q.times2(diff, Q.times2(26n, a)), e49) : Dg.Eq(Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(_, b), 0n)), Nat.div(_, b)), Jam.times2(diff, a, cb));
    %eb : Dg.Eq(Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Q.times2(diff, Q.times2(26n, a)), _), 0n)), Nat.div(Q.times2(diff, Q.times2(26n, a)), _)), Jam.times2(diff, a, cb));
    {==}) : Dg.Eq(gspec, Jam.times2(diff, a, cb))}
  +elose = {(%Equal.sym(Nat, gspec, Jam.times2(diff, a, cb), egspec) : Dg.Eq(Dg.Lose(diff, _), m);
    lose.div(diff, Q.times2(26n, a), cb)) : Dg.Eq(Dg.Lose(diff, gspec), m)}
  +k = Nat.add(j, diff)
  -t31 = U32.add(qspec, Gr.U(k))
  +topg = {(+p2 = Nat.sub(j, 1n); +ep2 = t16; %ep2 : Dg.Top(Nat.add(_, diff), gspec); %Dg.halved.lose(p2, diff, gspec) : Dg.Eq(_, 1n); %Equal.sym(Nat, 1n+p2, j, ep2) : Dg.Eq(Q.halved(_, Dg.Lose(diff, gspec)), 1n); (%Equal.sym(Nat, Dg.Lose(diff, gspec), m, elose) : Dg.Top(j, _); topm)) : Dg.Top(Nat.add(j, diff), gspec)}
  +lk72 = {L.le([j, diff, shy, shx], [L.F{L.V{0n}, L.C{26n}}, L.F{L.V{2n}, L.C{23n}}, L.F{L.P{L.V{3n}, L.V{1n}}, L.P{L.C{23n}, L.V{2n}}}], L.P{L.V{0n}, L.V{1n}}, L.C{72n}, (lj26, (lshy, (L.eq.le(L.Ev(L.P{L.V{3n}, L.V{1n}}, [j, diff, shy, shx]), L.Ev(L.P{L.C{23n}, L.V{2n}}, [j, diff, shy, shx]), ediff), {==})))) : L.Le(k, 72n)}
  +fg = {(%K.le.sub(1n+k, 73n, lk72) : Ne.Fits(_, gspec); N.fits.more(1n+k, Nat.sub(73n, 1n+k), gspec, Dg.fits.of(k, gspec, topg))) : Ne.Fits(73n, gspec)}
  +edig = {(%elose : Dg.Eq(Mt.Digits(k, gspec), Mt.Digits(j, _)); (+r6 = Nat.sub(j, 25n); +ej = K.le.sub(25n, j, lj25); +lhs = {(%Equal.sym(Nat, Nat.add(j, diff), Nat.add(25n, Nat.add(diff, r6)), L.eq([j, diff, r6], [L.F{L.V{0n}, L.P{L.C{25n}, L.V{2n}}}], L.P{L.V{0n}, L.V{1n}}, L.P{L.C{25n}, L.P{L.V{1n}, L.V{2n}}}, (L.flip(L.P{L.C{25n}, L.V{2n}}, L.V{0n}, [j, diff, r6], ej), {==}))) : Dg.Eq(Dg.Lose(_, Q.times2(25n, gspec)), Dg.Lose(Nat.add(diff, r6), gspec)); Dg.lose.scale(Nat.add(diff, r6), 25n, gspec)) : Dg.Eq(Mt.Digits(Nat.add(j, diff), gspec), Dg.Lose(Nat.add(diff, r6), gspec))}; +rhs = {(%ej : Dg.Eq(Dg.Lose(_, Q.times2(25n, Dg.Lose(diff, gspec))), Dg.Lose(Nat.add(diff, r6), gspec)); (%Equal.sym(Nat, Dg.Lose(Nat.add(diff, r6), gspec), Dg.Lose(r6, Dg.Lose(diff, gspec)), Dg.lose.add(diff, r6, gspec)) : {Dg.Lose(Nat.add(25n, r6), Q.times2(25n, Dg.Lose(diff, gspec))) == _ : Nat}; Dg.lose.scale(r6, 25n, Dg.Lose(diff, gspec)))) : Dg.Eq(Mt.Digits(j, Dg.Lose(diff, gspec)), Dg.Lose(Nat.add(diff, r6), gspec))}; (%Equal.sym(Nat, Mt.Digits(j, Dg.Lose(diff, gspec)), Dg.Lose(Nat.add(diff, r6), gspec), rhs) : {Mt.Digits(Nat.add(j, diff), gspec) == _ : Nat}; lhs))) : Dg.Eq(Mt.Digits(k, gspec), Mt.Digits(j, m))}
  +fe = DivFE(U32.sub(Gr.U(1n+ex), Gr.U(shx)), U32.sub(Gr.U(1n+ey), Gr.U(shy)))
  -t17 = Gr.add.of2(fe, j)
  +rem = Nat.sub(276n, Nat.add(ey, shx))
  +erem = K.le.sub(Nat.add(ey, shx), 276n, L.le([ey, shx], [L.F{L.V{0n}, L.C{253n}}, L.F{L.V{1n}, L.C{23n}}], L.P{L.V{0n}, L.V{1n}}, L.C{276n}, (my, (lshx, {==}))))
  +off = Nat.add(Nat.add(ex, shy), Nat.add(j, rem))
  -t14 = U32.add(65234, Gr.U(off))
  +xexp = Nat.add(c0, off)
  +fxexp = Su.fits.sum(c0, off, 30n, (%Equal.sym(Nat, c0, U32.to_nat(65234), hc0) : Ne.Fits(30n, _); Dg.fits.halved(30n, 0n, U32.to_nat(65234), (%Rd.zero.of(Q.halved(30n, U32.to_nat(65234)), N.fits.le(32n, Q.halved(30n, U32.to_nat(65234)), U32.to_nat(65234), D.halved.le(30n, U32.to_nat(65234)), D.fits.u32(65234)), (%Nu.right(30n, U32.to_nat(65234), D.fits.u32(65234)) : {0 == _ : U32}; %Dv.U32.nat(65234) : {0 == O.Right(_, 30n) : U32}; {==})) : Ne.Fits(0n, _); {==}))), N.fits.le(30n, off, 578n, L.le([ex, shy, j, rem, ey, shx], [L.F{L.V{0n}, L.C{253n}}, L.F{L.V{1n}, L.C{23n}}, L.F{L.V{2n}, L.C{26n}}, L.F{t22, L.C{276n}}], L.p.P11(), L.C{578n}, (mx, (lshy, (lj26, (L.eq.le(L.Ev(t22, [ex, shy, j, rem, ey, shx]), L.Ev(L.C{276n}, [ex, shy, j, rem, ey, shx]), erem), {==}))))), {==}))
  +ec0 = {(%Equal.sym(Nat, c0, U32.to_nat(65234), hc0) : {65234 == Gr.U(_) : U32}; Dv.U32.nat(65234)) : {65234 == Gr.U(c0) : U32}}
  +ec0sum = {(%Equal.sym(U32, 65234, Gr.U(c0), ec0) : {U32.add(_, Gr.U(off)) == Gr.U(xexp) : U32};
    Equal.sym(U32, Gr.U(xexp), U32.add(Gr.U(c0), Gr.U(off)), Gr.nat(c0, off))) : {t14 == Gr.U(xexp) : U32}}
  +eu276 = {(%erem : {t14 == U32.add(U32.sub(U32.add(65234, Gr.U(_)), U32.add(Gr.U(ey), Gr.U(shx))), t26) : U32};
    Gr.eq([ex, shy, j, rem, ey, shx], [], Gr.G.a{Gr.G.k{65234}, Gr.G.n{L.p.P11()}}, Gr.G.a{Gr.G.s{Gr.G.a{Gr.G.k{65234}, Gr.G.n{t22}}, Gr.G.a{t27, Gr.G.n{L.V{5n}}}}, Gr.G.a{Gr.G.a{Gr.G.n{L.V{0n}}, Gr.G.n{L.V{1n}}}, t28}}, {==})) :
    {t14 == t10 : U32}}
  +eq_fe = {Equal.trans(U32, t17, t14, Gr.U(xexp),
    (%Equal.sym(U32, t14, t10, eu276) : {t17 == _ : U32}; Gr.eq([ex, shx, ey, shy, j], [], Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.s{Gr.G.s{Gr.G.n{L.P{L.C{1n}, L.V{0n}}}, Gr.G.n{L.V{1n}}}, Gr.G.s{Gr.G.n{L.P{L.C{1n}, L.V{2n}}}, Gr.G.n{L.V{3n}}}}, Gr.G.k{132}}, Gr.G.k{65378}}, t27}, Gr.G.a{Gr.G.s{Gr.G.a{Gr.G.k{65234}, Gr.G.k{276}}, Gr.G.a{t28, Gr.G.n{L.V{1n}}}}, Gr.G.a{Gr.G.a{Gr.G.n{L.V{0n}}, Gr.G.n{L.V{3n}}}, t27}}, {==})),
    ec0sum) : {t17 == Gr.U(xexp) : U32}}
  +eq_q = {Equal.trans(U32, t31, t17, Gr.U(xexp),
    Equal.trans(U32, t31,
      U32.add(U32.sub(t5, Gr.U(shx)), U32.add(Gr.U(j), Gr.U(Nat.add(shx, diff)))),
      t17,
      Gr.eq([ex, ey, j, diff, shx], [], Gr.G.a{t3, Gr.G.n{L.P{L.V{2n}, L.V{3n}}}}, Gr.G.a{Gr.G.s{t3, t27}, Gr.G.a{t28, Gr.G.n{L.P{L.V{4n}, L.V{3n}}}}}, {==}),
      (%Equal.sym(Nat, Nat.add(shx, diff), Nat.add(23n, shy), ediff) :
        {U32.add(U32.sub(t5, Gr.U(shx)), U32.add(Gr.U(j), Gr.U(_))) == t17 : U32};
       Gr.eq([ex, ey, shx, j, shy], [], Gr.G.a{Gr.G.s{t3, t28}, Gr.G.a{Gr.G.n{L.V{3n}}, Gr.G.n{L.P{L.C{23n}, L.V{4n}}}}}, Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.s{Gr.G.s{Gr.G.n{L.P{L.C{1n}, L.V{0n}}}, t28}, Gr.G.s{Gr.G.n{L.P{L.C{1n}, L.V{1n}}}, t27}}, Gr.G.k{132}}, Gr.G.k{65378}}, Gr.G.n{L.V{3n}}}, {==}))),
    eq_fe) : {t31 == Gr.U(xexp) : U32}}
  %Equal.sym(Fl.Float.Real<73n>, Fl.Float.Real.div(23n, 24n, s, Fl.Float.Real{sx, N.from(24n, gx), Vi.Low(ex)}, Fl.Float.Real{sy, N.from(24n, gy), Vi.Low(ey)}),
    Fl.Float.Real{s, N.from(73n, gspec), qspec}, (+cy = K.pred(gy); +ey2 = pos.pred(gy, nzy); +fcat = D.fits.times2(49n, 24n, gx, fx); +ecat = {(%K.add.zero(Q.times2(49n, gx)) : {t11 == N.from(73n, _) : Word(73n)}; Equal.sym(Word(73n), N.from(73n, Nat.add(Q.times2(49n, gx), 0n)), Sd.Word.cat(49n, 24n, N.from(49n, 0n), N.from(24n, gx)), Cl.join(49n, 24n, gx, 0n, N.eq.fits(49n, 0n, N.to.zero(49n))))) : {t11 == t15 : Word(73n)}}; +fcy = {(%Equal.sym(Nat, 1n+cy, gy, ey2) : Ne.Fits(24n, _); fy) : Ne.Fits(24n, 1n+cy)}; +edv = Dv.words(24n, 73n, Q.times2(49n, gx), cy, fcat, fcy); +q = Nat.div(Q.times2(49n, gx), 1n+cy); -t34 = N.from(1n+72n, Q.bit(True{}, Q.half(q))); -t6 = N.from(72n, Q.half(q)); +r = Nat.mod(Q.times2(49n, gx), 1n+cy); +hr = K.p2.snd(Dg.Eq(Q.times2(49n, gx), Nat.add(Nat.mul(q, 1n+cy), r)), L.Le(r, cy), Dv.divmod.is(Q.times2(49n, gx), cy)); +fr2 = N.fits.le(24n, r, 1n+cy, L.le([r, cy], [L.F{L.V{0n}, L.V{1n}}], L.V{0n}, L.P{L.C{1n}, L.V{1n}}, (hr, {==})), fcy); %Equal.sym(Word(73n), t11, t15, ecat) : {Fl.Float.Real.div.of(73n, 24n, s, Sd.Word.divmod(24n, 73n, _, N.from(24n, gy)), t5) == Fl.Float.Real{s, N.from(73n, Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Q.times2(49n, gx), gy), 0n)), Nat.div(Q.times2(49n, gx), gy))), t5} : Fl.Float.Real<73n>}; %ey2 : {Fl.Float.Real.div.of(73n, 24n, s, Sd.Word.divmod(24n, 73n, t15, N.from(24n, _)), t5) == Fl.Float.Real{s, N.from(73n, Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Q.times2(49n, gx), _), 0n)), Nat.div(Q.times2(49n, gx), _))), t5} : Fl.Float.Real<73n>}; %Equal.sym(Word(73n) & Word(24n), Sd.Word.divmod(24n, 73n, t15, N.from(24n, 1n+cy)), (N.from(73n, q), N.from(24n, r)), edv) : {Fl.Float.Real.div.of(73n, 24n, s, _, t5) == Fl.Float.Real{s, N.from(73n, Dg.Jam.of2(r, q)), t5} : Fl.Float.Real<73n>}; %Equal.sym(Bool, Sd.Word.is_zero(24n, N.from(24n, r)), Nat.is_eq(r, 0n), (%Equal.sym(Cmp, Word.cmp(24n, N.from(24n, r), N.from(24n, 0n)), Nat.cmp(r, 0n), Q.cmp(24n, r, 0n, fr2, N.eq.fits(24n, 0n, N.to.zero(24n)))) : {Cmp.is_eq(_) == Nat.is_eq(r, 0n) : Bool}; {==})) : {Fl.Float.Real{s, Fl.Float.jam(73n, N.from(73n, q), Bool.not(_)), t5} == Fl.Float.Real{s, N.from(73n, Dg.Jam.of2(r, q)), t5} : Fl.Float.Real<73n>}; %By.bool(Bool.not(Nat.is_eq(r, 0n)), b => {Fl.Float.jam(1n+72n, N.from(1n+72n, q), b) == N.from(1n+72n, Dg.Jam(b, q)) : Word(1n+72n)}, (%Equal.sym(Word(1n+72n), N.from(1n+72n, q), WCon{Q.odd(q), t6}, Q.from.half(q, 72n)) : {Fl.Float.jam(1n+72n, _, True{}) == t34 : Word(1n+72n)}; %Equal.sym(Word(1n+72n), t34, WCon{True{}, t6}, Q.from.bit(True{}, Q.half(q), 72n)) : {WCon{Bool.or(Q.odd(q), True{}), t6} == _ : Word(1n+72n)}; W.con2.eq(72n, Bool.or(Q.odd(q), True{}), True{}, t6, t6, K.or.t(Q.odd(q)), {==})), (%Equal.sym(Word(1n+72n), N.from(1n+72n, q), WCon{Q.odd(q), t6}, Q.from.half(q, 72n)) : {Fl.Float.jam(1n+72n, _, False{}) == _ : Word(1n+72n)}; W.con2.eq(72n, Bool.or(Q.odd(q), False{}), Q.odd(q), t6, t6, K.or.f(Q.odd(q)), {==}))) : {Fl.Float.Real{s, Fl.Float.jam(73n, N.from(73n, q), Bool.not(Nat.is_eq(r, 0n))), t5} == Fl.Float.Real{s, _, t5} : Fl.Float.Real<73n>}; {==})) :
    {Ro.Round(Ro.Sign(s), fe, t29) == Mt.Out(73n, Fl.Float.Class.num{_}) : U32}
  %Equal.sym(U32, t29, Gr.U(m), efm) : {Ro.Round(Ro.Sign(s), fe, _) == Mt.Out(73n, Mt.Num(72n, s, gspec, qspec)) : U32}
  Mt.meet(72n, s, gspec, qspec, k, xexp, m, fe, j, topg, fg, lk72, fxexp, eq_q, topm, L.le([j], [L.F{L.V{0n}, L.C{26n}}], L.V{0n}, L.C{31n}, (lj26, {==})), eq_fe, edig)

# Wait: in eq_q above, ediff has (shx + diff = 23n + shy), which is not in the U32 expression unless we rewrite U(shx + diff) first!
# Let's do eq_q cleanly via U(shx + diff) = U(23n + shy) -> U(diff) = U(23n + shy) - U(shx)!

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

def num.sig(+x: U32, +s: Bool, +e: Nat, +g: Nat, +sz: {x == Vi.X(s, Cl.Size(e, g)) : U32}) -> {Vi.Sig(x) == Ro.Sign(s) : U32}:
  %Equal.sym(U32, x, Vi.X(s, Cl.Size(e, g)), sz) : {Vi.Sig(_) == Ro.Sign(s) : U32}
  Vi.sign(s, Cl.Size(e, g))

def Div.at(+fs: U32, +ax: U32, +ay: U32, +rn: U32) -> U32:
  Bool.pick(U32, U32.is_ne(Ti.Is.nan(ax, ay), 0), 2143289344,
    Bool.pick(U32, U32.is_ne(Ti.Is.inf(ax, ay), 0), Ro.Round(fs, 1000, 1),
      Bool.pick(U32, U32.is_ne(Ti.Both.nz(ax, ay), 0), rn, fs)))

def pure.num.inf(+x: U32, +sx: Bool, +ex: Nat, +gx: Nat, +hx: Vi.Number<x, sx, ex, gx>, +sy: Bool) ->
  {Div(x, U32{Fi.Inf(sy)}) == U32{F32.Float32.div(F32.Float32.bits(x), F32.Float32.bits(U32{Fi.Inf(sy)}))} : U32}:
  match hx:
    case Vi.Number{+szx, +clx, _, _, +allx, +somex, _, _, _, +lessx}:
      -t2 = Cl.Class(F32.Float32.bits(U32{Fi.Inf(sy)}))
      +t1 = Swap(Vi.Abs(U32{Fi.Inf(sy)}))
      +hs = sign.eq(x, U32{Fi.Inf(sy)}, sx, sy, num.sig(x, sx, ex, gx, szx), sig.inf(sy))
      +xnz = num.abs.nz2(x, sx, ex, gx, szx, allx, somex)
      +xninf = K.u32.lt.ne(Vi.Abs(x), 2139095040, lessx)
      +xnlt = Q.lt.not(Vi.Abs(x), 2139095040, (%lessx : {Cmp.is_lt(U32.cmp(Vi.Abs(x), 2139095040)) == Cmp.is_lt(_) : Bool}; {==}))
      +esw : {t1 == 0 : U32} =
        %Sadd.inf.abs(sy) : {t1 == Swap(_) : U32}
        {==}
      +fs = Ti.Sign.xor(x, U32{Fi.Inf(sy)})
      -t4 = Ro.Round(fs, 1000, 1)
      +ax = Vi.Abs(x)
      +rn = Ro.Round(fs, DivFE(Ti.AllE(ax), Ti.AllE(t1)), DivFM(Ti.AllV(ax), Ti.AllV(t1)))
      -t3 = Bool.pick(U32, U32.is_ne(U32.and(Me.Bit(U32.is_ne(ax, 0)), 0), 0), rn, fs)
      +ediv : {Div(x, U32{Fi.Inf(sy)}) == fs : U32} =
        (%Equal.sym(U32, t1, 0, esw) : {Div.at(fs, ax, _, rn) == fs : U32};
         (%Equal.sym(Bool, U32.is_lt(2139095040, ax), False{}, xnlt) : {Bool.pick(U32, U32.is_ne(U32.or(Me.Bit(_), U32.or(0, U32.or(U32.and(Me.Bit.of2(ax), 1), U32.and(Me.Bit(U32.is_eq(ax, 0)), 0)))), 0), 2143289344, Bool.pick(U32, U32.is_ne(U32.or(Me.Bit.of2(ax), 0), 0), t4, t3)) == fs : U32}; %Equal.sym(Bool, U32.is_eq(ax, 2139095040), False{}, xninf) : {Bool.pick(U32, U32.is_ne(U32.or(0, U32.or(0, U32.or(U32.and(Me.Bit(_), 1), U32.and(Me.Bit(U32.is_eq(ax, 0)), 0)))), 0), 2143289344, Bool.pick(U32, U32.is_ne(U32.or(Me.Bit(_), 0), 0), t4, t3)) == fs : U32}; %Equal.sym(Bool, U32.is_eq(ax, 0), False{}, xnz) : {Bool.pick(U32, U32.is_ne(U32.or(0, U32.or(0, U32.or(0, U32.and(Me.Bit(_), 0)))), 0), 2143289344, Bool.pick(U32, False{}, t4, Bool.pick(U32, U32.is_ne(U32.and(Me.Bit(Bool.not(_)), 0), 0), rn, fs))) == fs : U32}; {==}))
      %Equal.sym(U32, Div(x, U32{Fi.Inf(sy)}), fs, ediv) :
        {_ == Mt.Out(73n, Fl.Float.div.class(23n, 24n, Cl.Class(F32.Float32.bits(x)), t2)) : U32}
      %Equal.sym(Fl.Float.Class<24n>, Cl.Class(F32.Float32.bits(x)), Mt.Num(23n, sx, gx, Vi.Low(ex)), clx) :
        {fs == Mt.Out(73n, Fl.Float.div.class(23n, 24n, _, t2)) : U32}
      %Equal.sym(Fl.Float.Class<24n>, t2, Fl.Float.Class.inf{sy}, inf.class(sy)) :
        {fs == Mt.Out(73n, Fl.Float.div.class(23n, 24n, Mt.Num(23n, sx, gx, Vi.Low(ex)), _)) : U32}
      %Equal.sym(U32, Mt.Out(73n, Fl.Float.Class.zero{Bool.xor(sx, sy)}), Ro.Sign(Bool.xor(sx, sy)), Mt.out.zero(73n, Bool.xor(sx, sy))) : {fs == _ : U32}
      hs

def pure.num.num(+x: U32, +sx: Bool, +ex: Nat, +gx: Nat, +hx: Vi.Number<x, sx, ex, gx>, +y: U32, +sy: Bool, +ey: Nat, +gy: Nat, +hy: Vi.Number<y, sy, ey, gy>) ->
  {Div(x, y) == U32{F32.Float32.div(F32.Float32.bits(x), F32.Float32.bits(y))} : U32}:
  match hx hy:
    case Vi.Number{+szx, +clx, +fgx, +mex, +allx, +somex, _, _, +digx, +lessx} Vi.Number{+szy, +cly, +fgy, +mey, +ally, +somey, _, _, +digy, +lessy}:
      -t16 = Ti.AllE(Vi.Abs(y))
      -t15 = Ti.AllE(Vi.Abs(x))
      +t14: L.E = L.P{L.C{1n}, L.V{0n}}
      -t13 = Ro.Round(Ti.Sign.xor(x, y), DivFE(Ti.AllE(Vi.Abs(x)), Ti.AllE(Vi.Abs(y))), DivFM(Ti.AllV(Vi.Abs(x)), Ti.AllV(Vi.Abs(y))))
      -t11 = Ti.AllV(Vi.Abs(y))
      -t10 = Ti.AllV(Vi.Abs(x))
      -t7 = Mt.Out(73n, Fl.Float.div.class(23n, 24n, Cl.Class(F32.Float32.bits(x)), Cl.Class(F32.Float32.bits(y))))
      -t6 = Ti.Sign.xor(x, y)
      -t5 = Ro.Sign(Bool.xor(sx, sy))
      -t4 = DivFE(t15, t16)
      -t3 = Out.num(sx, sy, gx, ex, gy, ey)
      -t2 = Ro.Round(t6, 1000, 1)
      -t1 = Bool.pick(U32, U32.is_ne(Ti.Both.nz(Vi.Abs(x), Vi.Abs(y)), 0), t13, t6)
      -t8 = Bool.pick(U32, U32.is_ne(Ti.Is.inf(Vi.Abs(x), Vi.Abs(y)), 0), t2, t1)
      +hs = sign.eq(x, y, sx, sy, num.sig(x, sx, ex, gx, szx), num.sig(y, sy, ey, gy, szy))
      +xnz = num.abs.nz2(x, sx, ex, gx, szx, allx, somex)
      +ynz = num.abs.nz2(y, sy, ey, gy, szy, ally, somey)
      +xninf = K.u32.lt.ne(Vi.Abs(x), 2139095040, lessx)
      +yninf = K.u32.lt.ne(Vi.Abs(y), 2139095040, lessy)
      +xnlt = Q.lt.not(Vi.Abs(x), 2139095040, (%lessx : {Cmp.is_lt(U32.cmp(Vi.Abs(x), 2139095040)) == Cmp.is_lt(_) : Bool}; {==}))
      +ynlt = Q.lt.not(Vi.Abs(y), 2139095040, (%lessy : {Cmp.is_lt(U32.cmp(Vi.Abs(y), 2139095040)) == Cmp.is_lt(_) : Bool}; {==}))
      +esw = swap.keep(Vi.Abs(y), ynz, yninf)
      +dvx = K.p2.fst({Vi.DigV(Vi.Abs(x)) == Gr.U(gx) : U32}, {Vi.DigE(Vi.Abs(x)) == Gr.U(1n+ex) : U32}, digx)
      +dex = K.p2.snd({Vi.DigV(Vi.Abs(x)) == Gr.U(gx) : U32}, {Vi.DigE(Vi.Abs(x)) == Gr.U(1n+ex) : U32}, digx)
      +dvy = K.p2.fst({Vi.DigV(Vi.Abs(y)) == Gr.U(gy) : U32}, {Vi.DigE(Vi.Abs(y)) == Gr.U(1n+ey) : U32}, digy)
      +dey = K.p2.snd({Vi.DigV(Vi.Abs(y)) == Gr.U(gy) : U32}, {Vi.DigE(Vi.Abs(y)) == Gr.U(1n+ey) : U32}, digy)
      +epx = pos.pred(gx, somex)
      +epy = pos.pred(gy, somey)
      %Equal.sym(U32, Swap(Vi.Abs(y)), Vi.Abs(y), esw) :
        {Bool.pick(U32, U32.is_ne(Ti.Is.nan(Vi.Abs(x), _), 0), 2143289344, Bool.pick(U32, U32.is_ne(Ti.Is.inf(Vi.Abs(x), _), 0), t2, Bool.pick(U32, U32.is_ne(Ti.Both.nz(Vi.Abs(x), _), 0), Ro.Round(t6, DivFE(t15, Ti.AllE(_)), DivFM(t10, Ti.AllV(_))), t6))) == t7 : U32}
      %Equal.sym(Bool, Vi.is_lt.of2(x), False{}, xnlt) :
        {Bool.pick(U32, U32.is_ne(U32.or(Me.Bit(_), U32.or(Me.Bit(Vi.is_lt.of2(y)), Vi.or.Abs2(x, y))), 0), 2143289344, t8) == t7 : U32}
      %Equal.sym(Bool, Vi.is_lt.of2(y), False{}, ynlt) :
        {Bool.pick(U32, U32.is_ne(U32.or(0, U32.or(Me.Bit(_), Vi.or.Abs2(x, y))), 0), 2143289344, t8) == t7 : U32}
      %Equal.sym(Bool, U32.is_eq(Vi.Abs(x), 2139095040), False{}, xninf) :
        {Bool.pick(U32, U32.is_ne(U32.or(0, U32.or(0, U32.or(U32.and(Me.Bit(_), Vi.Bit.Abs2(y)), U32.and(Vi.Bit.Abs2(x), Vi.Bit.Abs(y))))), 0), 2143289344, Bool.pick(U32, U32.is_ne(U32.or(Me.Bit(_), Vi.Bit.Abs(y)), 0), t2, t1)) == t7 : U32}
      %Equal.sym(Bool, U32.is_eq(Vi.Abs(y), 2139095040), False{}, yninf) :
        {Bool.pick(U32, U32.is_ne(U32.or(0, U32.or(0, U32.or(U32.and(0, Vi.Bit.Abs2(y)), U32.and(Vi.Bit.Abs2(x), Me.Bit(_))))), 0), 2143289344, Bool.pick(U32, U32.is_ne(U32.or(0, Me.Bit(_)), 0), t2, t1)) == t7 : U32}
      %Equal.sym(Bool, U32.is_eq(Vi.Abs(x), 0), False{}, xnz) :
        {Bool.pick(U32, U32.is_ne(U32.or(0, U32.or(0, U32.or(U32.and(0, Vi.Bit.Abs2(y)), U32.and(Me.Bit(_), 0)))), 0), 2143289344, Bool.pick(U32, False{}, t2, Bool.pick(U32, U32.is_ne(U32.and(Me.Bit(Bool.not(_)), Vi.Bit.Abs3(y)), 0), t13, t6))) == t7 : U32}
      %Equal.sym(Bool, U32.is_eq(Vi.Abs(y), 0), False{}, ynz) :
        {Bool.pick(U32, U32.is_ne(U32.or(0, U32.or(0, U32.or(U32.and(0, Me.Bit(_)), 0))), 0), 2143289344, Bool.pick(U32, False{}, t2, Bool.pick(U32, U32.is_ne(U32.and(1, Me.Bit(Bool.not(_))), 0), t13, t6))) == t7 : U32}
      %Equal.sym(Fl.Float.Class<24n>, Cl.Class(F32.Float32.bits(x)), Mt.Num(23n, sx, gx, Vi.Low(ex)), clx) :
        {t13 == Mt.Out(73n, Fl.Float.div.class(23n, 24n, _, Cl.Class(F32.Float32.bits(y)))) : U32}
      %Equal.sym(Fl.Float.Class<24n>, Cl.Class(F32.Float32.bits(y)), Mt.Num(23n, sy, gy, Vi.Low(ey)), cly) :
        {t13 == Mt.Out(73n, Fl.Float.div.class(23n, 24n, Mt.Num(23n, sx, gx, Vi.Low(ex)), _)) : U32}
      %Equal.sym(U32, t6, t5, hs) :
        {Ro.Round(_, t4, DivFM(t10, t11)) == t3 : U32}
      {\{Tuple: +shx => (-t9 = Gr.U(Q.times2(shx, gx)); \{Tuple: lshx => \{Tuple: +ta => \{Tuple: evx => eex => \{Tuple: +shy => (-t17 = Gr.U(Q.times2(shy, gy)); \{Tuple: lshy => \{Tuple: +tb => \{Tuple: evy => eey => (%Equal.sym(U32, t10, t9, evx) : {Ro.Round(t5, t4, DivFM(_, t11)) == t3 : U32}; %Equal.sym(U32, t11, t17, evy) : {Ro.Round(t5, t4, DivFM(t9, _)) == t3 : U32}; %Equal.sym(U32, t15, U32.sub(Gr.U(1n+ex), Gr.U(shx)), eex) : {Ro.Round(t5, DivFE(_, t16), DivFM(t9, t17)) == t3 : U32}; %Equal.sym(U32, t16, U32.sub(Gr.U(1n+ey), Gr.U(shy)), eey) : {Ro.Round(t5, DivFE(U32.sub(Gr.U(1n+ex), Gr.U(shx)), _), DivFM(t9, t17)) == t3 : U32}; (+a = Q.times2(shx, gx); +b = Q.times2(shy, gy); +cb = K.pred(b); +eb = pos.pred(b, Vi.some.of(b, tb)); +tb1 = {(%Equal.sym(Nat, 1n+cb, b, eb) : Dg.Top(23n, _); tb) : Dg.Top(23n, 1n+cb)}; pure.num.at(sx, ex, gx, shx, sy, ey, gy, shy, U32.to_nat(65234), {==}, fgx, mex, lshx, ta, fgy, mey, lshy, tb, somey, (+q = Nat.div(Q.times2(26n, a), 1n+cb); +r = Nat.mod(Q.times2(26n, a), 1n+cb); +ea = K.p2.fst(Dg.Eq(Q.times2(26n, a), Nat.add(Nat.mul(q, 1n+cb), r)), L.Le(r, cb), Dv.divmod.is(Q.times2(26n, a), cb)); +hge = top.ge(23n, 1n+cb, 1n, {==}, tb1); +hlt = fits.lt.pow(24n, a, 1n, {==}, Dg.fits.of(23n, a, ta)); +hu1 = {(%mul.one.r(q, 1n, {==}) : L.Le(Q.times2(23n, _), Nat.mul(q, 1n+cb)); %D.mul.times2.r(23n, q, 1n) : L.Le(_, Nat.mul(q, 1n+cb)); L.le.times(q, Q.times2(23n, 1n), 1n+cb, hge)) : L.Le(Q.times2(23n, q), Nat.mul(q, 1n+cb))}; +hu2 = {L.le([Q.times2(23n, q), Q.times2(26n, a), Nat.mul(q, 1n+cb), r], [L.F{L.V{0n}, L.V{2n}}, L.F{L.P{L.V{2n}, L.V{3n}}, L.V{1n}}], L.V{0n}, L.V{1n}, (hu1, (L.eq.le(L.Ev(L.P{L.V{2n}, L.V{3n}}, [Q.times2(23n, q), Q.times2(26n, a), Nat.mul(q, 1n+cb), r]), L.Ev(L.V{1n}, [Q.times2(23n, q), Q.times2(26n, a), Nat.mul(q, 1n+cb), r]), L.flip(L.V{1n}, L.P{L.V{2n}, L.V{3n}}, [Q.times2(23n, q), Q.times2(26n, a), Nat.mul(q, 1n+cb), r], ea)), {==}))) : L.Le(Q.times2(23n, q), Q.times2(26n, a))}; +hu3 = {(%Equal.sym(Nat, Q.times2(50n, 1n), Q.times2(26n, Q.times2(24n, 1n)), D.times2.add(24n, 26n, 1n)) : L.Le(1n+Q.times2(26n, a), _); Sadd.times2.lt(26n, a, Q.times2(24n, 1n), hlt)) : L.Le(1n+Q.times2(26n, a), Q.times2(50n, 1n))}; +hu4 = {(%D.times2.add(27n, 23n, 1n) : L.Le(1n+Q.times2(23n, q), _); L.le([Q.times2(23n, q), Q.times2(50n, 1n), Q.times2(26n, a)], [L.F{L.V{0n}, L.V{2n}}, L.F{L.P{L.C{1n}, L.V{2n}}, L.V{1n}}], t14, L.V{1n}, (hu2, (hu3, {==})))) : L.Le(1n+Q.times2(23n, q), Q.times2(23n, Q.times2(27n, 1n)))}; +hu5 = times2.lt.cancel(23n, q, Q.times2(27n, 1n), hu4); +hu6 = {(%D.times2.add(2n, 25n, 1n) : L.Le(1n+q, _); hu5) : L.Le(1n+q, Q.times2(25n, Q.times2(2n, 1n)))}; +hi = {(%Equal.sym(Nat, 1n, 1n, {==}) : L.Le(1n+Q.halved(25n, q), Q.times2(2n, _)); halved.lt(25n, q, Q.times2(2n, 1n), hu6)) : L.Le(1n+Q.halved(25n, q), 4n)}; div.q.top.of(Q.halved(25n, q), q, {==}, (+q2 = Nat.div(Q.times2(26n, a), 1n+cb); +r2 = Nat.mod(Q.times2(26n, a), 1n+cb); -t12 = Dg.Eq(Q.times2(26n, a), Nat.add(Nat.mul(q2, 1n+cb), r2)); +dis = Dv.divmod.is(Q.times2(26n, a), cb); +ea2 = K.p2.fst(t12, L.Le(r2, cb), dis); +hr = K.p2.snd(t12, L.Le(r2, cb), dis); +hge2 = top.ge(23n, a, 1n, {==}, ta); +hlt2 = fits.lt.pow(24n, 1n+cb, 1n, {==}, Dg.fits.of(23n, 1n+cb, tb1)); +hl1 = {(%Equal.sym(Nat, Q.times2(49n, 1n), Q.times2(26n, Q.times2(23n, 1n)), D.times2.add(23n, 26n, 1n)) : L.Le(_, Q.times2(26n, a)); times2.le(26n, Q.times2(23n, 1n), a, hge2)) : L.Le(Q.times2(49n, 1n), Q.times2(26n, a))}; (+hl2 = {(%{{==} : Dg.Eq(1n+q2, 1n+q2)} : L.Le(1n+Q.times2(49n, 1n), Nat.mul(_, 1n+cb)); L.le([Q.times2(49n, 1n), cb, Nat.mul(q2, 1n+cb), Q.times2(26n, a), r2], [L.F{L.V{0n}, L.V{3n}}, L.F{L.V{3n}, L.P{L.V{2n}, L.V{4n}}}, L.F{L.V{4n}, L.V{1n}}], t14, L.P{L.P{L.C{1n}, L.V{1n}}, L.V{2n}}, (hl1, (L.eq.le(L.Ev(L.V{3n}, [Q.times2(49n, 1n), cb, Nat.mul(q2, 1n+cb), Q.times2(26n, a), r2]), L.Ev(L.P{L.V{2n}, L.V{4n}}, [Q.times2(49n, 1n), cb, Nat.mul(q2, 1n+cb), Q.times2(26n, a), r2]), ea2), (hr, {==}))))) : L.Le(1n+Q.times2(49n, 1n), Nat.mul(1n+q2, 1n+cb))}; +hl3 = {(%mul.one.r(1n+q2, 1n, {==}) : L.Le(Nat.mul(1n+q2, 1n+cb), Q.times2(24n, _)); %D.mul.times2.r(24n, 1n+q2, 1n) : L.Le(Nat.mul(1n+q2, 1n+cb), _); L.le.times(1n+q2, 1n+cb, Q.times2(24n, 1n), L.le([cb, Q.times2(24n, 1n)], [L.F{L.P{L.C{1n}, t14}, L.V{1n}}], t14, L.V{1n}, (hlt2, {==})))) : L.Le(Nat.mul(1n+q2, 1n+cb), Q.times2(24n, 1n+q2))}; +hl4 = {(%D.times2.add(25n, 24n, 1n) : L.Le(1n+_, Q.times2(24n, 1n+q2)); K.le.trans(1n+Q.times2(49n, 1n), Nat.mul(1n+q2, 1n+cb), Q.times2(24n, 1n+q2), hl2, hl3)) : L.Le(1n+Q.times2(24n, Q.times2(25n, 1n)), Q.times2(24n, 1n+q2))}; +hl5 = {(%Equal.sym(Nat, 1n+q2, 1n+q2, {==}) : L.Le(1n+Q.times2(25n, 1n), _); times2.lt.cancel(24n, Q.times2(25n, 1n), 1n+q2, hl4)) : L.Le(Q.times2(25n, 1n), q2)}; %Equal.sym(Nat, 1n, 1n, {==}) : L.Le(_, Q.halved(25n, q2)); %D.halved.times2(25n, 1n) : L.Le(_, Q.halved(25n, q2)); Dg.halved.mono(25n, Q.times2(25n, 1n), q2, hl5))), hi))))); \{}}; \{}}; \{}}); \{}}; \{}}; \{}}; \{}}); \{}} : @nx2: Sigma<&2, &2, Nat, sh => K.P2(L.Le(sh, 23n), K.P2(Dg.Top(23n, Q.times2(sh, gx)), K.P2({t10 == Gr.U(Q.times2(sh, gx)) : U32}, {t15 == U32.sub(Gr.U(1n+ex), Gr.U(sh)) : U32})))> -> @ny2: Sigma<&2, &2, Nat, sh => K.P2(L.Le(sh, 23n), K.P2(Dg.Top(23n, Q.times2(sh, gy)), K.P2({t11 == Gr.U(Q.times2(sh, gy)) : U32}, {t16 == U32.sub(Gr.U(1n+ey), Gr.U(sh)) : U32})))> -> {Ro.Round(t5, t4, DivFM(t10, t11)) == t3 : U32}}(norm.of(Vi.Abs(x), ex, gx, fgx, somex, dvx, dex, Dg.some(24n, K.pred(gx), (%Equal.sym(Nat, 1n+K.pred(gx), gx, epx) : Ne.Fits(24n, _); fgx))), norm.of(Vi.Abs(y), ey, gy, fgy, somey, dvy, dey, Dg.some(24n, K.pred(gy), (%Equal.sym(Nat, 1n+K.pred(gy), gy, epy) : Ne.Fits(24n, _); fgy))))

def pure.view(+x: U32, +y: U32, vx: Vi.View<x>, vy: Vi.View<y>) ->
  {Div(x, y) == U32{F32.Float32.div(F32.Float32.bits(x), F32.Float32.bits(y))} : U32}:
  match vx vy:
    case Vi.View.nan{+cx, +clx, +gtx} _:
      +ylt = Sadd.cmp.gt.lt(Vi.Abs(x), 2139095040, gtx)
      +ay = Swap(Vi.Abs(y))
      +rest = U32.or(Me.Bit(U32.is_lt(2139095040, ay)), U32.or(U32.and(Me.Bit(U32.is_eq(Vi.Abs(x), 2139095040)), Me.Bit(U32.is_eq(ay, 0))), U32.and(Me.Bit(U32.is_eq(Vi.Abs(x), 0)), Me.Bit(U32.is_eq(ay, 2139095040)))))
      +ynan = {(%Equal.sym(Bool, U32.is_lt(2139095040, Vi.Abs(x)), True{}, ylt) : K.Yes(U32.is_ne(U32.or(Me.Bit(_), rest), 0)); or.one.l(rest)) : K.Yes(U32.is_ne(Ti.Is.nan(Vi.Abs(x), ay), 0))}
      %Equal.sym(Bool, U32.is_ne(Ti.Is.nan(Vi.Abs(x), ay), 0), True{}, ynan) : {Bool.pick(U32, _, 2143289344, Bool.pick(U32, U32.is_ne(Ti.Is.inf(Vi.Abs(x), ay), 0), Ro.Round(Ti.Sign.xor(x, y), 1000, 1), Bool.pick(U32, U32.is_ne(Ti.Both.nz(Vi.Abs(x), ay), 0), Ro.Round(Ti.Sign.xor(x, y), DivFE(Ti.AllE(Vi.Abs(x)), Ti.AllE(ay)), DivFM(Ti.AllV(Vi.Abs(x)), Ti.AllV(ay))), Ti.Sign.xor(x, y)))) == Mt.Out(73n, Fl.Float.div.class(23n, 24n, Cl.Class(F32.Float32.bits(x)), Cl.Class(F32.Float32.bits(y)))) : U32}
      %Equal.sym(Fl.Float.Class<24n>, Cl.Class(F32.Float32.bits(x)), Fl.Float.Class.nan{cx}, clx) : {2143289344 == Mt.Out(73n, Fl.Float.div.class(23n, 24n, _, Cl.Class(F32.Float32.bits(y)))) : U32}
      Equal.sym(U32, Mt.Out(73n, Fl.Float.div.class(23n, 24n, Fl.Float.Class.nan{cx}, Cl.Class(F32.Float32.bits(y)))), 2143289344, {\{Fl.Float.Class.nan: _ => {==}; \{Fl.Float.Class.inf: _ => {==}; \{Fl.Float.Class.zero: _ => {==}; \{Fl.Float.Class.num: _ => {==}; \{}}}}} : @b2: Fl.Float.Class<24n> -> {Mt.Out(73n, Fl.Float.div.class(23n, 24n, Fl.Float.Class.nan{cx}, b2)) == 2143289344 : U32}}(Cl.Class(F32.Float32.bits(y))))
    case _ Vi.View.nan{+cy, +cly, +gty}:
      +eswap = swap.keep(Vi.Abs(y), (+lt = Sadd.cmp.gt.lt(Vi.Abs(y), 2139095040, gty); +na = Dv.U32.nat(Vi.Abs(y)); +fa = D.fits.u32(Vi.Abs(y)); +c2 = Dv.U32.nat(2139095040); +f2 = D.fits.u32(2139095040); +nlt = Equal.trans(Bool, Nat.is_lt(U32.to_nat(2139095040), U32.to_nat(Vi.Abs(y))), U32.is_lt(Gr.U(U32.to_nat(2139095040)), Gr.U(U32.to_nat(Vi.Abs(y)))), True{}, Equal.sym(Bool, U32.is_lt(Gr.U(U32.to_nat(2139095040)), Gr.U(U32.to_nat(Vi.Abs(y)))), Nat.is_lt(U32.to_nat(2139095040), U32.to_nat(Vi.Abs(y))), Nu.lt(U32.to_nat(2139095040), U32.to_nat(Vi.Abs(y)), f2, fa)), (%c2 : K.Yes(U32.is_lt(_, Gr.U(U32.to_nat(Vi.Abs(y))))); %na : K.Yes(U32.is_lt(2139095040, _)); lt)); %Equal.sym(U32, Vi.Abs(y), Gr.U(U32.to_nat(Vi.Abs(y))), na) : K.No(U32.is_eq(_, 0)); %Equal.sym(Bool, U32.is_eq(Gr.U(U32.to_nat(Vi.Abs(y))), 0), Nat.is_eq(U32.to_nat(Vi.Abs(y)), 0n), Nu.eq(U32.to_nat(Vi.Abs(y)), 0n, fa, {==})) : K.No(_); Vi.is.zero.no(U32.to_nat(Vi.Abs(y)), K.le.trans(1n, 1n+U32.to_nat(2139095040), U32.to_nat(Vi.Abs(y)), K.le.of_zero(U32.to_nat(2139095040)), K.lt.le(U32.to_nat(2139095040), U32.to_nat(Vi.Abs(y)), nlt)))), (%gty : {Cmp.is_eq(U32.cmp(Vi.Abs(y), 2139095040)) == Cmp.is_eq(_) : Bool}; {==}))
      +ylt2 = Sadd.cmp.gt.lt(Vi.Abs(y), 2139095040, gty)
      +ax = Vi.Abs(x)
      +ay2 = Swap(Vi.Abs(y))
      +rest2 = U32.or(U32.and(Me.Bit(U32.is_eq(ax, 2139095040)), Me.Bit(U32.is_eq(Vi.Abs(y), 0))), U32.and(Me.Bit(U32.is_eq(ax, 0)), Me.Bit(U32.is_eq(Vi.Abs(y), 2139095040))))
      +ynan2 = {(%Equal.sym(U32, ay2, Vi.Abs(y), eswap) : K.Yes(U32.is_ne(Ti.Is.nan(ax, _), 0)); %Equal.sym(Bool, U32.is_lt(2139095040, Vi.Abs(y)), True{}, ylt2) : K.Yes(U32.is_ne(U32.or(Me.Bit(U32.is_lt(2139095040, ax)), U32.or(Me.Bit(_), rest2)), 0)); {\{U32: \{WCon: +ba => +ta => \{U32: \{WCon: _ => +tb => (%Equal.sym(Bool, Bool.or(ba, True{}), True{}, K.or.t(ba)) : K.Yes(U32.is_ne(U32{WCon{_, Word.or(31n, ta, Word.or(31n, Word.zero(31n), tb))}}, 0)); ne.odd(Word.or(31n, ta, Word.or(31n, Word.zero(31n), tb)))); \{}}; \{}}; \{}}; \{}} : @a3: U32 -> @b22: U32 -> K.Yes(U32.is_ne(U32.or(a3, U32.or(1, b22)), 0))}(Me.Bit(U32.is_lt(2139095040, ax)), rest2)) : K.Yes(U32.is_ne(Ti.Is.nan(ax, ay2), 0))}
      %Equal.sym(Bool, U32.is_ne(Ti.Is.nan(ax, ay2), 0), True{}, ynan2) : {Bool.pick(U32, _, 2143289344, Bool.pick(U32, U32.is_ne(Ti.Is.inf(ax, ay2), 0), Ro.Round(Ti.Sign.xor(x, y), 1000, 1), Bool.pick(U32, U32.is_ne(Ti.Both.nz(ax, ay2), 0), Ro.Round(Ti.Sign.xor(x, y), DivFE(Ti.AllE(ax), Ti.AllE(ay2)), DivFM(Ti.AllV(ax), Ti.AllV(ay2))), Ti.Sign.xor(x, y)))) == Mt.Out(73n, Fl.Float.div.class(23n, 24n, Cl.Class(F32.Float32.bits(x)), Cl.Class(F32.Float32.bits(y)))) : U32}
      %Equal.sym(Fl.Float.Class<24n>, Cl.Class(F32.Float32.bits(y)), Fl.Float.Class.nan{cy}, cly) : {2143289344 == Mt.Out(73n, Fl.Float.div.class(23n, 24n, Cl.Class(F32.Float32.bits(x)), _)) : U32}
      Equal.sym(U32, Mt.Out(73n, Fl.Float.div.class(23n, 24n, Cl.Class(F32.Float32.bits(x)), Fl.Float.Class.nan{cy})), 2143289344, {\{Fl.Float.Class.nan: _ => {==}; \{Fl.Float.Class.inf: _ => {==}; \{Fl.Float.Class.zero: _ => {==}; \{Fl.Float.Class.num: _ => {==}; \{}}}}} : @a2: Fl.Float.Class<24n> -> {Mt.Out(73n, Fl.Float.div.class(23n, 24n, a2, Fl.Float.Class.nan{cy})) == 2143289344 : U32}}(Cl.Class(F32.Float32.bits(x))))
    case Vi.View.zero{+sx, +hx} Vi.View.zero{+sy, +hy}:
      %Equal.sym(U32, x, Ro.Sign(sx), hx) : {Div(_, y) == U32{F32.Float32.div(F32.Float32.bits(_), F32.Float32.bits(y))} : U32}
      %Equal.sym(U32, y, Ro.Sign(sy), hy) : {Div(Ro.Sign(sx), _) == U32{F32.Float32.div(F32.Float32.bits(Ro.Sign(sx)), F32.Float32.bits(_))} : U32}
      {\{False: \{False: {==}; \{True: {==}; \{}}}; \{True: \{False: {==}; \{True: {==}; \{}}}; \{}}} : @sx2: Bool -> @sy2: Bool -> {Div(Ro.Sign(sx2), Ro.Sign(sy2)) == U32{F32.Float32.div(F32.Float32.bits(Ro.Sign(sx2)), F32.Float32.bits(Ro.Sign(sy2)))} : U32}}(sx, sy)
    case Vi.View.inf{+sx, +hx} Vi.View.inf{+sy, +hy}:
      %Equal.sym(U32, x, U32{Fi.Inf(sx)}, hx) : {Div(_, y) == U32{F32.Float32.div(F32.Float32.bits(_), F32.Float32.bits(y))} : U32}
      %Equal.sym(U32, y, U32{Fi.Inf(sy)}, hy) : {Div(U32{Fi.Inf(sx)}, _) == U32{F32.Float32.div(F32.Float32.bits(U32{Fi.Inf(sx)}), F32.Float32.bits(_))} : U32}
      {\{False: \{False: {==}; \{True: {==}; \{}}}; \{True: \{False: {==}; \{True: {==}; \{}}}; \{}}} : @sx3: Bool -> @sy3: Bool -> {Div(U32{Fi.Inf(sx3)}, U32{Fi.Inf(sy3)}) == U32{F32.Float32.div(F32.Float32.bits(U32{Fi.Inf(sx3)}), F32.Float32.bits(U32{Fi.Inf(sy3)}))} : U32}}(sx, sy)
    case Vi.View.inf{+sx, +hx} Vi.View.zero{+sy, +hy}:
      %Equal.sym(U32, x, U32{Fi.Inf(sx)}, hx) : {Div(_, y) == U32{F32.Float32.div(F32.Float32.bits(_), F32.Float32.bits(y))} : U32}
      %Equal.sym(U32, y, Ro.Sign(sy), hy) : {Div(U32{Fi.Inf(sx)}, _) == U32{F32.Float32.div(F32.Float32.bits(U32{Fi.Inf(sx)}), F32.Float32.bits(_))} : U32}
      {\{False: \{False: {==}; \{True: {==}; \{}}}; \{True: \{False: {==}; \{True: {==}; \{}}}; \{}}} : @sx4: Bool -> @sy4: Bool -> {Div(U32{Fi.Inf(sx4)}, Ro.Sign(sy4)) == U32{F32.Float32.div(F32.Float32.bits(U32{Fi.Inf(sx4)}), F32.Float32.bits(Ro.Sign(sy4)))} : U32}}(sx, sy)
    case Vi.View.zero{+sx, +hx} Vi.View.inf{+sy, +hy}:
      %Equal.sym(U32, x, Ro.Sign(sx), hx) : {Div(_, y) == U32{F32.Float32.div(F32.Float32.bits(_), F32.Float32.bits(y))} : U32}
      %Equal.sym(U32, y, U32{Fi.Inf(sy)}, hy) : {Div(Ro.Sign(sx), _) == U32{F32.Float32.div(F32.Float32.bits(Ro.Sign(sx)), F32.Float32.bits(_))} : U32}
      {\{False: \{False: {==}; \{True: {==}; \{}}}; \{True: \{False: {==}; \{True: {==}; \{}}}; \{}}} : @sx5: Bool -> @sy5: Bool -> {Div(Ro.Sign(sx5), U32{Fi.Inf(sy5)}) == U32{F32.Float32.div(F32.Float32.bits(Ro.Sign(sx5)), F32.Float32.bits(U32{Fi.Inf(sy5)}))} : U32}}(sx, sy)
    case Vi.View.zero{+sx, +hx} Vi.View.number{+sy, +ey, +gy, +hy}:
      %Equal.sym(U32, x, Ro.Sign(sx), hx) : {Div(_, y) == U32{F32.Float32.div(F32.Float32.bits(_), F32.Float32.bits(y))} : U32}
      {\{Vi.Number: +szy => cly2 => _ => _ => ally => somey => _ => _ => _ => +lessy => (+hs = sign.eq(Ro.Sign(sx), y, sx, sy, sig.zero(sx), num.sig(y, sy, ey, gy, szy)); +ynz = num.abs.nz2(y, sy, ey, gy, szy, ally, somey); +yninf = K.u32.lt.ne(Vi.Abs(y), 2139095040, lessy); +ynlt = Q.lt.not(Vi.Abs(y), 2139095040, (%lessy : {Cmp.is_lt(U32.cmp(Vi.Abs(y), 2139095040)) == Cmp.is_lt(_) : Bool}; {==})); +esw = swap.keep(Vi.Abs(y), ynz, yninf); %Equal.sym(U32, Vi.Abs(Ro.Sign(sx)), 0, Sadd.zero.abs(sx)) : {Bool.pick(U32, U32.is_ne(Ti.Is.nan(_, Swap(Vi.Abs(y))), 0), 2143289344, Bool.pick(U32, U32.is_ne(Ti.Is.inf(_, Swap(Vi.Abs(y))), 0), Ro.Round(Ti.Sign.xor(Ro.Sign(sx), y), 1000, 1), Bool.pick(U32, U32.is_ne(Ti.Both.nz(_, Swap(Vi.Abs(y))), 0), Ro.Round(Ti.Sign.xor(Ro.Sign(sx), y), DivFE(Ti.AllE(_), Ti.AllE(Swap(Vi.Abs(y)))), DivFM(Ti.AllV(_), Ti.AllV(Swap(Vi.Abs(y))))), Ti.Sign.xor(Ro.Sign(sx), y)))) == Mt.Out(73n, Fl.Float.div.class(23n, 24n, Cl.Class(F32.Float32.bits(Ro.Sign(sx))), Cl.Class(F32.Float32.bits(y)))) : U32}; %Equal.sym(U32, Swap(Vi.Abs(y)), Vi.Abs(y), esw) : {Bool.pick(U32, U32.is_ne(Ti.Is.nan(0, _), 0), 2143289344, Bool.pick(U32, U32.is_ne(Ti.Is.inf(0, _), 0), Ro.Round(Ti.Sign.xor(Ro.Sign(sx), y), 1000, 1), Bool.pick(U32, U32.is_ne(Ti.Both.nz(0, _), 0), Ro.Round(Ti.Sign.xor(Ro.Sign(sx), y), DivFE(Ti.AllE(0), Ti.AllE(_)), DivFM(Ti.AllV(0), Ti.AllV(_))), Ti.Sign.xor(Ro.Sign(sx), y)))) == Mt.Out(73n, Fl.Float.div.class(23n, 24n, Cl.Class(F32.Float32.bits(Ro.Sign(sx))), Cl.Class(F32.Float32.bits(y)))) : U32}; %Equal.sym(Bool, U32.is_lt(2139095040, Vi.Abs(y)), False{}, ynlt) : {Bool.pick(U32, U32.is_ne(U32.or(0, U32.or(Me.Bit(_), U32.or(U32.and(0, Me.Bit(U32.is_eq(Vi.Abs(y), 0))), U32.and(1, Me.Bit(U32.is_eq(Vi.Abs(y), 2139095040)))))), 0), 2143289344, Bool.pick(U32, U32.is_ne(U32.or(0, Me.Bit(U32.is_eq(Vi.Abs(y), 2139095040))), 0), Ro.Round(Ti.Sign.xor(Ro.Sign(sx), y), 1000, 1), Bool.pick(U32, U32.is_ne(U32.and(0, Me.Bit(U32.is_ne(Vi.Abs(y), 0))), 0), Ro.Round(Ti.Sign.xor(Ro.Sign(sx), y), DivFE(Ti.AllE(0), Ti.AllE(Vi.Abs(y))), DivFM(Ti.AllV(0), Ti.AllV(Vi.Abs(y)))), Ti.Sign.xor(Ro.Sign(sx), y)))) == Mt.Out(73n, Fl.Float.div.class(23n, 24n, Cl.Class(F32.Float32.bits(Ro.Sign(sx))), Cl.Class(F32.Float32.bits(y)))) : U32}; %Equal.sym(Bool, U32.is_eq(Vi.Abs(y), 2139095040), False{}, yninf) : {Bool.pick(U32, U32.is_ne(U32.or(0, U32.or(0, U32.or(U32.and(0, Me.Bit(U32.is_eq(Vi.Abs(y), 0))), U32.and(1, Me.Bit(_))))), 0), 2143289344, Bool.pick(U32, U32.is_ne(U32.or(0, Me.Bit(_)), 0), Ro.Round(Ti.Sign.xor(Ro.Sign(sx), y), 1000, 1), Bool.pick(U32, U32.is_ne(U32.and(0, Me.Bit(U32.is_ne(Vi.Abs(y), 0))), 0), Ro.Round(Ti.Sign.xor(Ro.Sign(sx), y), DivFE(Ti.AllE(0), Ti.AllE(Vi.Abs(y))), DivFM(Ti.AllV(0), Ti.AllV(Vi.Abs(y)))), Ti.Sign.xor(Ro.Sign(sx), y)))) == Mt.Out(73n, Fl.Float.div.class(23n, 24n, Cl.Class(F32.Float32.bits(Ro.Sign(sx))), Cl.Class(F32.Float32.bits(y)))) : U32}; %Equal.sym(U32, U32.and(0, Me.Bit(U32.is_eq(Vi.Abs(y), 0))), 0, Lo.u32.zero.and(Me.Bit(U32.is_eq(Vi.Abs(y), 0)))) : {Bool.pick(U32, U32.is_ne(U32.or(0, U32.or(0, U32.or(_, 0))), 0), 2143289344, Bool.pick(U32, False{}, Ro.Round(Ti.Sign.xor(Ro.Sign(sx), y), 1000, 1), Bool.pick(U32, U32.is_ne(U32.and(0, Me.Bit(U32.is_ne(Vi.Abs(y), 0))), 0), Ro.Round(Ti.Sign.xor(Ro.Sign(sx), y), DivFE(Ti.AllE(0), Ti.AllE(Vi.Abs(y))), DivFM(Ti.AllV(0), Ti.AllV(Vi.Abs(y)))), Ti.Sign.xor(Ro.Sign(sx), y)))) == Mt.Out(73n, Fl.Float.div.class(23n, 24n, Cl.Class(F32.Float32.bits(Ro.Sign(sx))), Cl.Class(F32.Float32.bits(y)))) : U32}; %Equal.sym(U32, U32.and(0, Me.Bit(U32.is_ne(Vi.Abs(y), 0))), 0, Lo.u32.zero.and(Me.Bit(U32.is_ne(Vi.Abs(y), 0)))) : {Bool.pick(U32, U32.is_ne(_, 0), Ro.Round(Ti.Sign.xor(Ro.Sign(sx), y), DivFE(Ti.AllE(0), Ti.AllE(Vi.Abs(y))), DivFM(Ti.AllV(0), Ti.AllV(Vi.Abs(y)))), Ti.Sign.xor(Ro.Sign(sx), y)) == Mt.Out(73n, Fl.Float.div.class(23n, 24n, Cl.Class(F32.Float32.bits(Ro.Sign(sx))), Cl.Class(F32.Float32.bits(y)))) : U32}; %Equal.sym(Fl.Float.Class<24n>, Cl.Class(F32.Float32.bits(Ro.Sign(sx))), Fl.Float.Class.zero{sx}, zero.class(sx)) : {Ti.Sign.xor(Ro.Sign(sx), y) == Mt.Out(73n, Fl.Float.div.class(23n, 24n, _, Cl.Class(F32.Float32.bits(y)))) : U32}; %Equal.sym(Fl.Float.Class<24n>, Cl.Class(F32.Float32.bits(y)), Mt.Num(23n, sy, gy, Vi.Low(ey)), cly2) : {Ti.Sign.xor(Ro.Sign(sx), y) == Mt.Out(73n, Fl.Float.div.class(23n, 24n, Fl.Float.Class.zero{sx}, _)) : U32}; (%Equal.sym(U32, Mt.Out(73n, Fl.Float.Class.zero{Bool.xor(sx, sy)}), Ro.Sign(Bool.xor(sx, sy)), Mt.out.zero(73n, Bool.xor(sx, sy))) : {Ti.Sign.xor(Ro.Sign(sx), y) == _ : U32}; hs)); \{}} : @+hy2: Vi.Number<y, sy, ey, gy> -> {Div(Ro.Sign(sx), y) == U32{F32.Float32.div(F32.Float32.bits(Ro.Sign(sx)), F32.Float32.bits(y))} : U32}}(hy)
    case Vi.View.number{+sx, +ex, +gx, +hx} Vi.View.zero{+sy, +hy}:
      %Equal.sym(U32, y, Ro.Sign(sy), hy) : {Div(x, _) == U32{F32.Float32.div(F32.Float32.bits(x), F32.Float32.bits(_))} : U32}
      {\{Vi.Number: +szx => clx2 => _ => _ => allx => somex => _ => _ => _ => +lessx => (+hs2 = sign.eq(x, Ro.Sign(sy), sx, sy, num.sig(x, sx, ex, gx, szx), sig.zero(sy)); +xnz = num.abs.nz2(x, sx, ex, gx, szx, allx, somex); +xninf = K.u32.lt.ne(Vi.Abs(x), 2139095040, lessx); +xnlt = Q.lt.not(Vi.Abs(x), 2139095040, (%lessx : {Cmp.is_lt(U32.cmp(Vi.Abs(x), 2139095040)) == Cmp.is_lt(_) : Bool}; {==})); +esw2 : {Swap(Vi.Abs(Ro.Sign(sy))) == 2139095040 : U32} = Equal.cong(U32, U32, a => Swap(a), Vi.Abs(Ro.Sign(sy)), 0, Sadd.zero.abs(sy)); +fs = Ti.Sign.xor(x, Ro.Sign(sy)); +ax2 = Vi.Abs(x); +rn = Ro.Round(fs, DivFE(Ti.AllE(ax2), Ti.AllE(Swap(Vi.Abs(Ro.Sign(sy))))), DivFM(Ti.AllV(ax2), Ti.AllV(Swap(Vi.Abs(Ro.Sign(sy)))))); +ediv : {Div(x, Ro.Sign(sy)) == Ro.Round(fs, 1000, 1) : U32} = (%Equal.sym(U32, Swap(Vi.Abs(Ro.Sign(sy))), 2139095040, esw2) : {Div.at(fs, ax2, _, rn) == Ro.Round(fs, 1000, 1) : U32}; (%Equal.sym(Bool, U32.is_lt(2139095040, ax2), False{}, xnlt) : {Bool.pick(U32, U32.is_ne(U32.or(Me.Bit(_), U32.or(0, U32.or(U32.and(Me.Bit(U32.is_eq(ax2, 2139095040)), 0), U32.and(Me.Bit(U32.is_eq(ax2, 0)), 1)))), 0), 2143289344, Bool.pick(U32, U32.is_ne(U32.or(Me.Bit(U32.is_eq(ax2, 2139095040)), 1), 0), Ro.Round(fs, 1000, 1), Bool.pick(U32, U32.is_ne(U32.and(Me.Bit(U32.is_ne(ax2, 0)), 1), 0), rn, fs))) == Ro.Round(fs, 1000, 1) : U32}; %Equal.sym(Bool, U32.is_eq(ax2, 2139095040), False{}, xninf) : {Bool.pick(U32, U32.is_ne(U32.or(0, U32.or(0, U32.or(U32.and(Me.Bit(_), 0), U32.and(Me.Bit(U32.is_eq(ax2, 0)), 1)))), 0), 2143289344, Bool.pick(U32, U32.is_ne(U32.or(Me.Bit(_), 1), 0), Ro.Round(fs, 1000, 1), Bool.pick(U32, U32.is_ne(U32.and(Me.Bit(U32.is_ne(ax2, 0)), 1), 0), rn, fs))) == Ro.Round(fs, 1000, 1) : U32}; %Equal.sym(Bool, U32.is_eq(ax2, 0), False{}, xnz) : {Bool.pick(U32, U32.is_ne(U32.or(0, U32.or(0, U32.or(0, U32.and(Me.Bit(_), 1)))), 0), 2143289344, Bool.pick(U32, True{}, Ro.Round(fs, 1000, 1), Bool.pick(U32, U32.is_ne(U32.and(Me.Bit(Bool.not(_)), 1), 0), rn, fs))) == Ro.Round(fs, 1000, 1) : U32}; {==})); %Equal.sym(U32, Div(x, Ro.Sign(sy)), Ro.Round(fs, 1000, 1), ediv) : {_ == Mt.Out(73n, Fl.Float.div.class(23n, 24n, Cl.Class(F32.Float32.bits(x)), Cl.Class(F32.Float32.bits(Ro.Sign(sy))))) : U32}; %Equal.sym(Fl.Float.Class<24n>, Cl.Class(F32.Float32.bits(x)), Mt.Num(23n, sx, gx, Vi.Low(ex)), clx2) : {Ro.Round(fs, 1000, 1) == Mt.Out(73n, Fl.Float.div.class(23n, 24n, _, Cl.Class(F32.Float32.bits(Ro.Sign(sy))))) : U32}; %Equal.sym(Fl.Float.Class<24n>, Cl.Class(F32.Float32.bits(Ro.Sign(sy))), Fl.Float.Class.zero{sy}, zero.class(sy)) : {Ro.Round(fs, 1000, 1) == Mt.Out(73n, Fl.Float.div.class(23n, 24n, Mt.Num(23n, sx, gx, Vi.Low(ex)), _)) : U32}; %Equal.sym(U32, fs, Ro.Sign(Bool.xor(sx, sy)), hs2) : {Ro.Round(_, 1000, 1) == Mt.Out(73n, Fl.Float.Class.inf{Bool.xor(sx, sy)}) : U32}; (%Equal.sym(U32, Mt.Out(73n, Fl.Float.Class.inf{Bool.xor(sx, sy)}), U32.or(2139095040, Ro.Sign(Bool.xor(sx, sy))), Mt.out.inf(73n, Bool.xor(sx, sy))) : {Ro.Round(Ro.Sign(Bool.xor(sx, sy)), 1000, 1) == _ : U32}; round.inf(Bool.xor(sx, sy)))); \{}} : @+hx2: Vi.Number<x, sx, ex, gx> -> {Div(x, Ro.Sign(sy)) == U32{F32.Float32.div(F32.Float32.bits(x), F32.Float32.bits(Ro.Sign(sy)))} : U32}}(hx)
    case Vi.View.inf{+sx, +hx} Vi.View.number{+sy, +ey, +gy, +hy}:
      %Equal.sym(U32, x, U32{Fi.Inf(sx)}, hx) : {Div(_, y) == U32{F32.Float32.div(F32.Float32.bits(_), F32.Float32.bits(y))} : U32}
      {\{Vi.Number: +szy2 => cly3 => _ => _ => ally2 => somey2 => _ => _ => _ => +lessy2 => (+hs3 = sign.eq(U32{Fi.Inf(sx)}, y, sx, sy, sig.inf(sx), num.sig(y, sy, ey, gy, szy2)); +ynz2 = num.abs.nz2(y, sy, ey, gy, szy2, ally2, somey2); +yninf2 = K.u32.lt.ne(Vi.Abs(y), 2139095040, lessy2); +ynlt2 = Q.lt.not(Vi.Abs(y), 2139095040, (%lessy2 : {Cmp.is_lt(U32.cmp(Vi.Abs(y), 2139095040)) == Cmp.is_lt(_) : Bool}; {==})); +esw3 = swap.keep(Vi.Abs(y), ynz2, yninf2); %Equal.sym(U32, Vi.Abs(U32{Fi.Inf(sx)}), 2139095040, Sadd.inf.abs(sx)) : {Bool.pick(U32, U32.is_ne(Ti.Is.nan(_, Swap(Vi.Abs(y))), 0), 2143289344, Bool.pick(U32, U32.is_ne(Ti.Is.inf(_, Swap(Vi.Abs(y))), 0), Ro.Round(Ti.Sign.xor(U32{Fi.Inf(sx)}, y), 1000, 1), Bool.pick(U32, U32.is_ne(Ti.Both.nz(_, Swap(Vi.Abs(y))), 0), Ro.Round(Ti.Sign.xor(U32{Fi.Inf(sx)}, y), DivFE(Ti.AllE(_), Ti.AllE(Swap(Vi.Abs(y)))), DivFM(Ti.AllV(_), Ti.AllV(Swap(Vi.Abs(y))))), Ti.Sign.xor(U32{Fi.Inf(sx)}, y)))) == Mt.Out(73n, Fl.Float.div.class(23n, 24n, Cl.Class(F32.Float32.bits(U32{Fi.Inf(sx)})), Cl.Class(F32.Float32.bits(y)))) : U32}; %Equal.sym(U32, Swap(Vi.Abs(y)), Vi.Abs(y), esw3) : {Bool.pick(U32, U32.is_ne(Ti.Is.nan(2139095040, _), 0), 2143289344, Bool.pick(U32, U32.is_ne(Ti.Is.inf(2139095040, _), 0), Ro.Round(Ti.Sign.xor(U32{Fi.Inf(sx)}, y), 1000, 1), Bool.pick(U32, U32.is_ne(Ti.Both.nz(2139095040, _), 0), Ro.Round(Ti.Sign.xor(U32{Fi.Inf(sx)}, y), DivFE(Ti.AllE(2139095040), Ti.AllE(_)), DivFM(Ti.AllV(2139095040), Ti.AllV(_))), Ti.Sign.xor(U32{Fi.Inf(sx)}, y)))) == Mt.Out(73n, Fl.Float.div.class(23n, 24n, Cl.Class(F32.Float32.bits(U32{Fi.Inf(sx)})), Cl.Class(F32.Float32.bits(y)))) : U32}; %Equal.sym(Bool, U32.is_lt(2139095040, Vi.Abs(y)), False{}, ynlt2) : {Bool.pick(U32, U32.is_ne(U32.or(0, U32.or(Me.Bit(_), U32.or(U32.and(1, Me.Bit(U32.is_eq(Vi.Abs(y), 0))), U32.and(0, Me.Bit(U32.is_eq(Vi.Abs(y), 2139095040)))))), 0), 2143289344, Bool.pick(U32, U32.is_ne(U32.or(1, Me.Bit(U32.is_eq(Vi.Abs(y), 2139095040))), 0), Ro.Round(Ti.Sign.xor(U32{Fi.Inf(sx)}, y), 1000, 1), Bool.pick(U32, U32.is_ne(U32.and(1, Me.Bit(U32.is_ne(Vi.Abs(y), 0))), 0), Ro.Round(Ti.Sign.xor(U32{Fi.Inf(sx)}, y), DivFE(Ti.AllE(2139095040), Ti.AllE(Vi.Abs(y))), DivFM(Ti.AllV(2139095040), Ti.AllV(Vi.Abs(y)))), Ti.Sign.xor(U32{Fi.Inf(sx)}, y)))) == Mt.Out(73n, Fl.Float.div.class(23n, 24n, Cl.Class(F32.Float32.bits(U32{Fi.Inf(sx)})), Cl.Class(F32.Float32.bits(y)))) : U32}; %Equal.sym(Bool, U32.is_eq(Vi.Abs(y), 0), False{}, ynz2) : {Bool.pick(U32, U32.is_ne(U32.or(0, U32.or(0, U32.or(U32.and(1, Me.Bit(_)), U32.and(0, Me.Bit(U32.is_eq(Vi.Abs(y), 2139095040)))))), 0), 2143289344, Bool.pick(U32, U32.is_ne(U32.or(1, Me.Bit(U32.is_eq(Vi.Abs(y), 2139095040))), 0), Ro.Round(Ti.Sign.xor(U32{Fi.Inf(sx)}, y), 1000, 1), Bool.pick(U32, U32.is_ne(U32.and(1, Me.Bit(Bool.not(_))), 0), Ro.Round(Ti.Sign.xor(U32{Fi.Inf(sx)}, y), DivFE(Ti.AllE(2139095040), Ti.AllE(Vi.Abs(y))), DivFM(Ti.AllV(2139095040), Ti.AllV(Vi.Abs(y)))), Ti.Sign.xor(U32{Fi.Inf(sx)}, y)))) == Mt.Out(73n, Fl.Float.div.class(23n, 24n, Cl.Class(F32.Float32.bits(U32{Fi.Inf(sx)})), Cl.Class(F32.Float32.bits(y)))) : U32}; %Equal.sym(U32, U32.and(0, Me.Bit(U32.is_eq(Vi.Abs(y), 2139095040))), 0, Lo.u32.zero.and(Me.Bit(U32.is_eq(Vi.Abs(y), 2139095040)))) : {Bool.pick(U32, U32.is_ne(U32.or(0, U32.or(0, U32.or(0, _))), 0), 2143289344, Bool.pick(U32, U32.is_ne(U32.or(1, Me.Bit(U32.is_eq(Vi.Abs(y), 2139095040))), 0), Ro.Round(Ti.Sign.xor(U32{Fi.Inf(sx)}, y), 1000, 1), Bool.pick(U32, True{}, Ro.Round(Ti.Sign.xor(U32{Fi.Inf(sx)}, y), DivFE(Ti.AllE(2139095040), Ti.AllE(Vi.Abs(y))), DivFM(Ti.AllV(2139095040), Ti.AllV(Vi.Abs(y)))), Ti.Sign.xor(U32{Fi.Inf(sx)}, y)))) == Mt.Out(73n, Fl.Float.div.class(23n, 24n, Cl.Class(F32.Float32.bits(U32{Fi.Inf(sx)})), Cl.Class(F32.Float32.bits(y)))) : U32}; %Equal.sym(Bool, U32.is_ne(U32.or(1, Me.Bit(U32.is_eq(Vi.Abs(y), 2139095040))), 0), True{}, or.one.l(Me.Bit(U32.is_eq(Vi.Abs(y), 2139095040)))) : {Bool.pick(U32, _, Ro.Round(Ti.Sign.xor(U32{Fi.Inf(sx)}, y), 1000, 1), Ro.Round(Ti.Sign.xor(U32{Fi.Inf(sx)}, y), DivFE(Ti.AllE(2139095040), Ti.AllE(Vi.Abs(y))), DivFM(Ti.AllV(2139095040), Ti.AllV(Vi.Abs(y))))) == Mt.Out(73n, Fl.Float.div.class(23n, 24n, Cl.Class(F32.Float32.bits(U32{Fi.Inf(sx)})), Cl.Class(F32.Float32.bits(y)))) : U32}; %Equal.sym(Fl.Float.Class<24n>, Cl.Class(F32.Float32.bits(U32{Fi.Inf(sx)})), Fl.Float.Class.inf{sx}, inf.class(sx)) : {Ro.Round(Ti.Sign.xor(U32{Fi.Inf(sx)}, y), 1000, 1) == Mt.Out(73n, Fl.Float.div.class(23n, 24n, _, Cl.Class(F32.Float32.bits(y)))) : U32}; %Equal.sym(Fl.Float.Class<24n>, Cl.Class(F32.Float32.bits(y)), Mt.Num(23n, sy, gy, Vi.Low(ey)), cly3) : {Ro.Round(Ti.Sign.xor(U32{Fi.Inf(sx)}, y), 1000, 1) == Mt.Out(73n, Fl.Float.div.class(23n, 24n, Fl.Float.Class.inf{sx}, _)) : U32}; %Equal.sym(U32, Ti.Sign.xor(U32{Fi.Inf(sx)}, y), Ro.Sign(Bool.xor(sx, sy)), hs3) : {Ro.Round(_, 1000, 1) == Mt.Out(73n, Fl.Float.Class.inf{Bool.xor(sx, sy)}) : U32}; (%Equal.sym(U32, Mt.Out(73n, Fl.Float.Class.inf{Bool.xor(sx, sy)}), U32.or(2139095040, Ro.Sign(Bool.xor(sx, sy))), Mt.out.inf(73n, Bool.xor(sx, sy))) : {Ro.Round(Ro.Sign(Bool.xor(sx, sy)), 1000, 1) == _ : U32}; round.inf(Bool.xor(sx, sy)))); \{}} : @+hy3: Vi.Number<y, sy, ey, gy> -> {Div(U32{Fi.Inf(sx)}, y) == U32{F32.Float32.div(F32.Float32.bits(U32{Fi.Inf(sx)}), F32.Float32.bits(y))} : U32}}(hy)
    case Vi.View.number{+sx, +ex, +gx, +hx} Vi.View.inf{+sy, +hy}:
      %Equal.sym(U32, y, U32{Fi.Inf(sy)}, hy) : {Div(x, _) == U32{F32.Float32.div(F32.Float32.bits(x), F32.Float32.bits(_))} : U32}
      pure.num.inf(x, sx, ex, gx, hx, sy)
    case Vi.View.number{+sx, +ex, +gx, +hx} Vi.View.number{+sy, +ey, +gy, +hy}:
      pure.num.num(x, sx, ex, gx, hx, y, sy, ey, gy, hy)

# LAW: div gives Float32.div
def div() -> Lw.Law(F32.Flo.div{}):
  +t5 = F32.Float32.bits(2147483647)
  +t4 = Ma.Float.round()
  +t3 = Ma.Digits.next(8, Ma.Digits.next(2, Last()))
  Fls.turn(F32.Flo.div{}, +o => +m => +x1 => +x2 => +y1 => +y2 => +u => +w => fs => +fe => +fm => +hc =>
    (+t2 = Lw.Bits(F32.Flo.div{}, x1, y1); (-t1 = Me.Pick(U32.and(1, Vi.Bit.Abs(y1)), 0, Vi.Abs(y1)); (+ax = Vi.Abs(x1); +ay = Swap(Vi.Abs(y1)); +s = Ti.Sign.xor(x1, y1); +a = Ti.AllV(ax); +b = Ti.AllV(ay); +i = Ti.AllE(ax); +j = Ti.AllE(ay); +q1 = StepQ(0n, 0, a, b); +r1 = StepR(0n, a, b); +q2 = StepQ(8n, q1, r1, b); +r2 = StepR(8n, r1, b); +q3 = StepQ(8n, q2, r2, b); +r3 = StepR(8n, r2, b); +q4 = StepQ(8n, q3, r3, b); +r4 = StepR(8n, r3, b); +sh = Ti.Shift24(ay); Ti.run(o, m, x1, x2, y1, y2, x1, u, w, fs, fe, fm, t2, ay, Ro.Round(s, DivFE(i, j), DivFM(a, b)), (%Equal.sym(U32, St.Frame.code(o), 74, hc) : {ay == Ti.Turned(_, Vi.Abs(y1)) : U32}; {==}), h => h0 => h1 => h2 => (+hb = norm.nz.from(ax, ay, {\{True: _ => ez2 => ei2 => (%Equal.sym(Bool, U32.is_eq(Vi.Abs(y1), 0), True{}, ez2) : {Vi.Abs(Me.Pick(U32.and(1, Me.Bit(_)), 2139095040, t1)) == Me.Pick(U32.and(1, Me.Bit(_)), 2139095040, t1) : U32}; {==}); \{False: \{True: ez2 => ei2 => (%Equal.sym(Bool, U32.is_eq(Vi.Abs(y1), 0), False{}, ez2) : {Vi.Abs(Me.Pick(U32.and(1, Me.Bit(_)), 2139095040, t1)) == Me.Pick(U32.and(1, Me.Bit(_)), 2139095040, t1) : U32}; %Equal.sym(Bool, U32.is_eq(Vi.Abs(y1), 2139095040), True{}, ei2) : {Vi.Abs(Me.Pick(U32.and(1, Me.Bit(_)), 0, Vi.Abs(y1))) == Me.Pick(U32.and(1, Me.Bit(_)), 0, Vi.Abs(y1)) : U32}; {==}); \{False: ez2 => ei2 => (%Equal.sym(Bool, U32.is_eq(Vi.Abs(y1), 0), False{}, ez2) : {Vi.Abs(Me.Pick(U32.and(1, Me.Bit(_)), 2139095040, t1)) == Me.Pick(U32.and(1, Me.Bit(_)), 2139095040, t1) : U32}; %Equal.sym(Bool, U32.is_eq(Vi.Abs(y1), 2139095040), False{}, ei2) : {Vi.Abs(Me.Pick(U32.and(1, Me.Bit(_)), 0, Vi.Abs(y1))) == Me.Pick(U32.and(1, Me.Bit(_)), 0, Vi.Abs(y1)) : U32}; {\{U32: +w2 => (%abs.idem.w(32n, w2, t5) : {U32{Word.and(32n, Word.and(32n, w2, t5), t5)} == U32{_} : U32}; {==}); \{}} : @x22: U32 -> {Vi.Abs(Vi.Abs(x22)) == Vi.Abs(x22) : U32}}(y1)); \{}}}; \{}}} : @z2: Bool -> @i2: Bool -> @ez2: {U32.is_eq(Vi.Abs(y1), 0) == z2 : Bool} -> @ei2: {U32.is_eq(Vi.Abs(y1), 2139095040) == i2 : Bool} -> {Vi.Abs(Swap(Vi.Abs(y1))) == Swap(Vi.Abs(y1)) : U32}}(U32.is_eq(Vi.Abs(y1), 0), U32.is_eq(Vi.Abs(y1), 2139095040), {==}, {==}), h0, h1, h2); Ti.both(z => St.Ends(o, m, t2, z), o, m, ax, x2, ay, y2, x1, u, w, s, fe, fm, R.if.yes(z => St.Ends(o, m, t2, z), Ma.Eq(Ma.V(Ma.Code()), Ma.K(74)), Ma.Digits.div(), Ma.Digits.mul(), t4, 0, 0, St.V(o, a, i, b, j, x1, sh, w, s, fe, fm), m, 1, (%Equal.sym(U32, St.Frame.code(o), 74, hc) : {Some{Me.Bit(U32.is_eq(_, 74))} == Some{1} : Maybe<&2, U32>}; {==}), {==}, part(0, 0n, z => St.Ends(o, m, t2, R.Then(z, t4, 0, 0)), o, m, Ma.Digits.next(8, Ma.Digits.next(8, t3)), a, i, b, j, x1, sh, w, s, fe, 0, {==}, {==}, hb, part(8, 8n, z => St.Ends(o, m, t2, R.Then(z, t4, 0, 0)), o, m, Ma.Digits.next(8, t3), r1, i, b, j, x1, O.Left(a, 0n), w, s, fe, q1, {==}, {==}, hb, part(8, 8n, z => St.Ends(o, m, t2, R.Then(z, t4, 0, 0)), o, m, t3, r2, i, b, j, x1, O.Left(r1, 8n), w, s, fe, q2, {==}, {==}, hb, part(8, 8n, z => St.Ends(o, m, t2, R.Then(z, t4, 0, 0)), o, m, Ma.Digits.next(2, Last()), r3, i, b, j, x1, O.Left(r2, 8n), w, s, fe, q3, {==}, {==}, hb, part(2, 2n, z => St.Ends(o, m, t2, R.Then(z, t4, 0, 0)), o, m, Last(), r4, i, b, j, x1, O.Left(r3, 8n), w, s, fe, q4, {==}, {==}, hb, Rr.round(o, m, StepR(2n, r4, b), i, b, j, x1, O.Left(r4, 2n), w, s, DivFE(i, j), DivFM(a, b), t2, h))))))))), pure.view(x1, y1, Vi.view(x1), Vi.view(y1)))))))
