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

# Division of two F32s
# ====================

# Pure machine functions
# ----------------------

def Swap(+y: U32) -> U32:
  Me.Pick(U32.and(1, Me.Bit(U32.is_eq(y, 0))), 2139095040, Me.Pick(U32.and(1, Me.Bit(U32.is_eq(y, 2139095040))), 0, y))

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
  {Ti.Sign.xor(x, y) == Ro.Sign(Bool.xor(sx, sy)) : U32}:
  %Equal.sym(U32, Ti.Sign.xor(x, y), U32.xor(Vi.Sig(x), Vi.Sig(y)), {\{U32: +wx => \{U32: +wy => Equal.cong(Word(32n), U32, w => U32{w}, Word.and(32n, Word.xor(32n, wx, wy), Me.Word.of(2147483648)), Word.xor(32n, Word.and(32n, wx, Me.Word.of(2147483648)), Word.and(32n, wy, Me.Word.of(2147483648))), and.xor.w(32n, wx, wy, Me.Word.of(2147483648))); \{}}; \{}} : @x2: U32 -> @y2: U32 -> {Ti.Sign.xor(x2, y2) == U32.xor(Vi.Sig(x2), Vi.Sig(y2)) : U32}}(x, y)) : {_ == Ro.Sign(Bool.xor(sx, sy)) : U32}
  %Equal.sym(U32, Vi.Sig(x), Ro.Sign(sx), hx) : {U32.xor(_, Vi.Sig(y)) == Ro.Sign(Bool.xor(sx, sy)) : U32}
  %Equal.sym(U32, Vi.Sig(y), Ro.Sign(sy), hy) : {U32.xor(Ro.Sign(sx), _) == Ro.Sign(Bool.xor(sx, sy)) : U32}
  {\{True: \{True: {==}; \{False: {==}; \{}}}; \{False: \{True: {==}; \{False: {==}; \{}}}; \{}}} : @a2: Bool -> @b2: Bool -> {U32.xor(Ro.Sign(a2), Ro.Sign(b2)) == Ro.Sign(Bool.xor(a2, b2)) : U32}}(sx, sy)

def u32.lt.flip(+a: U32, +b: U32, h: {U32.is_lt(a, b) == True{} : Bool}) -> {U32.is_lt(b, a) == False{} : Bool}:
  %Equal.sym(U32, a, Gr.U(U32.to_nat(a)), Nu.of(a)) : {U32.is_lt(b, _) == False{} : Bool}
  %Equal.sym(U32, b, Gr.U(U32.to_nat(b)), Nu.of(b)) : {U32.is_lt(_, Gr.U(U32.to_nat(a))) == False{} : Bool}
  %Equal.sym(Bool, U32.is_lt(Gr.U(U32.to_nat(b)), Gr.U(U32.to_nat(a))), Nat.is_lt(U32.to_nat(b), U32.to_nat(a)), Nu.lt(U32.to_nat(b), U32.to_nat(a), Nu.to.fits(b), Nu.to.fits(a))) : {_ == False{} : Bool}
  Q.nle(U32.to_nat(a), U32.to_nat(b), K.lt.weak(U32.to_nat(a), U32.to_nat(b), Equal.trans(Bool, Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), U32.is_lt(Gr.U(U32.to_nat(a)), Gr.U(U32.to_nat(b))), True{}, Equal.sym(Bool, U32.is_lt(Gr.U(U32.to_nat(a)), Gr.U(U32.to_nat(b))), Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), Nu.lt(U32.to_nat(a), U32.to_nat(b), Nu.to.fits(a), Nu.to.fits(b))), (%Nu.of(a) : {U32.is_lt(_, Gr.U(U32.to_nat(b))) == True{} : Bool}; %Nu.of(b) : {U32.is_lt(a, _) == True{} : Bool}; h))))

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

def u32.cmp.ne.lt(+a: U32, +b: U32, h: {U32.cmp(a, b) == LT{} : Cmp}) -> {U32.is_eq(a, b) == False{} : Bool}:
  Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), U32.cmp(a, b), LT{}, h)

def num.abs.nz2(+x: U32, +s: Bool, +e: Nat, +g: Nat, +sz: {x == Vi.X(s, Cl.Size(e, g)) : U32}, +all: Ne.Fits(31n, Cl.Size(e, g)), +some: {Nat.is_eq(g, 0n) == False{} : Bool}) -> {U32.is_eq(Vi.Abs(x), 0) == False{} : Bool}:
  %Equal.sym(U32, x, Vi.X(s, Cl.Size(e, g)), sz) : {U32.is_eq(Vi.Abs(_), 0) == False{} : Bool}
  %Equal.sym(U32, Vi.Abs(Vi.X(s, Cl.Size(e, g))), Gr.U(Cl.Size(e, g)), Vi.abs(s, Cl.Size(e, g), all)) : {U32.is_eq(_, 0) == False{} : Bool}
  Equal.trans(Bool, U32.is_eq(Gr.U(Cl.Size(e, g)), 0), Nat.is_eq(Cl.Size(e, g), 0n), False{}, Nu.eq(Cl.Size(e, g), 0n, Nu.small(31n, Cl.Size(e, g), {==}, all), {==}), By.nat(g, g2 => @+nz: {Nat.is_eq(g2, 0n) == False{} : Bool} -> {Nat.is_eq(Cl.Size(e, g2), 0n) == False{} : Bool}, +nz => K.ft({Nat.is_eq(Cl.Size(e, 0n), 0n) == False{} : Bool}, nz), p => +nz => (%Equal.sym(Nat, Nat.add(Q.times2(23n, e), 1n+p), 1n+Nat.add(Q.times2(23n, e), p), K.add.succ(Q.times2(23n, e), p)) : {Nat.is_eq(_, 0n) == False{} : Bool}; {==}))(some))

def swap.keep(+y: U32, hz: {U32.is_eq(y, 0) == False{} : Bool}, hi: {U32.is_eq(y, 2139095040) == False{} : Bool}) -> {Swap(y) == y : U32}:
  %Equal.sym(Bool, U32.is_eq(y, 0), False{}, hz) : {Me.Pick(U32.and(1, Me.Bit(_)), 2139095040, Me.Pick(U32.and(1, Me.Bit(U32.is_eq(y, 2139095040))), 0, y)) == y : U32}
  %Equal.sym(Bool, U32.is_eq(y, 2139095040), False{}, hi) : {Me.Pick(U32.and(1, Me.Bit(_)), 0, y) == y : U32}
  {==}

def ne.odd(t: Word(31n)) -> {U32.is_ne(U32{WCon{True{}, t}}, 0) == True{} : Bool}:
  By.cmp(Word.cmp(31n, t, Word.zero(31n)), c => {Bool.not(Cmp.is_eq(Word.cmp.fin(True{}, False{}, c))) == True{} : Bool}, {==}, {==}, {==})

def or.one.l(b: U32) -> {U32.is_ne(U32.or(1, b), 0) == True{} : Bool}:
  match b:
    case U32{WCon{_, +t}}:
      ne.odd(Word.or(31n, Word.zero(31n), t))

def or.eq.zero.b(b: Bool, +x: U32, h: {U32.is_ne(U32.or(Me.Bit(b), x), 0) == False{} : Bool}) -> K.P2({b == False{} : Bool}, {U32.is_ne(x, 0) == False{} : Bool}):
  match b:
    case True{}:
      K.ft(K.P2({b == False{} : Bool}, {U32.is_ne(x, 0) == False{} : Bool}), (%or.one.l(x) : {_ == False{} : Bool}; h))
    case False{}:
      ({==}, (%{\{U32: +w => Equal.cong(Word(32n), U32, v => U32{v}, Word.or(32n, Word.zero(32n), w), w, W.zero.or(32n, w)); \{}} : @b2: U32 -> {U32.or(0, b2) == b2 : U32}}(x) : {U32.is_ne(_, 0) == b : Bool}; h))

def and.ne.zero.b(a: Bool, b: Bool, h: {U32.is_ne(U32.and(Me.Bit(a), Me.Bit(b)), 0) == True{} : Bool}) -> K.P2({a == True{} : Bool}, {b == True{} : Bool}):
  match a b:
    case True{} True{}:
      ({==}, {==})
    case True{} False{}:
      K.ff(K.P2({a == a : Bool}, {b == a : Bool}), h)
    case False{} True{}:
      K.ff(K.P2({a == b : Bool}, {b == b : Bool}), h)
    case False{} False{}:
      K.ff(K.P2({a == True{} : Bool}, {a == True{} : Bool}), h)

def abs.idem.w(n: Nat, a: Word(n), m: Word(n)) -> {Word.and(n, Word.and(n, a, m), m) == Word.and(n, a, m) : Word(n)}:
  match n a m:
    case 0n WNil{} WNil{}:
      {==}
    case 1n++p WCon{+x, +ta} WCon{+y, +tm}:
      W.con2.eq(p, Bool.and(Bool.and(x, y), y), Bool.and(x, y), Word.and(p, Word.and(p, ta, tm), tm), Word.and(p, ta, tm),
        {\{True: \{True: {==}; \{False: {==}; \{}}}; \{False: \{True: {==}; \{False: {==}; \{}}}; \{}}} : @y2: Bool -> @x2: Bool -> {Bool.and(Bool.and(x2, y2), y2) == Bool.and(x2, y2) : Bool}}(y, x), abs.idem.w(p, ta, tm))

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
  Sigma<&2, &2, Nat, sh => K.P2(L.Le(sh, 23n), K.P2(Dg.Top(23n, Q.times2(sh, g)), K.P2({Ti.AllV(v) == Gr.U(Q.times2(sh, g)) : U32}, {Ti.AllE(v) == U32.sub(Gr.U(1n+e), Gr.U(sh)) : U32})))>:
  (+k, r) = sm
  (+top0, +le) = r
  +ep = pos.pred(g, some)
  +top = {(%ep : Dg.Top(k, _); top0) : Dg.Top(k, g)}
  +sh = Nat.sub(23n, k)
  +esh = {K.le.sub(k, 23n, le) : Dg.Eq(Nat.add(k, sh), 23n)}
  +lsh = {L.le([sh, k], [L.F{L.P{L.V{1n}, L.V{0n}}, L.C{23n}}], L.V{0n}, L.C{23n}, (L.eq.le(L.Ev(L.P{L.V{1n}, L.V{0n}}, [sh, k]), L.Ev(L.C{23n}, [sh, k]), esh), {==})) : L.Le(sh, 23n)}
  +hlen = {(%Equal.sym(U32, Vi.DigV(v), Gr.U(g), dv) : {Le.Len(_) == Gr.U(1n+k) : U32}; Le.len(k, g, top, L.le([k], [L.F{L.P{L.C{1n}, L.V{0n}}, L.C{24n}}], L.P{L.C{1n}, L.V{0n}}, L.C{32n}, (le, {==})))) : {Le.Len(Vi.DigV(v)) == Gr.U(1n+k) : U32}}
  +esub = {(%Equal.sym(U32, Le.Len(Vi.DigV(v)), Gr.U(1n+k), hlen) : {U32.sub(24, _) == Gr.U(sh) : U32};
    %esh : {U32.sub(Gr.U(1n+_), Gr.U(1n+k)) == Gr.U(sh) : U32};
    Gr.eq([k, sh], [], Gr.G.s{Gr.G.n{L.P{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}}, Gr.G.n{L.P{L.C{1n}, L.V{0n}}}}, Gr.G.n{L.V{1n}}, {==})) : {U32.sub(24, Le.Len(Vi.DigV(v))) == Gr.U(sh) : U32}}
  +ebits = Ro.amount(sh, K.le.lt(sh, 32n, L.le([sh], [L.F{L.V{0n}, L.C{23n}}], L.P{L.C{1n}, L.V{0n}}, L.C{32n}, (lsh, {==}))))
  +ev = {(%Equal.sym(U32, Vi.DigV(v), Gr.U(g), dv) : {O.Left(_, Wo.Bits(U32.sub(24, Le.Len(Vi.DigV(v))))) == Gr.U(Q.times2(sh, g)) : U32};
    %Equal.sym(U32, U32.sub(24, Le.Len(Vi.DigV(v))), Gr.U(sh), esub) : {O.Left(Gr.U(g), Wo.Bits(_)) == Gr.U(Q.times2(sh, g)) : U32};
    %Equal.sym(Nat, Wo.Bits(Gr.U(sh)), sh, ebits) : {O.Left(Gr.U(g), _) == Gr.U(Q.times2(sh, g)) : U32};
    Nu.left(sh, g)) : {Ti.AllV(v) == Gr.U(Q.times2(sh, g)) : U32}}
  +ee = {(%Equal.sym(U32, Vi.DigE(v), Gr.U(1n+e), de) : {U32.sub(_, U32.sub(24, Le.Len(Vi.DigV(v)))) == U32.sub(Gr.U(1n+e), Gr.U(sh)) : U32};
    %Equal.sym(U32, U32.sub(24, Le.Len(Vi.DigV(v))), Gr.U(sh), esub) : {U32.sub(Gr.U(1n+e), _) == U32.sub(Gr.U(1n+e), Gr.U(sh)) : U32};
    {==}) : {Ti.AllE(v) == U32.sub(Gr.U(1n+e), Gr.U(sh)) : U32}}
  +top2 = {(%esh : Dg.Top(_, Q.times2(sh, g)); Dg.top.times2(k, sh, g, top)) : Dg.Top(23n, Q.times2(sh, g))}
  (sh, (lsh, (top2, (ev, ee))))

def norm.num(+x: U32, +s: Bool, +e: Nat, +g: Nat, +h: Vi.Number<x, s, e, g>) ->
  Sigma<&2, &2, Nat, sh => K.P2(L.Le(sh, 23n), K.P2(Dg.Top(23n, Q.times2(sh, g)), K.P2({Ti.AllV(Vi.Abs(x)) == Gr.U(Q.times2(sh, g)) : U32}, {Ti.AllE(Vi.Abs(x)) == U32.sub(Gr.U(1n+e), Gr.U(sh)) : U32})))>:
  match h:
    case Vi.Number{_, _, +fits, _, _, +some, _, _, +diga, _}:
      (+dv, +de) = diga
      +ep = pos.pred(g, some)
      norm.of(Vi.Abs(x), e, g, fits, some, dv, de, Dg.some(24n, K.pred(g), (%Equal.sym(Nat, 1n+K.pred(g), g, ep) : Ne.Fits(24n, _); fits)))

def norm.nz.from(+ax: U32, +ay: U32, hpos: {Vi.Abs(ay) == ay : U32}, h0: {U32.is_ne(Ti.Is.nan(ax, ay), 0) == False{} : Bool}, h1: {U32.is_ne(Ti.Is.inf(ax, ay), 0) == False{} : Bool}, h2: {U32.is_ne(Ti.Both.nz(ax, ay), 0) == True{} : Bool}) ->
  {U32.is_eq(Ti.AllV(ay), 0) == False{} : Bool}:
  +t0 = U32.or(U32.and(Me.Bit(U32.is_eq(ax, 2139095040)), Me.Bit(U32.is_eq(ay, 0))), U32.and(Me.Bit(U32.is_eq(ax, 0)), Me.Bit(U32.is_eq(ay, 2139095040))))
  +h0r = K.p2.snd({U32.is_lt(2139095040, ax) == False{} : Bool}, {U32.is_ne(U32.or(Me.Bit(U32.is_lt(2139095040, ay)), t0), 0) == False{} : Bool},
    or.eq.zero.b(U32.is_lt(2139095040, ax), U32.or(Me.Bit(U32.is_lt(2139095040, ay)), t0), h0))
  +hnan = K.p2.fst({U32.is_lt(2139095040, ay) == False{} : Bool}, {U32.is_ne(t0, 0) == False{} : Bool},
    or.eq.zero.b(U32.is_lt(2139095040, ay), t0, h0r))
  +h1r = K.p2.snd({U32.is_eq(ax, 2139095040) == False{} : Bool}, {U32.is_ne(Me.Bit(U32.is_eq(ay, 2139095040)), 0) == False{} : Bool},
    or.eq.zero.b(U32.is_eq(ax, 2139095040), Me.Bit(U32.is_eq(ay, 2139095040)), h1))
  +hinf = By.bool(U32.is_eq(ay, 2139095040), b3 => @h4: {U32.is_eq(Me.Bit(b3), 0) == True{} : Bool} -> {b3 == False{} : Bool}, h4 => K.ff({True{} == False{} : Bool}, h4), h4 => {==})(By.bool(U32.is_eq(Me.Bit(U32.is_eq(ay, 2139095040)), 0), b => @h: {Bool.not(b) == False{} : Bool} -> {b == True{} : Bool}, h => {==}, h => K.ft({False{} == True{} : Bool}, h))(h1r))
  +hnz = K.p2.snd({U32.is_ne(ax, 0) == True{} : Bool}, {U32.is_ne(ay, 0) == True{} : Bool},
    and.ne.zero.b(U32.is_ne(ax, 0), U32.is_ne(ay, 0), h2))
  {\{Vi.View.zero: +s => +hy => (+y0 = Equal.trans(U32, ay, Vi.Abs(ay), 0, Equal.sym(U32, Vi.Abs(ay), ay, hpos), (%Equal.sym(U32, ay, Ro.Sign(s), hy) : {Vi.Abs(_) == 0 : U32}; abs.zero(s))); K.ft({U32.is_eq(Ti.AllV(ay), 0) == False{} : Bool}, (%y0 : {U32.is_eq(_, 0) == False{} : Bool}; By.bool(U32.is_eq(ay, 0), b2 => @h3: {Bool.not(b2) == True{} : Bool} -> {b2 == False{} : Bool}, h3 => K.ff({True{} == False{} : Bool}, h3), h3 => {==})(hnz)))); \{Vi.View.inf: +s => +hy => (+yi = Equal.trans(U32, ay, Vi.Abs(ay), 2139095040, Equal.sym(U32, Vi.Abs(ay), ay, hpos), (%Equal.sym(U32, ay, U32{Fi.Inf(s)}, hy) : {Vi.Abs(_) == 2139095040 : U32}; abs.inf(s))); K.ft({U32.is_eq(Ti.AllV(ay), 0) == False{} : Bool}, (%yi : {U32.is_eq(_, 2139095040) == False{} : Bool}; hinf))); \{Vi.View.nan: _ => _ => +gt => (+lt = u32.gt.lt(ay, 2139095040, (%hpos : {U32.cmp(_, 2139095040) == GT{} : Cmp}; gt)); K.ft({U32.is_eq(Ti.AllV(ay), 0) == False{} : Bool}, (%lt : {_ == False{} : Bool}; hnan))); \{Vi.View.number: +s => +e => +g => +h5 => {\{Tuple: +sh => \{Tuple: _ => \{Tuple: +top2 => \{Tuple: +ev => _ => (%hpos : {U32.is_eq(Ti.AllV(_), 0) == False{} : Bool}; %Equal.sym(U32, Ti.AllV(Vi.Abs(ay)), Gr.U(Q.times2(sh, g)), ev) : {U32.is_eq(_, 0) == False{} : Bool}; +fb = Nu.small(24n, Q.times2(sh, g), {==}, Dg.fits.of(23n, Q.times2(sh, g), top2)); Equal.trans(Bool, U32.is_eq(Gr.U(Q.times2(sh, g)), 0), Nat.is_eq(Q.times2(sh, g), 0n), False{}, Nu.eq(Q.times2(sh, g), 0n, fb, {==}), Vi.some.of(Q.times2(sh, g), top2))); \{}}; \{}}; \{}}; \{}} : @nm2: Sigma<&2, &2, Nat, sh2 => K.P2(L.Le(sh2, 23n), K.P2(Dg.Top(23n, Q.times2(sh2, g)), K.P2({Ti.AllV(Vi.Abs(ay)) == Gr.U(Q.times2(sh2, g)) : U32}, {Ti.AllE(Vi.Abs(ay)) == U32.sub(Gr.U(1n+e), Gr.U(sh2)) : U32})))> -> {U32.is_eq(Ti.AllV(ay), 0) == False{} : Bool}}(norm.num(ay, s, e, g, h5)); \{}}}}} : @v2: Vi.View<ay> -> {U32.is_eq(Ti.AllV(ay), 0) == False{} : Bool}}(Vi.view(ay))

# Run of Float.times for div
# --------------------------

# k more digits of the quotient
def part(+n: U32, +k: Nat, -P: R.End() -> Data, +o: St.Frame, +m: Mm.Buffers, +c: Sh.Code, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32,
  hx: {Me.Bin.eval(Sh.Bin.shl{}, xl, n) == Some{O.Left(xl, k)} : Maybe<&2, U32>}, hf: {Me.Bin.eval(Sh.Bin.shl{}, fm, n) == Some{O.Left(fm, k)} : Maybe<&2, U32>},
  +hb: {U32.is_eq(yl, 0) == False{} : Bool},
  next: P(R.Run(c, 0, 0, St.V(o, StepR(k, xl, yl), xh, yl, yh, rl, O.Left(xl, k), w, fs, fe, StepQ(k, fm, xl, yl)), m))) ->
  P(R.Run(Ma.Digits.next(n, c), 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m)):
  +u1 = O.Left(xl, k)
  +vs = St.V(o, xl, xh, yl, yh, rl, u1, w, fs, fe, fm)
  +v2 = St.V(o, xl, xh, yl, yh, rl, u1, w, fs, fe, StepQ(k, fm, xl, yl))
  R.set(P, Ma.U(), Ma.Shl(Ma.X(), n), Ma.Let(Ma.FM(), Ma.Add(Ma.Shl(Ma.V(Ma.FM()), n), Ma.Div(Ma.V(Ma.U()), Ma.Y())), Ma.Let(Ma.XL(), Ma.Mod(Ma.V(Ma.U()), Ma.Y()), c)), 0, 0,
    St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, u1, R.bin(Sh.Bin.shl{}, Ma.X(), Ma.K(n), St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, xl, n, u1, {==}, {==}, hx),
  R.set(P, Ma.FM(), Ma.Add(Ma.Shl(Ma.V(Ma.FM()), n), Ma.Div(Ma.V(Ma.U()), Ma.Y())), Ma.Let(Ma.XL(), Ma.Mod(Ma.V(Ma.U()), Ma.Y()), c), 0, 0, vs, m, StepQ(k, fm, xl, yl),
    R.bin(Sh.Bin.add{}, Ma.Shl(Ma.V(Ma.FM()), n), Ma.Div(Ma.V(Ma.U()), Ma.Y()), vs, m, O.Left(fm, k), U32.div(u1, yl), StepQ(k, fm, xl, yl), R.bin(Sh.Bin.shl{}, Ma.V(Ma.FM()), Ma.K(n), vs, m, fm, n, O.Left(fm, k), {==}, {==}, hf),
      R.bin(Sh.Bin.div{}, Ma.V(Ma.U()), Ma.Y(), vs, m, u1, yl, U32.div(u1, yl), {==}, {==}, Wo.quot(u1, yl, hb)), {==}),
  R.set(P, Ma.XL(), Ma.Mod(Ma.V(Ma.U()), Ma.Y()), c, 0, 0, v2, m, StepR(k, xl, yl),
    R.bin(Sh.Bin.mod{}, Ma.V(Ma.U()), Ma.Y(), v2, m, u1, yl, StepR(k, xl, yl), {==}, {==}, Wo.rest(u1, yl, hb)),
  next)))

def Last() -> Sh.Code:
  Ma.Let(Ma.FM(), Ma.Join(Ma.V(Ma.FM()), Ma.Ne(Ma.X(), Ma.K(0))), Ma.Let(Ma.FE(), Ma.Add(Ma.Sub(Ma.XH(), Ma.YH()), Ma.K(132)), Ma.End()))

# Division arithmetic on Nat
# --------------------------

def mul.dist.r(a: Nat, +b: Nat, +c: Nat) -> Dg.Eq(Nat.mul(Nat.add(a, b), c), Nat.add(Nat.mul(a, c), Nat.mul(b, c))):
  match a:
    case 0n:
      {==}
    case 1n++p:
      %Equal.sym(Nat, Nat.mul(Nat.add(p, b), c), Nat.add(Nat.mul(p, c), Nat.mul(b, c)), mul.dist.r(p, b, c)) : Dg.Eq(Nat.add(c, _), Nat.add(Nat.add(c, Nat.mul(p, c)), Nat.mul(b, c)))
      L.eq([c, Nat.mul(p, c), Nat.mul(b, c)], [], L.P{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}, L.P{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}, {==})

def mul.double.l(a: Nat, +b: Nat) -> Dg.Eq(Nat.mul(Nat.double(a), b), Nat.double(Nat.mul(a, b))):
  match a:
    case 0n:
      {==}
    case 1n++p:
      %Equal.sym(Nat, Nat.mul(Nat.double(p), b), Nat.double(Nat.mul(p, b)), mul.double.l(p, b)) : Dg.Eq(Nat.add(b, Nat.add(b, _)), Nat.double(Nat.add(b, Nat.mul(p, b))))
      L.eq([b, Nat.mul(p, b)], [], L.P{L.V{0n}, L.P{L.V{0n}, L.T{L.V{1n}}}}, L.T{L.P{L.V{0n}, L.V{1n}}}, {==})

def mul.double.r(a: Nat, +b: Nat) -> Dg.Eq(Nat.mul(a, Nat.double(b)), Nat.double(Nat.mul(a, b))):
  match a:
    case 0n:
      {==}
    case 1n++p:
      %Equal.sym(Nat, Nat.mul(p, Nat.double(b)), Nat.double(Nat.mul(p, b)), mul.double.r(p, b)) : Dg.Eq(Nat.add(Nat.double(b), _), Nat.double(Nat.add(b, Nat.mul(p, b))))
      L.eq([b, Nat.mul(p, b)], [], L.P{L.T{L.V{0n}}, L.T{L.V{1n}}}, L.T{L.P{L.V{0n}, L.V{1n}}}, {==})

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

def div.fm.step(+n: Nat, +fm: Nat, +x: Nat, +a: Nat, +c: Nat, +k: Nat, +ln: L.Le(n, 8n), +fb: Ne.Fits(24n, 1n+c), +fx: Ne.Fits(24n, x),
  +hinv: Dg.Eq(Q.times2(k, a), Nat.add(Nat.mul(fm, 1n+c), x)),
  -G: Data,
  go: @+q: Nat -> @+r: Nat ->
    @+hi: Dg.Eq(Q.times2(Nat.add(k, n), a), Nat.add(Nat.mul(q, 1n+c), r)) ->
    @+hr: L.Le(r, c) -> @+fr: Ne.Fits(24n, r) ->
    @+eq: {StepQ(n, Gr.U(fm), Gr.U(x), Gr.U(1n+c)) == Gr.U(q) : U32} ->
    @+er: {StepR(n, Gr.U(x), Gr.U(1n+c)) == Gr.U(r) : U32} -> G) -> G:
  {\{Tuple: +i => \{Tuple: +hr2 => \{Tuple: +fr2 => \{Tuple: +eq2 => er2 => go(Nat.add(Q.times2(n, fm), Nat.div(Q.times2(n, x), 1n+c)))(Nat.mod(Q.times2(n, x), 1n+c))(i)(hr2)(fr2)(eq2)(er2); \{}}; \{}}; \{}}; \{}} : @s2: K.P2(Dg.Eq(Q.times2(Nat.add(k, n), a), Nat.add(Nat.mul(Nat.add(Q.times2(n, fm), Nat.div(Q.times2(n, x), 1n+c)), 1n+c), Nat.mod(Q.times2(n, x), 1n+c))), K.P2(L.Le(Nat.mod(Q.times2(n, x), 1n+c), c), K.P2(Ne.Fits(24n, Nat.mod(Q.times2(n, x), 1n+c)), K.P2({StepQ(n, Gr.U(fm), Gr.U(x), Gr.U(1n+c)) == Gr.U(Nat.add(Q.times2(n, fm), Nat.div(Q.times2(n, x), 1n+c))) : U32}, {StepR(n, Gr.U(x), Gr.U(1n+c)) == Gr.U(Nat.mod(Q.times2(n, x), 1n+c)) : U32})))) -> G}((+nx = Q.times2(n, x); +fnx = Nu.small(Nat.add(n, 24n), nx, L.le([n], [L.F{L.V{0n}, L.C{8n}}], L.P{L.V{0n}, L.C{24n}}, L.C{32n}, (ln, {==})), D.fits.times2(n, 24n, x, fx)); +fb32 = Nu.small(24n, 1n+c, {==}, fb); +qd = Nat.div(nx, 1n+c); +rd = Nat.mod(nx, 1n+c); +dis = Dv.divmod.is(nx, c); +ed = K.p2.fst(Dg.Eq(nx, Nat.add(Nat.mul(qd, 1n+c), rd)), L.Le(rd, c), dis); +hrd = K.p2.snd(Dg.Eq(nx, Nat.add(Nat.mul(qd, 1n+c), rd)), L.Le(rd, c), dis); +frd = N.fits.le(24n, rd, 1n+c, L.le([rd, c], [L.F{L.V{0n}, L.V{1n}}], L.V{0n}, L.P{L.C{1n}, L.V{1n}}, (hrd, {==})), fb); +einv = {(%Equal.sym(Nat, Q.times2(Nat.add(k, n), a), Q.times2(n, Q.times2(k, a)), Dg.times2.add(k, n, a)) : Dg.Eq(_, Nat.add(Nat.mul(Nat.add(Q.times2(n, fm), qd), 1n+c), rd)); %Equal.sym(Nat, Q.times2(k, a), Nat.add(Nat.mul(fm, 1n+c), x), hinv) : Dg.Eq(Q.times2(n, _), Nat.add(Nat.mul(Nat.add(Q.times2(n, fm), qd), 1n+c), rd)); %Equal.sym(Nat, Q.times2(n, Nat.add(Nat.mul(fm, 1n+c), x)), Nat.add(Q.times2(n, Nat.mul(fm, 1n+c)), nx), Cl.times2.sum(n, Nat.mul(fm, 1n+c), x)) : Dg.Eq(_, Nat.add(Nat.mul(Nat.add(Q.times2(n, fm), qd), 1n+c), rd)); %mul.times2.l(n, fm, 1n+c) : Dg.Eq(Nat.add(_, nx), Nat.add(Nat.mul(Nat.add(Q.times2(n, fm), qd), 1n+c), rd)); %Equal.sym(Nat, nx, Nat.add(Nat.mul(qd, 1n+c), rd), ed) : Dg.Eq(Nat.add(Nat.mul(Q.times2(n, fm), 1n+c), _), Nat.add(Nat.mul(Nat.add(Q.times2(n, fm), qd), 1n+c), rd)); %Equal.sym(Nat, Nat.mul(Nat.add(Q.times2(n, fm), qd), 1n+c), Nat.add(Nat.mul(Q.times2(n, fm), 1n+c), Nat.mul(qd, 1n+c)), mul.dist.r(Q.times2(n, fm), qd, 1n+c)) : Dg.Eq(Nat.add(Nat.mul(Q.times2(n, fm), 1n+c), Nat.add(Nat.mul(qd, 1n+c), rd)), Nat.add(_, rd)); L.eq([Nat.mul(Q.times2(n, fm), 1n+c), Nat.mul(qd, 1n+c), rd], [], L.P{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}, L.P{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}, {==})) : Dg.Eq(Q.times2(Nat.add(k, n), a), Nat.add(Nat.mul(Nat.add(Q.times2(n, fm), qd), 1n+c), rd))}; +eqq = {(%Equal.sym(U32, O.Left(Gr.U(fm), n), Gr.U(Q.times2(n, fm)), Nu.left(n, fm)) : {U32.add(_, U32.div(O.Left(Gr.U(x), n), Gr.U(1n+c))) == Gr.U(Nat.add(Q.times2(n, fm), qd)) : U32}; %Equal.sym(U32, O.Left(Gr.U(x), n), Gr.U(nx), Nu.left(n, x)) : {U32.add(Gr.U(Q.times2(n, fm)), U32.div(_, Gr.U(1n+c))) == Gr.U(Nat.add(Q.times2(n, fm), qd)) : U32}; %Equal.sym(U32, U32.div(Gr.U(nx), Gr.U(1n+c)), Gr.U(qd), (%Dv.bits.u(nx) : {U32.div(_, Gr.U(1n+c)) == Gr.U(Nat.div(nx, 1n+c)) : U32}; %Dv.bits.u(1n+c) : {U32.div(Su.U(nx), _) == Gr.U(Nat.div(nx, 1n+c)) : U32}; %Dv.bits.u(Nat.div(nx, 1n+c)) : {U32.div(Su.U(nx), Su.U(1n+c)) == _ : U32}; Dv.u32.div(nx, 1n+c, fnx, fb32))) : {U32.add(Gr.U(Q.times2(n, fm)), _) == Gr.U(Nat.add(Q.times2(n, fm), qd)) : U32}; Equal.sym(U32, Gr.U(Nat.add(Q.times2(n, fm), qd)), U32.add(Gr.U(Q.times2(n, fm)), Gr.U(qd)), Gr.nat(Q.times2(n, fm), qd))) : {StepQ(n, Gr.U(fm), Gr.U(x), Gr.U(1n+c)) == Gr.U(Nat.add(Q.times2(n, fm), qd)) : U32}}; +eqr = {(%Equal.sym(U32, O.Left(Gr.U(x), n), Gr.U(nx), Nu.left(n, x)) : {U32.mod(_, Gr.U(1n+c)) == Gr.U(rd) : U32}; (%Dv.bits.u(nx) : {U32.mod(_, Gr.U(1n+c)) == Gr.U(Nat.mod(nx, 1n+c)) : U32}; %Dv.bits.u(1n+c) : {U32.mod(Su.U(nx), _) == Gr.U(Nat.mod(nx, 1n+c)) : U32}; %Dv.bits.u(Nat.mod(nx, 1n+c)) : {U32.mod(Su.U(nx), Su.U(1n+c)) == _ : U32}; Dv.u32.mod(nx, 1n+c, fnx, fb32))) : {StepR(n, Gr.U(x), Gr.U(1n+c)) == Gr.U(rd) : U32}}; (einv, (hrd, (frd, (eqq, eqr))))))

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

def times2.lt(k: Nat, +a: Nat, +b: Nat, h: L.Le(1n+a, b)) -> L.Le(1n+Q.times2(k, a), Q.times2(k, b)):
  match k:
    case 0n:
      h
    case 1n++p:
      +ih = times2.lt(p, a, b, h)
      %Q.times2.out(p, a) : L.Le(1n+_, Q.times2(1n+p, b))
      %Q.times2.out(p, b) : L.Le(1n+Nat.double(Q.times2(p, a)), _)
      L.le([Q.times2(p, a), Q.times2(p, b)], [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}, L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}], L.P{L.C{1n}, L.T{L.V{0n}}}, L.T{L.V{1n}}, (ih, (ih, {==})))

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
  +dis = Dv.divmod.is(a, c)
  +ea = K.p2.fst(Dg.Eq(a, Nat.add(Nat.mul(q, 1n+c), r)), L.Le(r, c), dis)
  +hr = K.p2.snd(Dg.Eq(a, Nat.add(Nat.mul(q, 1n+c), r)), L.Le(r, c), dis)
  +d = K.pred(Q.times2(k, 1n+c))
  +ed = Dv.top.pred(k, c)
  +e1 = {(%Equal.sym(Nat, a, Nat.add(Nat.mul(q, 1n+c), r), ea) : Dg.Eq(Q.times2(k, _), Nat.add(Nat.mul(q, 1n+d), Q.times2(k, r)));
    %Equal.sym(Nat, Q.times2(k, Nat.add(Nat.mul(q, 1n+c), r)), Nat.add(Q.times2(k, Nat.mul(q, 1n+c)), Q.times2(k, r)), Cl.times2.sum(k, Nat.mul(q, 1n+c), r)) : Dg.Eq(_, Nat.add(Nat.mul(q, 1n+d), Q.times2(k, r)));
    %mul.times2.r(k, q, 1n+c) : Dg.Eq(Nat.add(_, Q.times2(k, r)), Nat.add(Nat.mul(q, 1n+d), Q.times2(k, r)));
    Equal.cong(Nat, Nat, x => Nat.add(Nat.mul(q, x), Q.times2(k, r)), Q.times2(k, 1n+c), 1n+d, ed)) : Dg.Eq(Q.times2(k, a), Nat.add(Nat.mul(q, 1n+d), Q.times2(k, r)))}
  +hlt = times2.lt(k, r, 1n+c, hr)
  +hr2 = {(%ed : L.Le(1n+Q.times2(k, r), _); hlt) : L.Le(Q.times2(k, r), d)}
  %Equal.sym(Nat, Q.times2(k, 1n+c), 1n+d, ed) : K.P2(Dg.Eq(Nat.div(Q.times2(k, a), _), q), Dg.Eq(Nat.mod(Q.times2(k, a), _), Q.times2(k, r)))
  Dv.divmod.of(Q.times2(k, a), q, d, Q.times2(k, r), (e1, hr2))

def lose.div.if(ge: Bool, +a: Nat, +c: Nat, +q: Nat, +r: Nat, +ea: Dg.Eq(a, Nat.add(Nat.mul(q, 1n+c), r)), +hr: L.Le(r, c),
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
      %Equal.sym(Bool, Q.odd(Nat.double(q)), ge, Dg.odd.double(q)) : Dg.Eq(Dg.Jam(Bool.or(b, _), Q.half(Dg.Jam(b, Nat.double(q)))), Dg.Jam(b, q))
      %Equal.sym(Bool, Bool.or(b, ge), b, K.or.f(b)) : Dg.Eq(Dg.Jam(_, Q.half(Dg.Jam(b, Nat.double(q)))), Dg.Jam(b, q))
      %Equal.sym(Nat, Q.half(Dg.Jam(b, Nat.double(q))), Q.half(Nat.double(q)), Dg.half.jam(b, Nat.double(q))) : Dg.Eq(Dg.Jam(b, _), Dg.Jam(b, q))
      %Equal.sym(Nat, Q.half(Nat.double(q)), q, Dg.half.double(q)) : Dg.Eq(Dg.Jam(b, _), Dg.Jam(b, q))
      {==}
    case True{}:
      +r2 = Nat.sub(Nat.double(r), 1n+c)
      +es = K.le.sub(1n+c, Nat.double(r), ege)
      +e2 = {(%Equal.sym(Nat, a, Nat.add(Nat.mul(q, 1n+c), r), ea) : Dg.Eq(Nat.double(_), Nat.add(Nat.mul(1n+Nat.double(q), 1n+c), r2));
        %Equal.sym(Nat, Nat.double(Nat.add(Nat.mul(q, 1n+c), r)), Nat.add(Nat.double(Nat.mul(q, 1n+c)), Nat.double(r)), D.double.add(Nat.mul(q, 1n+c), r)) : Dg.Eq(_, Nat.add(Nat.mul(1n+Nat.double(q), 1n+c), r2));
        %mul.double.l(q, 1n+c) : Dg.Eq(Nat.add(_, Nat.double(r)), Nat.add(Nat.mul(1n+Nat.double(q), 1n+c), r2));
        L.eq([Nat.mul(Nat.double(q), 1n+c), r, c, r2], [L.F{L.T{L.V{1n}}, L.P{L.P{L.C{1n}, L.V{2n}}, L.V{3n}}}], L.P{L.V{0n}, L.T{L.V{1n}}}, L.P{L.P{L.P{L.C{1n}, L.V{2n}}, L.V{0n}}, L.V{3n}}, (L.flip(L.P{L.P{L.C{1n}, L.V{2n}}, L.V{3n}}, L.T{L.V{1n}}, [Nat.mul(Nat.double(q), 1n+c), r, c, r2], es), {==}))) : Dg.Eq(Nat.double(a), Nat.add(Nat.mul(1n+Nat.double(q), 1n+c), r2))}
      +hr2 = {L.le([r2, c, r], [L.F{L.V{2n}, L.V{1n}}, L.F{L.V{2n}, L.V{1n}}, L.F{L.P{L.P{L.C{1n}, L.V{1n}}, L.V{0n}}, L.T{L.V{2n}}}], L.V{0n}, L.V{1n}, (hr, (hr, (L.eq.le(L.Ev(L.P{L.P{L.C{1n}, L.V{1n}}, L.V{0n}}, [r2, c, r]), L.Ev(L.T{L.V{2n}}, [r2, c, r]), es), {==})))) : L.Le(r2, c)}
      +dm = Dv.divmod.of(Nat.double(a), 1n+Nat.double(q), c, r2, (e2, hr2))
      +dq = K.p2.fst(Dg.Eq(Nat.div(Nat.double(a), 1n+c), 1n+Nat.double(q)), Dg.Eq(Nat.mod(Nat.double(a), 1n+c), r2), dm)
      +dr = K.p2.snd(Dg.Eq(Nat.div(Nat.double(a), 1n+c), 1n+Nat.double(q)), Dg.Eq(Nat.mod(Nat.double(a), 1n+c), r2), dm)
      +rnz = Vi.is.zero.no(r, By.nat(r, r3 => @h: L.Le(1n+c, Nat.double(r3)) -> L.Le(1n, r3), h => K.ff(L.Le(1n, 0n), h), p => h => K.le.of_zero(p))(ege))
      +b2 = Bool.not(Nat.is_eq(r2, 0n))
      %Equal.sym(Nat, Nat.div(Nat.double(a), 1n+c), 1n+Nat.double(q), dq) : Dg.Eq(Dg.Lose(1n, Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Nat.double(a), 1n+c), 0n)), _)), Dg.Jam(Bool.not(Nat.is_eq(r, 0n)), q))
      %Equal.sym(Nat, Nat.mod(Nat.double(a), 1n+c), r2, dr) : Dg.Eq(Dg.Lose(1n, Dg.Jam(Bool.not(Nat.is_eq(_, 0n)), 1n+Nat.double(q))), Dg.Jam(Bool.not(Nat.is_eq(r, 0n)), q))
      %Equal.sym(Bool, Nat.is_eq(r, 0n), False{}, rnz) : Dg.Eq(Dg.Lose(1n, Dg.Jam(b2, 1n+Nat.double(q))), Dg.Jam(Bool.not(_), q))
      %Equal.sym(Bool, Q.odd(Dg.Jam(b2, 1n+Nat.double(q))), Bool.or(b2, Q.odd(1n+Nat.double(q))), Dg.jam.odd(b2, 1n+Nat.double(q))) : Dg.Eq(Dg.Jam(_, Q.half(Dg.Jam(b2, 1n+Nat.double(q)))), Dg.Jam(ge, q))
      %Equal.sym(Bool, Q.odd(1n+Nat.double(q)), ge, Dg.odd.more(q)) : Dg.Eq(Dg.Jam(Bool.or(b2, _), Q.half(Dg.Jam(b2, 1n+Nat.double(q)))), Dg.Jam(ge, q))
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
      %Q.times2.out(p, a) : Dg.Eq(Dg.Lose(1n+p, Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(_, 1n+c), 0n)), Nat.div(_, 1n+c))), Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(a, 1n+c), 0n)), Nat.div(a, 1n+c)))
      %Equal.sym(Nat, Dg.Lose(Nat.add(1n, p), Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Nat.double(Q.times2(p, a)), 1n+c), 0n)), Nat.div(Nat.double(Q.times2(p, a)), 1n+c))),
        Dg.Lose(p, Dg.Lose(1n, Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Nat.double(Q.times2(p, a)), 1n+c), 0n)), Nat.div(Nat.double(Q.times2(p, a)), 1n+c)))),
        Dg.lose.add(1n, p, Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Nat.double(Q.times2(p, a)), 1n+c), 0n)), Nat.div(Nat.double(Q.times2(p, a)), 1n+c)))) :
        Dg.Eq(_, Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(a, 1n+c), 0n)), Nat.div(a, 1n+c)))
      %Equal.sym(Nat, Dg.Lose(1n, Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Nat.double(Q.times2(p, a)), 1n+c), 0n)), Nat.div(Nat.double(Q.times2(p, a)), 1n+c))),
        Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Q.times2(p, a), 1n+c), 0n)), Nat.div(Q.times2(p, a), 1n+c)),
        (+dis = Dv.divmod.is(Q.times2(p, a), c); +ea = K.p2.fst(Dg.Eq(Q.times2(p, a), Nat.add(Nat.mul(Nat.div(Q.times2(p, a), 1n+c), 1n+c), Nat.mod(Q.times2(p, a), 1n+c))), L.Le(Nat.mod(Q.times2(p, a), 1n+c), c), dis); +hr = K.p2.snd(Dg.Eq(Q.times2(p, a), Nat.add(Nat.mul(Nat.div(Q.times2(p, a), 1n+c), 1n+c), Nat.mod(Q.times2(p, a), 1n+c))), L.Le(Nat.mod(Q.times2(p, a), 1n+c), c), dis); lose.div.if(Nat.is_le(1n+c, Nat.double(Nat.mod(Q.times2(p, a), 1n+c))), Q.times2(p, a), c, Nat.div(Q.times2(p, a), 1n+c), Nat.mod(Q.times2(p, a), 1n+c), ea, hr, {==}))) : Dg.Eq(Dg.Lose(p, _), Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(a, 1n+c), 0n)), Nat.div(a, 1n+c)))
      lose.div(p, a, c)

def top.ge(k: Nat, +n: Nat, +b1: Nat, +hb1: Dg.Eq(1n, b1), +h: Dg.Top(k, n)) -> L.Le(Q.times2(k, b1), n):
  match k:
    case 0n:
      %hb1 : L.Le(_, n)
      %Equal.sym(Nat, n, 1n, h) : L.Le(1n, _)
      {==}
    case 1n++p:
      %Q.times2.out(p, b1) : L.Le(_, n)
      %Q.halves(n) : L.Le(Nat.double(Q.times2(p, b1)), _)
      By.bool(Q.odd(n), b => L.Le(Nat.double(Q.times2(p, b1)), Q.bit(b, Q.half(n))), L.le([Q.times2(p, b1), Q.half(n)], [L.F{L.V{0n}, L.V{1n}}, L.F{L.V{0n}, L.V{1n}}], L.T{L.V{0n}}, L.P{L.C{1n}, L.T{L.V{1n}}}, (top.ge(p, Q.half(n), b1, hb1, h), (top.ge(p, Q.half(n), b1, hb1, h), {==}))), L.le([Q.times2(p, b1), Q.half(n)], [L.F{L.V{0n}, L.V{1n}}, L.F{L.V{0n}, L.V{1n}}], L.T{L.V{0n}}, L.T{L.V{1n}}, (top.ge(p, Q.half(n), b1, hb1, h), (top.ge(p, Q.half(n), b1, hb1, h), {==}))))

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

def mul.le.l(a: Nat, +x: Nat, +y: Nat, +h: L.Le(x, y)) -> L.Le(Nat.mul(a, x), Nat.mul(a, y)):
  match a:
    case 0n:
      {==}
    case 1n++p:
      +ih = mul.le.l(p, x, y, h)
      L.le([x, Nat.mul(p, x), y, Nat.mul(p, y)], [L.F{L.V{0n}, L.V{2n}}, L.F{L.V{1n}, L.V{3n}}], L.P{L.V{0n}, L.V{1n}}, L.P{L.V{2n}, L.V{3n}}, (h, (ih, {==})))

def dbl.lt.cancel(a: Nat, b: Nat, h: L.Le(1n+Nat.double(a), Nat.double(b))) -> L.Le(1n+a, b):
  match a b:
    case 0n 0n:
      K.ff(L.Le(1n, 0n), h)
    case 0n 1n+q:
      K.le.of_zero(q)
    case 1n+_ 0n:
      K.ff(L.Le(1n+a, 0n), h)
    case 1n+p 1n+q:
      dbl.lt.cancel(p, q, h)

def times2.lt.cancel(k: Nat, +a: Nat, +b: Nat, h: L.Le(1n+Q.times2(k, a), Q.times2(k, b))) -> L.Le(1n+a, b):
  match k:
    case 0n:
      h
    case 1n++p:
      +h1 = {(%Equal.sym(Nat, Nat.double(Q.times2(p, a)), Q.times2(1n+p, a), Q.times2.out(p, a)) : L.Le(1n+_, Nat.double(Q.times2(p, b))); %Equal.sym(Nat, Nat.double(Q.times2(p, b)), Q.times2(1n+p, b), Q.times2.out(p, b)) : L.Le(1n+Q.times2(1n+p, a), _); h) : L.Le(1n+Nat.double(Q.times2(p, a)), Nat.double(Q.times2(p, b)))}
      times2.lt.cancel(p, a, b, dbl.lt.cancel(Q.times2(p, a), Q.times2(p, b), h1))

def div.q.lo.of(+a: Nat, +c: Nat, +b1: Nat, +hb1: Dg.Eq(1n, b1), +q: Nat, +r: Nat, +q1: Nat, +hq1: Dg.Eq(1n+q, q1),
  +ea: Dg.Eq(Q.times2(26n, a), Nat.add(Nat.mul(q, 1n+c), r)), +hr: L.Le(r, c),
  +hl1: L.Le(Q.times2(49n, b1), Q.times2(26n, a)), +hlt: L.Le(1n+(1n+c), Q.times2(24n, b1))) ->
  L.Le(1n, Q.halved(25n, q)):
  +hl2 = {(%hq1 : L.Le(1n+Q.times2(49n, b1), Nat.mul(_, 1n+c)); L.le([Q.times2(49n, b1), c, Nat.mul(q, 1n+c), Q.times2(26n, a), r], [L.F{L.V{0n}, L.V{3n}}, L.F{L.V{3n}, L.P{L.V{2n}, L.V{4n}}}, L.F{L.V{4n}, L.V{1n}}], L.P{L.C{1n}, L.V{0n}}, L.P{L.P{L.C{1n}, L.V{1n}}, L.V{2n}}, (hl1, (L.eq.le(L.Ev(L.V{3n}, [Q.times2(49n, b1), c, Nat.mul(q, 1n+c), Q.times2(26n, a), r]), L.Ev(L.P{L.V{2n}, L.V{4n}}, [Q.times2(49n, b1), c, Nat.mul(q, 1n+c), Q.times2(26n, a), r]), ea), (hr, {==}))))) : L.Le(1n+Q.times2(49n, b1), Nat.mul(q1, 1n+c))}
  +hl3 = {(%Equal.trans(Nat, Nat.mul(q1, Q.times2(24n, b1)), Q.times2(24n, Nat.mul(q1, b1)), Q.times2(24n, q1), mul.times2.r(24n, q1, b1), Equal.cong(Nat, Nat, x => Q.times2(24n, x), Nat.mul(q1, b1), q1, mul.one.r(q1, b1, hb1))) : L.Le(Nat.mul(q1, 1n+c), _);
    mul.le.l(q1, 1n+c, Q.times2(24n, b1), L.le([c, Q.times2(24n, b1)], [L.F{L.P{L.C{1n}, L.P{L.C{1n}, L.V{0n}}}, L.V{1n}}], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, (hlt, {==})))) : L.Le(Nat.mul(q1, 1n+c), Q.times2(24n, q1))}
  +hl4 = {(%Dg.times2.add(25n, 24n, b1) : L.Le(1n+_, Q.times2(24n, q1)); K.le.trans(1n+Q.times2(49n, b1), Nat.mul(q1, 1n+c), Q.times2(24n, q1), hl2, hl3)) : L.Le(1n+Q.times2(24n, Q.times2(25n, b1)), Q.times2(24n, q1))}
  +hl5 = {(%Equal.sym(Nat, 1n+q, q1, hq1) : L.Le(1n+Q.times2(25n, b1), _); times2.lt.cancel(24n, Q.times2(25n, b1), q1, hl4)) : L.Le(Q.times2(25n, b1), q)}
  %Equal.sym(Nat, 1n, b1, hb1) : L.Le(_, Q.halved(25n, q))
  %Dg.halved.times2(25n, b1) : L.Le(_, Q.halved(25n, q))
  Dg.halved.mono(25n, Q.times2(25n, b1), q, hl5)

# Strict bound: if 1n+n <= Q.times2(k, m) then 1n+Q.halved(k, n) <= m
def halved.lt(k: Nat, +n: Nat, +m: Nat, h: L.Le(1n+n, Q.times2(k, m))) -> L.Le(1n+Q.halved(k, n), m):
  match k:
    case 0n:
      h
    case 1n++p:
      +h1 = {(%Equal.sym(Nat, Nat.double(Q.times2(p, m)), Q.times2(1n+p, m), Q.times2.out(p, m)) : L.Le(1n+n, _); h) : L.Le(1n+n, Nat.double(Q.times2(p, m)))}
      +h2 = K.lt.le(Q.half(n), Q.times2(p, m), D.lt.unbit(Q.odd(n), Q.half(n), Q.times2(p, m), (%Equal.sym(Nat, Q.bit(Q.odd(n), Q.half(n)), n, Q.halves(n)) : {Nat.is_lt(_, Nat.double(Q.times2(p, m))) == True{} : Bool}; K.le.lt(n, Nat.double(Q.times2(p, m)), h1))))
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

def real.div.eq2(+s: Bool, +sx: Bool, +sy: Bool, +gx: Nat, +gy: Nat, +qx: U32, +qy: U32, +fx: Ne.Fits(24n, gx), +fy: Ne.Fits(24n, gy), +nz: {Nat.is_eq(gy, 0n) == False{} : Bool}) ->
  {Fl.Float.Real.div(23n, 24n, s, Fl.Float.Real{sx, N.from(24n, gx), qx}, Fl.Float.Real{sy, N.from(24n, gy), qy}) ==
    Fl.Float.Real{s, N.from(73n, Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Q.times2(49n, gx), gy), 0n)), Nat.div(Q.times2(49n, gx), gy))), U32.add(U32.sub(U32.sub(qx, qy), 49), 65536)} : Fl.Float.Real<73n>}:
  +cy = K.pred(gy)
  +ey = pos.pred(gy, nz)
  +fcat = D.fits.times2(49n, 24n, gx, fx)
  +ecat = {(%K.add.zero(Q.times2(49n, gx)) : {Sd.Word.cat(49n, 24n, Word.zero(49n), N.from(24n, gx)) == N.from(73n, _) : Word(73n)}; Equal.sym(Word(73n), N.from(73n, Nat.add(Q.times2(49n, gx), 0n)), Sd.Word.cat(49n, 24n, N.from(49n, 0n), N.from(24n, gx)), Cl.join(49n, 24n, gx, 0n, N.eq.fits(49n, 0n, N.to.zero(49n))))) : {Sd.Word.cat(49n, 24n, Word.zero(49n), N.from(24n, gx)) == N.from(73n, Q.times2(49n, gx)) : Word(73n)}}
  +fcy = {(%Equal.sym(Nat, 1n+cy, gy, ey) : Ne.Fits(24n, _); fy) : Ne.Fits(24n, 1n+cy)}
  +edv = Dv.words(24n, 73n, Q.times2(49n, gx), cy, fcat, fcy)
  +q = Nat.div(Q.times2(49n, gx), 1n+cy)
  +r = Nat.mod(Q.times2(49n, gx), 1n+cy)
  +hr = K.p2.snd(Dg.Eq(Q.times2(49n, gx), Nat.add(Nat.mul(q, 1n+cy), r)), L.Le(r, cy), Dv.divmod.is(Q.times2(49n, gx), cy))
  +fr2 = N.fits.le(24n, r, 1n+cy, L.le([r, cy], [L.F{L.V{0n}, L.V{1n}}], L.V{0n}, L.P{L.C{1n}, L.V{1n}}, (hr, {==})), fcy)
  %Equal.sym(Word(73n), Sd.Word.cat(49n, 24n, Word.zero(49n), N.from(24n, gx)), N.from(73n, Q.times2(49n, gx)), ecat) : {Fl.Float.Real.div.of(73n, 24n, s, Sd.Word.divmod(24n, 73n, _, N.from(24n, gy)), U32.add(U32.sub(U32.sub(qx, qy), 49), 65536)) == Fl.Float.Real{s, N.from(73n, Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Q.times2(49n, gx), gy), 0n)), Nat.div(Q.times2(49n, gx), gy))), U32.add(U32.sub(U32.sub(qx, qy), 49), 65536)} : Fl.Float.Real<73n>}
  %ey : {Fl.Float.Real.div.of(73n, 24n, s, Sd.Word.divmod(24n, 73n, N.from(73n, Q.times2(49n, gx)), N.from(24n, _)), U32.add(U32.sub(U32.sub(qx, qy), 49), 65536)) == Fl.Float.Real{s, N.from(73n, Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Q.times2(49n, gx), _), 0n)), Nat.div(Q.times2(49n, gx), _))), U32.add(U32.sub(U32.sub(qx, qy), 49), 65536)} : Fl.Float.Real<73n>}
  %Equal.sym(Word(73n) & Word(24n), Sd.Word.divmod(24n, 73n, N.from(73n, Q.times2(49n, gx)), N.from(24n, 1n+cy)), (N.from(73n, q), N.from(24n, r)), edv) : {Fl.Float.Real.div.of(73n, 24n, s, _, U32.add(U32.sub(U32.sub(qx, qy), 49), 65536)) == Fl.Float.Real{s, N.from(73n, Dg.Jam(Bool.not(Nat.is_eq(r, 0n)), q)), U32.add(U32.sub(U32.sub(qx, qy), 49), 65536)} : Fl.Float.Real<73n>}
  %Equal.sym(Bool, Sd.Word.is_zero(24n, N.from(24n, r)), Nat.is_eq(r, 0n), (%Equal.sym(Cmp, Word.cmp(24n, N.from(24n, r), N.from(24n, 0n)), Nat.cmp(r, 0n), Q.cmp(24n, r, 0n, fr2, N.eq.fits(24n, 0n, N.to.zero(24n)))) : {Cmp.is_eq(_) == Nat.is_eq(r, 0n) : Bool}; {==})) : {Fl.Float.Real{s, Fl.Float.jam(73n, N.from(73n, q), Bool.not(_)), U32.add(U32.sub(U32.sub(qx, qy), 49), 65536)} == Fl.Float.Real{s, N.from(73n, Dg.Jam(Bool.not(Nat.is_eq(r, 0n)), q)), U32.add(U32.sub(U32.sub(qx, qy), 49), 65536)} : Fl.Float.Real<73n>}
  Equal.cong(Word(73n), Fl.Float.Real<73n>, w => Fl.Float.Real{s, w, U32.add(U32.sub(U32.sub(qx, qy), 49), 65536)}, Fl.Float.jam(73n, N.from(73n, q), Bool.not(Nat.is_eq(r, 0n))), N.from(73n, Dg.Jam(Bool.not(Nat.is_eq(r, 0n)), q)), By.bool(Bool.not(Nat.is_eq(r, 0n)), b => {Fl.Float.jam(1n+72n, N.from(1n+72n, q), b) == N.from(1n+72n, Dg.Jam(b, q)) : Word(1n+72n)}, (%Equal.sym(Word(1n+72n), N.from(1n+72n, q), WCon{Q.odd(q), N.from(72n, Q.half(q))}, Q.from.half(q, 72n)) : {Fl.Float.jam(1n+72n, _, True{}) == N.from(1n+72n, Q.bit(True{}, Q.half(q))) : Word(1n+72n)}; %Equal.sym(Word(1n+72n), N.from(1n+72n, Q.bit(True{}, Q.half(q))), WCon{True{}, N.from(72n, Q.half(q))}, Q.from.bit(True{}, Q.half(q), 72n)) : {WCon{Bool.or(Q.odd(q), True{}), N.from(72n, Q.half(q))} == _ : Word(1n+72n)}; W.con2.eq(72n, Bool.or(Q.odd(q), True{}), True{}, N.from(72n, Q.half(q)), N.from(72n, Q.half(q)), K.or.t(Q.odd(q)), {==})), (%Equal.sym(Word(1n+72n), N.from(1n+72n, q), WCon{Q.odd(q), N.from(72n, Q.half(q))}, Q.from.half(q, 72n)) : {Fl.Float.jam(1n+72n, _, False{}) == _ : Word(1n+72n)}; W.con2.eq(72n, Bool.or(Q.odd(q), False{}), Q.odd(q), N.from(72n, Q.half(q)), N.from(72n, Q.half(q)), K.or.f(Q.odd(q)), {==}))))

# Pure numeric case
# -----------------

def pure.num.at(+sx: Bool, +ex: Nat, +gx: Nat, +shx: Nat, +sy: Bool, +ey: Nat, +gy: Nat, +shy: Nat, +c0: Nat,
  +hc0: {c0 == U32.to_nat(65234) : Nat},
  +fx: Ne.Fits(24n, gx), +mx: L.Le(ex, 253n), +lshx: L.Le(shx, 23n), +ta: Dg.Top(23n, Q.times2(shx, gx)),
  +fy: Ne.Fits(24n, gy), +my: L.Le(ey, 253n), +lshy: L.Le(shy, 23n), +tb: Dg.Top(23n, Q.times2(shy, gy)),
  +nzy: {Nat.is_eq(gy, 0n) == False{} : Bool},
  qt: Sigma<&2, &2, Nat, j => K.P2(L.Le(25n, j), K.P2(L.Le(j, 26n), Dg.Top(j, Nat.div(Q.times2(26n, Q.times2(shx, gx)), 1n+K.pred(Q.times2(shy, gy))))))>) ->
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
  +efm = {(%eb : {DivFM(Gr.U(a), Gr.U(_)) == Gr.U(m) : U32}; div.fm.step(0n, 0n, a, a, cb, 0n, {==}, Dg.fits.of(23n, 1n+cb, tb1), Dg.fits.of(23n, a, ta), {==}, {DivFM(Gr.U(a), Gr.U(1n+cb)) == Gr.U(Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Q.times2(26n, a), 1n+cb), 0n)), Nat.div(Q.times2(26n, a), 1n+cb))) : U32}, +q1 => +r1 => +i1 => _ => +fr1 => +eq1 => +er1 => div.fm.step(8n, q1, r1, a, cb, 0n, {==}, Dg.fits.of(23n, 1n+cb, tb1), fr1, i1, {DivFM(Gr.U(a), Gr.U(1n+cb)) == Gr.U(Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Q.times2(26n, a), 1n+cb), 0n)), Nat.div(Q.times2(26n, a), 1n+cb))) : U32}, +q2 => +r2 => +i2 => _ => +fr2 => +eq2 => +er2 => div.fm.step(8n, q2, r2, a, cb, 8n, {==}, Dg.fits.of(23n, 1n+cb, tb1), fr2, i2, {DivFM(Gr.U(a), Gr.U(1n+cb)) == Gr.U(Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Q.times2(26n, a), 1n+cb), 0n)), Nat.div(Q.times2(26n, a), 1n+cb))) : U32}, +q3 => +r3 => +i3 => _ => +fr3 => +eq3 => +er3 => div.fm.step(8n, q3, r3, a, cb, 16n, {==}, Dg.fits.of(23n, 1n+cb, tb1), fr3, i3, {DivFM(Gr.U(a), Gr.U(1n+cb)) == Gr.U(Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Q.times2(26n, a), 1n+cb), 0n)), Nat.div(Q.times2(26n, a), 1n+cb))) : U32}, +q4 => +r4 => +i4 => _ => +fr4 => +eq4 => +er4 => div.fm.step(2n, q4, r4, a, cb, 24n, {==}, Dg.fits.of(23n, 1n+cb, tb1), fr4, i4, {DivFM(Gr.U(a), Gr.U(1n+cb)) == Gr.U(Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Q.times2(26n, a), 1n+cb), 0n)), Nat.div(Q.times2(26n, a), 1n+cb))) : U32}, +q5 => +r5 => +i5 => +hr5 => +fr5 => +eq5 => +er5 => (+dm = Dv.divmod.of(Q.times2(26n, a), q5, cb, r5, (i5, hr5)); +dq = K.p2.fst(Dg.Eq(Nat.div(Q.times2(26n, a), 1n+cb), q5), Dg.Eq(Nat.mod(Q.times2(26n, a), 1n+cb), r5), dm); +dr = K.p2.snd(Dg.Eq(Nat.div(Q.times2(26n, a), 1n+cb), q5), Dg.Eq(Nat.mod(Q.times2(26n, a), 1n+cb), r5), dm); +eqf1 = {(%Equal.sym(U32, StepQ(0n, 0, Gr.U(a), Gr.U(1n+cb)), Gr.U(q1), eq1) : {StepQ(8n, _, StepR(0n, Gr.U(a), Gr.U(1n+cb)), Gr.U(1n+cb)) == Gr.U(q2) : U32}; %Equal.sym(U32, StepR(0n, Gr.U(a), Gr.U(1n+cb)), Gr.U(r1), er1) : {StepQ(8n, Gr.U(q1), _, Gr.U(1n+cb)) == Gr.U(q2) : U32}; eq2) : {StepQ(8n, StepQ(0n, 0, Gr.U(a), Gr.U(1n+cb)), StepR(0n, Gr.U(a), Gr.U(1n+cb)), Gr.U(1n+cb)) == Gr.U(q2) : U32}}; +erf1 = {(%Equal.sym(U32, StepR(0n, Gr.U(a), Gr.U(1n+cb)), Gr.U(r1), er1) : {StepR(8n, _, Gr.U(1n+cb)) == Gr.U(r2) : U32}; er2) : {StepR(8n, StepR(0n, Gr.U(a), Gr.U(1n+cb)), Gr.U(1n+cb)) == Gr.U(r2) : U32}}; +eqf2 = {(%Equal.sym(U32, StepQ(8n, StepQ(0n, 0, Gr.U(a), Gr.U(1n+cb)), StepR(0n, Gr.U(a), Gr.U(1n+cb)), Gr.U(1n+cb)), Gr.U(q2), eqf1) : {StepQ(8n, _, StepR(8n, StepR(0n, Gr.U(a), Gr.U(1n+cb)), Gr.U(1n+cb)), Gr.U(1n+cb)) == Gr.U(q3) : U32}; %Equal.sym(U32, StepR(8n, StepR(0n, Gr.U(a), Gr.U(1n+cb)), Gr.U(1n+cb)), Gr.U(r2), erf1) : {StepQ(8n, Gr.U(q2), _, Gr.U(1n+cb)) == Gr.U(q3) : U32}; eq3) : {StepQ(8n, StepQ(8n, StepQ(0n, 0, Gr.U(a), Gr.U(1n+cb)), StepR(0n, Gr.U(a), Gr.U(1n+cb)), Gr.U(1n+cb)), StepR(8n, StepR(0n, Gr.U(a), Gr.U(1n+cb)), Gr.U(1n+cb)), Gr.U(1n+cb)) == Gr.U(q3) : U32}}; +erf2 = {(%Equal.sym(U32, StepR(8n, StepR(0n, Gr.U(a), Gr.U(1n+cb)), Gr.U(1n+cb)), Gr.U(r2), erf1) : {StepR(8n, _, Gr.U(1n+cb)) == Gr.U(r3) : U32}; er3) : {StepR(8n, StepR(8n, StepR(0n, Gr.U(a), Gr.U(1n+cb)), Gr.U(1n+cb)), Gr.U(1n+cb)) == Gr.U(r3) : U32}}; +eqf3 = {(%Equal.sym(U32, StepQ(8n, StepQ(8n, StepQ(0n, 0, Gr.U(a), Gr.U(1n+cb)), StepR(0n, Gr.U(a), Gr.U(1n+cb)), Gr.U(1n+cb)), StepR(8n, StepR(0n, Gr.U(a), Gr.U(1n+cb)), Gr.U(1n+cb)), Gr.U(1n+cb)), Gr.U(q3), eqf2) : {StepQ(8n, _, StepR(8n, StepR(8n, StepR(0n, Gr.U(a), Gr.U(1n+cb)), Gr.U(1n+cb)), Gr.U(1n+cb)), Gr.U(1n+cb)) == Gr.U(q4) : U32}; %Equal.sym(U32, StepR(8n, StepR(8n, StepR(0n, Gr.U(a), Gr.U(1n+cb)), Gr.U(1n+cb)), Gr.U(1n+cb)), Gr.U(r3), erf2) : {StepQ(8n, Gr.U(q3), _, Gr.U(1n+cb)) == Gr.U(q4) : U32}; eq4) : {StepQ(8n, StepQ(8n, StepQ(8n, StepQ(0n, 0, Gr.U(a), Gr.U(1n+cb)), StepR(0n, Gr.U(a), Gr.U(1n+cb)), Gr.U(1n+cb)), StepR(8n, StepR(0n, Gr.U(a), Gr.U(1n+cb)), Gr.U(1n+cb)), Gr.U(1n+cb)), StepR(8n, StepR(8n, StepR(0n, Gr.U(a), Gr.U(1n+cb)), Gr.U(1n+cb)), Gr.U(1n+cb)), Gr.U(1n+cb)) == Gr.U(q4) : U32}}; +erf3 = {(%Equal.sym(U32, StepR(8n, StepR(8n, StepR(0n, Gr.U(a), Gr.U(1n+cb)), Gr.U(1n+cb)), Gr.U(1n+cb)), Gr.U(r3), erf2) : {StepR(8n, _, Gr.U(1n+cb)) == Gr.U(r4) : U32}; er4) : {StepR(8n, StepR(8n, StepR(8n, StepR(0n, Gr.U(a), Gr.U(1n+cb)), Gr.U(1n+cb)), Gr.U(1n+cb)), Gr.U(1n+cb)) == Gr.U(r4) : U32}}; +eqf4 = {(%Equal.sym(U32, StepQ(8n, StepQ(8n, StepQ(8n, StepQ(0n, 0, Gr.U(a), Gr.U(1n+cb)), StepR(0n, Gr.U(a), Gr.U(1n+cb)), Gr.U(1n+cb)), StepR(8n, StepR(0n, Gr.U(a), Gr.U(1n+cb)), Gr.U(1n+cb)), Gr.U(1n+cb)), StepR(8n, StepR(8n, StepR(0n, Gr.U(a), Gr.U(1n+cb)), Gr.U(1n+cb)), Gr.U(1n+cb)), Gr.U(1n+cb)), Gr.U(q4), eqf3) : {StepQ(2n, _, StepR(8n, StepR(8n, StepR(8n, StepR(0n, Gr.U(a), Gr.U(1n+cb)), Gr.U(1n+cb)), Gr.U(1n+cb)), Gr.U(1n+cb)), Gr.U(1n+cb)) == Gr.U(q5) : U32}; %Equal.sym(U32, StepR(8n, StepR(8n, StepR(8n, StepR(0n, Gr.U(a), Gr.U(1n+cb)), Gr.U(1n+cb)), Gr.U(1n+cb)), Gr.U(1n+cb)), Gr.U(r4), erf3) : {StepQ(2n, Gr.U(q4), _, Gr.U(1n+cb)) == Gr.U(q5) : U32}; eq5) : {StepQ(2n, StepQ(8n, StepQ(8n, StepQ(8n, StepQ(0n, 0, Gr.U(a), Gr.U(1n+cb)), StepR(0n, Gr.U(a), Gr.U(1n+cb)), Gr.U(1n+cb)), StepR(8n, StepR(0n, Gr.U(a), Gr.U(1n+cb)), Gr.U(1n+cb)), Gr.U(1n+cb)), StepR(8n, StepR(8n, StepR(0n, Gr.U(a), Gr.U(1n+cb)), Gr.U(1n+cb)), Gr.U(1n+cb)), Gr.U(1n+cb)), StepR(8n, StepR(8n, StepR(8n, StepR(0n, Gr.U(a), Gr.U(1n+cb)), Gr.U(1n+cb)), Gr.U(1n+cb)), Gr.U(1n+cb)), Gr.U(1n+cb)) == Gr.U(q5) : U32}}; +erf4 = {(%Equal.sym(U32, StepR(8n, StepR(8n, StepR(8n, StepR(0n, Gr.U(a), Gr.U(1n+cb)), Gr.U(1n+cb)), Gr.U(1n+cb)), Gr.U(1n+cb)), Gr.U(r4), erf3) : {StepR(2n, _, Gr.U(1n+cb)) == Gr.U(r5) : U32}; er5) : {StepR(2n, StepR(8n, StepR(8n, StepR(8n, StepR(0n, Gr.U(a), Gr.U(1n+cb)), Gr.U(1n+cb)), Gr.U(1n+cb)), Gr.U(1n+cb)), Gr.U(1n+cb)) == Gr.U(r5) : U32}}; %Equal.sym(U32, StepQ(2n, StepQ(8n, StepQ(8n, StepQ(8n, StepQ(0n, 0, Gr.U(a), Gr.U(1n+cb)), StepR(0n, Gr.U(a), Gr.U(1n+cb)), Gr.U(1n+cb)), StepR(8n, StepR(0n, Gr.U(a), Gr.U(1n+cb)), Gr.U(1n+cb)), Gr.U(1n+cb)), StepR(8n, StepR(8n, StepR(0n, Gr.U(a), Gr.U(1n+cb)), Gr.U(1n+cb)), Gr.U(1n+cb)), Gr.U(1n+cb)), StepR(8n, StepR(8n, StepR(8n, StepR(0n, Gr.U(a), Gr.U(1n+cb)), Gr.U(1n+cb)), Gr.U(1n+cb)), Gr.U(1n+cb)), Gr.U(1n+cb)), Gr.U(q5), eqf4) : {U32.or(_, Me.Bit(U32.is_ne(StepR(2n, StepR(8n, StepR(8n, StepR(8n, StepR(0n, Gr.U(a), Gr.U(1n+cb)), Gr.U(1n+cb)), Gr.U(1n+cb)), Gr.U(1n+cb)), Gr.U(1n+cb)), 0))) == Gr.U(Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Q.times2(26n, a), 1n+cb), 0n)), Nat.div(Q.times2(26n, a), 1n+cb))) : U32}; %Equal.sym(U32, StepR(2n, StepR(8n, StepR(8n, StepR(8n, StepR(0n, Gr.U(a), Gr.U(1n+cb)), Gr.U(1n+cb)), Gr.U(1n+cb)), Gr.U(1n+cb)), Gr.U(1n+cb)), Gr.U(r5), erf4) : {U32.or(Gr.U(q5), Me.Bit(U32.is_ne(_, 0))) == Gr.U(Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Q.times2(26n, a), 1n+cb), 0n)), Nat.div(Q.times2(26n, a), 1n+cb))) : U32}; %Equal.sym(Bool, U32.is_eq(Gr.U(r5), 0), Nat.is_eq(r5, 0n), Nu.eq(r5, 0n, Nu.small(24n, r5, {==}, fr5), {==})) : {U32.or(Gr.U(q5), Me.Bit(Bool.not(_))) == Gr.U(Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Q.times2(26n, a), 1n+cb), 0n)), Nat.div(Q.times2(26n, a), 1n+cb))) : U32}; %Equal.sym(Nat, Nat.div(Q.times2(26n, a), 1n+cb), q5, dq) : {U32.or(Gr.U(q5), Me.Bit(Bool.not(Nat.is_eq(r5, 0n)))) == Gr.U(Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Q.times2(26n, a), 1n+cb), 0n)), _)) : U32}; %Equal.sym(Nat, Nat.mod(Q.times2(26n, a), 1n+cb), r5, dr) : {U32.or(Gr.U(q5), Me.Bit(Bool.not(Nat.is_eq(r5, 0n)))) == Gr.U(Dg.Jam(Bool.not(Nat.is_eq(_, 0n)), q5)) : U32}; By.bool(Bool.not(Nat.is_eq(r5, 0n)), b2 => {U32.or(Gr.U(q5), Me.Bit(b2)) == Gr.U(Dg.Jam(b2, q5)) : U32}, (%Equal.sym(Word(32n), N.from(32n, q5), WCon{Q.odd(q5), N.from(31n, Q.half(q5))}, Q.from.half(q5, 31n)) : {U32.or(U32{_}, 1) == Gr.U(Q.bit(True{}, Q.half(q5))) : U32}; %Equal.sym(Word(32n), N.from(32n, Q.bit(True{}, Q.half(q5))), WCon{True{}, N.from(31n, Q.half(q5))}, Q.from.bit(True{}, Q.half(q5), 31n)) : {U32{WCon{Bool.or(Q.odd(q5), True{}), Word.or(31n, N.from(31n, Q.half(q5)), Word.zero(31n))}} == U32{_} : U32}; Equal.cong(Word(32n), U32, w => U32{w}, WCon{Bool.or(Q.odd(q5), True{}), Word.or(31n, N.from(31n, Q.half(q5)), Word.zero(31n))}, WCon{True{}, N.from(31n, Q.half(q5))}, W.con2.eq(31n, Bool.or(Q.odd(q5), True{}), True{}, Word.or(31n, N.from(31n, Q.half(q5)), Word.zero(31n)), N.from(31n, Q.half(q5)), K.or.t(Q.odd(q5)), W.or.zero(31n, N.from(31n, Q.half(q5)))))), H.u32.or.zero(Gr.U(q5)))))))))) : {DivFM(Gr.U(a), Gr.U(b)) == Gr.U(m) : U32}}
  +topm = {(+p = Nat.sub(j, 1n); +ep = K.le.sub(1n, j, L.le([j], [L.F{L.C{25n}, L.V{0n}}], L.C{1n}, L.V{0n}, (lj25, {==}))); %ep : Dg.Top(_, Dg.Jam(Bool.not(Nat.is_eq(r, 0n)), q)); %Equal.sym(Nat, Q.half(Dg.Jam(Bool.not(Nat.is_eq(r, 0n)), q)), Q.half(q), Dg.half.jam(Bool.not(Nat.is_eq(r, 0n)), q)) : Dg.Eq(Q.halved(p, _), 1n); %Equal.sym(Nat, 1n+p, j, ep) : Dg.Eq(Q.halved(_, q), 1n); topq) : Dg.Top(j, Dg.Jam(Bool.not(Nat.is_eq(r, 0n)), q))}
  +gspec = Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Q.times2(49n, gx), gy), 0n)), Nat.div(Q.times2(49n, gx), gy))
  +qspec = U32.add(U32.sub(U32.sub(Vi.Low(ex), Vi.Low(ey)), 49), 65536)
  +diff = Nat.sub(Nat.add(23n, shy), shx)
  +ediff = K.le.sub(shx, Nat.add(23n, shy), L.le([shx, shy], [L.F{L.V{0n}, L.C{23n}}], L.V{0n}, L.P{L.C{23n}, L.V{1n}}, (lshx, {==})))
  +cy = K.pred(gy)
  +ecy = pos.pred(gy, nzy)
  +esc1 = div.scale(shy, Q.times2(49n, gx), cy)
  +e49 = {(%Dg.times2.add(49n, shy, gx) : Dg.Eq(_, Q.times2(diff, Q.times2(26n, a)));
    %Dg.times2.add(26n, diff, a) : Dg.Eq(Q.times2(Nat.add(49n, shy), gx), _);
    %Dg.times2.add(shx, Nat.add(26n, diff), gx) : Dg.Eq(Q.times2(Nat.add(49n, shy), gx), _);
    Equal.cong(Nat, Nat, k => Q.times2(k, gx), Nat.add(49n, shy), Nat.add(shx, Nat.add(26n, diff)), L.eq([shy, shx, diff], [L.F{L.P{L.C{23n}, L.V{0n}}, L.P{L.V{1n}, L.V{2n}}}], L.P{L.C{49n}, L.V{0n}}, L.P{L.V{1n}, L.P{L.C{26n}, L.V{2n}}}, (L.flip(L.P{L.V{1n}, L.V{2n}}, L.P{L.C{23n}, L.V{0n}}, [shy, shx, diff], ediff), {==})))) : Dg.Eq(Q.times2(shy, Q.times2(49n, gx)), Q.times2(diff, Q.times2(26n, a)))}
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
  +topg = {(+p2 = Nat.sub(j, 1n); +ep2 = K.le.sub(1n, j, L.le([j], [L.F{L.C{25n}, L.V{0n}}], L.C{1n}, L.V{0n}, (lj25, {==}))); %ep2 : Dg.Top(Nat.add(_, diff), gspec); %Dg.halved.lose(p2, diff, gspec) : Dg.Eq(_, 1n); %Equal.sym(Nat, 1n+p2, j, ep2) : Dg.Eq(Q.halved(_, Dg.Lose(diff, gspec)), 1n); (%Equal.sym(Nat, Dg.Lose(diff, gspec), m, elose) : Dg.Top(j, _); topm)) : Dg.Top(Nat.add(j, diff), gspec)}
  +lk72 = {L.le([j, diff, shy, shx], [L.F{L.V{0n}, L.C{26n}}, L.F{L.V{2n}, L.C{23n}}, L.F{L.P{L.V{3n}, L.V{1n}}, L.P{L.C{23n}, L.V{2n}}}], L.P{L.V{0n}, L.V{1n}}, L.C{72n}, (lj26, (lshy, (L.eq.le(L.Ev(L.P{L.V{3n}, L.V{1n}}, [j, diff, shy, shx]), L.Ev(L.P{L.C{23n}, L.V{2n}}, [j, diff, shy, shx]), ediff), {==})))) : L.Le(k, 72n)}
  +fg = {(%K.le.sub(1n+k, 73n, lk72) : Ne.Fits(_, gspec); N.fits.more(1n+k, Nat.sub(73n, 1n+k), gspec, Dg.fits.of(k, gspec, topg))) : Ne.Fits(73n, gspec)}
  +edig = {(%elose : Dg.Eq(Mt.Digits(k, gspec), Mt.Digits(j, _)); (+r6 = Nat.sub(j, 25n); +ej = K.le.sub(25n, j, lj25); +lhs = {(%Equal.sym(Nat, Nat.add(j, diff), Nat.add(25n, Nat.add(diff, r6)), L.eq([j, diff, r6], [L.F{L.V{0n}, L.P{L.C{25n}, L.V{2n}}}], L.P{L.V{0n}, L.V{1n}}, L.P{L.C{25n}, L.P{L.V{1n}, L.V{2n}}}, (L.flip(L.P{L.C{25n}, L.V{2n}}, L.V{0n}, [j, diff, r6], ej), {==}))) : Dg.Eq(Dg.Lose(_, Q.times2(25n, gspec)), Dg.Lose(Nat.add(diff, r6), gspec)); Dg.lose.scale(Nat.add(diff, r6), 25n, gspec)) : Dg.Eq(Mt.Digits(Nat.add(j, diff), gspec), Dg.Lose(Nat.add(diff, r6), gspec))}; +rhs = {(%ej : Dg.Eq(Dg.Lose(_, Q.times2(25n, Dg.Lose(diff, gspec))), Dg.Lose(Nat.add(diff, r6), gspec)); Equal.trans(Nat, Dg.Lose(Nat.add(25n, r6), Q.times2(25n, Dg.Lose(diff, gspec))), Dg.Lose(r6, Dg.Lose(diff, gspec)), Dg.Lose(Nat.add(diff, r6), gspec), Dg.lose.scale(r6, 25n, Dg.Lose(diff, gspec)), Equal.sym(Nat, Dg.Lose(Nat.add(diff, r6), gspec), Dg.Lose(r6, Dg.Lose(diff, gspec)), Dg.lose.add(diff, r6, gspec)))) : Dg.Eq(Mt.Digits(j, Dg.Lose(diff, gspec)), Dg.Lose(Nat.add(diff, r6), gspec))}; Equal.trans(Nat, Mt.Digits(Nat.add(j, diff), gspec), Dg.Lose(Nat.add(diff, r6), gspec), Mt.Digits(j, Dg.Lose(diff, gspec)), lhs, Equal.sym(Nat, Mt.Digits(j, Dg.Lose(diff, gspec)), Dg.Lose(Nat.add(diff, r6), gspec), rhs)))) : Dg.Eq(Mt.Digits(k, gspec), Mt.Digits(j, m))}
  +fe = DivFE(U32.sub(Gr.U(1n+ex), Gr.U(shx)), U32.sub(Gr.U(1n+ey), Gr.U(shy)))
  +rem = Nat.sub(276n, Nat.add(ey, shx))
  +erem = K.le.sub(Nat.add(ey, shx), 276n, L.le([ey, shx], [L.F{L.V{0n}, L.C{253n}}, L.F{L.V{1n}, L.C{23n}}], L.P{L.V{0n}, L.V{1n}}, L.C{276n}, (my, (lshx, {==}))))
  +off = Nat.add(Nat.add(ex, shy), Nat.add(j, rem))
  +xexp = Nat.add(c0, off)
  +fxexp = Su.fits.sum(c0, off, 30n, (%Equal.sym(Nat, c0, U32.to_nat(65234), hc0) : Ne.Fits(30n, _); Dg.fits.halved(30n, 0n, U32.to_nat(65234), (%Rd.zero.of(Q.halved(30n, U32.to_nat(65234)), N.fits.le(32n, Q.halved(30n, U32.to_nat(65234)), U32.to_nat(65234), Ro.halved.le(30n, U32.to_nat(65234)), Nu.to.fits(65234)), (%Nu.right(30n, U32.to_nat(65234), Nu.to.fits(65234)) : {0 == _ : U32}; %Nu.of(65234) : {0 == O.Right(_, 30n) : U32}; {==})) : Ne.Fits(0n, _); {==}))), N.fits.le(30n, off, 578n, L.le([ex, shy, j, rem, ey, shx], [L.F{L.V{0n}, L.C{253n}}, L.F{L.V{1n}, L.C{23n}}, L.F{L.V{2n}, L.C{26n}}, L.F{L.P{L.P{L.V{4n}, L.V{5n}}, L.V{3n}}, L.C{276n}}], L.P{L.P{L.V{0n}, L.V{1n}}, L.P{L.V{2n}, L.V{3n}}}, L.C{578n}, (mx, (lshy, (lj26, (L.eq.le(L.Ev(L.P{L.P{L.V{4n}, L.V{5n}}, L.V{3n}}, [ex, shy, j, rem, ey, shx]), L.Ev(L.C{276n}, [ex, shy, j, rem, ey, shx]), erem), {==}))))), {==}))
  +ec0 = {(%Equal.sym(Nat, c0, U32.to_nat(65234), hc0) : {65234 == Gr.U(_) : U32}; Nu.of(65234)) : {65234 == Gr.U(c0) : U32}}
  +ec0sum = {(%Equal.sym(U32, 65234, Gr.U(c0), ec0) : {U32.add(_, Gr.U(off)) == Gr.U(xexp) : U32};
    Equal.sym(U32, Gr.U(xexp), U32.add(Gr.U(c0), Gr.U(off)), Gr.nat(c0, off))) : {U32.add(65234, Gr.U(off)) == Gr.U(xexp) : U32}}
  +eu276 = {(%erem : {U32.add(65234, Gr.U(off)) == U32.add(U32.sub(U32.add(65234, Gr.U(_)), U32.add(Gr.U(ey), Gr.U(shx))), U32.add(U32.add(Gr.U(ex), Gr.U(shy)), Gr.U(j))) : U32};
    Gr.eq([ex, shy, j, rem, ey, shx], [], Gr.G.a{Gr.G.k{65234}, Gr.G.n{L.P{L.P{L.V{0n}, L.V{1n}}, L.P{L.V{2n}, L.V{3n}}}}}, Gr.G.a{Gr.G.s{Gr.G.a{Gr.G.k{65234}, Gr.G.n{L.P{L.P{L.V{4n}, L.V{5n}}, L.V{3n}}}}, Gr.G.a{Gr.G.n{L.V{4n}}, Gr.G.n{L.V{5n}}}}, Gr.G.a{Gr.G.a{Gr.G.n{L.V{0n}}, Gr.G.n{L.V{1n}}}, Gr.G.n{L.V{2n}}}}, {==})) :
    {U32.add(65234, Gr.U(off)) == U32.add(U32.sub(U32.add(65234, 276), U32.add(Gr.U(ey), Gr.U(shx))), U32.add(U32.add(Gr.U(ex), Gr.U(shy)), Gr.U(j))) : U32}}
  +eq_fe = {Equal.trans(U32, U32.add(U32.add(fe, 65378), Gr.U(j)), U32.add(65234, Gr.U(off)), Gr.U(xexp),
    Equal.trans(U32, U32.add(U32.add(fe, 65378), Gr.U(j)), U32.add(U32.sub(U32.add(65234, 276), U32.add(Gr.U(ey), Gr.U(shx))), U32.add(U32.add(Gr.U(ex), Gr.U(shy)), Gr.U(j))), U32.add(65234, Gr.U(off)),
      Gr.eq([ex, shx, ey, shy, j], [], Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.s{Gr.G.s{Gr.G.n{L.P{L.C{1n}, L.V{0n}}}, Gr.G.n{L.V{1n}}}, Gr.G.s{Gr.G.n{L.P{L.C{1n}, L.V{2n}}}, Gr.G.n{L.V{3n}}}}, Gr.G.k{132}}, Gr.G.k{65378}}, Gr.G.n{L.V{4n}}}, Gr.G.a{Gr.G.s{Gr.G.a{Gr.G.k{65234}, Gr.G.k{276}}, Gr.G.a{Gr.G.n{L.V{2n}}, Gr.G.n{L.V{1n}}}}, Gr.G.a{Gr.G.a{Gr.G.n{L.V{0n}}, Gr.G.n{L.V{3n}}}, Gr.G.n{L.V{4n}}}}, {==}),
      Equal.sym(U32, U32.add(65234, Gr.U(off)), U32.add(U32.sub(U32.add(65234, 276), U32.add(Gr.U(ey), Gr.U(shx))), U32.add(U32.add(Gr.U(ex), Gr.U(shy)), Gr.U(j))), eu276)),
    ec0sum) : {U32.add(U32.add(fe, 65378), Gr.U(j)) == Gr.U(xexp) : U32}}
  +eq_q = {Equal.trans(U32, U32.add(qspec, Gr.U(k)), U32.add(U32.add(fe, 65378), Gr.U(j)), Gr.U(xexp),
    Equal.trans(U32, U32.add(qspec, Gr.U(k)),
      U32.add(U32.sub(U32.add(U32.sub(U32.sub(Vi.Low(ex), Vi.Low(ey)), 49), 65536), Gr.U(shx)), U32.add(Gr.U(j), Gr.U(Nat.add(shx, diff)))),
      U32.add(U32.add(fe, 65378), Gr.U(j)),
      Gr.eq([ex, ey, j, diff, shx], [], Gr.G.a{Gr.G.a{Gr.G.s{Gr.G.s{Gr.G.a{Gr.G.n{L.V{0n}}, Gr.G.k{65387}}, Gr.G.a{Gr.G.n{L.V{1n}}, Gr.G.k{65387}}}, Gr.G.k{49}}, Gr.G.k{65536}}, Gr.G.n{L.P{L.V{2n}, L.V{3n}}}}, Gr.G.a{Gr.G.s{Gr.G.a{Gr.G.s{Gr.G.s{Gr.G.a{Gr.G.n{L.V{0n}}, Gr.G.k{65387}}, Gr.G.a{Gr.G.n{L.V{1n}}, Gr.G.k{65387}}}, Gr.G.k{49}}, Gr.G.k{65536}}, Gr.G.n{L.V{4n}}}, Gr.G.a{Gr.G.n{L.V{2n}}, Gr.G.n{L.P{L.V{4n}, L.V{3n}}}}}, {==}),
      (%Equal.sym(Nat, Nat.add(shx, diff), Nat.add(23n, shy), ediff) :
        {U32.add(U32.sub(U32.add(U32.sub(U32.sub(Vi.Low(ex), Vi.Low(ey)), 49), 65536), Gr.U(shx)), U32.add(Gr.U(j), Gr.U(_))) == U32.add(U32.add(fe, 65378), Gr.U(j)) : U32};
       Gr.eq([ex, ey, shx, j, shy], [], Gr.G.a{Gr.G.s{Gr.G.a{Gr.G.s{Gr.G.s{Gr.G.a{Gr.G.n{L.V{0n}}, Gr.G.k{65387}}, Gr.G.a{Gr.G.n{L.V{1n}}, Gr.G.k{65387}}}, Gr.G.k{49}}, Gr.G.k{65536}}, Gr.G.n{L.V{2n}}}, Gr.G.a{Gr.G.n{L.V{3n}}, Gr.G.n{L.P{L.C{23n}, L.V{4n}}}}}, Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.s{Gr.G.s{Gr.G.n{L.P{L.C{1n}, L.V{0n}}}, Gr.G.n{L.V{2n}}}, Gr.G.s{Gr.G.n{L.P{L.C{1n}, L.V{1n}}}, Gr.G.n{L.V{4n}}}}, Gr.G.k{132}}, Gr.G.k{65378}}, Gr.G.n{L.V{3n}}}, {==}))),
    eq_fe) : {U32.add(qspec, Gr.U(k)) == Gr.U(xexp) : U32}}
  %Equal.sym(Fl.Float.Real<73n>, Fl.Float.Real.div(23n, 24n, s, Fl.Float.Real{sx, N.from(24n, gx), Vi.Low(ex)}, Fl.Float.Real{sy, N.from(24n, gy), Vi.Low(ey)}),
    Fl.Float.Real{s, N.from(73n, gspec), qspec}, real.div.eq2(s, sx, sy, gx, gy, Vi.Low(ex), Vi.Low(ey), fx, fy, nzy)) :
    {Ro.Round(Ro.Sign(s), fe, DivFM(Gr.U(a), Gr.U(b))) == Mt.Out(73n, Fl.Float.Class.num{_}) : U32}
  %Equal.sym(U32, DivFM(Gr.U(a), Gr.U(b)), Gr.U(m), efm) : {Ro.Round(Ro.Sign(s), fe, _) == Mt.Out(73n, Mt.Num(72n, s, gspec, qspec)) : U32}
  Mt.meet(72n, s, gspec, qspec, k, xexp, m, fe, j, topg, fg, lk72, fxexp, eq_q, topm, L.le([j], [L.F{L.V{0n}, L.C{26n}}], L.V{0n}, L.C{31n}, (lj26, {==})), eq_fe, edig)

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

def num.sig(+x: U32, +s: Bool, +e: Nat, +g: Nat, +sz: {x == Vi.X(s, Cl.Size(e, g)) : U32}) -> {Vi.Sig(x) == Ro.Sign(s) : U32}:
  %Equal.sym(U32, x, Vi.X(s, Cl.Size(e, g)), sz) : {Vi.Sig(_) == Ro.Sign(s) : U32}
  Vi.sign(s, Cl.Size(e, g))

def Div.at(+fs: U32, +ax: U32, +ay: U32, +rn: U32) -> U32:
  Bool.pick(U32, U32.is_ne(Ti.Is.nan(ax, ay), 0), 2143289344,
    Bool.pick(U32, U32.is_ne(Ti.Is.inf(ax, ay), 0), Ro.Round(fs, 1000, 1),
      Bool.pick(U32, U32.is_ne(Ti.Both.nz(ax, ay), 0), rn, fs)))

def pure.num.inf(+x: U32, +sx: Bool, +ex: Nat, +gx: Nat, +hx: Vi.Number<x, sx, ex, gx>, +sy: Bool) ->
  {Div(x, U32{Fi.Inf(sy)}) == U32{F32.Float32.div(Me.Word.of(x), Me.Word.of(U32{Fi.Inf(sy)}))} : U32}:
  match hx:
    case Vi.Number{+szx, +clx, _, _, +allx, +somex, _, _, _, +lessx}:
      +hs = sign.eq(x, U32{Fi.Inf(sy)}, sx, sy, num.sig(x, sx, ex, gx, szx), sig.inf(sy))
      +xnz = num.abs.nz2(x, sx, ex, gx, szx, allx, somex)
      +xninf = u32.cmp.ne.lt(Vi.Abs(x), 2139095040, lessx)
      +xnlt = u32.lt.flip(Vi.Abs(x), 2139095040, Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), U32.cmp(Vi.Abs(x), 2139095040), LT{}, lessx))
      +esw : {Swap(Vi.Abs(U32{Fi.Inf(sy)})) == 0 : U32} =
        Equal.cong(U32, U32, a => Swap(a), Vi.Abs(U32{Fi.Inf(sy)}), 2139095040, abs.inf(sy))
      +fs = Ti.Sign.xor(x, U32{Fi.Inf(sy)})
      +ax = Vi.Abs(x)
      +rn = Ro.Round(fs, DivFE(Ti.AllE(ax), Ti.AllE(Swap(Vi.Abs(U32{Fi.Inf(sy)})))), DivFM(Ti.AllV(ax), Ti.AllV(Swap(Vi.Abs(U32{Fi.Inf(sy)})))))
      +ediv : {Div(x, U32{Fi.Inf(sy)}) == fs : U32} =
        (%Equal.sym(U32, Swap(Vi.Abs(U32{Fi.Inf(sy)})), 0, esw) : {Div.at(fs, ax, _, rn) == fs : U32};
         (%Equal.sym(Bool, U32.is_lt(2139095040, ax), False{}, xnlt) : {Bool.pick(U32, U32.is_ne(U32.or(Me.Bit(_), U32.or(0, U32.or(U32.and(Me.Bit(U32.is_eq(ax, 2139095040)), 1), U32.and(Me.Bit(U32.is_eq(ax, 0)), 0)))), 0), 2143289344, Bool.pick(U32, U32.is_ne(U32.or(Me.Bit(U32.is_eq(ax, 2139095040)), 0), 0), Ro.Round(fs, 1000, 1), Bool.pick(U32, U32.is_ne(U32.and(Me.Bit(U32.is_ne(ax, 0)), 0), 0), rn, fs))) == fs : U32}; %Equal.sym(Bool, U32.is_eq(ax, 2139095040), False{}, xninf) : {Bool.pick(U32, U32.is_ne(U32.or(0, U32.or(0, U32.or(U32.and(Me.Bit(_), 1), U32.and(Me.Bit(U32.is_eq(ax, 0)), 0)))), 0), 2143289344, Bool.pick(U32, U32.is_ne(U32.or(Me.Bit(_), 0), 0), Ro.Round(fs, 1000, 1), Bool.pick(U32, U32.is_ne(U32.and(Me.Bit(U32.is_ne(ax, 0)), 0), 0), rn, fs))) == fs : U32}; %Equal.sym(Bool, U32.is_eq(ax, 0), False{}, xnz) : {Bool.pick(U32, U32.is_ne(U32.or(0, U32.or(0, U32.or(0, U32.and(Me.Bit(_), 0)))), 0), 2143289344, Bool.pick(U32, False{}, Ro.Round(fs, 1000, 1), Bool.pick(U32, U32.is_ne(U32.and(Me.Bit(Bool.not(_)), 0), 0), rn, fs))) == fs : U32}; {==}))
      %Equal.sym(U32, Div(x, U32{Fi.Inf(sy)}), fs, ediv) :
        {_ == Mt.Out(73n, Fl.Float.div.class(23n, 24n, Cl.Class(Me.Word.of(x)), Cl.Class(Me.Word.of(U32{Fi.Inf(sy)})))) : U32}
      %Equal.sym(Fl.Float.Class<24n>, Cl.Class(Me.Word.of(x)), Mt.Num(23n, sx, gx, Vi.Low(ex)), clx) :
        {fs == Mt.Out(73n, Fl.Float.div.class(23n, 24n, _, Cl.Class(Me.Word.of(U32{Fi.Inf(sy)})))) : U32}
      %Equal.sym(Fl.Float.Class<24n>, Cl.Class(Me.Word.of(U32{Fi.Inf(sy)})), Fl.Float.Class.inf{sy}, inf.class(sy)) :
        {fs == Mt.Out(73n, Fl.Float.div.class(23n, 24n, Mt.Num(23n, sx, gx, Vi.Low(ex)), _)) : U32}
      Equal.trans(U32, fs, Ro.Sign(Bool.xor(sx, sy)), Mt.Out(73n, Fl.Float.Class.zero{Bool.xor(sx, sy)}),
        hs, Equal.sym(U32, Mt.Out(73n, Fl.Float.Class.zero{Bool.xor(sx, sy)}), Ro.Sign(Bool.xor(sx, sy)), Mt.out.zero(73n, Bool.xor(sx, sy))))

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
        {Bool.pick(U32, U32.is_ne(Ti.Is.nan(Vi.Abs(x), _), 0), 2143289344, Bool.pick(U32, U32.is_ne(Ti.Is.inf(Vi.Abs(x), _), 0), Ro.Round(Ti.Sign.xor(x, y), 1000, 1), Bool.pick(U32, U32.is_ne(Ti.Both.nz(Vi.Abs(x), _), 0), Ro.Round(Ti.Sign.xor(x, y), DivFE(Ti.AllE(Vi.Abs(x)), Ti.AllE(_)), DivFM(Ti.AllV(Vi.Abs(x)), Ti.AllV(_))), Ti.Sign.xor(x, y)))) == Mt.Out(73n, Fl.Float.div.class(23n, 24n, Cl.Class(Me.Word.of(x)), Cl.Class(Me.Word.of(y)))) : U32}
      %Equal.sym(Bool, U32.is_lt(2139095040, Vi.Abs(x)), False{}, xnlt) :
        {Bool.pick(U32, U32.is_ne(U32.or(Me.Bit(_), U32.or(Me.Bit(U32.is_lt(2139095040, Vi.Abs(y))), U32.or(U32.and(Me.Bit(U32.is_eq(Vi.Abs(x), 2139095040)), Me.Bit(U32.is_eq(Vi.Abs(y), 0))), U32.and(Me.Bit(U32.is_eq(Vi.Abs(x), 0)), Me.Bit(U32.is_eq(Vi.Abs(y), 2139095040)))))), 0), 2143289344, Bool.pick(U32, U32.is_ne(Ti.Is.inf(Vi.Abs(x), Vi.Abs(y)), 0), Ro.Round(Ti.Sign.xor(x, y), 1000, 1), Bool.pick(U32, U32.is_ne(Ti.Both.nz(Vi.Abs(x), Vi.Abs(y)), 0), Ro.Round(Ti.Sign.xor(x, y), DivFE(Ti.AllE(Vi.Abs(x)), Ti.AllE(Vi.Abs(y))), DivFM(Ti.AllV(Vi.Abs(x)), Ti.AllV(Vi.Abs(y)))), Ti.Sign.xor(x, y)))) == Mt.Out(73n, Fl.Float.div.class(23n, 24n, Cl.Class(Me.Word.of(x)), Cl.Class(Me.Word.of(y)))) : U32}
      %Equal.sym(Bool, U32.is_lt(2139095040, Vi.Abs(y)), False{}, ynlt) :
        {Bool.pick(U32, U32.is_ne(U32.or(0, U32.or(Me.Bit(_), U32.or(U32.and(Me.Bit(U32.is_eq(Vi.Abs(x), 2139095040)), Me.Bit(U32.is_eq(Vi.Abs(y), 0))), U32.and(Me.Bit(U32.is_eq(Vi.Abs(x), 0)), Me.Bit(U32.is_eq(Vi.Abs(y), 2139095040)))))), 0), 2143289344, Bool.pick(U32, U32.is_ne(Ti.Is.inf(Vi.Abs(x), Vi.Abs(y)), 0), Ro.Round(Ti.Sign.xor(x, y), 1000, 1), Bool.pick(U32, U32.is_ne(Ti.Both.nz(Vi.Abs(x), Vi.Abs(y)), 0), Ro.Round(Ti.Sign.xor(x, y), DivFE(Ti.AllE(Vi.Abs(x)), Ti.AllE(Vi.Abs(y))), DivFM(Ti.AllV(Vi.Abs(x)), Ti.AllV(Vi.Abs(y)))), Ti.Sign.xor(x, y)))) == Mt.Out(73n, Fl.Float.div.class(23n, 24n, Cl.Class(Me.Word.of(x)), Cl.Class(Me.Word.of(y)))) : U32}
      %Equal.sym(Bool, U32.is_eq(Vi.Abs(x), 2139095040), False{}, xninf) :
        {Bool.pick(U32, U32.is_ne(U32.or(0, U32.or(0, U32.or(U32.and(Me.Bit(_), Me.Bit(U32.is_eq(Vi.Abs(y), 0))), U32.and(Me.Bit(U32.is_eq(Vi.Abs(x), 0)), Me.Bit(U32.is_eq(Vi.Abs(y), 2139095040)))))), 0), 2143289344, Bool.pick(U32, U32.is_ne(U32.or(Me.Bit(_), Me.Bit(U32.is_eq(Vi.Abs(y), 2139095040))), 0), Ro.Round(Ti.Sign.xor(x, y), 1000, 1), Bool.pick(U32, U32.is_ne(Ti.Both.nz(Vi.Abs(x), Vi.Abs(y)), 0), Ro.Round(Ti.Sign.xor(x, y), DivFE(Ti.AllE(Vi.Abs(x)), Ti.AllE(Vi.Abs(y))), DivFM(Ti.AllV(Vi.Abs(x)), Ti.AllV(Vi.Abs(y)))), Ti.Sign.xor(x, y)))) == Mt.Out(73n, Fl.Float.div.class(23n, 24n, Cl.Class(Me.Word.of(x)), Cl.Class(Me.Word.of(y)))) : U32}
      %Equal.sym(Bool, U32.is_eq(Vi.Abs(y), 2139095040), False{}, yninf) :
        {Bool.pick(U32, U32.is_ne(U32.or(0, U32.or(0, U32.or(U32.and(0, Me.Bit(U32.is_eq(Vi.Abs(y), 0))), U32.and(Me.Bit(U32.is_eq(Vi.Abs(x), 0)), Me.Bit(_))))), 0), 2143289344, Bool.pick(U32, U32.is_ne(U32.or(0, Me.Bit(_)), 0), Ro.Round(Ti.Sign.xor(x, y), 1000, 1), Bool.pick(U32, U32.is_ne(Ti.Both.nz(Vi.Abs(x), Vi.Abs(y)), 0), Ro.Round(Ti.Sign.xor(x, y), DivFE(Ti.AllE(Vi.Abs(x)), Ti.AllE(Vi.Abs(y))), DivFM(Ti.AllV(Vi.Abs(x)), Ti.AllV(Vi.Abs(y)))), Ti.Sign.xor(x, y)))) == Mt.Out(73n, Fl.Float.div.class(23n, 24n, Cl.Class(Me.Word.of(x)), Cl.Class(Me.Word.of(y)))) : U32}
      %Equal.sym(Bool, U32.is_eq(Vi.Abs(x), 0), False{}, xnz) :
        {Bool.pick(U32, U32.is_ne(U32.or(0, U32.or(0, U32.or(U32.and(0, Me.Bit(U32.is_eq(Vi.Abs(y), 0))), U32.and(Me.Bit(_), 0)))), 0), 2143289344, Bool.pick(U32, False{}, Ro.Round(Ti.Sign.xor(x, y), 1000, 1), Bool.pick(U32, U32.is_ne(U32.and(Me.Bit(Bool.not(_)), Me.Bit(U32.is_ne(Vi.Abs(y), 0))), 0), Ro.Round(Ti.Sign.xor(x, y), DivFE(Ti.AllE(Vi.Abs(x)), Ti.AllE(Vi.Abs(y))), DivFM(Ti.AllV(Vi.Abs(x)), Ti.AllV(Vi.Abs(y)))), Ti.Sign.xor(x, y)))) == Mt.Out(73n, Fl.Float.div.class(23n, 24n, Cl.Class(Me.Word.of(x)), Cl.Class(Me.Word.of(y)))) : U32}
      %Equal.sym(Bool, U32.is_eq(Vi.Abs(y), 0), False{}, ynz) :
        {Bool.pick(U32, U32.is_ne(U32.or(0, U32.or(0, U32.or(U32.and(0, Me.Bit(_)), 0))), 0), 2143289344, Bool.pick(U32, False{}, Ro.Round(Ti.Sign.xor(x, y), 1000, 1), Bool.pick(U32, U32.is_ne(U32.and(1, Me.Bit(Bool.not(_))), 0), Ro.Round(Ti.Sign.xor(x, y), DivFE(Ti.AllE(Vi.Abs(x)), Ti.AllE(Vi.Abs(y))), DivFM(Ti.AllV(Vi.Abs(x)), Ti.AllV(Vi.Abs(y)))), Ti.Sign.xor(x, y)))) == Mt.Out(73n, Fl.Float.div.class(23n, 24n, Cl.Class(Me.Word.of(x)), Cl.Class(Me.Word.of(y)))) : U32}
      %Equal.sym(Fl.Float.Class<24n>, Cl.Class(Me.Word.of(x)), Mt.Num(23n, sx, gx, Vi.Low(ex)), clx) :
        {Ro.Round(Ti.Sign.xor(x, y), DivFE(Ti.AllE(Vi.Abs(x)), Ti.AllE(Vi.Abs(y))), DivFM(Ti.AllV(Vi.Abs(x)), Ti.AllV(Vi.Abs(y)))) == Mt.Out(73n, Fl.Float.div.class(23n, 24n, _, Cl.Class(Me.Word.of(y)))) : U32}
      %Equal.sym(Fl.Float.Class<24n>, Cl.Class(Me.Word.of(y)), Mt.Num(23n, sy, gy, Vi.Low(ey)), cly) :
        {Ro.Round(Ti.Sign.xor(x, y), DivFE(Ti.AllE(Vi.Abs(x)), Ti.AllE(Vi.Abs(y))), DivFM(Ti.AllV(Vi.Abs(x)), Ti.AllV(Vi.Abs(y)))) == Mt.Out(73n, Fl.Float.div.class(23n, 24n, Mt.Num(23n, sx, gx, Vi.Low(ex)), _)) : U32}
      %Equal.sym(U32, Ti.Sign.xor(x, y), Ro.Sign(Bool.xor(sx, sy)), hs) :
        {Ro.Round(_, DivFE(Ti.AllE(Vi.Abs(x)), Ti.AllE(Vi.Abs(y))), DivFM(Ti.AllV(Vi.Abs(x)), Ti.AllV(Vi.Abs(y)))) == Mt.Out(73n, Fl.Float.Class.num{Fl.Float.Real.div(23n, 24n, Bool.xor(sx, sy), Fl.Float.Real{sx, N.from(24n, gx), Vi.Low(ex)}, Fl.Float.Real{sy, N.from(24n, gy), Vi.Low(ey)})}) : U32}
      {\{Tuple: +shx => \{Tuple: +lshx => \{Tuple: +ta => \{Tuple: +evx => eex => \{Tuple: +shy => \{Tuple: +lshy => \{Tuple: +tb => \{Tuple: +evy => eey => (%Equal.sym(U32, Ti.AllV(Vi.Abs(x)), Gr.U(Q.times2(shx, gx)), evx) : {Ro.Round(Ro.Sign(Bool.xor(sx, sy)), DivFE(Ti.AllE(Vi.Abs(x)), Ti.AllE(Vi.Abs(y))), DivFM(_, Ti.AllV(Vi.Abs(y)))) == Mt.Out(73n, Fl.Float.Class.num{Fl.Float.Real.div(23n, 24n, Bool.xor(sx, sy), Fl.Float.Real{sx, N.from(24n, gx), Vi.Low(ex)}, Fl.Float.Real{sy, N.from(24n, gy), Vi.Low(ey)})}) : U32}; %Equal.sym(U32, Ti.AllV(Vi.Abs(y)), Gr.U(Q.times2(shy, gy)), evy) : {Ro.Round(Ro.Sign(Bool.xor(sx, sy)), DivFE(Ti.AllE(Vi.Abs(x)), Ti.AllE(Vi.Abs(y))), DivFM(Gr.U(Q.times2(shx, gx)), _)) == Mt.Out(73n, Fl.Float.Class.num{Fl.Float.Real.div(23n, 24n, Bool.xor(sx, sy), Fl.Float.Real{sx, N.from(24n, gx), Vi.Low(ex)}, Fl.Float.Real{sy, N.from(24n, gy), Vi.Low(ey)})}) : U32}; %Equal.sym(U32, Ti.AllE(Vi.Abs(x)), U32.sub(Gr.U(1n+ex), Gr.U(shx)), eex) : {Ro.Round(Ro.Sign(Bool.xor(sx, sy)), DivFE(_, Ti.AllE(Vi.Abs(y))), DivFM(Gr.U(Q.times2(shx, gx)), Gr.U(Q.times2(shy, gy)))) == Mt.Out(73n, Fl.Float.Class.num{Fl.Float.Real.div(23n, 24n, Bool.xor(sx, sy), Fl.Float.Real{sx, N.from(24n, gx), Vi.Low(ex)}, Fl.Float.Real{sy, N.from(24n, gy), Vi.Low(ey)})}) : U32}; %Equal.sym(U32, Ti.AllE(Vi.Abs(y)), U32.sub(Gr.U(1n+ey), Gr.U(shy)), eey) : {Ro.Round(Ro.Sign(Bool.xor(sx, sy)), DivFE(U32.sub(Gr.U(1n+ex), Gr.U(shx)), _), DivFM(Gr.U(Q.times2(shx, gx)), Gr.U(Q.times2(shy, gy)))) == Mt.Out(73n, Fl.Float.Class.num{Fl.Float.Real.div(23n, 24n, Bool.xor(sx, sy), Fl.Float.Real{sx, N.from(24n, gx), Vi.Low(ex)}, Fl.Float.Real{sy, N.from(24n, gy), Vi.Low(ey)})}) : U32}; (+a = Q.times2(shx, gx); +b = Q.times2(shy, gy); +cb = K.pred(b); +eb = pos.pred(b, Vi.some.of(b, tb)); +tb1 = {(%Equal.sym(Nat, 1n+cb, b, eb) : Dg.Top(23n, _); tb) : Dg.Top(23n, 1n+cb)}; pure.num.at(sx, ex, gx, shx, sy, ey, gy, shy, U32.to_nat(65234), {==}, fgx, mex, lshx, ta, fgy, mey, lshy, tb, somey, (+q = Nat.div(Q.times2(26n, a), 1n+cb); +r = Nat.mod(Q.times2(26n, a), 1n+cb); +ea = K.p2.fst(Dg.Eq(Q.times2(26n, a), Nat.add(Nat.mul(q, 1n+cb), r)), L.Le(r, cb), Dv.divmod.is(Q.times2(26n, a), cb)); +hge = top.ge(23n, 1n+cb, 1n, {==}, tb1); +hlt = fits.lt.pow(24n, a, 1n, {==}, Dg.fits.of(23n, a, ta)); +hu1 = {(%Equal.trans(Nat, Nat.mul(q, Q.times2(23n, 1n)), Q.times2(23n, Nat.mul(q, 1n)), Q.times2(23n, q), mul.times2.r(23n, q, 1n), Equal.cong(Nat, Nat, x2 => Q.times2(23n, x2), Nat.mul(q, 1n), q, mul.one.r(q, 1n, {==}))) : L.Le(_, Nat.mul(q, 1n+cb)); mul.le.l(q, Q.times2(23n, 1n), 1n+cb, hge)) : L.Le(Q.times2(23n, q), Nat.mul(q, 1n+cb))}; +hu2 = {L.le([Q.times2(23n, q), Q.times2(26n, a), Nat.mul(q, 1n+cb), r], [L.F{L.V{0n}, L.V{2n}}, L.F{L.P{L.V{2n}, L.V{3n}}, L.V{1n}}], L.V{0n}, L.V{1n}, (hu1, (L.eq.le(L.Ev(L.P{L.V{2n}, L.V{3n}}, [Q.times2(23n, q), Q.times2(26n, a), Nat.mul(q, 1n+cb), r]), L.Ev(L.V{1n}, [Q.times2(23n, q), Q.times2(26n, a), Nat.mul(q, 1n+cb), r]), L.flip(L.V{1n}, L.P{L.V{2n}, L.V{3n}}, [Q.times2(23n, q), Q.times2(26n, a), Nat.mul(q, 1n+cb), r], ea)), {==}))) : L.Le(Q.times2(23n, q), Q.times2(26n, a))}; +hu3 = {(%Equal.sym(Nat, Q.times2(50n, 1n), Q.times2(26n, Q.times2(24n, 1n)), Dg.times2.add(24n, 26n, 1n)) : L.Le(1n+Q.times2(26n, a), _); times2.lt(26n, a, Q.times2(24n, 1n), hlt)) : L.Le(1n+Q.times2(26n, a), Q.times2(50n, 1n))}; +hu4 = {(%Dg.times2.add(27n, 23n, 1n) : L.Le(1n+Q.times2(23n, q), _); L.le([Q.times2(23n, q), Q.times2(50n, 1n), Q.times2(26n, a)], [L.F{L.V{0n}, L.V{2n}}, L.F{L.P{L.C{1n}, L.V{2n}}, L.V{1n}}], L.P{L.C{1n}, L.V{0n}}, L.V{1n}, (hu2, (hu3, {==})))) : L.Le(1n+Q.times2(23n, q), Q.times2(23n, Q.times2(27n, 1n)))}; +hu5 = times2.lt.cancel(23n, q, Q.times2(27n, 1n), hu4); +hu6 = {(%Dg.times2.add(2n, 25n, 1n) : L.Le(1n+q, _); hu5) : L.Le(1n+q, Q.times2(25n, Q.times2(2n, 1n)))}; +hi = {(%Equal.sym(Nat, 1n, 1n, {==}) : L.Le(1n+Q.halved(25n, q), Q.times2(2n, _)); halved.lt(25n, q, Q.times2(2n, 1n), hu6)) : L.Le(1n+Q.halved(25n, q), 4n)}; div.q.top.of(Q.halved(25n, q), q, {==}, (+q2 = Nat.div(Q.times2(26n, a), 1n+cb); +r2 = Nat.mod(Q.times2(26n, a), 1n+cb); +dis = Dv.divmod.is(Q.times2(26n, a), cb); +ea2 = K.p2.fst(Dg.Eq(Q.times2(26n, a), Nat.add(Nat.mul(q2, 1n+cb), r2)), L.Le(r2, cb), dis); +hr = K.p2.snd(Dg.Eq(Q.times2(26n, a), Nat.add(Nat.mul(q2, 1n+cb), r2)), L.Le(r2, cb), dis); +hge2 = top.ge(23n, a, 1n, {==}, ta); +hlt2 = fits.lt.pow(24n, 1n+cb, 1n, {==}, Dg.fits.of(23n, 1n+cb, tb1)); +hl1 = {(%Equal.sym(Nat, Q.times2(49n, 1n), Q.times2(26n, Q.times2(23n, 1n)), Dg.times2.add(23n, 26n, 1n)) : L.Le(_, Q.times2(26n, a)); times2.le(26n, Q.times2(23n, 1n), a, hge2)) : L.Le(Q.times2(49n, 1n), Q.times2(26n, a))}; div.q.lo.of(a, cb, 1n, {==}, q2, r2, 1n+q2, {==}, ea2, hr, hl1, hlt2)), hi))))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @nx2: Sigma<&2, &2, Nat, sh => K.P2(L.Le(sh, 23n), K.P2(Dg.Top(23n, Q.times2(sh, gx)), K.P2({Ti.AllV(Vi.Abs(x)) == Gr.U(Q.times2(sh, gx)) : U32}, {Ti.AllE(Vi.Abs(x)) == U32.sub(Gr.U(1n+ex), Gr.U(sh)) : U32})))> -> @ny2: Sigma<&2, &2, Nat, sh => K.P2(L.Le(sh, 23n), K.P2(Dg.Top(23n, Q.times2(sh, gy)), K.P2({Ti.AllV(Vi.Abs(y)) == Gr.U(Q.times2(sh, gy)) : U32}, {Ti.AllE(Vi.Abs(y)) == U32.sub(Gr.U(1n+ey), Gr.U(sh)) : U32})))> -> {Ro.Round(Ro.Sign(Bool.xor(sx, sy)), DivFE(Ti.AllE(Vi.Abs(x)), Ti.AllE(Vi.Abs(y))), DivFM(Ti.AllV(Vi.Abs(x)), Ti.AllV(Vi.Abs(y)))) == Mt.Out(73n, Fl.Float.Class.num{Fl.Float.Real.div(23n, 24n, Bool.xor(sx, sy), Fl.Float.Real{sx, N.from(24n, gx), Vi.Low(ex)}, Fl.Float.Real{sy, N.from(24n, gy), Vi.Low(ey)})}) : U32}}(norm.of(Vi.Abs(x), ex, gx, fgx, somex, dvx, dex, Dg.some(24n, K.pred(gx), (%Equal.sym(Nat, 1n+K.pred(gx), gx, epx) : Ne.Fits(24n, _); fgx))), norm.of(Vi.Abs(y), ey, gy, fgy, somey, dvy, dey, Dg.some(24n, K.pred(gy), (%Equal.sym(Nat, 1n+K.pred(gy), gy, epy) : Ne.Fits(24n, _); fgy))))

def pure.view(+x: U32, +y: U32, vx: Vi.View<x>, vy: Vi.View<y>) ->
  {Div(x, y) == U32{F32.Float32.div(Me.Word.of(x), Me.Word.of(y))} : U32}:
  match vx vy:
    case Vi.View.nan{+cx, +clx, +gtx} _:
      +ylt = u32.gt.lt(Vi.Abs(x), 2139095040, gtx)
      +ay = Swap(Vi.Abs(y))
      +rest = U32.or(Me.Bit(U32.is_lt(2139095040, ay)), U32.or(U32.and(Me.Bit(U32.is_eq(Vi.Abs(x), 2139095040)), Me.Bit(U32.is_eq(ay, 0))), U32.and(Me.Bit(U32.is_eq(Vi.Abs(x), 0)), Me.Bit(U32.is_eq(ay, 2139095040)))))
      +ynan = {(%Equal.sym(Bool, U32.is_lt(2139095040, Vi.Abs(x)), True{}, ylt) : {U32.is_ne(U32.or(Me.Bit(_), rest), 0) == True{} : Bool}; or.one.l(rest)) : {U32.is_ne(Ti.Is.nan(Vi.Abs(x), ay), 0) == True{} : Bool}}
      %Equal.sym(Bool, U32.is_ne(Ti.Is.nan(Vi.Abs(x), ay), 0), True{}, ynan) : {Bool.pick(U32, _, 2143289344, Bool.pick(U32, U32.is_ne(Ti.Is.inf(Vi.Abs(x), ay), 0), Ro.Round(Ti.Sign.xor(x, y), 1000, 1), Bool.pick(U32, U32.is_ne(Ti.Both.nz(Vi.Abs(x), ay), 0), Ro.Round(Ti.Sign.xor(x, y), DivFE(Ti.AllE(Vi.Abs(x)), Ti.AllE(ay)), DivFM(Ti.AllV(Vi.Abs(x)), Ti.AllV(ay))), Ti.Sign.xor(x, y)))) == Mt.Out(73n, Fl.Float.div.class(23n, 24n, Cl.Class(Me.Word.of(x)), Cl.Class(Me.Word.of(y)))) : U32}
      %Equal.sym(Fl.Float.Class<24n>, Cl.Class(Me.Word.of(x)), Fl.Float.Class.nan{cx}, clx) : {2143289344 == Mt.Out(73n, Fl.Float.div.class(23n, 24n, _, Cl.Class(Me.Word.of(y)))) : U32}
      Equal.sym(U32, Mt.Out(73n, Fl.Float.div.class(23n, 24n, Fl.Float.Class.nan{cx}, Cl.Class(Me.Word.of(y)))), 2143289344, {\{Fl.Float.Class.nan: _ => {==}; \{Fl.Float.Class.inf: _ => {==}; \{Fl.Float.Class.zero: _ => {==}; \{Fl.Float.Class.num: _ => {==}; \{}}}}} : @b2: Fl.Float.Class<24n> -> {Mt.Out(73n, Fl.Float.div.class(23n, 24n, Fl.Float.Class.nan{cx}, b2)) == 2143289344 : U32}}(Cl.Class(Me.Word.of(y))))
    case _ Vi.View.nan{+cy, +cly, +gty}:
      +eswap = swap.keep(Vi.Abs(y), (+lt = u32.gt.lt(Vi.Abs(y), 2139095040, gty); +na = Nu.of(Vi.Abs(y)); +fa = Nu.to.fits(Vi.Abs(y)); +c2 = Nu.of(2139095040); +f2 = Nu.to.fits(2139095040); +nlt = Equal.trans(Bool, Nat.is_lt(U32.to_nat(2139095040), U32.to_nat(Vi.Abs(y))), U32.is_lt(Gr.U(U32.to_nat(2139095040)), Gr.U(U32.to_nat(Vi.Abs(y)))), True{}, Equal.sym(Bool, U32.is_lt(Gr.U(U32.to_nat(2139095040)), Gr.U(U32.to_nat(Vi.Abs(y)))), Nat.is_lt(U32.to_nat(2139095040), U32.to_nat(Vi.Abs(y))), Nu.lt(U32.to_nat(2139095040), U32.to_nat(Vi.Abs(y)), f2, fa)), (%c2 : {U32.is_lt(_, Gr.U(U32.to_nat(Vi.Abs(y)))) == True{} : Bool}; %na : {U32.is_lt(2139095040, _) == True{} : Bool}; lt)); %Equal.sym(U32, Vi.Abs(y), Gr.U(U32.to_nat(Vi.Abs(y))), na) : {U32.is_eq(_, 0) == False{} : Bool}; %Equal.sym(Bool, U32.is_eq(Gr.U(U32.to_nat(Vi.Abs(y))), 0), Nat.is_eq(U32.to_nat(Vi.Abs(y)), 0n), Nu.eq(U32.to_nat(Vi.Abs(y)), 0n, fa, {==})) : {_ == False{} : Bool}; Vi.is.zero.no(U32.to_nat(Vi.Abs(y)), K.le.trans(1n, 1n+U32.to_nat(2139095040), U32.to_nat(Vi.Abs(y)), K.le.of_zero(U32.to_nat(2139095040)), K.lt.le(U32.to_nat(2139095040), U32.to_nat(Vi.Abs(y)), nlt)))), Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), U32.cmp(Vi.Abs(y), 2139095040), GT{}, gty))
      +ylt2 = u32.gt.lt(Vi.Abs(y), 2139095040, gty)
      +ax = Vi.Abs(x)
      +ay2 = Swap(Vi.Abs(y))
      +rest2 = U32.or(U32.and(Me.Bit(U32.is_eq(ax, 2139095040)), Me.Bit(U32.is_eq(Vi.Abs(y), 0))), U32.and(Me.Bit(U32.is_eq(ax, 0)), Me.Bit(U32.is_eq(Vi.Abs(y), 2139095040))))
      +ynan2 = {(%Equal.sym(U32, ay2, Vi.Abs(y), eswap) : {U32.is_ne(Ti.Is.nan(ax, _), 0) == True{} : Bool}; %Equal.sym(Bool, U32.is_lt(2139095040, Vi.Abs(y)), True{}, ylt2) : {U32.is_ne(U32.or(Me.Bit(U32.is_lt(2139095040, ax)), U32.or(Me.Bit(_), rest2)), 0) == True{} : Bool}; {\{U32: \{WCon: +ba => +ta => \{U32: \{WCon: _ => +tb => (%Equal.sym(Bool, Bool.or(ba, True{}), True{}, K.or.t(ba)) : {U32.is_ne(U32{WCon{_, Word.or(31n, ta, Word.or(31n, Word.zero(31n), tb))}}, 0) == True{} : Bool}; ne.odd(Word.or(31n, ta, Word.or(31n, Word.zero(31n), tb)))); \{}}; \{}}; \{}}; \{}} : @a3: U32 -> @b22: U32 -> {U32.is_ne(U32.or(a3, U32.or(1, b22)), 0) == True{} : Bool}}(Me.Bit(U32.is_lt(2139095040, ax)), rest2)) : {U32.is_ne(Ti.Is.nan(ax, ay2), 0) == True{} : Bool}}
      %Equal.sym(Bool, U32.is_ne(Ti.Is.nan(ax, ay2), 0), True{}, ynan2) : {Bool.pick(U32, _, 2143289344, Bool.pick(U32, U32.is_ne(Ti.Is.inf(ax, ay2), 0), Ro.Round(Ti.Sign.xor(x, y), 1000, 1), Bool.pick(U32, U32.is_ne(Ti.Both.nz(ax, ay2), 0), Ro.Round(Ti.Sign.xor(x, y), DivFE(Ti.AllE(ax), Ti.AllE(ay2)), DivFM(Ti.AllV(ax), Ti.AllV(ay2))), Ti.Sign.xor(x, y)))) == Mt.Out(73n, Fl.Float.div.class(23n, 24n, Cl.Class(Me.Word.of(x)), Cl.Class(Me.Word.of(y)))) : U32}
      %Equal.sym(Fl.Float.Class<24n>, Cl.Class(Me.Word.of(y)), Fl.Float.Class.nan{cy}, cly) : {2143289344 == Mt.Out(73n, Fl.Float.div.class(23n, 24n, Cl.Class(Me.Word.of(x)), _)) : U32}
      Equal.sym(U32, Mt.Out(73n, Fl.Float.div.class(23n, 24n, Cl.Class(Me.Word.of(x)), Fl.Float.Class.nan{cy})), 2143289344, {\{Fl.Float.Class.nan: _ => {==}; \{Fl.Float.Class.inf: _ => {==}; \{Fl.Float.Class.zero: _ => {==}; \{Fl.Float.Class.num: _ => {==}; \{}}}}} : @a2: Fl.Float.Class<24n> -> {Mt.Out(73n, Fl.Float.div.class(23n, 24n, a2, Fl.Float.Class.nan{cy})) == 2143289344 : U32}}(Cl.Class(Me.Word.of(x))))
    case Vi.View.zero{+sx, +hx} Vi.View.zero{+sy, +hy}:
      %Equal.sym(U32, x, Ro.Sign(sx), hx) : {Div(_, y) == U32{F32.Float32.div(Me.Word.of(_), Me.Word.of(y))} : U32}
      %Equal.sym(U32, y, Ro.Sign(sy), hy) : {Div(Ro.Sign(sx), _) == U32{F32.Float32.div(Me.Word.of(Ro.Sign(sx)), Me.Word.of(_))} : U32}
      {\{False: \{False: {==}; \{True: {==}; \{}}}; \{True: \{False: {==}; \{True: {==}; \{}}}; \{}}} : @sx2: Bool -> @sy2: Bool -> {Div(Ro.Sign(sx2), Ro.Sign(sy2)) == U32{F32.Float32.div(Me.Word.of(Ro.Sign(sx2)), Me.Word.of(Ro.Sign(sy2)))} : U32}}(sx, sy)
    case Vi.View.inf{+sx, +hx} Vi.View.inf{+sy, +hy}:
      %Equal.sym(U32, x, U32{Fi.Inf(sx)}, hx) : {Div(_, y) == U32{F32.Float32.div(Me.Word.of(_), Me.Word.of(y))} : U32}
      %Equal.sym(U32, y, U32{Fi.Inf(sy)}, hy) : {Div(U32{Fi.Inf(sx)}, _) == U32{F32.Float32.div(Me.Word.of(U32{Fi.Inf(sx)}), Me.Word.of(_))} : U32}
      {\{False: \{False: {==}; \{True: {==}; \{}}}; \{True: \{False: {==}; \{True: {==}; \{}}}; \{}}} : @sx3: Bool -> @sy3: Bool -> {Div(U32{Fi.Inf(sx3)}, U32{Fi.Inf(sy3)}) == U32{F32.Float32.div(Me.Word.of(U32{Fi.Inf(sx3)}), Me.Word.of(U32{Fi.Inf(sy3)}))} : U32}}(sx, sy)
    case Vi.View.inf{+sx, +hx} Vi.View.zero{+sy, +hy}:
      %Equal.sym(U32, x, U32{Fi.Inf(sx)}, hx) : {Div(_, y) == U32{F32.Float32.div(Me.Word.of(_), Me.Word.of(y))} : U32}
      %Equal.sym(U32, y, Ro.Sign(sy), hy) : {Div(U32{Fi.Inf(sx)}, _) == U32{F32.Float32.div(Me.Word.of(U32{Fi.Inf(sx)}), Me.Word.of(_))} : U32}
      {\{False: \{False: {==}; \{True: {==}; \{}}}; \{True: \{False: {==}; \{True: {==}; \{}}}; \{}}} : @sx4: Bool -> @sy4: Bool -> {Div(U32{Fi.Inf(sx4)}, Ro.Sign(sy4)) == U32{F32.Float32.div(Me.Word.of(U32{Fi.Inf(sx4)}), Me.Word.of(Ro.Sign(sy4)))} : U32}}(sx, sy)
    case Vi.View.zero{+sx, +hx} Vi.View.inf{+sy, +hy}:
      %Equal.sym(U32, x, Ro.Sign(sx), hx) : {Div(_, y) == U32{F32.Float32.div(Me.Word.of(_), Me.Word.of(y))} : U32}
      %Equal.sym(U32, y, U32{Fi.Inf(sy)}, hy) : {Div(Ro.Sign(sx), _) == U32{F32.Float32.div(Me.Word.of(Ro.Sign(sx)), Me.Word.of(_))} : U32}
      {\{False: \{False: {==}; \{True: {==}; \{}}}; \{True: \{False: {==}; \{True: {==}; \{}}}; \{}}} : @sx5: Bool -> @sy5: Bool -> {Div(Ro.Sign(sx5), U32{Fi.Inf(sy5)}) == U32{F32.Float32.div(Me.Word.of(Ro.Sign(sx5)), Me.Word.of(U32{Fi.Inf(sy5)}))} : U32}}(sx, sy)
    case Vi.View.zero{+sx, +hx} Vi.View.number{+sy, +ey, +gy, +hy}:
      %Equal.sym(U32, x, Ro.Sign(sx), hx) : {Div(_, y) == U32{F32.Float32.div(Me.Word.of(_), Me.Word.of(y))} : U32}
      {\{Vi.Number: +szy => +cly2 => _ => _ => +ally => +somey => _ => _ => _ => +lessy => (+hs = sign.eq(Ro.Sign(sx), y, sx, sy, sig.zero(sx), num.sig(y, sy, ey, gy, szy)); +ynz = num.abs.nz2(y, sy, ey, gy, szy, ally, somey); +yninf = u32.cmp.ne.lt(Vi.Abs(y), 2139095040, lessy); +ynlt = u32.lt.flip(Vi.Abs(y), 2139095040, Equal.cong(Cmp, Bool, c3 => Cmp.is_lt(c3), U32.cmp(Vi.Abs(y), 2139095040), LT{}, lessy)); +esw = swap.keep(Vi.Abs(y), ynz, yninf); %Equal.sym(U32, Vi.Abs(Ro.Sign(sx)), 0, abs.zero(sx)) : {Bool.pick(U32, U32.is_ne(Ti.Is.nan(_, Swap(Vi.Abs(y))), 0), 2143289344, Bool.pick(U32, U32.is_ne(Ti.Is.inf(_, Swap(Vi.Abs(y))), 0), Ro.Round(Ti.Sign.xor(Ro.Sign(sx), y), 1000, 1), Bool.pick(U32, U32.is_ne(Ti.Both.nz(_, Swap(Vi.Abs(y))), 0), Ro.Round(Ti.Sign.xor(Ro.Sign(sx), y), DivFE(Ti.AllE(_), Ti.AllE(Swap(Vi.Abs(y)))), DivFM(Ti.AllV(_), Ti.AllV(Swap(Vi.Abs(y))))), Ti.Sign.xor(Ro.Sign(sx), y)))) == Mt.Out(73n, Fl.Float.div.class(23n, 24n, Cl.Class(Me.Word.of(Ro.Sign(sx))), Cl.Class(Me.Word.of(y)))) : U32}; %Equal.sym(U32, Swap(Vi.Abs(y)), Vi.Abs(y), esw) : {Bool.pick(U32, U32.is_ne(Ti.Is.nan(0, _), 0), 2143289344, Bool.pick(U32, U32.is_ne(Ti.Is.inf(0, _), 0), Ro.Round(Ti.Sign.xor(Ro.Sign(sx), y), 1000, 1), Bool.pick(U32, U32.is_ne(Ti.Both.nz(0, _), 0), Ro.Round(Ti.Sign.xor(Ro.Sign(sx), y), DivFE(Ti.AllE(0), Ti.AllE(_)), DivFM(Ti.AllV(0), Ti.AllV(_))), Ti.Sign.xor(Ro.Sign(sx), y)))) == Mt.Out(73n, Fl.Float.div.class(23n, 24n, Cl.Class(Me.Word.of(Ro.Sign(sx))), Cl.Class(Me.Word.of(y)))) : U32}; %Equal.sym(Bool, U32.is_lt(2139095040, Vi.Abs(y)), False{}, ynlt) : {Bool.pick(U32, U32.is_ne(U32.or(0, U32.or(Me.Bit(_), U32.or(U32.and(0, Me.Bit(U32.is_eq(Vi.Abs(y), 0))), U32.and(1, Me.Bit(U32.is_eq(Vi.Abs(y), 2139095040)))))), 0), 2143289344, Bool.pick(U32, U32.is_ne(U32.or(0, Me.Bit(U32.is_eq(Vi.Abs(y), 2139095040))), 0), Ro.Round(Ti.Sign.xor(Ro.Sign(sx), y), 1000, 1), Bool.pick(U32, U32.is_ne(U32.and(0, Me.Bit(U32.is_ne(Vi.Abs(y), 0))), 0), Ro.Round(Ti.Sign.xor(Ro.Sign(sx), y), DivFE(Ti.AllE(0), Ti.AllE(Vi.Abs(y))), DivFM(Ti.AllV(0), Ti.AllV(Vi.Abs(y)))), Ti.Sign.xor(Ro.Sign(sx), y)))) == Mt.Out(73n, Fl.Float.div.class(23n, 24n, Cl.Class(Me.Word.of(Ro.Sign(sx))), Cl.Class(Me.Word.of(y)))) : U32}; %Equal.sym(Bool, U32.is_eq(Vi.Abs(y), 2139095040), False{}, yninf) : {Bool.pick(U32, U32.is_ne(U32.or(0, U32.or(0, U32.or(U32.and(0, Me.Bit(U32.is_eq(Vi.Abs(y), 0))), U32.and(1, Me.Bit(_))))), 0), 2143289344, Bool.pick(U32, U32.is_ne(U32.or(0, Me.Bit(_)), 0), Ro.Round(Ti.Sign.xor(Ro.Sign(sx), y), 1000, 1), Bool.pick(U32, U32.is_ne(U32.and(0, Me.Bit(U32.is_ne(Vi.Abs(y), 0))), 0), Ro.Round(Ti.Sign.xor(Ro.Sign(sx), y), DivFE(Ti.AllE(0), Ti.AllE(Vi.Abs(y))), DivFM(Ti.AllV(0), Ti.AllV(Vi.Abs(y)))), Ti.Sign.xor(Ro.Sign(sx), y)))) == Mt.Out(73n, Fl.Float.div.class(23n, 24n, Cl.Class(Me.Word.of(Ro.Sign(sx))), Cl.Class(Me.Word.of(y)))) : U32}; %Equal.sym(U32, U32.and(0, Me.Bit(U32.is_eq(Vi.Abs(y), 0))), 0, zero.and(Me.Bit(U32.is_eq(Vi.Abs(y), 0)))) : {Bool.pick(U32, U32.is_ne(U32.or(0, U32.or(0, U32.or(_, 0))), 0), 2143289344, Bool.pick(U32, False{}, Ro.Round(Ti.Sign.xor(Ro.Sign(sx), y), 1000, 1), Bool.pick(U32, U32.is_ne(U32.and(0, Me.Bit(U32.is_ne(Vi.Abs(y), 0))), 0), Ro.Round(Ti.Sign.xor(Ro.Sign(sx), y), DivFE(Ti.AllE(0), Ti.AllE(Vi.Abs(y))), DivFM(Ti.AllV(0), Ti.AllV(Vi.Abs(y)))), Ti.Sign.xor(Ro.Sign(sx), y)))) == Mt.Out(73n, Fl.Float.div.class(23n, 24n, Cl.Class(Me.Word.of(Ro.Sign(sx))), Cl.Class(Me.Word.of(y)))) : U32}; %Equal.sym(U32, U32.and(0, Me.Bit(U32.is_ne(Vi.Abs(y), 0))), 0, zero.and(Me.Bit(U32.is_ne(Vi.Abs(y), 0)))) : {Bool.pick(U32, U32.is_ne(_, 0), Ro.Round(Ti.Sign.xor(Ro.Sign(sx), y), DivFE(Ti.AllE(0), Ti.AllE(Vi.Abs(y))), DivFM(Ti.AllV(0), Ti.AllV(Vi.Abs(y)))), Ti.Sign.xor(Ro.Sign(sx), y)) == Mt.Out(73n, Fl.Float.div.class(23n, 24n, Cl.Class(Me.Word.of(Ro.Sign(sx))), Cl.Class(Me.Word.of(y)))) : U32}; %Equal.sym(Fl.Float.Class<24n>, Cl.Class(Me.Word.of(Ro.Sign(sx))), Fl.Float.Class.zero{sx}, zero.class(sx)) : {Ti.Sign.xor(Ro.Sign(sx), y) == Mt.Out(73n, Fl.Float.div.class(23n, 24n, _, Cl.Class(Me.Word.of(y)))) : U32}; %Equal.sym(Fl.Float.Class<24n>, Cl.Class(Me.Word.of(y)), Mt.Num(23n, sy, gy, Vi.Low(ey)), cly2) : {Ti.Sign.xor(Ro.Sign(sx), y) == Mt.Out(73n, Fl.Float.div.class(23n, 24n, Fl.Float.Class.zero{sx}, _)) : U32}; Equal.trans(U32, Ti.Sign.xor(Ro.Sign(sx), y), Ro.Sign(Bool.xor(sx, sy)), Mt.Out(73n, Fl.Float.Class.zero{Bool.xor(sx, sy)}), hs, Equal.sym(U32, Mt.Out(73n, Fl.Float.Class.zero{Bool.xor(sx, sy)}), Ro.Sign(Bool.xor(sx, sy)), Mt.out.zero(73n, Bool.xor(sx, sy))))); \{}} : @+hy2: Vi.Number<y, sy, ey, gy> -> {Div(Ro.Sign(sx), y) == U32{F32.Float32.div(Me.Word.of(Ro.Sign(sx)), Me.Word.of(y))} : U32}}(hy)
    case Vi.View.number{+sx, +ex, +gx, +hx} Vi.View.zero{+sy, +hy}:
      %Equal.sym(U32, y, Ro.Sign(sy), hy) : {Div(x, _) == U32{F32.Float32.div(Me.Word.of(x), Me.Word.of(_))} : U32}
      {\{Vi.Number: +szx => +clx2 => _ => _ => +allx => +somex => _ => _ => _ => +lessx => (+hs2 = sign.eq(x, Ro.Sign(sy), sx, sy, num.sig(x, sx, ex, gx, szx), sig.zero(sy)); +xnz = num.abs.nz2(x, sx, ex, gx, szx, allx, somex); +xninf = u32.cmp.ne.lt(Vi.Abs(x), 2139095040, lessx); +xnlt = u32.lt.flip(Vi.Abs(x), 2139095040, Equal.cong(Cmp, Bool, c4 => Cmp.is_lt(c4), U32.cmp(Vi.Abs(x), 2139095040), LT{}, lessx)); +esw2 : {Swap(Vi.Abs(Ro.Sign(sy))) == 2139095040 : U32} = Equal.cong(U32, U32, a => Swap(a), Vi.Abs(Ro.Sign(sy)), 0, abs.zero(sy)); +fs = Ti.Sign.xor(x, Ro.Sign(sy)); +ax2 = Vi.Abs(x); +rn = Ro.Round(fs, DivFE(Ti.AllE(ax2), Ti.AllE(Swap(Vi.Abs(Ro.Sign(sy))))), DivFM(Ti.AllV(ax2), Ti.AllV(Swap(Vi.Abs(Ro.Sign(sy)))))); +ediv : {Div(x, Ro.Sign(sy)) == Ro.Round(fs, 1000, 1) : U32} = (%Equal.sym(U32, Swap(Vi.Abs(Ro.Sign(sy))), 2139095040, esw2) : {Div.at(fs, ax2, _, rn) == Ro.Round(fs, 1000, 1) : U32}; (%Equal.sym(Bool, U32.is_lt(2139095040, ax2), False{}, xnlt) : {Bool.pick(U32, U32.is_ne(U32.or(Me.Bit(_), U32.or(0, U32.or(U32.and(Me.Bit(U32.is_eq(ax2, 2139095040)), 0), U32.and(Me.Bit(U32.is_eq(ax2, 0)), 1)))), 0), 2143289344, Bool.pick(U32, U32.is_ne(U32.or(Me.Bit(U32.is_eq(ax2, 2139095040)), 1), 0), Ro.Round(fs, 1000, 1), Bool.pick(U32, U32.is_ne(U32.and(Me.Bit(U32.is_ne(ax2, 0)), 1), 0), rn, fs))) == Ro.Round(fs, 1000, 1) : U32}; %Equal.sym(Bool, U32.is_eq(ax2, 2139095040), False{}, xninf) : {Bool.pick(U32, U32.is_ne(U32.or(0, U32.or(0, U32.or(U32.and(Me.Bit(_), 0), U32.and(Me.Bit(U32.is_eq(ax2, 0)), 1)))), 0), 2143289344, Bool.pick(U32, U32.is_ne(U32.or(Me.Bit(_), 1), 0), Ro.Round(fs, 1000, 1), Bool.pick(U32, U32.is_ne(U32.and(Me.Bit(U32.is_ne(ax2, 0)), 1), 0), rn, fs))) == Ro.Round(fs, 1000, 1) : U32}; %Equal.sym(Bool, U32.is_eq(ax2, 0), False{}, xnz) : {Bool.pick(U32, U32.is_ne(U32.or(0, U32.or(0, U32.or(0, U32.and(Me.Bit(_), 1)))), 0), 2143289344, Bool.pick(U32, True{}, Ro.Round(fs, 1000, 1), Bool.pick(U32, U32.is_ne(U32.and(Me.Bit(Bool.not(_)), 1), 0), rn, fs))) == Ro.Round(fs, 1000, 1) : U32}; {==})); %Equal.sym(U32, Div(x, Ro.Sign(sy)), Ro.Round(fs, 1000, 1), ediv) : {_ == Mt.Out(73n, Fl.Float.div.class(23n, 24n, Cl.Class(Me.Word.of(x)), Cl.Class(Me.Word.of(Ro.Sign(sy))))) : U32}; %Equal.sym(Fl.Float.Class<24n>, Cl.Class(Me.Word.of(x)), Mt.Num(23n, sx, gx, Vi.Low(ex)), clx2) : {Ro.Round(fs, 1000, 1) == Mt.Out(73n, Fl.Float.div.class(23n, 24n, _, Cl.Class(Me.Word.of(Ro.Sign(sy))))) : U32}; %Equal.sym(Fl.Float.Class<24n>, Cl.Class(Me.Word.of(Ro.Sign(sy))), Fl.Float.Class.zero{sy}, zero.class(sy)) : {Ro.Round(fs, 1000, 1) == Mt.Out(73n, Fl.Float.div.class(23n, 24n, Mt.Num(23n, sx, gx, Vi.Low(ex)), _)) : U32}; %Equal.sym(U32, fs, Ro.Sign(Bool.xor(sx, sy)), hs2) : {Ro.Round(_, 1000, 1) == Mt.Out(73n, Fl.Float.Class.inf{Bool.xor(sx, sy)}) : U32}; Equal.trans(U32, Ro.Round(Ro.Sign(Bool.xor(sx, sy)), 1000, 1), U32.or(2139095040, Ro.Sign(Bool.xor(sx, sy))), Mt.Out(73n, Fl.Float.Class.inf{Bool.xor(sx, sy)}), round.inf(Bool.xor(sx, sy)), Equal.sym(U32, Mt.Out(73n, Fl.Float.Class.inf{Bool.xor(sx, sy)}), U32.or(2139095040, Ro.Sign(Bool.xor(sx, sy))), Mt.out.inf(73n, Bool.xor(sx, sy))))); \{}} : @+hx2: Vi.Number<x, sx, ex, gx> -> {Div(x, Ro.Sign(sy)) == U32{F32.Float32.div(Me.Word.of(x), Me.Word.of(Ro.Sign(sy)))} : U32}}(hx)
    case Vi.View.inf{+sx, +hx} Vi.View.number{+sy, +ey, +gy, +hy}:
      %Equal.sym(U32, x, U32{Fi.Inf(sx)}, hx) : {Div(_, y) == U32{F32.Float32.div(Me.Word.of(_), Me.Word.of(y))} : U32}
      {\{Vi.Number: +szy2 => +cly3 => _ => _ => +ally2 => +somey2 => _ => _ => _ => +lessy2 => (+hs3 = sign.eq(U32{Fi.Inf(sx)}, y, sx, sy, sig.inf(sx), num.sig(y, sy, ey, gy, szy2)); +ynz2 = num.abs.nz2(y, sy, ey, gy, szy2, ally2, somey2); +yninf2 = u32.cmp.ne.lt(Vi.Abs(y), 2139095040, lessy2); +ynlt2 = u32.lt.flip(Vi.Abs(y), 2139095040, Equal.cong(Cmp, Bool, c5 => Cmp.is_lt(c5), U32.cmp(Vi.Abs(y), 2139095040), LT{}, lessy2)); +esw3 = swap.keep(Vi.Abs(y), ynz2, yninf2); %Equal.sym(U32, Vi.Abs(U32{Fi.Inf(sx)}), 2139095040, abs.inf(sx)) : {Bool.pick(U32, U32.is_ne(Ti.Is.nan(_, Swap(Vi.Abs(y))), 0), 2143289344, Bool.pick(U32, U32.is_ne(Ti.Is.inf(_, Swap(Vi.Abs(y))), 0), Ro.Round(Ti.Sign.xor(U32{Fi.Inf(sx)}, y), 1000, 1), Bool.pick(U32, U32.is_ne(Ti.Both.nz(_, Swap(Vi.Abs(y))), 0), Ro.Round(Ti.Sign.xor(U32{Fi.Inf(sx)}, y), DivFE(Ti.AllE(_), Ti.AllE(Swap(Vi.Abs(y)))), DivFM(Ti.AllV(_), Ti.AllV(Swap(Vi.Abs(y))))), Ti.Sign.xor(U32{Fi.Inf(sx)}, y)))) == Mt.Out(73n, Fl.Float.div.class(23n, 24n, Cl.Class(Me.Word.of(U32{Fi.Inf(sx)})), Cl.Class(Me.Word.of(y)))) : U32}; %Equal.sym(U32, Swap(Vi.Abs(y)), Vi.Abs(y), esw3) : {Bool.pick(U32, U32.is_ne(Ti.Is.nan(2139095040, _), 0), 2143289344, Bool.pick(U32, U32.is_ne(Ti.Is.inf(2139095040, _), 0), Ro.Round(Ti.Sign.xor(U32{Fi.Inf(sx)}, y), 1000, 1), Bool.pick(U32, U32.is_ne(Ti.Both.nz(2139095040, _), 0), Ro.Round(Ti.Sign.xor(U32{Fi.Inf(sx)}, y), DivFE(Ti.AllE(2139095040), Ti.AllE(_)), DivFM(Ti.AllV(2139095040), Ti.AllV(_))), Ti.Sign.xor(U32{Fi.Inf(sx)}, y)))) == Mt.Out(73n, Fl.Float.div.class(23n, 24n, Cl.Class(Me.Word.of(U32{Fi.Inf(sx)})), Cl.Class(Me.Word.of(y)))) : U32}; %Equal.sym(Bool, U32.is_lt(2139095040, Vi.Abs(y)), False{}, ynlt2) : {Bool.pick(U32, U32.is_ne(U32.or(0, U32.or(Me.Bit(_), U32.or(U32.and(1, Me.Bit(U32.is_eq(Vi.Abs(y), 0))), U32.and(0, Me.Bit(U32.is_eq(Vi.Abs(y), 2139095040)))))), 0), 2143289344, Bool.pick(U32, U32.is_ne(U32.or(1, Me.Bit(U32.is_eq(Vi.Abs(y), 2139095040))), 0), Ro.Round(Ti.Sign.xor(U32{Fi.Inf(sx)}, y), 1000, 1), Bool.pick(U32, U32.is_ne(U32.and(1, Me.Bit(U32.is_ne(Vi.Abs(y), 0))), 0), Ro.Round(Ti.Sign.xor(U32{Fi.Inf(sx)}, y), DivFE(Ti.AllE(2139095040), Ti.AllE(Vi.Abs(y))), DivFM(Ti.AllV(2139095040), Ti.AllV(Vi.Abs(y)))), Ti.Sign.xor(U32{Fi.Inf(sx)}, y)))) == Mt.Out(73n, Fl.Float.div.class(23n, 24n, Cl.Class(Me.Word.of(U32{Fi.Inf(sx)})), Cl.Class(Me.Word.of(y)))) : U32}; %Equal.sym(Bool, U32.is_eq(Vi.Abs(y), 0), False{}, ynz2) : {Bool.pick(U32, U32.is_ne(U32.or(0, U32.or(0, U32.or(U32.and(1, Me.Bit(_)), U32.and(0, Me.Bit(U32.is_eq(Vi.Abs(y), 2139095040)))))), 0), 2143289344, Bool.pick(U32, U32.is_ne(U32.or(1, Me.Bit(U32.is_eq(Vi.Abs(y), 2139095040))), 0), Ro.Round(Ti.Sign.xor(U32{Fi.Inf(sx)}, y), 1000, 1), Bool.pick(U32, U32.is_ne(U32.and(1, Me.Bit(Bool.not(_))), 0), Ro.Round(Ti.Sign.xor(U32{Fi.Inf(sx)}, y), DivFE(Ti.AllE(2139095040), Ti.AllE(Vi.Abs(y))), DivFM(Ti.AllV(2139095040), Ti.AllV(Vi.Abs(y)))), Ti.Sign.xor(U32{Fi.Inf(sx)}, y)))) == Mt.Out(73n, Fl.Float.div.class(23n, 24n, Cl.Class(Me.Word.of(U32{Fi.Inf(sx)})), Cl.Class(Me.Word.of(y)))) : U32}; %Equal.sym(U32, U32.and(0, Me.Bit(U32.is_eq(Vi.Abs(y), 2139095040))), 0, zero.and(Me.Bit(U32.is_eq(Vi.Abs(y), 2139095040)))) : {Bool.pick(U32, U32.is_ne(U32.or(0, U32.or(0, U32.or(0, _))), 0), 2143289344, Bool.pick(U32, U32.is_ne(U32.or(1, Me.Bit(U32.is_eq(Vi.Abs(y), 2139095040))), 0), Ro.Round(Ti.Sign.xor(U32{Fi.Inf(sx)}, y), 1000, 1), Bool.pick(U32, True{}, Ro.Round(Ti.Sign.xor(U32{Fi.Inf(sx)}, y), DivFE(Ti.AllE(2139095040), Ti.AllE(Vi.Abs(y))), DivFM(Ti.AllV(2139095040), Ti.AllV(Vi.Abs(y)))), Ti.Sign.xor(U32{Fi.Inf(sx)}, y)))) == Mt.Out(73n, Fl.Float.div.class(23n, 24n, Cl.Class(Me.Word.of(U32{Fi.Inf(sx)})), Cl.Class(Me.Word.of(y)))) : U32}; %Equal.sym(Bool, U32.is_ne(U32.or(1, Me.Bit(U32.is_eq(Vi.Abs(y), 2139095040))), 0), True{}, or.one.l(Me.Bit(U32.is_eq(Vi.Abs(y), 2139095040)))) : {Bool.pick(U32, _, Ro.Round(Ti.Sign.xor(U32{Fi.Inf(sx)}, y), 1000, 1), Ro.Round(Ti.Sign.xor(U32{Fi.Inf(sx)}, y), DivFE(Ti.AllE(2139095040), Ti.AllE(Vi.Abs(y))), DivFM(Ti.AllV(2139095040), Ti.AllV(Vi.Abs(y))))) == Mt.Out(73n, Fl.Float.div.class(23n, 24n, Cl.Class(Me.Word.of(U32{Fi.Inf(sx)})), Cl.Class(Me.Word.of(y)))) : U32}; %Equal.sym(Fl.Float.Class<24n>, Cl.Class(Me.Word.of(U32{Fi.Inf(sx)})), Fl.Float.Class.inf{sx}, inf.class(sx)) : {Ro.Round(Ti.Sign.xor(U32{Fi.Inf(sx)}, y), 1000, 1) == Mt.Out(73n, Fl.Float.div.class(23n, 24n, _, Cl.Class(Me.Word.of(y)))) : U32}; %Equal.sym(Fl.Float.Class<24n>, Cl.Class(Me.Word.of(y)), Mt.Num(23n, sy, gy, Vi.Low(ey)), cly3) : {Ro.Round(Ti.Sign.xor(U32{Fi.Inf(sx)}, y), 1000, 1) == Mt.Out(73n, Fl.Float.div.class(23n, 24n, Fl.Float.Class.inf{sx}, _)) : U32}; %Equal.sym(U32, Ti.Sign.xor(U32{Fi.Inf(sx)}, y), Ro.Sign(Bool.xor(sx, sy)), hs3) : {Ro.Round(_, 1000, 1) == Mt.Out(73n, Fl.Float.Class.inf{Bool.xor(sx, sy)}) : U32}; Equal.trans(U32, Ro.Round(Ro.Sign(Bool.xor(sx, sy)), 1000, 1), U32.or(2139095040, Ro.Sign(Bool.xor(sx, sy))), Mt.Out(73n, Fl.Float.Class.inf{Bool.xor(sx, sy)}), round.inf(Bool.xor(sx, sy)), Equal.sym(U32, Mt.Out(73n, Fl.Float.Class.inf{Bool.xor(sx, sy)}), U32.or(2139095040, Ro.Sign(Bool.xor(sx, sy))), Mt.out.inf(73n, Bool.xor(sx, sy))))); \{}} : @+hy3: Vi.Number<y, sy, ey, gy> -> {Div(U32{Fi.Inf(sx)}, y) == U32{F32.Float32.div(Me.Word.of(U32{Fi.Inf(sx)}), Me.Word.of(y))} : U32}}(hy)
    case Vi.View.number{+sx, +ex, +gx, +hx} Vi.View.inf{+sy, +hy}:
      %Equal.sym(U32, y, U32{Fi.Inf(sy)}, hy) : {Div(x, _) == U32{F32.Float32.div(Me.Word.of(x), Me.Word.of(_))} : U32}
      pure.num.inf(x, sx, ex, gx, hx, sy)
    case Vi.View.number{+sx, +ex, +gx, +hx} Vi.View.number{+sy, +ey, +gy, +hy}:
      pure.num.num(x, sx, ex, gx, hx, y, sy, ey, gy, hy)

# LAW: div gives Float32.div
def div() -> Lw.Law(F32.Flo.div{}):
  Fls.turn(F32.Flo.div{}, +o => +m => +x1 => +x2 => +y1 => +y2 => +u => +w => +fs => +fe => +fm => +hc =>
    (+ax = Vi.Abs(x1); +ay = Swap(Vi.Abs(y1)); +s = Ti.Sign.xor(x1, y1); +a = Ti.AllV(ax); +b = Ti.AllV(ay); +i = Ti.AllE(ax); +j = Ti.AllE(ay); +q1 = StepQ(0n, 0, a, b); +r1 = StepR(0n, a, b); +q2 = StepQ(8n, q1, r1, b); +r2 = StepR(8n, r1, b); +q3 = StepQ(8n, q2, r2, b); +r3 = StepR(8n, r2, b); +q4 = StepQ(8n, q3, r3, b); +r4 = StepR(8n, r3, b); +sh = Ti.Shift24(ay); Ti.run(o, m, x1, x2, y1, y2, x1, u, w, fs, fe, fm, Lw.Bits(F32.Flo.div{}, x1, y1), ay, Ro.Round(s, DivFE(i, j), DivFM(a, b)), (%Equal.sym(U32, St.Frame.code(o), 74, hc) : {ay == Ti.Turned(_, Vi.Abs(y1)) : U32}; {==}), +h => +h0 => +h1 => +h2 => (+hb = norm.nz.from(ax, ay, {\{True: _ => ez2 => ei2 => (%Equal.sym(Bool, U32.is_eq(Vi.Abs(y1), 0), True{}, ez2) : {Vi.Abs(Me.Pick(U32.and(1, Me.Bit(_)), 2139095040, Me.Pick(U32.and(1, Me.Bit(U32.is_eq(Vi.Abs(y1), 2139095040))), 0, Vi.Abs(y1)))) == Me.Pick(U32.and(1, Me.Bit(_)), 2139095040, Me.Pick(U32.and(1, Me.Bit(U32.is_eq(Vi.Abs(y1), 2139095040))), 0, Vi.Abs(y1))) : U32}; {==}); \{False: \{True: ez2 => ei2 => (%Equal.sym(Bool, U32.is_eq(Vi.Abs(y1), 0), False{}, ez2) : {Vi.Abs(Me.Pick(U32.and(1, Me.Bit(_)), 2139095040, Me.Pick(U32.and(1, Me.Bit(U32.is_eq(Vi.Abs(y1), 2139095040))), 0, Vi.Abs(y1)))) == Me.Pick(U32.and(1, Me.Bit(_)), 2139095040, Me.Pick(U32.and(1, Me.Bit(U32.is_eq(Vi.Abs(y1), 2139095040))), 0, Vi.Abs(y1))) : U32}; %Equal.sym(Bool, U32.is_eq(Vi.Abs(y1), 2139095040), True{}, ei2) : {Vi.Abs(Me.Pick(U32.and(1, Me.Bit(_)), 0, Vi.Abs(y1))) == Me.Pick(U32.and(1, Me.Bit(_)), 0, Vi.Abs(y1)) : U32}; {==}); \{False: ez2 => ei2 => (%Equal.sym(Bool, U32.is_eq(Vi.Abs(y1), 0), False{}, ez2) : {Vi.Abs(Me.Pick(U32.and(1, Me.Bit(_)), 2139095040, Me.Pick(U32.and(1, Me.Bit(U32.is_eq(Vi.Abs(y1), 2139095040))), 0, Vi.Abs(y1)))) == Me.Pick(U32.and(1, Me.Bit(_)), 2139095040, Me.Pick(U32.and(1, Me.Bit(U32.is_eq(Vi.Abs(y1), 2139095040))), 0, Vi.Abs(y1))) : U32}; %Equal.sym(Bool, U32.is_eq(Vi.Abs(y1), 2139095040), False{}, ei2) : {Vi.Abs(Me.Pick(U32.and(1, Me.Bit(_)), 0, Vi.Abs(y1))) == Me.Pick(U32.and(1, Me.Bit(_)), 0, Vi.Abs(y1)) : U32}; {\{U32: +w2 => Equal.cong(Word(32n), U32, v => U32{v}, Word.and(32n, Word.and(32n, w2, Me.Word.of(2147483647)), Me.Word.of(2147483647)), Word.and(32n, w2, Me.Word.of(2147483647)), abs.idem.w(32n, w2, Me.Word.of(2147483647))); \{}} : @x22: U32 -> {Vi.Abs(Vi.Abs(x22)) == Vi.Abs(x22) : U32}}(y1)); \{}}}; \{}}} : @z2: Bool -> @i2: Bool -> @ez2: {U32.is_eq(Vi.Abs(y1), 0) == z2 : Bool} -> @ei2: {U32.is_eq(Vi.Abs(y1), 2139095040) == i2 : Bool} -> {Vi.Abs(Swap(Vi.Abs(y1))) == Swap(Vi.Abs(y1)) : U32}}(U32.is_eq(Vi.Abs(y1), 0), U32.is_eq(Vi.Abs(y1), 2139095040), {==}, {==}), h0, h1, h2); Ti.both(z => St.Ends(o, m, Lw.Bits(F32.Flo.div{}, x1, y1), z), o, m, ax, x2, ay, y2, x1, u, w, s, fe, fm, R.if.yes(z => St.Ends(o, m, Lw.Bits(F32.Flo.div{}, x1, y1), z), Ma.Eq(Ma.V(Ma.Code()), Ma.K(74)), Ma.Digits.div(), Ma.Digits.mul(), Ma.Float.round(), 0, 0, St.V(o, a, i, b, j, x1, sh, w, s, fe, fm), m, 1, (%Equal.sym(U32, St.Frame.code(o), 74, hc) : {Some{Me.Bit(U32.is_eq(_, 74))} == Some{1} : Maybe<&2, U32>}; {==}), {==}, part(0, 0n, z => St.Ends(o, m, Lw.Bits(F32.Flo.div{}, x1, y1), R.Then(z, Ma.Float.round(), 0, 0)), o, m, Ma.Digits.next(8, Ma.Digits.next(8, Ma.Digits.next(8, Ma.Digits.next(2, Last())))), a, i, b, j, x1, sh, w, s, fe, 0, {==}, {==}, hb, part(8, 8n, z => St.Ends(o, m, Lw.Bits(F32.Flo.div{}, x1, y1), R.Then(z, Ma.Float.round(), 0, 0)), o, m, Ma.Digits.next(8, Ma.Digits.next(8, Ma.Digits.next(2, Last()))), r1, i, b, j, x1, O.Left(a, 0n), w, s, fe, q1, {==}, {==}, hb, part(8, 8n, z => St.Ends(o, m, Lw.Bits(F32.Flo.div{}, x1, y1), R.Then(z, Ma.Float.round(), 0, 0)), o, m, Ma.Digits.next(8, Ma.Digits.next(2, Last())), r2, i, b, j, x1, O.Left(r1, 8n), w, s, fe, q2, {==}, {==}, hb, part(8, 8n, z => St.Ends(o, m, Lw.Bits(F32.Flo.div{}, x1, y1), R.Then(z, Ma.Float.round(), 0, 0)), o, m, Ma.Digits.next(2, Last()), r3, i, b, j, x1, O.Left(r2, 8n), w, s, fe, q3, {==}, {==}, hb, part(2, 2n, z => St.Ends(o, m, Lw.Bits(F32.Flo.div{}, x1, y1), R.Then(z, Ma.Float.round(), 0, 0)), o, m, Last(), r4, i, b, j, x1, O.Left(r3, 8n), w, s, fe, q4, {==}, {==}, hb, Rr.round(o, m, StepR(2n, r4, b), i, b, j, x1, O.Left(r4, 2n), w, s, DivFE(i, j), DivFM(a, b), Lw.Bits(F32.Flo.div{}, x1, y1), h))))))))), pure.view(x1, y1, Vi.view(x1), Vi.view(y1)))))
