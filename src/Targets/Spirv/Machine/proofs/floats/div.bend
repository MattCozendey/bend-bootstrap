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
import ../../../../../Shared/proofs/lin.bend as Li
import ../../../../../Shared/proofs/u32_group.bend as Gr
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

# Division of two F32s
# ====================

def Swap(+y: U32) -> U32:
  Me.Pick(U32.and(1, Me.Bit(U32.is_eq(y, 0))), 2139095040, Me.Pick(U32.and(1, Me.Bit(U32.is_eq(y, 2139095040))), 0, y))

def StepQ(+n: Nat, fm: U32, x: U32, y: U32) -> U32:
  U32.add(O.Left(fm, n), U32.div(O.Left(x, n), y))

def StepR(+n: Nat, x: U32, y: U32) -> U32:
  U32.mod(O.Left(x, n), y)

def DivFM.loop(ks: List<&2, Nat>, +fm: U32, +x: U32, +b: U32) -> U32:
  match ks:
    case Nil{}: U32.or(fm, Me.Bit(U32.is_ne(x, 0)))
    case Con{+k, rest}: DivFM.loop(rest, StepQ(k, fm, x, b), StepR(k, x, b), b)

def DivFM(+a: U32, +b: U32) -> U32:
  DivFM.loop([0n, 8n, 8n, 8n, 2n], 0, a, b)

def DivFE(ea: U32, eb: U32) -> U32:
  U32.add(U32.sub(ea, eb), 132)

def Div.num(+x: U32, +y: U32) -> U32:
  +ay = Swap(Vi.Abs(y))
  Ro.Round(Cm.Sign.xor(x, y), DivFE(Cm.AllE(Vi.Abs(x)), Cm.AllE(ay)), DivFM(Cm.AllV(Vi.Abs(x)), Cm.AllV(ay)))

def Div(+x: U32, +y: U32) -> U32:
  Cm.Times.at(Cm.Sign.xor(x, y), Vi.Abs(x), Swap(Vi.Abs(y)), Div.num(x, y))

# Swap and nonzero-divisor helpers
# --------------------------------

def swap.keep(+y: U32, hz: {U32.is_eq(y, 0) == False{} : Bool}, hi: {U32.is_eq(y, 2139095040) == False{} : Bool}) -> {Swap(y) == y : U32}:
  %Equal.sym(Bool, U32.is_eq(y, 0), False{}, hz) : {Me.Pick(U32.and(1, Me.Bit(_)), 2139095040, Me.Pick(U32.and(1, Me.Bit(U32.is_eq(y, 2139095040))), 0, y)) == y : U32}
  %Equal.sym(Bool, U32.is_eq(y, 2139095040), False{}, hi) : {Me.Pick(U32.and(1, Me.Bit(_)), 0, y) == y : U32}
  {==}

def bit.ne.zero(b: Bool, h: {U32.is_eq(Me.Bit(b), 0) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}: K.ff({True{} == False{} : Bool}, h)
    case False{}: {==}

def or.eq.zero.b(b: Bool, +x: U32, h: {U32.is_ne(U32.or(Me.Bit(b), x), 0) == False{} : Bool}) -> K.P2({b == False{} : Bool}, {U32.is_ne(x, 0) == False{} : Bool}):
  match b:
    case True{}: K.ft(K.P2({True{} == False{} : Bool}, {U32.is_ne(x, 0) == False{} : Bool}), (%Cm.or.one.l(x) : {_ == False{} : Bool}; h))
    case False{}: ({==}, (%Cm.or.zero.l(x) : {U32.is_ne(_, 0) == False{} : Bool}; h))

def and.ne.zero.b(a: Bool, b: Bool, h: {U32.is_ne(U32.and(Me.Bit(a), Me.Bit(b)), 0) == True{} : Bool}) -> K.P2({a == True{} : Bool}, {b == True{} : Bool}):
  match a b:
    case True{} True{}: ({==}, {==})
    case True{} False{}: K.ff(K.P2({True{} == True{} : Bool}, {False{} == True{} : Bool}), h)
    case False{} True{}: K.ff(K.P2({False{} == True{} : Bool}, {True{} == True{} : Bool}), h)
    case False{} False{}: K.ff(K.P2({False{} == True{} : Bool}, {False{} == True{} : Bool}), h)

def abs.idem.bit(y: Bool, x: Bool) -> {Bool.and(Bool.and(x, y), y) == Bool.and(x, y) : Bool}:
  match y x:
    case True{} True{}: {==}
    case True{} False{}: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def abs.idem.w(n: Nat, a: Word(n), m: Word(n)) -> {Word.and(n, Word.and(n, a, m), m) == Word.and(n, a, m) : Word(n)}:
  match n a m:
    case 0n WNil{} WNil{}: {==}
    case 1n++p WCon{+x, +ta} WCon{+y, +tm}:
      W.con2.eq(p, Bool.and(Bool.and(x, y), y), Bool.and(x, y), Word.and(p, Word.and(p, ta, tm), tm), Word.and(p, ta, tm), abs.idem.bit(y, x), abs.idem.w(p, ta, tm))

def abs.idem(x: U32) -> {Vi.Abs(Vi.Abs(x)) == Vi.Abs(x) : U32}:
  match x:
    case U32{+w}:
      Equal.cong(Word(Nms.n32()), U32, v => U32{v},
        Word.and(Nms.n32(), Word.and(Nms.n32(), w, Me.Word.of(2147483647)), Me.Word.of(2147483647)),
        Word.and(Nms.n32(), w, Me.Word.of(2147483647)), abs.idem.w(Nms.n32(), w, Me.Word.of(2147483647)))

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

def norm.of(+v: U32, +e: Nat, +g: Nat, +dv: {Vi.DigV(v) == Gr.U(g) : U32}, +de: {Vi.DigE(v) == Gr.U(1n+e) : U32}, +sm: Dg.Some(Nms.n24(), g)) ->
  Sigma<&2, &2, Nat, sh => K.P2(Li.Le(sh, Nms.n23()), K.P2(Dg.Top(Nms.n23(), Q.times2(sh, g)), K.P2({Cm.AllV(v) == Gr.U(Q.times2(sh, g)) : U32}, {Cm.AllE(v) == U32.sub(Gr.U(1n+e), Gr.U(sh)) : U32})))>:
  (+k, r) = sm
  (+top, +le) = r
  +sh = Nat.sub(Nms.n23(), k)
  +esh = K.le.sub(k, Nms.n23(), le)
  +eshc = Rd.sum.is(k, sh, Nms.n23(), esh)
  +lsh = Li.le([sh, k], [Li.Two{Li.E.a{Li.E.v{1n}, Li.E.v{0n}}, Li.E.k{Nms.n23()}}], Li.E.v{0n}, Li.E.k{Nms.n23()}, (Li.eq.le(Li.Ev(Li.E.a{Li.E.v{1n}, Li.E.v{0n}}, [sh, k]), Li.Ev(Li.E.k{Nms.n23()}, [sh, k]), esh), Unit{}), {==})
  +top2 : Dg.Top(Nms.n23(), Q.times2(sh, g)) = (%esh : Dg.Top(_, Q.times2(sh, g)); Dg.top.times2(k, sh, g, top))
  (sh, (lsh, (top2, (Cm.allv.eq(v, g, k, sh, dv, top, eshc), Cm.alle.eq(v, g, e, k, sh, dv, de, top, eshc)))))

def norm.nz.num(+y: U32, +e: Nat, +g: Nat, hpos: {Vi.Abs(y) == y : U32},
  nm: Sigma<&2, &2, Nat, sh => K.P2(Li.Le(sh, Nms.n23()), K.P2(Dg.Top(Nms.n23(), Q.times2(sh, g)), K.P2({Cm.AllV(Vi.Abs(y)) == Gr.U(Q.times2(sh, g)) : U32}, {Cm.AllE(Vi.Abs(y)) == U32.sub(Gr.U(1n+e), Gr.U(sh)) : U32})))>) ->
  {U32.is_eq(Cm.AllV(y), 0) == False{} : Bool}:
  (+sh, r0) = nm
  (_, r1) = r0
  (+top2, r2) = r1
  (+ev, _) = r2
  %hpos : {U32.is_eq(Cm.AllV(_), 0) == False{} : Bool}
  %Equal.sym(U32, Cm.AllV(Vi.Abs(y)), Gr.U(Q.times2(sh, g)), ev) : {U32.is_eq(_, 0) == False{} : Bool}
  Equal.trans(Bool, U32.is_eq(Gr.U(Q.times2(sh, g)), 0), Nat.is_eq(Q.times2(sh, g), 0n), False{},
    Nu.eq(Q.times2(sh, g), 0n, Nu.small(Nms.n24(), Q.times2(sh, g), {==}, Dg.fits.of(Nms.n23(), Q.times2(sh, g), top2)), {==}), Vi.some.of(Q.times2(sh, g), top2))

def norm.nz.view(+y: U32, v: Vi.View<y>, hnan: {U32.is_lt(2139095040, y) == False{} : Bool}, hinf: {U32.is_eq(y, 2139095040) == False{} : Bool}, hz: {U32.is_eq(y, 0) == False{} : Bool}, hpos: {Vi.Abs(y) == y : U32}) ->
  {U32.is_eq(Cm.AllV(y), 0) == False{} : Bool}:
  match v:
    case Vi.View.zero{+s, +hy}:
      +y0 = Equal.trans(U32, y, Vi.Abs(y), 0, Equal.sym(U32, Vi.Abs(y), y, hpos), (%Equal.sym(U32, y, Ro.Sign(s), hy) : {Vi.Abs(_) == 0 : U32}; Cm.abs.zero(s)))
      K.ft({U32.is_eq(Cm.AllV(y), 0) == False{} : Bool}, (%y0 : {U32.is_eq(_, 0) == False{} : Bool}; hz))
    case Vi.View.inf{+s, +hy}:
      +yi = Equal.trans(U32, y, Vi.Abs(y), 2139095040, Equal.sym(U32, Vi.Abs(y), y, hpos), (%Equal.sym(U32, y, U32{Fi.Inf(s)}, hy) : {Vi.Abs(_) == 2139095040 : U32}; Cm.abs.inf(s)))
      K.ft({U32.is_eq(Cm.AllV(y), 0) == False{} : Bool}, (%yi : {U32.is_eq(_, 2139095040) == False{} : Bool}; hinf))
    case Vi.View.nan{_, _, +gt}:
      +lt = Cm.u32.gt.lt(y, 2139095040, (%hpos : {U32.cmp(_, 2139095040) == GT{} : Cmp}; gt))
      K.ft({U32.is_eq(Cm.AllV(y), 0) == False{} : Bool}, (%lt : {_ == False{} : Bool}; hnan))
    case Vi.View.number{_, +e, +g, Vi.Number{_, _, +fits, _, _, +some, _, _, Tuple{+dv, +de}, _}}:
      norm.nz.num(y, e, g, hpos, norm.of(Vi.Abs(y), e, g, dv, de, Cm.some.nz(Nms.n24(), g, fits, some)))

def norm.nz.from(+ax: U32, +ay: U32, hpos: {Vi.Abs(ay) == ay : U32}, h0: {U32.is_ne(Cm.Is.nan(ax, ay), 0) == False{} : Bool}, h1: {U32.is_ne(Cm.Is.inf(ax, ay), 0) == False{} : Bool}, h2: {U32.is_ne(Cm.Both.nz(ax, ay), 0) == True{} : Bool}) ->
  {U32.is_eq(Cm.AllV(ay), 0) == False{} : Bool}:
  +t0 = U32.or(U32.and(Me.Bit(U32.is_eq(ax, 2139095040)), Me.Bit(U32.is_eq(ay, 0))), U32.and(Me.Bit(U32.is_eq(ax, 0)), Me.Bit(U32.is_eq(ay, 2139095040))))
  +h0r = K.p2.snd({U32.is_lt(2139095040, ax) == False{} : Bool}, {U32.is_ne(U32.or(Me.Bit(U32.is_lt(2139095040, ay)), t0), 0) == False{} : Bool},
    or.eq.zero.b(U32.is_lt(2139095040, ax), U32.or(Me.Bit(U32.is_lt(2139095040, ay)), t0), h0))
  +hnan = K.p2.fst({U32.is_lt(2139095040, ay) == False{} : Bool}, {U32.is_ne(t0, 0) == False{} : Bool},
    or.eq.zero.b(U32.is_lt(2139095040, ay), t0, h0r))
  +h1r = K.p2.snd({U32.is_eq(ax, 2139095040) == False{} : Bool}, {U32.is_ne(Me.Bit(U32.is_eq(ay, 2139095040)), 0) == False{} : Bool},
    or.eq.zero.b(U32.is_eq(ax, 2139095040), Me.Bit(U32.is_eq(ay, 2139095040)), h1))
  +hinf = bit.ne.zero(U32.is_eq(ay, 2139095040), Cm.not.false(U32.is_eq(Me.Bit(U32.is_eq(ay, 2139095040)), 0), h1r))
  +hnz = K.p2.snd({U32.is_ne(ax, 0) == True{} : Bool}, {U32.is_ne(ay, 0) == True{} : Bool},
    and.ne.zero.b(U32.is_ne(ax, 0), U32.is_ne(ay, 0), h2))
  norm.nz.view(ay, Vi.view(ay), hnan, hinf, Cm.not.true(U32.is_eq(ay, 0), hnz), hpos)

# Run of Digits.div and Float.times (for div)
# -------------------------------------------

def run.next(+k: U32, +kn: Nat, -P: R.End() -> Data, +o: St.Frame, +m: Mm.Buffers, +c: Sh.Code,
  +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32,
  hshx: R.Is(Ma.Shl(Ma.X(), k), St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, O.Left(xl, kn)),
  hshf: R.Is(Ma.Shl(Ma.V(Ma.FM()), k), St.V(o, xl, xh, yl, yh, rl, O.Left(xl, kn), w, fs, fe, fm), m, O.Left(fm, kn)),
  +hb: {U32.is_eq(yl, 0) == False{} : Bool},
  next: P(R.Run(c, 0, 0, St.V(o, StepR(kn, xl, yl), xh, yl, yh, rl, O.Left(xl, kn), w, fs, fe, StepQ(kn, fm, xl, yl)), m))) ->
  P(R.Run(Ma.Digits.next(k, c), 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m)):
  +u1 = O.Left(xl, kn)
  +c2 = Ma.Let(Ma.XL(), Ma.Mod(Ma.V(Ma.U()), Ma.Y()), c)
  +c1 = Ma.Let(Ma.FM(), Ma.Add(Ma.Shl(Ma.V(Ma.FM()), k), Ma.Div(Ma.V(Ma.U()), Ma.Y())), c2)
  R.set(P, Ma.U(), Ma.Shl(Ma.X(), k), c1, 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, u1, hshx,
  R.set(P, Ma.FM(), Ma.Add(Ma.Shl(Ma.V(Ma.FM()), k), Ma.Div(Ma.V(Ma.U()), Ma.Y())), c2, 0, 0, St.V(o, xl, xh, yl, yh, rl, u1, w, fs, fe, fm), m, StepQ(kn, fm, xl, yl),
    R.bin(Sh.Bin.add{}, Ma.Shl(Ma.V(Ma.FM()), k), Ma.Div(Ma.V(Ma.U()), Ma.Y()), St.V(o, xl, xh, yl, yh, rl, u1, w, fs, fe, fm), m, O.Left(fm, kn), U32.div(u1, yl), StepQ(kn, fm, xl, yl), hshf,
      R.bin(Sh.Bin.div{}, Ma.V(Ma.U()), Ma.Y(), St.V(o, xl, xh, yl, yh, rl, u1, w, fs, fe, fm), m, u1, yl, U32.div(u1, yl), {==}, {==}, Wo.quot(u1, yl, hb)), {==}),
  R.set(P, Ma.XL(), Ma.Mod(Ma.V(Ma.U()), Ma.Y()), c, 0, 0, St.V(o, xl, xh, yl, yh, rl, u1, w, fs, fe, StepQ(kn, fm, xl, yl)), m, StepR(kn, xl, yl),
    R.bin(Sh.Bin.mod{}, Ma.V(Ma.U()), Ma.Y(), St.V(o, xl, xh, yl, yh, rl, u1, w, fs, fe, StepQ(kn, fm, xl, yl)), m, u1, yl, StepR(kn, xl, yl), {==}, {==}, Wo.rest(u1, yl, hb)),
  next)))

def run.digits.div(-P: R.End() -> Data, +o: St.Frame, +m: Mm.Buffers, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32,
  +hb: {U32.is_eq(yl, 0) == False{} : Bool},
  next: @+x5: U32 -> @+u5: U32 -> P(R.Run(Ma.End(), 0, 0, St.V(o, x5, xh, yl, yh, rl, u5, w, fs, DivFE(xh, yh), DivFM(xl, yl)), m))) ->
  P(R.Run(Ma.Digits.div(), 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m)):
  +cfin = Ma.Let(Ma.FM(), Ma.Join(Ma.V(Ma.FM()), Ma.Ne(Ma.X(), Ma.K(0))), Ma.Let(Ma.FE(), Ma.Add(Ma.Sub(Ma.XH(), Ma.YH()), Ma.K(132)), Ma.End()))
  +c4 = Ma.Digits.next(2, cfin)
  +c3 = Ma.Digits.next(8, c4)
  +c2 = Ma.Digits.next(8, c3)
  +c1 = Ma.Digits.next(8, c2)
  +fm1 = StepQ(0n, 0, xl, yl)
  +x1 = StepR(0n, xl, yl)
  +fm2 = StepQ(8n, fm1, x1, yl)
  +x2 = StepR(8n, x1, yl)
  +fm3 = StepQ(8n, fm2, x2, yl)
  +x3 = StepR(8n, x2, yl)
  +fm4 = StepQ(8n, fm3, x3, yl)
  +x4 = StepR(8n, x3, yl)
  +x5 = StepR(2n, x4, yl)
  run.next(0, 0n, P, o, m, c1, xl, xh, yl, yh, rl, u, w, fs, fe, 0, {==}, {==}, hb,
  run.next(8, 8n, P, o, m, c2, x1, xh, yl, yh, rl, O.Left(xl, 0n), w, fs, fe, fm1, {==}, {==}, hb,
  run.next(8, 8n, P, o, m, c3, x2, xh, yl, yh, rl, O.Left(x1, 8n), w, fs, fe, fm2, {==}, {==}, hb,
  run.next(8, 8n, P, o, m, c4, x3, xh, yl, yh, rl, O.Left(x2, 8n), w, fs, fe, fm3, {==}, {==}, hb,
  run.next(2, 2n, P, o, m, cfin, x4, xh, yl, yh, rl, O.Left(x3, 8n), w, fs, fe, fm4, {==}, {==}, hb,
  next(x5)(O.Left(x4, 2n)))))))

def code74.is(+o: St.Frame, +m: Mm.Buffers, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32, hc: {St.Frame.code(o) == 74 : U32}) ->
  R.Is(Ma.Eq(Ma.V(Ma.Code()), Ma.K(74)), St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, 1):
  %Equal.sym(U32, St.Frame.code(o), 74, hc) : {Some{Me.Bit(U32.is_eq(_, 74))} == Some{1} : Maybe<&2, U32>}
  {==}

def run(+o: St.Frame, +m: Mm.Buffers, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32, +r: U32,
  +hc: {St.Frame.code(o) == 74 : U32}, +e: {Div(xl, yl) == r : U32}) ->
  St.Ends(o, m, r, R.Run(Ma.Float.times(Ma.Eq(Ma.V(Ma.Code()), Ma.K(74))), 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m)):
  +ax = Vi.Abs(xl)
  +ay0 = Vi.Abs(yl)
  +ay = Swap(ay0)
  +sf = Cm.Sign.xor(xl, yl)
  +hpos = swap.abs.of(U32.is_eq(ay0, 0), U32.is_eq(ay0, 2139095040), yl, {==}, {==})
  Cm.times.start(o, m, xl, xh, yl, yh, rl, u, w, fs, fe, fm, r,
  R.set(e0 => St.Ends(o, m, r, e0), Ma.YL(),
    Ma.Pick(Ma.And(Ma.Eq(Ma.V(Ma.Code()), Ma.K(74)), Ma.Eq(Ma.Y(), Ma.K(0))), Ma.Inf(),
      Ma.Pick(Ma.And(Ma.Eq(Ma.V(Ma.Code()), Ma.K(74)), Ma.Eq(Ma.Y(), Ma.Inf())), Ma.K(0), Ma.Y())),
    Cm.C.times.if.nan(), 0, 0, St.V(o, ax, xh, ay0, yh, rl, u, w, sf, fe, fm), m, ay,
    R.pick(Ma.And(Ma.Eq(Ma.V(Ma.Code()), Ma.K(74)), Ma.Eq(Ma.Y(), Ma.K(0))), Ma.Inf(),
      Ma.Pick(Ma.And(Ma.Eq(Ma.V(Ma.Code()), Ma.K(74)), Ma.Eq(Ma.Y(), Ma.Inf())), Ma.K(0), Ma.Y()),
      St.V(o, ax, xh, ay0, yh, rl, u, w, sf, fe, fm), m, U32.and(1, Me.Bit(U32.is_eq(ay0, 0))), 2139095040, Me.Pick(U32.and(1, Me.Bit(U32.is_eq(ay0, 2139095040))), 0, ay0),
      R.bin(Sh.Bin.and{}, Ma.Eq(Ma.V(Ma.Code()), Ma.K(74)), Ma.Eq(Ma.Y(), Ma.K(0)), St.V(o, ax, xh, ay0, yh, rl, u, w, sf, fe, fm), m, 1, Me.Bit(U32.is_eq(ay0, 0)), U32.and(1, Me.Bit(U32.is_eq(ay0, 0))),
        code74.is(o, m, ax, xh, ay0, yh, rl, u, w, sf, fe, fm, hc), {==}, {==}), {==},
      R.pick(Ma.And(Ma.Eq(Ma.V(Ma.Code()), Ma.K(74)), Ma.Eq(Ma.Y(), Ma.Inf())), Ma.K(0), Ma.Y(),
        St.V(o, ax, xh, ay0, yh, rl, u, w, sf, fe, fm), m, U32.and(1, Me.Bit(U32.is_eq(ay0, 2139095040))), 0, ay0,
        R.bin(Sh.Bin.and{}, Ma.Eq(Ma.V(Ma.Code()), Ma.K(74)), Ma.Eq(Ma.Y(), Ma.Inf()), St.V(o, ax, xh, ay0, yh, rl, u, w, sf, fe, fm), m, 1, Me.Bit(U32.is_eq(ay0, 2139095040)), U32.and(1, Me.Bit(U32.is_eq(ay0, 2139095040))),
          code74.is(o, m, ax, xh, ay0, yh, rl, u, w, sf, fe, fm, hc), {==}, {==}), {==}, {==})),
    St.with.yl(e0 => St.Ends(o, m, r, e0), o, ax, xh, ay0, yh, rl, u, w, sf, fe, fm, ay, m, Cm.C.times.if.nan(),
      Cm.run.times.core(o, m, ax, xh, ay, yh, rl, u, w, sf, fe, fm, Div.num(xl, yl), r, e,
      +y0 => +y1 => +y2 => +ed =>
        R.if.yes(e3 => St.Ends(o, m, r, R.Then(R.Then(R.Then(e3, Ma.End(), 0, 0), Ma.End(), 0, 0), Ma.End(), 0, 0)),
          Ma.Eq(Ma.V(Ma.Code()), Ma.K(74)), Ma.Digits.div(), Ma.Digits.mul(), Ma.Float.round(), 0, 0,
          St.V(o, Cm.AllV(ax), Cm.AllE(ax), Cm.AllV(ay), Cm.AllE(ay), rl, Cm.Shift24(ay), w, sf, fe, fm), m, 1,
          code74.is(o, m, Cm.AllV(ax), Cm.AllE(ax), Cm.AllV(ay), Cm.AllE(ay), rl, Cm.Shift24(ay), w, sf, fe, fm, hc), {==},
        run.digits.div(e4 => St.Ends(o, m, r, R.Then(R.Then(R.Then(R.Then(e4, Ma.Float.round(), 0, 0), Ma.End(), 0, 0), Ma.End(), 0, 0), Ma.End(), 0, 0)),
          o, m, Cm.AllV(ax), Cm.AllE(ax), Cm.AllV(ay), Cm.AllE(ay), rl, Cm.Shift24(ay), w, sf, fe, fm, norm.nz.from(ax, ay, hpos, y0, y1, y2), +x5 => +u5 =>
        St.after(e4 => St.Ends(o, m, r, R.Then(R.Then(R.Then(e4, Ma.End(), 0, 0), Ma.End(), 0, 0), Ma.End(), 0, 0)),
          o, m, r, R.Run(Ma.Float.round(), 0, 0, St.V(o, x5, Cm.AllE(ax), Cm.AllV(ay), Cm.AllE(ay), rl, u5, w, sf, DivFE(Cm.AllE(ax), Cm.AllE(ay)), DivFM(Cm.AllV(ax), Cm.AllV(ay))), m),
          Rr.round(o, m, x5, Cm.AllE(ax), Cm.AllV(ay), Cm.AllE(ay), rl, u5, w, sf, DivFE(Cm.AllE(ax), Cm.AllE(ay)), DivFM(Cm.AllV(ax), Cm.AllV(ay)), r, ed),
          +xl2 => +xh2 => +yl2 => +yh2 => +u2 => +w2 => +fs2 => +fe2 => +fm2 =>
            St.ends(o, m, xl2, xh2, yl2, yh2, r, u2, w2, fs2, fe2, fm2, r, {==}))))))))

# Division arithmetic on Nat
# --------------------------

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

def step.eq(-R: Data, +n: Nat, +fm: Nat, +x: Nat, +a: Nat, +c: Nat, +k: Nat, +ln: Li.Le(n, 8n), +fb: Ne.Fits(Nms.n24(), 1n+c), +fx: Ne.Fits(Nms.n24(), x),
  +hinv: Dg.Eq(Q.times2(k, a), Nat.add(Nat.mul(fm, 1n+c), x)),
  go: @+i: Dg.Eq(Q.times2(Nat.add(k, n), a), Nat.add(Nat.mul(Nat.add(Q.times2(n, fm), Nat.div(Q.times2(n, x), 1n+c)), 1n+c), Nat.mod(Q.times2(n, x), 1n+c))) ->
      @+h: Li.Le(Nat.mod(Q.times2(n, x), 1n+c), c) ->
      @+f: Ne.Fits(Nms.n24(), Nat.mod(Q.times2(n, x), 1n+c)) ->
      @+eq: {StepQ(n, Gr.U(fm), Gr.U(x), Gr.U(1n+c)) == Gr.U(Nat.add(Q.times2(n, fm), Nat.div(Q.times2(n, x), 1n+c))) : U32} ->
      @+er: {StepR(n, Gr.U(x), Gr.U(1n+c)) == Gr.U(Nat.mod(Q.times2(n, x), 1n+c)) : U32} -> R) -> R:
  +nx = Q.times2(n, x)
  +fnx = Nu.small(Nat.add(n, Nms.n24()), nx, Li.le([n], [Li.Two{Li.E.v{0n}, Li.E.k{8n}}], Li.E.a{Li.E.v{0n}, Li.E.k{Nms.n24()}}, Li.E.k{Nms.n32()}, (ln, Unit{}), {==}), D.fits.times2(n, Nms.n24(), x, fx))
  +fb32 = Nu.small(Nms.n24(), 1n+c, {==}, fb)
  +qd = Nat.div(nx, 1n+c)
  +rd = Nat.mod(nx, 1n+c)
  +dis = Dv.divmod.is(nx, c)
  +ed = K.p2.fst(Dg.Eq(nx, Nat.add(Nat.mul(qd, 1n+c), rd)), Li.Le(rd, c), dis)
  +hrd = K.p2.snd(Dg.Eq(nx, Nat.add(Nat.mul(qd, 1n+c), rd)), Li.Le(rd, c), dis)
  +frd = N.fits.le(Nms.n24(), rd, 1n+c, Li.le([rd, c], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, (hrd, Unit{}), {==}), fb)
  +einv : Dg.Eq(Q.times2(Nat.add(k, n), a), Nat.add(Nat.mul(Nat.add(Q.times2(n, fm), qd), 1n+c), rd)) =
    (%Equal.sym(Nat, Q.times2(Nat.add(k, n), a), Q.times2(n, Q.times2(k, a)), Dg.times2.add(k, n, a)) : Dg.Eq(_, Nat.add(Nat.mul(Nat.add(Q.times2(n, fm), qd), 1n+c), rd));
     %Equal.sym(Nat, Q.times2(k, a), Nat.add(Nat.mul(fm, 1n+c), x), hinv) : Dg.Eq(Q.times2(n, _), Nat.add(Nat.mul(Nat.add(Q.times2(n, fm), qd), 1n+c), rd));
     %Equal.sym(Nat, Q.times2(n, Nat.add(Nat.mul(fm, 1n+c), x)), Nat.add(Q.times2(n, Nat.mul(fm, 1n+c)), nx), Cl.times2.sum(n, Nat.mul(fm, 1n+c), x)) : Dg.Eq(_, Nat.add(Nat.mul(Nat.add(Q.times2(n, fm), qd), 1n+c), rd));
     %Cm.mul.times2.l(n, fm, 1n+c) : Dg.Eq(Nat.add(_, nx), Nat.add(Nat.mul(Nat.add(Q.times2(n, fm), qd), 1n+c), rd));
     %Equal.sym(Nat, nx, Nat.add(Nat.mul(qd, 1n+c), rd), ed) : Dg.Eq(Nat.add(Nat.mul(Q.times2(n, fm), 1n+c), _), Nat.add(Nat.mul(Nat.add(Q.times2(n, fm), qd), 1n+c), rd));
     %Equal.sym(Nat, Nat.mul(Nat.add(Q.times2(n, fm), qd), 1n+c), Nat.add(Nat.mul(Q.times2(n, fm), 1n+c), Nat.mul(qd, 1n+c)), Li.mul.add.l(Q.times2(n, fm), qd, 1n+c)) : Dg.Eq(Nat.add(Nat.mul(Q.times2(n, fm), 1n+c), Nat.add(Nat.mul(qd, 1n+c), rd)), Nat.add(_, rd));
     Li.eq([Nat.mul(Q.times2(n, fm), 1n+c), Nat.mul(qd, 1n+c), rd], [], Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}}, Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.v{2n}}, Unit{}, {==}, {==}))
  +eqq : {StepQ(n, Gr.U(fm), Gr.U(x), Gr.U(1n+c)) == Gr.U(Nat.add(Q.times2(n, fm), qd)) : U32} =
    (%Equal.sym(U32, O.Left(Gr.U(fm), n), Gr.U(Q.times2(n, fm)), Nu.left(n, fm)) : {U32.add(_, U32.div(O.Left(Gr.U(x), n), Gr.U(1n+c))) == Gr.U(Nat.add(Q.times2(n, fm), qd)) : U32};
     %Equal.sym(U32, O.Left(Gr.U(x), n), Gr.U(nx), Nu.left(n, x)) : {U32.add(Gr.U(Q.times2(n, fm)), U32.div(_, Gr.U(1n+c))) == Gr.U(Nat.add(Q.times2(n, fm), qd)) : U32};
     %Equal.sym(U32, U32.div(Gr.U(nx), Gr.U(1n+c)), Gr.U(qd), u32.div.gr(nx, 1n+c, fnx, fb32)) : {U32.add(Gr.U(Q.times2(n, fm)), _) == Gr.U(Nat.add(Q.times2(n, fm), qd)) : U32};
     Equal.sym(U32, Gr.U(Nat.add(Q.times2(n, fm), qd)), U32.add(Gr.U(Q.times2(n, fm)), Gr.U(qd)), Gr.nat(Q.times2(n, fm), qd)))
  +eqr : {StepR(n, Gr.U(x), Gr.U(1n+c)) == Gr.U(rd) : U32} =
    (%Equal.sym(U32, O.Left(Gr.U(x), n), Gr.U(nx), Nu.left(n, x)) : {U32.mod(_, Gr.U(1n+c)) == Gr.U(rd) : U32};
     u32.mod.gr(nx, 1n+c, fnx, fb32))
  go(einv, hrd, frd, eqq, eqr)

def Sum(ks: List<&2, Nat>) -> Nat:
  match ks:
    case Nil{}: 0n
    case Con{k, rest}: Nat.add(k, Sum(rest))

def Le8(ks: List<&2, Nat>) -> Data:
  match ks:
    case Nil{}: Unit
    case Con{k, rest}: K.P2(Li.Le(k, 8n), Le8(rest))

def div.fm.loop(ks: List<&2, Nat>, +fm: Nat, +x: Nat, +a: Nat, +c: Nat, +k: Nat, +ufm: U32, +ux: U32,
  lks: Le8(ks), +fb: Ne.Fits(Nms.n24(), 1n+c), +fx: Ne.Fits(Nms.n24(), x), +hr: Li.Le(x, c),
  +hinv: Dg.Eq(Q.times2(k, a), Nat.add(Nat.mul(fm, 1n+c), x)),
  +efm: {ufm == Gr.U(fm) : U32}, +ex: {ux == Gr.U(x) : U32}) ->
  {DivFM.loop(ks, ufm, ux, Gr.U(1n+c)) == Gr.U(Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Q.times2(Nat.add(k, Sum(ks)), a), 1n+c), 0n)), Nat.div(Q.times2(Nat.add(k, Sum(ks)), a), 1n+c))) : U32}:
  match ks lks:
    case Nil{} _:
      +dm = Dv.divmod.of(Q.times2(k, a), fm, c, x, (hinv, hr))
      %Equal.sym(Nat, Nat.add(k, 0n), k, K.add.zero(k)) : {U32.or(ufm, Me.Bit(U32.is_ne(ux, 0))) == Gr.U(Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Q.times2(_, a), 1n+c), 0n)), Nat.div(Q.times2(_, a), 1n+c))) : U32}
      %Equal.sym(U32, ufm, Gr.U(fm), efm) : {U32.or(_, Me.Bit(U32.is_ne(ux, 0))) == Gr.U(Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Q.times2(k, a), 1n+c), 0n)), Nat.div(Q.times2(k, a), 1n+c))) : U32}
      %Equal.sym(U32, ux, Gr.U(x), ex) : {U32.or(Gr.U(fm), Me.Bit(U32.is_ne(_, 0))) == Gr.U(Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Q.times2(k, a), 1n+c), 0n)), Nat.div(Q.times2(k, a), 1n+c))) : U32}
      %Equal.sym(Bool, U32.is_eq(Gr.U(x), 0), Nat.is_eq(x, 0n), Nu.eq(x, 0n, Nu.small(Nms.n24(), x, {==}, fx), {==})) :
        {U32.or(Gr.U(fm), Me.Bit(Bool.not(_))) == Gr.U(Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Q.times2(k, a), 1n+c), 0n)), Nat.div(Q.times2(k, a), 1n+c))) : U32}
      %Equal.sym(Nat, Nat.div(Q.times2(k, a), 1n+c), fm, K.p2.fst(Dg.Eq(Nat.div(Q.times2(k, a), 1n+c), fm), Dg.Eq(Nat.mod(Q.times2(k, a), 1n+c), x), dm)) :
        {U32.or(Gr.U(fm), Me.Bit(Bool.not(Nat.is_eq(x, 0n)))) == Gr.U(Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Q.times2(k, a), 1n+c), 0n)), _)) : U32}
      %Equal.sym(Nat, Nat.mod(Q.times2(k, a), 1n+c), x, K.p2.snd(Dg.Eq(Nat.div(Q.times2(k, a), 1n+c), fm), Dg.Eq(Nat.mod(Q.times2(k, a), 1n+c), x), dm)) :
        {U32.or(Gr.U(fm), Me.Bit(Bool.not(Nat.is_eq(x, 0n)))) == Gr.U(Dg.Jam(Bool.not(Nat.is_eq(_, 0n)), fm)) : U32}
      Ro.or.bit(Bool.not(Nat.is_eq(x, 0n)), fm)
    case Con{+n, +rest} Tuple{+ln, +lrest}:
      +q1 = Nat.add(Q.times2(n, fm), Nat.div(Q.times2(n, x), 1n+c))
      +r1 = Nat.mod(Q.times2(n, x), 1n+c)
      %K.add.assoc(k, n, Sum(rest)) : {DivFM.loop(rest, StepQ(n, ufm, ux, Gr.U(1n+c)), StepR(n, ux, Gr.U(1n+c)), Gr.U(1n+c)) == Gr.U(Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Q.times2(_, a), 1n+c), 0n)), Nat.div(Q.times2(_, a), 1n+c))) : U32}
      step.eq({DivFM.loop(rest, StepQ(n, ufm, ux, Gr.U(1n+c)), StepR(n, ux, Gr.U(1n+c)), Gr.U(1n+c)) == Gr.U(Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Q.times2(Nat.add(Nat.add(k, n), Sum(rest)), a), 1n+c), 0n)), Nat.div(Q.times2(Nat.add(Nat.add(k, n), Sum(rest)), a), 1n+c))) : U32},
        n, fm, x, a, c, k, ln, fb, fx, hinv,
        +i1 => +hr1 => +fr1 => +eq1 => +er1 =>
          +eqf : {StepQ(n, ufm, ux, Gr.U(1n+c)) == Gr.U(q1) : U32} = (%Equal.sym(U32, ufm, Gr.U(fm), efm) : {StepQ(n, _, ux, Gr.U(1n+c)) == Gr.U(q1) : U32}; %Equal.sym(U32, ux, Gr.U(x), ex) : {StepQ(n, Gr.U(fm), _, Gr.U(1n+c)) == Gr.U(q1) : U32}; eq1)
          +erf : {StepR(n, ux, Gr.U(1n+c)) == Gr.U(r1) : U32} = (%Equal.sym(U32, ux, Gr.U(x), ex) : {StepR(n, _, Gr.U(1n+c)) == Gr.U(r1) : U32}; er1)
          div.fm.loop(rest, q1, r1, a, c, Nat.add(k, n), StepQ(n, ufm, ux, Gr.U(1n+c)), StepR(n, ux, Gr.U(1n+c)), lrest, fb, fr1, hr1, i1, eqf, erf))

def div.fm.eq(+a: Nat, +c: Nat, +fa: Ne.Fits(Nms.n24(), a), +fb: Ne.Fits(Nms.n24(), 1n+c)) ->
  {DivFM(Gr.U(a), Gr.U(1n+c)) == Gr.U(Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Q.times2(Nms.n26(), a), 1n+c), 0n)), Nat.div(Q.times2(Nms.n26(), a), 1n+c))) : U32}:
  step.eq({DivFM(Gr.U(a), Gr.U(1n+c)) == Gr.U(Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Q.times2(Nms.n26(), a), 1n+c), 0n)), Nat.div(Q.times2(Nms.n26(), a), 1n+c))) : U32},
    0n, 0n, a, a, c, 0n, {==}, fb, fa, {==},
    +i1 => +hr1 => +fr1 => +eq1 => +er1 =>
      div.fm.loop([8n, 8n, 8n, 2n], Nat.div(a, 1n+c), Nat.mod(a, 1n+c), a, c, 0n, StepQ(0n, 0, Gr.U(a), Gr.U(1n+c)), StepR(0n, Gr.U(a), Gr.U(1n+c)),
        ({==}, ({==}, ({==}, ({==}, Unit{})))), fb, fr1, hr1, i1, eq1, er1))

# Scaling, losing bits, and quotient bounds
# -----------------------------------------

def times2.lt(k: Nat, +a: Nat, +b: Nat, h: Li.Le(1n+a, b)) -> Li.Le(1n+Q.times2(k, a), Q.times2(k, b)):
  match k:
    case 0n: h
    case 1n++p:
      +ih = times2.lt(p, a, b, h)
      %Q.times2.out(p, a) : Li.Le(1n+_, Q.times2(1n+p, b))
      %Q.times2.out(p, b) : Li.Le(1n+Nat.double(Q.times2(p, a)), _)
      Li.le([Q.times2(p, a), Q.times2(p, b)], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.d{Li.E.v{0n}}}, Li.E.d{Li.E.v{1n}}, (ih, (ih, Unit{})), {==})

def times2.le(k: Nat, +a: Nat, +b: Nat, h: Li.Le(a, b)) -> Li.Le(Q.times2(k, a), Q.times2(k, b)):
  match k:
    case 0n: h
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
  +ed = Dv.top.pred(k, c)
  +e1 : Dg.Eq(Q.times2(k, a), Nat.add(Nat.mul(q, 1n+d), Q.times2(k, r))) =
    (%Equal.sym(Nat, a, Nat.add(Nat.mul(q, 1n+c), r), ea) : Dg.Eq(Q.times2(k, _), Nat.add(Nat.mul(q, 1n+d), Q.times2(k, r)));
     %Equal.sym(Nat, Q.times2(k, Nat.add(Nat.mul(q, 1n+c), r)), Nat.add(Q.times2(k, Nat.mul(q, 1n+c)), Q.times2(k, r)), Cl.times2.sum(k, Nat.mul(q, 1n+c), r)) : Dg.Eq(_, Nat.add(Nat.mul(q, 1n+d), Q.times2(k, r)));
     %Cm.mul.times2.r(k, q, 1n+c) : Dg.Eq(Nat.add(_, Q.times2(k, r)), Nat.add(Nat.mul(q, 1n+d), Q.times2(k, r)));
     Equal.cong(Nat, Nat, x => Nat.add(Nat.mul(q, x), Q.times2(k, r)), Q.times2(k, 1n+c), 1n+d, ed))
  +hr2 : Li.Le(Q.times2(k, r), d) = (%ed : Li.Le(1n+Q.times2(k, r), _); times2.lt(k, r, 1n+c, hr))
  %Equal.sym(Nat, Q.times2(k, 1n+c), 1n+d, ed) : K.P2(Dg.Eq(Nat.div(Q.times2(k, a), _), q), Dg.Eq(Nat.mod(Q.times2(k, a), _), Q.times2(k, r)))
  Dv.divmod.of(Q.times2(k, a), q, d, Q.times2(k, r), (e1, hr2))

def dbl.ge.one(r: Nat, +c: Nat, h: Li.Le(1n+c, Nat.double(r))) -> Li.Le(1n, r):
  match r:
    case 0n: K.ff(Li.Le(1n, 0n), h)
    case 1n+p: K.le.of_zero(p)

def lose.div.if(ge: Bool, +a: Nat, +c: Nat, +q: Nat, +r: Nat, +ea: Dg.Eq(a, Nat.add(Nat.mul(q, 1n+c), r)), +hr: Li.Le(r, c),
  +ege: {Nat.is_le(1n+c, Nat.double(r)) == ge : Bool}) ->
  Dg.Eq(Dg.Lose(1n, Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Nat.double(a), 1n+c), 0n)), Nat.div(Nat.double(a), 1n+c))), Dg.Jam(Bool.not(Nat.is_eq(r, 0n)), q)):
  match ge:
    case False{}:
      +e2 : Dg.Eq(Nat.double(a), Nat.add(Nat.mul(Nat.double(q), 1n+c), Nat.double(r))) =
        (%Equal.sym(Nat, a, Nat.add(Nat.mul(q, 1n+c), r), ea) : Dg.Eq(Nat.double(_), Nat.add(Nat.mul(Nat.double(q), 1n+c), Nat.double(r)));
         %Equal.sym(Nat, Nat.mul(Nat.double(q), 1n+c), Nat.double(Nat.mul(q, 1n+c)), Su.mul.even(q, 1n+c)) : Dg.Eq(Nat.double(Nat.add(Nat.mul(q, 1n+c), r)), Nat.add(_, Nat.double(r)));
         D.double.add(Nat.mul(q, 1n+c), r))
      +dm = Dv.divmod.of(Nat.double(a), Nat.double(q), c, Nat.double(r), (e2, Dv.le.less(c, Nat.double(r), ege)))
      %Equal.sym(Nat, Nat.div(Nat.double(a), 1n+c), Nat.double(q), K.p2.fst(Dg.Eq(Nat.div(Nat.double(a), 1n+c), Nat.double(q)), Dg.Eq(Nat.mod(Nat.double(a), 1n+c), Nat.double(r)), dm)) : Dg.Eq(Dg.Lose(1n, Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Nat.double(a), 1n+c), 0n)), _)), Dg.Jam(Bool.not(Nat.is_eq(r, 0n)), q))
      %Equal.sym(Nat, Nat.mod(Nat.double(a), 1n+c), Nat.double(r), K.p2.snd(Dg.Eq(Nat.div(Nat.double(a), 1n+c), Nat.double(q)), Dg.Eq(Nat.mod(Nat.double(a), 1n+c), Nat.double(r)), dm)) : Dg.Eq(Dg.Lose(1n, Dg.Jam(Bool.not(Nat.is_eq(_, 0n)), Nat.double(q))), Dg.Jam(Bool.not(Nat.is_eq(r, 0n)), q))
      %Equal.sym(Bool, Nat.is_eq(Nat.double(r), 0n), Nat.is_eq(r, 0n), Cm.eq.double.zero(r)) : Dg.Eq(Dg.Lose(1n, Dg.Jam(Bool.not(_), Nat.double(q))), Dg.Jam(Bool.not(Nat.is_eq(r, 0n)), q))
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
      +e2 : Dg.Eq(Nat.double(a), Nat.add(Nat.mul(1n+Nat.double(q), 1n+c), r2)) =
        (%Equal.sym(Nat, a, Nat.add(Nat.mul(q, 1n+c), r), ea) : Dg.Eq(Nat.double(_), Nat.add(Nat.mul(1n+Nat.double(q), 1n+c), r2));
         %Equal.sym(Nat, Nat.double(Nat.add(Nat.mul(q, 1n+c), r)), Nat.add(Nat.double(Nat.mul(q, 1n+c)), Nat.double(r)), D.double.add(Nat.mul(q, 1n+c), r)) : Dg.Eq(_, Nat.add(Nat.mul(1n+Nat.double(q), 1n+c), r2));
         %Su.mul.even(q, 1n+c) : Dg.Eq(Nat.add(_, Nat.double(r)), Nat.add(Nat.mul(1n+Nat.double(q), 1n+c), r2));
         Li.eq([Nat.mul(Nat.double(q), 1n+c), r, c, r2], [Li.Two{Li.E.d{Li.E.v{1n}}, Li.E.a{Li.E.a{Li.E.k{1n}, Li.E.v{2n}}, Li.E.v{3n}}}], Li.E.a{Li.E.v{0n}, Li.E.d{Li.E.v{1n}}}, Li.E.a{Li.E.a{Li.E.a{Li.E.k{1n}, Li.E.v{2n}}, Li.E.v{0n}}, Li.E.v{3n}}, (Li.flip(Li.E.a{Li.E.a{Li.E.k{1n}, Li.E.v{2n}}, Li.E.v{3n}}, Li.E.d{Li.E.v{1n}}, [Nat.mul(Nat.double(q), 1n+c), r, c, r2], es), Unit{}), {==}, {==}))
      +hr2 = Li.le([r2, c, r], [Li.Two{Li.E.v{2n}, Li.E.v{1n}}, Li.Two{Li.E.v{2n}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{0n}}, Li.E.d{Li.E.v{2n}}}], Li.E.v{0n}, Li.E.v{1n}, (hr, (hr, (Li.eq.le(Li.Ev(Li.E.a{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{0n}}, [r2, c, r]), Li.Ev(Li.E.d{Li.E.v{2n}}, [r2, c, r]), es), Unit{}))), {==})
      +dm = Dv.divmod.of(Nat.double(a), 1n+Nat.double(q), c, r2, (e2, hr2))
      +b2 = Bool.not(Nat.is_eq(r2, 0n))
      %Equal.sym(Nat, Nat.div(Nat.double(a), 1n+c), 1n+Nat.double(q), K.p2.fst(Dg.Eq(Nat.div(Nat.double(a), 1n+c), 1n+Nat.double(q)), Dg.Eq(Nat.mod(Nat.double(a), 1n+c), r2), dm)) : Dg.Eq(Dg.Lose(1n, Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Nat.double(a), 1n+c), 0n)), _)), Dg.Jam(Bool.not(Nat.is_eq(r, 0n)), q))
      %Equal.sym(Nat, Nat.mod(Nat.double(a), 1n+c), r2, K.p2.snd(Dg.Eq(Nat.div(Nat.double(a), 1n+c), 1n+Nat.double(q)), Dg.Eq(Nat.mod(Nat.double(a), 1n+c), r2), dm)) : Dg.Eq(Dg.Lose(1n, Dg.Jam(Bool.not(Nat.is_eq(_, 0n)), 1n+Nat.double(q))), Dg.Jam(Bool.not(Nat.is_eq(r, 0n)), q))
      %Equal.sym(Bool, Nat.is_eq(r, 0n), False{}, Vi.is.zero.no(r, dbl.ge.one(r, c, ege))) : Dg.Eq(Dg.Lose(1n, Dg.Jam(b2, 1n+Nat.double(q))), Dg.Jam(Bool.not(_), q))
      %Equal.sym(Bool, Q.odd(Dg.Jam(b2, 1n+Nat.double(q))), Bool.or(b2, Q.odd(1n+Nat.double(q))), Dg.jam.odd(b2, 1n+Nat.double(q))) : Dg.Eq(Dg.Jam(_, Q.half(Dg.Jam(b2, 1n+Nat.double(q)))), Dg.Jam(True{}, q))
      %Equal.sym(Bool, Q.odd(1n+Nat.double(q)), True{}, Dg.odd.more(q)) : Dg.Eq(Dg.Jam(Bool.or(b2, _), Q.half(Dg.Jam(b2, 1n+Nat.double(q)))), Dg.Jam(True{}, q))
      %Equal.sym(Bool, Bool.or(b2, True{}), True{}, K.or.t(b2)) : Dg.Eq(Dg.Jam(_, Q.half(Dg.Jam(b2, 1n+Nat.double(q)))), Dg.Jam(True{}, q))
      %Equal.sym(Nat, Q.half(Dg.Jam(b2, 1n+Nat.double(q))), Q.half(1n+Nat.double(q)), Dg.half.jam(b2, 1n+Nat.double(q))) : Dg.Eq(Dg.Jam(True{}, _), Dg.Jam(True{}, q))
      %Equal.sym(Nat, Q.half(1n+Nat.double(q)), q, Q.bit.half(True{}, q)) : Dg.Eq(Dg.Jam(True{}, _), Dg.Jam(True{}, q))
      {==}

def lose.div(k: Nat, +a: Nat, +c: Nat) ->
  Dg.Eq(Dg.Lose(k, Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Q.times2(k, a), 1n+c), 0n)), Nat.div(Q.times2(k, a), 1n+c))),
        Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(a, 1n+c), 0n)), Nat.div(a, 1n+c))):
  match k:
    case 0n: {==}
    case 1n++p:
      +pa = Q.times2(p, a)
      +dis = Dv.divmod.is(pa, c)
      +one = lose.div.if(Nat.is_le(1n+c, Nat.double(Nat.mod(pa, 1n+c))), pa, c, Nat.div(pa, 1n+c), Nat.mod(pa, 1n+c),
        K.p2.fst(Dg.Eq(pa, Nat.add(Nat.mul(Nat.div(pa, 1n+c), 1n+c), Nat.mod(pa, 1n+c))), Li.Le(Nat.mod(pa, 1n+c), c), dis),
        K.p2.snd(Dg.Eq(pa, Nat.add(Nat.mul(Nat.div(pa, 1n+c), 1n+c), Nat.mod(pa, 1n+c))), Li.Le(Nat.mod(pa, 1n+c), c), dis), {==})
      %Q.times2.out(p, a) : Dg.Eq(Dg.Lose(1n+p, Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(_, 1n+c), 0n)), Nat.div(_, 1n+c))), Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(a, 1n+c), 0n)), Nat.div(a, 1n+c)))
      %Equal.sym(Nat, Dg.Lose(Nat.add(1n, p), Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Nat.double(pa), 1n+c), 0n)), Nat.div(Nat.double(pa), 1n+c))),
        Dg.Lose(p, Dg.Lose(1n, Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Nat.double(pa), 1n+c), 0n)), Nat.div(Nat.double(pa), 1n+c)))),
        Dg.lose.add(1n, p, Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Nat.double(pa), 1n+c), 0n)), Nat.div(Nat.double(pa), 1n+c)))) :
        Dg.Eq(_, Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(a, 1n+c), 0n)), Nat.div(a, 1n+c)))
      %Equal.sym(Nat, Dg.Lose(1n, Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Nat.double(pa), 1n+c), 0n)), Nat.div(Nat.double(pa), 1n+c))),
        Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(pa, 1n+c), 0n)), Nat.div(pa, 1n+c)), one) : Dg.Eq(Dg.Lose(p, _), Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(a, 1n+c), 0n)), Nat.div(a, 1n+c)))
      lose.div(p, a, c)

def dbl.le.bit(b: Bool, +x: Nat, +y: Nat, +h: Li.Le(x, y)) -> Li.Le(Nat.double(x), Q.bit(b, y)):
  match b:
    case False{}: Li.le([x, y], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.v{0n}, Li.E.v{1n}}], Li.E.d{Li.E.v{0n}}, Li.E.d{Li.E.v{1n}}, (h, (h, Unit{})), {==})
    case True{}: Li.le([x, y], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.v{0n}, Li.E.v{1n}}], Li.E.d{Li.E.v{0n}}, Li.E.a{Li.E.k{1n}, Li.E.d{Li.E.v{1n}}}, (h, (h, Unit{})), {==})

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
    case 0n: {==}
    case 1n++p:
      %Equal.sym(Nat, Nat.mul(p, b1), p, mul.one.r(p, b1, hb1)) : Dg.Eq(Nat.add(b1, _), 1n+p)
      %hb1 : Dg.Eq(Nat.add(_, p), 1n+p)
      {==}

def fits.lt.pow(+k: Nat, +n: Nat, +b1: Nat, +hb1: Dg.Eq(1n, b1), +h: Ne.Fits(k, n)) -> Li.Le(1n+n, Q.times2(k, b1)):
  %mul.one.r(1n+n, b1, hb1) : Li.Le(_, Q.times2(k, b1))
  Su.mul.le(k, n, b1, h)

def mul.le.l(a: Nat, +x: Nat, +y: Nat, +h: Li.Le(x, y)) -> Li.Le(Nat.mul(a, x), Nat.mul(a, y)):
  match a:
    case 0n: {==}
    case 1n++p:
      +ih = mul.le.l(p, x, y, h)
      Li.le([x, Nat.mul(p, x), y, Nat.mul(p, y)], [Li.Two{Li.E.v{0n}, Li.E.v{2n}}, Li.Two{Li.E.v{1n}, Li.E.v{3n}}], Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.a{Li.E.v{2n}, Li.E.v{3n}}, (h, (ih, Unit{})), {==})

def dbl.lt.cancel(a: Nat, b: Nat, h: Li.Le(1n+Nat.double(a), Nat.double(b))) -> Li.Le(1n+a, b):
  match a b:
    case 0n 0n: K.ff(Li.Le(1n, 0n), h)
    case 0n 1n+q: K.le.of_zero(q)
    case 1n+_ 0n: K.ff(Li.Le(1n+a, 0n), h)
    case 1n+p 1n+q: dbl.lt.cancel(p, q, h)

def times2.lt.cancel(k: Nat, +a: Nat, +b: Nat, h: Li.Le(1n+Q.times2(k, a), Q.times2(k, b))) -> Li.Le(1n+a, b):
  match k:
    case 0n: h
    case 1n++p:
      +h1 : Li.Le(1n+Nat.double(Q.times2(p, a)), Nat.double(Q.times2(p, b))) =
        (%Equal.sym(Nat, Nat.double(Q.times2(p, a)), Q.times2(1n+p, a), Q.times2.out(p, a)) : Li.Le(1n+_, Nat.double(Q.times2(p, b)));
         %Equal.sym(Nat, Nat.double(Q.times2(p, b)), Q.times2(1n+p, b), Q.times2.out(p, b)) : Li.Le(1n+Q.times2(1n+p, a), _); h)
      times2.lt.cancel(p, a, b, dbl.lt.cancel(Q.times2(p, a), Q.times2(p, b), h1))

def halved.lt(k: Nat, +n: Nat, +m: Nat, h: Li.Le(1n+n, Q.times2(k, m))) -> Li.Le(1n+Q.halved(k, n), m):
  match k:
    case 0n: h
    case 1n++p:
      +h1 : Li.Le(1n+n, Nat.double(Q.times2(p, m))) = (%Equal.sym(Nat, Nat.double(Q.times2(p, m)), Q.times2(1n+p, m), Q.times2.out(p, m)) : Li.Le(1n+n, _); h)
      +h2 = K.lt.le(Q.half(n), Q.times2(p, m), D.lt.unbit(Q.odd(n), Q.half(n), Q.times2(p, m), (%Equal.sym(Nat, Q.bit(Q.odd(n), Q.half(n)), n, Q.halves(n)) : {Nat.is_lt(_, Nat.double(Q.times2(p, m))) == True{} : Bool}; K.le.lt(n, Nat.double(Q.times2(p, m)), h1))))
      halved.lt(p, Q.half(n), m, h2)

def div.q.lo.of(+a: Nat, +c: Nat, +b1: Nat, +hb1: Dg.Eq(1n, b1), +q: Nat, +r: Nat, +q1: Nat, +hq1: Dg.Eq(1n+q, q1),
  +ea: Dg.Eq(Q.times2(Nms.n26(), a), Nat.add(Nat.mul(q, 1n+c), r)), +hr: Li.Le(r, c),
  +hl1: Li.Le(Q.times2(Nms.n49(), b1), Q.times2(Nms.n26(), a)), +hlt: Li.Le(1n+(1n+c), Q.times2(Nms.n24(), b1))) ->
  Li.Le(1n, Q.halved(Nms.n25(), q)):
  +hl2 : Li.Le(1n+Q.times2(Nms.n49(), b1), Nat.mul(q1, 1n+c)) =
    (%hq1 : Li.Le(1n+Q.times2(Nms.n49(), b1), Nat.mul(_, 1n+c));
     Li.le([Q.times2(Nms.n49(), b1), c, Nat.mul(q, 1n+c), Q.times2(Nms.n26(), a), r], [Li.Two{Li.E.v{0n}, Li.E.v{3n}}, Li.Two{Li.E.v{3n}, Li.E.a{Li.E.v{2n}, Li.E.v{4n}}}, Li.Two{Li.E.v{4n}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{2n}}, (hl1, (Li.eq.le(Li.Ev(Li.E.v{3n}, [Q.times2(Nms.n49(), b1), c, Nat.mul(q, 1n+c), Q.times2(Nms.n26(), a), r]), Li.Ev(Li.E.a{Li.E.v{2n}, Li.E.v{4n}}, [Q.times2(Nms.n49(), b1), c, Nat.mul(q, 1n+c), Q.times2(Nms.n26(), a), r]), ea), (hr, Unit{}))), {==}))
  +hl3 : Li.Le(Nat.mul(q1, 1n+c), Q.times2(Nms.n24(), q1)) =
    (%Equal.trans(Nat, Nat.mul(q1, Q.times2(Nms.n24(), b1)), Q.times2(Nms.n24(), Nat.mul(q1, b1)), Q.times2(Nms.n24(), q1), Cm.mul.times2.r(Nms.n24(), q1, b1), Equal.cong(Nat, Nat, x => Q.times2(Nms.n24(), x), Nat.mul(q1, b1), q1, mul.one.r(q1, b1, hb1))) : Li.Le(Nat.mul(q1, 1n+c), _);
     mul.le.l(q1, 1n+c, Q.times2(Nms.n24(), b1), Li.le([c, Q.times2(Nms.n24(), b1)], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.k{1n}, Li.E.v{0n}}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (hlt, Unit{}), {==})))
  +hl4 : Li.Le(1n+Q.times2(Nms.n24(), Q.times2(Nms.n25(), b1)), Q.times2(Nms.n24(), q1)) = (%Dg.times2.add(Nms.n25(), Nms.n24(), b1) : Li.Le(1n+_, Q.times2(Nms.n24(), q1)); K.le.trans(1n+Q.times2(Nms.n49(), b1), Nat.mul(q1, 1n+c), Q.times2(Nms.n24(), q1), hl2, hl3))
  +hl5 : Li.Le(Q.times2(Nms.n25(), b1), q) = (%Equal.sym(Nat, 1n+q, q1, hq1) : Li.Le(1n+Q.times2(Nms.n25(), b1), _); times2.lt.cancel(Nms.n24(), Q.times2(Nms.n25(), b1), q1, hl4))
  %Equal.sym(Nat, 1n, b1, hb1) : Li.Le(_, Q.halved(Nms.n25(), q))
  %Dg.halved.times2(Nms.n25(), b1) : Li.Le(_, Q.halved(Nms.n25(), q))
  Dg.halved.mono(Nms.n25(), Q.times2(Nms.n25(), b1), q, hl5)

def div.q.lo(+a: Nat, +c: Nat, +b1: Nat, +hb1: Dg.Eq(1n, b1), +ha: Dg.Top(Nms.n23(), a), +hb: Dg.Top(Nms.n23(), 1n+c)) ->
  Li.Le(1n, Q.halved(Nms.n25(), Nat.div(Q.times2(Nms.n26(), a), 1n+c))):
  +q = Nat.div(Q.times2(Nms.n26(), a), 1n+c)
  +r = Nat.mod(Q.times2(Nms.n26(), a), 1n+c)
  +dis = Dv.divmod.is(Q.times2(Nms.n26(), a), c)
  +ea = K.p2.fst(Dg.Eq(Q.times2(Nms.n26(), a), Nat.add(Nat.mul(q, 1n+c), r)), Li.Le(r, c), dis)
  +hr = K.p2.snd(Dg.Eq(Q.times2(Nms.n26(), a), Nat.add(Nat.mul(q, 1n+c), r)), Li.Le(r, c), dis)
  +hl1 : Li.Le(Q.times2(Nms.n49(), b1), Q.times2(Nms.n26(), a)) = (%Equal.sym(Nat, Q.times2(Nms.n49(), b1), Q.times2(Nms.n26(), Q.times2(Nms.n23(), b1)), Dg.times2.add(Nms.n23(), Nms.n26(), b1)) : Li.Le(_, Q.times2(Nms.n26(), a)); times2.le(Nms.n26(), Q.times2(Nms.n23(), b1), a, top.ge(Nms.n23(), a, b1, hb1, ha)))
  +hlt = fits.lt.pow(Nms.n24(), 1n+c, b1, hb1, Dg.fits.of(Nms.n23(), 1n+c, hb))
  div.q.lo.of(a, c, b1, hb1, q, r, 1n+q, {==}, ea, hr, hl1, hlt)

def div.q.top.of(h25: Nat, +q: Nat, +eq: Dg.Eq(Q.halved(Nms.n25(), q), h25), +lo: Li.Le(1n, h25), +hi: Li.Le(1n+h25, 4n)) ->
  Sigma<&2, &2, Nat, j => K.P2(Li.Le(Nms.n25(), j), K.P2(Li.Le(j, Nms.n26()), Dg.Top(j, q)))>:
  match h25:
    case 0n: K.ff(Sigma<&2, &2, Nat, j => K.P2(Li.Le(Nms.n25(), j), K.P2(Li.Le(j, Nms.n26()), Dg.Top(j, q)))>, lo)
    case 1n: (Nms.n25(), ({==}, ({==}, eq)))
    case 2n: (Nms.n26(), ({==}, ({==}, (%Equal.sym(Nat, Q.halved(Nms.n26(), q), Q.half(Q.halved(Nms.n25(), q)), Dg.halved.add(Nms.n25(), 1n, q)) : Dg.Eq(_, 1n); %Equal.sym(Nat, Q.halved(Nms.n25(), q), 2n, eq) : Dg.Eq(Q.half(_), 1n); {==}))))
    case 3n: (Nms.n26(), ({==}, ({==}, (%Equal.sym(Nat, Q.halved(Nms.n26(), q), Q.half(Q.halved(Nms.n25(), q)), Dg.halved.add(Nms.n25(), 1n, q)) : Dg.Eq(_, 1n); %Equal.sym(Nat, Q.halved(Nms.n25(), q), 3n, eq) : Dg.Eq(Q.half(_), 1n); {==}))))
    case 4n+_: K.ff(Sigma<&2, &2, Nat, j => K.P2(Li.Le(Nms.n25(), j), K.P2(Li.Le(j, Nms.n26()), Dg.Top(j, q)))>, hi)

def div.q.top(+a: Nat, +c: Nat, +b1: Nat, +hb1: Dg.Eq(1n, b1), +ha: Dg.Top(Nms.n23(), a), +hb: Dg.Top(Nms.n23(), 1n+c)) ->
  Sigma<&2, &2, Nat, j => K.P2(Li.Le(Nms.n25(), j), K.P2(Li.Le(j, Nms.n26()), Dg.Top(j, Nat.div(Q.times2(Nms.n26(), a), 1n+c))))>:
  +q = Nat.div(Q.times2(Nms.n26(), a), 1n+c)
  +r = Nat.mod(Q.times2(Nms.n26(), a), 1n+c)
  +ea = K.p2.fst(Dg.Eq(Q.times2(Nms.n26(), a), Nat.add(Nat.mul(q, 1n+c), r)), Li.Le(r, c), Dv.divmod.is(Q.times2(Nms.n26(), a), c))
  +hu1 : Li.Le(Q.times2(Nms.n23(), q), Nat.mul(q, 1n+c)) =
    (%Equal.trans(Nat, Nat.mul(q, Q.times2(Nms.n23(), b1)), Q.times2(Nms.n23(), Nat.mul(q, b1)), Q.times2(Nms.n23(), q), Cm.mul.times2.r(Nms.n23(), q, b1), Equal.cong(Nat, Nat, x => Q.times2(Nms.n23(), x), Nat.mul(q, b1), q, mul.one.r(q, b1, hb1))) : Li.Le(_, Nat.mul(q, 1n+c));
     mul.le.l(q, Q.times2(Nms.n23(), b1), 1n+c, top.ge(Nms.n23(), 1n+c, b1, hb1, hb)))
  +hu2 = Li.le([Q.times2(Nms.n23(), q), Q.times2(Nms.n26(), a), Nat.mul(q, 1n+c), r], [Li.Two{Li.E.v{0n}, Li.E.v{2n}}, Li.Two{Li.E.a{Li.E.v{2n}, Li.E.v{3n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hu1, (Li.eq.le(Li.Ev(Li.E.a{Li.E.v{2n}, Li.E.v{3n}}, [Q.times2(Nms.n23(), q), Q.times2(Nms.n26(), a), Nat.mul(q, 1n+c), r]), Li.Ev(Li.E.v{1n}, [Q.times2(Nms.n23(), q), Q.times2(Nms.n26(), a), Nat.mul(q, 1n+c), r]), Li.flip(Li.E.v{1n}, Li.E.a{Li.E.v{2n}, Li.E.v{3n}}, [Q.times2(Nms.n23(), q), Q.times2(Nms.n26(), a), Nat.mul(q, 1n+c), r], ea)), Unit{})), {==})
  +hu3 : Li.Le(1n+Q.times2(Nms.n26(), a), Q.times2(Nms.n50(), b1)) = (%Equal.sym(Nat, Q.times2(Nms.n50(), b1), Q.times2(Nms.n26(), Q.times2(Nms.n24(), b1)), Dg.times2.add(Nms.n24(), Nms.n26(), b1)) : Li.Le(1n+Q.times2(Nms.n26(), a), _); times2.lt(Nms.n26(), a, Q.times2(Nms.n24(), b1), fits.lt.pow(Nms.n24(), a, b1, hb1, Dg.fits.of(Nms.n23(), a, ha))))
  +hu4 : Li.Le(1n+Q.times2(Nms.n23(), q), Q.times2(Nms.n23(), Q.times2(Nms.n27(), b1))) = (%Dg.times2.add(Nms.n27(), Nms.n23(), b1) : Li.Le(1n+Q.times2(Nms.n23(), q), _); Li.le([Q.times2(Nms.n23(), q), Q.times2(Nms.n50(), b1), Q.times2(Nms.n26(), a)], [Li.Two{Li.E.v{0n}, Li.E.v{2n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{2n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (hu2, (hu3, Unit{})), {==}))
  +hu6 : Li.Le(1n+q, Q.times2(Nms.n25(), Q.times2(2n, b1))) = (%Dg.times2.add(2n, Nms.n25(), b1) : Li.Le(1n+q, _); times2.lt.cancel(Nms.n23(), q, Q.times2(Nms.n27(), b1), hu4))
  +hi : Li.Le(1n+Q.halved(Nms.n25(), q), 4n) = (%Equal.sym(Nat, 1n, b1, hb1) : Li.Le(1n+Q.halved(Nms.n25(), q), Q.times2(2n, _)); halved.lt(Nms.n25(), q, Q.times2(2n, b1), hu6))
  div.q.top.of(Q.halved(Nms.n25(), q), q, {==}, div.q.lo(a, c, b1, hb1, ha, hb), hi)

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

def real.div.eq2(+s: Bool, +sx: Bool, +sy: Bool, +gx: Nat, +gy: Nat, +qx: U32, +qy: U32, +fx: Ne.Fits(Nms.n24(), gx), +fy: Ne.Fits(Nms.n24(), gy), +nz: {Nat.is_eq(gy, 0n) == False{} : Bool}) ->
  {Fl.Float.Real.div(Nms.n23(), Nms.n24(), s, Fl.Float.Real{sx, N.from(Nms.n24(), gx), qx}, Fl.Float.Real{sy, N.from(Nms.n24(), gy), qy}) ==
    Fl.Float.Real{s, N.from(Nms.n73(), Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Q.times2(Nms.n49(), gx), gy), 0n)), Nat.div(Q.times2(Nms.n49(), gx), gy))), U32.add(U32.sub(U32.sub(qx, qy), 49), 65536)} : Fl.Float.Real<Nms.n73()>}:
  +cy = K.pred(gy)
  +ey = Cm.pos.pred(gy, nz)
  +fcat = D.fits.times2(Nms.n49(), Nms.n24(), gx, fx)
  +ecat : {Sd.Word.cat(Nms.n49(), Nms.n24(), Word.zero(Nms.n49()), N.from(Nms.n24(), gx)) == N.from(Nms.n73(), Q.times2(Nms.n49(), gx)) : Word(Nms.n73())} =
    (%K.add.zero(Q.times2(Nms.n49(), gx)) : {Sd.Word.cat(Nms.n49(), Nms.n24(), Word.zero(Nms.n49()), N.from(Nms.n24(), gx)) == N.from(Nms.n73(), _) : Word(Nms.n73())};
     Equal.sym(Word(Nms.n73()), N.from(Nms.n73(), Nat.add(Q.times2(Nms.n49(), gx), 0n)), Sd.Word.cat(Nms.n49(), Nms.n24(), N.from(Nms.n49(), 0n), N.from(Nms.n24(), gx)), Cl.join(Nms.n49(), Nms.n24(), gx, 0n, N.eq.fits(Nms.n49(), 0n, N.to.zero(Nms.n49())))))
  +fcy : Ne.Fits(Nms.n24(), 1n+cy) = (%Equal.sym(Nat, 1n+cy, gy, ey) : Ne.Fits(Nms.n24(), _); fy)
  +q = Nat.div(Q.times2(Nms.n49(), gx), 1n+cy)
  +r = Nat.mod(Q.times2(Nms.n49(), gx), 1n+cy)
  +hr = K.p2.snd(Dg.Eq(Q.times2(Nms.n49(), gx), Nat.add(Nat.mul(q, 1n+cy), r)), Li.Le(r, cy), Dv.divmod.is(Q.times2(Nms.n49(), gx), cy))
  +fr2 = N.fits.le(Nms.n24(), r, 1n+cy, Li.le([r, cy], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, (hr, Unit{}), {==}), fcy)
  %Equal.sym(Word(Nms.n73()), Sd.Word.cat(Nms.n49(), Nms.n24(), Word.zero(Nms.n49()), N.from(Nms.n24(), gx)), N.from(Nms.n73(), Q.times2(Nms.n49(), gx)), ecat) :
    {Fl.Float.Real.div.of(Nms.n73(), Nms.n24(), s, Sd.Word.divmod(Nms.n24(), Nms.n73(), _, N.from(Nms.n24(), gy)), U32.add(U32.sub(U32.sub(qx, qy), 49), 65536)) ==
      Fl.Float.Real{s, N.from(Nms.n73(), Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Q.times2(Nms.n49(), gx), gy), 0n)), Nat.div(Q.times2(Nms.n49(), gx), gy))), U32.add(U32.sub(U32.sub(qx, qy), 49), 65536)} : Fl.Float.Real<Nms.n73()>}
  %ey : {Fl.Float.Real.div.of(Nms.n73(), Nms.n24(), s, Sd.Word.divmod(Nms.n24(), Nms.n73(), N.from(Nms.n73(), Q.times2(Nms.n49(), gx)), N.from(Nms.n24(), _)), U32.add(U32.sub(U32.sub(qx, qy), 49), 65536)) ==
    Fl.Float.Real{s, N.from(Nms.n73(), Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Q.times2(Nms.n49(), gx), _), 0n)), Nat.div(Q.times2(Nms.n49(), gx), _))), U32.add(U32.sub(U32.sub(qx, qy), 49), 65536)} : Fl.Float.Real<Nms.n73()>}
  %Equal.sym(Word(Nms.n73()) & Word(Nms.n24()), Sd.Word.divmod(Nms.n24(), Nms.n73(), N.from(Nms.n73(), Q.times2(Nms.n49(), gx)), N.from(Nms.n24(), 1n+cy)), (N.from(Nms.n73(), q), N.from(Nms.n24(), r)), Dv.words(Nms.n24(), Nms.n73(), Q.times2(Nms.n49(), gx), cy, fcat, fcy)) :
    {Fl.Float.Real.div.of(Nms.n73(), Nms.n24(), s, _, U32.add(U32.sub(U32.sub(qx, qy), 49), 65536)) == Fl.Float.Real{s, N.from(Nms.n73(), Dg.Jam(Bool.not(Nat.is_eq(r, 0n)), q)), U32.add(U32.sub(U32.sub(qx, qy), 49), 65536)} : Fl.Float.Real<Nms.n73()>}
  %Equal.sym(Bool, Sd.Word.is_zero(Nms.n24(), N.from(Nms.n24(), r)), Nat.is_eq(r, 0n), Cl.zero.nat(Nms.n24(), r, fr2)) :
    {Fl.Float.Real{s, Fl.Float.jam(Nms.n73(), N.from(Nms.n73(), q), Bool.not(_)), U32.add(U32.sub(U32.sub(qx, qy), 49), 65536)} == Fl.Float.Real{s, N.from(Nms.n73(), Dg.Jam(Bool.not(Nat.is_eq(r, 0n)), q)), U32.add(U32.sub(U32.sub(qx, qy), 49), 65536)} : Fl.Float.Real<Nms.n73()>}
  Equal.cong(Word(Nms.n73()), Fl.Float.Real<Nms.n73()>, w => Fl.Float.Real{s, w, U32.add(U32.sub(U32.sub(qx, qy), 49), 65536)},
    Fl.Float.jam(Nms.n73(), N.from(Nms.n73(), q), Bool.not(Nat.is_eq(r, 0n))), N.from(Nms.n73(), Dg.Jam(Bool.not(Nat.is_eq(r, 0n)), q)),
    word.jam.from(Nms.n72(), Bool.not(Nat.is_eq(r, 0n)), q))

def digits.div.eq(+diff: Nat, +j: Nat, +g: Nat, +lj25: Li.Le(Nms.n25(), j)) ->
  Dg.Eq(Mt.Digits(Nat.add(j, diff), g), Mt.Digits(j, Dg.Lose(diff, g))):
  +r = Nat.sub(j, Nms.n25())
  +ej = K.le.sub(Nms.n25(), j, lj25)
  +lhs : Dg.Eq(Mt.Digits(Nat.add(j, diff), g), Dg.Lose(Nat.add(diff, r), g)) =
    (%Equal.sym(Nat, Nat.add(j, diff), Nat.add(Nms.n25(), Nat.add(diff, r)), Li.eq([j, diff, r], [Li.Two{Li.E.v{0n}, Li.E.a{Li.E.k{Nms.n25()}, Li.E.v{2n}}}], Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.a{Li.E.k{Nms.n25()}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}}, (Li.flip(Li.E.a{Li.E.k{Nms.n25()}, Li.E.v{2n}}, Li.E.v{0n}, [j, diff, r], ej), Unit{}), {==}, {==})) : Dg.Eq(Dg.Lose(_, Q.times2(Nms.n25(), g)), Dg.Lose(Nat.add(diff, r), g));
     Dg.lose.scale(Nat.add(diff, r), Nms.n25(), g))
  +rhs : Dg.Eq(Mt.Digits(j, Dg.Lose(diff, g)), Dg.Lose(Nat.add(diff, r), g)) =
    (%ej : Dg.Eq(Dg.Lose(_, Q.times2(Nms.n25(), Dg.Lose(diff, g))), Dg.Lose(Nat.add(diff, r), g));
     Equal.trans(Nat, Dg.Lose(Nat.add(Nms.n25(), r), Q.times2(Nms.n25(), Dg.Lose(diff, g))), Dg.Lose(r, Dg.Lose(diff, g)), Dg.Lose(Nat.add(diff, r), g),
       Dg.lose.scale(r, Nms.n25(), Dg.Lose(diff, g)), Equal.sym(Nat, Dg.Lose(Nat.add(diff, r), g), Dg.Lose(r, Dg.Lose(diff, g)), Dg.lose.add(diff, r, g))))
  Equal.trans(Nat, Mt.Digits(Nat.add(j, diff), g), Dg.Lose(Nat.add(diff, r), g), Mt.Digits(j, Dg.Lose(diff, g)), lhs, Equal.sym(Nat, Mt.Digits(j, Dg.Lose(diff, g)), Dg.Lose(Nat.add(diff, r), g), rhs))

# Pure numeric case
# -----------------

def pure.num.at(+sx: Bool, +ex: Nat, +gx: Nat, +shx: Nat, +sy: Bool, +ey: Nat, +gy: Nat, +shy: Nat, +c0: Nat,
  +hc0: {c0 == U32.to_nat(65234) : Nat},
  +fx: Ne.Fits(Nms.n24(), gx), +mx: Li.Le(ex, Nms.n253()), +lshx: Li.Le(shx, Nms.n23()), +ta: Dg.Top(Nms.n23(), Q.times2(shx, gx)),
  +fy: Ne.Fits(Nms.n24(), gy), +my: Li.Le(ey, Nms.n253()), +lshy: Li.Le(shy, Nms.n23()), +tb: Dg.Top(Nms.n23(), Q.times2(shy, gy)),
  +nzy: {Nat.is_eq(gy, 0n) == False{} : Bool},
  qt: Sigma<&2, &2, Nat, j => K.P2(Li.Le(Nms.n25(), j), K.P2(Li.Le(j, Nms.n26()), Dg.Top(j, Nat.div(Q.times2(Nms.n26(), Q.times2(shx, gx)), 1n+K.pred(Q.times2(shy, gy))))))>) ->
  {Ro.Round(Ro.Sign(Bool.xor(sx, sy)), DivFE(U32.sub(Gr.U(1n+ex), Gr.U(shx)), U32.sub(Gr.U(1n+ey), Gr.U(shy))), DivFM(Gr.U(Q.times2(shx, gx)), Gr.U(Q.times2(shy, gy)))) ==
    Mt.Out(Nms.n73(), Fl.Float.Class.num{Fl.Float.Real.div(Nms.n23(), Nms.n24(), Bool.xor(sx, sy), Fl.Float.Real{sx, N.from(Nms.n24(), gx), Vi.Low(ex)}, Fl.Float.Real{sy, N.from(Nms.n24(), gy), Vi.Low(ey)})}) : U32}:
  (+j, jt) = qt
  (+lj25, jt2) = jt
  (+lj26, topq) = jt2
  +s = Bool.xor(sx, sy)
  +a = Q.times2(shx, gx)
  +b = Q.times2(shy, gy)
  +cb = K.pred(b)
  +eb = Cm.pos.pred(b, Vi.some.of(b, tb))
  +tb1 : Dg.Top(Nms.n23(), 1n+cb) = (%Equal.sym(Nat, 1n+cb, b, eb) : Dg.Top(Nms.n23(), _); tb)
  +q = Nat.div(Q.times2(Nms.n26(), a), 1n+cb)
  +r = Nat.mod(Q.times2(Nms.n26(), a), 1n+cb)
  +m = Dg.Jam(Bool.not(Nat.is_eq(r, 0n)), q)
  +efm : {DivFM(Gr.U(a), Gr.U(b)) == Gr.U(m) : U32} = (%eb : {DivFM(Gr.U(a), Gr.U(_)) == Gr.U(m) : U32}; div.fm.eq(a, cb, Dg.fits.of(Nms.n23(), a, ta), Dg.fits.of(Nms.n23(), 1n+cb, tb1)))
  +topm = top.jam(j, Bool.not(Nat.is_eq(r, 0n)), q, Li.le([j], [Li.Two{Li.E.k{Nms.n25()}, Li.E.v{0n}}], Li.E.k{1n}, Li.E.v{0n}, (lj25, Unit{}), {==}), topq)
  +gspec = Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Q.times2(Nms.n49(), gx), gy), 0n)), Nat.div(Q.times2(Nms.n49(), gx), gy))
  +qspec = U32.add(U32.sub(U32.sub(Vi.Low(ex), Vi.Low(ey)), 49), 65536)
  +diff = Nat.sub(Nat.add(Nms.n23(), shy), shx)
  +ediff = K.le.sub(shx, Nat.add(Nms.n23(), shy), Li.le([shx, shy], [Li.Two{Li.E.v{0n}, Li.E.k{Nms.n23()}}], Li.E.v{0n}, Li.E.a{Li.E.k{Nms.n23()}, Li.E.v{1n}}, (lshx, Unit{}), {==}))
  +cy = K.pred(gy)
  +ecy = Cm.pos.pred(gy, nzy)
  +esc1 = div.scale(shy, Q.times2(Nms.n49(), gx), cy)
  +e49 : Dg.Eq(Q.times2(shy, Q.times2(Nms.n49(), gx)), Q.times2(diff, Q.times2(Nms.n26(), a))) =
    (%Dg.times2.add(Nms.n49(), shy, gx) : Dg.Eq(_, Q.times2(diff, Q.times2(Nms.n26(), a)));
     %Dg.times2.add(Nms.n26(), diff, a) : Dg.Eq(Q.times2(Nat.add(Nms.n49(), shy), gx), _);
     %Dg.times2.add(shx, Nat.add(Nms.n26(), diff), gx) : Dg.Eq(Q.times2(Nat.add(Nms.n49(), shy), gx), _);
     Equal.cong(Nat, Nat, k => Q.times2(k, gx), Nat.add(Nms.n49(), shy), Nat.add(shx, Nat.add(Nms.n26(), diff)), Li.eq([shy, shx, diff], [Li.Two{Li.E.a{Li.E.k{Nms.n23()}, Li.E.v{0n}}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}}], Li.E.a{Li.E.k{Nms.n49()}, Li.E.v{0n}}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.k{Nms.n26()}, Li.E.v{2n}}}, (Li.flip(Li.E.a{Li.E.v{1n}, Li.E.v{2n}}, Li.E.a{Li.E.k{Nms.n23()}, Li.E.v{0n}}, [shy, shx, diff], ediff), Unit{}), {==}, {==})))
  +egspec : Dg.Eq(gspec, Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Q.times2(diff, Q.times2(Nms.n26(), a)), 1n+cb), 0n)), Nat.div(Q.times2(diff, Q.times2(Nms.n26(), a)), 1n+cb))) =
    (%ecy : Dg.Eq(Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Q.times2(Nms.n49(), gx), _), 0n)), Nat.div(Q.times2(Nms.n49(), gx), _)), Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Q.times2(diff, Q.times2(Nms.n26(), a)), 1n+cb), 0n)), Nat.div(Q.times2(diff, Q.times2(Nms.n26(), a)), 1n+cb)));
     %K.p2.fst(Dg.Eq(Nat.div(Q.times2(shy, Q.times2(Nms.n49(), gx)), Q.times2(shy, 1n+cy)), Nat.div(Q.times2(Nms.n49(), gx), 1n+cy)), Dg.Eq(Nat.mod(Q.times2(shy, Q.times2(Nms.n49(), gx)), Q.times2(shy, 1n+cy)), Q.times2(shy, Nat.mod(Q.times2(Nms.n49(), gx), 1n+cy))), esc1) :
       Dg.Eq(Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Q.times2(Nms.n49(), gx), 1n+cy), 0n)), _), Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Q.times2(diff, Q.times2(Nms.n26(), a)), 1n+cb), 0n)), Nat.div(Q.times2(diff, Q.times2(Nms.n26(), a)), 1n+cb)));
     %Cm.times2.is.zero(shy, Nat.mod(Q.times2(Nms.n49(), gx), 1n+cy)) : Dg.Eq(Dg.Jam(Bool.not(_), Nat.div(Q.times2(shy, Q.times2(Nms.n49(), gx)), Q.times2(shy, 1n+cy))), Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Q.times2(diff, Q.times2(Nms.n26(), a)), 1n+cb), 0n)), Nat.div(Q.times2(diff, Q.times2(Nms.n26(), a)), 1n+cb)));
     %K.p2.snd(Dg.Eq(Nat.div(Q.times2(shy, Q.times2(Nms.n49(), gx)), Q.times2(shy, 1n+cy)), Nat.div(Q.times2(Nms.n49(), gx), 1n+cy)), Dg.Eq(Nat.mod(Q.times2(shy, Q.times2(Nms.n49(), gx)), Q.times2(shy, 1n+cy)), Q.times2(shy, Nat.mod(Q.times2(Nms.n49(), gx), 1n+cy))), esc1) :
       Dg.Eq(Dg.Jam(Bool.not(Nat.is_eq(_, 0n)), Nat.div(Q.times2(shy, Q.times2(Nms.n49(), gx)), Q.times2(shy, 1n+cy))), Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Q.times2(diff, Q.times2(Nms.n26(), a)), 1n+cb), 0n)), Nat.div(Q.times2(diff, Q.times2(Nms.n26(), a)), 1n+cb)));
     %Equal.sym(Nat, 1n+cy, gy, ecy) : Dg.Eq(Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Q.times2(shy, Q.times2(Nms.n49(), gx)), Q.times2(shy, _)), 0n)), Nat.div(Q.times2(shy, Q.times2(Nms.n49(), gx)), Q.times2(shy, _))), Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Q.times2(diff, Q.times2(Nms.n26(), a)), 1n+cb), 0n)), Nat.div(Q.times2(diff, Q.times2(Nms.n26(), a)), 1n+cb)));
     %Equal.sym(Nat, Q.times2(shy, Q.times2(Nms.n49(), gx)), Q.times2(diff, Q.times2(Nms.n26(), a)), e49) : Dg.Eq(Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(_, b), 0n)), Nat.div(_, b)), Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Q.times2(diff, Q.times2(Nms.n26(), a)), 1n+cb), 0n)), Nat.div(Q.times2(diff, Q.times2(Nms.n26(), a)), 1n+cb)));
     %eb : Dg.Eq(Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Q.times2(diff, Q.times2(Nms.n26(), a)), _), 0n)), Nat.div(Q.times2(diff, Q.times2(Nms.n26(), a)), _)), Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Q.times2(diff, Q.times2(Nms.n26(), a)), 1n+cb), 0n)), Nat.div(Q.times2(diff, Q.times2(Nms.n26(), a)), 1n+cb)));
     {==})
  +elose : Dg.Eq(Dg.Lose(diff, gspec), m) = (%Equal.sym(Nat, gspec, Dg.Jam(Bool.not(Nat.is_eq(Nat.mod(Q.times2(diff, Q.times2(Nms.n26(), a)), 1n+cb), 0n)), Nat.div(Q.times2(diff, Q.times2(Nms.n26(), a)), 1n+cb)), egspec) : Dg.Eq(Dg.Lose(diff, _), m); lose.div(diff, Q.times2(Nms.n26(), a), cb))
  +k = Nat.add(j, diff)
  +topg = top.unlose(diff, j, gspec, Li.le([j], [Li.Two{Li.E.k{Nms.n25()}, Li.E.v{0n}}], Li.E.k{1n}, Li.E.v{0n}, (lj25, Unit{}), {==}), (%Equal.sym(Nat, Dg.Lose(diff, gspec), m, elose) : Dg.Top(j, _); topm))
  +lk72 = Li.le([j, diff, shy, shx], [Li.Two{Li.E.v{0n}, Li.E.k{Nms.n26()}}, Li.Two{Li.E.v{2n}, Li.E.k{Nms.n23()}}, Li.Two{Li.E.a{Li.E.v{3n}, Li.E.v{1n}}, Li.E.a{Li.E.k{Nms.n23()}, Li.E.v{2n}}}], Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.k{Nms.n72()}, (lj26, (lshy, (Li.eq.le(Li.Ev(Li.E.a{Li.E.v{3n}, Li.E.v{1n}}, [j, diff, shy, shx]), Li.Ev(Li.E.a{Li.E.k{Nms.n23()}, Li.E.v{2n}}, [j, diff, shy, shx]), ediff), Unit{}))), {==})
  +fg : Ne.Fits(Nms.n73(), gspec) = (%K.le.sub(1n+k, Nms.n73(), lk72) : Ne.Fits(_, gspec); N.fits.more(1n+k, Nat.sub(Nms.n73(), 1n+k), gspec, Dg.fits.of(k, gspec, topg)))
  +edig : Dg.Eq(Mt.Digits(k, gspec), Mt.Digits(j, m)) = (%elose : Dg.Eq(Mt.Digits(k, gspec), Mt.Digits(j, _)); digits.div.eq(diff, j, gspec, lj25))
  +fe = DivFE(U32.sub(Gr.U(1n+ex), Gr.U(shx)), U32.sub(Gr.U(1n+ey), Gr.U(shy)))
  +rem = Nat.sub(Nms.n276(), Nat.add(ey, shx))
  +erem = K.le.sub(Nat.add(ey, shx), Nms.n276(), Li.le([ey, shx], [Li.Two{Li.E.v{0n}, Li.E.k{Nms.n253()}}, Li.Two{Li.E.v{1n}, Li.E.k{Nms.n23()}}], Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.k{Nms.n276()}, (my, (lshx, Unit{})), {==}))
  +off = Nat.add(Nat.add(ex, shy), Nat.add(j, rem))
  +xexp = Nat.add(c0, off)
  +fxexp = Su.fits.sum(c0, off, Nms.n30(), Cm.k.fits30(65234, c0, hc0, {==}), N.fits.le(Nms.n30(), off, Nms.n578(), Li.le([ex, shy, j, rem, ey, shx], [Li.Two{Li.E.v{0n}, Li.E.k{Nms.n253()}}, Li.Two{Li.E.v{1n}, Li.E.k{Nms.n23()}}, Li.Two{Li.E.v{2n}, Li.E.k{Nms.n26()}}, Li.Two{Li.E.a{Li.E.a{Li.E.v{4n}, Li.E.v{5n}}, Li.E.v{3n}}, Li.E.k{Nms.n276()}}], Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.a{Li.E.v{2n}, Li.E.v{3n}}}, Li.E.k{Nms.n578()}, (mx, (lshy, (lj26, (Li.eq.le(Li.Ev(Li.E.a{Li.E.a{Li.E.v{4n}, Li.E.v{5n}}, Li.E.v{3n}}, [ex, shy, j, rem, ey, shx]), Li.Ev(Li.E.k{Nms.n276()}, [ex, shy, j, rem, ey, shx]), erem), Unit{})))), {==}), N.fits.more(10n, Nms.n20(), Nms.n578(), {==})))
  +ec0sum : {U32.add(65234, Gr.U(off)) == Gr.U(xexp) : U32} =
    (%Equal.sym(U32, 65234, Gr.U(c0), Cm.k.eq(65234, c0, hc0)) : {U32.add(_, Gr.U(off)) == Gr.U(xexp) : U32};
     Equal.sym(U32, Gr.U(xexp), U32.add(Gr.U(c0), Gr.U(off)), Gr.nat(c0, off)))
  +eu276 : {U32.add(65234, Gr.U(off)) == U32.add(U32.sub(U32.add(65234, 276), U32.add(Gr.U(ey), Gr.U(shx))), U32.add(U32.add(Gr.U(ex), Gr.U(shy)), Gr.U(j))) : U32} =
    (%erem : {U32.add(65234, Gr.U(off)) == U32.add(U32.sub(U32.add(65234, Gr.U(_)), U32.add(Gr.U(ey), Gr.U(shx))), U32.add(U32.add(Gr.U(ex), Gr.U(shy)), Gr.U(j))) : U32};
     Gr.eq([ex, shy, j, rem, ey, shx], [], Gr.G.a{Gr.G.k{65234}, Gr.G.n{Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.a{Li.E.v{2n}, Li.E.v{3n}}}}}, Gr.G.a{Gr.G.s{Gr.G.a{Gr.G.k{65234}, Gr.G.n{Li.E.a{Li.E.a{Li.E.v{4n}, Li.E.v{5n}}, Li.E.v{3n}}}}, Gr.G.a{Gr.G.n{Li.E.v{4n}}, Gr.G.n{Li.E.v{5n}}}}, Gr.G.a{Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.n{Li.E.v{1n}}}, Gr.G.n{Li.E.v{2n}}}}, {==}))
  +eq_fe = Equal.trans(U32, U32.add(U32.add(fe, 65378), Gr.U(j)), U32.add(65234, Gr.U(off)), Gr.U(xexp),
    Equal.trans(U32, U32.add(U32.add(fe, 65378), Gr.U(j)), U32.add(U32.sub(U32.add(65234, 276), U32.add(Gr.U(ey), Gr.U(shx))), U32.add(U32.add(Gr.U(ex), Gr.U(shy)), Gr.U(j))), U32.add(65234, Gr.U(off)),
      Gr.eq([ex, shx, ey, shy, j], [], Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.s{Gr.G.s{Gr.G.n{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}}, Gr.G.n{Li.E.v{1n}}}, Gr.G.s{Gr.G.n{Li.E.a{Li.E.k{1n}, Li.E.v{2n}}}, Gr.G.n{Li.E.v{3n}}}}, Gr.G.k{132}}, Gr.G.k{65378}}, Gr.G.n{Li.E.v{4n}}}, Gr.G.a{Gr.G.s{Gr.G.a{Gr.G.k{65234}, Gr.G.k{276}}, Gr.G.a{Gr.G.n{Li.E.v{2n}}, Gr.G.n{Li.E.v{1n}}}}, Gr.G.a{Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.n{Li.E.v{3n}}}, Gr.G.n{Li.E.v{4n}}}}, {==}),
      Equal.sym(U32, U32.add(65234, Gr.U(off)), U32.add(U32.sub(U32.add(65234, 276), U32.add(Gr.U(ey), Gr.U(shx))), U32.add(U32.add(Gr.U(ex), Gr.U(shy)), Gr.U(j))), eu276)),
    ec0sum)
  +eq_q = Equal.trans(U32, U32.add(qspec, Gr.U(k)), U32.add(U32.add(fe, 65378), Gr.U(j)), Gr.U(xexp),
    Equal.trans(U32, U32.add(qspec, Gr.U(k)),
      U32.add(U32.sub(U32.add(U32.sub(U32.sub(Vi.Low(ex), Vi.Low(ey)), 49), 65536), Gr.U(shx)), U32.add(Gr.U(j), Gr.U(Nat.add(shx, diff)))),
      U32.add(U32.add(fe, 65378), Gr.U(j)),
      Gr.eq([ex, ey, j, diff, shx], [], Gr.G.a{Gr.G.a{Gr.G.s{Gr.G.s{Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.k{65387}}, Gr.G.a{Gr.G.n{Li.E.v{1n}}, Gr.G.k{65387}}}, Gr.G.k{49}}, Gr.G.k{65536}}, Gr.G.n{Li.E.a{Li.E.v{2n}, Li.E.v{3n}}}}, Gr.G.a{Gr.G.s{Gr.G.a{Gr.G.s{Gr.G.s{Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.k{65387}}, Gr.G.a{Gr.G.n{Li.E.v{1n}}, Gr.G.k{65387}}}, Gr.G.k{49}}, Gr.G.k{65536}}, Gr.G.n{Li.E.v{4n}}}, Gr.G.a{Gr.G.n{Li.E.v{2n}}, Gr.G.n{Li.E.a{Li.E.v{4n}, Li.E.v{3n}}}}}, {==}),
      (%Equal.sym(Nat, Nat.add(shx, diff), Nat.add(Nms.n23(), shy), ediff) :
        {U32.add(U32.sub(U32.add(U32.sub(U32.sub(Vi.Low(ex), Vi.Low(ey)), 49), 65536), Gr.U(shx)), U32.add(Gr.U(j), Gr.U(_))) == U32.add(U32.add(fe, 65378), Gr.U(j)) : U32};
       Gr.eq([ex, ey, shx, j, shy], [], Gr.G.a{Gr.G.s{Gr.G.a{Gr.G.s{Gr.G.s{Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.k{65387}}, Gr.G.a{Gr.G.n{Li.E.v{1n}}, Gr.G.k{65387}}}, Gr.G.k{49}}, Gr.G.k{65536}}, Gr.G.n{Li.E.v{2n}}}, Gr.G.a{Gr.G.n{Li.E.v{3n}}, Gr.G.n{Li.E.a{Li.E.k{Nms.n23()}, Li.E.v{4n}}}}}, Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.s{Gr.G.s{Gr.G.n{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}}, Gr.G.n{Li.E.v{2n}}}, Gr.G.s{Gr.G.n{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}}, Gr.G.n{Li.E.v{4n}}}}, Gr.G.k{132}}, Gr.G.k{65378}}, Gr.G.n{Li.E.v{3n}}}, {==}))),
    eq_fe)
  %Equal.sym(Fl.Float.Real<Nms.n73()>, Fl.Float.Real.div(Nms.n23(), Nms.n24(), s, Fl.Float.Real{sx, N.from(Nms.n24(), gx), Vi.Low(ex)}, Fl.Float.Real{sy, N.from(Nms.n24(), gy), Vi.Low(ey)}),
    Fl.Float.Real{s, N.from(Nms.n73(), gspec), qspec}, real.div.eq2(s, sx, sy, gx, gy, Vi.Low(ex), Vi.Low(ey), fx, fy, nzy)) :
    {Ro.Round(Ro.Sign(s), fe, DivFM(Gr.U(a), Gr.U(b))) == Mt.Out(Nms.n73(), Fl.Float.Class.num{_}) : U32}
  %Equal.sym(U32, DivFM(Gr.U(a), Gr.U(b)), Gr.U(m), efm) : {Ro.Round(Ro.Sign(s), fe, _) == Mt.Out(Nms.n73(), Mt.Num(Nms.n72(), s, gspec, qspec)) : U32}
  Mt.meet(Nms.n72(), s, gspec, qspec, k, xexp, m, fe, j, topg, fg, lk72, fxexp, eq_q, topm, Li.le([j], [Li.Two{Li.E.v{0n}, Li.E.k{Nms.n26()}}], Li.E.v{0n}, Li.E.k{Nms.n31()}, (lj26, Unit{}), {==}), eq_fe, edig)

def pure.num.norm(+x: U32, +sx: Bool, +ex: Nat, +gx: Nat, +fgx: Ne.Fits(Nms.n24(), gx), +mex: Li.Le(ex, Nms.n253()),
  +y: U32, +sy: Bool, +ey: Nat, +gy: Nat, +fgy: Ne.Fits(Nms.n24(), gy), +mey: Li.Le(ey, Nms.n253()), +somey: {Nat.is_eq(gy, 0n) == False{} : Bool},
  nx: Sigma<&2, &2, Nat, sh => K.P2(Li.Le(sh, Nms.n23()), K.P2(Dg.Top(Nms.n23(), Q.times2(sh, gx)), K.P2({Cm.AllV(Vi.Abs(x)) == Gr.U(Q.times2(sh, gx)) : U32}, {Cm.AllE(Vi.Abs(x)) == U32.sub(Gr.U(1n+ex), Gr.U(sh)) : U32})))>,
  ny: Sigma<&2, &2, Nat, sh => K.P2(Li.Le(sh, Nms.n23()), K.P2(Dg.Top(Nms.n23(), Q.times2(sh, gy)), K.P2({Cm.AllV(Vi.Abs(y)) == Gr.U(Q.times2(sh, gy)) : U32}, {Cm.AllE(Vi.Abs(y)) == U32.sub(Gr.U(1n+ey), Gr.U(sh)) : U32})))>) ->
  {Ro.Round(Ro.Sign(Bool.xor(sx, sy)), DivFE(Cm.AllE(Vi.Abs(x)), Cm.AllE(Vi.Abs(y))), DivFM(Cm.AllV(Vi.Abs(x)), Cm.AllV(Vi.Abs(y)))) ==
    Mt.Out(Nms.n73(), Fl.Float.Class.num{Fl.Float.Real.div(Nms.n23(), Nms.n24(), Bool.xor(sx, sy), Fl.Float.Real{sx, N.from(Nms.n24(), gx), Vi.Low(ex)}, Fl.Float.Real{sy, N.from(Nms.n24(), gy), Vi.Low(ey)})}) : U32}:
  match nx ny:
    case Tuple{+shx, Tuple{+lshx, Tuple{+ta, Tuple{+evx, eex}}}} Tuple{+shy, Tuple{+lshy, Tuple{+tb, Tuple{+evy, eey}}}}:
      +a = Q.times2(shx, gx)
      +b = Q.times2(shy, gy)
      +cb = K.pred(b)
      +tb1 : Dg.Top(Nms.n23(), 1n+cb) = (%Equal.sym(Nat, 1n+cb, b, Cm.pos.pred(b, Vi.some.of(b, tb))) : Dg.Top(Nms.n23(), _); tb)
      %Equal.sym(U32, Cm.AllV(Vi.Abs(x)), Gr.U(a), evx) : {Ro.Round(Ro.Sign(Bool.xor(sx, sy)), DivFE(Cm.AllE(Vi.Abs(x)), Cm.AllE(Vi.Abs(y))), DivFM(_, Cm.AllV(Vi.Abs(y)))) == Mt.Out(Nms.n73(), Fl.Float.Class.num{Fl.Float.Real.div(Nms.n23(), Nms.n24(), Bool.xor(sx, sy), Fl.Float.Real{sx, N.from(Nms.n24(), gx), Vi.Low(ex)}, Fl.Float.Real{sy, N.from(Nms.n24(), gy), Vi.Low(ey)})}) : U32}
      %Equal.sym(U32, Cm.AllV(Vi.Abs(y)), Gr.U(b), evy) : {Ro.Round(Ro.Sign(Bool.xor(sx, sy)), DivFE(Cm.AllE(Vi.Abs(x)), Cm.AllE(Vi.Abs(y))), DivFM(Gr.U(a), _)) == Mt.Out(Nms.n73(), Fl.Float.Class.num{Fl.Float.Real.div(Nms.n23(), Nms.n24(), Bool.xor(sx, sy), Fl.Float.Real{sx, N.from(Nms.n24(), gx), Vi.Low(ex)}, Fl.Float.Real{sy, N.from(Nms.n24(), gy), Vi.Low(ey)})}) : U32}
      %Equal.sym(U32, Cm.AllE(Vi.Abs(x)), U32.sub(Gr.U(1n+ex), Gr.U(shx)), eex) : {Ro.Round(Ro.Sign(Bool.xor(sx, sy)), DivFE(_, Cm.AllE(Vi.Abs(y))), DivFM(Gr.U(a), Gr.U(b))) == Mt.Out(Nms.n73(), Fl.Float.Class.num{Fl.Float.Real.div(Nms.n23(), Nms.n24(), Bool.xor(sx, sy), Fl.Float.Real{sx, N.from(Nms.n24(), gx), Vi.Low(ex)}, Fl.Float.Real{sy, N.from(Nms.n24(), gy), Vi.Low(ey)})}) : U32}
      %Equal.sym(U32, Cm.AllE(Vi.Abs(y)), U32.sub(Gr.U(1n+ey), Gr.U(shy)), eey) : {Ro.Round(Ro.Sign(Bool.xor(sx, sy)), DivFE(U32.sub(Gr.U(1n+ex), Gr.U(shx)), _), DivFM(Gr.U(a), Gr.U(b))) == Mt.Out(Nms.n73(), Fl.Float.Class.num{Fl.Float.Real.div(Nms.n23(), Nms.n24(), Bool.xor(sx, sy), Fl.Float.Real{sx, N.from(Nms.n24(), gx), Vi.Low(ex)}, Fl.Float.Real{sy, N.from(Nms.n24(), gy), Vi.Low(ey)})}) : U32}
      pure.num.at(sx, ex, gx, shx, sy, ey, gy, shy, U32.to_nat(65234), {==}, fgx, mex, lshx, ta, fgy, mey, lshy, tb, somey, div.q.top(a, cb, 1n, {==}, ta, tb1))

# All 16 cases of View x View
# ---------------------------

def div.class.nan.l(+cx: Bool, b: Fl.Float.Class<Nms.n24()>) -> {Mt.Out(Nms.n73(), Fl.Float.div.class(Nms.n23(), Nms.n24(), Fl.Float.Class.nan{cx}, b)) == 2143289344 : U32}:
  match b:
    case Fl.Float.Class.nan{_}: {==}
    case Fl.Float.Class.inf{_}: {==}
    case Fl.Float.Class.zero{_}: {==}
    case Fl.Float.Class.num{_}: {==}

def div.class.nan.r(a: Fl.Float.Class<Nms.n24()>, +cy: Bool) -> {Mt.Out(Nms.n73(), Fl.Float.div.class(Nms.n23(), Nms.n24(), a, Fl.Float.Class.nan{cy})) == 2143289344 : U32}:
  match a:
    case Fl.Float.Class.nan{_}: {==}
    case Fl.Float.Class.inf{_}: {==}
    case Fl.Float.Class.zero{_}: {==}
    case Fl.Float.Class.num{_}: {==}

def pure.const(sx: Bool, sy: Bool, -x: Bool -> U32, -y: Bool -> U32,
  h00: {Div(x(False{}), y(False{})) == U32{F32.Float32.div(Me.Word.of(x(False{})), Me.Word.of(y(False{})))} : U32},
  h01: {Div(x(False{}), y(True{})) == U32{F32.Float32.div(Me.Word.of(x(False{})), Me.Word.of(y(True{})))} : U32},
  h10: {Div(x(True{}), y(False{})) == U32{F32.Float32.div(Me.Word.of(x(True{})), Me.Word.of(y(False{})))} : U32},
  h11: {Div(x(True{}), y(True{})) == U32{F32.Float32.div(Me.Word.of(x(True{})), Me.Word.of(y(True{})))} : U32}) ->
  {Div(x(sx), y(sy)) == U32{F32.Float32.div(Me.Word.of(x(sx)), Me.Word.of(y(sy)))} : U32}:
  match sx sy:
    case False{} False{}: h00
    case False{} True{}: h01
    case True{} False{}: h10
    case True{} True{}: h11

def pure.view(+x: U32, +y: U32, vx: Vi.View<x>, vy: Vi.View<y>) ->
  {Div(x, y) == U32{F32.Float32.div(Me.Word.of(x), Me.Word.of(y))} : U32}:
  match vx vy:
    case Vi.View.nan{+cx, +clx, +gtx} _:
      %Equal.sym(U32, Div(x, y), 2143289344, Cm.times.at.nan.l(Cm.Sign.xor(x, y), Vi.Abs(x), Swap(Vi.Abs(y)), Div.num(x, y), gtx)) : {_ == Mt.Out(Nms.n73(), Fl.Float.div.class(Nms.n23(), Nms.n24(), Cl.Class(Me.Word.of(x)), Cl.Class(Me.Word.of(y)))) : U32}
      %Equal.sym(Fl.Float.Class<Nms.n24()>, Cl.Class(Me.Word.of(x)), Fl.Float.Class.nan{cx}, clx) : {2143289344 == Mt.Out(Nms.n73(), Fl.Float.div.class(Nms.n23(), Nms.n24(), _, Cl.Class(Me.Word.of(y)))) : U32}
      Equal.sym(U32, Mt.Out(Nms.n73(), Fl.Float.div.class(Nms.n23(), Nms.n24(), Fl.Float.Class.nan{cx}, Cl.Class(Me.Word.of(y)))), 2143289344, div.class.nan.l(cx, Cl.Class(Me.Word.of(y))))
    case _ Vi.View.nan{+cy, +cly, +gty}:
      +esw = swap.keep(Vi.Abs(y), Cm.u32.gt.nz(Vi.Abs(y), gty), Cm.u32.cmp.ne.gt(Vi.Abs(y), 2139095040, gty))
      +ediv : {Div(x, y) == 2143289344 : U32} = (%Equal.sym(U32, Swap(Vi.Abs(y)), Vi.Abs(y), esw) : {Cm.Times.at(Cm.Sign.xor(x, y), Vi.Abs(x), _, Div.num(x, y)) == 2143289344 : U32}; Cm.times.at.nan.r(Cm.Sign.xor(x, y), Vi.Abs(x), Vi.Abs(y), Div.num(x, y), gty))
      %Equal.sym(U32, Div(x, y), 2143289344, ediv) : {_ == Mt.Out(Nms.n73(), Fl.Float.div.class(Nms.n23(), Nms.n24(), Cl.Class(Me.Word.of(x)), Cl.Class(Me.Word.of(y)))) : U32}
      %Equal.sym(Fl.Float.Class<Nms.n24()>, Cl.Class(Me.Word.of(y)), Fl.Float.Class.nan{cy}, cly) : {2143289344 == Mt.Out(Nms.n73(), Fl.Float.div.class(Nms.n23(), Nms.n24(), Cl.Class(Me.Word.of(x)), _)) : U32}
      Equal.sym(U32, Mt.Out(Nms.n73(), Fl.Float.div.class(Nms.n23(), Nms.n24(), Cl.Class(Me.Word.of(x)), Fl.Float.Class.nan{cy})), 2143289344, div.class.nan.r(Cl.Class(Me.Word.of(x)), cy))
    case Vi.View.zero{+sx, +hx} Vi.View.zero{+sy, +hy}:
      %Equal.sym(U32, x, Ro.Sign(sx), hx) : {Div(_, y) == U32{F32.Float32.div(Me.Word.of(_), Me.Word.of(y))} : U32}
      %Equal.sym(U32, y, Ro.Sign(sy), hy) : {Div(Ro.Sign(sx), _) == U32{F32.Float32.div(Me.Word.of(Ro.Sign(sx)), Me.Word.of(_))} : U32}
      pure.const(sx, sy, s => Ro.Sign(s), s => Ro.Sign(s), {==}, {==}, {==}, {==})
    case Vi.View.inf{+sx, +hx} Vi.View.inf{+sy, +hy}:
      %Equal.sym(U32, x, U32{Fi.Inf(sx)}, hx) : {Div(_, y) == U32{F32.Float32.div(Me.Word.of(_), Me.Word.of(y))} : U32}
      %Equal.sym(U32, y, U32{Fi.Inf(sy)}, hy) : {Div(U32{Fi.Inf(sx)}, _) == U32{F32.Float32.div(Me.Word.of(U32{Fi.Inf(sx)}), Me.Word.of(_))} : U32}
      pure.const(sx, sy, s => U32{Fi.Inf(s)}, s => U32{Fi.Inf(s)}, {==}, {==}, {==}, {==})
    case Vi.View.inf{+sx, +hx} Vi.View.zero{+sy, +hy}:
      %Equal.sym(U32, x, U32{Fi.Inf(sx)}, hx) : {Div(_, y) == U32{F32.Float32.div(Me.Word.of(_), Me.Word.of(y))} : U32}
      %Equal.sym(U32, y, Ro.Sign(sy), hy) : {Div(U32{Fi.Inf(sx)}, _) == U32{F32.Float32.div(Me.Word.of(U32{Fi.Inf(sx)}), Me.Word.of(_))} : U32}
      pure.const(sx, sy, s => U32{Fi.Inf(s)}, s => Ro.Sign(s), {==}, {==}, {==}, {==})
    case Vi.View.zero{+sx, +hx} Vi.View.inf{+sy, +hy}:
      %Equal.sym(U32, x, Ro.Sign(sx), hx) : {Div(_, y) == U32{F32.Float32.div(Me.Word.of(_), Me.Word.of(y))} : U32}
      %Equal.sym(U32, y, U32{Fi.Inf(sy)}, hy) : {Div(Ro.Sign(sx), _) == U32{F32.Float32.div(Me.Word.of(Ro.Sign(sx)), Me.Word.of(_))} : U32}
      pure.const(sx, sy, s => Ro.Sign(s), s => U32{Fi.Inf(s)}, {==}, {==}, {==}, {==})
    case Vi.View.zero{+sx, +hx} Vi.View.number{+sy, +ey, +gy, Vi.Number{+szy, +cly, _, _, +ally, +somey, _, _, _, +lessy}}:
      %Equal.sym(U32, x, Ro.Sign(sx), hx) : {Div(_, y) == U32{F32.Float32.div(Me.Word.of(_), Me.Word.of(y))} : U32}
      +sf = Cm.Sign.xor(Ro.Sign(sx), y)
      +yninf = Cm.u32.cmp.ne.lt(Vi.Abs(y), 2139095040, lessy)
      %Equal.sym(U32, Vi.Abs(Ro.Sign(sx)), 0, Cm.abs.zero(sx)) : {Cm.Times.at(sf, _, Swap(Vi.Abs(y)), Div.num(Ro.Sign(sx), y)) == Mt.Out(Nms.n73(), Fl.Float.div.class(Nms.n23(), Nms.n24(), Cl.Class(Me.Word.of(Ro.Sign(sx))), Cl.Class(Me.Word.of(y)))) : U32}
      %Equal.sym(U32, Swap(Vi.Abs(y)), Vi.Abs(y), swap.keep(Vi.Abs(y), Cm.num.abs.nz(y, sy, ey, gy, szy, ally, somey), yninf)) : {Cm.Times.at(sf, 0, _, Div.num(Ro.Sign(sx), y)) == Mt.Out(Nms.n73(), Fl.Float.div.class(Nms.n23(), Nms.n24(), Cl.Class(Me.Word.of(Ro.Sign(sx))), Cl.Class(Me.Word.of(y)))) : U32}
      %Equal.sym(U32, Cm.Times.at(sf, 0, Vi.Abs(y), Div.num(Ro.Sign(sx), y)), sf, Cm.times.at.zero.num(sf, Vi.Abs(y), Div.num(Ro.Sign(sx), y), Cm.u32.lt.nlt(Vi.Abs(y), 2139095040, lessy), yninf)) : {_ == Mt.Out(Nms.n73(), Fl.Float.div.class(Nms.n23(), Nms.n24(), Cl.Class(Me.Word.of(Ro.Sign(sx))), Cl.Class(Me.Word.of(y)))) : U32}
      %Equal.sym(Fl.Float.Class<Nms.n24()>, Cl.Class(Me.Word.of(Ro.Sign(sx))), Fl.Float.Class.zero{sx}, Cm.zero.class(sx)) : {sf == Mt.Out(Nms.n73(), Fl.Float.div.class(Nms.n23(), Nms.n24(), _, Cl.Class(Me.Word.of(y)))) : U32}
      %Equal.sym(Fl.Float.Class<Nms.n24()>, Cl.Class(Me.Word.of(y)), Mt.Num(Nms.n23(), sy, gy, Vi.Low(ey)), cly) : {sf == Mt.Out(Nms.n73(), Fl.Float.div.class(Nms.n23(), Nms.n24(), Fl.Float.Class.zero{sx}, _)) : U32}
      Equal.trans(U32, sf, Ro.Sign(Bool.xor(sx, sy)), Mt.Out(Nms.n73(), Fl.Float.Class.zero{Bool.xor(sx, sy)}),
        Cm.sign.eq(Ro.Sign(sx), y, sx, sy, Cm.sig.zero(sx), Cm.num.sig(y, sy, ey, gy, szy)),
        Equal.sym(U32, Mt.Out(Nms.n73(), Fl.Float.Class.zero{Bool.xor(sx, sy)}), Ro.Sign(Bool.xor(sx, sy)), Mt.out.zero(Nms.n73(), Bool.xor(sx, sy))))
    case Vi.View.number{+sx, +ex, +gx, Vi.Number{+szx, +clx, _, _, +allx, +somex, _, _, _, +lessx}} Vi.View.zero{+sy, +hy}:
      %Equal.sym(U32, y, Ro.Sign(sy), hy) : {Div(x, _) == U32{F32.Float32.div(Me.Word.of(x), Me.Word.of(_))} : U32}
      +sf = Cm.Sign.xor(x, Ro.Sign(sy))
      %Equal.sym(U32, Swap(Vi.Abs(Ro.Sign(sy))), 2139095040, Equal.cong(U32, U32, a => Swap(a), Vi.Abs(Ro.Sign(sy)), 0, Cm.abs.zero(sy))) : {Cm.Times.at(sf, Vi.Abs(x), _, Div.num(x, Ro.Sign(sy))) == Mt.Out(Nms.n73(), Fl.Float.div.class(Nms.n23(), Nms.n24(), Cl.Class(Me.Word.of(x)), Cl.Class(Me.Word.of(Ro.Sign(sy))))) : U32}
      %Equal.sym(U32, Cm.Times.at(sf, Vi.Abs(x), 2139095040, Div.num(x, Ro.Sign(sy))), Ro.Round(sf, 1000, 1), Cm.times.at.num.inf(sf, Vi.Abs(x), Div.num(x, Ro.Sign(sy)), Cm.u32.lt.nlt(Vi.Abs(x), 2139095040, lessx), Cm.u32.cmp.ne.lt(Vi.Abs(x), 2139095040, lessx), Cm.num.abs.nz(x, sx, ex, gx, szx, allx, somex))) : {_ == Mt.Out(Nms.n73(), Fl.Float.div.class(Nms.n23(), Nms.n24(), Cl.Class(Me.Word.of(x)), Cl.Class(Me.Word.of(Ro.Sign(sy))))) : U32}
      %Equal.sym(Fl.Float.Class<Nms.n24()>, Cl.Class(Me.Word.of(x)), Mt.Num(Nms.n23(), sx, gx, Vi.Low(ex)), clx) : {Ro.Round(sf, 1000, 1) == Mt.Out(Nms.n73(), Fl.Float.div.class(Nms.n23(), Nms.n24(), _, Cl.Class(Me.Word.of(Ro.Sign(sy))))) : U32}
      %Equal.sym(Fl.Float.Class<Nms.n24()>, Cl.Class(Me.Word.of(Ro.Sign(sy))), Fl.Float.Class.zero{sy}, Cm.zero.class(sy)) : {Ro.Round(sf, 1000, 1) == Mt.Out(Nms.n73(), Fl.Float.div.class(Nms.n23(), Nms.n24(), Mt.Num(Nms.n23(), sx, gx, Vi.Low(ex)), _)) : U32}
      %Equal.sym(U32, sf, Ro.Sign(Bool.xor(sx, sy)), Cm.sign.eq(x, Ro.Sign(sy), sx, sy, Cm.num.sig(x, sx, ex, gx, szx), Cm.sig.zero(sy))) : {Ro.Round(_, 1000, 1) == Mt.Out(Nms.n73(), Fl.Float.Class.inf{Bool.xor(sx, sy)}) : U32}
      Equal.trans(U32, Ro.Round(Ro.Sign(Bool.xor(sx, sy)), 1000, 1), U32.or(2139095040, Ro.Sign(Bool.xor(sx, sy))), Mt.Out(Nms.n73(), Fl.Float.Class.inf{Bool.xor(sx, sy)}),
        Cm.round.inf(Bool.xor(sx, sy)), Equal.sym(U32, Mt.Out(Nms.n73(), Fl.Float.Class.inf{Bool.xor(sx, sy)}), U32.or(2139095040, Ro.Sign(Bool.xor(sx, sy))), Mt.out.inf(Nms.n73(), Bool.xor(sx, sy))))
    case Vi.View.inf{+sx, +hx} Vi.View.number{+sy, +ey, +gy, Vi.Number{+szy, +cly, _, _, +ally, +somey, _, _, _, +lessy}}:
      %Equal.sym(U32, x, U32{Fi.Inf(sx)}, hx) : {Div(_, y) == U32{F32.Float32.div(Me.Word.of(_), Me.Word.of(y))} : U32}
      +sf = Cm.Sign.xor(U32{Fi.Inf(sx)}, y)
      +ynz = Cm.num.abs.nz(y, sy, ey, gy, szy, ally, somey)
      %Equal.sym(U32, Vi.Abs(U32{Fi.Inf(sx)}), 2139095040, Cm.abs.inf(sx)) : {Cm.Times.at(sf, _, Swap(Vi.Abs(y)), Div.num(U32{Fi.Inf(sx)}, y)) == Mt.Out(Nms.n73(), Fl.Float.div.class(Nms.n23(), Nms.n24(), Cl.Class(Me.Word.of(U32{Fi.Inf(sx)})), Cl.Class(Me.Word.of(y)))) : U32}
      %Equal.sym(U32, Swap(Vi.Abs(y)), Vi.Abs(y), swap.keep(Vi.Abs(y), ynz, Cm.u32.cmp.ne.lt(Vi.Abs(y), 2139095040, lessy))) : {Cm.Times.at(sf, 2139095040, _, Div.num(U32{Fi.Inf(sx)}, y)) == Mt.Out(Nms.n73(), Fl.Float.div.class(Nms.n23(), Nms.n24(), Cl.Class(Me.Word.of(U32{Fi.Inf(sx)})), Cl.Class(Me.Word.of(y)))) : U32}
      %Equal.sym(U32, Cm.Times.at(sf, 2139095040, Vi.Abs(y), Div.num(U32{Fi.Inf(sx)}, y)), Ro.Round(sf, 1000, 1), Cm.times.at.inf.num(sf, Vi.Abs(y), Div.num(U32{Fi.Inf(sx)}, y), Cm.u32.lt.nlt(Vi.Abs(y), 2139095040, lessy), ynz)) : {_ == Mt.Out(Nms.n73(), Fl.Float.div.class(Nms.n23(), Nms.n24(), Cl.Class(Me.Word.of(U32{Fi.Inf(sx)})), Cl.Class(Me.Word.of(y)))) : U32}
      %Equal.sym(Fl.Float.Class<Nms.n24()>, Cl.Class(Me.Word.of(U32{Fi.Inf(sx)})), Fl.Float.Class.inf{sx}, Cm.inf.class(sx)) : {Ro.Round(sf, 1000, 1) == Mt.Out(Nms.n73(), Fl.Float.div.class(Nms.n23(), Nms.n24(), _, Cl.Class(Me.Word.of(y)))) : U32}
      %Equal.sym(Fl.Float.Class<Nms.n24()>, Cl.Class(Me.Word.of(y)), Mt.Num(Nms.n23(), sy, gy, Vi.Low(ey)), cly) : {Ro.Round(sf, 1000, 1) == Mt.Out(Nms.n73(), Fl.Float.div.class(Nms.n23(), Nms.n24(), Fl.Float.Class.inf{sx}, _)) : U32}
      %Equal.sym(U32, sf, Ro.Sign(Bool.xor(sx, sy)), Cm.sign.eq(U32{Fi.Inf(sx)}, y, sx, sy, Cm.sig.inf(sx), Cm.num.sig(y, sy, ey, gy, szy))) : {Ro.Round(_, 1000, 1) == Mt.Out(Nms.n73(), Fl.Float.Class.inf{Bool.xor(sx, sy)}) : U32}
      Equal.trans(U32, Ro.Round(Ro.Sign(Bool.xor(sx, sy)), 1000, 1), U32.or(2139095040, Ro.Sign(Bool.xor(sx, sy))), Mt.Out(Nms.n73(), Fl.Float.Class.inf{Bool.xor(sx, sy)}),
        Cm.round.inf(Bool.xor(sx, sy)), Equal.sym(U32, Mt.Out(Nms.n73(), Fl.Float.Class.inf{Bool.xor(sx, sy)}), U32.or(2139095040, Ro.Sign(Bool.xor(sx, sy))), Mt.out.inf(Nms.n73(), Bool.xor(sx, sy))))
    case Vi.View.number{+sx, +ex, +gx, Vi.Number{+szx, +clx, _, _, +allx, +somex, _, _, _, +lessx}} Vi.View.inf{+sy, +hy}:
      %Equal.sym(U32, y, U32{Fi.Inf(sy)}, hy) : {Div(x, _) == U32{F32.Float32.div(Me.Word.of(x), Me.Word.of(_))} : U32}
      +sf = Cm.Sign.xor(x, U32{Fi.Inf(sy)})
      %Equal.sym(U32, Swap(Vi.Abs(U32{Fi.Inf(sy)})), 0, Equal.cong(U32, U32, a => Swap(a), Vi.Abs(U32{Fi.Inf(sy)}), 2139095040, Cm.abs.inf(sy))) : {Cm.Times.at(sf, Vi.Abs(x), _, Div.num(x, U32{Fi.Inf(sy)})) == Mt.Out(Nms.n73(), Fl.Float.div.class(Nms.n23(), Nms.n24(), Cl.Class(Me.Word.of(x)), Cl.Class(Me.Word.of(U32{Fi.Inf(sy)})))) : U32}
      %Equal.sym(U32, Cm.Times.at(sf, Vi.Abs(x), 0, Div.num(x, U32{Fi.Inf(sy)})), sf, Cm.times.at.num.zero(sf, Vi.Abs(x), Div.num(x, U32{Fi.Inf(sy)}), Cm.u32.lt.nlt(Vi.Abs(x), 2139095040, lessx), Cm.u32.cmp.ne.lt(Vi.Abs(x), 2139095040, lessx), Cm.num.abs.nz(x, sx, ex, gx, szx, allx, somex))) : {_ == Mt.Out(Nms.n73(), Fl.Float.div.class(Nms.n23(), Nms.n24(), Cl.Class(Me.Word.of(x)), Cl.Class(Me.Word.of(U32{Fi.Inf(sy)})))) : U32}
      %Equal.sym(Fl.Float.Class<Nms.n24()>, Cl.Class(Me.Word.of(x)), Mt.Num(Nms.n23(), sx, gx, Vi.Low(ex)), clx) : {sf == Mt.Out(Nms.n73(), Fl.Float.div.class(Nms.n23(), Nms.n24(), _, Cl.Class(Me.Word.of(U32{Fi.Inf(sy)})))) : U32}
      %Equal.sym(Fl.Float.Class<Nms.n24()>, Cl.Class(Me.Word.of(U32{Fi.Inf(sy)})), Fl.Float.Class.inf{sy}, Cm.inf.class(sy)) : {sf == Mt.Out(Nms.n73(), Fl.Float.div.class(Nms.n23(), Nms.n24(), Mt.Num(Nms.n23(), sx, gx, Vi.Low(ex)), _)) : U32}
      Equal.trans(U32, sf, Ro.Sign(Bool.xor(sx, sy)), Mt.Out(Nms.n73(), Fl.Float.Class.zero{Bool.xor(sx, sy)}),
        Cm.sign.eq(x, U32{Fi.Inf(sy)}, sx, sy, Cm.num.sig(x, sx, ex, gx, szx), Cm.sig.inf(sy)),
        Equal.sym(U32, Mt.Out(Nms.n73(), Fl.Float.Class.zero{Bool.xor(sx, sy)}), Ro.Sign(Bool.xor(sx, sy)), Mt.out.zero(Nms.n73(), Bool.xor(sx, sy))))
    case Vi.View.number{+sx, +ex, +gx, Vi.Number{+szx, +clx, +fgx, +mex, +allx, +somex, _, _, Tuple{+dvx, +dex}, +lessx}} Vi.View.number{+sy, +ey, +gy, Vi.Number{+szy, +cly, +fgy, +mey, +ally, +somey, _, _, Tuple{+dvy, +dey}, +lessy}}:
      +sf = Cm.Sign.xor(x, y)
      +ynz = Cm.num.abs.nz(y, sy, ey, gy, szy, ally, somey)
      +yninf = Cm.u32.cmp.ne.lt(Vi.Abs(y), 2139095040, lessy)
      +esw = swap.keep(Vi.Abs(y), ynz, yninf)
      +rn = Ro.Round(sf, DivFE(Cm.AllE(Vi.Abs(x)), Cm.AllE(Vi.Abs(y))), DivFM(Cm.AllV(Vi.Abs(x)), Cm.AllV(Vi.Abs(y))))
      %Equal.sym(U32, Swap(Vi.Abs(y)), Vi.Abs(y), esw) : {Cm.Times.at(sf, Vi.Abs(x), _, Ro.Round(sf, DivFE(Cm.AllE(Vi.Abs(x)), Cm.AllE(_)), DivFM(Cm.AllV(Vi.Abs(x)), Cm.AllV(_)))) == Mt.Out(Nms.n73(), Fl.Float.div.class(Nms.n23(), Nms.n24(), Cl.Class(Me.Word.of(x)), Cl.Class(Me.Word.of(y)))) : U32}
      %Equal.sym(U32, Cm.Times.at(sf, Vi.Abs(x), Vi.Abs(y), rn), rn, Cm.times.at.num.num(sf, Vi.Abs(x), Vi.Abs(y), rn,
        Cm.u32.lt.nlt(Vi.Abs(x), 2139095040, lessx), Cm.u32.lt.nlt(Vi.Abs(y), 2139095040, lessy),
        Cm.u32.cmp.ne.lt(Vi.Abs(x), 2139095040, lessx), yninf, Cm.num.abs.nz(x, sx, ex, gx, szx, allx, somex), ynz)) : {_ == Mt.Out(Nms.n73(), Fl.Float.div.class(Nms.n23(), Nms.n24(), Cl.Class(Me.Word.of(x)), Cl.Class(Me.Word.of(y)))) : U32}
      %Equal.sym(Fl.Float.Class<Nms.n24()>, Cl.Class(Me.Word.of(x)), Mt.Num(Nms.n23(), sx, gx, Vi.Low(ex)), clx) : {rn == Mt.Out(Nms.n73(), Fl.Float.div.class(Nms.n23(), Nms.n24(), _, Cl.Class(Me.Word.of(y)))) : U32}
      %Equal.sym(Fl.Float.Class<Nms.n24()>, Cl.Class(Me.Word.of(y)), Mt.Num(Nms.n23(), sy, gy, Vi.Low(ey)), cly) : {rn == Mt.Out(Nms.n73(), Fl.Float.div.class(Nms.n23(), Nms.n24(), Mt.Num(Nms.n23(), sx, gx, Vi.Low(ex)), _)) : U32}
      %Equal.sym(U32, sf, Ro.Sign(Bool.xor(sx, sy)), Cm.sign.eq(x, y, sx, sy, Cm.num.sig(x, sx, ex, gx, szx), Cm.num.sig(y, sy, ey, gy, szy))) :
        {Ro.Round(_, DivFE(Cm.AllE(Vi.Abs(x)), Cm.AllE(Vi.Abs(y))), DivFM(Cm.AllV(Vi.Abs(x)), Cm.AllV(Vi.Abs(y)))) == Mt.Out(Nms.n73(), Fl.Float.Class.num{Fl.Float.Real.div(Nms.n23(), Nms.n24(), Bool.xor(sx, sy), Fl.Float.Real{sx, N.from(Nms.n24(), gx), Vi.Low(ex)}, Fl.Float.Real{sy, N.from(Nms.n24(), gy), Vi.Low(ey)})}) : U32}
      pure.num.norm(x, sx, ex, gx, fgx, mex, y, sy, ey, gy, fgy, mey, somey,
        norm.of(Vi.Abs(x), ex, gx, dvx, dex, Cm.some.nz(Nms.n24(), gx, fgx, somex)),
        norm.of(Vi.Abs(y), ey, gy, dvy, dey, Cm.some.nz(Nms.n24(), gy, fgy, somey)))

# LAW: div gives Float32.div
def div() -> Lw.Law(F32.Flo.div{}):
  Fls.turn(F32.Flo.div{}, +o => +m => +x1 => +x2 => +y1 => +y2 => +u => +w => +fs => +fe => +fm => +hc =>
    run(o, m, x1, x2, y1, y2, x1, u, w, fs, fe, fm, Lw.Bits(F32.Flo.div{}, x1, y1), hc, pure.view(x1, y1, Vi.view(x1), Vi.view(y1))))
