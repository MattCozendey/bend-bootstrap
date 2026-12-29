import Base
import ../../../../../Shared/proofs/kit.bend as K
import ../../../Model/shared/memory.bend as Mm
import ../../../Shader/impl.bend as Sh
import ../../../Shader/proofs/meaning.bend as Me
import ../../impl.bend as Ma
import ../run.bend as R
import ../words.bend as Wo

# The variables of the operations on floats
# =========================================

# those that no operation on floats changes; it gives no word yet
type Frame is Data:
  Frame{run: U32, left: U32, pc: U32, next: U32, fp: U32, alt: U32, sp: U32, two: U32, acc: U32, code: U32, pe: U32, pa: U32, pb: U32, pd: U32, rh: U32, to: U32, ok: U32}

def Frame.run(o: Frame) -> U32:
  match o:
    case Frame{run, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      run

def Frame.left(o: Frame) -> U32:
  match o:
    case Frame{_, left, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      left

def Frame.pc(o: Frame) -> U32:
  match o:
    case Frame{_, _, pc, _, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      pc

def Frame.next(o: Frame) -> U32:
  match o:
    case Frame{_, _, _, next, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      next

def Frame.fp(o: Frame) -> U32:
  match o:
    case Frame{_, _, _, _, fp, _, _, _, _, _, _, _, _, _, _, _, _}:
      fp

def Frame.alt(o: Frame) -> U32:
  match o:
    case Frame{_, _, _, _, _, alt, _, _, _, _, _, _, _, _, _, _, _}:
      alt

def Frame.sp(o: Frame) -> U32:
  match o:
    case Frame{_, _, _, _, _, _, sp, _, _, _, _, _, _, _, _, _, _}:
      sp

def Frame.two(o: Frame) -> U32:
  match o:
    case Frame{_, _, _, _, _, _, _, two, _, _, _, _, _, _, _, _, _}:
      two

def Frame.acc(o: Frame) -> U32:
  match o:
    case Frame{_, _, _, _, _, _, _, _, acc, _, _, _, _, _, _, _, _}:
      acc

def Frame.code(o: Frame) -> U32:
  match o:
    case Frame{_, _, _, _, _, _, _, _, _, code, _, _, _, _, _, _, _}:
      code

def Frame.pe(o: Frame) -> U32:
  match o:
    case Frame{_, _, _, _, _, _, _, _, _, _, pe, _, _, _, _, _, _}:
      pe

def Frame.pa(o: Frame) -> U32:
  match o:
    case Frame{_, _, _, _, _, _, _, _, _, _, _, pa, _, _, _, _, _}:
      pa

def Frame.pb(o: Frame) -> U32:
  match o:
    case Frame{_, _, _, _, _, _, _, _, _, _, _, _, pb, _, _, _, _}:
      pb

def Frame.pd(o: Frame) -> U32:
  match o:
    case Frame{_, _, _, _, _, _, _, _, _, _, _, _, _, pd, _, _, _}:
      pd

def Frame.rh(o: Frame) -> U32:
  match o:
    case Frame{_, _, _, _, _, _, _, _, _, _, _, _, _, _, rh, _, _}:
      rh

def Frame.to(o: Frame) -> U32:
  match o:
    case Frame{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, to, _}:
      to

def Frame.ok(o: Frame) -> U32:
  match o:
    case Frame{_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ok}:
      ok

# all of them
def V(+o: Frame, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32) -> List<&2, U32>:
  [Frame.run(o), Frame.left(o), Frame.pc(o), Frame.next(o), Frame.fp(o), Frame.alt(o), Frame.sp(o), Frame.two(o), Frame.acc(o), Frame.code(o), Frame.pe(o), Frame.pa(o), Frame.pb(o), Frame.pd(o), xl, xh, yl, yh, rl, Frame.rh(o), 0, Frame.to(o), Frame.ok(o), u, w, fs, fe, fm]

def At(+o: Frame, +m: Mm.Buffers, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32) -> R.End():
  Some{Me.St{V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m}}

# Two ways
# --------

def if.of(c: Bool, -P: R.End() -> Data, +t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +vs: List<&2, U32>, +m: Mm.Buffers, +x: U32, h: R.Is(t, vs, m, x), +e: {U32.is_ne(x, 0) == c : Bool},
  yes: {U32.is_ne(x, 0) == True{} : Bool} -> P(R.Then(R.Run(a, 0, 0, vs, m), d, 0, 0)), no: {U32.is_ne(x, 0) == False{} : Bool} -> P(R.Then(R.Run(b, 0, 0, vs, m), d, 0, 0))) -> P(R.Run(Sh.Code.if{t, a, b, d}, 0, 0, vs, m)):
  match c:
    case True{}:
      R.if.yes(P, t, a, b, d, 0, 0, vs, m, x, h, e, yes(e))
    case False{}:
      R.if.no(P, t, a, b, d, 0, 0, vs, m, x, h, e, no(e))

# by a word that is 0 or not
def if.word(-P: R.End() -> Data, +t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +vs: List<&2, U32>, +m: Mm.Buffers, +x: U32, h: R.Is(t, vs, m, x),
  yes: {U32.is_ne(x, 0) == True{} : Bool} -> P(R.Then(R.Run(a, 0, 0, vs, m), d, 0, 0)), no: {U32.is_ne(x, 0) == False{} : Bool} -> P(R.Then(R.Run(b, 0, 0, vs, m), d, 0, 0))) -> P(R.Run(Sh.Code.if{t, a, b, d}, 0, 0, vs, m)):
  if.of(U32.is_ne(x, 0), P, t, a, b, d, vs, m, x, h, {==}, yes, no)

def if.bit.of(c: Bool, -P: R.End() -> Data, +t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +vs: List<&2, U32>, +m: Mm.Buffers, +x: Bool, h: R.Is(t, vs, m, Me.Bit(x)), +e: {x == c : Bool},
  yes: {x == True{} : Bool} -> P(R.Then(R.Run(a, 0, 0, vs, m), d, 0, 0)), no: {x == False{} : Bool} -> P(R.Then(R.Run(b, 0, 0, vs, m), d, 0, 0))) -> P(R.Run(Sh.Code.if{t, a, b, d}, 0, 0, vs, m)):
  match c:
    case True{}:
      R.if.yes(P, t, a, b, d, 0, 0, vs, m, Me.Bit(x), h, Wo.bit.yes(x, e), yes(e))
    case False{}:
      R.if.no(P, t, a, b, d, 0, 0, vs, m, Me.Bit(x), h, Wo.bit.no(x, e), no(e))

# by a test
def if.bit(-P: R.End() -> Data, +t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +vs: List<&2, U32>, +m: Mm.Buffers, +x: Bool, h: R.Is(t, vs, m, Me.Bit(x)),
  yes: {x == True{} : Bool} -> P(R.Then(R.Run(a, 0, 0, vs, m), d, 0, 0)), no: {x == False{} : Bool} -> P(R.Then(R.Run(b, 0, 0, vs, m), d, 0, 0))) -> P(R.Run(Sh.Code.if{t, a, b, d}, 0, 0, vs, m)):
  if.bit.of(x, P, t, a, b, d, vs, m, x, h, {==}, yes, no)

def pick.yes(+c: Bool, +a: U32, +b: U32, +r: U32, h: {c == True{} : Bool}, e: {Bool.pick(U32, c, a, b) == r : U32}) -> {a == r : U32}:
  %e : {a == _ : U32}
  %Equal.sym(Bool, c, True{}, h) : {a == Bool.pick(U32, _, a, b) : U32}
  {==}

def pick.no(+c: Bool, +a: U32, +b: U32, +r: U32, h: {c == False{} : Bool}, e: {Bool.pick(U32, c, a, b) == r : U32}) -> {b == r : U32}:
  %e : {b == _ : U32}
  %Equal.sym(Bool, c, False{}, h) : {b == Bool.pick(U32, _, a, b) : U32}
  {==}

# The end
# -------

# e is the state o with r as the word that is given, and any words in the other variables
def Ends(+o: Frame, +m: Mm.Buffers, +r: U32, +e: R.End()) -> Data:
  Sigma<&2, &2, U32, xl => Sigma<&2, &2, U32, xh => Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh => Sigma<&2, &2, U32, u => Sigma<&2, &2, U32, w => Sigma<&2, &2, U32, fs => Sigma<&2, &2, U32, fe => Sigma<&2, &2, U32, fm => {e == At(o, m, xl, xh, yl, yh, r, u, w, fs, fe, fm) : R.End()}>>>>>>>>>

def ends(+o: Frame, +m: Mm.Buffers, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32, +r: U32, e: {rl == r : U32}) -> Ends(o, m, r, At(o, m, xl, xh, yl, yh, rl, u, w, fs, fe, fm)):
  (xl, (xh, (yl, (yh, (u, (w, (fs, (fe, (fm, Equal.cong(U32, R.End(), z => At(o, m, xl, xh, yl, yh, z, u, w, fs, fe, fm), rl, r, e))))))))))

# what holds at the end holds for e
def after(-P: R.End() -> Data, +o: Frame, +m: Mm.Buffers, +r: U32, +e: R.End(), h: Ends(o, m, r, e), go: @+xl: U32 -> @+xh: U32 -> @+yl: U32 -> @+yh: U32 -> @+u: U32 -> @+w: U32 -> @+fs: U32 -> @+fe: U32 -> @+fm: U32 -> P(At(o, m, xl, xh, yl, yh, r, u, w, fs, fe, fm))) -> P(e):
  (+xl, h0) = h
  (+xh, h1) = h0
  (+yl, h2) = h1
  (+yh, h3) = h2
  (+u, h4) = h3
  (+w, h5) = h4
  (+fs, h6) = h5
  (+fe, h7) = h6
  (+fm, h8) = h7
  %Equal.sym(R.End(), e, At(o, m, xl, xh, yl, yh, r, u, w, fs, fe, fm), h8) : P(_)
  go(xl)(xh)(yl)(yh)(u)(w)(fs)(fe)(fm)

# Setting one variable
# --------------------

def code.eq(-P: R.End() -> Data, +c1: Sh.Code, +c2: Sh.Code, +vs: List<&2, U32>, +m: Mm.Buffers,
  e: {c1 == c2 : Sh.Code}, h: P(R.Run(c1, 0, 0, vs, m))) -> P(R.Run(c2, 0, 0, vs, m)):
  %e : P(R.Run(_, 0, 0, vs, m))
  h

def set.xl(-P: R.End() -> Data, +o: Frame, +m: Mm.Buffers, +e: Sh.Exp, +c: Sh.Code,
  +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32,
  +x: U32, h: R.Is(e, V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, x),
  next: P(R.Run(c, 0, 0, V(o, x, xh, yl, yh, rl, u, w, fs, fe, fm), m))) ->
  P(R.Run(Ma.Let(Ma.XL(), e, c), 0, 0, V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m)):
  R.set(P, Ma.XL(), e, c, 0, 0, V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, x, h, next)

def set.xh(-P: R.End() -> Data, +o: Frame, +m: Mm.Buffers, +e: Sh.Exp, +c: Sh.Code,
  +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32,
  +x: U32, h: R.Is(e, V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, x),
  next: P(R.Run(c, 0, 0, V(o, xl, x, yl, yh, rl, u, w, fs, fe, fm), m))) ->
  P(R.Run(Ma.Let(Ma.XHi(), e, c), 0, 0, V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m)):
  R.set(P, Ma.XHi(), e, c, 0, 0, V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, x, h, next)

def set.yl(-P: R.End() -> Data, +o: Frame, +m: Mm.Buffers, +e: Sh.Exp, +c: Sh.Code,
  +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32,
  +x: U32, h: R.Is(e, V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, x),
  next: P(R.Run(c, 0, 0, V(o, xl, xh, x, yh, rl, u, w, fs, fe, fm), m))) ->
  P(R.Run(Ma.Let(Ma.YL(), e, c), 0, 0, V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m)):
  R.set(P, Ma.YL(), e, c, 0, 0, V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, x, h, next)

def set.yh(-P: R.End() -> Data, +o: Frame, +m: Mm.Buffers, +e: Sh.Exp, +c: Sh.Code,
  +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32,
  +x: U32, h: R.Is(e, V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, x),
  next: P(R.Run(c, 0, 0, V(o, xl, xh, yl, x, rl, u, w, fs, fe, fm), m))) ->
  P(R.Run(Ma.Let(Ma.YHi(), e, c), 0, 0, V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m)):
  R.set(P, Ma.YHi(), e, c, 0, 0, V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, x, h, next)

def set.rl(-P: R.End() -> Data, +o: Frame, +m: Mm.Buffers, +e: Sh.Exp, +c: Sh.Code,
  +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32,
  +x: U32, h: R.Is(e, V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, x),
  next: P(R.Run(c, 0, 0, V(o, xl, xh, yl, yh, x, u, w, fs, fe, fm), m))) ->
  P(R.Run(Ma.Let(Ma.RL(), e, c), 0, 0, V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m)):
  R.set(P, Ma.RL(), e, c, 0, 0, V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, x, h, next)

def set.u(-P: R.End() -> Data, +o: Frame, +m: Mm.Buffers, +e: Sh.Exp, +c: Sh.Code,
  +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32,
  +x: U32, h: R.Is(e, V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, x),
  next: P(R.Run(c, 0, 0, V(o, xl, xh, yl, yh, rl, x, w, fs, fe, fm), m))) ->
  P(R.Run(Ma.Let(Ma.U(), e, c), 0, 0, V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m)):
  R.set(P, Ma.U(), e, c, 0, 0, V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, x, h, next)

def set.w(-P: R.End() -> Data, +o: Frame, +m: Mm.Buffers, +e: Sh.Exp, +c: Sh.Code,
  +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32,
  +x: U32, h: R.Is(e, V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, x),
  next: P(R.Run(c, 0, 0, V(o, xl, xh, yl, yh, rl, u, x, fs, fe, fm), m))) ->
  P(R.Run(Ma.Let(Ma.W(), e, c), 0, 0, V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m)):
  R.set(P, Ma.W(), e, c, 0, 0, V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, x, h, next)

def set.fs(-P: R.End() -> Data, +o: Frame, +m: Mm.Buffers, +e: Sh.Exp, +c: Sh.Code,
  +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32,
  +x: U32, h: R.Is(e, V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, x),
  next: P(R.Run(c, 0, 0, V(o, xl, xh, yl, yh, rl, u, w, x, fe, fm), m))) ->
  P(R.Run(Ma.Let(Ma.FS(), e, c), 0, 0, V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m)):
  R.set(P, Ma.FS(), e, c, 0, 0, V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, x, h, next)

def set.fe(-P: R.End() -> Data, +o: Frame, +m: Mm.Buffers, +e: Sh.Exp, +c: Sh.Code,
  +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32,
  +x: U32, h: R.Is(e, V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, x),
  next: P(R.Run(c, 0, 0, V(o, xl, xh, yl, yh, rl, u, w, fs, x, fm), m))) ->
  P(R.Run(Ma.Let(Ma.FE(), e, c), 0, 0, V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m)):
  R.set(P, Ma.FE(), e, c, 0, 0, V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, x, h, next)

def set.fm(-P: R.End() -> Data, +o: Frame, +m: Mm.Buffers, +e: Sh.Exp, +c: Sh.Code,
  +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32,
  +x: U32, h: R.Is(e, V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, x),
  next: P(R.Run(c, 0, 0, V(o, xl, xh, yl, yh, rl, u, w, fs, fe, x), m))) ->
  P(R.Run(Ma.Let(Ma.FM(), e, c), 0, 0, V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m)):
  R.set(P, Ma.FM(), e, c, 0, 0, V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, x, h, next)
