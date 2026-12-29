import Base
import ../../../../../Shared/num/float.bend as Fl
import ../../../../../Shared/f32.bend as F32
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Shared/proofs/num.bend as N
import ../../../../../Shared/proofs/numop.bend as Q
import ../../../../../Shared/proofs/sums.bend as Su
import ../../../Model/shared/memory.bend as Mm
import ../../../Shader/proofs/meaning.bend as Me
import ../../impl.bend as Ma
import ../run.bend as R
import ../operand.bend as O
import ../../../../../Shared/proofs/linear.bend as Li
import ../../../../../Shared/proofs/u32_group.bend as Gr
import ./digits.bend as Dg
import ./numbers.bend as Nu
import ./nearest.bend as Ne
import ./round.bend as Ro
import ./rounded.bend as Rd
import ./state.bend as St
import ./rround.bend as Rr
import ./law.bend as Lw
import ./floats.bend as Fls

# Conversion of a U32 to F32
# ==========================

def off.fits.of(+c: Nat, +fc: Nu.Fits(c), +e: {65536 == Gr.U(c) : U32}) -> Ne.Fits(30n, c):
  Dg.fits.halved(30n, 0n, c,
    (%Rd.zero.of(Q.halved(30n, c), N.fits.le(32n, Q.halved(30n, c), c, Ro.halved.le(30n, c), fc),
      (%Nu.right(30n, c, fc) : {0 == _ : U32};
       %e : {0 == O.Right(_, 30n) : U32};
       {==})) : Ne.Fits(0n, _); {==}))

def off.eq(+c: Nat, h: {c == U32.to_nat(65536) : Nat}) -> {65536 == Gr.U(c) : U32}:
  %Equal.sym(Nat, c, U32.to_nat(65536), h) : {65536 == Gr.U(_) : U32}
  Nu.of(65536)

def off.fits(+c: Nat, h: {c == U32.to_nat(65536) : Nat}) -> Ne.Fits(30n, c):
  %Equal.sym(Nat, c, U32.to_nat(65536), h) : Ne.Fits(30n, _)
  off.fits.of(U32.to_nat(65536), Nu.to.fits(65536), Nu.of(65536))

def sum.fits(+c: Nat, +k: Nat, +hc: {c == U32.to_nat(65536) : Nat}, l: Li.Le(k, 31n)) -> Ne.Fits(31n, Nat.add(c, k)):
  Su.fits.sum(c, k, 30n, off.fits(c, hc), N.fits.le(30n, k, 31n, l, {==}))

def off.sum(+c: Nat, +k: Nat, +e: {65536 == Gr.U(c) : U32}) -> {U32.add(65536, Gr.U(k)) == Gr.U(Nat.add(c, k)) : U32}:
  %Equal.sym(U32, 65536, Gr.U(c), e) : {U32.add(_, Gr.U(k)) == Gr.U(Nat.add(c, k)) : U32}
  Equal.sym(U32, Gr.U(Nat.add(c, k)), U32.add(Gr.U(c), Gr.U(k)), Gr.nat(c, k))

def pos.at(+m: Nat, +c: Nat, +fm: Nu.Fits(m), +hc: {c == U32.to_nat(65536) : Nat}, +k: Nat, +top: Dg.Top(k, m), +le: Li.Le(1n+k, 32n)) -> {Ro.Round(0, 158, Gr.U(m)) == U32{F32.Float32.convert(N.from(32n, m))} : U32}:
  Equal.trans(U32, Ro.Round(0, 158, Gr.U(m)), U32{Ne.Near(False{}, k, m, 65536)}, U32{F32.Float32.convert(N.from(32n, m))},
    Rd.round(False{}, 65536, m, k, Nat.add(c, k), top, le, sum.fits(c, k, hc, le), off.sum(c, k, off.eq(c, hc))),
    Equal.cong(Word(32n), U32, w => U32{w}, Ne.Near(False{}, k, m, 65536), F32.Float32.convert(N.from(32n, m)),
      Equal.sym(Word(32n), Fl.Float.round(23n, 8n, 32n, Fl.Float.Real{False{}, N.from(32n, m), 65536}), Ne.Near(False{}, k, m, 65536),
        Ne.round(31n, False{}, m, 65536, k, top, fm, le))))

def pos.of(+m: Nat, +c: Nat, +fm: Nu.Fits(m), +hc: {c == U32.to_nat(65536) : Nat}, h: Dg.Some(32n, m)) -> {Ro.Round(0, 158, Gr.U(m)) == U32{F32.Float32.convert(N.from(32n, m))} : U32}:
  match h:
    case (+k, (top, le)):
      pos.at(m, c, fm, hc, k, top, le)

def nat.eq(m: Nat, +fm: Nu.Fits(m)) -> {Ro.Round(0, 158, Gr.U(m)) == U32{F32.Float32.convert(N.from(32n, m))} : U32}:
  match m:
    case 0n:
      {==}
    case 1n++p:
      pos.of(1n+p, U32.to_nat(65536), fm, {==}, Dg.some(32n, p, fm))

def word.of(+x: U32) -> {Me.Word.of(x) == N.from(32n, U32.to_nat(x)) : Word(32n)}:
  Equal.cong(U32, Word(32n), w => Me.Word.of(w), x, Gr.U(U32.to_nat(x)), Nu.of(x))

def pure(+x: U32) -> {Ro.Round(0, 158, x) == U32{F32.Float32.convert(Me.Word.of(x))} : U32}:
  %Equal.sym(Word(32n), Me.Word.of(x), N.from(32n, U32.to_nat(x)), word.of(x)) : {Ro.Round(0, 158, x) == U32{F32.Float32.convert(_)} : U32}
  %Equal.sym(U32, x, Gr.U(U32.to_nat(x)), Nu.of(x)) : {Ro.Round(0, 158, _) == U32{F32.Float32.convert(N.from(32n, U32.to_nat(x)))} : U32}
  nat.eq(U32.to_nat(x), Nu.to.fits(x))

def run(+o: St.Frame, +m: Mm.Buffers, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32, +r: U32, +e: {Ro.Round(0, 158, xl) == r : U32}) ->
  St.Ends(o, m, r, R.Run(Ma.Float.nat(), 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m)):
  R.set(e0 => St.Ends(o, m, r, e0), Ma.FS(), Ma.K(0), Ma.Let(Ma.FE(), Ma.K(158), Ma.Let(Ma.FM(), Ma.X(), Ma.Float.round())), 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, 0, {==},
  R.set(e0 => St.Ends(o, m, r, e0), Ma.FE(), Ma.K(158), Ma.Let(Ma.FM(), Ma.X(), Ma.Float.round()), 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, 0, fe, fm), m, 158, {==},
  R.set(e0 => St.Ends(o, m, r, e0), Ma.FM(), Ma.X(), Ma.Float.round(), 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, 0, 158, fm), m, xl, {==},
  Rr.round(o, m, xl, xh, yl, yh, rl, u, w, 0, 158, xl, r, e))))

# LAW: convert gives Float32.convert
def convert() -> Lw.Law(F32.Flo.convert{}):
  Fls.turn(F32.Flo.convert{}, +o => +m => +x1 => +x2 => +y1 => +y2 => +u => +w => +fs => +fe => +fm => _ =>
    run(o, m, x1, x2, y1, y2, x1, u, w, fs, fe, fm, Lw.Bits(F32.Flo.convert{}, x1, y1), pure(x1)))
