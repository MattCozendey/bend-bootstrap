import Base
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Spirv/shared/memory.bend as Mm
import ../../../Shader/impl.bend as Sh
import ../../../Shader/proofs/meaning.bend as Me
import ../../impl.bend as Ma
import ../checks.bend as Ck
import ../run.bend as R
import ../operand.bend as O
import ../tail.bend as T
import ../writes.bend as W
import ./model.bend as Md

# Between two dispatches: what the machine keeps
# ==============================================

def Wrote(+m: Mm.Buffers, +i: U32, +x: U32, +m2: Mm.Buffers) -> Data:
  {Me.Write(m, 0, i, x) == Some{m2} : Maybe<&2, Mm.Buffers>}

# m5 is m with the variables in the words 6 to 10 of control
def Saved(+m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m5: Mm.Buffers) -> Data:
  Sigma<&2, &2, Mm.Buffers, m1 => Sigma<&2, &2, Mm.Buffers, m2 => Sigma<&2, &2, Mm.Buffers, m3 => Sigma<&2, &2, Mm.Buffers, m4 =>
    K.P2(Wrote(m, 6, pc, m1), K.P2(Wrote(m1, 7, fp, m2), K.P2(Wrote(m2, 8, alt, m3), K.P2(Wrote(m3, 9, sp, m4), Wrote(m4, 10, acc, m5)))))>>>>


# LAW: the end of a dispatch
def saves(+run: U32, +left: U32, +pc: U32, +next: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +code: U32, +pe: U32, +pa: U32, +pb: U32, +pd: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +rh: U32, +many: U32, +to: U32, +ok: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32, +m: Mm.Buffers, +m5: Mm.Buffers, h: Saved(m, pc, fp, alt, sp, acc, m5)) ->
  {Me.Code.run(Ck.Z(Ma.Machine.shader()), 0, 0, 0, [run, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m) == Some{Me.St{[run, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m5}} : Maybe<&2, Me.St>}:
  (+m1, h1) = h
  (+m2, h2) = h1
  (+m3, h3) = h2
  (+m4, h4) = h3
  (w1, h5) = h4
  (w2, h6) = h5
  (w3, h7) = h6
  (w4, w5) = h7
    R.put(e => {R.Then(e, Ma.End(), 0, 0) == Some{Me.St{[run, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m5}} : R.End()}, 0, Ma.K(6), Ma.V(Ma.Pc()), Ma.Put(0, Ma.K(7), Ma.V(Ma.Fp()), Ma.Put(0, Ma.K(8), Ma.V(Ma.Alt()), Ma.Put(0, Ma.K(9), Ma.V(Ma.Sp()), Ma.Put(0, Ma.K(10), Ma.V(Ma.Acc()), Ma.End())))), 0, 0, [run, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m, 6, pc, m1, {==}, {==}, w1,
    R.put(e => {R.Then(e, Ma.End(), 0, 0) == Some{Me.St{[run, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m5}} : R.End()}, 0, Ma.K(7), Ma.V(Ma.Fp()), Ma.Put(0, Ma.K(8), Ma.V(Ma.Alt()), Ma.Put(0, Ma.K(9), Ma.V(Ma.Sp()), Ma.Put(0, Ma.K(10), Ma.V(Ma.Acc()), Ma.End()))), 0, 0, [run, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m1, 7, fp, m2, {==}, {==}, w2,
    R.put(e => {R.Then(e, Ma.End(), 0, 0) == Some{Me.St{[run, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m5}} : R.End()}, 0, Ma.K(8), Ma.V(Ma.Alt()), Ma.Put(0, Ma.K(9), Ma.V(Ma.Sp()), Ma.Put(0, Ma.K(10), Ma.V(Ma.Acc()), Ma.End())), 0, 0, [run, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m2, 8, alt, m3, {==}, {==}, w3,
    R.put(e => {R.Then(e, Ma.End(), 0, 0) == Some{Me.St{[run, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m5}} : R.End()}, 0, Ma.K(9), Ma.V(Ma.Sp()), Ma.Put(0, Ma.K(10), Ma.V(Ma.Acc()), Ma.End()), 0, 0, [run, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m3, 9, sp, m4, {==}, {==}, w4,
    R.put(e => {R.Then(e, Ma.End(), 0, 0) == Some{Me.St{[run, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m5}} : R.End()}, 0, Ma.K(10), Ma.V(Ma.Acc()), Ma.End(), 0, 0, [run, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m4, 10, acc, m5, {==}, {==}, w5,
      {==})))))

# The start of a dispatch
# -----------------------

# the variables of the machine when it goes on
def Woken(left: U32, pc: U32, +fp: U32, alt: U32, sp: U32, two: U32, acc: U32) -> List<&2, U32>:
  [1, left, pc, 0, fp, alt, sp, two, acc, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, fp, 0, 0, 0, 0]

def half(x: U32) -> {Me.Bin.eval(Sh.Bin.shr{}, x, 1) == Some{O.Right(x, 1n)} : Maybe<&2, U32>}:
  match x:
    case U32{_}:
      {==}

def pick.yes(+x: U32, +y: U32, +z: U32, h: {U32.is_ne(x, 0) == True{} : Bool}) -> {Me.Pick(x, y, z) == y : U32}:
  %Equal.sym(Bool, U32.is_ne(x, 0), True{}, h) : {Bool.pick(U32, _, y, z) == y : U32}
  {==}

# a word that the last dispatch kept: u, which is not 0, is the variable U
def kept(+i: U32, +d: Sh.Exp, +vs: List<&2, U32>, +m: Mm.Buffers, +u: U32, +x: U32, +z: U32, nz: {U32.is_ne(u, 0) == True{} : Bool}, hu: R.Is(Ma.V(Ma.U()), vs, m, u), hr: {Me.Read(m, 0, i) == Some{x} : Maybe<&2, U32>},
  hd: R.Is(d, vs, m, z)) -> R.Is(Ma.Kept(i, d), vs, m, x):
  %pick.yes(u, x, z, nz) : R.Is(Ma.Kept(i, d), vs, m, _)
  R.pick(Ma.V(Ma.U()), Sh.Exp.at{0, Ma.K(i)}, d, vs, m, u, x, z, hu, R.at(0, Ma.K(i), vs, m, i, x, {==}, hr), hd)

# LAW: the start of a dispatch that is not the first one. left: the turns that the host gives after the first;
# two: the size of a frame, which the code says
def wakes(+m: Mm.Buffers, +left: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +nz: {U32.is_ne(fp, 0) == True{} : Bool}, r2: {Me.Read(m, 0, 2) == Some{left} : Maybe<&2, U32>}, r4: {Me.Read(m, 3, 4) == Some{two} : Maybe<&2, U32>},
  r6: {Me.Read(m, 0, 6) == Some{pc} : Maybe<&2, U32>}, +r7: {Me.Read(m, 0, 7) == Some{fp} : Maybe<&2, U32>}, r8: {Me.Read(m, 0, 8) == Some{alt} : Maybe<&2, U32>}, r9: {Me.Read(m, 0, 9) == Some{sp} : Maybe<&2, U32>}, r10: {Me.Read(m, 0, 10) == Some{acc} : Maybe<&2, U32>}) ->
  {Md.Load(m) == Some{Me.St{Woken(left, pc, fp, alt, sp, two, acc), m}} : Maybe<&2, Me.St>}:
  R.set(e => {R.Then(e, Ma.End(), 0, 0) == Some{Me.St{Woken(left, pc, fp, alt, sp, two, acc), m}} : R.End()}, Ma.Run(), Ma.K(1), Ma.Let(Ma.Left(), Sh.Exp.at{0, Ma.K(2)}, Ma.Let(Ma.Two(), Sh.Exp.at{3, Ma.K(4)}, Ma.Let(Ma.U(), Sh.Exp.at{0, Ma.K(7)}, Ma.Let(Ma.Pc(), Sh.Exp.at{0, Ma.K(6)}, Ma.Let(Ma.Fp(), Ma.Kept(7, Ma.K(64)), Ma.Let(Ma.Alt(), Ma.Kept(8, Ma.Add(Ma.K(64), Ma.Shr(Ma.V(Ma.Two()), 1))), Ma.Let(Ma.Sp(), Sh.Exp.at{0, Ma.K(9)}, Ma.Let(Ma.Acc(), Ma.Kept(10, Ma.K(4294967295)), Ma.End())))))))), 0, 0, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], m, 1, {==},
  R.set(e => {R.Then(e, Ma.End(), 0, 0) == Some{Me.St{Woken(left, pc, fp, alt, sp, two, acc), m}} : R.End()}, Ma.Left(), Sh.Exp.at{0, Ma.K(2)}, Ma.Let(Ma.Two(), Sh.Exp.at{3, Ma.K(4)}, Ma.Let(Ma.U(), Sh.Exp.at{0, Ma.K(7)}, Ma.Let(Ma.Pc(), Sh.Exp.at{0, Ma.K(6)}, Ma.Let(Ma.Fp(), Ma.Kept(7, Ma.K(64)), Ma.Let(Ma.Alt(), Ma.Kept(8, Ma.Add(Ma.K(64), Ma.Shr(Ma.V(Ma.Two()), 1))), Ma.Let(Ma.Sp(), Sh.Exp.at{0, Ma.K(9)}, Ma.Let(Ma.Acc(), Ma.Kept(10, Ma.K(4294967295)), Ma.End()))))))), 0, 0, [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], m, left, r2,
  R.set(e => {R.Then(e, Ma.End(), 0, 0) == Some{Me.St{Woken(left, pc, fp, alt, sp, two, acc), m}} : R.End()}, Ma.Two(), Sh.Exp.at{3, Ma.K(4)}, Ma.Let(Ma.U(), Sh.Exp.at{0, Ma.K(7)}, Ma.Let(Ma.Pc(), Sh.Exp.at{0, Ma.K(6)}, Ma.Let(Ma.Fp(), Ma.Kept(7, Ma.K(64)), Ma.Let(Ma.Alt(), Ma.Kept(8, Ma.Add(Ma.K(64), Ma.Shr(Ma.V(Ma.Two()), 1))), Ma.Let(Ma.Sp(), Sh.Exp.at{0, Ma.K(9)}, Ma.Let(Ma.Acc(), Ma.Kept(10, Ma.K(4294967295)), Ma.End())))))), 0, 0, [1, left, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], m, two, r4,
  R.set(e => {R.Then(e, Ma.End(), 0, 0) == Some{Me.St{Woken(left, pc, fp, alt, sp, two, acc), m}} : R.End()}, Ma.U(), Sh.Exp.at{0, Ma.K(7)}, Ma.Let(Ma.Pc(), Sh.Exp.at{0, Ma.K(6)}, Ma.Let(Ma.Fp(), Ma.Kept(7, Ma.K(64)), Ma.Let(Ma.Alt(), Ma.Kept(8, Ma.Add(Ma.K(64), Ma.Shr(Ma.V(Ma.Two()), 1))), Ma.Let(Ma.Sp(), Sh.Exp.at{0, Ma.K(9)}, Ma.Let(Ma.Acc(), Ma.Kept(10, Ma.K(4294967295)), Ma.End()))))), 0, 0, [1, left, 0, 0, 0, 0, 0, two, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], m, fp, r7,
  R.set(e => {R.Then(e, Ma.End(), 0, 0) == Some{Me.St{Woken(left, pc, fp, alt, sp, two, acc), m}} : R.End()}, Ma.Pc(), Sh.Exp.at{0, Ma.K(6)}, Ma.Let(Ma.Fp(), Ma.Kept(7, Ma.K(64)), Ma.Let(Ma.Alt(), Ma.Kept(8, Ma.Add(Ma.K(64), Ma.Shr(Ma.V(Ma.Two()), 1))), Ma.Let(Ma.Sp(), Sh.Exp.at{0, Ma.K(9)}, Ma.Let(Ma.Acc(), Ma.Kept(10, Ma.K(4294967295)), Ma.End())))), 0, 0, [1, left, 0, 0, 0, 0, 0, two, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, fp, 0, 0, 0, 0], m, pc, r6,
  R.set(e => {R.Then(e, Ma.End(), 0, 0) == Some{Me.St{Woken(left, pc, fp, alt, sp, two, acc), m}} : R.End()}, Ma.Fp(), Ma.Kept(7, Ma.K(64)), Ma.Let(Ma.Alt(), Ma.Kept(8, Ma.Add(Ma.K(64), Ma.Shr(Ma.V(Ma.Two()), 1))), Ma.Let(Ma.Sp(), Sh.Exp.at{0, Ma.K(9)}, Ma.Let(Ma.Acc(), Ma.Kept(10, Ma.K(4294967295)), Ma.End()))), 0, 0, [1, left, pc, 0, 0, 0, 0, two, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, fp, 0, 0, 0, 0], m, fp, kept(7, Ma.K(64), [1, left, pc, 0, 0, 0, 0, two, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, fp, 0, 0, 0, 0], m, fp, fp, 64, nz, {==}, r7, {==}),
  R.set(e => {R.Then(e, Ma.End(), 0, 0) == Some{Me.St{Woken(left, pc, fp, alt, sp, two, acc), m}} : R.End()}, Ma.Alt(), Ma.Kept(8, Ma.Add(Ma.K(64), Ma.Shr(Ma.V(Ma.Two()), 1))), Ma.Let(Ma.Sp(), Sh.Exp.at{0, Ma.K(9)}, Ma.Let(Ma.Acc(), Ma.Kept(10, Ma.K(4294967295)), Ma.End())), 0, 0, [1, left, pc, 0, fp, 0, 0, two, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, fp, 0, 0, 0, 0], m, alt, kept(8, Ma.Add(Ma.K(64), Ma.Shr(Ma.V(Ma.Two()), 1)), [1, left, pc, 0, fp, 0, 0, two, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, fp, 0, 0, 0, 0], m, fp, alt, U32.add(64, O.Right(two, 1n)), nz, {==}, r8, R.bin(Sh.Bin.add{}, Ma.K(64), Ma.Shr(Ma.V(Ma.Two()), 1), [1, left, pc, 0, fp, 0, 0, two, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, fp, 0, 0, 0, 0], m, 64, O.Right(two, 1n), U32.add(64, O.Right(two, 1n)), {==}, half(two), {==})),
  R.set(e => {R.Then(e, Ma.End(), 0, 0) == Some{Me.St{Woken(left, pc, fp, alt, sp, two, acc), m}} : R.End()}, Ma.Sp(), Sh.Exp.at{0, Ma.K(9)}, Ma.Let(Ma.Acc(), Ma.Kept(10, Ma.K(4294967295)), Ma.End()), 0, 0, [1, left, pc, 0, fp, alt, 0, two, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, fp, 0, 0, 0, 0], m, sp, r9,
  R.set(e => {R.Then(e, Ma.End(), 0, 0) == Some{Me.St{Woken(left, pc, fp, alt, sp, two, acc), m}} : R.End()}, Ma.Acc(), Ma.Kept(10, Ma.K(4294967295)), Ma.End(), 0, 0, [1, left, pc, 0, fp, alt, sp, two, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, fp, 0, 0, 0, 0], m, acc, kept(10, Ma.K(4294967295), [1, left, pc, 0, fp, alt, sp, two, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, fp, 0, 0, 0, 0], m, fp, acc, 4294967295, nz, {==}, r10, {==}),
    {==})))))))))
