# X2: what each dispatch of the first module finds
# =================================================
#
# LEMMA two: the code says how many words the registers of one frame take. LEMMA fits: the slices of all lanes end before 2^30 words. LEMMA turns: the host wrote how many turns come.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Link/proofs/writes.bend as Wr
import ../../Link/proofs/frames.bend as Lf
import ../../Link/proofs/boot.bend as Bt
import ../../Link/proofs/decode.bend as De
import ../../Link/proofs/decode_prog.bend as Dp
import ../../Link/proofs/block.bend as Bl
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/fresh.bend as Fh
import ./lanes_boot.bend as Lo
import ./lanes_words.bend as Lw
import ./lanes_linked.bend as Lk2
import ./lanes_loaded.bend as Ld
import ./lanes_program.bend as Pr
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_boots_act.bend as A
import ./lanes_boots_host.bend as Bh
import ./lanes_first.bend as Fi
import ./lanes_linked_prog.bend as Lp
import ./lanes_x2.bend as X
import ./lanes_x2_once.bend as O

def MU() -> Data:
  Maybe<&2, U32>

# The word 4 of the code
# ----------------------

def twice(+top: Nat) -> {U32.mul(2, U32.from_nat(top)) == Gr.U(Nat.double(top)) : U32}:
  %Li.twice(top) : {U32.mul(2, U32.from_nat(top)) == Gr.U(_) : U32}
  %K.add.zero(top) : {U32.mul(2, U32.from_nat(top)) == Gr.U(Nat.add(top, _)) : U32}
  Wr.u32.mul.nat(2n, top, {==})

def there(+two: U32, +linked: List<&2, U32>, h: De.Code(Lo.Code(two, linked), Sv.Spirv.first(Lo.Code(two, linked)), 0)) -> {Me.Read(Sv.Spirv.first(Lo.Code(two, linked)), 3, 4) == Some{two} : MU()}:
  (_, (_, (_, (_, (h4, _))))) = h
  h4

def code.at(+two: U32, +linked: List<&2, U32>, f: Dp.CodeFits(Lo.Code(two, linked))) -> {Me.Read(Sv.Spirv.first(Lo.Code(two, linked)), 3, 4) == Some{two} : MU()}:
  (+lim, (+el, +hl)) = f
  there(two, linked, Bt.first.code(Lo.Code(two, linked), lim, (%Equal.sym(U32, lim, 1073725440, el) : {Bt.u32.hi30(_) == Word.zero(2n) : Word(2n)}; {==}), hl))

def made(+bs: Ld.Bs(), +two: Nat, +code: List<&2, U32>, +e2: {two == Nat.double(Lk2.Top(bs)) : Nat}, h: Lk2.Fits(bs, True{}, code)) -> {Me.Read(Sv.Spirv.first(code), 3, 4) == Some{Gr.U(two)} : MU()}:
  ((_, +f), (+e, _)) = h
  +ws = Lo.Code(Lk2.Two(bs), Lk2.Linked(bs, True{}))
  %Equal.sym(List<&2, U32>, code, ws, e) : {Me.Read(Sv.Spirv.first(_), 3, 4) == Some{Gr.U(two)} : MU()}
  %Equal.sym(Nat, two, Nat.double(Lk2.Top(bs)), e2) : {Me.Read(Sv.Spirv.first(ws), 3, 4) == Some{Gr.U(_)} : MU()}
  %twice(Lk2.Top(bs)) : {Me.Read(Sv.Spirv.first(ws), 3, 4) == Some{_} : MU()}
  code.at(Lk2.Two(bs), Lk2.Linked(bs, True{}), (%e : Dp.CodeFits(_); f))

def linked(q: Fs.Prog, +g: N.Prog, +code: List<&2, U32>, h: Lp.Linked(g, code, q)) -> {Me.Read(Sv.Spirv.first(code), 3, 4) == Some{Gr.U(N.Prog.two(g))} : MU()}:
  match q g h:
    case Fs.Prog{+st, +ps} N.Prog{+bl, +n, +y, +top, +two, +ms} Tuple{+bs, Tuple{Tuple{+c, _}, Tuple{_, Tuple{+et, +e2}}}}:
      made(bs, two, code, (%et : {two == Nat.double(_) : Nat}; e2), Lk2.code.is(bs, True{}, code, c))

# The words of control
# --------------------

def kept(+m: Mm.Buffers, +i: U32, +x: U32, +two: Nat, h: {Me.Read(m, 3, 4) == Some{Gr.U(two)} : MU()}) -> {Me.Read(Sv.Spirv.with_control(m, i, x), 3, 4) == Some{Gr.U(two)} : MU()}:
  Equal.trans(MU(), Me.Read(Sv.Spirv.with_control(m, i, x), 3, 4), Me.Read(m, 3, 4), Some{Gr.U(two)}, Equal.cong(Maybe<&2, Mm.Buffer>, MU(), b => Maybe.bind(&2, Mm.Buffer, U32, b, c => Me.Read.of(c, 4)), Mm.Buffers.at(Sv.Spirv.with_control(m, i, x), 3), Mm.Buffers.at(m, 3), Bh.other(m, i, x, 3, {==})), h)

# LEMMA
def two(+z: X.Fixed, +m: Mm.Buffers, +t: Nat, f: X.Fixed.fine(z), +c: X.Coded(z, m)) -> {Me.Read(Md.Ready(m, t), 3, 4) == Some{Gr.U(N.Prog.two(X.Fixed.g(z)))} : MU()}:
  match f:
    case Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, +lk}}}}}}}, _}:
      +n = N.Prog.two(X.Fixed.g(z))
      kept(Sv.Spirv.with_control(m, 0, 0), 2, U32.from_nat(t), n, kept(m, 0, 0, n, Equal.trans(MU(), Me.Read(m, 3, 4), Me.Read(Sv.Spirv.first(X.Made.code(X.Fixed.m(z))), 3, 4), Some{Gr.U(n)},
        Equal.cong(Maybe<&2, Mm.Buffer>, MU(), b => Maybe.bind(&2, Mm.Buffer, U32, b, c => Me.Read.of(c, 4)), Mm.Buffers.at(m, 3), Mm.Buffers.at(Sv.Spirv.first(X.Made.code(X.Fixed.m(z))), 3), c), linked(X.Run.q(X.Fixed.run(z)), X.Fixed.g(z), X.Made.code(X.Fixed.m(z)), lk))))

# LEMMA. The program is there when the host has written its two words
def coded(+z: X.Fixed, +m: Mm.Buffers, +t: Nat, c: X.Coded(z, m)) -> X.Coded(z, Md.Ready(m, t)):
  +u = Sv.Spirv.with_control(m, 0, 0)
  Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(Md.Ready(m, t), 3), Mm.Buffers.at(m, 3), Mm.Buffers.at(Sv.Spirv.first(X.Made.code(X.Fixed.m(z))), 3),
    Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(Md.Ready(m, t), 3), Mm.Buffers.at(u, 3), Mm.Buffers.at(m, 3), Bh.other(u, 2, U32.from_nat(t), 3, {==}), Bh.other(m, 0, 0, 3, {==})), c)

# LEMMA. Buf of lanes_x2_once.bend is the real control, and m the one of the machine with one lane
def turns(+bs: Mm.Buffers, +ts: X.Rounds(), +b: Bool, +m: Mm.Buffers, h: X.One.like(True{}, b, O.Buf(bs, ts), m)) -> S.Control.is(Md.Ready(m, O.Turns(ts)), 2, U32.from_nat(O.Turns(ts))):
  (_, (+size, ((+rm, _), (+n0, (+a, (+st, _)))))) = h
  +r = {Md.Ready(m, O.Turns(ts)) : Mm.Buffers}
  Fh.turns(size, m, O.Turns(ts), rm, K.p2.snd({W.Size(O.Buf(bs, ts), 0) == Some{Gr.U(size)} : MU()}, {W.Size(r, 0) == Some{Gr.U(size)} : MU()}, O.sizes(a, O.Buf(bs, ts), r, size, O.start(size, rm, a, bs, ts, m, n0, st))))

# LEMMA
def fits(+z: X.Fixed, f: X.Fixed.fine(z)) -> A.Fits(N.Prog.two(X.Fixed.g(z))):
  match f:
    case Tuple{Tuple{_, Tuple{+le, _}}, _}:
      +n = N.Prog.two(X.Fixed.g(z))
      +m = Nat.mul(32n, n)
      +x = Sl.Slice.size(n)
      +f24 = {Nm.fits.le(Nu.n24(), x, 16640n, K.le.mono(256n, m, 16384n, (%Li.mul.flip(n, 32n) : Gc.Le(_, 16384n); Fi.le.times(n, 512n, 32n, le))), {==}) : S.Yes(Nm.fits(Nu.n24(), x))}
      (%Li.mul.flip(x, 64n) : S.Yes(Nm.fits(Nu.n30(), _)); %Equal.sym(Nat, Nat.mul(x, 64n), Q.times2(6n, x), Lf.mul.times2(6n, x)) : S.Yes(Nm.fits(Nu.n30(), _)); Dou.fits.times2(6n, Nu.n24(), x, f24))
