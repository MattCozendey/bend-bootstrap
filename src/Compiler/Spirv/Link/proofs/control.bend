import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Spirv/impl.bend as Sv
import ../../../../Spirv/shared/memory.bend as Mm
import ../../../Native/impl.bend as Nt
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/lane.bend as L
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/fetch.bend as F
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/tail.bend as T
import ../../Machine/proofs/step.bend as S
import ../../Machine/proofs/does.bend as D
import ../../Machine/proofs/changes.bend as Ch
import ../../Machine/proofs/writes.bend as W
import ../../../../Shared/proofs/lin.bend as Li
import ../../Machine/proofs/floats/group.bend as Gr
import ../../Machine/proofs/floats/numbers.bend as Nu
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/live.bend as Lv
import ../../Machine/proofs/host/low.bend as Lo
import ../../Machine/proofs/host/over.bend as Ov
import ../../Machine/proofs/host/act.bend as Ac
import ../../Machine/proofs/host/awake.bend as Aw
import ../../Code/impl.bend as Cd
import ./rel.bend as Re
import ./decode.bend as De
import ./state.bend as St
import ./frames.bend as Fr
import ./block.bend as Bl
import ./step.bend as Sp
import ./refs.bend as Rf
import ./writes.bend as Wr
import ./host_step.bend as Hs
import ./exp.bend as Ex
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/proofs/half.bend as Zhalf
import ../../Machine/proofs/run.bend as Run
import ../../Shader/impl.bend as Imp
import ../../Machine/proofs/words.bend as Wor
import ./terms.bend as Te

# L8 Control & Call Simulation Proofs
# ===================================
#
# End-to-end model-step simulation lemmas for control-flow, argument passing,
# tail jumps, dynamic gotos, runtime calls, returns, and traps.

# Section 1: List, U32, and Address Algebra
# -----------------------------------------

def Out.xs(o: Cd.Out) -> List<&2, Cd.Instr>:
  match o:
    case Cd.Out{_, _, xs}:
      xs

def snoc.len(ws: List<&2, Nt.Wd>, +w: Nt.Wd) -> {Te.length.of3(ws, w) == 1n+List.length(&2, Nt.Wd, ws) : Nat}:
  match ws:
    case Nil{}:
      {==}
    case Con{_, rest}:
      %snoc.len(rest, w) : {1n+Te.length.of3(rest, w) == 1n+_ : Nat}
      {==}

def snoc.app(ws: List<&2, Nt.Wd>, +w: Nt.Wd) -> {Nt.Wds.snoc(ws, w) == List.append(&2, Nt.Wd, ws, [w]) : List<&2, Nt.Wd>}:
  match ws:
    case Nil{}:
      {==}
    case Con{+x, rest}:
      %snoc.app(rest, w) : {Con{x, Nt.Wds.snoc(rest, w)} == Con{x, _} : List<&2, Nt.Wd>}
      {==}

def at.add2(+k: Nat) -> {U32.add(St.At(k), 2) == St.At(1n+k) : U32}:
  %Equal.sym(U32, St.At(k), Gr.U(Nat.double(k)), St.at.u(k)) : {U32.add(_, 2) == St.At(1n+k) : U32}
  %Equal.sym(U32, St.At(1n+k), Gr.U(2n+Nat.double(k)), St.at.u(1n+k)) : {U32.add(Gr.U(Nat.double(k)), 2) == _ : U32}
  Gr.eq([Nat.double(k)], [], Gr.G.a{Gr.G.n{Li.V{0n}}, Gr.G.k{2}}, Gr.G.n{Li.P{Li.C{2n}, Li.V{0n}}}, {==})

def add2.add1(+x: U32) -> {U32.add(U32.add(x, 2), 1) == U32.add(x, 3) : U32}:
  Gr.eq([], [x], Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.k{2}}, Gr.G.k{1}}, Gr.G.a{Gr.G.v{0n}, Gr.G.k{3}}, {==})

def fp.swap(+sp: Nat, +top: Nat, bank: Bool) -> {Fr.Alt(sp, top, bank) == Fr.Fp(sp, top, Bool.not(bank)) : Nat}:
  match bank:
    case False{}:
      {==}
    case True{}:
      {==}

def alt.swap(+sp: Nat, +top: Nat, bank: Bool) -> {Fr.Fp(sp, top, bank) == Fr.Alt(sp, top, Bool.not(bank)) : Nat}:
  match bank:
    case False{}:
      {==}
    case True{}:
      {==}

def fits20.from_nat(+i: Nat, +hi: K.Yes(N.fits(20n, i))) ->
  K.Yes(N.fits(20n, U32.to_nat(U32.from_nat(i)))):
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(i)), i, U321.to.from(i, N.fits.more(20n, 12n, i, hi))) : K.Yes(N.fits(20n, _))
  hi

def room.fits.top(+m: Mm.Buffers, +top: Nat, hr: Fr.Room(m, top)) -> K.Yes(N.fits(31n, top)):
  +h1 : Li.Le(top, Fr.Frame.end(top)) =
    (%Equal.sym(Nat, Nat.double(top), Nat.add(top, top), Q.twice(top)) : Li.Le(top, Nat.add(64n, Nat.add(_, Nat.mul(15n, Nat.double(top)))));
     Li.le([top, Nat.mul(15n, Nat.double(top))], [], Li.V{0n}, Li.P{Li.C{64n}, Li.p.P6()}, {==}))
  N.fits.le(31n, top, Fr.Frame.end(top), h1, Fr.room.fits.end(m, top, hr))

def call.base.eq(+sp: Nat, +top: Nat, +hsp: Li.Le(1n+sp, 16n)) ->
  {U32.add(64, U32.mul(U32.add(U32.from_nat(sp), 1), U32.from_nat(Nat.double(top)))) == U32.from_nat(Fr.Base(1n+sp, top)) : U32}:
  -t2 = Gr.U(Te.mul.of3(sp, top))
  -t1 = U32.from_nat(Fr.Base(1n+sp, top))
  +hf = N.fits.le(32n, 1n+sp, 16n, hsp, {==})
  %Equal.sym(U32, U32.add(U32.from_nat(sp), 1), U32.from_nat(1n+sp), U321.add.one(U32.from_nat(sp))) :
    {U32.add(64, U32.mul(_, U32.from_nat(Nat.double(top)))) == t1 : U32}
  %Equal.sym(U32, U32.mul(U32.from_nat(1n+sp), U32.from_nat(Nat.double(top))), t2, Wr.u32.mul.nat(1n+sp, Nat.double(top), hf)) :
    {U32.add(64, _) == t1 : U32}
  %Equal.sym(U32, t1, Gr.U(Fr.Base(1n+sp, top)), N.u32.from(Fr.Base(1n+sp, top))) :
    {U32.add(64, t2) == _ : U32}
  Equal.sym(U32, Gr.U(Nat.add(64n, Te.mul.of3(sp, top))), U32.add(Gr.U(64n), t2), Gr.nat(64n, Te.mul.of3(sp, top)))

def call.alt.eq(+sp: Nat, +top: Nat, +hsp: Li.Le(1n+sp, 16n), +ht: K.Yes(N.fits(31n, top))) ->
  {U32.add(U32.add(64, U32.mul(U32.add(U32.from_nat(sp), 1), U32.from_nat(Nat.double(top)))), O.Right(U32.from_nat(Nat.double(top)), 1n)) == U32.from_nat(Fr.Alt(1n+sp, top, False{})) : U32}:
  -t4 = Gr.U(Fr.Base(1n+sp, top))
  -t3 = U32.from_nat(Fr.Base(1n+sp, top))
  -t2 = U32.from_nat(Nat.add(Fr.Base(1n+sp, top), top))
  -t1 = U32.from_nat(Nat.double(top))
  %Equal.sym(U32, U32.add(64, U32.mul(U32.add(U32.from_nat(sp), 1), t1)), t3, call.base.eq(sp, top, hsp)) :
    {U32.add(_, O.Right(t1, 1n)) == U32.from_nat(Fr.Alt(1n+sp, top, False{})) : U32}
  +eright : {O.Right(t1, 1n) == Gr.U(top) : U32} =
    (%Equal.sym(U32, t1, Gr.U(Nat.double(top)), N.u32.from(Nat.double(top))) : {O.Right(_, 1n) == Gr.U(top) : U32};
     (%Dou.half.double(top) : {O.Right(Gr.U(Nat.double(top)), 1n) == Gr.U(_) : U32}; Nu.right(1n, Nat.double(top), Q.fits.double(top, 31n, ht))))
  %Equal.sym(U32, O.Right(t1, 1n), Gr.U(top), eright) :
    {U32.add(t3, _) == t2 : U32}
  %Equal.sym(U32, t3, t4, N.u32.from(Fr.Base(1n+sp, top))) :
    {U32.add(_, Gr.U(top)) == t2 : U32}
  %Equal.sym(U32, t2, Gr.U(Nat.add(Fr.Base(1n+sp, top), top)), N.u32.from(Nat.add(Fr.Base(1n+sp, top), top))) :
    {U32.add(t4, Gr.U(top)) == _ : U32}
  Equal.sym(U32, Gr.U(Nat.add(Fr.Base(1n+sp, top), top)), U32.add(t4, Gr.U(top)), Gr.nat(Fr.Base(1n+sp, top), top))

def call.save.addr(+sp: Nat) -> {U32.add(O.Left(U32.from_nat(sp), 1n), 64) == St.At(Nat.add(32n, sp)) : U32}:
  %Equal.sym(U32, St.At(sp), Gr.U(Nat.double(sp)), St.at.u(sp)) : {U32.add(_, 64) == St.At(Nat.add(32n, sp)) : U32}
  %Equal.sym(U32, St.At(Nat.add(32n, sp)), Gr.U(Nat.double(Nat.add(32n, sp))), St.at.u(Nat.add(32n, sp))) : {U32.add(Gr.U(Nat.double(sp)), 64) == _ : U32}
  %Equal.sym(Nat, Nat.double(Nat.add(32n, sp)), Nat.add(64n, Nat.double(sp)), Dou.double.add(32n, sp)) : {U32.add(Gr.U(Nat.double(sp)), 64) == Gr.U(_) : U32}
  Gr.eq([Nat.double(sp)], [], Gr.G.a{Gr.G.n{Li.V{0n}}, Gr.G.k{64}}, Gr.G.n{Li.P{Li.C{64n}, Li.V{0n}}}, {==})

# Memory preservation (buf 1, buf 2, control word 5) and uniform step budgets
def Same125(+m: Mm.Buffers, +m2: Mm.Buffers) -> Data:
  K.P2(Ex.Same1(m, m2), K.P2(Ex.Same2(m, m2), {Me.Read(m2, 0, 5) == Me.Read(m, 0, 5) : Maybe<&2, U32>}))

def same125.trans(+m: Mm.Buffers, +m1: Mm.Buffers, +m2: Mm.Buffers,
  a: Same125(m, m1), b: Same125(m1, m2)) -> Same125(m, m2):
  (s1_1, (s2_1, r5_1)) = a
  (s1_2, (s2_2, r5_2)) = b
  (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 1), Mm.Buffers.at(m1, 1), Mm.Buffers.at(m, 1), s1_2, s1_1),
   (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 2), Mm.Buffers.at(m1, 2), Mm.Buffers.at(m, 2), s2_2, s2_1),
    (%r5_1 : {Me.Read(m2, 0, 5) == _ : Maybe<&2, U32>}; r5_2)))

def same125.low(+vs: List<&2, Lo.Low>, +m: Mm.Buffers, +m2: Mm.Buffers,
  +l: Lo.Lows(vs, m, m2), +er5: {Me.Read(m2, 0, 5) == Me.Read(m, 0, 5) : Maybe<&2, U32>}) -> Same125(m, m2):
  (Ex.same1.low(vs, m, m2, l), (Ex.same2.low(vs, m, m2, l), er5))

def same125.put(+m: Mm.Buffers, +k: Nat, +l0: U32, +h0: U32, +m2: Mm.Buffers,
  +p: W.Put(m, 0, St.At(k), l0, h0, m2), +hk: K.Yes(N.fits(31n, k)), +hge: Li.Le(6n, k)) -> Same125(m, m2):
  (Ex.same1.put(m, 0, St.At(k), l0, h0, m2, p, {==}),
   (Ex.same2.put(m, 0, St.At(k), l0, h0, m2, p, {==}),
    Ex.read5.put.ctl(m, k, l0, h0, m2, p, hk, hge)))

def ge6.add.r(+a: Nat, +b: Nat, h: Li.Le(6n, a)) -> Li.Le(6n, Nat.add(a, b)):
  Li.le([a, b], [Li.F{Li.C{6n}, Li.V{0n}}], Li.C{6n}, Li.P{Li.V{0n}, Li.V{1n}}, (h, {==}))

def Exps.budget(es: List<&2, Nt.Exp>) -> Nat:
  match es:
    case Nil{}:
      3n
    case Con{e, rest}:
      Nat.add(Nat.add(Ex.Exp.budget(e), 2n), Exps.budget(rest))

def add.budget(g: Nt.Exp, es: List<&2, Nt.Exp>) -> Nat:
  Nat.add(Ex.Exp.budget(g), Exps.budget(es))


# Section 2: Operands (RefVal, RefHolds) and Generic Bl.Block Decoding
# --------------------------------------------------------------------

# Raw machine value held by a non-any operand Ref (independent of pc/kc)
def RefVal(r: Cd.Ref, +n: Re.Nums, +lo: U32, +hi: U32, +m: Mm.Buffers, +fp: Nat) -> Data:
  match r:
    case Cd.Ref.local{j}:
      K.P2(N.Yes.fits3(j, fp),
        K.P2(Li.Le(6n, Nat.add(j, fp)), W.Holds(m, 0, St.At(Nat.add(j, fp)), lo, hi)))
    case Cd.Ref.const{wl, wh}:
      K.P2({lo == Re.Number(n, wl) : U32}, {hi == Re.Number(n, wh) : U32})
    case Cd.Ref.cell{j, k}:
      Sigma<&2, &2, U32, p =>
        K.P2(N.Yes.fits3(j, fp),
          K.P2(Li.Le(6n, Nat.add(j, fp)),
            K.P2(K.Yes(N.fits(20n, k)),
              K.P2(F.At(m, 0, St.At(Nat.add(j, fp)), p),
                W.Holds(m, 1, O.add.Left2(p, k), lo, hi)))))>
    case Cd.Ref.reg{i}:
      K.P2(K.Yes(N.fits(31n, U32.to_nat(i))),
        K.P2(Li.Le(6n, U32.to_nat(i)), W.Holds(m, 0, St.At(U32.to_nat(i)), lo, hi)))
    case Cd.Ref.any{}:
      Empty

# An operand Ref holds Native word w in buffer m at frame base fp
def RefHolds(r: Cd.Ref, +n: Re.Nums, +w: Nt.Wd, +m: Mm.Buffers, +fp: Nat) -> Data:
  Sigma<&2, &2, U32, lo => Sigma<&2, &2, U32, hi => K.P2(Re.Is(n, w, lo, hi), RefVal(r, n, lo, hi, m, fp))>>

def NonCell(r: Cd.Ref) -> Data:
  match r:
    case Cd.Ref.cell{_, _}:
      Empty
    case _:
      Unit

def mode.e.noncell(r: Cd.Ref, +at: U32, h: NonCell(r)) -> {De.Mode.e(Cd.Ref.mode(r, at)) == 0 : U32}:
  match r h:
    case Cd.Ref.local{_} _:
      {==}
    case Cd.Ref.const{_, _} _:
      {==}
    case Cd.Ref.cell{_, _} h0:
      Empty.absurd({De.Mode.e(Cd.Ref.mode(r, at)) == 0 : U32}, h0)
    case Cd.Ref.reg{_} _:
      {==}
    case Cd.Ref.any{} _:
      {==}

def ref.val.low(r: Cd.Ref, +ws: List<&2, Lo.Low>, +n: Re.Nums, +lo: U32, +hi: U32, +m: Mm.Buffers, +m2: Mm.Buffers, +fp: Nat,
  +l: Lo.Lows(ws, m, m2), h: RefVal(r, n, lo, hi, m, fp)) -> RefVal(r, n, lo, hi, m2, fp):
  match r h:
    case Cd.Ref.local{+j} Tuple{+hf, Tuple{+h6, hh}}:
      (hf, (h6, St.holds.low(ws, m, m2, 0, St.At(Nat.add(j, fp)), lo, hi, l, St.at.far.lo(Nat.add(j, fp), hf, h6), St.at.far.hi(Nat.add(j, fp), hf, h6), hh)))
    case Cd.Ref.const{_, _} h0:
      h0
    case Cd.Ref.cell{+j, +k} Tuple{+p, Tuple{+hf, Tuple{+h6, Tuple{+hk, Tuple{hp, hh}}}}}:
      (p, (hf, (h6, (hk,
        (Equal.trans(Maybe<&2, U32>, Me.Read(m2, 0, St.At(Nat.add(j, fp))), Me.Read(m, 0, St.At(Nat.add(j, fp))), Some{p},
          Lo.other(ws, m, m2, 0, St.At(Nat.add(j, fp)), l, St.at.far.lo(Nat.add(j, fp), hf, h6)), hp),
         St.holds.low(ws, m, m2, 1, O.add.Left2(p, k), lo, hi, l, {==}, {==}, hh))))))
    case Cd.Ref.reg{+i} Tuple{+hf, Tuple{+h6, hh}}:
      (hf, (h6, St.holds.low(ws, m, m2, 0, St.At(U32.to_nat(i)), lo, hi, l, St.at.far.lo(U32.to_nat(i), hf, h6), St.at.far.hi(U32.to_nat(i), hf, h6), hh)))
    case Cd.Ref.any{} h0:
      Empty.absurd(Empty, h0)

# Extract the constant-pool slice for y from Bl.Block's combined constant pool hk
def hk.for.y(x: Cd.Ref, +y: Cd.Ref, +at: U32, n: Re.Nums, +m: Mm.Buffers, +kc: U32,
  hk: De.Code(De.Link.words(Cd.Mode.words(Cd.Ref.mode(x, at), Cd.Mode.words(Te.mode.mode(y, at, x), Nil{})), n, Nil{}), m, kc)) ->
  De.Code(De.Link.words(Cd.Mode.words(Te.mode.mode(y, at, x), Nil{}), n, Nil{}), m, U32.add(kc, Cd.Mode.size(Cd.Ref.mode(x, at)))):
  match x n hk:
    case Cd.Ref.local{_} Re.Nums{_, _} h0:
      %Equal.sym(U32, U32.add(kc, 0), kc, Zhalf.u32.add.zero(kc)) : De.Code(De.Link.words(Cd.Mode.words(Cd.Ref.mode(y, U32.add(at, 0)), Nil{}), n, Nil{}), m, _)
      h0
    case Cd.Ref.const{_, _} Re.Nums{_, _} Tuple{_, Tuple{_, h2}}:
      %De.add.two(kc) : De.Code(De.Link.words(Cd.Mode.words(Cd.Ref.mode(y, U32.add(at, 2)), Nil{}), n, Nil{}), m, _)
      h2
    case Cd.Ref.cell{_, _} Re.Nums{_, _} h0:
      %Equal.sym(U32, U32.add(kc, 0), kc, Zhalf.u32.add.zero(kc)) : De.Code(De.Link.words(Cd.Mode.words(Cd.Ref.mode(y, U32.add(at, 0)), Nil{}), n, Nil{}), m, _)
      h0
    case Cd.Ref.reg{_} Re.Nums{_, _} h0:
      %Equal.sym(U32, U32.add(kc, 0), kc, Zhalf.u32.add.zero(kc)) : De.Code(De.Link.words(Cd.Mode.words(Cd.Ref.mode(y, U32.add(at, 0)), Nil{}), n, Nil{}), m, _)
      h0
    case Cd.Ref.any{} Re.Nums{_, _} h0:
      %Equal.sym(U32, U32.add(kc, 0), kc, Zhalf.u32.add.zero(kc)) : De.Code(De.Link.words(Cd.Mode.words(Cd.Ref.mode(y, U32.add(at, 0)), Nil{}), n, Nil{}), m, _)
      h0

# Decode Ref.any{} from the 4-word instruction slice hc
def any.arg.of(mx: Cd.Mode, my: Cd.Mode, +o: U32, +e0: U32, +d: Cd.Word32, n: Re.Nums, +m: Mm.Buffers, +ee: U32, +pc: U32, +fp: U32,
  hc: De.Code(De.Link.words(Cd.Modes.instr(mx, my, o, e0, d, Nil{}), n, Nil{}), m, pc)) ->
  Sigma<&2, &2, U32, l => Sigma<&2, &2, U32, h => O.Arg(O.Mode.const{}, 0, ee, pc, fp, m, l, h)>>:
  match mx my n hc:
    case Cd.Mode{+mv, +av, +iv, _} Cd.Mode{+lv, _, +jv, _} Re.Nums{_, _} Tuple{h0, Tuple{h1, _}}:
      +w0 = De.Pack(o, mv, lv, U32.or(e0, U32.or(iv, jv)))
      (w0, (av,
        ((%Equal.sym(U32, U32.add(pc, 0), pc, Zhalf.u32.add.zero(pc)) : F.At(m, 3, _, w0); h0),
         (%Equal.sym(U32, U32.add(pc, 0), pc, Zhalf.u32.add.zero(pc)) : F.At(m, 3, U32.add(_, 1), av); h1))))

# Decode any non-any Ref from RefVal + constant pool slice
def ref.val.arg(r: Cd.Ref, +at: U32, +ee: U32, +pc: U32, +fp: Nat, +kc: U32, +tl: List<&2, Cd.Word32>,
  +n: Re.Nums, +m: Mm.Buffers, +lo: U32, +hi: U32,
  +eq: {U32.add(pc, at) == kc : U32},
  ecell: @+j: Nat -> @+k: Nat -> {r == Cd.Ref.cell{j, k} : Cd.Ref} -> {ee == U32.from_nat(k) : U32},
  hv: RefVal(r, n, lo, hi, m, fp),
  hk: De.Code(De.Link.words(Cd.Mode.words(Cd.Ref.mode(r, at), tl), n, Nil{}), m, kc)) ->
  Sigma<&2, &2, O.Mode, p => K.P2({De.Mode.m(Cd.Ref.mode(r, at)) == O.Mode.number(p) : U32}, O.Arg(p, De.Mode.a(Cd.Ref.mode(r, at)), ee, pc, U32.from_nat(fp), m, lo, hi))>:
  match r ecell hv hk:
    case Cd.Ref.local{+j} _ Tuple{_, Tuple{_, hh}} _:
      (O.Mode.local{}, ({==}, (%St.at.place(j, fp) : O.Two(m, 0, _, lo, hi); hh)))
    case Cd.Ref.const{+wl, +wh} _ Tuple{+el, +eh} hk0:
      +t2 = De.Link.words(tl, n, Nil{})
      +t1 = De.Link.words([wl, wh], n, Nil{})
      +hk1 = {(%Bl.link.words.app([wl, wh], n, t2) : De.Code(_, m, kc);
        %Bl.link.append([wl, wh], tl, n, Nil{}) : De.Code(_, m, kc); hk0) : De.Code(List.append(&2, U32, t1, t2), m, kc)}
      {\{Tuple: hk2 => _ => (O.Mode.const{}, ({==}, (%Equal.sym(U32, lo, Re.Number(n, wl), el) : O.Arg(O.Mode.const{}, at, ee, pc, U32.from_nat(fp), m, _, hi); %Equal.sym(U32, hi, Re.Number(n, wh), eh) : O.Arg(O.Mode.const{}, at, ee, pc, U32.from_nat(fp), m, Re.Number(n, wl), _); Bl.const.arg(wl, wh, Nil{}, n, m, at, ee, pc, U32.from_nat(fp), kc, eq, hk2)))); \{}} : @hsplit2: K.P2(De.Code(t1, m, kc), De.Code(t2, m, U32.add(kc, U32.from_nat(List.length(&2, U32, t1))))) -> Sigma<&2, &2, O.Mode, p3 => K.P2({De.Mode.m(Cd.Ref.mode(Cd.Ref.const{wl, wh}, at)) == O.Mode.number(p3) : U32}, O.Arg(p3, De.Mode.a(Cd.Ref.mode(Cd.Ref.const{wl, wh}, at)), ee, pc, U32.from_nat(fp), m, lo, hi))>}(Bl.code.split(t1, t2, m, kc, hk1))
    case Cd.Ref.cell{+j, +k} ec Tuple{+p, Tuple{_, Tuple{_, Tuple{_, Tuple{hp, hh}}}}} _:
      +ee_k : {ee == U32.from_nat(k) : U32} = ec(j)(k)({==})
      +hp2 : F.At(m, 0, O.Left(Te.add.of7(fp, j), 1n), p) =
        (%St.at.place(fp, j) : F.At(m, 0, _, p); %K.add.comm(j, fp) : F.At(m, 0, St.At(_), p); hp)
      (O.Mode.cell{p}, ({==}, (hp2, (%Equal.sym(U32, ee, U32.from_nat(k), ee_k) : O.Two(m, 1, U32.add(O.Right(p, 2n), O.Left(_, 1n)), lo, hi); hh))))
    case Cd.Ref.reg{+i} _ Tuple{_, Tuple{_, hh}} _:
      -t3 = U32.from_nat(U32.to_nat(i))
      +ei : {U32.add(i, 0) == t3 : U32} =
        %Equal.sym(U32, t3, i, U321.back(i)) : {U32.add(i, 0) == _ : U32}
        Zhalf.u32.add.zero(i)
      (O.Mode.reg{}, ({==}, (%Equal.sym(U32, U32.add(i, 0), t3, ei) : O.Two(m, 0, O.Left(_, 1n), lo, hi); hh)))
    case Cd.Ref.any{} _ h0 _:
      Empty.absurd(Sigma<&2, &2, O.Mode, p => K.P2({De.Mode.m(Cd.Ref.mode(r, at)) == O.Mode.number(p) : U32}, O.Arg(p, De.Mode.a(Cd.Ref.mode(r, at)), ee, pc, U32.from_nat(fp), m, lo, hi))>, h0)

def ee.eq.noncell(+e0: U32, +x: Cd.Ref, +y: Cd.Ref, +at: U32, +a2: U32, hx: NonCell(x), hy: NonCell(y)) ->
  {U32.or(e0, U32.or(De.Mode.e(Cd.Ref.mode(x, at)), De.Mode.e(Cd.Ref.mode(y, a2)))) == e0 : U32}:
  +ex = mode.e.noncell(x, at, hx)
  +ey = mode.e.noncell(y, a2, hy)
  %Equal.sym(U32, De.Mode.e(Cd.Ref.mode(x, at)), 0, ex) : {U32.or(e0, U32.or(_, De.Mode.e(Cd.Ref.mode(y, a2)))) == e0 : U32}
  %Equal.sym(U32, De.Mode.e(Cd.Ref.mode(y, a2)), 0, ey) : {U32.or(e0, U32.or(0, _)) == e0 : U32}
  Zhalf.u32.or.zero(e0)

def cell.fits20(r: Cd.Ref, +at: U32, +n: Re.Nums, +lo: U32, +hi: U32, +m: Mm.Buffers, +fp: Nat, hv: RefVal(r, n, lo, hi, m, fp)) ->
  K.Yes(N.fits(20n, U32.to_nat(De.Mode.e(Cd.Ref.mode(r, at))))):
  match r hv:
    case Cd.Ref.local{_} _:
      {==}
    case Cd.Ref.const{_, _} _:
      {==}
    case Cd.Ref.cell{_, +k} Tuple{_, Tuple{_, Tuple{_, Tuple{+hk, _}}}}:
      fits20.from_nat(k, hk)
    case Cd.Ref.reg{_} _:
      {==}
    case Cd.Ref.any{} h0:
      Empty.absurd(K.Yes(N.fits(20n, U32.to_nat(De.Mode.e(Cd.Ref.mode(r, at))))), h0)

def noncell.absurd(-G: Type, +r: Cd.Ref, +j: Nat, +k: Nat, h: NonCell(r), e: {r == Cd.Ref.cell{j, k} : Cd.Ref}) -> G:
  Empty.absurd(G, (%e : NonCell(_); h))

def block.ins.none(+o: Ma.Op, +e0: U32, +d: Cd.Word32, +rest: List<&2, Cd.Instr>,
  +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: Nat,
  +he0: K.Yes(N.fits(20n, U32.to_nat(e0))),
  hb: Bl.Block(Con{Cd.Instr{o, Cd.Ref.any{}, Cd.Ref.any{}, e0, d}, rest}, n, m, pc, kc)) ->
  Sigma<&2, &2, U32, xl => Sigma<&2, &2, U32, xh => Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh =>
    S.Ins(m, pc, U32.from_nat(fp), Ma.Op.number(o), e0, Re.Number(n, d), xl, xh, yl, yh)>>>>:
  (+hc, _) = hb
  +at = U32.sub(kc, pc)
  +mx = Cd.Ref.mode(Cd.Ref.any{}, at)
  +my = Te.mode.any(at)
  +ee_eq = ee.eq.noncell(e0, Cd.Ref.any{}, Cd.Ref.any{}, at, U32.add(at, 0), Unit{}, Unit{})
  +he : K.Yes(N.fits(20n, U32.to_nat(U32.or(e0, De.or.e(mx, my))))) =
    (%Equal.sym(U32, U32.or(e0, De.or.e(mx, my)), e0, ee_eq) : K.Yes(N.fits(20n, U32.to_nat(_))); he0)
  {\{Tuple: +xl2 => \{Tuple: +xh2 => +hx => (+at2 = U32.sub(kc, pc); +mx2 = Cd.Ref.mode(Cd.Ref.any{}, at2); +my2 = Te.mode.any(at2); (xl2, (xh2, (xl2, (xh2, (%ee_eq : S.Ins(m, pc, U32.from_nat(fp), Ma.Op.number(o), _, Re.Number(n, d), xl2, xh2, xl2, xh2); De.instr(m, pc, U32.from_nat(fp), o, mx2, my2, e0, d, Nil{}, n, O.Mode.const{}, O.Mode.const{}, xl2, xh2, xl2, xh2, {==}, {==}, he, hc, hx, hx))))))); \{}}; \{}} : @ha2: Sigma<&2, &2, U32, l => Sigma<&2, &2, U32, h => O.Arg(O.Mode.const{}, 0, U32.or(e0, U32.or(De.Mode.e(Cd.Ref.mode(Cd.Ref.any{}, U32.sub(kc, pc))), De.Mode.e(Cd.Ref.mode(Cd.Ref.any{}, U32.add(U32.sub(kc, pc), 0))))), pc, U32.from_nat(fp), m, l, h)>> -> Sigma<&2, &2, U32, xl3 => Sigma<&2, &2, U32, xh3 => Sigma<&2, &2, U32, yl3 => Sigma<&2, &2, U32, yh3 => S.Ins(m, pc, U32.from_nat(fp), Ma.Op.number(o), e0, Re.Number(n, d), xl3, xh3, yl3, yh3)>>>>}(any.arg.of(mx, my, Ma.Op.number(o), e0, d, n, m, U32.or(e0, De.or.e(mx, my)), pc, U32.from_nat(fp), hc))

def block.ins.x(+o: Ma.Op, +x: Cd.Ref, +e0: U32, +d: Cd.Word32, +rest: List<&2, Cd.Instr>,
  +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: Nat, +xl: U32, +xh: U32,
  +he0: K.Yes(N.fits(20n, U32.to_nat(U32.or(e0, De.Mode.e(Te.mode.of2(x, kc, pc)))))),
  ecell: @+j: Nat -> @+k: Nat -> {x == Cd.Ref.cell{j, k} : Cd.Ref} -> {U32.or(e0, De.Mode.e(Te.mode.of2(x, kc, pc))) == U32.from_nat(k) : U32},
  hx_val: RefVal(x, n, xl, xh, m, fp),
  hb: Bl.Block(Con{Cd.Instr{o, x, Cd.Ref.any{}, e0, d}, rest}, n, m, pc, kc)) ->
  Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh =>
    S.Ins(m, pc, U32.from_nat(fp), Ma.Op.number(o), U32.or(e0, De.Mode.e(Te.mode.of2(x, kc, pc))), Re.Number(n, d), xl, xh, yl, yh)>>:
  (+hc, (hk, _)) = hb
  -t1 = Te.mode.of2(x, kc, pc)
  +at = U32.sub(kc, pc)
  +mx = Cd.Ref.mode(x, at)
  +my = Cd.Ref.mode(Cd.Ref.any{}, U32.add(at, Cd.Mode.size(mx)))
  +ee_eq : {U32.or(e0, U32.or(De.Mode.e(mx), 0)) == U32.or(e0, De.Mode.e(mx)) : U32} =
    %Zhalf.u32.or.zero(De.Mode.e(mx)) : {U32.or(e0, U32.or(De.Mode.e(mx), 0)) == U32.or(e0, _) : U32}
    {==}
  +he : K.Yes(N.fits(20n, U32.to_nat(U32.or(e0, U32.or(De.Mode.e(mx), 0))))) =
    (%Equal.sym(U32, U32.or(e0, U32.or(De.Mode.e(mx), 0)), U32.or(e0, De.Mode.e(mx)), ee_eq) : K.Yes(N.fits(20n, U32.to_nat(_))); he0)
  {\{Tuple: p => \{Tuple: hm => hx => \{Tuple: +yl2 => \{Tuple: +yh2 => hy => (+at2 = U32.sub(kc, pc); +mx2 = Cd.Ref.mode(x, at2); +my2 = Cd.Ref.mode(Cd.Ref.any{}, U32.add(at2, Cd.Mode.size(mx2))); (yl2, (yh2, (%ee_eq : S.Ins(m, pc, U32.from_nat(fp), Ma.Op.number(o), _, Re.Number(n, d), xl, xh, yl2, yh2); De.instr(m, pc, U32.from_nat(fp), o, mx2, my2, e0, d, Nil{}, n, p, O.Mode.const{}, xl, xh, yl2, yh2, hm, {==}, he, hc, hx, hy))))); \{}}; \{}}; \{}}; \{}} : @hpx2: Sigma<&2, &2, O.Mode, p2 => K.P2({De.Mode.m(t1) == O.Mode.number(p2) : U32}, O.Arg(p2, De.Mode.a(t1), U32.or(e0, U32.or(De.Mode.e(t1), 0)), pc, U32.from_nat(fp), m, xl, xh))> -> @hay2: Sigma<&2, &2, U32, yl3 => Sigma<&2, &2, U32, yh3 => O.Arg(O.Mode.const{}, 0, U32.or(e0, U32.or(De.Mode.e(t1), 0)), pc, U32.from_nat(fp), m, yl3, yh3)>> -> Sigma<&2, &2, U32, yl3 => Sigma<&2, &2, U32, yh3 => S.Ins(m, pc, U32.from_nat(fp), Ma.Op.number(o), U32.or(e0, De.Mode.e(t1)), Re.Number(n, d), xl, xh, yl3, yh3)>>}(ref.val.arg(x, at, U32.or(e0, U32.or(De.Mode.e(mx), 0)), pc, fp, kc, Nil{}, n, m, xl, xh, Bl.u32.sub.cancel(pc, kc), j => k => eq => (%ecell(j)(k)(eq) : {U32.or(e0, U32.or(De.Mode.e(mx), 0)) == _ : U32}; ee_eq), hx_val, hk), any.arg.of(mx, my, Ma.Op.number(o), e0, d, n, m, U32.or(e0, U32.or(De.Mode.e(mx), 0)), pc, U32.from_nat(fp), hc))

def block.ins.y(+o: Ma.Op, +y: Cd.Ref, +e0: U32, +d: Cd.Word32, +rest: List<&2, Cd.Instr>,
  +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: Nat, +yl: U32, +yh: U32,
  +hy_nc: NonCell(y),
  +he0: K.Yes(N.fits(20n, U32.to_nat(e0))),
  hy_val: RefVal(y, n, yl, yh, m, fp),
  hb: Bl.Block(Con{Cd.Instr{o, Cd.Ref.any{}, y, e0, d}, rest}, n, m, pc, kc)) ->
  Sigma<&2, &2, U32, xl => Sigma<&2, &2, U32, xh =>
    S.Ins(m, pc, U32.from_nat(fp), Ma.Op.number(o), e0, Re.Number(n, d), xl, xh, yl, yh)>>:
  (+hc, (hk, _)) = hb
  -t1 = Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), 0))
  +at = U32.sub(kc, pc)
  +mx = Cd.Ref.mode(Cd.Ref.any{}, at)
  +a2 = U32.add(at, 0)
  +my = Cd.Ref.mode(y, a2)
  +ee_eq = ee.eq.noncell(e0, Cd.Ref.any{}, y, at, a2, Unit{}, hy_nc)
  +he : K.Yes(N.fits(20n, U32.to_nat(U32.or(e0, U32.or(0, De.Mode.e(my)))))) =
    (%Equal.sym(U32, U32.or(e0, U32.or(0, De.Mode.e(my))), e0, ee_eq) : K.Yes(N.fits(20n, U32.to_nat(_))); he0)
  +hk_y = hk.for.y(Cd.Ref.any{}, y, at, n, m, kc, hk)
  {\{Tuple: +xl2 => \{Tuple: +xh2 => hx => \{Tuple: q => \{Tuple: hl => hy => (+at2 = U32.sub(kc, pc); +mx2 = Cd.Ref.mode(Cd.Ref.any{}, at2); +my2 = Cd.Ref.mode(y, U32.add(at2, 0)); (xl2, (xh2, (%ee_eq : S.Ins(m, pc, U32.from_nat(fp), Ma.Op.number(o), _, Re.Number(n, d), xl2, xh2, yl, yh); De.instr(m, pc, U32.from_nat(fp), o, mx2, my2, e0, d, Nil{}, n, O.Mode.const{}, q, xl2, xh2, yl, yh, {==}, hl, he, hc, hx, hy))))); \{}}; \{}}; \{}}; \{}} : @hax2: Sigma<&2, &2, U32, xl3 => Sigma<&2, &2, U32, xh3 => O.Arg(O.Mode.const{}, 0, U32.or(e0, U32.or(0, De.Mode.e(t1))), pc, U32.from_nat(fp), m, xl3, xh3)>> -> @hqy2: Sigma<&2, &2, O.Mode, q2 => K.P2({De.Mode.m(t1) == O.Mode.number(q2) : U32}, O.Arg(q2, De.Mode.a(t1), U32.or(e0, U32.or(0, De.Mode.e(t1))), pc, U32.from_nat(fp), m, yl, yh))> -> Sigma<&2, &2, U32, xl3 => Sigma<&2, &2, U32, xh3 => S.Ins(m, pc, U32.from_nat(fp), Ma.Op.number(o), e0, Re.Number(n, d), xl3, xh3, yl, yh)>>}(any.arg.of(mx, my, Ma.Op.number(o), e0, d, n, m, U32.or(e0, U32.or(0, De.Mode.e(my))), pc, U32.from_nat(fp), hc), ref.val.arg(y, a2, U32.or(e0, U32.or(0, De.Mode.e(my))), pc, fp, U32.add(kc, 0), Nil{}, n, m, yl, yh, Bl.u32.sub.cancel.off(pc, kc, 0), j => +k => eq => noncell.absurd({U32.or(e0, U32.or(0, De.Mode.e(my))) == U32.from_nat(k) : U32}, y, j, k, hy_nc, eq), hy_val, hk_y))

def block.ins.xy.nc(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +e0: U32, +d: Cd.Word32, +rest: List<&2, Cd.Instr>,
  +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: Nat, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +hx_nc: NonCell(x), +hy_nc: NonCell(y),
  +he0: K.Yes(N.fits(20n, U32.to_nat(e0))),
  hx_val: RefVal(x, n, xl, xh, m, fp), hy_val: RefVal(y, n, yl, yh, m, fp),
  hb: Bl.Block(Con{Cd.Instr{o, x, y, e0, d}, rest}, n, m, pc, kc)) ->
  S.Ins(m, pc, U32.from_nat(fp), Ma.Op.number(o), e0, Re.Number(n, d), xl, xh, yl, yh):
  (hc, (+hk, _)) = hb
  +at = U32.sub(kc, pc)
  +mx = Cd.Ref.mode(x, at)
  +a2 = U32.add(at, Cd.Mode.size(mx))
  +my = Cd.Ref.mode(y, a2)
  +t1 = De.or.e(mx, my)
  +ee_eq = ee.eq.noncell(e0, x, y, at, a2, hx_nc, hy_nc)
  +he : K.Yes(N.fits(20n, U32.to_nat(U32.or(e0, t1)))) =
    (%Equal.sym(U32, U32.or(e0, t1), e0, ee_eq) : K.Yes(N.fits(20n, U32.to_nat(_))); he0)
  +hk_y = hk.for.y(x, y, at, n, m, kc, hk)
  {\{Tuple: p => \{Tuple: hm => hx => \{Tuple: q => \{Tuple: hl => hy => (+at2 = U32.sub(kc, pc); +mx2 = Cd.Ref.mode(x, at2); +my2 = Cd.Ref.mode(y, U32.add(at2, Cd.Mode.size(mx2))); %ee_eq : S.Ins(m, pc, U32.from_nat(fp), Ma.Op.number(o), _, Re.Number(n, d), xl, xh, yl, yh); De.instr(m, pc, U32.from_nat(fp), o, mx2, my2, e0, d, Nil{}, n, p, q, xl, xh, yl, yh, hm, hl, he, hc, hx, hy)); \{}}; \{}}; \{}}; \{}} : @hpx2: Sigma<&2, &2, O.Mode, p2 => K.P2({De.Mode.m(Te.mode.of2(x, kc, pc)) == O.Mode.number(p2) : U32}, O.Arg(p2, De.Mode.a(Te.mode.of2(x, kc, pc)), U32.or(e0, De.or.of2(x, kc, pc, y)), pc, U32.from_nat(fp), m, xl, xh))> -> @hqy2: Sigma<&2, &2, O.Mode, q2 => K.P2({De.Mode.m(Te.mode.size(y, kc, pc, x)) == O.Mode.number(q2) : U32}, O.Arg(q2, De.Mode.a(Te.mode.size(y, kc, pc, x)), U32.or(e0, De.or.of2(x, kc, pc, y)), pc, U32.from_nat(fp), m, yl, yh))> -> S.Ins(m, pc, U32.from_nat(fp), Ma.Op.number(o), e0, Re.Number(n, d), xl, xh, yl, yh)}(ref.val.arg(x, at, U32.or(e0, t1), pc, fp, kc, Cd.Mode.words(my, Nil{}), n, m, xl, xh, Bl.u32.sub.cancel(pc, kc), j => +k => eq => noncell.absurd({U32.or(e0, t1) == U32.from_nat(k) : U32}, x, j, k, hx_nc, eq), hx_val, hk), ref.val.arg(y, a2, U32.or(e0, t1), pc, fp, U32.add(kc, Cd.Mode.size(mx)), Nil{}, n, m, yl, yh, Bl.u32.sub.cancel.off(pc, kc, Cd.Mode.size(mx)), j => +k => eq => noncell.absurd({U32.or(e0, t1) == U32.from_nat(k) : U32}, y, j, k, hy_nc, eq), hy_val, hk_y))

# 5) both x and y with e0 == 0 and at most one Ref.cell (used by arg_two / call_arg_two)
def block.ins.xy.e0.of(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Cd.Word32, +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: Nat, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +he: K.Yes(N.fits(20n, U32.to_nat(U32.or(0, De.or.of2(x, kc, pc, y))))),
  hc: De.Code(De.Link.words(Cd.Modes.instr(Te.mode.of2(x, kc, pc), Te.mode.size(y, kc, pc, x), Ma.Op.number(o), 0, d, Nil{}), n, Nil{}), m, pc),
  hpx: Sigma<&2, &2, O.Mode, p => K.P2({De.Mode.m(Te.mode.of2(x, kc, pc)) == O.Mode.number(p) : U32}, O.Arg(p, De.Mode.a(Te.mode.of2(x, kc, pc)), U32.or(0, De.or.of2(x, kc, pc, y)), pc, U32.from_nat(fp), m, xl, xh))>,
  hqy: Sigma<&2, &2, O.Mode, q => K.P2({De.Mode.m(Te.mode.size(y, kc, pc, x)) == O.Mode.number(q) : U32}, O.Arg(q, De.Mode.a(Te.mode.size(y, kc, pc, x)), U32.or(0, De.or.of2(x, kc, pc, y)), pc, U32.from_nat(fp), m, yl, yh))>) ->
  Sigma<&2, &2, U32, ee => S.Ins(m, pc, U32.from_nat(fp), Ma.Op.number(o), ee, Re.Number(n, d), xl, xh, yl, yh)>:
  (+p, (+hm, hx)) = hpx
  (+q, (+hl, hy)) = hqy
  +at = U32.sub(kc, pc)
  +mx = Cd.Ref.mode(x, at)
  +my = Cd.Ref.mode(y, U32.add(at, Cd.Mode.size(mx)))
  (U32.or(0, De.or.e(mx, my)),
    De.instr(m, pc, U32.from_nat(fp), o, mx, my, 0, d, Nil{}, n, p, q, xl, xh, yl, yh, hm, hl, he, hc, hx, hy))

def block.ins.xy.e0.noncell(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Cd.Word32, +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: Nat, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +hx_nc: NonCell(x), hx_val: RefVal(x, n, xl, xh, m, fp), +hy_val: RefVal(y, n, yl, yh, m, fp),
  hc: De.Code(De.Link.words(Cd.Modes.instr(Te.mode.of2(x, kc, pc), Te.mode.size(y, kc, pc, x), Ma.Op.number(o), 0, d, Nil{}), n, Nil{}), m, pc),
  +hk: De.Code(De.Link.words(Cd.Mode.words(Te.mode.of2(x, kc, pc), Cd.Mode.words(Te.mode.size(y, kc, pc, x), Nil{})), n, Nil{}), m, kc)) ->
  Sigma<&2, &2, U32, ee => S.Ins(m, pc, U32.from_nat(fp), Ma.Op.number(o), ee, Re.Number(n, d), xl, xh, yl, yh)>:
  +at = U32.sub(kc, pc)
  +mx = Cd.Ref.mode(x, at)
  +a2 = U32.add(at, Cd.Mode.size(mx))
  +my = Cd.Ref.mode(y, a2)
  +t1 = De.or.e(mx, my)
  +ex = mode.e.noncell(x, at, hx_nc)
  +ee_eq : {U32.or(0, t1) == De.Mode.e(my) : U32} =
    (%Equal.sym(U32, De.Mode.e(mx), 0, ex) : {U32.or(0, U32.or(_, De.Mode.e(my))) == De.Mode.e(my) : U32};
     (%Zhalf.u32.zero.or(De.Mode.e(my)) : {U32.or(0, U32.or(0, De.Mode.e(my))) == _ : U32}; Zhalf.u32.zero.or(U32.or(0, De.Mode.e(my)))))
  +he : K.Yes(N.fits(20n, U32.to_nat(U32.or(0, t1)))) =
    (%Equal.sym(U32, U32.or(0, t1), De.Mode.e(my), ee_eq) : K.Yes(N.fits(20n, U32.to_nat(_))); cell.fits20(y, a2, n, yl, yh, m, fp, hy_val))
  +hk_y = hk.for.y(x, y, at, n, m, kc, hk)
  block.ins.xy.e0.of(o, x, y, d, n, m, pc, kc, fp, xl, xh, yl, yh, he, hc,
    ref.val.arg(x, at, U32.or(0, t1), pc, fp, kc, Cd.Mode.words(my, Nil{}), n, m, xl, xh,
      Bl.u32.sub.cancel(pc, kc),
      j2 => +k2 => eq => noncell.absurd({U32.or(0, t1) == U32.from_nat(k2) : U32}, x, j2, k2, hx_nc, eq), hx_val, hk),
    ref.val.arg(y, a2, U32.or(0, t1), pc, fp, U32.add(kc, Cd.Mode.size(mx)), Nil{}, n, m, yl, yh,
      Bl.u32.sub.cancel.off(pc, kc, Cd.Mode.size(mx)),
      j2 => k2 => eq => (%eq : {U32.or(0, t1) == De.Mode.e(Cd.Ref.mode(_, a2)) : U32}; ee_eq), hy_val, hk_y))

def block.ins.xy.e0(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Cd.Word32, +rest: List<&2, Cd.Instr>,
  +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: Nat, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  hy_if: K.No(Cd.Ref.leaves(x)) -> NonCell(y),
  hx_val: RefVal(x, n, xl, xh, m, fp), hy_val: RefVal(y, n, yl, yh, m, fp),
  hb: Bl.Block(Con{Cd.Instr{o, x, y, 0, d}, rest}, n, m, pc, kc)) ->
  Sigma<&2, &2, U32, ee => S.Ins(m, pc, U32.from_nat(fp), Ma.Op.number(o), ee, Re.Number(n, d), xl, xh, yl, yh)>:
  (hc, (hk, _)) = hb
  {\{Cd.Ref.cell: +j => +k => hyn => \{Tuple: p0 => \{Tuple: hf0 => \{Tuple: h60 => \{Tuple: +hk20 => \{Tuple: hp0 => hh0 => hc0 => +hk0 => (+at = U32.sub(kc, pc); +a2 = U32.add(at, 0); +my = Cd.Ref.mode(y, a2); +hy_nc = hyn({==}); +ey = mode.e.noncell(y, a2, hy_nc); +ee_eq : {U32.or(0, U32.or(U32.from_nat(k), De.Mode.e(my))) == U32.from_nat(k) : U32} = (%Equal.sym(U32, De.Mode.e(my), 0, ey) : {U32.or(0, U32.or(U32.from_nat(k), _)) == U32.from_nat(k) : U32}; (%Zhalf.u32.or.zero(U32.from_nat(k)) : {U32.or(0, U32.or(U32.from_nat(k), 0)) == _ : U32}; Zhalf.u32.zero.or(U32.or(U32.from_nat(k), 0)))); +he : K.Yes(N.fits(20n, U32.to_nat(U32.or(0, U32.or(U32.from_nat(k), De.Mode.e(my)))))) = (%Equal.sym(U32, U32.or(0, U32.or(U32.from_nat(k), De.Mode.e(my))), U32.from_nat(k), ee_eq) : K.Yes(N.fits(20n, U32.to_nat(_))); fits20.from_nat(k, hk20)); +hk_y = hk.for.y(Cd.Ref.cell{j, k}, y, at, n, m, kc, hk0); block.ins.xy.e0.of(o, Cd.Ref.cell{j, k}, y, d, n, m, pc, kc, fp, xl, xh, yl, yh, he, hc0, ref.val.arg(Cd.Ref.cell{j, k}, at, U32.or(0, U32.or(U32.from_nat(k), De.Mode.e(my))), pc, fp, kc, Cd.Mode.words(my, Nil{}), n, m, xl, xh, Bl.u32.sub.cancel(pc, kc), j2 => k2 => eq => (%eq : {U32.or(0, U32.or(U32.from_nat(k), De.Mode.e(my))) == De.Mode.e(Cd.Ref.mode(_, 0)) : U32}; ee_eq), (p0, (hf0, (h60, (hk20, (hp0, hh0))))), hk0), ref.val.arg(y, a2, U32.or(0, U32.or(U32.from_nat(k), De.Mode.e(my))), pc, fp, U32.add(kc, 0), Nil{}, n, m, yl, yh, Bl.u32.sub.cancel.off(pc, kc, 0), j2 => +k2 => eq => noncell.absurd({U32.or(0, U32.or(U32.from_nat(k), De.Mode.e(my))) == U32.from_nat(k2) : U32}, y, j2, k2, hy_nc, eq), hy_val, hk_y))); \{}}; \{}}; \{}}; \{}}; \{}}; \{Cd.Ref.local: j => _ => hx_v => hc0 => hk0 => block.ins.xy.e0.noncell(o, Cd.Ref.local{j}, y, d, n, m, pc, kc, fp, xl, xh, yl, yh, Unit{}, hx_v, hy_val, hc0, hk0); \{Cd.Ref.const: wl => wh => _ => hx_v => hc0 => hk0 => block.ins.xy.e0.noncell(o, Cd.Ref.const{wl, wh}, y, d, n, m, pc, kc, fp, xl, xh, yl, yh, Unit{}, hx_v, hy_val, hc0, hk0); \{Cd.Ref.reg: ri => _ => hx_v => hc0 => hk0 => block.ins.xy.e0.noncell(o, Cd.Ref.reg{ri}, y, d, n, m, pc, kc, fp, xl, xh, yl, yh, Unit{}, hx_v, hy_val, hc0, hk0); \{Cd.Ref.any: _ => h0 => _ => _ => Empty.absurd(Sigma<&2, &2, U32, ee2 => S.Ins(m, pc, U32.from_nat(fp), Ma.Op.number(o), ee2, Re.Number(n, d), xl, xh, yl, yh)>, h0); \{}}}}}} : @x2: Cd.Ref -> @hy_if2: (K.No(Cd.Ref.leaves(x2)) -> NonCell(y)) -> @hx_val2: RefVal(x2, n, xl, xh, m, fp) -> @hc2: De.Code(De.Link.words(Cd.Modes.instr(Te.mode.of2(x2, kc, pc), Te.mode.size(y, kc, pc, x2), Ma.Op.number(o), 0, d, Nil{}), n, Nil{}), m, pc) -> @+hk2: De.Code(De.Link.words(Cd.Mode.words(Te.mode.of2(x2, kc, pc), Cd.Mode.words(Te.mode.size(y, kc, pc, x2), Nil{})), n, Nil{}), m, kc) -> Sigma<&2, &2, U32, ee3 => S.Ins(m, pc, U32.from_nat(fp), Ma.Op.number(o), ee3, Re.Number(n, d), xl, xh, yl, yh)>}(x, hy_if, hx_val, hc, hk)

def block.d.at(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +e0: U32, +d: Cd.Word32, +rest: List<&2, Cd.Instr>,
  +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32,
  hb: Bl.Block(Con{Cd.Instr{o, x, y, e0, d}, rest}, n, m, pc, kc)) ->
  F.At(m, 3, U32.add(pc, 3), Re.Number(n, d)):
  (hc, _) = hb
  +at = U32.sub(kc, pc)
  +mx = Cd.Ref.mode(x, at)
  +my = Cd.Ref.mode(y, U32.add(at, Cd.Mode.size(mx)))
  {\{Cd.Mode: _ => _ => _ => _ => \{Cd.Mode: _ => _ => _ => _ => \{Re.Nums: w2198 => w2199 => \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: h3 => _ => (%De.add.three(pc) : F.At(m, 3, _, Re.Number(Re.Nums{w2198, w2199}, d)); h3); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @mx2: Cd.Mode -> @my2: Cd.Mode -> @n2: Re.Nums -> @hc2: De.Code(De.Link.words(Cd.Modes.instr(mx2, my2, Ma.Op.number(o), e0, d, Nil{}), n2, Nil{}), m, pc) -> F.At(m, 3, U32.add(pc, 3), Re.Number(n2, d))}(mx, my, n, hc)

def stop6.none(+c: Md.Cfg, +k1: Nat, +m2: Mm.Buffers, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +two: U32, +acc2: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  hk1: L.Le(k1, 1n), +g2: Lo.Big(m2), r0: Ov.Reads(m2, 0, 0, 6),
  hst: Aw.Stopped(Md.Step.Steps(k1, c, most), m2, pc2, fp2, alt2, sp2, two, acc2, gs, xs, qs)) ->
  Sigma<&2, &2, Nat, k => K.P2(L.Le(k, 3n), {Md.Steps(k, c, most) == Md.end.no_result() : Md.Cfg})>:
  (+left2, (+b2, (+ts2, hlive))) = hst
  -t1 = Md.Step.Steps(k1, c, most)
  {\{Tuple: +a => ha => \{Tuple: +nv => hn => {\{Tuple: _ => \{Tuple: esrv => _ => (+ec = Equal.trans(Md.Cfg, Md.Steps(Nat.add(k1, 2n), c, most), Md.Step(t1, most), Md.end.no_result(), Hs.steps.add(k1, 2n, c, most), esrv); (Nat.add(k1, 2n), (Li.le([k1], [Li.F{Li.V{0n}, Li.C{1n}}], Li.P{Li.V{0n}, Li.C{2n}}, Li.C{3n}, (hk1, {==})), ec))); \{}}; \{}} : @hs2: Ac.Served(t1, m2, pc2, fp2, alt2, sp2, acc2, Md.Rest{ts2, gs, xs, qs}, most, 6, a, nv) -> Sigma<&2, &2, Nat, k3 => K.P2(L.Le(k3, 3n), {Md.Steps(k3, c, most) == Md.end.no_result() : Md.Cfg})>}(Ac.over(t1, m2, left2, pc2, fp2, alt2, sp2, two, acc2, b2, Md.Rest{ts2, gs, xs, qs}, most, 6, a, nv, g2, hlive, r0, ha, hn)); \{}}; \{}} : @h32: Sigma<&2, &2, U32, a2 => Ov.Reads(m2, 0, 3, a2)> -> @h42: Sigma<&2, &2, U32, nv2 => Ov.Reads(m2, 0, 4, nv2)> -> Sigma<&2, &2, Nat, k4 => K.P2(L.Le(k4, 3n), {Md.Steps(k4, c, most) == Md.end.no_result() : Md.Cfg})>}(Aw.word(m2, 3, g2, {==}), Aw.word(m2, 4, g2, {==}))

# Section 3: Ma.Op.go (Cd.Go)
# ---------------------------

# Section 4: Argument Passing (`arg`, `arg_two`) and Tail Jumps (`jump*`, `Cd.Jump.put`)
# --------------------------------------------------------------------------------------

# Helpers for Alt-bank St.Words bounds
def alt.fits(+m: Mm.Buffers, +sp: Nat, +top: Nat, +bank: Bool, +acc_vs: List<&2, Nt.Wd>,
  hr: Fr.Room(m, top), hsp: Li.Le(1n+sp, 16n), hacc: Li.Le(Te.length.of2(acc_vs), top)) ->
  K.Yes(N.fits(31n, Nat.add(Te.length.of2(acc_vs), Fr.Alt(sp, top, bank)))):
  +hswap = fp.swap(sp, top, bank)
  +hend = Li.le([Te.length.of2(acc_vs), top, Fr.Fp(sp, top, Bool.not(bank)), Te.mul.of3(sp, top), Nat.mul(16n, Nat.double(top))], [Li.F{Li.V{0n}, Li.V{1n}}, Li.f.P5(), Li.F{Li.V{3n}, Li.V{4n}}], Li.P{Li.V{0n}, Li.V{2n}}, Li.P{Li.C{64n}, Li.V{4n}}, (hacc, (Fr.fp.end(sp, top, Bool.not(bank)), (Li.mul.of2(sp, top, hsp), {==}))))
  %Equal.sym(Nat, Fr.Alt(sp, top, bank), Fr.Fp(sp, top, Bool.not(bank)), hswap) : K.Yes(N.fits(31n, Nat.add(Te.length.of2(acc_vs), _)))
  N.fits.le(31n, Nat.add(Te.length.of2(acc_vs), Fr.Fp(sp, top, Bool.not(bank))), Fr.Frame.end(top), hend, Fr.room.fits.end(m, top, hr))

def alt.ge6(+sp: Nat, +top: Nat, +bank: Bool) -> Li.Le(6n, Fr.Alt(sp, top, bank)):
  +hswap = fp.swap(sp, top, bank)
  %Equal.sym(Nat, Fr.Alt(sp, top, bank), Fr.Fp(sp, top, Bool.not(bank)), hswap) : Li.Le(6n, _)
  Li.le([Fr.Fp(sp, top, Bool.not(bank))], [Li.F{Li.C{64n}, Li.V{0n}}], Li.C{6n}, Li.V{0n}, (Fr.fp.ge64(sp, top, Bool.not(bank)), {==}))

def inv.room(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +m: Mm.Buffers, hi: Sp.Inv(n, top, two, s, vs, cs, bank, m)) -> Fr.Room(m, top):
  (_, (hr, _)) = hi
  hr

def inv.swap(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +vs2: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +m: Mm.Buffers, hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  hacc: St.Words(vs2, n, m, 0, Fr.Alt.of2(cs, top, bank))) ->
  Sp.Inv(n, top, two, s, vs2, cs, Bool.not(bank), m):
  (hcalm, (hroom, (his, (_, hcalls)))) = hi
  +sp = List.length(&2, Fr.Saved, cs)
  (hcalm, (hroom, (his,
    ((%fp.swap(sp, top, bank) : St.Words(vs2, n, m, 0, _); hacc), hcalls))))

# Abstract Exp.need runner for multi-argument Cd.Jump.put / Cd.Goto.put / Cd.Call.put / Nt.Ins.ret
# ------------------------------------------------------------------------------------------------

# Section 5: Dynamic Jumps (`goto`, `goto_one`, `Cd.Goto.put`)
# ------------------------------------------------------------

# Trap outcome types (reused by goto.wrong, goto_one.wrong, and trap.step)
def TrapStep(-c: Md.Cfg, -most: U32) -> Data:
  Sigma<&2, &2, Nat, k => K.P2(L.Le(k, 3n), {Md.Steps(k, c, most) == Md.end.no_result() : Md.Cfg})>

# LAW: Ma.Op.goto traps with Outcome.no_result in <= 3 steps when code[place] != arity
def goto.wrong.step(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +g: Cd.Ref, +place: U32, +gh: U32, +arity: U32, +f_arity: U32, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +htop: Li.Le(1n, top),
  +hsp: Fr.le.of2(cs),
  +hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  hg: RefVal(g, n, place, gh, m, Fr.fp.of2(cs, top, bank)),
  hat: F.At(m, 3, place, f_arity),
  +ne: K.No(U32.is_eq(f_arity, arity)),
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.goto{}, g, Cd.Ref.any{}, 0, Cd.Word32.k{arity}}, rest}, n, m, pc, kc),
  at: Fr.at.Fp(c, m, pc, cs, top, bank, two, acc, gs, xs, qs)) ->
  TrapStep(c, most):
  (calm, (hr, _)) = hi
  +sp = List.length(&2, Fr.Saved, cs)
  +t2 = Fr.of6.of2(sp, top, bank)
  +nz = Fr.fp.ne0(m, sp, top, bank, hr, hsp, htop)
  {\{Tuple: +k => \{Tuple: +m2 => \{Tuple: +ws => \{Tuple: left => \{Tuple: b => \{Tuple: ts => \{Tuple: hk => \{Tuple: +lw => \{Tuple: \{Tuple: +g2 => _ => up => (+fp = Fr.Fp(sp, top, bank); +s3 = Bl.same3.low(ws, m, m2, lw); +hg2 = ref.val.low(g, ws, n, place, gh, m, m2, fp, lw, hg); +hat2 = Equal.trans(Maybe<&2, U32>, Me.Read(m2, 3, place), Me.Read(m, 3, place), Some{f_arity}, Bl.same3.read(m, m2, place, s3), hat); +hb2 = Bl.block.same3(Con{Cd.Instr{Ma.Op.goto{}, g, Cd.Ref.any{}, 0, Cd.Word32.k{arity}}, rest}, n, m, m2, pc, kc, s3, hb); +at2 = U32.sub(kc, pc); +t1 = De.or.mode(g, at2); +ee_eq = Zhalf.u32.zero.or(De.Mode.e(Cd.Ref.mode(g, at2))); +he0 : K.Yes(N.fits(20n, U32.to_nat(t1))) = (%Equal.sym(U32, t1, De.Mode.e(Cd.Ref.mode(g, at2)), ee_eq) : K.Yes(N.fits(20n, U32.to_nat(_))); cell.fits20(g, at2, n, place, gh, m2, fp, hg2)); +hins0 = block.ins.x(Ma.Op.goto{}, g, 0, Cd.Word32.k{arity}, rest, n, m2, pc, kc, fp, place, gh, he0, j => k0 => eq => (%eq : {t1 == De.Mode.e(Cd.Ref.mode(_, at2)) : U32}; ee_eq), hg2, hb2); +en = Ex.number.k(n, arity); +hins = {(%en : Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh => S.Ins(m2, pc, U32.from_nat(fp), 65, t1, _, place, gh, yl, yh)>>; hins0) : Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh => S.Ins(m2, pc, U32.from_nat(fp), 65, t1, arity, place, gh, yl, yh)>>}; {\{Tuple: +yl2 => \{Tuple: +yh2 => ins => (+fp2 = Fr.Fp(sp, top, bank); +alt = Fr.Alt(sp, top, bank); +m3 = Sv.Spirv.with_control(m2, 0, 6); +hw = Lo.wrote(m2, 0, 6, g2, {==}); +g3 = Lo.big.move(m2, m3, g2, W.size(m2, 0, 0, 6, m3, 0, hw)); +r0_3 = W.there(m2, 0, 0, 6, m3, hw); +hst = Aw.ending(Md.Steps(k, c, most), left, two, pc, U32.from_nat(fp2), U32.from_nat(alt), U32.from_nat(sp), acc, m2, U32.add(pc, 4), U32.from_nat(fp2), U32.from_nat(alt), U32.from_nat(sp), acc, m3, b, ts, gs, xs, qs, most, up, D.none(65, two, pc, U32.from_nat(fp2), U32.from_nat(alt), U32.from_nat(sp), acc, t1, arity, place, gh, yl2, yh2, m2, True{}, U32.add(pc, 4), U32.from_nat(fp2), U32.from_nat(alt), U32.from_nat(sp), acc, arity, place, gh, U32.from_nat(fp2), m3, ins, Ch.goto.wrong(two, pc, U32.from_nat(fp2), U32.from_nat(alt), U32.from_nat(sp), acc, t1, arity, place, gh, yl2, yh2, m2, f_arity, m3, hat2, ne, hw), ({==}, {==}))); stop6.none(c, k, m3, U32.add(pc, 4), U32.from_nat(fp2), U32.from_nat(alt), U32.from_nat(sp), two, acc, gs, xs, qs, most, hk, g3, r0_3, hst)); \{}}; \{}} : @hins2: Sigma<&2, &2, U32, yl3 => Sigma<&2, &2, U32, yh3 => S.Ins(m2, pc, t2, 65, t1, arity, place, gh, yl3, yh3)>> -> TrapStep(c, most)}(hins)); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @wk2: Sp.WokeCalm(c, m, pc, t2, Fr.of4.of2(sp, top, bank), U32.from_nat(sp), two, acc, gs, xs, qs, most) -> TrapStep(c, most)}(Sp.wake.calm(c, m, pc, t2, Fr.of4.of2(sp, top, bank), U32.from_nat(sp), two, acc, gs, xs, qs, most, calm, nz, at))

# LAW: Ma.Op.goto_one traps with Outcome.no_result in <= 3 steps when code[place] != arity
def goto_one.wrong.step(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +g: Cd.Ref, +y: Cd.Ref, +i: Nat, +place: U32, +gh: U32, +yl: U32, +yh: U32, +arity: U32, +f_arity: U32, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +htop: Li.Le(1n, top),
  +hsp: Fr.le.of2(cs),
  +hfi: K.Yes(N.fits(20n, i)),
  +hg_nc: NonCell(g), +hy_nc: NonCell(y),
  +hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  hg: RefVal(g, n, place, gh, m, Fr.fp.of2(cs, top, bank)),
  hy: RefVal(y, n, yl, yh, m, Fr.fp.of2(cs, top, bank)),
  hat: F.At(m, 3, place, f_arity),
  +ne: K.No(U32.is_eq(f_arity, arity)),
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.goto_one{}, g, y, U32.from_nat(i), Cd.Word32.k{arity}}, rest}, n, m, pc, kc),
  at: Fr.at.Fp(c, m, pc, cs, top, bank, two, acc, gs, xs, qs)) ->
  TrapStep(c, most):
  (calm, (hr, _)) = hi
  +sp = List.length(&2, Fr.Saved, cs)
  +nz = Fr.fp.ne0(m, sp, top, bank, hr, hsp, htop)
  {\{Tuple: +k => \{Tuple: +m2 => \{Tuple: +ws => \{Tuple: left => \{Tuple: b => \{Tuple: ts => \{Tuple: hk => \{Tuple: +lw => \{Tuple: \{Tuple: +g2 => _ => up => (+fp = Fr.Fp(sp, top, bank); +alt = Fr.Alt(sp, top, bank); +s3 = Bl.same3.low(ws, m, m2, lw); +hg2 = ref.val.low(g, ws, n, place, gh, m, m2, fp, lw, hg); +hy2 = ref.val.low(y, ws, n, yl, yh, m, m2, fp, lw, hy); +hat2 = Equal.trans(Maybe<&2, U32>, Me.Read(m2, 3, place), Me.Read(m, 3, place), Some{f_arity}, Bl.same3.read(m, m2, place, s3), hat); +hb2 = Bl.block.same3(Con{Cd.Instr{Ma.Op.goto_one{}, g, y, U32.from_nat(i), Cd.Word32.k{arity}}, rest}, n, m, m2, pc, kc, s3, hb); +ins0 = block.ins.xy.nc(Ma.Op.goto_one{}, g, y, U32.from_nat(i), Cd.Word32.k{arity}, rest, n, m2, pc, kc, fp, place, gh, yl, yh, hg_nc, hy_nc, fits20.from_nat(i, hfi), hg2, hy2, hb2); +en = Ex.number.k(n, arity); +ins = {(%en : S.Ins(m2, pc, U32.from_nat(fp), 66, U32.from_nat(i), _, place, gh, yl, yh); ins0) : S.Ins(m2, pc, U32.from_nat(fp), 66, U32.from_nat(i), arity, place, gh, yl, yh)}; +m3 = Sv.Spirv.with_control(m2, 0, 6); +hw = Lo.wrote(m2, 0, 6, g2, {==}); +g3 = Lo.big.move(m2, m3, g2, W.size(m2, 0, 0, 6, m3, 0, hw)); +r0_3 = W.there(m2, 0, 0, 6, m3, hw); +hst = Aw.ending(Md.Steps(k, c, most), left, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, m2, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, m3, b, ts, gs, xs, qs, most, up, D.none(66, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, U32.from_nat(i), arity, place, gh, yl, yh, m2, True{}, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, arity, place, gh, U32.from_nat(fp), m3, ins, +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm => (-t1: Me.St = Me.St{[Bool.pick(U32, True{}, 0, run), left, pc, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), two, acc, 66, U32.from_nat(i), pa, pb, arity, place, gh, yl, yh, place, gh, 0, U32.from_nat(fp), ok, u, w, fs, fe, fm], m3}; (u, (w, Run.if.no(e0 => {e0 == Some{t1} : Run.End()}, Ma.Eq(Imp.Exp.at{3, Ma.X()}, Ma.V(Ma.PD())), Ma.Let(Ma.RL(), Ma.Y(), Ma.Let(Ma.RH(), Ma.YH(), Ma.Jump(Ma.X(), Ma.K(1)))), Ma.Stop(Ma.K(6)), Ma.End(), 66, 66, [run, left, pc, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), two, acc, 66, U32.from_nat(i), pa, pb, arity, place, gh, yl, yh, place, gh, 0, U32.from_nat(fp), ok, u, w, fs, fe, fm], m2, Me.Bit(U32.is_eq(f_arity, arity)), Run.bin(Imp.Bin.eq{}, Imp.Exp.at{3, Ma.X()}, Ma.V(Ma.PD()), [run, left, pc, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), two, acc, 66, U32.from_nat(i), pa, pb, arity, place, gh, yl, yh, place, gh, 0, U32.from_nat(fp), ok, u, w, fs, fe, fm], m2, f_arity, arity, Me.Bit(U32.is_eq(f_arity, arity)), Run.at(3, Ma.X(), [run, left, pc, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), two, acc, 66, U32.from_nat(i), pa, pb, arity, place, gh, yl, yh, place, gh, 0, U32.from_nat(fp), ok, u, w, fs, fe, fm], m2, place, f_arity, {==}, hat2), {==}, {==}), Wor.bit.no(U32.is_eq(f_arity, arity), ne), Run.put(e1 => {Run.Then(e1, Ma.End(), 66, 66) == Some{t1} : Run.End()}, 0, Ma.K(0), Ma.K(6), Ma.Let(Ma.Run(), Ma.K(0), Ma.End()), 66, 66, [run, left, pc, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), two, acc, 66, U32.from_nat(i), pa, pb, arity, place, gh, yl, yh, place, gh, 0, U32.from_nat(fp), ok, u, w, fs, fe, fm], m2, 0, 6, m3, {==}, {==}, hw, {==}))))), ({==}, {==}))); stop6.none(c, k, m3, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), two, acc, gs, xs, qs, most, hk, g3, r0_3, hst)); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @wk2: Sp.WokeCalm(c, m, pc, Fr.of6.of2(sp, top, bank), Fr.of4.of2(sp, top, bank), U32.from_nat(sp), two, acc, gs, xs, qs, most) -> TrapStep(c, most)}(Sp.wake.calm(c, m, pc, Fr.of6.of2(sp, top, bank), Fr.of4.of2(sp, top, bank), U32.from_nat(sp), two, acc, gs, xs, qs, most, calm, nz, at))

# Section 6: Calls (`call_arg`, `call_arg_two`, `call`, `call_one`, `Cd.Call.put`)
# --------------------------------------------------------------------------------

# Helpers for next call frame Base(1 + sp, top)
def next.fits(+m: Mm.Buffers, +sp: Nat, +top: Nat, +acc_vs: List<&2, Nt.Wd>,
  hr: Fr.Room(m, top), hsp2: Li.Le(2n+sp, 16n), hacc: Li.Le(Te.length.of2(acc_vs), top)) ->
  K.Yes(N.fits(31n, Nat.add(Te.length.of2(acc_vs), Fr.Base(1n+sp, top)))):
  +hend = Li.le([Te.length.of2(acc_vs), top, Fr.Base(1n+sp, top), Nat.mul(2n+sp, Nat.double(top)), Nat.mul(16n, Nat.double(top))], [Li.F{Li.V{0n}, Li.V{1n}}, Li.f.P5(), Li.F{Li.V{3n}, Li.V{4n}}], Li.P{Li.V{0n}, Li.V{2n}}, Li.P{Li.C{64n}, Li.V{4n}}, (hacc, (Fr.fp.end(1n+sp, top, False{}), (Li.le.mul(2n+sp, 16n, Nat.double(top), hsp2), {==}))))
  N.fits.le(31n, Nat.add(Te.length.of2(acc_vs), Fr.Base(1n+sp, top)), Fr.Frame.end(top), hend, Fr.room.fits.end(m, top, hr))

def save.lt.end(+sp: Nat, +top: Nat, hsp: Li.Le(1n+sp, 16n)) -> Li.Le(1n+Nat.add(32n, sp), Fr.Frame.end(top)):
  Li.le([sp, Nat.mul(16n, Nat.double(top))], [Li.f.V()], Li.P{Li.C{1n}, Li.P{Li.C{32n}, Li.V{0n}}}, Li.P{Li.C{64n}, Li.V{1n}}, (hsp, {==}))

def inv.enter.call(+n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +pc: U32, +m: Mm.Buffers, +m2: Mm.Buffers,
  +p: W.Put(m, 0, St.At(Nat.add(32n, List.length(&2, Fr.Saved, cs))), pc, Fr.of9.of2(cs, top, bank), m2),
  +hsp: Fr.le.of3(cs),
  +hgs: St.le.regs(s),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hacc: Li.Le(Te.length.of2(acc_vs), top),
  +hi: Sp.Inv(n, top, U32.from_nat(Nat.double(top)), s, vs, cs, bank, m),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Base.of2(cs, top))) ->
  Sp.Inv(n, top, U32.from_nat(Nat.double(top)), s, acc_vs, Con{Fr.Saved{pc, bank, vs}, cs}, False{}, m2):
  +sp = List.length(&2, Fr.Saved, cs)
  +two = U32.from_nat(Nat.double(top))
  +hsp1 = Li.le([sp], [Li.f.P7()], Li.P{Li.C{1n}, Li.V{0n}}, Li.C{16n}, (hsp, {==}))
  +hr = inv.room(n, top, two, s, vs, cs, bank, m, hi)
  {\{Tuple: calm2 => \{Tuple: room2 => \{Tuple: is2 => calls2 => (+sp2 = List.length(&2, Fr.Saved, cs); +fp = Fr.Fp(sp2, top, bank); +nb = Fr.Base(1n+sp2, top); +hsp12 = Li.le([sp2], [Li.f.P7()], Li.P{Li.C{1n}, Li.V{0n}}, Li.C{16n}, (hsp, {==})); +hk = N.fits.le(31n, Nat.add(32n, sp2), 48n, Li.le([sp2], [Li.f.V()], Li.P{Li.C{32n}, Li.V{0n}}, Li.C{48n}, (hsp12, {==})), {==}); +hlt = Li.le([sp2, nb], [Li.f.V(), Li.F{Li.C{64n}, Li.V{1n}}], Li.P{Li.C{1n}, Li.P{Li.C{32n}, Li.V{0n}}}, Li.V{1n}, (hsp12, (Fr.fp.ge64(1n+sp2, top, False{}), {==}))); (calm2, (room2, (is2, (Rf.words.put.below(acc_vs, m, 0, Nat.add(32n, sp2), pc, U32.from_nat(fp), m2, n, nb, p, hk, next.fits(m, sp2, top, acc_vs, hr, hsp, hacc), hlt, hwords), calls2))))); \{}}; \{}}; \{}} : @hpush2: K.P2(Aw.Calm(m2, U32.from_nat(Nat.double(top))), K.P2(Fr.Room(m2, top), K.P2(St.Is(n, s, m2), Fr.Calls(Con{Fr.Saved{pc, bank, vs}, cs}, n, top, m2)))) -> Sp.Inv(n, top, U32.from_nat(Nat.double(top)), s, acc_vs, Con{Fr.Saved{pc, bank, vs}, cs}, False{}, m2)}(Wr.inv.call.push(n, top, two, s, vs, cs, bank, pc, m, m2, p, hsp1, hgs, hvs, hi))

# Section 7: Return (`Ma.Op.return`, `Nt.Ins.ret`)
# ------------------------------------------------

# General Inv update for overwriting/setting any local d < top in the current frame
def inv.put.set.of(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +d: Nat, +w: Nt.Wd, +rl: U32, +rh: U32, +m: Mm.Buffers, +m2: Mm.Buffers,
  +q: Nat, +hsz: {W.Size(m, 0) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>},
  +fq: K.Yes(N.fits(16n, q)), +hle_end: Li.Le(Fr.Frame.end(top), Q.times2(13n, q)),
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hd: Li.Le(1n+d, top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +p: W.Put(m, 0, St.At(Nat.add(d, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))), rl, rh, m2),
  rw: Re.Is(n, w, rl, rh),
  hcalm: Aw.Calm(m, two), his: St.Is(n, s, m),
  hloc: St.Words(vs, n, m, 0, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  hcalls: Fr.Calls(cs, n, top, m)) ->
  Sp.Inv(n, top, two, s, Nt.Wds.set(vs, d, w), cs, bank, m2):
  +hr = Wr.room.mk(m, top, q, hsz, fq, hle_end)
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +k = Nat.add(d, fp)
  +hlt_end : Li.Le(1n+k, Fr.Frame.end(top)) = (%K.add.comm(fp, d) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, d, hsp, hd))
  +hk = Fr.room.fits(m, top, k, hr, hlt_end)
  +hki_q = K.le.trans(1n+k, Fr.Frame.end(top), Q.times2(13n, q), hlt_end, hle_end)
  +hsz2 = Equal.trans(Maybe<&2, U32>, W.Size(m2, 0), W.Size(m, 0), Some{U32.mul(U32.from_nat(q), 16384)}, W.puts.size(m, 0, St.At(k), rl, rh, m2, 0, p), hsz)
  +hend_vs = Li.le([List.length(&2, Nt.Wd, vs), top, fp, Nat.mul(1n+sp, Nat.double(top)), Nat.mul(16n, Nat.double(top))], [Li.F{Li.V{0n}, Li.V{1n}}, Li.F{Li.P{Li.V{2n}, Li.V{1n}}, Li.P{Li.C{64n}, Li.V{3n}}}, Li.F{Li.V{3n}, Li.V{4n}}], Li.P{Li.V{0n}, Li.V{2n}}, Li.P{Li.C{64n}, Li.V{4n}}, (hvs, (Fr.fp.end(sp, top, bank), (Li.le.mul(1n+sp, 16n, Nat.double(top), hsp), {==}))))
  +hvs_fit = N.fits.le(31n, Nat.add(List.length(&2, Nt.Wd, vs), fp), Fr.Frame.end(top), hend_vs, Fr.room.fits.end(m, top, hr))
  +hge64 = Li.le([d, fp], [Li.F{Li.C{64n}, Li.V{1n}}], Li.C{64n}, Li.P{Li.V{0n}, Li.V{1n}}, (Fr.fp.ge64(sp, top, bank), {==}))
  +hge6 = Li.le([k], [Li.F{Li.C{64n}, Li.V{0n}}], Li.C{6n}, Li.V{0n}, (hge64, {==}))
  +hge20 = Li.le([k], [Li.F{Li.C{64n}, Li.V{0n}}], Li.C{20n}, Li.V{0n}, (hge64, {==}))
  +hgs_k = Li.le([List.length(&2, Nt.Wd, St.State.regs(s)), k], [Li.F{Li.V{0n}, Li.C{8n}}, Li.F{Li.C{64n}, Li.V{1n}}], Li.P{Li.V{0n}, Li.C{8n}}, Li.V{1n}, (hgs, (hge64, {==})))
  +hge_base = Li.le([Fr.Base(sp, top), fp, d], [Li.F{Li.V{0n}, Li.V{1n}}], Li.V{0n}, Li.P{Li.V{2n}, Li.V{1n}}, (Fr.fp.ge.base(sp, top, bank), {==}))
  +hsp16 = Li.le([sp], [Li.F{Li.P{Li.C{1n}, Li.V{0n}}, Li.C{16n}}], Li.V{0n}, Li.C{16n}, (hsp, {==}))
  (St.calm.put.ctl(m, k, rl, rh, m2, two, p, hk, hge6, hcalm),
   (Fr.room.put(m, 0, St.At(k), rl, rh, m2, top, p, hr),
    (St.is.put.ctl(m, k, rl, rh, m2, n, s, p, hk, hge20, hgs_k, his),
     (Rf.words.put.set(vs, d, m, 0, q, rl, rh, m2, n, w, fp, p, hsz2, fq, hki_q, hvs_fit, rw, hloc),
      Fr.calls.put.above(cs, n, top, m, k, rl, rh, m2, p, hk, hsp16, hge_base, hcalls)))))
# Section 7: Return (`Ma.Op.return`, `Nt.Ins.ret`)
# ------------------------------------------------


# LAW: writing a local at any d < top updates Inv with Nt.Wds.set(vs, d, w)
def inv.put.set(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +d: Nat, +w: Nt.Wd, +rl: U32, +rh: U32, +m: Mm.Buffers, +m2: Mm.Buffers,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hd: Li.Le(1n+d, top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +p: W.Put(m, 0, St.At(Nat.add(d, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))), rl, rh, m2),
  rw: Re.Is(n, w, rl, rh), hi: Sp.Inv(n, top, two, s, vs, cs, bank, m)) ->
  Sp.Inv(n, top, two, s, Nt.Wds.set(vs, d, w), cs, bank, m2):
  (hcalm, ((+q, (hsz, (fq, hle_end))), (his, (hloc, hcalls)))) = hi
  inv.put.set.of(n, top, two, s, vs, cs, bank, d, w, rl, rh, m, m2, q, hsz, fq, hle_end, hgs, hvs, hd, hsp, p, rw, hcalm, his, hloc, hcalls)

def wds.set.len(ws: List<&2, Nt.Wd>, +w: Nt.Wd) -> {Nt.Wds.set(ws, List.length(&2, Nt.Wd, ws), w) == Nt.Wds.snoc(ws, w) : List<&2, Nt.Wd>}:
  match ws:
    case Nil{}:
      {==}
    case Con{v, rest}:
      %wds.set.len(rest, w) : {Con{v, Nt.Wds.set(rest, List.length(&2, Nt.Wd, rest), w)} == Con{v, _} : List<&2, Nt.Wd>}
      {==}

# LAW: Nt.Ins.trap (Cd.Host.put(6, Ref.any{}, Ref.any{}, r)) reaches Outcome.no_result in <= 3 steps from Sp.Inv alone
def trap.step(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +htop: Li.Le(1n, top),
  +hsp: Fr.le.of2(cs),
  +hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  hb: Bl.Block(Out.xs(Cd.Host.put(6, Cd.Ref.any{}, Cd.Ref.any{}, r)), n, m, pc, kc),
  at: Fr.at.Fp(c, m, pc, cs, top, bank, two, acc, gs, xs, qs)) ->
  TrapStep(c, most):
  (calm, (hr, _)) = hi
  +sp = List.length(&2, Fr.Saved, cs)
  +t1 = Fr.of6.of2(sp, top, bank)
  +ins0 : Cd.Instr = Te.Instr.host()
  +hba : Bl.Block(Con{ins0, Out.xs(r)}, n, m, pc, kc) = (%{\{Cd.Out: _ => _ => _ => {==}; \{}} : @o2: Cd.Out -> {Out.xs(Cd.Out.ins(o2, ins0)) == Con{ins0, Out.xs(o2)} : List<&2, Cd.Instr>}}(r) : Bl.Block(_, n, m, pc, kc); hb)
  {\{Tuple: +k => \{Tuple: +m2 => \{Tuple: ws => \{Tuple: left => \{Tuple: b => \{Tuple: ts => \{Tuple: hk => \{Tuple: lw => \{Tuple: \{Tuple: +g2 => _ => up => (+fp = Fr.Fp(sp, top, bank); +s3 = Bl.same3.low(ws, m, m2, lw); +hb2 = Bl.block.same3(Con{Te.Instr.host(), Out.xs(r)}, n, m, m2, pc, kc, s3, hba); +hins0 = block.ins.none(Ma.Op.host{}, 0, Cd.Word32.k{6}, Out.xs(r), n, m2, pc, kc, fp, {==}, hb2); +en = Ex.number.k(n, 6); +hins = {(%en : Sigma<&2, &2, U32, xl => Sigma<&2, &2, U32, xh => Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh => S.Ins(m2, pc, U32.from_nat(fp), 70, 0, _, xl, xh, yl, yh)>>>>; hins0) : Sigma<&2, &2, U32, xl => Sigma<&2, &2, U32, xh => Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh => S.Ins(m2, pc, U32.from_nat(fp), 70, 0, 6, xl, xh, yl, yh)>>>>}; {\{Tuple: +xl2 => \{Tuple: +xh2 => \{Tuple: +yl2 => \{Tuple: +yh2 => ins => (+fp2 = Fr.Fp(sp, top, bank); +alt = Fr.Alt(sp, top, bank); +m3 = Sv.Spirv.with_control(m2, 3, xl2); +hw1 = Lo.wrote(m2, 3, xl2, g2, {==}); +g3 = Lo.big.move(m2, m3, g2, W.size(m2, 0, 3, xl2, m3, 0, hw1)); +m4 = Sv.Spirv.with_control(m3, 4, yl2); +hw2 = Lo.wrote(m3, 4, yl2, g3, {==}); +g4 = Lo.big.move(m3, m4, g3, W.size(m3, 0, 4, yl2, m4, 0, hw2)); +m5 = Sv.Spirv.with_control(m4, 0, 6); +hw3 = Lo.wrote(m4, 0, 6, g4, {==}); +g5 = Lo.big.move(m4, m5, g4, W.size(m4, 0, 0, 6, m5, 0, hw3)); +r0_5 = W.there(m4, 0, 0, 6, m5, hw3); +hst = Aw.ending(Md.Steps(k, c, most), left, two, pc, U32.from_nat(fp2), U32.from_nat(alt), U32.from_nat(sp), acc, m2, U32.add(pc, 4), U32.from_nat(fp2), U32.from_nat(alt), U32.from_nat(sp), acc, m5, b, ts, gs, xs, qs, most, up, D.none(70, two, pc, U32.from_nat(fp2), U32.from_nat(alt), U32.from_nat(sp), acc, 0, 6, xl2, xh2, yl2, yh2, m2, True{}, U32.add(pc, 4), U32.from_nat(fp2), U32.from_nat(alt), U32.from_nat(sp), acc, 6, xl2, xh2, U32.from_nat(fp2), m5, ins, Ch.host(two, pc, U32.from_nat(fp2), U32.from_nat(alt), U32.from_nat(sp), acc, 0, 6, xl2, xh2, yl2, yh2, m2, m3, m4, m5, hw1, hw2, hw3), ({==}, {==}))); stop6.none(c, k, m5, U32.add(pc, 4), U32.from_nat(fp2), U32.from_nat(alt), U32.from_nat(sp), two, acc, gs, xs, qs, most, hk, g5, r0_5, hst)); \{}}; \{}}; \{}}; \{}} : @hins2: Sigma<&2, &2, U32, xl3 => Sigma<&2, &2, U32, xh3 => Sigma<&2, &2, U32, yl3 => Sigma<&2, &2, U32, yh3 => S.Ins(m2, pc, t1, 70, 0, 6, xl3, xh3, yl3, yh3)>>>> -> TrapStep(c, most)}(hins)); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @wk2: Sp.WokeCalm(c, m, pc, t1, Fr.of4.of2(sp, top, bank), U32.from_nat(sp), two, acc, gs, xs, qs, most) -> TrapStep(c, most)}(Sp.wake.calm(c, m, pc, t1, Fr.of4.of2(sp, top, bank), U32.from_nat(sp), two, acc, gs, xs, qs, most, calm, Fr.fp.ne0(m, sp, top, bank, hr, hsp, htop), at))
