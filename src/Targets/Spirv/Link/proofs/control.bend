import Base
import ../../../shared/outcome.bend as Oc
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/word.bend as Wd
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32.bend as U321
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../../../Compiler/Native/impl.bend as Nt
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
import ../../Machine/proofs/floats/linear.bend as Li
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
import ./layout.bend as Ly
import ./host_step.bend as Hs
import ./exp.bend as Ex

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

def out.ins.xs(o: Cd.Out, +i: Cd.Instr) -> {Out.xs(Cd.Out.ins(o, i)) == Con{i, Out.xs(o)} : List<&2, Cd.Instr>}:
  match o:
    case Cd.Out{_, _, _}:
      {==}

def number.k(n: Re.Nums, +x: U32) -> {Re.Number(n, Cd.Word32.k{x}) == x : U32}:
  match n:
    case Re.Nums{_, _}:
      {==}

def snoc.len(ws: List<&2, Nt.Wd>, +w: Nt.Wd) -> {List.length(&2, Nt.Wd, Nt.Wds.snoc(ws, w)) == 1n+List.length(&2, Nt.Wd, ws) : Nat}:
  match ws:
    case Nil{}:
      {==}
    case Con{_, rest}:
      Equal.cong(Nat, Nat, k => 1n+k, List.length(&2, Nt.Wd, Nt.Wds.snoc(rest, w)), 1n+List.length(&2, Nt.Wd, rest), snoc.len(rest, w))

def snoc.app(ws: List<&2, Nt.Wd>, +w: Nt.Wd) -> {Nt.Wds.snoc(ws, w) == List.append(&2, Nt.Wd, ws, [w]) : List<&2, Nt.Wd>}:
  match ws:
    case Nil{}:
      {==}
    case Con{+x, rest}:
      Equal.cong(List<&2, Nt.Wd>, List<&2, Nt.Wd>, zs => Con{x, zs}, Nt.Wds.snoc(rest, w), List.append(&2, Nt.Wd, rest, [w]), snoc.app(rest, w))

def app.snoc.cons(+acc: List<&2, Nt.Wd>, +w: Nt.Wd, +rest: List<&2, Nt.Wd>) ->
  {List.append(&2, Nt.Wd, Nt.Wds.snoc(acc, w), rest) == List.append(&2, Nt.Wd, acc, Con{w, rest}) : List<&2, Nt.Wd>}:
  Equal.trans(List<&2, Nt.Wd>,
    List.append(&2, Nt.Wd, Nt.Wds.snoc(acc, w), rest),
    List.append(&2, Nt.Wd, List.append(&2, Nt.Wd, acc, [w]), rest),
    List.append(&2, Nt.Wd, acc, Con{w, rest}),
    Equal.cong(List<&2, Nt.Wd>, List<&2, Nt.Wd>, zs => List.append(&2, Nt.Wd, zs, rest), Nt.Wds.snoc(acc, w), List.append(&2, Nt.Wd, acc, [w]), snoc.app(acc, w)),
    K.app.assoc(Nt.Wd, acc, [w], rest))

def at.add2(+k: Nat) -> {U32.add(St.At(k), 2) == St.At(1n+k) : U32}:
  %Equal.sym(U32, St.At(k), Gr.U(Nat.double(k)), St.at.u(k)) : {U32.add(_, 2) == St.At(1n+k) : U32}
  %Equal.sym(U32, St.At(1n+k), Gr.U(2n+Nat.double(k)), St.at.u(1n+k)) : {U32.add(Gr.U(Nat.double(k)), 2) == _ : U32}
  Gr.eq([Nat.double(k)], [], Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.k{2}}, Gr.G.n{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}}, {==})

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

def u32.add1.succ(+k: Nat) -> {U32.add(U32.from_nat(k), 1) == U32.from_nat(1n+k) : U32}:
  %Equal.sym(U32, U32.from_nat(k), Gr.U(k), N.u32.from(k)) : {U32.add(_, 1) == U32.from_nat(1n+k) : U32}
  %Equal.sym(U32, U32.from_nat(1n+k), Gr.U(1n+k), N.u32.from(1n+k)) : {U32.add(Gr.U(k), 1) == _ : U32}
  Gr.eq([k], [], Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.k{1}}, Gr.G.n{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}}, {==})

def u32.or.zero(x: U32) -> {U32.or(x, 0) == x : U32}:
  match x:
    case U32{+w}:
      Equal.cong(Word(32n), U32, v => U32{v}, Word.or(32n, w, Word.zero(32n)), w, Wd.or.zero(32n, w))

def u32.zero.or(x: U32) -> {U32.or(0, x) == x : U32}:
  match x:
    case U32{+w}:
      Equal.cong(Word(32n), U32, v => U32{v}, Word.or(32n, Word.zero(32n), w), w, Wd.zero.or(32n, w))

def fits20.from_nat(+i: Nat, +hi: {N.fits(20n, i) == True{} : Bool}) ->
  {N.fits(20n, U32.to_nat(U32.from_nat(i))) == True{} : Bool}:
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(i)), i, U321.to.from(i, N.fits.more(20n, 12n, i, hi))) : {N.fits(20n, _) == True{} : Bool}
  hi

def room.fits.top(+m: Mm.Buffers, +top: Nat, hr: Fr.Room(m, top)) -> {N.fits(31n, top) == True{} : Bool}:
  +h1 : Li.Le(top, Fr.Frame.end(top)) =
    (%Equal.sym(Nat, Nat.double(top), Nat.add(top, top), Fr.dbl.add(top)) : Li.Le(top, Nat.add(64n, Nat.add(_, Nat.mul(15n, Nat.double(top)))));
     Li.le([top, Nat.mul(15n, Nat.double(top))], [], Li.E.v{0n}, Li.E.a{Li.E.k{64n}, Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{0n}}, Li.E.v{1n}}}, Unit{}, {==}))
  N.fits.le(31n, top, Fr.Frame.end(top), h1, Fr.room.fits.end(m, top, hr))

def call.base.eq(+sp: Nat, +top: Nat, +hsp: Li.Le(1n+sp, 16n)) ->
  {U32.add(64, U32.mul(U32.add(U32.from_nat(sp), 1), U32.from_nat(Nat.double(top)))) == U32.from_nat(Fr.Base(1n+sp, top)) : U32}:
  +hf = N.fits.le(32n, 1n+sp, 16n, hsp, {==})
  %Equal.sym(U32, U32.add(U32.from_nat(sp), 1), U32.from_nat(1n+sp), u32.add1.succ(sp)) :
    {U32.add(64, U32.mul(_, U32.from_nat(Nat.double(top)))) == U32.from_nat(Fr.Base(1n+sp, top)) : U32}
  %Equal.sym(U32, U32.mul(U32.from_nat(1n+sp), U32.from_nat(Nat.double(top))), Gr.U(Nat.mul(1n+sp, Nat.double(top))), Wr.u32.mul.nat(1n+sp, Nat.double(top), hf)) :
    {U32.add(64, _) == U32.from_nat(Fr.Base(1n+sp, top)) : U32}
  %Equal.sym(U32, U32.from_nat(Fr.Base(1n+sp, top)), Gr.U(Fr.Base(1n+sp, top)), N.u32.from(Fr.Base(1n+sp, top))) :
    {U32.add(64, Gr.U(Nat.mul(1n+sp, Nat.double(top)))) == _ : U32}
  Equal.sym(U32, Gr.U(Nat.add(64n, Nat.mul(1n+sp, Nat.double(top)))), U32.add(Gr.U(64n), Gr.U(Nat.mul(1n+sp, Nat.double(top)))), Gr.nat(64n, Nat.mul(1n+sp, Nat.double(top))))

def call.alt.eq(+sp: Nat, +top: Nat, +hsp: Li.Le(1n+sp, 16n), +ht: {N.fits(31n, top) == True{} : Bool}) ->
  {U32.add(U32.add(64, U32.mul(U32.add(U32.from_nat(sp), 1), U32.from_nat(Nat.double(top)))), O.Right(U32.from_nat(Nat.double(top)), 1n)) == U32.from_nat(Fr.Alt(1n+sp, top, False{})) : U32}:
  %Equal.sym(U32, U32.add(64, U32.mul(U32.add(U32.from_nat(sp), 1), U32.from_nat(Nat.double(top)))), U32.from_nat(Fr.Base(1n+sp, top)), call.base.eq(sp, top, hsp)) :
    {U32.add(_, O.Right(U32.from_nat(Nat.double(top)), 1n)) == U32.from_nat(Fr.Alt(1n+sp, top, False{})) : U32}
  +eright : {O.Right(U32.from_nat(Nat.double(top)), 1n) == Gr.U(top) : U32} =
    (%Equal.sym(U32, U32.from_nat(Nat.double(top)), Gr.U(Nat.double(top)), N.u32.from(Nat.double(top))) : {O.Right(_, 1n) == Gr.U(top) : U32};
     Equal.trans(U32, O.Right(Gr.U(Nat.double(top)), 1n), Gr.U(Q.half(Nat.double(top))), Gr.U(top),
       Nu.right(1n, Nat.double(top), Q.fits.double(top, 31n, ht)),
       Equal.cong(Nat, U32, x => Gr.U(x), Q.half(Nat.double(top)), top, Rf.half.double(top))))
  %Equal.sym(U32, O.Right(U32.from_nat(Nat.double(top)), 1n), Gr.U(top), eright) :
    {U32.add(U32.from_nat(Fr.Base(1n+sp, top)), _) == U32.from_nat(Nat.add(Fr.Base(1n+sp, top), top)) : U32}
  %Equal.sym(U32, U32.from_nat(Fr.Base(1n+sp, top)), Gr.U(Fr.Base(1n+sp, top)), N.u32.from(Fr.Base(1n+sp, top))) :
    {U32.add(_, Gr.U(top)) == U32.from_nat(Nat.add(Fr.Base(1n+sp, top), top)) : U32}
  %Equal.sym(U32, U32.from_nat(Nat.add(Fr.Base(1n+sp, top), top)), Gr.U(Nat.add(Fr.Base(1n+sp, top), top)), N.u32.from(Nat.add(Fr.Base(1n+sp, top), top))) :
    {U32.add(Gr.U(Fr.Base(1n+sp, top)), Gr.U(top)) == _ : U32}
  Equal.sym(U32, Gr.U(Nat.add(Fr.Base(1n+sp, top), top)), U32.add(Gr.U(Fr.Base(1n+sp, top)), Gr.U(top)), Gr.nat(Fr.Base(1n+sp, top), top))

def call.save.addr(+sp: Nat) -> {U32.add(O.Left(U32.from_nat(sp), 1n), 64) == St.At(Nat.add(32n, sp)) : U32}:
  %Equal.sym(U32, St.At(sp), Gr.U(Nat.double(sp)), St.at.u(sp)) : {U32.add(_, 64) == St.At(Nat.add(32n, sp)) : U32}
  %Equal.sym(U32, St.At(Nat.add(32n, sp)), Gr.U(Nat.double(Nat.add(32n, sp))), St.at.u(Nat.add(32n, sp))) : {U32.add(Gr.U(Nat.double(sp)), 64) == _ : U32}
  %Equal.sym(Nat, Nat.double(Nat.add(32n, sp)), Nat.add(64n, Nat.double(sp)), Rf.double.add(32n, sp)) : {U32.add(Gr.U(Nat.double(sp)), 64) == Gr.U(_) : U32}
  Gr.eq([Nat.double(sp)], [], Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.k{64}}, Gr.G.n{Li.E.a{Li.E.k{64n}, Li.E.v{0n}}}, {==})

# Memory preservation (buf 1, buf 2, control word 5) and uniform step budgets
def Same125(+m: Mm.Buffers, +m2: Mm.Buffers) -> Data:
  K.P2(Ex.Same1(m, m2), K.P2(Ex.Same2(m, m2), {Me.Read(m2, 0, 5) == Me.Read(m, 0, 5) : Maybe<&2, U32>}))

def same125.trans(+m: Mm.Buffers, +m1: Mm.Buffers, +m2: Mm.Buffers,
  a: Same125(m, m1), b: Same125(m1, m2)) -> Same125(m, m2):
  (s1_1, (s2_1, r5_1)) = a
  (s1_2, (s2_2, r5_2)) = b
  (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 1), Mm.Buffers.at(m1, 1), Mm.Buffers.at(m, 1), s1_2, s1_1),
   (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 2), Mm.Buffers.at(m1, 2), Mm.Buffers.at(m, 2), s2_2, s2_1),
    Equal.trans(Maybe<&2, U32>, Me.Read(m2, 0, 5), Me.Read(m1, 0, 5), Me.Read(m, 0, 5), r5_2, r5_1)))

def same125.low(+vs: List<&2, Lo.Low>, +m: Mm.Buffers, +m2: Mm.Buffers,
  +l: Lo.Lows(vs, m, m2), +er5: {Me.Read(m2, 0, 5) == Me.Read(m, 0, 5) : Maybe<&2, U32>}) -> Same125(m, m2):
  (Ex.same1.low(vs, m, m2, l), (Ex.same2.low(vs, m, m2, l), er5))

def same125.put(+m: Mm.Buffers, +k: Nat, +l0: U32, +h0: U32, +m2: Mm.Buffers,
  +p: W.Put(m, 0, St.At(k), l0, h0, m2), +hk: {N.fits(31n, k) == True{} : Bool}, +hge: Li.Le(6n, k)) -> Same125(m, m2):
  (Ex.same1.put(m, 0, St.At(k), l0, h0, m2, p, {==}),
   (Ex.same2.put(m, 0, St.At(k), l0, h0, m2, p, {==}),
    Ex.read5.put.ctl(m, k, l0, h0, m2, p, hk, hge)))

def ge6.add.r(+a: Nat, +b: Nat, h: Li.Le(6n, a)) -> Li.Le(6n, Nat.add(a, b)):
  Li.le([a, b], [Li.Two{Li.E.k{6n}, Li.E.v{0n}}], Li.E.k{6n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (h, Unit{}), {==})

def Exps.budget(es: List<&2, Nt.Exp>) -> Nat:
  match es:
    case Nil{}:
      3n
    case Con{e, rest}:
      Nat.add(Nat.add(Ex.Exp.budget(e), 2n), Exps.budget(rest))

def le.add(+a: Nat, +b: Nat, +c: Nat, +d: Nat, hab: L.Le(a, b), hcd: L.Le(c, d)) -> L.Le(Nat.add(a, c), Nat.add(b, d)):
  Li.le([a, b, c, d], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.v{2n}, Li.E.v{3n}}],
    Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.a{Li.E.v{1n}, Li.E.v{3n}}, (hab, (hcd, Unit{})), {==})

# Section 2: Operands (RefVal, RefHolds) and Generic Bl.Block Decoding
# --------------------------------------------------------------------

# Raw machine value held by a non-any operand Ref (independent of pc/kc)
def RefVal(r: Cd.Ref, +n: Re.Nums, +lo: U32, +hi: U32, +m: Mm.Buffers, +fp: Nat) -> Data:
  match r:
    case Cd.Ref.local{j}:
      K.P2({N.fits(31n, Nat.add(j, fp)) == True{} : Bool},
        K.P2(Li.Le(6n, Nat.add(j, fp)), W.Holds(m, 0, St.At(Nat.add(j, fp)), lo, hi)))
    case Cd.Ref.const{wl, wh}:
      K.P2({lo == Re.Number(n, wl) : U32}, {hi == Re.Number(n, wh) : U32})
    case Cd.Ref.cell{j, k}:
      Sigma<&2, &2, U32, p =>
        K.P2({N.fits(31n, Nat.add(j, fp)) == True{} : Bool},
          K.P2(Li.Le(6n, Nat.add(j, fp)),
            K.P2({N.fits(20n, k) == True{} : Bool},
              K.P2(F.At(m, 0, St.At(Nat.add(j, fp)), p),
                W.Holds(m, 1, U32.add(O.Right(p, 2n), O.Left(U32.from_nat(k), 1n)), lo, hi)))))>
    case Cd.Ref.reg{i}:
      K.P2({N.fits(31n, U32.to_nat(i)) == True{} : Bool},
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
    case Cd.Ref.cell{j, k} h0:
      Empty.absurd({De.Mode.e(Cd.Ref.mode(Cd.Ref.cell{j, k}, at)) == 0 : U32}, h0)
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
         St.holds.low(ws, m, m2, 1, U32.add(O.Right(p, 2n), O.Left(U32.from_nat(k), 1n)), lo, hi, l, {==}, {==}, hh))))))
    case Cd.Ref.reg{+i} Tuple{+hf, Tuple{+h6, hh}}:
      (hf, (h6, St.holds.low(ws, m, m2, 0, St.At(U32.to_nat(i)), lo, hi, l, St.at.far.lo(U32.to_nat(i), hf, h6), St.at.far.hi(U32.to_nat(i), hf, h6), hh)))
    case Cd.Ref.any{} h0:
      Empty.absurd(Empty, h0)

# Extract the constant-pool slice for y from Bl.Block's combined constant pool hk
def hk.for.y(x: Cd.Ref, +y: Cd.Ref, +at: U32, n: Re.Nums, +m: Mm.Buffers, +kc: U32,
  hk: De.Code(De.Link.words(Cd.Mode.words(Cd.Ref.mode(x, at), Cd.Mode.words(Cd.Ref.mode(y, U32.add(at, Cd.Mode.size(Cd.Ref.mode(x, at)))), Nil{})), n, Nil{}), m, kc)) ->
  De.Code(De.Link.words(Cd.Mode.words(Cd.Ref.mode(y, U32.add(at, Cd.Mode.size(Cd.Ref.mode(x, at)))), Nil{}), n, Nil{}), m, U32.add(kc, Cd.Mode.size(Cd.Ref.mode(x, at)))):
  match x n hk:
    case Cd.Ref.local{_} Re.Nums{_, _} h0:
      %Equal.sym(U32, U32.add(kc, 0), kc, Bl.u32.add.zero(kc)) : De.Code(De.Link.words(Cd.Mode.words(Cd.Ref.mode(y, U32.add(at, 0)), Nil{}), n, Nil{}), m, _)
      h0
    case Cd.Ref.const{_, _} Re.Nums{_, _} Tuple{_, Tuple{_, h2}}:
      %De.add.two(kc) : De.Code(De.Link.words(Cd.Mode.words(Cd.Ref.mode(y, U32.add(at, 2)), Nil{}), n, Nil{}), m, _)
      h2
    case Cd.Ref.cell{_, _} Re.Nums{_, _} h0:
      %Equal.sym(U32, U32.add(kc, 0), kc, Bl.u32.add.zero(kc)) : De.Code(De.Link.words(Cd.Mode.words(Cd.Ref.mode(y, U32.add(at, 0)), Nil{}), n, Nil{}), m, _)
      h0
    case Cd.Ref.reg{_} Re.Nums{_, _} h0:
      %Equal.sym(U32, U32.add(kc, 0), kc, Bl.u32.add.zero(kc)) : De.Code(De.Link.words(Cd.Mode.words(Cd.Ref.mode(y, U32.add(at, 0)), Nil{}), n, Nil{}), m, _)
      h0
    case Cd.Ref.any{} Re.Nums{_, _} h0:
      %Equal.sym(U32, U32.add(kc, 0), kc, Bl.u32.add.zero(kc)) : De.Code(De.Link.words(Cd.Mode.words(Cd.Ref.mode(y, U32.add(at, 0)), Nil{}), n, Nil{}), m, _)
      h0

# Decode Ref.any{} from the 4-word instruction slice hc
def any.arg.of(mx: Cd.Mode, my: Cd.Mode, +o: U32, +e0: U32, +d: Cd.Word32, n: Re.Nums, +m: Mm.Buffers, +ee: U32, +pc: U32, +fp: U32,
  hc: De.Code(De.Link.words(Cd.Modes.instr(mx, my, o, e0, d, Nil{}), n, Nil{}), m, pc)) ->
  Sigma<&2, &2, U32, l => Sigma<&2, &2, U32, h => O.Arg(O.Mode.const{}, 0, ee, pc, fp, m, l, h)>>:
  match mx my n hc:
    case Cd.Mode{+mv, +av, +iv, _} Cd.Mode{+lv, +bv, +jv, _} Re.Nums{+ps, +ls} Tuple{h0, Tuple{h1, _}}:
      +w0 = De.Pack(o, mv, lv, U32.or(e0, U32.or(iv, jv)))
      (w0, (av,
        ((%Equal.sym(U32, U32.add(pc, 0), pc, Bl.u32.add.zero(pc)) : F.At(m, 3, _, w0); h0),
         (%Equal.sym(U32, U32.add(U32.add(pc, 0), 1), U32.add(pc, 1), Equal.cong(U32, U32, z => U32.add(z, 1), U32.add(pc, 0), pc, Bl.u32.add.zero(pc))) : F.At(m, 3, _, av); h1))))

def ref.const.arg.of(+wl: Cd.Word32, +wh: Cd.Word32, +at: U32, +ee: U32, +pc: U32, +fp: Nat, +kc: U32, +tl: List<&2, Cd.Word32>,
  +n: Re.Nums, +m: Mm.Buffers, +lo: U32, +hi: U32,
  +eq: {U32.add(pc, at) == kc : U32}, +el: {lo == Re.Number(n, wl) : U32}, +eh: {hi == Re.Number(n, wh) : U32},
  hsplit: K.P2(De.Code(De.Link.words([wl, wh], n, Nil{}), m, kc), De.Code(De.Link.words(tl, n, Nil{}), m, U32.add(kc, U32.from_nat(List.length(&2, U32, De.Link.words([wl, wh], n, Nil{}))))))) ->
  Sigma<&2, &2, O.Mode, p => K.P2({De.Mode.m(Cd.Ref.mode(Cd.Ref.const{wl, wh}, at)) == O.Mode.number(p) : U32}, O.Arg(p, De.Mode.a(Cd.Ref.mode(Cd.Ref.const{wl, wh}, at)), ee, pc, U32.from_nat(fp), m, lo, hi))>:
  (hk2, _) = hsplit
  (O.Mode.const{}, ({==},
    (%Equal.sym(U32, lo, Re.Number(n, wl), el) : O.Arg(O.Mode.const{}, at, ee, pc, U32.from_nat(fp), m, _, hi);
     %Equal.sym(U32, hi, Re.Number(n, wh), eh) : O.Arg(O.Mode.const{}, at, ee, pc, U32.from_nat(fp), m, Re.Number(n, wl), _);
     Bl.const.arg(wl, wh, Nil{}, n, m, at, ee, pc, U32.from_nat(fp), kc, eq, hk2))))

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
      +hk1 = {(%Bl.link.words.app([wl, wh], n, De.Link.words(tl, n, Nil{})) : De.Code(_, m, kc);
        %Bl.link.append([wl, wh], tl, n, Nil{}) : De.Code(_, m, kc); hk0) : De.Code(List.append(&2, U32, De.Link.words([wl, wh], n, Nil{}), De.Link.words(tl, n, Nil{})), m, kc)}
      ref.const.arg.of(wl, wh, at, ee, pc, fp, kc, tl, n, m, lo, hi, eq, el, eh,
        Bl.code.split(De.Link.words([wl, wh], n, Nil{}), De.Link.words(tl, n, Nil{}), m, kc, hk1))
    case Cd.Ref.cell{+j, +k} ec Tuple{+p, Tuple{_, Tuple{_, Tuple{_, Tuple{hp, hh}}}}} _:
      +ee_k : {ee == U32.from_nat(k) : U32} = ec(j)(k)({==})
      +hp2 : F.At(m, 0, O.Left(U32.add(U32.from_nat(fp), U32.from_nat(j)), 1n), p) =
        (%St.at.place(fp, j) : F.At(m, 0, _, p); %K.add.comm(j, fp) : F.At(m, 0, St.At(_), p); hp)
      (O.Mode.cell{p}, ({==}, (hp2, (%Equal.sym(U32, ee, U32.from_nat(k), ee_k) : O.Two(m, 1, U32.add(O.Right(p, 2n), O.Left(_, 1n)), lo, hi); hh))))
    case Cd.Ref.reg{+i} _ Tuple{_, Tuple{_, hh}} _:
      +ei : {U32.add(i, 0) == U32.from_nat(U32.to_nat(i)) : U32} =
        Equal.trans(U32, U32.add(i, 0), i, U32.from_nat(U32.to_nat(i)), Bl.u32.add.zero(i), Equal.sym(U32, U32.from_nat(U32.to_nat(i)), i, U321.back(i)))
      (O.Mode.reg{}, ({==}, (%Equal.sym(U32, U32.add(i, 0), U32.from_nat(U32.to_nat(i)), ei) : O.Two(m, 0, O.Left(_, 1n), lo, hi); hh)))
    case Cd.Ref.any{} _ h0 _:
      Empty.absurd(Sigma<&2, &2, O.Mode, p => K.P2({De.Mode.m(Cd.Ref.mode(Cd.Ref.any{}, at)) == O.Mode.number(p) : U32}, O.Arg(p, De.Mode.a(Cd.Ref.mode(Cd.Ref.any{}, at)), ee, pc, U32.from_nat(fp), m, lo, hi))>, h0)

def ee.eq.noncell(+e0: U32, +x: Cd.Ref, +y: Cd.Ref, +at: U32, +a2: U32, hx: NonCell(x), hy: NonCell(y)) ->
  {U32.or(e0, U32.or(De.Mode.e(Cd.Ref.mode(x, at)), De.Mode.e(Cd.Ref.mode(y, a2)))) == e0 : U32}:
  +ex = mode.e.noncell(x, at, hx)
  +ey = mode.e.noncell(y, a2, hy)
  %Equal.sym(U32, De.Mode.e(Cd.Ref.mode(x, at)), 0, ex) : {U32.or(e0, U32.or(_, De.Mode.e(Cd.Ref.mode(y, a2)))) == e0 : U32}
  %Equal.sym(U32, De.Mode.e(Cd.Ref.mode(y, a2)), 0, ey) : {U32.or(e0, U32.or(0, _)) == e0 : U32}
  u32.or.zero(e0)

def cell.fits20(r: Cd.Ref, +at: U32, +n: Re.Nums, +lo: U32, +hi: U32, +m: Mm.Buffers, +fp: Nat, hv: RefVal(r, n, lo, hi, m, fp)) ->
  {N.fits(20n, U32.to_nat(De.Mode.e(Cd.Ref.mode(r, at)))) == True{} : Bool}:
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
      Empty.absurd({N.fits(20n, U32.to_nat(De.Mode.e(Cd.Ref.mode(Cd.Ref.any{}, at)))) == True{} : Bool}, h0)

def noncell.absurd(-G: Type, +r: Cd.Ref, +j: Nat, +k: Nat, h: NonCell(r), e: {r == Cd.Ref.cell{j, k} : Cd.Ref}) -> G:
  Empty.absurd(G, (%e : NonCell(_); h))

# Universal Bl.Block -> S.Ins decoders:
# 1) both operands are Ref.any{}
def block.ins.none.of(+o: Ma.Op, +e0: U32, +d: Cd.Word32, +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: Nat,
  +ee_eq: {U32.or(e0, U32.or(De.Mode.e(Cd.Ref.mode(Cd.Ref.any{}, U32.sub(kc, pc))), De.Mode.e(Cd.Ref.mode(Cd.Ref.any{}, U32.add(U32.sub(kc, pc), 0))))) == e0 : U32},
  +he: {N.fits(20n, U32.to_nat(U32.or(e0, U32.or(De.Mode.e(Cd.Ref.mode(Cd.Ref.any{}, U32.sub(kc, pc))), De.Mode.e(Cd.Ref.mode(Cd.Ref.any{}, U32.add(U32.sub(kc, pc), 0))))))) == True{} : Bool},
  hc: De.Code(De.Link.words(Cd.Modes.instr(Cd.Ref.mode(Cd.Ref.any{}, U32.sub(kc, pc)), Cd.Ref.mode(Cd.Ref.any{}, U32.add(U32.sub(kc, pc), 0)), Ma.Op.number(o), e0, d, Nil{}), n, Nil{}), m, pc),
  ha: Sigma<&2, &2, U32, l => Sigma<&2, &2, U32, h => O.Arg(O.Mode.const{}, 0, U32.or(e0, U32.or(De.Mode.e(Cd.Ref.mode(Cd.Ref.any{}, U32.sub(kc, pc))), De.Mode.e(Cd.Ref.mode(Cd.Ref.any{}, U32.add(U32.sub(kc, pc), 0))))), pc, U32.from_nat(fp), m, l, h)>>) ->
  Sigma<&2, &2, U32, xl => Sigma<&2, &2, U32, xh => Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh =>
    S.Ins(m, pc, U32.from_nat(fp), Ma.Op.number(o), e0, Re.Number(n, d), xl, xh, yl, yh)>>>>:
  (+xl, (+xh, +hx)) = ha
  +at = U32.sub(kc, pc)
  +mx = Cd.Ref.mode(Cd.Ref.any{}, at)
  +my = Cd.Ref.mode(Cd.Ref.any{}, U32.add(at, 0))
  (xl, (xh, (xl, (xh,
    (%ee_eq : S.Ins(m, pc, U32.from_nat(fp), Ma.Op.number(o), _, Re.Number(n, d), xl, xh, xl, xh);
     De.instr(m, pc, U32.from_nat(fp), o, mx, my, e0, d, Nil{}, n, O.Mode.const{}, O.Mode.const{}, xl, xh, xl, xh, {==}, {==}, he, hc, hx, hx))))))

def block.ins.none(+o: Ma.Op, +e0: U32, +d: Cd.Word32, +rest: List<&2, Cd.Instr>,
  +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: Nat,
  +he0: {N.fits(20n, U32.to_nat(e0)) == True{} : Bool},
  hb: Bl.Block(Con{Cd.Instr{o, Cd.Ref.any{}, Cd.Ref.any{}, e0, d}, rest}, n, m, pc, kc)) ->
  Sigma<&2, &2, U32, xl => Sigma<&2, &2, U32, xh => Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh =>
    S.Ins(m, pc, U32.from_nat(fp), Ma.Op.number(o), e0, Re.Number(n, d), xl, xh, yl, yh)>>>>:
  (+hc, _) = hb
  +at = U32.sub(kc, pc)
  +mx = Cd.Ref.mode(Cd.Ref.any{}, at)
  +my = Cd.Ref.mode(Cd.Ref.any{}, U32.add(at, 0))
  +ee_eq = ee.eq.noncell(e0, Cd.Ref.any{}, Cd.Ref.any{}, at, U32.add(at, 0), Unit{}, Unit{})
  +he : {N.fits(20n, U32.to_nat(U32.or(e0, U32.or(De.Mode.e(mx), De.Mode.e(my))))) == True{} : Bool} =
    (%Equal.sym(U32, U32.or(e0, U32.or(De.Mode.e(mx), De.Mode.e(my))), e0, ee_eq) : {N.fits(20n, U32.to_nat(_)) == True{} : Bool}; he0)
  block.ins.none.of(o, e0, d, n, m, pc, kc, fp, ee_eq, he, hc,
    any.arg.of(mx, my, Ma.Op.number(o), e0, d, n, m, U32.or(e0, U32.or(De.Mode.e(mx), De.Mode.e(my))), pc, U32.from_nat(fp), hc))

# 2) x is a value operand (may be Ref.cell when e0 == 0), y is Ref.any{}
def block.ins.x.of(+o: Ma.Op, +x: Cd.Ref, +e0: U32, +d: Cd.Word32, +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: Nat, +xl: U32, +xh: U32,
  +ee_eq: {U32.or(e0, U32.or(De.Mode.e(Cd.Ref.mode(x, U32.sub(kc, pc))), 0)) == U32.or(e0, De.Mode.e(Cd.Ref.mode(x, U32.sub(kc, pc)))) : U32},
  +he: {N.fits(20n, U32.to_nat(U32.or(e0, U32.or(De.Mode.e(Cd.Ref.mode(x, U32.sub(kc, pc))), 0)))) == True{} : Bool},
  hc: De.Code(De.Link.words(Cd.Modes.instr(Cd.Ref.mode(x, U32.sub(kc, pc)), Cd.Ref.mode(Cd.Ref.any{}, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(x, U32.sub(kc, pc))))), Ma.Op.number(o), e0, d, Nil{}), n, Nil{}), m, pc),
  hpx: Sigma<&2, &2, O.Mode, p => K.P2({De.Mode.m(Cd.Ref.mode(x, U32.sub(kc, pc))) == O.Mode.number(p) : U32}, O.Arg(p, De.Mode.a(Cd.Ref.mode(x, U32.sub(kc, pc))), U32.or(e0, U32.or(De.Mode.e(Cd.Ref.mode(x, U32.sub(kc, pc))), 0)), pc, U32.from_nat(fp), m, xl, xh))>,
  hay: Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh => O.Arg(O.Mode.const{}, 0, U32.or(e0, U32.or(De.Mode.e(Cd.Ref.mode(x, U32.sub(kc, pc))), 0)), pc, U32.from_nat(fp), m, yl, yh)>>) ->
  Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh =>
    S.Ins(m, pc, U32.from_nat(fp), Ma.Op.number(o), U32.or(e0, De.Mode.e(Cd.Ref.mode(x, U32.sub(kc, pc)))), Re.Number(n, d), xl, xh, yl, yh)>>:
  (+p, (+hm, hx)) = hpx
  (+yl, (+yh, hy)) = hay
  +at = U32.sub(kc, pc)
  +mx = Cd.Ref.mode(x, at)
  +my = Cd.Ref.mode(Cd.Ref.any{}, U32.add(at, Cd.Mode.size(mx)))
  (yl, (yh,
    (%ee_eq : S.Ins(m, pc, U32.from_nat(fp), Ma.Op.number(o), _, Re.Number(n, d), xl, xh, yl, yh);
     De.instr(m, pc, U32.from_nat(fp), o, mx, my, e0, d, Nil{}, n, p, O.Mode.const{}, xl, xh, yl, yh, hm, {==}, he, hc, hx, hy))))

def block.ins.x(+o: Ma.Op, +x: Cd.Ref, +e0: U32, +d: Cd.Word32, +rest: List<&2, Cd.Instr>,
  +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: Nat, +xl: U32, +xh: U32,
  +he0: {N.fits(20n, U32.to_nat(U32.or(e0, De.Mode.e(Cd.Ref.mode(x, U32.sub(kc, pc)))))) == True{} : Bool},
  ecell: @+j: Nat -> @+k: Nat -> {x == Cd.Ref.cell{j, k} : Cd.Ref} -> {U32.or(e0, De.Mode.e(Cd.Ref.mode(x, U32.sub(kc, pc)))) == U32.from_nat(k) : U32},
  hx_val: RefVal(x, n, xl, xh, m, fp),
  hb: Bl.Block(Con{Cd.Instr{o, x, Cd.Ref.any{}, e0, d}, rest}, n, m, pc, kc)) ->
  Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh =>
    S.Ins(m, pc, U32.from_nat(fp), Ma.Op.number(o), U32.or(e0, De.Mode.e(Cd.Ref.mode(x, U32.sub(kc, pc)))), Re.Number(n, d), xl, xh, yl, yh)>>:
  (+hc, (hk, _)) = hb
  +at = U32.sub(kc, pc)
  +mx = Cd.Ref.mode(x, at)
  +my = Cd.Ref.mode(Cd.Ref.any{}, U32.add(at, Cd.Mode.size(mx)))
  +ee_eq : {U32.or(e0, U32.or(De.Mode.e(mx), 0)) == U32.or(e0, De.Mode.e(mx)) : U32} =
    Equal.cong(U32, U32, z => U32.or(e0, z), U32.or(De.Mode.e(mx), 0), De.Mode.e(mx), u32.or.zero(De.Mode.e(mx)))
  +he : {N.fits(20n, U32.to_nat(U32.or(e0, U32.or(De.Mode.e(mx), 0)))) == True{} : Bool} =
    (%Equal.sym(U32, U32.or(e0, U32.or(De.Mode.e(mx), 0)), U32.or(e0, De.Mode.e(mx)), ee_eq) : {N.fits(20n, U32.to_nat(_)) == True{} : Bool}; he0)
  block.ins.x.of(o, x, e0, d, n, m, pc, kc, fp, xl, xh, ee_eq, he, hc,
    ref.val.arg(x, at, U32.or(e0, U32.or(De.Mode.e(mx), 0)), pc, fp, kc, Nil{}, n, m, xl, xh, Bl.u32.sub.cancel(pc, kc),
      +j => +k => eq => Equal.trans(U32, U32.or(e0, U32.or(De.Mode.e(mx), 0)), U32.or(e0, De.Mode.e(mx)), U32.from_nat(k), ee_eq, ecell(j)(k)(eq)), hx_val, hk),
    any.arg.of(mx, my, Ma.Op.number(o), e0, d, n, m, U32.or(e0, U32.or(De.Mode.e(mx), 0)), pc, U32.from_nat(fp), hc))

# 3) x is Ref.any{}, y is a NonCell value operand (used by Ma.Op.call)
def block.ins.y.of(+o: Ma.Op, +y: Cd.Ref, +e0: U32, +d: Cd.Word32, +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: Nat, +yl: U32, +yh: U32,
  +ee_eq: {U32.or(e0, U32.or(0, De.Mode.e(Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), 0))))) == e0 : U32},
  +he: {N.fits(20n, U32.to_nat(U32.or(e0, U32.or(0, De.Mode.e(Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), 0))))))) == True{} : Bool},
  hc: De.Code(De.Link.words(Cd.Modes.instr(Cd.Ref.mode(Cd.Ref.any{}, U32.sub(kc, pc)), Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), 0)), Ma.Op.number(o), e0, d, Nil{}), n, Nil{}), m, pc),
  hax: Sigma<&2, &2, U32, xl => Sigma<&2, &2, U32, xh => O.Arg(O.Mode.const{}, 0, U32.or(e0, U32.or(0, De.Mode.e(Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), 0))))), pc, U32.from_nat(fp), m, xl, xh)>>,
  hqy: Sigma<&2, &2, O.Mode, q => K.P2({De.Mode.m(Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), 0))) == O.Mode.number(q) : U32}, O.Arg(q, De.Mode.a(Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), 0))), U32.or(e0, U32.or(0, De.Mode.e(Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), 0))))), pc, U32.from_nat(fp), m, yl, yh))>) ->
  Sigma<&2, &2, U32, xl => Sigma<&2, &2, U32, xh =>
    S.Ins(m, pc, U32.from_nat(fp), Ma.Op.number(o), e0, Re.Number(n, d), xl, xh, yl, yh)>>:
  (+xl, (+xh, +hx)) = hax
  (+q, (+hl, hy)) = hqy
  +at = U32.sub(kc, pc)
  +mx = Cd.Ref.mode(Cd.Ref.any{}, at)
  +my = Cd.Ref.mode(y, U32.add(at, 0))
  (xl, (xh,
    (%ee_eq : S.Ins(m, pc, U32.from_nat(fp), Ma.Op.number(o), _, Re.Number(n, d), xl, xh, yl, yh);
     De.instr(m, pc, U32.from_nat(fp), o, mx, my, e0, d, Nil{}, n, O.Mode.const{}, q, xl, xh, yl, yh, {==}, hl, he, hc, hx, hy))))

def block.ins.y(+o: Ma.Op, +y: Cd.Ref, +e0: U32, +d: Cd.Word32, +rest: List<&2, Cd.Instr>,
  +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: Nat, +yl: U32, +yh: U32,
  +hy_nc: NonCell(y),
  +he0: {N.fits(20n, U32.to_nat(e0)) == True{} : Bool},
  hy_val: RefVal(y, n, yl, yh, m, fp),
  hb: Bl.Block(Con{Cd.Instr{o, Cd.Ref.any{}, y, e0, d}, rest}, n, m, pc, kc)) ->
  Sigma<&2, &2, U32, xl => Sigma<&2, &2, U32, xh =>
    S.Ins(m, pc, U32.from_nat(fp), Ma.Op.number(o), e0, Re.Number(n, d), xl, xh, yl, yh)>>:
  (+hc, (hk, _)) = hb
  +at = U32.sub(kc, pc)
  +mx = Cd.Ref.mode(Cd.Ref.any{}, at)
  +a2 = U32.add(at, 0)
  +my = Cd.Ref.mode(y, a2)
  +ee_eq = ee.eq.noncell(e0, Cd.Ref.any{}, y, at, a2, Unit{}, hy_nc)
  +he : {N.fits(20n, U32.to_nat(U32.or(e0, U32.or(0, De.Mode.e(my))))) == True{} : Bool} =
    (%Equal.sym(U32, U32.or(e0, U32.or(0, De.Mode.e(my))), e0, ee_eq) : {N.fits(20n, U32.to_nat(_)) == True{} : Bool}; he0)
  +hk_y = hk.for.y(Cd.Ref.any{}, y, at, n, m, kc, hk)
  block.ins.y.of(o, y, e0, d, n, m, pc, kc, fp, yl, yh, ee_eq, he, hc,
    any.arg.of(mx, my, Ma.Op.number(o), e0, d, n, m, U32.or(e0, U32.or(0, De.Mode.e(my))), pc, U32.from_nat(fp), hc),
    ref.val.arg(y, a2, U32.or(e0, U32.or(0, De.Mode.e(my))), pc, fp, U32.add(kc, 0), Nil{}, n, m, yl, yh,
      Bl.u32.sub.cancel.off(pc, kc, 0),
      +j => +k => eq => noncell.absurd({U32.or(e0, U32.or(0, De.Mode.e(my))) == U32.from_nat(k) : U32}, y, j, k, hy_nc, eq), hy_val, hk_y))

# 4) both x and y are NonCell value operands (arbitrary e0 fitting in 20 bits)
def block.ins.xy.nc.of(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +e0: U32, +d: Cd.Word32, +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: Nat, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +ee_eq: {U32.or(e0, U32.or(De.Mode.e(Cd.Ref.mode(x, U32.sub(kc, pc))), De.Mode.e(Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(x, U32.sub(kc, pc)))))))) == e0 : U32},
  +he: {N.fits(20n, U32.to_nat(U32.or(e0, U32.or(De.Mode.e(Cd.Ref.mode(x, U32.sub(kc, pc))), De.Mode.e(Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(x, U32.sub(kc, pc)))))))))) == True{} : Bool},
  hc: De.Code(De.Link.words(Cd.Modes.instr(Cd.Ref.mode(x, U32.sub(kc, pc)), Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(x, U32.sub(kc, pc))))), Ma.Op.number(o), e0, d, Nil{}), n, Nil{}), m, pc),
  hpx: Sigma<&2, &2, O.Mode, p => K.P2({De.Mode.m(Cd.Ref.mode(x, U32.sub(kc, pc))) == O.Mode.number(p) : U32}, O.Arg(p, De.Mode.a(Cd.Ref.mode(x, U32.sub(kc, pc))), U32.or(e0, U32.or(De.Mode.e(Cd.Ref.mode(x, U32.sub(kc, pc))), De.Mode.e(Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(x, U32.sub(kc, pc)))))))), pc, U32.from_nat(fp), m, xl, xh))>,
  hqy: Sigma<&2, &2, O.Mode, q => K.P2({De.Mode.m(Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(x, U32.sub(kc, pc)))))) == O.Mode.number(q) : U32}, O.Arg(q, De.Mode.a(Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(x, U32.sub(kc, pc)))))), U32.or(e0, U32.or(De.Mode.e(Cd.Ref.mode(x, U32.sub(kc, pc))), De.Mode.e(Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(x, U32.sub(kc, pc)))))))), pc, U32.from_nat(fp), m, yl, yh))>) ->
  S.Ins(m, pc, U32.from_nat(fp), Ma.Op.number(o), e0, Re.Number(n, d), xl, xh, yl, yh):
  (+p, (+hm, hx)) = hpx
  (+q, (+hl, hy)) = hqy
  +at = U32.sub(kc, pc)
  +mx = Cd.Ref.mode(x, at)
  +my = Cd.Ref.mode(y, U32.add(at, Cd.Mode.size(mx)))
  %ee_eq : S.Ins(m, pc, U32.from_nat(fp), Ma.Op.number(o), _, Re.Number(n, d), xl, xh, yl, yh)
  De.instr(m, pc, U32.from_nat(fp), o, mx, my, e0, d, Nil{}, n, p, q, xl, xh, yl, yh, hm, hl, he, hc, hx, hy)

def block.ins.xy.nc(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +e0: U32, +d: Cd.Word32, +rest: List<&2, Cd.Instr>,
  +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: Nat, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +hx_nc: NonCell(x), +hy_nc: NonCell(y),
  +he0: {N.fits(20n, U32.to_nat(e0)) == True{} : Bool},
  hx_val: RefVal(x, n, xl, xh, m, fp), hy_val: RefVal(y, n, yl, yh, m, fp),
  hb: Bl.Block(Con{Cd.Instr{o, x, y, e0, d}, rest}, n, m, pc, kc)) ->
  S.Ins(m, pc, U32.from_nat(fp), Ma.Op.number(o), e0, Re.Number(n, d), xl, xh, yl, yh):
  (hc, (+hk, _)) = hb
  +at = U32.sub(kc, pc)
  +mx = Cd.Ref.mode(x, at)
  +a2 = U32.add(at, Cd.Mode.size(mx))
  +my = Cd.Ref.mode(y, a2)
  +ee_eq = ee.eq.noncell(e0, x, y, at, a2, hx_nc, hy_nc)
  +he : {N.fits(20n, U32.to_nat(U32.or(e0, U32.or(De.Mode.e(mx), De.Mode.e(my))))) == True{} : Bool} =
    (%Equal.sym(U32, U32.or(e0, U32.or(De.Mode.e(mx), De.Mode.e(my))), e0, ee_eq) : {N.fits(20n, U32.to_nat(_)) == True{} : Bool}; he0)
  +hk_y = hk.for.y(x, y, at, n, m, kc, hk)
  block.ins.xy.nc.of(o, x, y, e0, d, n, m, pc, kc, fp, xl, xh, yl, yh, ee_eq, he, hc,
    ref.val.arg(x, at, U32.or(e0, U32.or(De.Mode.e(mx), De.Mode.e(my))), pc, fp, kc, Cd.Mode.words(my, Nil{}), n, m, xl, xh,
      Bl.u32.sub.cancel(pc, kc),
      +j => +k => eq => noncell.absurd({U32.or(e0, U32.or(De.Mode.e(mx), De.Mode.e(my))) == U32.from_nat(k) : U32}, x, j, k, hx_nc, eq), hx_val, hk),
    ref.val.arg(y, a2, U32.or(e0, U32.or(De.Mode.e(mx), De.Mode.e(my))), pc, fp, U32.add(kc, Cd.Mode.size(mx)), Nil{}, n, m, yl, yh,
      Bl.u32.sub.cancel.off(pc, kc, Cd.Mode.size(mx)),
      +j => +k => eq => noncell.absurd({U32.or(e0, U32.or(De.Mode.e(mx), De.Mode.e(my))) == U32.from_nat(k) : U32}, y, j, k, hy_nc, eq), hy_val, hk_y))

# 5) both x and y with e0 == 0 and at most one Ref.cell (used by arg_two / call_arg_two)
def block.ins.xy.e0.of(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Cd.Word32, +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: Nat, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +he: {N.fits(20n, U32.to_nat(U32.or(0, U32.or(De.Mode.e(Cd.Ref.mode(x, U32.sub(kc, pc))), De.Mode.e(Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(x, U32.sub(kc, pc)))))))))) == True{} : Bool},
  hc: De.Code(De.Link.words(Cd.Modes.instr(Cd.Ref.mode(x, U32.sub(kc, pc)), Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(x, U32.sub(kc, pc))))), Ma.Op.number(o), 0, d, Nil{}), n, Nil{}), m, pc),
  hpx: Sigma<&2, &2, O.Mode, p => K.P2({De.Mode.m(Cd.Ref.mode(x, U32.sub(kc, pc))) == O.Mode.number(p) : U32}, O.Arg(p, De.Mode.a(Cd.Ref.mode(x, U32.sub(kc, pc))), U32.or(0, U32.or(De.Mode.e(Cd.Ref.mode(x, U32.sub(kc, pc))), De.Mode.e(Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(x, U32.sub(kc, pc)))))))), pc, U32.from_nat(fp), m, xl, xh))>,
  hqy: Sigma<&2, &2, O.Mode, q => K.P2({De.Mode.m(Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(x, U32.sub(kc, pc)))))) == O.Mode.number(q) : U32}, O.Arg(q, De.Mode.a(Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(x, U32.sub(kc, pc)))))), U32.or(0, U32.or(De.Mode.e(Cd.Ref.mode(x, U32.sub(kc, pc))), De.Mode.e(Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(x, U32.sub(kc, pc)))))))), pc, U32.from_nat(fp), m, yl, yh))>) ->
  Sigma<&2, &2, U32, ee => S.Ins(m, pc, U32.from_nat(fp), Ma.Op.number(o), ee, Re.Number(n, d), xl, xh, yl, yh)>:
  (+p, (+hm, hx)) = hpx
  (+q, (+hl, hy)) = hqy
  +at = U32.sub(kc, pc)
  +mx = Cd.Ref.mode(x, at)
  +my = Cd.Ref.mode(y, U32.add(at, Cd.Mode.size(mx)))
  (U32.or(0, U32.or(De.Mode.e(mx), De.Mode.e(my))),
    De.instr(m, pc, U32.from_nat(fp), o, mx, my, 0, d, Nil{}, n, p, q, xl, xh, yl, yh, hm, hl, he, hc, hx, hy))

def block.ins.xy.e0.noncell(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Cd.Word32, +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: Nat, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +hx_nc: NonCell(x), hx_val: RefVal(x, n, xl, xh, m, fp), +hy_val: RefVal(y, n, yl, yh, m, fp),
  hc: De.Code(De.Link.words(Cd.Modes.instr(Cd.Ref.mode(x, U32.sub(kc, pc)), Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(x, U32.sub(kc, pc))))), Ma.Op.number(o), 0, d, Nil{}), n, Nil{}), m, pc),
  +hk: De.Code(De.Link.words(Cd.Mode.words(Cd.Ref.mode(x, U32.sub(kc, pc)), Cd.Mode.words(Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(x, U32.sub(kc, pc))))), Nil{})), n, Nil{}), m, kc)) ->
  Sigma<&2, &2, U32, ee => S.Ins(m, pc, U32.from_nat(fp), Ma.Op.number(o), ee, Re.Number(n, d), xl, xh, yl, yh)>:
  +at = U32.sub(kc, pc)
  +mx = Cd.Ref.mode(x, at)
  +a2 = U32.add(at, Cd.Mode.size(mx))
  +my = Cd.Ref.mode(y, a2)
  +ex = mode.e.noncell(x, at, hx_nc)
  +ee_eq : {U32.or(0, U32.or(De.Mode.e(mx), De.Mode.e(my))) == De.Mode.e(my) : U32} =
    (%Equal.sym(U32, De.Mode.e(mx), 0, ex) : {U32.or(0, U32.or(_, De.Mode.e(my))) == De.Mode.e(my) : U32};
     Equal.trans(U32, U32.or(0, U32.or(0, De.Mode.e(my))), U32.or(0, De.Mode.e(my)), De.Mode.e(my), u32.zero.or(U32.or(0, De.Mode.e(my))), u32.zero.or(De.Mode.e(my))))
  +he : {N.fits(20n, U32.to_nat(U32.or(0, U32.or(De.Mode.e(mx), De.Mode.e(my))))) == True{} : Bool} =
    (%Equal.sym(U32, U32.or(0, U32.or(De.Mode.e(mx), De.Mode.e(my))), De.Mode.e(my), ee_eq) : {N.fits(20n, U32.to_nat(_)) == True{} : Bool}; cell.fits20(y, a2, n, yl, yh, m, fp, hy_val))
  +hk_y = hk.for.y(x, y, at, n, m, kc, hk)
  block.ins.xy.e0.of(o, x, y, d, n, m, pc, kc, fp, xl, xh, yl, yh, he, hc,
    ref.val.arg(x, at, U32.or(0, U32.or(De.Mode.e(mx), De.Mode.e(my))), pc, fp, kc, Cd.Mode.words(my, Nil{}), n, m, xl, xh,
      Bl.u32.sub.cancel(pc, kc),
      +j2 => +k2 => eq => noncell.absurd({U32.or(0, U32.or(De.Mode.e(mx), De.Mode.e(my))) == U32.from_nat(k2) : U32}, x, j2, k2, hx_nc, eq), hx_val, hk),
    ref.val.arg(y, a2, U32.or(0, U32.or(De.Mode.e(mx), De.Mode.e(my))), pc, fp, U32.add(kc, Cd.Mode.size(mx)), Nil{}, n, m, yl, yh,
      Bl.u32.sub.cancel.off(pc, kc, Cd.Mode.size(mx)),
      +j2 => +k2 => eq => Equal.trans(U32, U32.or(0, U32.or(De.Mode.e(mx), De.Mode.e(my))), De.Mode.e(my), U32.from_nat(k2), ee_eq,
        Equal.cong(Cd.Ref, U32, r => De.Mode.e(Cd.Ref.mode(r, a2)), y, Cd.Ref.cell{j2, k2}, eq)), hy_val, hk_y))

def block.ins.xy.e0.go(+o: Ma.Op, x: Cd.Ref, +y: Cd.Ref, +d: Cd.Word32, +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: Nat, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  hy_if: {Cd.Ref.leaves(x) == False{} : Bool} -> NonCell(y),
  hx_val: RefVal(x, n, xl, xh, m, fp), hy_val: RefVal(y, n, yl, yh, m, fp),
  hc: De.Code(De.Link.words(Cd.Modes.instr(Cd.Ref.mode(x, U32.sub(kc, pc)), Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(x, U32.sub(kc, pc))))), Ma.Op.number(o), 0, d, Nil{}), n, Nil{}), m, pc),
  +hk: De.Code(De.Link.words(Cd.Mode.words(Cd.Ref.mode(x, U32.sub(kc, pc)), Cd.Mode.words(Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(x, U32.sub(kc, pc))))), Nil{})), n, Nil{}), m, kc)) ->
  Sigma<&2, &2, U32, ee => S.Ins(m, pc, U32.from_nat(fp), Ma.Op.number(o), ee, Re.Number(n, d), xl, xh, yl, yh)>:
  match x hy_if hx_val hc hk:
    case Cd.Ref.cell{+j, +k} hyn Tuple{+p0, Tuple{+hf0, Tuple{+h60, Tuple{+hk20, Tuple{hp0, hh0}}}}} hc0 +hk0:
      +at = U32.sub(kc, pc)
      +a2 = U32.add(at, 0)
      +my = Cd.Ref.mode(y, a2)
      +hy_nc = hyn({==})
      +ey = mode.e.noncell(y, a2, hy_nc)
      +ee_eq : {U32.or(0, U32.or(U32.from_nat(k), De.Mode.e(my))) == U32.from_nat(k) : U32} =
        (%Equal.sym(U32, De.Mode.e(my), 0, ey) : {U32.or(0, U32.or(U32.from_nat(k), _)) == U32.from_nat(k) : U32};
         Equal.trans(U32, U32.or(0, U32.or(U32.from_nat(k), 0)), U32.or(U32.from_nat(k), 0), U32.from_nat(k), u32.zero.or(U32.or(U32.from_nat(k), 0)), u32.or.zero(U32.from_nat(k))))
      +he : {N.fits(20n, U32.to_nat(U32.or(0, U32.or(U32.from_nat(k), De.Mode.e(my))))) == True{} : Bool} =
        (%Equal.sym(U32, U32.or(0, U32.or(U32.from_nat(k), De.Mode.e(my))), U32.from_nat(k), ee_eq) : {N.fits(20n, U32.to_nat(_)) == True{} : Bool}; fits20.from_nat(k, hk20))
      +hk_y = hk.for.y(Cd.Ref.cell{j, k}, y, at, n, m, kc, hk0)
      block.ins.xy.e0.of(o, Cd.Ref.cell{j, k}, y, d, n, m, pc, kc, fp, xl, xh, yl, yh, he, hc0,
        ref.val.arg(Cd.Ref.cell{j, k}, at, U32.or(0, U32.or(U32.from_nat(k), De.Mode.e(my))), pc, fp, kc, Cd.Mode.words(my, Nil{}), n, m, xl, xh,
          Bl.u32.sub.cancel(pc, kc),
          +j2 => +k2 => eq => Equal.trans(U32, U32.or(0, U32.or(U32.from_nat(k), De.Mode.e(my))), U32.from_nat(k), U32.from_nat(k2), ee_eq,
            Equal.cong(Cd.Ref, U32, r => De.Mode.e(Cd.Ref.mode(r, 0)), Cd.Ref.cell{j, k}, Cd.Ref.cell{j2, k2}, eq)),
          (p0, (hf0, (h60, (hk20, (hp0, hh0))))), hk0),
        ref.val.arg(y, a2, U32.or(0, U32.or(U32.from_nat(k), De.Mode.e(my))), pc, fp, U32.add(kc, 0), Nil{}, n, m, yl, yh,
          Bl.u32.sub.cancel.off(pc, kc, 0),
          +j2 => +k2 => eq => noncell.absurd({U32.or(0, U32.or(U32.from_nat(k), De.Mode.e(my))) == U32.from_nat(k2) : U32}, y, j2, k2, hy_nc, eq), hy_val, hk_y))
    case Cd.Ref.local{+j} _ hx_v hc0 hk0:
      block.ins.xy.e0.noncell(o, Cd.Ref.local{j}, y, d, n, m, pc, kc, fp, xl, xh, yl, yh, Unit{}, hx_v, hy_val, hc0, hk0)
    case Cd.Ref.const{+wl, +wh} _ hx_v hc0 hk0:
      block.ins.xy.e0.noncell(o, Cd.Ref.const{wl, wh}, y, d, n, m, pc, kc, fp, xl, xh, yl, yh, Unit{}, hx_v, hy_val, hc0, hk0)
    case Cd.Ref.reg{+ri} _ hx_v hc0 hk0:
      block.ins.xy.e0.noncell(o, Cd.Ref.reg{ri}, y, d, n, m, pc, kc, fp, xl, xh, yl, yh, Unit{}, hx_v, hy_val, hc0, hk0)
    case Cd.Ref.any{} _ h0 _ _:
      Empty.absurd(Sigma<&2, &2, U32, ee => S.Ins(m, pc, U32.from_nat(fp), Ma.Op.number(o), ee, Re.Number(n, d), xl, xh, yl, yh)>, h0)

def block.ins.xy.e0(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Cd.Word32, +rest: List<&2, Cd.Instr>,
  +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: Nat, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  hy_if: {Cd.Ref.leaves(x) == False{} : Bool} -> NonCell(y),
  hx_val: RefVal(x, n, xl, xh, m, fp), hy_val: RefVal(y, n, yl, yh, m, fp),
  hb: Bl.Block(Con{Cd.Instr{o, x, y, 0, d}, rest}, n, m, pc, kc)) ->
  Sigma<&2, &2, U32, ee => S.Ins(m, pc, U32.from_nat(fp), Ma.Op.number(o), ee, Re.Number(n, d), xl, xh, yl, yh)>:
  (hc, (hk, _)) = hb
  block.ins.xy.e0.go(o, x, y, d, n, m, pc, kc, fp, xl, xh, yl, yh, hy_if, hx_val, hy_val, hc, hk)

# Helper: extract the 4th word (d) of an instruction directly from Bl.Block
def block.d.at.of(mx: Cd.Mode, my: Cd.Mode, +o: Ma.Op, +e0: U32, +d: Cd.Word32, n: Re.Nums, +m: Mm.Buffers, +pc: U32,
  hc: De.Code(De.Link.words(Cd.Modes.instr(mx, my, Ma.Op.number(o), e0, d, Nil{}), n, Nil{}), m, pc)) ->
  F.At(m, 3, U32.add(pc, 3), Re.Number(n, d)):
  match mx my n hc:
    case Cd.Mode{_, _, _, _} Cd.Mode{_, _, _, _} Re.Nums{_, _} Tuple{_, Tuple{_, Tuple{_, Tuple{h3, _}}}}:
      %De.add.three(pc) : F.At(m, 3, _, Re.Number(n, d))
      h3

def block.d.at(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +e0: U32, +d: Cd.Word32, +rest: List<&2, Cd.Instr>,
  +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32,
  hb: Bl.Block(Con{Cd.Instr{o, x, y, e0, d}, rest}, n, m, pc, kc)) ->
  F.At(m, 3, U32.add(pc, 3), Re.Number(n, d)):
  (hc, _) = hb
  +at = U32.sub(kc, pc)
  +mx = Cd.Ref.mode(x, at)
  +my = Cd.Ref.mode(y, U32.add(at, Cd.Mode.size(mx)))
  block.d.at.of(mx, my, o, e0, d, n, m, pc, hc)

# Helper: skipping k instructions in a Bl.Block advances pc by 4*k
def block.drop.step(+k: Nat, +xs: List<&2, Cd.Instr>, +n: Re.Nums, +m: Mm.Buffers, +pc: U32,
  h: Sigma<&2, &2, U32, kc2 => Bl.Block(xs, n, m, U32.add(U32.add(pc, 4), U32.shln(U32.from_nat(k), 2n)), kc2)>) ->
  Sigma<&2, &2, U32, kc2 => Bl.Block(xs, n, m, U32.add(pc, U32.shln(U32.from_nat(1n+k), 2n)), kc2)>:
  (+kc2, hb) = h
  +ef = Ly.four.succ(k)
  +epc : {U32.add(U32.add(pc, 4), U32.shln(U32.from_nat(k), 2n)) == U32.add(pc, U32.shln(U32.from_nat(1n+k), 2n)) : U32} =
    (%Equal.sym(U32, U32.shln(U32.from_nat(1n+k), 2n), U32.add(4, U32.shln(U32.from_nat(k), 2n)), ef) :
      {U32.add(U32.add(pc, 4), U32.shln(U32.from_nat(k), 2n)) == U32.add(pc, _) : U32};
     Gr.eq([], [pc, U32.shln(U32.from_nat(k), 2n)], Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.k{4}}, Gr.G.v{1n}}, Gr.G.a{Gr.G.v{0n}, Gr.G.a{Gr.G.k{4}, Gr.G.v{1n}}}, {==}))
  (kc2, (%epc : Bl.Block(xs, n, m, _, kc2); hb))

def block.drop(xs: List<&2, Cd.Instr>, k: Nat, +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32,
  h: Bl.Block(xs, n, m, pc, kc)) ->
  Sigma<&2, &2, U32, kc2 => Bl.Block(List.drop(&2, Cd.Instr, xs, k), n, m, U32.add(pc, U32.shln(U32.from_nat(k), 2n)), kc2)>:
  match xs k h:
    case _ 0n h0:
      (kc, (%Equal.sym(U32, U32.add(pc, 0), pc, Bl.u32.add.zero(pc)) : Bl.Block(xs, n, m, _, kc); h0))
    case Nil{} 1n+_ _:
      (kc, Unit{})
    case Con{Cd.Instr{_, +x, +y, _, _}, +rest} 1n++p Tuple{_, Tuple{_, hr}}:
      +at = U32.sub(kc, pc)
      +mx = Cd.Ref.mode(x, at)
      +my = Cd.Ref.mode(y, U32.add(at, Cd.Mode.size(mx)))
      block.drop.step(p, List.drop(&2, Cd.Instr, rest, p), n, m, pc, block.drop(rest, p, n, m, U32.add(pc, 4), U32.add(kc, Bl.Mode.consts(mx, my)), hr))

# Shared helper: stopping with control[0] == 6 reaches Outcome.no_result in <= 3 steps
def stop6.served(+c: Md.Cfg, +k1: Nat, +m2: Mm.Buffers, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32,
  +r: Md.Rest, +most: U32, +a: U32, +n: U32,
  hk1: L.Le(k1, 1n), hs: Ac.Served(Md.Step(Md.Steps(k1, c, most), most), m2, pc2, fp2, alt2, sp2, acc2, r, most, 6, a, n)) ->
  Sigma<&2, &2, Nat, k => K.P2(L.Le(k, 3n), {Md.Steps(k, c, most) == Md.Cfg.end{Oc.Outcome.no_result{}} : Md.Cfg})>:
  (_, (esrv, _)) = hs
  +ec = Equal.trans(Md.Cfg, Md.Steps(Nat.add(k1, 2n), c, most), Md.Step(Md.Step(Md.Steps(k1, c, most), most), most), Md.Cfg.end{Oc.Outcome.no_result{}},
    Hs.steps.add(k1, 2n, c, most), esrv)
  (Nat.add(k1, 2n), (Li.le([k1], [Li.Two{Li.E.v{0n}, Li.E.k{1n}}], Li.E.a{Li.E.v{0n}, Li.E.k{2n}}, Li.E.k{3n}, (hk1, Unit{}), {==}), ec))

def stop6.words(+c: Md.Cfg, +k1: Nat, +m2: Mm.Buffers, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +two: U32, +acc2: U32,
  +left2: U32, +b2: Nat, +ts2: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  hk1: L.Le(k1, 1n), +g2: Lo.Big(m2), r0: Ov.Reads(m2, 0, 0, 6),
  hlive: Lv.Live(Md.Step(Md.Steps(k1, c, most), most), T.Kept{0, left2, pc2, fp2, alt2, sp2, two, acc2, m2}, b2, Md.Rest{ts2, gs, xs, qs}),
  h3: Sigma<&2, &2, U32, a => Ov.Reads(m2, 0, 3, a)>,
  h4: Sigma<&2, &2, U32, nv => Ov.Reads(m2, 0, 4, nv)>) ->
  Sigma<&2, &2, Nat, k => K.P2(L.Le(k, 3n), {Md.Steps(k, c, most) == Md.Cfg.end{Oc.Outcome.no_result{}} : Md.Cfg})>:
  (+a, ha) = h3
  (+nv, hn) = h4
  stop6.served(c, k1, m2, pc2, fp2, alt2, sp2, acc2, Md.Rest{ts2, gs, xs, qs}, most, a, nv, hk1,
    Ac.over(Md.Step(Md.Steps(k1, c, most), most), m2, left2, pc2, fp2, alt2, sp2, two, acc2, b2, Md.Rest{ts2, gs, xs, qs}, most, 6, a, nv, g2, hlive, r0, ha, hn))

def stop6.none(+c: Md.Cfg, +k1: Nat, +m2: Mm.Buffers, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +two: U32, +acc2: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  hk1: L.Le(k1, 1n), +g2: Lo.Big(m2), r0: Ov.Reads(m2, 0, 0, 6),
  hst: Aw.Stopped(Md.Step(Md.Steps(k1, c, most), most), m2, pc2, fp2, alt2, sp2, two, acc2, gs, xs, qs)) ->
  Sigma<&2, &2, Nat, k => K.P2(L.Le(k, 3n), {Md.Steps(k, c, most) == Md.Cfg.end{Oc.Outcome.no_result{}} : Md.Cfg})>:
  (+left2, (+b2, (+ts2, hlive))) = hst
  stop6.words(c, k1, m2, pc2, fp2, alt2, sp2, two, acc2, left2, b2, ts2, gs, xs, qs, most, hk1, g2, r0, hlive,
    Aw.word(m2, 3, g2, {==}), Aw.word(m2, 4, g2, {==}))

# Section 3: Ma.Op.go (Cd.Go)
# ---------------------------

def GoStep(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +pc2: U32, -c: Md.Cfg, +m: Mm.Buffers, +acc: U32, -gs: List<&2, Maybe<&2, Nat>>, -xs: Md.Bytes(), -qs: Md.Bytes(), -most: U32) -> Data:
  +sp = List.length(&2, Fr.Saved, cs)
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 =>
    K.P2(L.Le(k, 2n),
      K.P2(Bl.Same3(m, m2),
        K.P2(Same125(m, m2),
          K.P2(Sp.Inv(n, top, two, s, vs, cs, bank, m2),
            Aw.At(Md.Steps(k, c, most), m2, pc2, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs)))))>>

def go.exec(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +d: Cd.Word32, +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +pc: U32, +acc: U32, +left: U32, +b: Nat,
  +ts: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk: L.Le(k, 1n), +s3: Bl.Same3(m, m2), +s125: Same125(m, m2),
  hi2: Sp.Inv(n, top, two, s, vs, cs, bank, m2),
  up: Aw.Up(Md.Steps(k, c, most), m2, left, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, b, Md.Rest{ts, gs, xs, qs}),
  hins: Sigma<&2, &2, U32, xl => Sigma<&2, &2, U32, xh => Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh =>
    S.Ins(m2, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 61, 0, Re.Number(n, d), xl, xh, yl, yh)>>>>) ->
  GoStep(n, top, two, s, vs, cs, bank, U32.add(pc, Re.Number(n, d)), c, m, acc, gs, xs, qs, most):
  (+xl, (+xh, (+yl, (+yh, ins)))) = hins
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +alt = Fr.Alt(sp, top, bank)
  +at2 = Aw.going(Md.Steps(k, c, most), left, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, m2, U32.add(pc, Re.Number(n, d)), U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, m2, b, ts, gs, xs, qs, most, up,
    D.none(61, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, 0, Re.Number(n, d), xl, xh, yl, yh, m2, False{}, U32.add(pc, Re.Number(n, d)), U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, Re.Number(n, d), xl, xh, U32.from_nat(fp), m2,
      ins, Ch.go(two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, 0, Re.Number(n, d), xl, xh, yl, yh, m2), ({==}, {==})))
  (1n+k, (m2, (hk, (s3, (s125, (hi2,
    %Equal.sym(Md.Cfg, Md.Steps(1n+k, c, most), Md.Step(Md.Steps(k, c, most), most), Sp.steps.succ(k, c, most)) :
      Aw.At(_, m2, U32.add(pc, Re.Number(n, d)), U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), two, acc, gs, xs, qs);
    at2))))))

def go.woke(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +d: Cd.Word32, +rest: List<&2, Cd.Instr>, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.go{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, d}, rest}, n, m, pc, kc),
  wk: Ex.WokeCalm5(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs, most)) ->
  GoStep(n, top, two, s, vs, cs, bank, U32.add(pc, Re.Number(n, d)), c, m, acc, gs, xs, qs, most):
  (+k, (+m2, (+ws, (+left, (+b, (+ts, (+hk, (+lw, (calm2, (+er5, up)))))))))) = wk
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +s3 = Bl.same3.low(ws, m, m2, lw)
  +s125 = same125.low(ws, m, m2, lw, er5)
  +hi2 = Sp.inv.low(n, top, two, s, vs, cs, bank, ws, m, m2, lw, hgs, hvs, hsp, calm2, hi)
  +hb2 = Bl.block.same3(Con{Cd.Instr{Ma.Op.go{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, d}, rest}, n, m, m2, pc, kc, s3, hb)
  go.exec(n, top, two, s, vs, cs, bank, d, c, k, m, m2, pc, acc, left, b, ts, gs, xs, qs, most, hk, s3, s125, hi2, up,
    block.ins.none(Ma.Op.go{}, 0, d, rest, n, m2, pc, kc, fp, {==}, hb2))

# LAW: Ma.Op.go advances pc by Re.Number(n, d) in <= 2 steps, preserving Inv, Same125, and buffer 3
def go.step(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +d: Cd.Word32, +rest: List<&2, Cd.Instr>, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +htop: Li.Le(1n, top),
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.go{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, d}, rest}, n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs)) ->
  GoStep(n, top, two, s, vs, cs, bank, U32.add(pc, Re.Number(n, d)), c, m, acc, gs, xs, qs, most):
  (calm, (hr, _)) = hi
  +sp = List.length(&2, Fr.Saved, cs)
  +nz = Fr.fp.ne0(m, sp, top, bank, hr, hsp, htop)
  go.woke(n, top, two, s, vs, cs, bank, d, rest, c, m, pc, kc, acc, gs, xs, qs, most, hgs, hvs, hsp, hi, hb,
    Ex.wake.same5(c, m, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs, most, calm, nz, at))

# Arithmetic for Cd.Far(kn, r): (1 + len(xs) - kn) << 2 == 4 + ((len(xs) - kn) << 2)
def nat.add.sub(a: Nat, b: Nat, h: Li.Le(b, a)) -> {Nat.add(Nat.sub(a, b), b) == a : Nat}:
  match a b h:
    case 0n 0n _:
      {==}
    case 0n 1n+q h0:
      K.ff({Nat.add(0n, 1n+q) == 0n : Nat}, h0)
    case 1n+p 0n _:
      K.add.zero(1n+p)
    case 1n++p 1n++q h0:
      Equal.trans(Nat, Nat.add(Nat.sub(p, q), 1n+q), 1n+Nat.add(Nat.sub(p, q), q), 1n+p,
        K.add.succ(Nat.sub(p, q), q), Equal.cong(Nat, Nat, z => 1n+z, Nat.add(Nat.sub(p, q), q), p, nat.add.sub(p, q, h0)))

def far.u32.sub(+len: Nat, +kn: Nat, hle: Li.Le(kn, len)) ->
  {U32.sub(U32.inc(U32.from_nat(len)), U32.from_nat(kn)) == U32.from_nat(1n+Nat.sub(len, kn)) : U32}:
  +es = nat.add.sub(len, kn, hle)
  %es : {U32.sub(U32.inc(U32.from_nat(_)), U32.from_nat(kn)) == U32.from_nat(1n+Nat.sub(len, kn)) : U32}
  %Equal.sym(U32, U32.from_nat(1n+Nat.add(Nat.sub(len, kn), kn)), Gr.U(1n+Nat.add(Nat.sub(len, kn), kn)), N.u32.from(1n+Nat.add(Nat.sub(len, kn), kn))) :
    {U32.sub(_, U32.from_nat(kn)) == U32.from_nat(1n+Nat.sub(len, kn)) : U32}
  %Equal.sym(U32, U32.from_nat(kn), Gr.U(kn), N.u32.from(kn)) :
    {U32.sub(Gr.U(1n+Nat.add(Nat.sub(len, kn), kn)), _) == U32.from_nat(1n+Nat.sub(len, kn)) : U32}
  %Equal.sym(U32, U32.from_nat(1n+Nat.sub(len, kn)), Gr.U(1n+Nat.sub(len, kn)), N.u32.from(1n+Nat.sub(len, kn))) :
    {U32.sub(Gr.U(1n+Nat.add(Nat.sub(len, kn), kn)), Gr.U(kn)) == _ : U32}
  Gr.eq([Nat.sub(len, kn), kn], [], Gr.G.s{Gr.G.n{Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}}, Gr.G.n{Li.E.v{1n}}}, Gr.G.n{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}}, {==})

def far.num(n: Re.Nums, +kn: Nat, +cnt: U32, +top_r: Nat, +rxs: List<&2, Cd.Instr>,
  +ecnt: {cnt == U32.from_nat(List.length(&2, Cd.Instr, rxs)) : U32},
  +hle: Li.Le(kn, List.length(&2, Cd.Instr, rxs))) ->
  {Re.Number(n, Cd.Far(U32.from_nat(kn), Cd.Out{cnt, top_r, rxs})) == U32.add(4, U32.shln(U32.from_nat(Nat.sub(List.length(&2, Cd.Instr, rxs), kn)), 2n)) : U32}:
  match n:
    case Re.Nums{_, _}:
      +skip = Nat.sub(List.length(&2, Cd.Instr, rxs), kn)
      %Equal.sym(U32, cnt, U32.from_nat(List.length(&2, Cd.Instr, rxs)), ecnt) : {U32.shln(U32.sub(U32.inc(_), U32.from_nat(kn)), 2n) == U32.add(4, U32.shln(U32.from_nat(skip), 2n)) : U32}
      %Equal.sym(U32, U32.sub(U32.inc(U32.from_nat(List.length(&2, Cd.Instr, rxs))), U32.from_nat(kn)), U32.from_nat(1n+skip), far.u32.sub(List.length(&2, Cd.Instr, rxs), kn, hle)) :
        {U32.shln(_, 2n) == U32.add(4, U32.shln(U32.from_nat(skip), 2n)) : U32}
      Ly.four.succ(skip)

def go.far.fin(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +kn: Nat, +cnt: U32, +top_r: Nat, +rxs: List<&2, Cd.Instr>, +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +pc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +ecnt: {cnt == U32.from_nat(List.length(&2, Cd.Instr, rxs)) : U32},
  +hle: Li.Le(kn, List.length(&2, Cd.Instr, rxs)),
  +hk: L.Le(k, 2n), +s3: Bl.Same3(m, m2), +s125: Same125(m, m2),
  hi2: Sp.Inv(n, top, two, s, vs, cs, bank, m2),
  at2: Aw.At(Md.Steps(k, c, most), m2, U32.add(pc, Re.Number(n, Cd.Far(U32.from_nat(kn), Cd.Out{cnt, top_r, rxs}))), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs),
  hd: Sigma<&2, &2, U32, kc2 => Bl.Block(List.drop(&2, Cd.Instr, rxs, Nat.sub(List.length(&2, Cd.Instr, rxs), kn)), n, m2, U32.add(U32.add(pc, 4), U32.shln(U32.from_nat(Nat.sub(List.length(&2, Cd.Instr, rxs), kn)), 2n)), kc2)>) ->
  Sigma<&2, &2, Nat, k0 => Sigma<&2, &2, Mm.Buffers, m0 => Sigma<&2, &2, U32, kc2 =>
    K.P2(L.Le(k0, 2n),
      K.P2(Bl.Same3(m, m0),
        K.P2(Same125(m, m0),
          K.P2(Bl.Block(List.drop(&2, Cd.Instr, rxs, Nat.sub(List.length(&2, Cd.Instr, rxs), kn)), n, m0, U32.add(U32.add(pc, 4), U32.shln(U32.from_nat(Nat.sub(List.length(&2, Cd.Instr, rxs), kn)), 2n)), kc2),
            K.P2(Sp.Inv(n, top, two, s, vs, cs, bank, m0),
              Aw.At(Md.Steps(k0, c, most), m0, U32.add(U32.add(pc, 4), U32.shln(U32.from_nat(Nat.sub(List.length(&2, Cd.Instr, rxs), kn)), 2n)), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs))))))>>>:
  (+kc2, hdrop) = hd
  +d = Cd.Far(U32.from_nat(kn), Cd.Out{cnt, top_r, rxs})
  +skip = Nat.sub(List.length(&2, Cd.Instr, rxs), kn)
  +sp = List.length(&2, Fr.Saved, cs)
  +enum = far.num(n, kn, cnt, top_r, rxs, ecnt, hle)
  +epc : {U32.add(pc, Re.Number(n, d)) == U32.add(U32.add(pc, 4), U32.shln(U32.from_nat(skip), 2n)) : U32} =
    (%Equal.sym(U32, Re.Number(n, d), U32.add(4, U32.shln(U32.from_nat(skip), 2n)), enum) :
      {U32.add(pc, _) == U32.add(U32.add(pc, 4), U32.shln(U32.from_nat(skip), 2n)) : U32};
     Gr.eq([], [pc, U32.shln(U32.from_nat(skip), 2n)], Gr.G.a{Gr.G.v{0n}, Gr.G.a{Gr.G.k{4}, Gr.G.v{1n}}}, Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.k{4}}, Gr.G.v{1n}}, {==}))
  (k, (m2, (kc2, (hk, (s3, (s125, (hdrop, (hi2, (%epc : Aw.At(Md.Steps(k, c, most), m2, _, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs); at2)))))))))

def go.far.of(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +kn: Nat, +cnt: U32, +top_r: Nat, +rxs: List<&2, Cd.Instr>, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +ecnt: {cnt == U32.from_nat(List.length(&2, Cd.Instr, rxs)) : U32},
  +hle: Li.Le(kn, List.length(&2, Cd.Instr, rxs)),
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.go{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Far(U32.from_nat(kn), Cd.Out{cnt, top_r, rxs})}, rxs}, n, m, pc, kc),
  hgo: GoStep(n, top, two, s, vs, cs, bank, U32.add(pc, Re.Number(n, Cd.Far(U32.from_nat(kn), Cd.Out{cnt, top_r, rxs}))), c, m, acc, gs, xs, qs, most)) ->
  Sigma<&2, &2, Nat, k0 => Sigma<&2, &2, Mm.Buffers, m0 => Sigma<&2, &2, U32, kc2 =>
    K.P2(L.Le(k0, 2n),
      K.P2(Bl.Same3(m, m0),
        K.P2(Same125(m, m0),
          K.P2(Bl.Block(List.drop(&2, Cd.Instr, rxs, Nat.sub(List.length(&2, Cd.Instr, rxs), kn)), n, m0, U32.add(U32.add(pc, 4), U32.shln(U32.from_nat(Nat.sub(List.length(&2, Cd.Instr, rxs), kn)), 2n)), kc2),
            K.P2(Sp.Inv(n, top, two, s, vs, cs, bank, m0),
              Aw.At(Md.Steps(k0, c, most), m0, U32.add(U32.add(pc, 4), U32.shln(U32.from_nat(Nat.sub(List.length(&2, Cd.Instr, rxs), kn)), 2n)), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs))))))>>>:
  (_, (_, hbrest)) = hb
  (+k, (+m2, (+hk, (+s3, (+s125, (hi2, at2)))))) = hgo
  +skip = Nat.sub(List.length(&2, Cd.Instr, rxs), kn)
  +hbrest2 = Bl.block.same3(rxs, n, m, m2, U32.add(pc, 4), U32.add(kc, 0), s3, hbrest)
  go.far.fin(n, top, two, s, vs, cs, bank, kn, cnt, top_r, rxs, c, k, m, m2, pc, acc, gs, xs, qs, most, ecnt, hle, hk, s3, s125, hi2, at2,
    block.drop(rxs, skip, n, m2, U32.add(pc, 4), U32.add(kc, 0), hbrest2))

# LAW: Cd.Go(U32.from_nat(kn), r) jumps from pc to the last kn instructions of r and yields their Bl.Block
def go.far(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +kn: Nat, +cnt: U32, +top_r: Nat, +rxs: List<&2, Cd.Instr>, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +ecnt: {cnt == U32.from_nat(List.length(&2, Cd.Instr, rxs)) : U32},
  +hle: Li.Le(kn, List.length(&2, Cd.Instr, rxs)),
  +htop: Li.Le(1n, top),
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  +hb: Bl.Block(Out.xs(Cd.Go(U32.from_nat(kn), Cd.Out{cnt, top_r, rxs})), n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs)) ->
  Sigma<&2, &2, Nat, k0 => Sigma<&2, &2, Mm.Buffers, m0 => Sigma<&2, &2, U32, kc2 =>
    K.P2(L.Le(k0, 2n),
      K.P2(Bl.Same3(m, m0),
        K.P2(Same125(m, m0),
          K.P2(Bl.Block(List.drop(&2, Cd.Instr, rxs, Nat.sub(List.length(&2, Cd.Instr, rxs), kn)), n, m0, U32.add(U32.add(pc, 4), U32.shln(U32.from_nat(Nat.sub(List.length(&2, Cd.Instr, rxs), kn)), 2n)), kc2),
            K.P2(Sp.Inv(n, top, two, s, vs, cs, bank, m0),
              Aw.At(Md.Steps(k0, c, most), m0, U32.add(U32.add(pc, 4), U32.shln(U32.from_nat(Nat.sub(List.length(&2, Cd.Instr, rxs), kn)), 2n)), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs))))))>>>:
  go.far.of(n, top, two, s, vs, cs, bank, kn, cnt, top_r, rxs, c, m, pc, kc, acc, gs, xs, qs, most, ecnt, hle, hb,
    go.step(n, top, two, s, vs, cs, bank, Cd.Far(U32.from_nat(kn), Cd.Out{cnt, top_r, rxs}), rxs, c, m, pc, kc, acc, gs, xs, qs, most, htop, hgs, hvs, hsp, hi, hb, at))

# Section 4: Argument Passing (`arg`, `arg_two`) and Tail Jumps (`jump*`, `Cd.Jump.put`)
# --------------------------------------------------------------------------------------

# Helpers for Alt-bank St.Words bounds
def alt.fits(+m: Mm.Buffers, +sp: Nat, +top: Nat, +bank: Bool, +acc_vs: List<&2, Nt.Wd>,
  hr: Fr.Room(m, top), hsp: Li.Le(1n+sp, 16n), hacc: Li.Le(List.length(&2, Nt.Wd, acc_vs), top)) ->
  {N.fits(31n, Nat.add(List.length(&2, Nt.Wd, acc_vs), Fr.Alt(sp, top, bank))) == True{} : Bool}:
  +hswap = fp.swap(sp, top, bank)
  +hend = Li.le([List.length(&2, Nt.Wd, acc_vs), top, Fr.Fp(sp, top, Bool.not(bank)), Nat.mul(1n+sp, Nat.double(top)), Nat.mul(16n, Nat.double(top))],
    [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.v{2n}, Li.E.v{1n}}, Li.E.a{Li.E.k{64n}, Li.E.v{3n}}}, Li.Two{Li.E.v{3n}, Li.E.v{4n}}],
    Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.a{Li.E.k{64n}, Li.E.v{4n}},
    (hacc, (Fr.fp.end(sp, top, Bool.not(bank)), (Fr.mul.le.l(1n+sp, 16n, Nat.double(top), hsp), Unit{}))), {==})
  %Equal.sym(Nat, Fr.Alt(sp, top, bank), Fr.Fp(sp, top, Bool.not(bank)), hswap) : {N.fits(31n, Nat.add(List.length(&2, Nt.Wd, acc_vs), _)) == True{} : Bool}
  N.fits.le(31n, Nat.add(List.length(&2, Nt.Wd, acc_vs), Fr.Fp(sp, top, Bool.not(bank))), Fr.Frame.end(top), hend, Fr.room.fits.end(m, top, hr))

def alt.ge6(+sp: Nat, +top: Nat, +bank: Bool) -> Li.Le(6n, Fr.Alt(sp, top, bank)):
  +hswap = fp.swap(sp, top, bank)
  %Equal.sym(Nat, Fr.Alt(sp, top, bank), Fr.Fp(sp, top, Bool.not(bank)), hswap) : Li.Le(6n, _)
  Li.le([Fr.Fp(sp, top, Bool.not(bank))], [Li.Two{Li.E.k{64n}, Li.E.v{0n}}], Li.E.k{6n}, Li.E.v{0n}, (Fr.fp.ge64(sp, top, Bool.not(bank)), Unit{}), {==})

def inv.room(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +m: Mm.Buffers, hi: Sp.Inv(n, top, two, s, vs, cs, bank, m)) -> Fr.Room(m, top):
  (_, (hr, _)) = hi
  hr

def inv.swap(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +vs2: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +m: Mm.Buffers, hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  hacc: St.Words(vs2, n, m, 0, Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank))) ->
  Sp.Inv(n, top, two, s, vs2, cs, Bool.not(bank), m):
  (hcalm, (hroom, (his, (_, hcalls)))) = hi
  +sp = List.length(&2, Fr.Saved, cs)
  (hcalm, (hroom, (his,
    ((%fp.swap(sp, top, bank) : St.Words(vs2, n, m, 0, _); hacc), hcalls))))

# Result of a single arg / arg_two step writing to Alt bank

# Section 5: Dynamic Jumps (`goto`, `goto_one`, `Cd.Goto.put`)
# ------------------------------------------------------------

# Trap outcome types (reused by goto.wrong, goto_one.wrong, and trap.step)
def TrapStep(-c: Md.Cfg, -most: U32) -> Data:
  Sigma<&2, &2, Nat, k => K.P2(L.Le(k, 3n), {Md.Steps(k, c, most) == Md.Cfg.end{Oc.Outcome.no_result{}} : Md.Cfg})>

# Ma.Op.goto (65) — arity mismatch traps to Outcome.no_result
def goto.wrong.exec(+top: Nat, +two: U32, +sp: Nat, +bank: Bool,
  +place: U32, +gh: U32, +arity: U32, +f_arity: U32, +ee: U32,
  +c: Md.Cfg, +k: Nat, +m2: Mm.Buffers, +pc: U32, +acc: U32, +left: U32, +b: Nat,
  +ts: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk: L.Le(k, 1n), +g2: Lo.Big(m2),
  hat2: F.At(m2, 3, place, f_arity),
  +ne: {U32.is_eq(f_arity, arity) == False{} : Bool},
  up: Aw.Up(Md.Steps(k, c, most), m2, left, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, b, Md.Rest{ts, gs, xs, qs}),
  hins: Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh =>
    S.Ins(m2, pc, U32.from_nat(Fr.Fp(sp, top, bank)), 65, ee, arity, place, gh, yl, yh)>>) ->
  TrapStep(c, most):
  (+yl, (+yh, ins)) = hins
  +fp = Fr.Fp(sp, top, bank)
  +alt = Fr.Alt(sp, top, bank)
  +m3 = Sv.Spirv.with_control(m2, 0, 6)
  +hw = Lo.wrote(m2, 0, 6, g2, {==})
  +g3 = Lo.big.move(m2, m3, g2, W.size(m2, 0, 0, 6, m3, 0, hw))
  +r0_3 = W.there(m2, 0, 0, 6, m3, hw)
  +hst = Aw.ending(Md.Steps(k, c, most), left, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, m2, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, m3, b, ts, gs, xs, qs, most, up,
    D.none(65, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, ee, arity, place, gh, yl, yh, m2, True{}, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, arity, place, gh, U32.from_nat(fp), m3,
      ins, Ch.goto.wrong(two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, ee, arity, place, gh, yl, yh, m2, f_arity, m3, hat2, ne, hw), ({==}, {==})))
  stop6.none(c, k, m3, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), two, acc, gs, xs, qs, most, hk, g3, r0_3, hst)

def goto.wrong.woke(+n: Re.Nums, +top: Nat, +two: U32, +sp: Nat, +bank: Bool,
  +g: Cd.Ref, +place: U32, +gh: U32, +arity: U32, +f_arity: U32, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  hg: RefVal(g, n, place, gh, m, Fr.Fp(sp, top, bank)),
  hat: F.At(m, 3, place, f_arity),
  +ne: {U32.is_eq(f_arity, arity) == False{} : Bool},
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.goto{}, g, Cd.Ref.any{}, 0, Cd.Word32.k{arity}}, rest}, n, m, pc, kc),
  wk: Sp.WokeCalm(c, m, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs, most)) ->
  TrapStep(c, most):
  (+k, (+m2, (+ws, (+left, (+b, (+ts, (+hk, (+lw, ((+g2, _), up))))))))) = wk
  +fp = Fr.Fp(sp, top, bank)
  +s3 = Bl.same3.low(ws, m, m2, lw)
  +hg2 = ref.val.low(g, ws, n, place, gh, m, m2, fp, lw, hg)
  +hat2 = Equal.trans(Maybe<&2, U32>, Me.Read(m2, 3, place), Me.Read(m, 3, place), Some{f_arity}, Bl.same3.read(m, m2, place, s3), hat)
  +hb2 = Bl.block.same3(Con{Cd.Instr{Ma.Op.goto{}, g, Cd.Ref.any{}, 0, Cd.Word32.k{arity}}, rest}, n, m, m2, pc, kc, s3, hb)
  +at = U32.sub(kc, pc)
  +ee_eq = u32.zero.or(De.Mode.e(Cd.Ref.mode(g, at)))
  +he0 : {N.fits(20n, U32.to_nat(U32.or(0, De.Mode.e(Cd.Ref.mode(g, at))))) == True{} : Bool} =
    (%Equal.sym(U32, U32.or(0, De.Mode.e(Cd.Ref.mode(g, at))), De.Mode.e(Cd.Ref.mode(g, at)), ee_eq) : {N.fits(20n, U32.to_nat(_)) == True{} : Bool}; cell.fits20(g, at, n, place, gh, m2, fp, hg2))
  +hins0 = block.ins.x(Ma.Op.goto{}, g, 0, Cd.Word32.k{arity}, rest, n, m2, pc, kc, fp, place, gh, he0,
    +j => +k0 => eq => Equal.trans(U32, U32.or(0, De.Mode.e(Cd.Ref.mode(g, at))), De.Mode.e(Cd.Ref.mode(g, at)), U32.from_nat(k0), ee_eq, Equal.cong(Cd.Ref, U32, r => De.Mode.e(Cd.Ref.mode(r, at)), g, Cd.Ref.cell{j, k0}, eq)),
    hg2, hb2)
  +en = number.k(n, arity)
  +hins = {(%en : Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh => S.Ins(m2, pc, U32.from_nat(fp), 65, U32.or(0, De.Mode.e(Cd.Ref.mode(g, at))), _, place, gh, yl, yh)>>; hins0) :
    Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh => S.Ins(m2, pc, U32.from_nat(fp), 65, U32.or(0, De.Mode.e(Cd.Ref.mode(g, at))), arity, place, gh, yl, yh)>>}
  goto.wrong.exec(top, two, sp, bank, place, gh, arity, f_arity, U32.or(0, De.Mode.e(Cd.Ref.mode(g, at))), c, k, m2, pc, acc, left, b, ts, gs, xs, qs, most, hk, g2, hat2, ne, up, hins)

# LAW: Ma.Op.goto traps with Outcome.no_result in <= 3 steps when code[place] != arity
def goto.wrong.step(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +g: Cd.Ref, +place: U32, +gh: U32, +arity: U32, +f_arity: U32, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +htop: Li.Le(1n, top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  hg: RefVal(g, n, place, gh, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  hat: F.At(m, 3, place, f_arity),
  +ne: {U32.is_eq(f_arity, arity) == False{} : Bool},
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.goto{}, g, Cd.Ref.any{}, 0, Cd.Word32.k{arity}}, rest}, n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs)) ->
  TrapStep(c, most):
  (calm, (hr, _)) = hi
  +sp = List.length(&2, Fr.Saved, cs)
  +nz = Fr.fp.ne0(m, sp, top, bank, hr, hsp, htop)
  goto.wrong.woke(n, top, two, sp, bank, g, place, gh, arity, f_arity, rest, c, m, pc, kc, acc, gs, xs, qs, most, hg, hat, ne, hb,
    Sp.wake.calm(c, m, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs, most, calm, nz, at))

# Ma.Op.goto_one (66) — arity matches

# Ma.Op.goto_one (66) — arity mismatch traps to Outcome.no_result
def goto_one.wrong.woke(+n: Re.Nums, +top: Nat, +two: U32, +sp: Nat, +bank: Bool,
  +g: Cd.Ref, +y: Cd.Ref, +i: Nat, +place: U32, +gh: U32, +yl: U32, +yh: U32, +arity: U32, +f_arity: U32, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hfi: {N.fits(20n, i) == True{} : Bool},
  +hg_nc: NonCell(g), +hy_nc: NonCell(y),
  hg: RefVal(g, n, place, gh, m, Fr.Fp(sp, top, bank)),
  hy: RefVal(y, n, yl, yh, m, Fr.Fp(sp, top, bank)),
  hat: F.At(m, 3, place, f_arity),
  +ne: {U32.is_eq(f_arity, arity) == False{} : Bool},
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.goto_one{}, g, y, U32.from_nat(i), Cd.Word32.k{arity}}, rest}, n, m, pc, kc),
  wk: Sp.WokeCalm(c, m, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs, most)) ->
  TrapStep(c, most):
  (+k, (+m2, (+ws, (+left, (+b, (+ts, (+hk, (+lw, ((+g2, _), up))))))))) = wk
  +fp = Fr.Fp(sp, top, bank)
  +alt = Fr.Alt(sp, top, bank)
  +s3 = Bl.same3.low(ws, m, m2, lw)
  +hg2 = ref.val.low(g, ws, n, place, gh, m, m2, fp, lw, hg)
  +hy2 = ref.val.low(y, ws, n, yl, yh, m, m2, fp, lw, hy)
  +hat2 = Equal.trans(Maybe<&2, U32>, Me.Read(m2, 3, place), Me.Read(m, 3, place), Some{f_arity}, Bl.same3.read(m, m2, place, s3), hat)
  +hb2 = Bl.block.same3(Con{Cd.Instr{Ma.Op.goto_one{}, g, y, U32.from_nat(i), Cd.Word32.k{arity}}, rest}, n, m, m2, pc, kc, s3, hb)
  +ins0 = block.ins.xy.nc(Ma.Op.goto_one{}, g, y, U32.from_nat(i), Cd.Word32.k{arity}, rest, n, m2, pc, kc, fp, place, gh, yl, yh, hg_nc, hy_nc, fits20.from_nat(i, hfi), hg2, hy2, hb2)
  +en = number.k(n, arity)
  +ins = {(%en : S.Ins(m2, pc, U32.from_nat(fp), 66, U32.from_nat(i), _, place, gh, yl, yh); ins0) :
    S.Ins(m2, pc, U32.from_nat(fp), 66, U32.from_nat(i), arity, place, gh, yl, yh)}
  +m3 = Sv.Spirv.with_control(m2, 0, 6)
  +hw = Lo.wrote(m2, 0, 6, g2, {==})
  +g3 = Lo.big.move(m2, m3, g2, W.size(m2, 0, 0, 6, m3, 0, hw))
  +r0_3 = W.there(m2, 0, 0, 6, m3, hw)
  +hst = Aw.ending(Md.Steps(k, c, most), left, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, m2, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, m3, b, ts, gs, xs, qs, most, up,
    D.none(66, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, U32.from_nat(i), arity, place, gh, yl, yh, m2, True{}, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, arity, place, gh, U32.from_nat(fp), m3,
      ins, Ch.goto_one.wrong(two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, U32.from_nat(i), arity, place, gh, yl, yh, m2, f_arity, m3, hat2, ne, hw), ({==}, {==})))
  stop6.none(c, k, m3, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), two, acc, gs, xs, qs, most, hk, g3, r0_3, hst)

# LAW: Ma.Op.goto_one traps with Outcome.no_result in <= 3 steps when code[place] != arity
def goto_one.wrong.step(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +g: Cd.Ref, +y: Cd.Ref, +i: Nat, +place: U32, +gh: U32, +yl: U32, +yh: U32, +arity: U32, +f_arity: U32, +rest: List<&2, Cd.Instr>,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +htop: Li.Le(1n, top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hfi: {N.fits(20n, i) == True{} : Bool},
  +hg_nc: NonCell(g), +hy_nc: NonCell(y),
  +hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  hg: RefVal(g, n, place, gh, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  hy: RefVal(y, n, yl, yh, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  hat: F.At(m, 3, place, f_arity),
  +ne: {U32.is_eq(f_arity, arity) == False{} : Bool},
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.goto_one{}, g, y, U32.from_nat(i), Cd.Word32.k{arity}}, rest}, n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs)) ->
  TrapStep(c, most):
  (calm, (hr, _)) = hi
  +sp = List.length(&2, Fr.Saved, cs)
  +nz = Fr.fp.ne0(m, sp, top, bank, hr, hsp, htop)
  goto_one.wrong.woke(n, top, two, sp, bank, g, y, i, place, gh, yl, yh, arity, f_arity, rest, c, m, pc, kc, acc, gs, xs, qs, most, hfi, hg_nc, hy_nc, hg, hy, hat, ne, hb,
    Sp.wake.calm(c, m, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs, most, calm, nz, at))

# Args.one writing to Alt bank

# Section 6: Calls (`call_arg`, `call_arg_two`, `call`, `call_one`, `Cd.Call.put`)
# --------------------------------------------------------------------------------

# Helpers for next call frame Base(1 + sp, top)
def next.fits(+m: Mm.Buffers, +sp: Nat, +top: Nat, +acc_vs: List<&2, Nt.Wd>,
  hr: Fr.Room(m, top), hsp2: Li.Le(2n+sp, 16n), hacc: Li.Le(List.length(&2, Nt.Wd, acc_vs), top)) ->
  {N.fits(31n, Nat.add(List.length(&2, Nt.Wd, acc_vs), Fr.Base(1n+sp, top))) == True{} : Bool}:
  +hend = Li.le([List.length(&2, Nt.Wd, acc_vs), top, Fr.Base(1n+sp, top), Nat.mul(2n+sp, Nat.double(top)), Nat.mul(16n, Nat.double(top))],
    [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.v{2n}, Li.E.v{1n}}, Li.E.a{Li.E.k{64n}, Li.E.v{3n}}}, Li.Two{Li.E.v{3n}, Li.E.v{4n}}],
    Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.a{Li.E.k{64n}, Li.E.v{4n}},
    (hacc, (Fr.fp.end(1n+sp, top, False{}), (Fr.mul.le.l(2n+sp, 16n, Nat.double(top), hsp2), Unit{}))), {==})
  N.fits.le(31n, Nat.add(List.length(&2, Nt.Wd, acc_vs), Fr.Base(1n+sp, top)), Fr.Frame.end(top), hend, Fr.room.fits.end(m, top, hr))

def next.ge6(+sp: Nat, +top: Nat) -> Li.Le(6n, Fr.Base(1n+sp, top)):
  Li.le([Fr.Base(1n+sp, top)], [Li.Two{Li.E.k{64n}, Li.E.v{0n}}], Li.E.k{6n}, Li.E.v{0n}, (Fr.fp.ge64(1n+sp, top, False{}), Unit{}), {==})

def save.lt.end(+sp: Nat, +top: Nat, hsp: Li.Le(1n+sp, 16n)) -> Li.Le(1n+Nat.add(32n, sp), Fr.Frame.end(top)):
  Li.le([sp, Nat.mul(16n, Nat.double(top))], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{16n}}],
    Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.k{32n}, Li.E.v{0n}}}, Li.E.a{Li.E.k{64n}, Li.E.v{1n}}, (hsp, Unit{}), {==})

def inv.enter.call.of(+n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +pc: U32, +m: Mm.Buffers, +m2: Mm.Buffers,
  +p: W.Put(m, 0, St.At(Nat.add(32n, List.length(&2, Fr.Saved, cs))), pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), m2),
  +hsp: Li.Le(2n+List.length(&2, Fr.Saved, cs), 16n),
  +hacc: Li.Le(List.length(&2, Nt.Wd, acc_vs), top),
  +hr: Fr.Room(m, top),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Base(1n+List.length(&2, Fr.Saved, cs), top)),
  hpush: K.P2(Aw.Calm(m2, U32.from_nat(Nat.double(top))),
    K.P2(Fr.Room(m2, top),
      K.P2(St.Is(n, s, m2),
        Fr.Calls(Con{Fr.Saved{pc, bank, vs}, cs}, n, top, m2))))) ->
  Sp.Inv(n, top, U32.from_nat(Nat.double(top)), s, acc_vs, Con{Fr.Saved{pc, bank, vs}, cs}, False{}, m2):
  (calm2, (room2, (is2, calls2))) = hpush
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +nb = Fr.Base(1n+sp, top)
  +hsp1 = Li.le([sp], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.k{16n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{16n}, (hsp, Unit{}), {==})
  +hk = N.fits.le(31n, Nat.add(32n, sp), 48n, Li.le([sp], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{16n}}], Li.E.a{Li.E.k{32n}, Li.E.v{0n}}, Li.E.k{48n}, (hsp1, Unit{}), {==}), {==})
  +hlt = Li.le([sp, nb], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{16n}}, Li.Two{Li.E.k{64n}, Li.E.v{1n}}],
    Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.k{32n}, Li.E.v{0n}}}, Li.E.v{1n}, (hsp1, (Fr.fp.ge64(1n+sp, top, False{}), Unit{})), {==})
  (calm2, (room2, (is2,
    (Rf.words.put.below(acc_vs, m, 0, Nat.add(32n, sp), pc, U32.from_nat(fp), m2, n, nb, p, hk, next.fits(m, sp, top, acc_vs, hr, hsp, hacc), hlt, hwords),
     calls2))))

def inv.enter.call(+n: Re.Nums, +top: Nat, +s: Nt.State, +vs: List<&2, Nt.Wd>, +acc_vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +pc: U32, +m: Mm.Buffers, +m2: Mm.Buffers,
  +p: W.Put(m, 0, St.At(Nat.add(32n, List.length(&2, Fr.Saved, cs))), pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), m2),
  +hsp: Li.Le(2n+List.length(&2, Fr.Saved, cs), 16n),
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hacc: Li.Le(List.length(&2, Nt.Wd, acc_vs), top),
  +hi: Sp.Inv(n, top, U32.from_nat(Nat.double(top)), s, vs, cs, bank, m),
  hwords: St.Words(acc_vs, n, m, 0, Fr.Base(1n+List.length(&2, Fr.Saved, cs), top))) ->
  Sp.Inv(n, top, U32.from_nat(Nat.double(top)), s, acc_vs, Con{Fr.Saved{pc, bank, vs}, cs}, False{}, m2):
  +sp = List.length(&2, Fr.Saved, cs)
  +two = U32.from_nat(Nat.double(top))
  +hsp1 = Li.le([sp], [Li.Two{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.k{16n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{16n}, (hsp, Unit{}), {==})
  +hr = inv.room(n, top, two, s, vs, cs, bank, m, hi)
  inv.enter.call.of(n, top, s, vs, acc_vs, cs, bank, pc, m, m2, p, hsp, hacc, hr, hwords,
    Wr.inv.call.push(n, top, two, s, vs, cs, bank, pc, m, m2, p, hsp1, hgs, hvs, hi))

# Ma.Op.call (67)

# Section 7: Return (`Ma.Op.return`, `Nt.Ins.ret`)
# ------------------------------------------------

def u32.sub1.succ(+k: Nat) -> {U32.sub(U32.from_nat(1n+k), 1) == U32.from_nat(k) : U32}:
  %Equal.sym(U32, U32.from_nat(1n+k), Gr.U(1n+k), N.u32.from(1n+k)) : {U32.sub(_, 1) == U32.from_nat(k) : U32}
  %Equal.sym(U32, U32.from_nat(k), Gr.U(k), N.u32.from(k)) : {U32.sub(Gr.U(1n+k), 1) == _ : U32}
  Gr.eq([k], [], Gr.G.s{Gr.G.n{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}}, Gr.G.k{1}}, Gr.G.n{Li.E.v{0n}}, {==})

# General Inv update for overwriting/setting any local d < top in the current frame
def inv.put.set.of(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +d: Nat, +w: Nt.Wd, +rl: U32, +rh: U32, +m: Mm.Buffers, +m2: Mm.Buffers,
  +q: Nat, +hsz: {W.Size(m, 0) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>},
  +fq: {N.fits(16n, q) == True{} : Bool}, +hle_end: Li.Le(Fr.Frame.end(top), Q.times2(13n, q)),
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
  +hend_vs = Li.le([List.length(&2, Nt.Wd, vs), top, fp, Nat.mul(1n+sp, Nat.double(top)), Nat.mul(16n, Nat.double(top))],
    [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.v{2n}, Li.E.v{1n}}, Li.E.a{Li.E.k{64n}, Li.E.v{3n}}}, Li.Two{Li.E.v{3n}, Li.E.v{4n}}],
    Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.a{Li.E.k{64n}, Li.E.v{4n}}, (hvs, (Fr.fp.end(sp, top, bank), (Fr.mul.le.l(1n+sp, 16n, Nat.double(top), hsp), Unit{}))), {==})
  +hvs_fit = N.fits.le(31n, Nat.add(List.length(&2, Nt.Wd, vs), fp), Fr.Frame.end(top), hend_vs, Fr.room.fits.end(m, top, hr))
  +hge64 = Li.le([d, fp], [Li.Two{Li.E.k{64n}, Li.E.v{1n}}], Li.E.k{64n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==})
  +hge6 = Li.le([k], [Li.Two{Li.E.k{64n}, Li.E.v{0n}}], Li.E.k{6n}, Li.E.v{0n}, (hge64, Unit{}), {==})
  +hge20 = Li.le([k], [Li.Two{Li.E.k{64n}, Li.E.v{0n}}], Li.E.k{20n}, Li.E.v{0n}, (hge64, Unit{}), {==})
  +hgs_k = Li.le([List.length(&2, Nt.Wd, St.State.regs(s)), k], [Li.Two{Li.E.v{0n}, Li.E.k{8n}}, Li.Two{Li.E.k{64n}, Li.E.v{1n}}], Li.E.a{Li.E.v{0n}, Li.E.k{8n}}, Li.E.v{1n}, (hgs, (hge64, Unit{})), {==})
  +hge_base = Li.le([Fr.Base(sp, top), fp, d], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.a{Li.E.v{2n}, Li.E.v{1n}}, (Fr.fp.ge.base(sp, top, bank), Unit{}), {==})
  +hsp16 = Li.le([sp], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{16n}}], Li.E.v{0n}, Li.E.k{16n}, (hsp, Unit{}), {==})
  (St.calm.put.ctl(m, k, rl, rh, m2, two, p, hk, hge6, hcalm),
   (Fr.room.put(m, 0, St.At(k), rl, rh, m2, top, p, hr),
    (St.is.put.ctl(m, k, rl, rh, m2, n, s, p, hk, hge20, hgs_k, his),
     (Rf.words.put.set(vs, d, m, 0, q, rl, rh, m2, n, w, fp, p, hsz2, fq, hki_q, hvs_fit, rw, hloc),
      Fr.calls.put.above(cs, n, top, m, k, rl, rh, m2, p, hk, hsp16, hge_base, hcalls)))))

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
      Equal.cong(List<&2, Nt.Wd>, List<&2, Nt.Wd>, r => Con{v, r}, Nt.Wds.set(rest, List.length(&2, Nt.Wd, rest), w), Nt.Wds.snoc(rest, w), wds.set.len(rest, w))

# LAW: Ma.Op.return appends the return value to caller's locals when d2 == len(vs2)

# Standalone trap step requiring ONLY Sp.Inv (no control[5] == 0 hypothesis needed)
def trap.exec(+top: Nat, +two: U32, +sp: Nat, +bank: Bool,
  +c: Md.Cfg, +k: Nat, +m2: Mm.Buffers, +pc: U32, +acc: U32, +left: U32, +b: Nat,
  +ts: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk: L.Le(k, 1n), +g2: Lo.Big(m2),
  up: Aw.Up(Md.Steps(k, c, most), m2, left, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, b, Md.Rest{ts, gs, xs, qs}),
  hins: Sigma<&2, &2, U32, xl => Sigma<&2, &2, U32, xh => Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh =>
    S.Ins(m2, pc, U32.from_nat(Fr.Fp(sp, top, bank)), 70, 0, 6, xl, xh, yl, yh)>>>>) ->
  TrapStep(c, most):
  (+xl, (+xh, (+yl, (+yh, ins)))) = hins
  +fp = Fr.Fp(sp, top, bank)
  +alt = Fr.Alt(sp, top, bank)
  +m3 = Sv.Spirv.with_control(m2, 3, xl)
  +hw1 = Lo.wrote(m2, 3, xl, g2, {==})
  +g3 = Lo.big.move(m2, m3, g2, W.size(m2, 0, 3, xl, m3, 0, hw1))
  +m4 = Sv.Spirv.with_control(m3, 4, yl)
  +hw2 = Lo.wrote(m3, 4, yl, g3, {==})
  +g4 = Lo.big.move(m3, m4, g3, W.size(m3, 0, 4, yl, m4, 0, hw2))
  +m5 = Sv.Spirv.with_control(m4, 0, 6)
  +hw3 = Lo.wrote(m4, 0, 6, g4, {==})
  +g5 = Lo.big.move(m4, m5, g4, W.size(m4, 0, 0, 6, m5, 0, hw3))
  +r0_5 = W.there(m4, 0, 0, 6, m5, hw3)
  +hst = Aw.ending(Md.Steps(k, c, most), left, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, m2, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, m5, b, ts, gs, xs, qs, most, up,
    D.none(70, two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, 0, 6, xl, xh, yl, yh, m2, True{}, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, 6, xl, xh, U32.from_nat(fp), m5,
      ins, Ch.host(two, pc, U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), acc, 0, 6, xl, xh, yl, yh, m2, m3, m4, m5, hw1, hw2, hw3), ({==}, {==})))
  stop6.none(c, k, m5, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(alt), U32.from_nat(sp), two, acc, gs, xs, qs, most, hk, g5, r0_5, hst)

def trap.woke(+n: Re.Nums, +top: Nat, +two: U32, +sp: Nat, +bank: Bool,
  +rest: List<&2, Cd.Instr>, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  hb: Bl.Block(Con{Cd.Instr{Ma.Op.host{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Word32.k{6}}, rest}, n, m, pc, kc),
  wk: Sp.WokeCalm(c, m, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs, most)) ->
  TrapStep(c, most):
  (+k, (+m2, (+ws, (+left, (+b, (+ts, (+hk, (+lw, ((+g2, _), up))))))))) = wk
  +fp = Fr.Fp(sp, top, bank)
  +s3 = Bl.same3.low(ws, m, m2, lw)
  +hb2 = Bl.block.same3(Con{Cd.Instr{Ma.Op.host{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Word32.k{6}}, rest}, n, m, m2, pc, kc, s3, hb)
  +hins0 = block.ins.none(Ma.Op.host{}, 0, Cd.Word32.k{6}, rest, n, m2, pc, kc, fp, {==}, hb2)
  +en = number.k(n, 6)
  +hins = {(%en : Sigma<&2, &2, U32, xl => Sigma<&2, &2, U32, xh => Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh => S.Ins(m2, pc, U32.from_nat(fp), 70, 0, _, xl, xh, yl, yh)>>>>; hins0) :
    Sigma<&2, &2, U32, xl => Sigma<&2, &2, U32, xh => Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh => S.Ins(m2, pc, U32.from_nat(fp), 70, 0, 6, xl, xh, yl, yh)>>>>}
  trap.exec(top, two, sp, bank, c, k, m2, pc, acc, left, b, ts, gs, xs, qs, most, hk, g2, up, hins)

# LAW: Nt.Ins.trap (Cd.Host.put(6, Ref.any{}, Ref.any{}, r)) reaches Outcome.no_result in <= 3 steps from Sp.Inv alone
def trap.step(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +r: Cd.Out, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +htop: Li.Le(1n, top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  hb: Bl.Block(Out.xs(Cd.Host.put(6, Cd.Ref.any{}, Cd.Ref.any{}, r)), n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs)) ->
  TrapStep(c, most):
  (calm, (hr, _)) = hi
  +sp = List.length(&2, Fr.Saved, cs)
  +ins0 : Cd.Instr = Cd.Instr{Ma.Op.host{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Word32.k{6}}
  +hba : Bl.Block(Con{ins0, Out.xs(r)}, n, m, pc, kc) = (%out.ins.xs(r, ins0) : Bl.Block(_, n, m, pc, kc); hb)
  trap.woke(n, top, two, sp, bank, Out.xs(r), c, m, pc, kc, acc, gs, xs, qs, most, hba,
    Sp.wake.calm(c, m, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs, most, calm, Fr.fp.ne0(m, sp, top, bank, hr, hsp, htop), at))
