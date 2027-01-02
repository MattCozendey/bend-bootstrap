import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Program/impl.bend as Pg
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/word.bend as Wd
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Spirv/impl.bend as Sv
import ../../../../Spirv/shared/memory.bend as Mm
import ../../../Names/impl.bend as Nm
import ../../../Native/impl.bend as Nt
import ../../Shader/proofs/lane.bend as L
import ../../Shader/proofs/meaning.bend as Me
import ../../shared/word.bend as Wo
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/fetch.bend as F
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/tail.bend as T
import ../../Machine/proofs/step.bend as S
import ../../Machine/proofs/does.bend as D
import ../../Machine/proofs/values.bend as V
import ../../Machine/proofs/results.bend as Rs
import ../../Machine/proofs/changes.bend as Ch
import ../../Machine/proofs/tests.bend as Ts
import ../../Machine/proofs/words.bend as Mw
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
import ../../Code/proofs/made.bend as Mk
import ../impl.bend as Lk
import ./rel.bend as Re
import ./decode.bend as De
import ./state.bend as St
import ./frames.bend as Fr
import ./block.bend as Bl
import ./step.bend as Sp
import ./refs.bend as Rf
import ./writes.bend as Wr
import ./nums.bend as Ln
import ./layout.bend as La
import ../../../Names/proof.bend as Nmp
import ../../../../Shared/proofs/split.bend as By
import ../../../../Shared/proofs/arith.bend as A1
import ../../../../Shared/f32.bend as Zf32
import ../../../../Shared/proofs/logic.bend as Lo1
import ../../../../Shared/proofs/half.bend as Zhalf
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/proofs/divide.bend as Dv
import ../../../../Shared/proofs/limits.bend as Zlimits
import ../../../../Shared/proofs/sized.bend as Zsized
import ./host_step.bend as Shost_s
import ../../Machine/proofs/run.bend as Run
import ../../Shader/impl.bend as Imp
import ./terms.bend as Te
import ../../Build/proofs/terms.bend as Te2
import ../../Machine/proofs/terms.bend as Te3
import ../../../Select/proofs/terms.bend as Te4

# L8 Expression Evaluation Simulation
# ===================================
#
# Proves machine simulation for Exp.place/Exp.ref, Steps.put, Load.put, Field.put
# (including Special.field), Calc.put, Exp.byte, Exp.put, and Exp.need, parameterized
# cleanly over abstract OpTurn and TestVal witnesses for Nt.Exp.op and Nt.Exp.if.

# Section 1: Out helpers, JumpTarget algebra, Block peeling, and Out.top monotonicity
# -----------------------------------------------------------------------------------

def at.Right(m: Mm.Buffers, a: Nat, rem: Nat, l: U32) -> Data:
  F.At(m, 1, O.Right(Gr.u.times2(a, rem), 2n), l)

def put.count(ss: List<&2, Cd.Step>, +a: Nt.Exp, +d: Nat, +t: Nat, +r: Cd.Out, +b: Nt.Exp) -> Cd.Out:
  Cd.Steps.put(ss, Cd.Out.count(Te.put.Go(a, d, t, r, b)), Cd.Out.count(Cd.Exp.put(b, d, t, r)), Te.put.Go(a, d, t, r, b))

def times2.of2(a: Nat) -> Nat:
  Q.times2(2n, 1n+Nat.double(a))

def high.bits2(x0: U32) -> Word(( 7n)):
  Sd.Word.high(25n, 7n, Zf32.Float32.bits(x0))

def high.bits(x: U32) -> Word(( 16n)):
  Sd.Word.high(16n, 16n, Zf32.Float32.bits(x))

def add.of2(+x: U32) -> U32:
  U32.add(U32.add(x, x), U32.add(x, x))

def or.of2(i: Nat) -> {U32.or(0, U32.from_nat(i)) == U32.from_nat(i) : U32}:
  Zhalf.u32.zero.or(U32.from_nat(i))

def and.Left(l: U32, xl: U32, yl: U32) -> U32:
  U32.and(O.Right(l, Mw.Bits(O.Left(U32.add(xl, yl), 3n))), 255)

def and.Bits(l: U32, a: Nat, rem: Nat) -> U32:
  U32.and(O.Right(l, Mw.Bits(O.Left(Gr.U(Nat.add(Q.times2(3n, a), rem)), 3n))), 255)

def put.steps(op: Nt.Test, +x: Nt.Exp, +t: Nat, y: Nt.Exp, +a: Nt.Exp, +d: Nat, +r: Cd.Out, +b: Nt.Exp) -> Cd.Out:
  +t1 = Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r)))
  Cd.Steps.put(Cd.Test.steps(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t))), Cd.Out.count(t1), Cd.Out.count(Cd.Exp.put(b, d, t, r)), t1)

def Out.xs(o: Cd.Out) -> List<&2, Cd.Instr>:
  match o:
    case Cd.Out{_, _, xs}:
      xs

def Out.top(o: Cd.Out) -> Nat:
  match o:
    case Cd.Out{_, top, _}:
      top

def top.put(e: Nt.Exp, +t: Nat, r: Cd.Out) -> Nat:
  Out.top(Cd.Exp.put(e, t, t, r))


def le.top(-r: Cd.Out, -no: Cd.Out) -> Data:
  Li.Le(Out.top(r), Out.top(no))

def fst.top(-d: Nat, -no: Cd.Out, -r: Cd.Out, g_no: K.P2(Li.Le(1n+d, Out.top(no)), le.top(r, no))) -> Li.Le(1n+d, Out.top(no)):
  K.p2.fst(Li.Le(1n+d, Out.top(no)), le.top(r, no), g_no)

def snd.Le(-d: Nat, -no: Cd.Out, -r: Cd.Out, g_no: K.P2(Li.Le(1n+d, Out.top(no)), le.top(r, no))) ->  le.top(r, no):
  K.p2.snd(Li.Le(1n+d, Out.top(no)), le.top(r, no), g_no)


def Nums.ls(n: Re.Nums) -> Nm.Trie<U32>:
  match n:
    case Re.Nums{_, ls}:
      ls

def u32.shl.add(+x: U32) -> {U32.shl(x) == U32.add(x, x) : U32}:
  +n = U32.to_nat(x)
  +e1 : {x == Gr.U(n) : U32} =
    %U321.back(x) : {_ == Gr.U(n) : U32}
    N.u32.from(n)
  %Equal.sym(U32, x, Gr.U(n), e1) : {U32.shl(_) == U32.add(_, _) : U32}
  %Gr.nat(n, n) : {U32.shl(Gr.U(n)) == _ : U32}
  %Q.twice(n) : {U32.shl(Gr.U(n)) == Gr.U(_) : U32}
  %Q.shl.one(32n, n) : {U32{Word.shl(32n, N.from(32n, n))} == U32{_} : U32}
  {==}

def u32.shln2.add(+x: U32) -> {U32.shln(x, 2n) == add.of2(x) : U32}:
  Equal.trans(U32, U32.shl(U32.shl(x)), U32.add(U32.shl(x), U32.shl(x)), add.of2(x),
    u32.shl.add(U32.shl(x)),
    (%Equal.sym(U32, U32.shl(x), U32.add(x, x), u32.shl.add(x)) : {U32.add(_, _) == add.of2(x) : U32}; {==}))

def JumpTarget(pc: U32, cnt: U32, k: U32) -> U32:
  U32.add(pc, U32.shln(U32.sub(cnt, k), 2n))

def JumpTarget.count2(pc: U32, x: Nt.Exp, t: Nat, +r1: Cd.Out) -> U32:
  JumpTarget(pc, Cd.Out.count(Cd.Exp.need(x, True{}, t, r1)), Cd.Out.count(r1))


def JumpTarget.need(pc: U32, x: Nt.Exp, t: Nat, +r1: Cd.Out) -> U32:
  JumpTarget(pc, Cd.Out.count(Cd.Exp.need(x, False{}, t, r1)), Cd.Out.count(r1))


def JumpTarget.count(pc: U32, tr: Cd.Out, p12: Cd.Out) -> U32:
  JumpTarget(pc, Cd.Out.count(tr), Cd.Out.count(p12))


def jump.refl(+pc: U32, +c: U32) -> {JumpTarget(pc, c, c) == pc : U32}:
  +t1: Gr.G = Gr.G.s{Gr.G.v{1n}, Gr.G.v{1n}}
  %Equal.sym(U32, U32.shln(U32.sub(c, c), 2n), U32.add(U32.add(U32.sub(c, c), U32.sub(c, c)), U32.add(U32.sub(c, c), U32.sub(c, c))), u32.shln2.add(U32.sub(c, c))) :
    {U32.add(pc, _) == pc : U32}
  Gr.eq([], [pc, c],
    Gr.G.a{Gr.G.v{0n}, Gr.G.a{Gr.G.a{t1, t1}, Gr.G.a{t1, t1}}},
    Gr.G.v{0n}, {==})

def jump.step(+pc: U32, +cnt: U32, +k: U32) -> {JumpTarget(U32.add(pc, 4), cnt, k) == JumpTarget(pc, U32.inc(cnt), k) : U32}:
  +t2: Gr.G = Gr.G.s{Gr.G.v{1n}, Gr.G.v{2n}}
  +t1: Gr.G = Gr.G.s{Gr.G.a{Gr.G.v{1n}, Gr.G.k{1}}, Gr.G.v{2n}}
  +d1 = U32.sub(cnt, k)
  +d2 = U32.sub(U32.inc(cnt), k)
  %Equal.sym(U32, U32.shln(d1, 2n), add.of2(d1), u32.shln2.add(d1)) :
    {U32.add(U32.add(pc, 4), _) == U32.add(pc, U32.shln(d2, 2n)) : U32}
  %Equal.sym(U32, U32.shln(d2, 2n), add.of2(d2), u32.shln2.add(d2)) :
    {U32.add(U32.add(pc, 4), add.of2(d1)) == U32.add(pc, _) : U32}
  %Equal.sym(U32, U32.inc(cnt), U32.add(cnt, 1), Equal.sym(U32, U32.add(cnt, 1), U32.inc(cnt), U321.add.one(cnt))) :
    {U32.add(U32.add(pc, 4), add.of2(d1)) == U32.add(pc, U32.add(U32.add(U32.sub(_, k), U32.sub(_, k)), U32.add(U32.sub(_, k), U32.sub(_, k)))) : U32}
  Gr.eq([], [pc, cnt, k],
    Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.k{4}}, Gr.G.a{Gr.G.a{t2, t2}, Gr.G.a{t2, t2}}},
    Gr.G.a{Gr.G.v{0n}, Gr.G.a{Gr.G.a{t1, t1}, Gr.G.a{t1, t1}}},
    {==})

def jump.inc.self(+pc: U32, +cnt: U32) -> {U32.add(pc, 4) == JumpTarget(pc, U32.inc(cnt), cnt) : U32}:
  %jump.refl(U32.add(pc, 4), cnt) : {_ == JumpTarget(pc, U32.inc(cnt), cnt) : U32}
  jump.step(pc, cnt, cnt)

def jump.trans(+pc: U32, +a: U32, +b: U32, +c: U32) -> {JumpTarget(JumpTarget(pc, a, b), b, c) == JumpTarget(pc, a, c) : U32}:
  +t3: Gr.G = Gr.G.s{Gr.G.v{1n}, Gr.G.v{3n}}
  +t2: Gr.G = Gr.G.s{Gr.G.v{2n}, Gr.G.v{3n}}
  +t1: Gr.G = Gr.G.s{Gr.G.v{1n}, Gr.G.v{2n}}
  +d1 = U32.sub(a, b)
  +d2 = U32.sub(b, c)
  +d3 = U32.sub(a, c)
  %Equal.sym(U32, U32.shln(d1, 2n), add.of2(d1), u32.shln2.add(d1)) :
    {U32.add(U32.add(pc, _), U32.shln(d2, 2n)) == U32.add(pc, U32.shln(d3, 2n)) : U32}
  %Equal.sym(U32, U32.shln(d2, 2n), add.of2(d2), u32.shln2.add(d2)) :
    {U32.add(U32.add(pc, add.of2(d1)), _) == U32.add(pc, U32.shln(d3, 2n)) : U32}
  %Equal.sym(U32, U32.shln(d3, 2n), add.of2(d3), u32.shln2.add(d3)) :
    {U32.add(U32.add(pc, add.of2(d1)), add.of2(d2)) == U32.add(pc, _) : U32}
  Gr.eq([], [pc, a, b, c],
    Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.a{Gr.G.a{t1, t1}, Gr.G.a{t1, t1}}},
      Gr.G.a{Gr.G.a{t2, t2}, Gr.G.a{t2, t2}}},
    Gr.G.a{Gr.G.v{0n}, Gr.G.a{Gr.G.a{t3, t3}, Gr.G.a{t3, t3}}},
    {==})

def number.k(n: Re.Nums, +x: U32) -> {Re.Number(n, Cd.Word32.k{x}) == x : U32}:
  match n:
    case Re.Nums{_, _}:
      {==}

def jump.far(+n: Re.Nums, +pc: U32, +k: U32, +r: Cd.Out) ->
  {U32.add(pc, Re.Number(n, Cd.Far(k, r))) == JumpTarget(pc, U32.inc(Cd.Out.count(r)), k) : U32}:
  +t1 = Cd.Out.count(r)
  %Equal.sym(U32, Re.Number(n, Cd.Word32.k{U32.shln(U32.sub(U32.inc(t1), k), 2n)}), U32.shln(U32.sub(U32.inc(t1), k), 2n),
    number.k(n, U32.shln(U32.sub(U32.inc(t1), k), 2n))) :
    {U32.add(pc, _) == JumpTarget(pc, U32.inc(t1), k) : U32}
  {==}

def out.count.ins(r: Cd.Out, +i: Cd.Instr) -> {Cd.Out.count(Cd.Out.ins(r, i)) == U32.inc(Cd.Out.count(r)) : U32}:
  match r:
    case Cd.Out{_, _, _}:
      {==}

def out.xs.ins(r: Cd.Out, +i: Cd.Instr) -> {Out.xs(Cd.Out.ins(r, i)) == Con{i, Out.xs(r)} : List<&2, Cd.Instr>}:
  match r:
    case Cd.Out{_, _, _}:
      {==}

def out.xs.uses(r: Cd.Out, +d: Nat) -> {Out.xs(Cd.Out.uses(r, d)) == Out.xs(r) : List<&2, Cd.Instr>}:
  match r:
    case Cd.Out{_, _, _}:
      {==}

# Block suffix witness: peels Bl.Block(Out.xs(o), ...) down to Bl.Block(Out.xs(r), ...)
def Peel(+o: Cd.Out, +r: Cd.Out) -> Type:
  @+n: Re.Nums -> @+m: Mm.Buffers -> @+pc: U32 -> @+kc: U32 ->
    Bl.Block(Out.xs(o), n, m, pc, kc) ->
    Sigma<&2, &2, U32, kc2 => Bl.Block(Out.xs(r), n, m, JumpTarget.count(pc, o, r), kc2)>

def peel.ins(r: Cd.Out, i: Cd.Instr) -> Peel(Cd.Out.ins(r, i), r):
  match r i:
    case Cd.Out{+cnt, _, +xs} Cd.Instr{+o, +x, +y, +e, +d}:
      +n => +m => +pc => +kc => hb => {\{Tuple: _ => \{Tuple: _ => hr => (+at = U32.sub(kc, pc); +mx = Cd.Ref.mode(x, at); +my = Cd.Ref.mode(y, U32.add(at, Cd.Mode.size(mx))); (U32.add(kc, Bl.Mode.consts(mx, my)), (%jump.inc.self(pc, cnt) : Bl.Block(xs, n, m, _, U32.add(kc, Bl.Mode.consts(mx, my))); hr))); \{}}; \{}} : @hb2: Bl.Block(Con{Cd.Instr{o, x, y, e, d}, xs}, n, m, pc, kc) -> Sigma<&2, &2, U32, kc2 => Bl.Block(xs, n, m, JumpTarget(pc, U32.inc(cnt), cnt), kc2)>}(hb)

def peel.trans(+a: Cd.Out, +b: Cd.Out, +c: Cd.Out, pa: Peel(a, b), pb: Peel(b, c)) -> Peel(a, c):
  +n => +m => +pc => kc => hb => (+t1 = JumpTarget.count(pc, a, b); {\{Tuple: kc1 => hb1 => {\{Tuple: +kc22 => hb2 => (kc22, (%jump.trans(pc, Cd.Out.count(a), Cd.Out.count(b), Cd.Out.count(c)) : Bl.Block(Out.xs(c), n, m, _, kc22); hb2)); \{}} : @r22: Sigma<&2, &2, U32, kc23 => Bl.Block(Out.xs(c), n, m, JumpTarget(t1, Cd.Out.count(b), Cd.Out.count(c)), kc23)> -> Sigma<&2, &2, U32, kc23 => Bl.Block(Out.xs(c), n, m, JumpTarget.count(pc, a, c), kc23)>}(pb(n)(m)(t1)(kc1)(hb1)); \{}} : @r12: Sigma<&2, &2, U32, kc12 => Bl.Block(Out.xs(b), n, m, t1, kc12)> -> Sigma<&2, &2, U32, kc2 => Bl.Block(Out.xs(c), n, m, JumpTarget.count(pc, a, c), kc2)>}(pa(n)(m)(pc)(kc)(hb)))

def peel.on(ms: List<&2, Mk.Mark>, +z: Cd.Out) -> Peel(Mk.Marks.on(ms, z), z):
  match ms:
    case Nil{}:
      n => m => +pc => +kc => hb => (kc, (%Equal.sym(U32, JumpTarget(pc, Cd.Out.count(z), Cd.Out.count(z)), pc, jump.refl(pc, Cd.Out.count(z))) : Bl.Block(Out.xs(z), n, m, _, kc); hb))
    case Con{Mk.Mark.ins{+i}, +rest}:
      peel.trans(Cd.Out.ins(Mk.Marks.on(rest, z), i), Mk.Marks.on(rest, z), z, peel.ins(Mk.Marks.on(rest, z), i), peel.on(rest, z))
    case Con{Mk.Mark.uses{+d}, +rest}:
      peel.trans(Cd.Out.uses(Mk.Marks.on(rest, z), d), Mk.Marks.on(rest, z), z, {\{Cd.Out: +cnt => _ => xs => (n2 => m2 => +pc2 => +kc2 => hb2 => (kc2, (%Equal.sym(U32, JumpTarget(pc2, cnt, cnt), pc2, jump.refl(pc2, cnt)) : Bl.Block(xs, n2, m2, _, kc2); hb2))); \{}} : @o2: Cd.Out -> Peel(Cd.Out.uses(o2, d), o2)}(Mk.Marks.on(rest, z)), peel.on(rest, z))

def peel.of(+z: Cd.Out, +o: Cd.Out, m: Mk.Made(z, o)) -> Peel(o, z):
  match m:
    case Tuple{+ms, +e}:
      %e : Peel(_, z)
      peel.on(ms, z)

def peel.put(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Nat, +r: Cd.Out) -> Peel(Cd.Put(o, x, y, d, r), r):
  peel.ins(r, Te2.Instr.k(o, x, y, d))

def peel.give(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Nat, +r: Cd.Out) -> Peel(Cd.Give(o, x, y, d, r), r):
  peel.of(r, Cd.Give(o, x, y, d, r), Mk.give(r, o, x, y, d, r, Mk.refl(r)))

def peel.test(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +k: U32, +r: Cd.Out) -> Peel(Cd.Test(o, x, y, k, r), r):
  peel.ins(r, Cd.Instr{o, x, y, 0, Cd.Far(k, r)})

def peel.go(+k: U32, +r: Cd.Out) -> Peel(Cd.Go(k, r), r):
  peel.of(r, Cd.Go(k, r), Mk.go(r, k, r, Mk.refl(r)))

def peel.calc(+c: Cd.Calc, +d: Nat, +r: Cd.Out) -> Peel(Cd.Calc.put(c, d, r), r):
  peel.of(r, Cd.Calc.put(c, d, r), Mk.calc(r, c, d, r, Mk.refl(r)))

def peel.steps(+ss: List<&2, Cd.Step>, +h: U32, +k: U32, +r: Cd.Out) -> Peel(Cd.Steps.put(ss, h, k, r), r):
  peel.of(r, Cd.Steps.put(ss, h, k, r), Mk.steps(r, ss, h, k, r, Mk.refl(r)))

def peel.exp(+e: Nt.Exp, +d: Nat, +t: Nat, +r: Cd.Out) -> Peel(Cd.Exp.put(e, d, t, r), r):
  peel.of(r, Cd.Exp.put(e, d, t, r), Mk.exp(r, e, d, t, r, Mk.refl(r)))

# Nat.max and Out.top monotonicity
# --------------------------------

def out.top.ins(r: Cd.Out, +i: Cd.Instr) -> {Out.top(Cd.Out.ins(r, i)) == Out.top(r) : Nat}:
  match r:
    case Cd.Out{_, _, _}:
      {==}

def out.top.uses(r: Cd.Out, +d: Nat) -> K.P2(Li.Le(1n+d, Out.top(Cd.Out.uses(r, d))), Li.Le(Out.top(r), Out.top(Cd.Out.uses(r, d)))):
  match r:
    case Cd.Out{_, +tp, _}:
      (A1.max.l(1n+d, tp), A1.max.r(1n+d, tp))

def out.top.le.on(ms: List<&2, Mk.Mark>, +z: Cd.Out) -> Li.Le(Out.top(z), Out.top(Mk.Marks.on(ms, z))):
  match ms:
    case Nil{}:
      K.le.refl(Out.top(z))
    case Con{Mk.Mark.ins{+i}, +rest}:
      {\{Cd.Out: _ => _ => _ => h2 => h2; \{}} : @r2: Cd.Out -> @h2: le.top(z, r2) -> Li.Le(Out.top(z), Out.top(Cd.Out.ins(r2, i)))}(Mk.Marks.on(rest, z), out.top.le.on(rest, z))
    case Con{Mk.Mark.uses{+d}, +rest}:
      +t1 = Mk.Marks.on(rest, z)
      K.le.trans(Out.top(z), Out.top(t1), Out.top(Cd.Out.uses(t1, d)), out.top.le.on(rest, z), K.p2.snd(Li.Le(1n+d, Out.top(Cd.Out.uses(t1, d))), Li.Le(Out.top(t1), Out.top(Cd.Out.uses(t1, d))), out.top.uses(t1, d)))

def out.top.le.of(+z: Cd.Out, +o: Cd.Out, m: Mk.Made(z, o)) -> Li.Le(Out.top(z), Out.top(o)):
  match m:
    case Tuple{+ms, +e}:
      %e : Li.Le(Out.top(z), Out.top(_))
      out.top.le.on(ms, z)

def out.top.give(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Nat, +r: Cd.Out) ->
  K.P2(Li.Le(1n+d, Out.top(Cd.Give(o, x, y, d, r))), Li.Le(Out.top(r), Out.top(Cd.Give(o, x, y, d, r)))):
  +p = Cd.Put(o, x, y, d, r)
  -t1 = Cd.Out.uses(p, d)
  +u = out.top.uses(p, d)
  +h1 = K.p2.fst(Li.Le(1n+d, Out.top(t1)), Li.Le(Out.top(p), Out.top(t1)), u)
  +h2 = K.p2.snd(Li.Le(1n+d, Out.top(t1)), Li.Le(Out.top(p), Out.top(t1)), u)
  (h1, (%out.top.ins(r, Te2.Instr.k(o, x, y, d)) : Li.Le(_, Out.top(t1)); h2))

def out.top.calc(c: Cd.Calc, +d: Nat, +r: Cd.Out) ->
  K.P2(Li.Le(1n+d, Out.top(Cd.Calc.put(c, d, r))), Li.Le(Out.top(r), Out.top(Cd.Calc.put(c, d, r)))):
  match c:
    case Cd.Calc{+o, +x, +y}:
      out.top.give(o, x, y, d, r)
    case Cd.Calc.two{+o, +x, +y, +p, +z}:
      +r1 = Cd.Give(p, Cd.Ref.local{d}, z, d, r)
      +t1 = Cd.Give(o, x, y, d, r1)
      +g1 = out.top.give(o, x, y, d, r1)
      +g2 = out.top.give(p, Cd.Ref.local{d}, z, d, r)
      +h1 = K.p2.fst(Li.Le(1n+d, Out.top(t1)), Li.Le(Out.top(r1), Out.top(t1)), g1)
      +h2 = K.p2.snd(Li.Le(1n+d, Out.top(t1)), Li.Le(Out.top(r1), Out.top(t1)), g1)
      +h3 = snd.Le(d, r1, r, g2)
      (h1, K.le.trans(Out.top(r), Out.top(r1), Out.top(t1), h3, h2))

def out.top.load(+x: Cd.Ref, +i: Nat, +d: Nat, +r: Cd.Out) ->
  K.P2(Li.Le(1n+d, Out.top(Cd.Load.put(x, i, d, r))), Li.Le(Out.top(r), Out.top(Cd.Load.put(x, i, d, r)))):
  out.top.give(Ma.Op.load{}, x, Cd.Num(i), d, r)

def out.top.field.sp(+s0: Nt.Special, +i: Nat, +x: Cd.Ref, +d: Nat, +r: Cd.Out) ->
  K.P2(Li.Le(1n+d, Out.top(Te.Test.kind(x, i, d, r, s0))),
       Li.Le(Out.top(r), Out.top(Te.Test.kind(x, i, d, r, s0)))):
  +cell = Cd.Load.put(x, i, d, r)
  +g = Cd.Go(Cd.Out.count(r), cell)
  +cp = Cd.Calc.put(Cd.Special.field(s0, i, x), d, g)
  -t1 = Te2.Test.kind(x, cell, cp)
  +ins : Cd.Instr = Te.Instr.kind(x, cell, cp)
  +gc = out.top.calc(Cd.Special.field(s0, i, x), d, g)
  +gl = out.top.load(x, i, d, r)
  +hc1 = fst.top(d, cp, g, gc)
  +hc2 = snd.Le(d, cp, g, gc)
  +hl2 = snd.Le(d, cell, r, gl)
  +et : {Out.top(t1) == Out.top(cp) : Nat} = out.top.ins(cp, ins)
  +eg : {Out.top(g) == Out.top(cell) : Nat} = out.top.ins(cell, Te.Instr.go(r, cell))
  ((%Equal.sym(Nat, Out.top(t1), Out.top(cp), et) : Li.Le(1n+d, _); hc1),
   (%Equal.sym(Nat, Out.top(t1), Out.top(cp), et) : Li.Le(Out.top(r), _);
    K.le.trans(Out.top(r), Out.top(g), Out.top(cp), (%Equal.sym(Nat, Out.top(g), Out.top(cell), eg) : Li.Le(Out.top(r), _); hl2), hc2)))

def out.top.field(s: Nt.Special, +i: Nat, +x: Cd.Ref, +d: Nat, +r: Cd.Out) ->
  K.P2(Li.Le(1n+d, Out.top(Cd.Field.put(s, i, x, d, r))), Li.Le(Out.top(r), Out.top(Cd.Field.put(s, i, x, d, r)))):
  match s:
    case Nt.Special.none{}:
      out.top.load(x, i, d, r)
    case Nt.Special.zero{}:
      out.top.field.sp(s, i, x, d, r)
    case Nt.Special.succ{}:
      out.top.field.sp(s, i, x, d, r)
    case Nt.Special.wnil{}:
      out.top.field.sp(s, i, x, d, r)
    case Nt.Special.wcon{}:
      out.top.field.sp(s, i, x, d, r)
    case Nt.Special.u32{}:
      out.top.field.sp(s, i, x, d, r)

def out.top.steps(ss: List<&2, Cd.Step>, +h: U32, +k: U32, +r: Cd.Out) ->
  {Out.top(Cd.Steps.put(ss, h, k, r)) == Out.top(r) : Nat}:
  match ss:
    case Nil{}:
      {==}
    case Con{Cd.Step.need{+o, +x, +y}, +rest}:
      +rs = Cd.Steps.put(rest, h, k, r)
      %out.top.steps(rest, h, k, r) : {Out.top(Cd.Test(o, x, y, k, rs)) == _ : Nat}
      out.top.ins(rs, Cd.Instr{o, x, y, 0, Cd.Far(k, rs)})
    case Con{Cd.Step.hit{+o, +x, +y}, +rest}:
      +rs = Cd.Steps.put(rest, h, k, r)
      %out.top.steps(rest, h, k, r) : {Out.top(Cd.Test(Ma.Op.no{o}, x, y, h, rs)) == _ : Nat}
      out.top.ins(rs, Cd.Instr{Ma.Op.no{o}, x, y, 0, Cd.Far(h, rs)})

def out.top.pick(b: Bool, +a: Cd.Out, +c: Cd.Out, +d: Nat, +r: Cd.Out,
  ha: K.P2(Li.Le(1n+d, Out.top(a)), Li.Le(Out.top(r), Out.top(a))),
  hc: K.P2(Li.Le(1n+d, Out.top(c)), Li.Le(Out.top(r), Out.top(c)))) ->
  K.P2(Li.Le(1n+d, Out.top(Bool.pick(Cd.Out, b, a, c))), Li.Le(Out.top(r), Out.top(Bool.pick(Cd.Out, b, a, c)))):
  match b:
    case True{}:
      ha
    case False{}:
      hc

def out.top.need.if(b: Bool, +e: Nt.Exp, +t: Nat, +p: Cd.Out, +d: Nat, +r: Cd.Out,
  hp: K.P2(Li.Le(1n+d, Out.top(p)), Li.Le(Out.top(r), Out.top(p))),
  he: K.P2(Li.Le(1n+t, top.put(e, t, p)), Li.Le(Out.top(p), top.put(e, t, p)))) ->
  K.P2(Li.Le(1n+d, Out.top(Bool.pick(Cd.Out, b, p, Cd.Exp.put(e, t, t, p)))),
       Li.Le(Out.top(r), Out.top(Bool.pick(Cd.Out, b, p, Cd.Exp.put(e, t, t, p))))):
  match b hp he:
    case True{} hp0 _:
      hp0
    case False{} Tuple{hp1, hp2} Tuple{_, +he2}:
      (K.le.trans(1n+d, Out.top(p), top.put(e, t, p), hp1, he2),
       K.le.trans(Out.top(r), Out.top(p), top.put(e, t, p), hp2, he2))

def out.top.exp(e: Nt.Exp, +d: Nat, +t: Nat, +r: Cd.Out) ->
  K.P2(Li.Le(1n+d, Out.top(Cd.Exp.put(e, d, t, r))), Li.Le(Out.top(r), Out.top(Cd.Exp.put(e, d, t, r)))):
  match e:
    case Nt.Exp.loc{+i}:
      out.top.give(Ma.Op.move{}, Cd.Ref.local{i}, Cd.Ref.any{}, d, r)
    case Nt.Exp.imm{+w}:
      out.top.give(Ma.Op.move{}, Cd.Wd.ref(w), Cd.Ref.any{}, d, r)
    case Nt.Exp.reg{+i}:
      out.top.give(Ma.Op.move{}, Te.reg.of2(i), Cd.Ref.any{}, d, r)
    case Nt.Exp.load{+x, +i}:
      +b1 = Te2.is_some.of3(e)
      +b2 = Te2.is_some.of4(x)
      +o1 = Te.Give.move(e, t, d, r)
      +o2 = Te.put.ref(x, t, i, d, r)
      +l3 = Cd.Load.put(Cd.Ref.local{t}, i, d, r)
      +o3 = Cd.Exp.put(x, t, t, l3)
      +gl = out.top.load(Cd.Ref.local{t}, i, d, r)
      +hl1 = fst.top(d, l3, r, gl)
      +hl2 = snd.Le(d, l3, r, gl)
      +hx2 = K.p2.snd(Li.Le(1n+t, Out.top(o3)), le.top(l3, o3), out.top.exp(x, t, t, l3))
      out.top.pick(b1, o1, Bool.pick(Cd.Out, b2, o2, o3), d, r,
        out.top.give(Ma.Op.move{}, Cd.Exp.ref(e, True{}, t), Cd.Ref.any{}, d, r),
        out.top.pick(b2, o2, o3, d, r, out.top.load(Cd.Exp.ref(x, False{}, t), i, d, r),
          (K.le.trans(1n+d, Out.top(l3), Out.top(o3), hl1, hx2), K.le.trans(Out.top(r), Out.top(l3), Out.top(o3), hl2, hx2))))
    case Nt.Exp.field{+k, +x, +i}:
      +o = Te.put.of(k, i, x, t, d, r)
      out.top.need.if(Te2.is_some.of4(x), x, t, o, d, r,
        out.top.field(Nt.Special.of(k), i, Cd.Exp.ref(x, False{}, t), d, r),
        out.top.exp(x, t, t, o))
    case Nt.Exp.byte{+x, +y}:
      +u = Cd.Exp.next(x, True{}, t)
      +ok = Cd.Exp.ok2(x, True{}, t)
      +o = Cd.Give(Ma.Op.byte{}, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), d, r)
      +p = Te2.pick.put(y, ok, o, u)
      out.top.need.if(Te2.is_some.of3(x), x, t, p, d, r,
        out.top.need.if(Te2.is_some.of2(y, ok), y, u, o, d, r,
          out.top.give(Ma.Op.byte{}, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), d, r),
          out.top.exp(y, u, u, o)),
        out.top.exp(x, t, t, p))
    case Nt.Exp.op{+op, +x, +y}:
      +u = Cd.Exp.next(x, True{}, t)
      +ok = Cd.Exp.ok2(x, True{}, t)
      +q = Cd.Calc.put(Te.calc.ref(op, x, t, y, ok, u), d, r)
      +p = Te2.pick.put(y, ok, q, u)
      out.top.need.if(Te2.is_some.of3(x), x, t, p, d, r,
        out.top.need.if(Te2.is_some.of2(y, ok), y, u, q, d, r,
          out.top.calc(Te.calc.ref(op, x, t, y, ok, u), d, r),
          out.top.exp(y, u, u, q)),
        out.top.exp(x, t, t, p))
    case Nt.Exp.if{+op, +x, +y, +a, +b}:
      +u = Cd.Exp.next(x, True{}, t)
      +ok = Cd.Exp.ok2(x, True{}, t)
      +m0 = Cd.Exp.put(b, d, t, r)
      +g0 = Cd.Go(Cd.Out.count(r), m0)
      +h0 = Cd.Exp.put(a, d, t, g0)
      +q = Te2.put.steps(op, x, t, y, ok, u, h0, m0)
      +p = Te2.pick.put(y, ok, q, u)
      +hm2 = K.p2.snd(Li.Le(1n+d, Out.top(m0)), le.top(r, m0), out.top.exp(b, d, t, r))
      +eg = out.top.ins(m0, Te.Instr.go(r, m0))
      +gh = out.top.exp(a, d, t, g0)
      +hh1 = fst.top(d, h0, g0, gh)
      +hh2 = snd.Le(d, h0, g0, gh)
      +eq = out.top.steps(Te2.steps.ref(op, x, t, y, ok, u), Cd.Out.count(h0), Cd.Out.count(m0), h0)
      +hq1 = {(%Equal.sym(Nat, Out.top(q), Out.top(h0), eq) : Li.Le(1n+d, _); hh1) : Li.Le(1n+d, Out.top(q))}
      +hq2 = {(%Equal.sym(Nat, Out.top(q), Out.top(h0), eq) : Li.Le(Out.top(r), _); K.le.trans(Out.top(r), Out.top(g0), Out.top(h0), (%Equal.sym(Nat, Out.top(g0), Out.top(m0), eg) : Li.Le(Out.top(r), _); hm2), hh2)) : Li.Le(Out.top(r), Out.top(q))}
      out.top.need.if(Te2.is_some.of3(x), x, t, p, d, r,
        out.top.need.if(Te2.is_some.of2(y, ok), y, u, q, d, r,
          (hq1, hq2),
          out.top.exp(y, u, u, q)),
        out.top.exp(x, t, t, p))

def fst.Le(d: Nat, e: Nt.Exp, t: Nat, r: Cd.Out) -> Li.Le(1n+d, Out.top(Cd.Exp.put(e, d, t, r))):
  K.p2.fst(Li.Le(1n+d, Out.top(Cd.Exp.put(e, d, t, r))), Li.Le(Out.top(r), Out.top(Cd.Exp.put(e, d, t, r))), out.top.exp(e, d, t, r))


# Section 2: Local frame preservation (all Data) and arbitrary local write
# ------------------------------------------------------------------------

def SameSlot(+m: Mm.Buffers, +m2: Mm.Buffers, +b: U32, +i: Nat) -> Data:
  K.P2({Me.Read(m2, b, St.At(i)) == Me.Read(m, b, St.At(i)) : Maybe<&2, U32>},
       {Me.Read(m2, b, U32.add(St.At(i), 1)) == Me.Read(m, b, U32.add(St.At(i), 1)) : Maybe<&2, U32>})

def same_slot.trans(+m: Mm.Buffers, +m1: Mm.Buffers, +m2: Mm.Buffers, +b: U32, +i: Nat,
  s1: SameSlot(m, m1, b, i), s2: SameSlot(m1, m2, b, i)) -> SameSlot(m, m2, b, i):
  (a1, b1) = s1
  (a2, b2) = s2
  (Equal.trans(Maybe<&2, U32>, Me.Read(m2, b, St.At(i)), Me.Read(m1, b, St.At(i)), Me.Read(m, b, St.At(i)), a2, a1),
   (%b1 : {Me.Read(m2, b, U32.add(St.At(i), 1)) == _ : Maybe<&2, U32>}; b2))

# Every local slot k < t in frame fp keeps both 32-bit halves unchanged (pure Data!)
def KeepBelow(t: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +fp: Nat) -> Data:
  match t:
    case 0n:
      Unit
    case 1n+p:
      K.P2(SameSlot(m, m2, 0, Nat.add(p, fp)), KeepBelow(p, m, m2, fp))

# Every local slot k < t with k != d keeps both 32-bit halves unchanged (pure Data!)
def KeepOther(t: Nat, +d: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +fp: Nat) -> Data:
  match t:
    case 0n:
      Unit
    case 1n+p:
      K.P2(Bool.pick(Data, Nat.is_eq(p, d), Unit, SameSlot(m, m2, 0, Nat.add(p, fp))), KeepOther(p, d, m, m2, fp))

# Every register slot 8+i (i < 8) is unchanged (pure Data!)
def SameRegs(+m: Mm.Buffers, +m2: Mm.Buffers) -> Data:
  KeepBelow(8n, m, m2, 8n)

# Every buffer-1 word is unchanged (expression evaluation never writes to heap)
def Same1(+m: Mm.Buffers, +m2: Mm.Buffers) -> Data:
  {Mm.Buffers.at(m2, 1) == Mm.Buffers.at(m, 1) : Maybe<&2, Mm.Buffer>}

def le.ne.lt(a: Nat, b: Nat, hle: Li.Le(a, b), hne: K.No(Nat.is_eq(a, b))) -> Li.Le(1n+a, b):
  match a b hle hne:
    case 0n 0n _ hf:
      K.ft(Li.Le(1n, 0n), hf)
    case 0n 1n+q _ _:
      K.le.of_zero(q)
    case 1n++p 0n h0 _:
      K.ff(Li.Le(2n+p, 0n), h0)
    case 1n+p 1n+q h0 h1:
      le.ne.lt(p, q, h0, h1)

def keep.below.at(t: Nat, +k: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +fp: Nat,
  hlt: Li.Le(1n+k, t), kb: KeepBelow(t, m, m2, fp)) -> SameSlot(m, m2, 0, Nat.add(k, fp)):
  match t hlt kb:
    case 0n h0 _:
      K.ff(SameSlot(m, m2, 0, Nat.add(k, fp)), h0)
    case 1n++p hle Tuple{hp, rest}:
      {\{True: et => (%Equal.sym(Nat, k, p, K.eq.nat(k, p, et)) : SameSlot(m, m2, 0, Nat.add(_, fp)); hp); \{False: ef => keep.below.at(p, k, m, m2, fp, le.ne.lt(k, p, hle, ef), rest); \{}}} : @b2: Bool -> @eb2: {Nat.is_eq(k, p) == b2 : Bool} -> SameSlot(m, m2, 0, Nat.add(k, fp))}(Nat.is_eq(k, p), {==})

def keep.other.at(t: Nat, +k: Nat, +d: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +fp: Nat,
  hlt: Li.Le(1n+k, t), +hne: K.No(Nat.is_eq(k, d)), ko: KeepOther(t, d, m, m2, fp)) ->
  SameSlot(m, m2, 0, Nat.add(k, fp)):
  match t hlt ko:
    case 0n h0 _:
      K.ff(SameSlot(m, m2, 0, Nat.add(k, fp)), h0)
    case 1n++p hle Tuple{hp, rest}:
      {\{True: et => (+ekp = K.eq.nat(k, p, et); +hne_p : K.No(Nat.is_eq(p, d)) = (%ekp : K.No(Nat.is_eq(_, d)); hne); %Equal.sym(Nat, k, p, ekp) : SameSlot(m, m2, 0, Nat.add(_, fp)); %hne_p : Bool.pick(Data, _, Unit, SameSlot(m, m2, 0, Nat.add(p, fp))); hp); \{False: ef => keep.other.at(p, k, d, m, m2, fp, le.ne.lt(k, p, hle, ef), hne, rest); \{}}} : @b2: Bool -> @eb2: {Nat.is_eq(k, p) == b2 : Bool} -> SameSlot(m, m2, 0, Nat.add(k, fp))}(Nat.is_eq(k, p), {==})

def keep.other.slot(b: Bool, +p: Nat, +d: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +fp: Nat,
  eb: {Nat.is_eq(p, d) == b : Bool},
  f: K.No(Nat.is_eq(p, d)) -> SameSlot(m, m2, 0, Nat.add(p, fp))) ->
  Bool.pick(Data, b, Unit, SameSlot(m, m2, 0, Nat.add(p, fp))):
  match b eb:
    case True{} _:
      Unit{}
    case False{} ef:
      f(ef)

def same1.read(+m: Mm.Buffers, +m2: Mm.Buffers, +i: U32, s1: Same1(m, m2)) ->
  {Me.Read(m2, 1, i) == Me.Read(m, 1, i) : Maybe<&2, U32>}:
  Equal.cong(Maybe<&2, Mm.Buffer>, Maybe<&2, U32>, d => Maybe.bind(&2, Mm.Buffer, U32, d, c => Me.Read.of(c, i)),
    Mm.Buffers.at(m2, 1), Mm.Buffers.at(m, 1), s1)

def same1.write(+m: Mm.Buffers, +b: U32, +j: U32, +v: U32, +m2: Mm.Buffers,
  w: {Me.Write(m, b, j, v) == Some{m2} : Maybe<&2, Mm.Buffers>}, +hne: K.No(U32.is_eq(1, b))) -> Same1(m, m2):
  By.maybe(Mm.Buffer, Mm.Buffers.at(m, b), a => @w2: {Maybe.bind(&2, Mm.Buffer, Mm.Buffers, a, d => Me.Write.of(m, b, j, v, d)) == Some{m2} : Maybe<&2, Mm.Buffers>} -> Same1(m, m2), w2 => K.none.some(Mm.Buffers, Same1(m, m2), m2, w2), +d => w2 => {\{Tuple: _ => em => (%em : Same1(m, _); W.with.other(m, b, Te3.with_word.bits(d, j, v), 1, hne)); \{}} : @hm2: K.P2(K.Yes(Me.Has(d, j)), {W.Written(m, b, j, v, d) == m2 : Mm.Buffers}) -> Same1(m, m2)}(W.made(Me.Has(d, j), W.Written(m, b, j, v, d), m2, w2)))(w)

def same1.put(+m: Mm.Buffers, +b: U32, +j: U32, +l0: U32, +h0: U32, +m2: Mm.Buffers,
  p: W.Put(m, b, j, l0, h0, m2), +hne: K.No(U32.is_eq(1, b))) -> Same1(m, m2):
  {\{Tuple: +c => \{Tuple: w1 => w2 => (%same1.write(m, b, j, l0, c, w1, hne) : {Mm.Buffers.at(m2, 1) == _ : Maybe<&2, Mm.Buffer>}; same1.write(c, b, U32.add(j, 1), h0, m2, w2, hne)); \{}}; \{}} : @f2: W.First(m, b, j, l0, h0, m2) -> Same1(m, m2)}(W.first(m, b, j, l0, h0, m2, p))

def same1.low(vs: List<&2, Lo.Low>, +m: Mm.Buffers, +m2: Mm.Buffers, l: Lo.Lows(vs, m, m2)) -> Same1(m, m2):
  match vs l:
    case Nil{} e:
      %e : Same1(m, _)
      {==}
    case Con{Lo.Low{+i, +x}, rest} Tuple{+m1, Tuple{_, Tuple{w, more}}}:
      %same1.write(m, 0, i, x, m1, w, {==}) : {Mm.Buffers.at(m2, 1) == _ : Maybe<&2, Mm.Buffer>}
      same1.low(rest, m1, m2, more)

# Every buffer-2 word is unchanged (expression evaluation never writes to flat arrays)
def Same2(+m: Mm.Buffers, +m2: Mm.Buffers) -> Data:
  {Mm.Buffers.at(m2, 2) == Mm.Buffers.at(m, 2) : Maybe<&2, Mm.Buffer>}

def same2.write(+m: Mm.Buffers, +b: U32, +j: U32, +v: U32, +m2: Mm.Buffers,
  w: {Me.Write(m, b, j, v) == Some{m2} : Maybe<&2, Mm.Buffers>}, +hne: K.No(U32.is_eq(2, b))) -> Same2(m, m2):
  {\{None: w2 => K.none.some(Mm.Buffers, Same2(m, m2), m2, w2); \{Some: +d => w2 => {\{Tuple: _ => em => (%em : Same2(m, _); W.with.other(m, b, Te3.with_word.bits(d, j, v), 2, hne)); \{}} : @hm2: K.P2(K.Yes(Me.Has(d, j)), {W.Written(m, b, j, v, d) == m2 : Mm.Buffers}) -> Same2(m, m2)}(W.made(Me.Has(d, j), W.Written(m, b, j, v, d), m2, w2)); \{}}} : @a2: Maybe<&2, Mm.Buffer> -> @w3: {Maybe.bind(&2, Mm.Buffer, Mm.Buffers, a2, d2 => Me.Write.of(m, b, j, v, d2)) == Some{m2} : Maybe<&2, Mm.Buffers>} -> Same2(m, m2)}(Mm.Buffers.at(m, b), w)

def same2.put(+m: Mm.Buffers, +b: U32, +j: U32, +l0: U32, +h0: U32, +m2: Mm.Buffers,
  p: W.Put(m, b, j, l0, h0, m2), +hne: K.No(U32.is_eq(2, b))) -> Same2(m, m2):
  {\{Tuple: +c => \{Tuple: w1 => w2 => (%same2.write(m, b, j, l0, c, w1, hne) : {Mm.Buffers.at(m2, 2) == _ : Maybe<&2, Mm.Buffer>}; same2.write(c, b, U32.add(j, 1), h0, m2, w2, hne)); \{}}; \{}} : @f2: W.First(m, b, j, l0, h0, m2) -> Same2(m, m2)}(W.first(m, b, j, l0, h0, m2, p))

def same2.low(vs: List<&2, Lo.Low>, +m: Mm.Buffers, +m2: Mm.Buffers, l: Lo.Lows(vs, m, m2)) -> Same2(m, m2):
  match vs l:
    case Nil{} e:
      %e : Same2(m, _)
      {==}
    case Con{Lo.Low{+i, +x}, rest} Tuple{+m1, Tuple{_, Tuple{w, more}}}:
      %same2.write(m, 0, i, x, m1, w, {==}) : {Mm.Buffers.at(m2, 2) == _ : Maybe<&2, Mm.Buffer>}
      same2.low(rest, m1, m2, more)

# Bundled memory preservation: buf 1, buf 2, control word 5, Alt bank, and next call frame Base(1+sp, top)
def NextLen(+sp: Nat, +top: Nat) -> Nat:
  Bool.pick(Nat, Nat.is_lt(1n+sp, 16n), top, 0n)

def SameMem(+sp: Nat, +top: Nat, +bank: Bool, +m: Mm.Buffers, +m2: Mm.Buffers) -> Data:
  K.P2(Same1(m, m2),
    K.P2(Same2(m, m2),
      K.P2({Me.Read(m2, 0, 5) == Me.Read(m, 0, 5) : Maybe<&2, U32>},
        K.P2(KeepBelow(top, m, m2, Fr.Alt(sp, top, bank)),
             KeepBelow(NextLen(sp, top), m, m2, Fr.Base(1n+sp, top))))))

def same_mem.s1(+sp: Nat, +top: Nat, +bank: Bool, +m: Mm.Buffers, +m2: Mm.Buffers,
  sm: SameMem(sp, top, bank, m, m2)) -> Same1(m, m2):
  (s1, _) = sm
  s1

def same_mem.alt(+sp: Nat, +top: Nat, +bank: Bool, +m: Mm.Buffers, +m2: Mm.Buffers,
  sm: SameMem(sp, top, bank, m, m2)) -> KeepBelow(top, m, m2, Fr.Alt(sp, top, bank)):
  (_, (_, (_, (ka, _)))) = sm
  ka

def same_mem.next(+sp: Nat, +top: Nat, +bank: Bool, +m: Mm.Buffers, +m2: Mm.Buffers,
  sm: SameMem(sp, top, bank, m, m2)) -> KeepBelow(NextLen(sp, top), m, m2, Fr.Base(1n+sp, top)):
  (_, (_, (_, (_, kn)))) = sm
  kn

def keep.refl(t: Nat, +m: Mm.Buffers, +fp: Nat) -> KeepBelow(t, m, m, fp):
  match t:
    case 0n:
      Unit{}
    case 1n++p:
      (({==}, {==}), keep.refl(p, m, fp))

def keep.below.mono(t1: Nat, +t2: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +fp: Nat,
  +hle: Li.Le(t1, t2), +kb: KeepBelow(t2, m, m2, fp)) -> KeepBelow(t1, m, m2, fp):
  match t1 hle:
    case 0n _:
      Unit{}
    case 1n++p +hle0:
      (keep.below.at(t2, p, m, m2, fp, hle0, kb),
       keep.below.mono(p, t2, m, m2, fp,
         Li.le([p, t2], [Li.f.P()], Li.V{0n}, Li.V{1n}, (hle0, {==})), kb))

def keep.below.trans(t: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +m2: Mm.Buffers, +fp: Nat,
  k1: KeepBelow(t, m, m1, fp), k2: KeepBelow(t, m1, m2, fp)) -> KeepBelow(t, m, m2, fp):
  match t k1 k2:
    case 0n _ _:
      Unit{}
    case 1n++p Tuple{s1, r1} Tuple{s2, r2}:
      (same_slot.trans(m, m1, m2, 0, Nat.add(p, fp), s1, s2), keep.below.trans(p, m, m1, m2, fp, r1, r2))

def keep.below.to.other(t: Nat, +d: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +fp: Nat,
  kb: KeepBelow(t, m, m2, fp)) -> KeepOther(t, d, m, m2, fp):
  match t kb:
    case 0n _:
      Unit{}
    case 1n++p Tuple{s, r}:
      (keep.other.slot(Nat.is_eq(p, d), p, d, m, m2, fp, {==}, _ => s), keep.below.to.other(p, d, m, m2, fp, r))

def keep.other.to.below(t: Nat, +d: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +fp: Nat,
  +hle: Li.Le(t, d), ko: KeepOther(t, d, m, m2, fp)) -> KeepBelow(t, m, m2, fp):
  match t hle ko:
    case 0n _ _:
      Unit{}
    case 1n++p +hle0 Tuple{hp, r}:
      +hne = K.lt.ne(p, d, K.le.lt(p, d, hle0))
      ((%hne : Bool.pick(Data, _, Unit, SameSlot(m, m2, 0, Nat.add(p, fp))); hp),
       keep.other.to.below(p, d, m, m2, fp,
         Li.le([p, d], [Li.f.P()], Li.V{0n}, Li.V{1n}, (hle0, {==})), r))

def keep.other.mono(t1: Nat, +t2: Nat, +d: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +fp: Nat,
  +hle: Li.Le(t1, t2), +ko: KeepOther(t2, d, m, m2, fp)) -> KeepOther(t1, d, m, m2, fp):
  match t1 hle:
    case 0n _:
      Unit{}
    case 1n++p +hle0:
      (keep.other.slot(Nat.is_eq(p, d), p, d, m, m2, fp, {==}, hne => keep.other.at(t2, p, d, m, m2, fp, hle0, hne, ko)),
       keep.other.mono(p, t2, d, m, m2, fp,
         Li.le([p, t2], [Li.f.P()], Li.V{0n}, Li.V{1n}, (hle0, {==})), ko))

def keep.other.trans(t: Nat, +d: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +m2: Mm.Buffers, +fp: Nat,
  k1: KeepOther(t, d, m, m1, fp), k2: KeepOther(t, d, m1, m2, fp)) -> KeepOther(t, d, m, m2, fp):
  match t k1 k2:
    case 0n _ _:
      Unit{}
    case 1n++p Tuple{s1, r1} Tuple{s2, r2}:
      ({\{True: _ => _ => Unit{}; \{False: a1 => a2 => same_slot.trans(m, m1, m2, 0, Nat.add(p, fp), a1, a2); \{}}} : @b2: Bool -> @s12: Bool.pick(Data, b2, Unit, SameSlot(m, m1, 0, Nat.add(p, fp))) -> @s22: Bool.pick(Data, b2, Unit, SameSlot(m1, m2, 0, Nat.add(p, fp))) -> Bool.pick(Data, b2, Unit, SameSlot(m, m2, 0, Nat.add(p, fp)))}(Nat.is_eq(p, d), s1, s2), keep.other.trans(p, d, m, m1, m2, fp, r1, r2))

def same_regs.refl(+m: Mm.Buffers) -> SameRegs(m, m):
  keep.refl(8n, m, 8n)

def same_regs.trans(+m: Mm.Buffers, +m1: Mm.Buffers, +m2: Mm.Buffers, r1: SameRegs(m, m1), r2: SameRegs(m1, m2)) -> SameRegs(m, m2):
  keep.below.trans(8n, m, m1, m2, 8n, r1, r2)

def same_regs.low.go(t: Nat, +vs: List<&2, Lo.Low>, +m: Mm.Buffers, +m2: Mm.Buffers, +l: Lo.Lows(vs, m, m2), +ht: Li.Le(t, 8n)) ->
  KeepBelow(t, m, m2, 8n):
  match t ht:
    case 0n _:
      Unit{}
    case 1n++i +hi:
      +hfit = N.fits.le(31n, Nat.add(i, 8n), 16n, Li.le([i], [Li.f.P13()], Li.P{Li.V{0n}, Li.C{8n}}, Li.C{16n}, (hi, {==})), {==})
      +hge6 = Li.le([i], [], Li.C{6n}, Li.P{Li.V{0n}, Li.C{8n}}, {==})
      ((Lo.other(vs, m, m2, 0, St.At(Nat.add(i, 8n)), l, St.at.far.lo(Nat.add(i, 8n), hfit, hge6)),
        Lo.other(vs, m, m2, 0, U32.add(St.At(Nat.add(i, 8n)), 1), l, St.at.far.hi(Nat.add(i, 8n), hfit, hge6))),
       same_regs.low.go(i, vs, m, m2, l, Li.le([i], [Li.f.P13()], Li.V{0n}, Li.C{8n}, (hi, {==}))))

def same_regs.low(+vs: List<&2, Lo.Low>, +m: Mm.Buffers, +m2: Mm.Buffers, +l: Lo.Lows(vs, m, m2)) -> SameRegs(m, m2):
  same_regs.low.go(8n, vs, m, m2, l, {==})

def same_regs.put.local.go(t: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +k: Nat, +l0: U32, +h0: U32,
  +p: W.Put(m, 0, St.At(k), l0, h0, m2), +hk: K.Yes(N.fits(31n, k)), +hge64: Li.Le(64n, k), +ht: Li.Le(t, 8n)) ->
  KeepBelow(t, m, m2, 8n):
  match t ht:
    case 0n _:
      Unit{}
    case 1n++i +hi:
      +r = Nat.add(i, 8n)
      +hfit = N.fits.le(31n, r, 16n, Li.le([i], [Li.f.P13()], Li.P{Li.V{0n}, Li.C{8n}}, Li.C{16n}, (hi, {==})), {==})
      +hlt = Li.le([i, k], [Li.f.P13(), Li.F{Li.C{64n}, Li.V{1n}}], Li.P{Li.C{1n}, Li.P{Li.V{0n}, Li.C{8n}}}, Li.V{1n}, (hi, (hge64, {==})))
      +hne = K.lt.ne(r, k, K.le.lt(r, k, hlt))
      ((W.puts.other(m, 0, St.At(k), l0, h0, m2, 0, St.At(r), p, St.apart.at.ll(0, k, r, hk, hfit, hne), St.apart.at.hl(0, k, r, hk, hfit)),
        W.puts.other(m, 0, St.At(k), l0, h0, m2, 0, U32.add(St.At(r), 1), p, St.apart.at.lh(0, k, r, hk, hfit), St.apart.at.hh(0, k, r, hk, hfit, hne))),
       same_regs.put.local.go(i, m, m2, k, l0, h0, p, hk, hge64, Li.le([i], [Li.f.P13()], Li.V{0n}, Li.C{8n}, (hi, {==}))))

def keep.low.go(t: Nat, +vs: List<&2, Lo.Low>, +m: Mm.Buffers, +m2: Mm.Buffers, +sp: Nat, +top: Nat, +bank: Bool,
  +l: Lo.Lows(vs, m, m2), +hr: Fr.Room(m, top), +hsp: Li.Le(1n+sp, 16n), +ht: Li.Le(t, top)) ->
  KeepBelow(t, m, m2, Fr.Fp(sp, top, bank)):
  match t ht:
    case 0n _:
      Unit{}
    case 1n++k +hk:
      +fp = Fr.Fp(sp, top, bank)
      +hlt = {(%K.add.comm(fp, k) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, k, hsp, hk)) : Li.Le(1n+Nat.add(k, fp), Fr.Frame.end(top))}
      +hfit = Fr.room.fits(m, top, Nat.add(k, fp), hr, hlt)
      +hge6 = Li.le([k, fp], [Li.F{Li.C{64n}, Li.V{1n}}], Li.C{6n}, Li.P{Li.V{0n}, Li.V{1n}}, (Fr.fp.ge64(sp, top, bank), {==}))
      ((Lo.other(vs, m, m2, 0, St.At(Nat.add(k, fp)), l, St.at.far.lo(Nat.add(k, fp), hfit, hge6)),
        Lo.other(vs, m, m2, 0, U32.add(St.At(Nat.add(k, fp)), 1), l, St.at.far.hi(Nat.add(k, fp), hfit, hge6))),
       keep.low.go(k, vs, m, m2, sp, top, bank, l, hr, hsp, Li.le([k, top], [Li.f.P()], Li.V{0n}, Li.V{1n}, (hk, {==}))))

def keep.low(+vs: List<&2, Lo.Low>, +m: Mm.Buffers, +m2: Mm.Buffers, +sp: Nat, +top: Nat, +bank: Bool,
  +l: Lo.Lows(vs, m, m2), +hr: Fr.Room(m, top), +hsp: Li.Le(1n+sp, 16n)) -> KeepBelow(top, m, m2, Fr.Fp(sp, top, bank)):
  keep.low.go(top, vs, m, m2, sp, top, bank, l, hr, hsp, K.le.refl(top))

def eq.add.r(a: Nat, b: Nat, +c: Nat) -> {Nat.is_eq(Nat.add(a, c), Nat.add(b, c)) == Nat.is_eq(a, b) : Bool}:
  match a b:
    case 0n 0n:
      K.eq.refl(c)
    case 0n 1n++q:
      K.lt.ne(c, 1n+Nat.add(q, c), K.le.lt(c, 1n+Nat.add(q, c), Li.le([q, c], [], Li.P{Li.C{1n}, Li.V{1n}}, Li.p.C(), {==})))
    case 1n++p 0n:
      %K.lt.ne(c, 1n+Nat.add(p, c), K.le.lt(c, 1n+Nat.add(p, c), Li.le([p, c], [], Li.P{Li.C{1n}, Li.V{1n}}, Li.p.C(), {==}))) : {Nat.is_eq(1n+Nat.add(p, c), c) == _ : Bool}
      Q.neq.sym(1n+Nat.add(p, c), c)
    case 1n+p 1n+q:
      eq.add.r(p, q, c)

def keep.put.other.go(t: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +sp: Nat, +top: Nat, +bank: Bool, +d: Nat, +rl: U32, +rh: U32,
  +p: W.Put(m, 0, St.At(Nat.add(d, Fr.Fp(sp, top, bank))), rl, rh, m2),
  +hr: Fr.Room(m, top), +hsp: Li.Le(1n+sp, 16n), +hfd: K.Yes(N.fits(31n, Nat.add(d, Fr.Fp(sp, top, bank)))), +ht: Li.Le(t, top)) ->
  KeepOther(t, d, m, m2, Fr.Fp(sp, top, bank)):
  match t ht:
    case 0n _:
      Unit{}
    case 1n++k +hk:
      +fp = Fr.Fp(sp, top, bank)
      (keep.other.slot(Nat.is_eq(k, d), k, d, m, m2, fp, {==}, +hne =>
        +hk_end = {(%K.add.comm(fp, k) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, k, hsp, hk)) : Li.Le(1n+Nat.add(k, fp), Fr.Frame.end(top))}
        +hfk = Fr.room.fits(m, top, Nat.add(k, fp), hr, hk_end)
        +hne2 = Equal.trans(Bool, Nat.is_eq(Nat.add(k, fp), Nat.add(d, fp)), Nat.is_eq(k, d), False{}, eq.add.r(k, d, fp), hne)
        (W.puts.other(m, 0, St.At(Nat.add(d, fp)), rl, rh, m2, 0, St.At(Nat.add(k, fp)), p,
          St.apart.at.ll(0, Nat.add(d, fp), Nat.add(k, fp), hfd, hfk, hne2), St.apart.at.hl(0, Nat.add(d, fp), Nat.add(k, fp), hfd, hfk)),
         W.puts.other(m, 0, St.At(Nat.add(d, fp)), rl, rh, m2, 0, U32.add(St.At(Nat.add(k, fp)), 1), p,
          St.apart.at.lh(0, Nat.add(d, fp), Nat.add(k, fp), hfd, hfk), St.apart.at.hh(0, Nat.add(d, fp), Nat.add(k, fp), hfd, hfk, hne2)))),
       keep.put.other.go(k, m, m2, sp, top, bank, d, rl, rh, p, hr, hsp, hfd, Li.le([k, top], [Li.f.P()], Li.V{0n}, Li.V{1n}, (hk, {==}))))

def same_mem.refl(+sp: Nat, +top: Nat, +bank: Bool, +m: Mm.Buffers) -> SameMem(sp, top, bank, m, m):
  ({==}, ({==}, ({==}, (keep.refl(top, m, Fr.Alt(sp, top, bank)), keep.refl(NextLen(sp, top), m, Fr.Base(1n+sp, top))))))

def same_mem.trans(+sp: Nat, +top: Nat, +bank: Bool, +m: Mm.Buffers, +m1: Mm.Buffers, +m2: Mm.Buffers,
  a: SameMem(sp, top, bank, m, m1), b: SameMem(sp, top, bank, m1, m2)) -> SameMem(sp, top, bank, m, m2):
  (s1_1, (s2_1, (r5_1, (ka_1, kn_1)))) = a
  (s1_2, (s2_2, (r5_2, (ka_2, kn_2)))) = b
  (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 1), Mm.Buffers.at(m1, 1), Mm.Buffers.at(m, 1), s1_2, s1_1),
   (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 2), Mm.Buffers.at(m1, 2), Mm.Buffers.at(m, 2), s2_2, s2_1),
    (Equal.trans(Maybe<&2, U32>, Me.Read(m2, 0, 5), Me.Read(m1, 0, 5), Me.Read(m, 0, 5), r5_2, r5_1),
     (keep.below.trans(top, m, m1, m2, Fr.Alt(sp, top, bank), ka_1, ka_2),
      keep.below.trans(NextLen(sp, top), m, m1, m2, Fr.Base(1n+sp, top), kn_1, kn_2)))))

def alt.eq.fp.not(+sp: Nat, +top: Nat, bank: Bool) -> {Fr.Fp(sp, top, Bool.not(bank)) == Fr.Alt(sp, top, bank) : Nat}:
  match bank:
    case False{}:
      {==}
    case True{}:
      {==}

def lt16.le(k: Nat, h: K.Yes(Nat.is_lt(k, 16n))) -> Li.Le(1n+k, 16n):
  K.lt.le(k, 16n, h)

def keep.alt.put.go(t: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +sp: Nat, +top: Nat, +bank: Bool, +d: Nat, +rl: U32, +rh: U32,
  +p: W.Put(m, 0, St.At(Nat.add(d, Fr.Fp(sp, top, bank))), rl, rh, m2),
  +hr: Fr.Room(m, top), +hsp: Li.Le(1n+sp, 16n), +hd: Li.Le(1n+d, top),
  +hfd: K.Yes(N.fits(31n, Nat.add(d, Fr.Fp(sp, top, bank)))), +ht: Li.Le(t, top)) ->
  KeepBelow(t, m, m2, Fr.Alt(sp, top, bank)):
  match t ht:
    case 0n _:
      Unit{}
    case 1n++k +hk:
      +fp = Fr.Fp(sp, top, bank)
      +alt = Fr.Alt(sp, top, bank)
      +hk_end : Li.Le(1n+Nat.add(k, alt), Fr.Frame.end(top)) =
        (%alt.eq.fp.not(sp, top, bank) : Li.Le(1n+Nat.add(k, _), Fr.Frame.end(top));
         %K.add.comm(Fr.Fp(sp, top, Bool.not(bank)), k) : Li.Le(1n+_, Fr.Frame.end(top));
         Fr.local.lt.end(sp, top, Bool.not(bank), k, hsp, hk))
      +hfk = Fr.room.fits(m, top, Nat.add(k, alt), hr, hk_end)
      +hne = By.bool(bank, bank2 => K.No(Nat.is_eq(Nat.add(k, Fr.Alt(sp, top, bank2)), Nat.add(d, Fr.Fp(sp, top, bank2)))), (+hlt = K.le.lt(Nat.add(k, Fr.Base(sp, top)), Nat.add(d, Nat.add(Fr.Base(sp, top), top)), Li.le([d, k, top, Fr.Base(sp, top)], [Li.f.P6()], Li.P{Li.C{1n}, Li.P{Li.V{1n}, Li.V{3n}}}, Li.P{Li.V{0n}, Li.P{Li.V{3n}, Li.V{2n}}}, (hk, {==}))); K.lt.ne(Nat.add(k, Fr.Base(sp, top)), Nat.add(d, Nat.add(Fr.Base(sp, top), top)), hlt)), (+hlt = K.le.lt(Nat.add(d, Fr.Base(sp, top)), Nat.add(k, Nat.add(Fr.Base(sp, top), top)), Li.le([d, k, top, Fr.Base(sp, top)], [Li.f.P8()], Li.P{Li.C{1n}, Li.P{Li.V{0n}, Li.V{3n}}}, Li.P{Li.V{1n}, Li.P{Li.V{3n}, Li.V{2n}}}, (hd, {==}))); (%K.lt.ne(Nat.add(d, Fr.Base(sp, top)), Nat.add(k, Nat.add(Fr.Base(sp, top), top)), hlt) : {Nat.is_eq(Nat.add(k, Nat.add(Fr.Base(sp, top), top)), Nat.add(d, Fr.Base(sp, top))) == _ : Bool}; Q.neq.sym(Nat.add(k, Nat.add(Fr.Base(sp, top), top)), Nat.add(d, Fr.Base(sp, top))))))
      ((W.puts.other(m, 0, St.At(Nat.add(d, fp)), rl, rh, m2, 0, St.At(Nat.add(k, alt)), p,
         St.apart.at.ll(0, Nat.add(d, fp), Nat.add(k, alt), hfd, hfk, hne), St.apart.at.hl(0, Nat.add(d, fp), Nat.add(k, alt), hfd, hfk)),
        W.puts.other(m, 0, St.At(Nat.add(d, fp)), rl, rh, m2, 0, U32.add(St.At(Nat.add(k, alt)), 1), p,
         St.apart.at.lh(0, Nat.add(d, fp), Nat.add(k, alt), hfd, hfk), St.apart.at.hh(0, Nat.add(d, fp), Nat.add(k, alt), hfd, hfk, hne))),
       keep.alt.put.go(k, m, m2, sp, top, bank, d, rl, rh, p, hr, hsp, hd, hfd,
         Li.le([k, top], [Li.f.P()], Li.V{0n}, Li.V{1n}, (hk, {==}))))

def keep.next.put.go(t: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +sp: Nat, +top: Nat, +bank: Bool, +d: Nat, +rl: U32, +rh: U32,
  +p: W.Put(m, 0, St.At(Nat.add(d, Fr.Fp(sp, top, bank))), rl, rh, m2),
  +hr: Fr.Room(m, top), +hsp2: Li.Le(1n+(1n+sp), 16n), +hd: Li.Le(1n+d, top),
  +hfd: K.Yes(N.fits(31n, Nat.add(d, Fr.Fp(sp, top, bank)))), +ht: Li.Le(t, top)) ->
  KeepBelow(t, m, m2, Fr.Base(1n+sp, top)):
  match t ht:
    case 0n _:
      Unit{}
    case 1n++k +hk:
      +t2: Li.E = Li.P{Li.C{64n}, Li.P{Li.P{Li.V{1n}, Li.V{1n}}, Li.V{2n}}}
      -t1 = Nat.is_eq(Nat.add(k, Fr.Base(1n+sp, top)), Nat.add(d, Fr.Fp(sp, top, bank)))
      +fp = Fr.Fp(sp, top, bank)
      +nb = Fr.Base(1n+sp, top)
      +hk_end : Li.Le(1n+Nat.add(k, nb), Fr.Frame.end(top)) =
        (%K.add.comm(nb, k) : Li.Le(1n+_, Fr.Frame.end(top));
         Fr.local.lt.end(1n+sp, top, False{}, k, hsp2, hk))
      +hfk = Fr.room.fits(m, top, Nat.add(k, nb), hr, hk_end)
      +hne = {(+h1 = By.bool(bank, bank2 => Li.Le(1n+Nat.add(d, Fr.Fp(sp, top, bank2)), Fr.Base(1n+sp, top)), (%Equal.sym(Nat, Nat.double(top), Nat.add(top, top), Q.twice(top)) : Li.Le(1n+Nat.add(d, Nat.add(Fr.Base(sp, top), top)), Nat.add(64n, Nat.add(_, Nat.mul(sp, Nat.double(top))))); Li.le([d, top, Nat.mul(sp, Nat.double(top))], [Li.f.P()], Li.P{Li.C{1n}, Li.P{Li.V{0n}, Li.P{Li.P{Li.C{64n}, Li.V{2n}}, Li.V{1n}}}}, t2, (hd, {==}))), (%Equal.sym(Nat, Nat.double(top), Nat.add(top, top), Q.twice(top)) : Li.Le(1n+Nat.add(d, Fr.Base(sp, top)), Nat.add(64n, Nat.add(_, Nat.mul(sp, Nat.double(top))))); Li.le([d, top, Nat.mul(sp, Nat.double(top))], [Li.f.P()], Li.P{Li.C{1n}, Li.P{Li.V{0n}, Li.P{Li.C{64n}, Li.V{2n}}}}, t2, (hd, {==})))); +hlt = K.le.lt(Nat.add(d, Fr.Fp(sp, top, bank)), Nat.add(k, Fr.Base(1n+sp, top)), Li.le([Nat.add(d, Fr.Fp(sp, top, bank)), Fr.Base(1n+sp, top), k], [Li.f.P()], Li.P{Li.C{1n}, Li.V{0n}}, Li.P{Li.V{2n}, Li.V{1n}}, (h1, {==}))); (%K.lt.ne(Nat.add(d, Fr.Fp(sp, top, bank)), Nat.add(k, Fr.Base(1n+sp, top)), hlt) : {t1 == _ : Bool}; Q.neq.sym(Nat.add(k, Fr.Base(1n+sp, top)), Nat.add(d, Fr.Fp(sp, top, bank))))) : K.No(t1)}
      ((W.puts.other(m, 0, St.At(Nat.add(d, fp)), rl, rh, m2, 0, St.At(Nat.add(k, nb)), p,
         St.apart.at.ll(0, Nat.add(d, fp), Nat.add(k, nb), hfd, hfk, hne), St.apart.at.hl(0, Nat.add(d, fp), Nat.add(k, nb), hfd, hfk)),
        W.puts.other(m, 0, St.At(Nat.add(d, fp)), rl, rh, m2, 0, U32.add(St.At(Nat.add(k, nb)), 1), p,
         St.apart.at.lh(0, Nat.add(d, fp), Nat.add(k, nb), hfd, hfk), St.apart.at.hh(0, Nat.add(d, fp), Nat.add(k, nb), hfd, hfk, hne))),
       keep.next.put.go(k, m, m2, sp, top, bank, d, rl, rh, p, hr, hsp2, hd, hfd,
         Li.le([k, top], [Li.f.P()], Li.V{0n}, Li.V{1n}, (hk, {==}))))

def read5.put.ctl(+m: Mm.Buffers, +k: Nat, +l0: U32, +h0: U32, +m2: Mm.Buffers,
  +p: W.Put(m, 0, St.At(k), l0, h0, m2), +hk: K.Yes(N.fits(31n, k)), +hge: Li.Le(6n, k)) ->
  {Me.Read(m2, 0, 5) == Me.Read(m, 0, 5) : Maybe<&2, U32>}:
  +ne2 = K.lt.ne(2n, k, K.le.lt(2n, k, Li.le([k], [Li.F{Li.C{6n}, Li.V{0n}}], Li.C{3n}, Li.V{0n}, (hge, {==}))))
  W.puts.other(m, 0, St.At(k), l0, h0, m2, 0, 5, p, St.apart.at.lh(0, k, 2n, hk, {==}), St.apart.at.hh(0, k, 2n, hk, {==}, ne2))

def WokeCalm5(-c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  -gs: List<&2, Maybe<&2, Nat>>, -xs: Md.Bytes(), -qs: Md.Bytes(), -most: U32) -> Data:
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 => Sigma<&2, &2, List<&2, Lo.Low>, ws =>
    Sigma<&2, &2, U32, left => Sigma<&2, &2, Nat, b => Sigma<&2, &2, List<&2, Nat>, ts =>
      K.P2(L.Le(k, 1n), K.P2(Lo.Lows(ws, m, m2), K.P2(Aw.Calm(m2, two),
        K.P2({Me.Read(m2, 0, 5) == Me.Read(m, 0, 5) : Maybe<&2, U32>},
          Aw.Up(Md.Steps(k, c, most), m2, left, pc, fp, alt, sp, two, acc, b, Md.Rest{ts, gs, xs, qs})))))>>>>>>

# Preserving Me.Read(m, 0, 5) unconditionally across Aw.wake
def read5.keeps(+m: Mm.Buffers, +m5: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32,
  l: Lo.Lows(Ov.Keeps(pc, fp, alt, sp, acc), m, m5)) -> {Me.Read(m5, 0, 5) == Me.Read(m, 0, 5) : Maybe<&2, U32>}:
  (+m1, (_, (w1, (+m2, (_, (w2, (+m3, (_, (w3, (+m4, (_, (w4, (+m6, (_, (w5, e))))))))))))))) = l
  %e : {Me.Read(_, 0, 5) == Me.Read(m, 0, 5) : Maybe<&2, U32>}
  Equal.trans(Maybe<&2, U32>, Me.Read(m6, 0, 5), Me.Read(m4, 0, 5), Me.Read(m, 0, 5), W.other(m4, 0, 10, acc, m6, 0, 5, w5, {==}),
    Equal.trans(Maybe<&2, U32>, Me.Read(m4, 0, 5), Me.Read(m3, 0, 5), Me.Read(m, 0, 5), W.other(m3, 0, 9, sp, m4, 0, 5, w4, {==}),
      Equal.trans(Maybe<&2, U32>, Me.Read(m3, 0, 5), Me.Read(m2, 0, 5), Me.Read(m, 0, 5), W.other(m2, 0, 8, alt, m3, 0, 5, w3, {==}),
        Equal.trans(Maybe<&2, U32>, Me.Read(m2, 0, 5), Me.Read(m1, 0, 5), Me.Read(m, 0, 5), W.other(m1, 0, 7, fp, m2, 0, 5, w2, {==}),
          W.other(m, 0, 6, pc, m1, 0, 5, w1, {==})))))

def read5.given(+m: Mm.Buffers, +t: Nat, +g: Lo.Big(m)) -> {Me.Read(Md.Ready(m, t), 0, 5) == Me.Read(m, 0, 5) : Maybe<&2, U32>}:
  +m1 = Sv.Spirv.with_control(m, 0, 0)
  +w1 = Lo.wrote(m, 0, 0, g, {==})
  +g1 = Lo.big.move(m, m1, g, W.size(m, 0, 0, 0, m1, 0, w1))
  +w2 = Lo.wrote(m1, 2, U32.from_nat(t), g1, {==})
  Equal.trans(Maybe<&2, U32>, Me.Read(Md.Ready(m, t), 0, 5), Me.Read(m1, 0, 5), Me.Read(m, 0, 5),
    W.other(m1, 0, 2, U32.from_nat(t), Md.Ready(m, t), 0, 5, w2, {==}),
    W.other(m, 0, 0, 0, m1, 0, 5, w1, {==}))

def idle_s5.of(+c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +ts: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +a: U32, +n: U32, +g: Lo.Big(m), nz: Ov.Yes(U32.is_ne(fp, 0)), one: Ov.Reads(m, 0, 1, 0), r4: Ov.Reads(m, 3, 4, two),
  +m5: Mm.Buffers, e: {Md.Step(c, most) == Md.Serve(0, m5, a, n, Md.Rest{ts, gs, xs, qs}, most) : Md.Cfg},
  k: Ov.Kept(m5, pc, fp, alt, sp, acc), +l: Lo.Lows(Ov.Keeps(pc, fp, alt, sp, acc), m, m5)) ->
  WokeCalm5(c, m, pc, fp, alt, sp, two, acc, gs, xs, qs, most):
  +t = Sv.Spirv.turn(ts)
  +g5 = Lo.big.move(m, m5, g, Lo.size(Ov.Keeps(pc, fp, alt, sp, acc), m, m5, 0, l))
  +lr = Ov.ready(m5, t, g5)
  +lall = Lo.join(Ov.Keeps(pc, fp, alt, sp, acc), Ov.Given(t), m, m5, Md.Ready(m5, t), l, lr)
  +m_r = Md.Ready(m5, t)
  +g_r = Lo.big.move(m5, m_r, g5, Lo.size(Ov.Given(t), m5, m_r, 0, lr))
  +one5 = Ov.low(m, m5, pc, fp, alt, sp, acc, 1, 0, l, {==}, one)
  +r4_5 = Equal.trans(Maybe<&2, U32>, Me.Read(m5, 3, 4), Me.Read(m, 3, 4), Some{two},
    Lo.other(Ov.Keeps(pc, fp, alt, sp, acc), m, m5, 3, 4, l, {==}), r4)
  +r0_r = Ov.stays(Sv.Spirv.with_control(m5, 0, 0), 2, U32.from_nat(t), m_r, 0, 0,
    Lo.wrote(Sv.Spirv.with_control(m5, 0, 0), 2, U32.from_nat(t), Lo.big.move(m5, Sv.Spirv.with_control(m5, 0, 0), g5, W.size(m5, 0, 0, 0, Sv.Spirv.with_control(m5, 0, 0), 0, Lo.wrote(m5, 0, 0, g5, {==}))), {==}),
    {==}, W.there(m5, 0, 0, 0, Sv.Spirv.with_control(m5, 0, 0), Lo.wrote(m5, 0, 0, g5, {==})))
  +one_r = Ov.after(m5, t, 1, 0, g5, {==}, {==}, one5)
  +r4_r = Equal.trans(Maybe<&2, U32>, Me.Read(m_r, 3, 4), Me.Read(m5, 3, 4), Some{two}, Lo.other(Ov.Given(t), m5, m_r, 3, 4, lr, {==}), r4_5)
  +er5 = Equal.trans(Maybe<&2, U32>, Me.Read(m_r, 0, 5), Me.Read(m5, 0, 5), Me.Read(m, 0, 5),
    read5.given(m5, t, g5), read5.keeps(m, m5, pc, fp, alt, sp, acc, l))
  (1n, (m_r, (List.append(&2, Lo.Low, Ov.Keeps(pc, fp, alt, sp, acc), Ov.Given(t)), (U32.from_nat(t), (1n+t, (Sv.Spirv.rest(Nat, ts),
    ({==}, (lall, ((g_r, (r0_r, (one_r, r4_r))), (er5,
      (Aw.kept.move(Md.Step(c, most), Md.Next(m5, Md.Rest{ts, gs, xs, qs}), Ov.Again(m5, t, pc, fp, alt, sp, two, acc), 1n+t, Ov.Later(ts, gs, xs, qs), e,
        Ov.next(m5, ts, gs, xs, qs, pc, fp, alt, sp, two, acc, g5, nz, one5, r4_5, k)), Na.bits.le(t))))))))))))

def idle_s5.in(+c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +ts: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +a: U32, +n: U32, +g: Lo.Big(m), nz: Ov.Yes(U32.is_ne(fp, 0)), one: Ov.Reads(m, 0, 1, 0), r4: Ov.Reads(m, 3, 4, two),
  h: Ac.Served(c, m, pc, fp, alt, sp, acc, Md.Rest{ts, gs, xs, qs}, most, 0, a, n)) ->
  WokeCalm5(c, m, pc, fp, alt, sp, two, acc, gs, xs, qs, most):
  (+m5, (e, (k, l))) = h
  idle_s5.of(c, m, pc, fp, alt, sp, two, acc, ts, gs, xs, qs, most, a, n, g, nz, one, r4, m5, e, k, l)

def idle_s5.at(+c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +left: U32, +b: Nat,
  +ts: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +g: Lo.Big(m), nz: Ov.Yes(U32.is_ne(fp, 0)), st: Ov.Reads(m, 0, 0, 0), one: Ov.Reads(m, 0, 1, 0), r4: Ov.Reads(m, 3, 4, two),
  l: Lv.Live(c, T.Kept{0, left, pc, fp, alt, sp, two, acc, m}, b, Md.Rest{ts, gs, xs, qs}),
  h3: Sigma<&2, &2, U32, x => Ov.Reads(m, 0, 3, x)>, h4: Sigma<&2, &2, U32, x => Ov.Reads(m, 0, 4, x)>) ->
  WokeCalm5(c, m, pc, fp, alt, sp, two, acc, gs, xs, qs, most):
  (+a, i) = h3
  (+n, j) = h4
  idle_s5.in(c, m, pc, fp, alt, sp, two, acc, ts, gs, xs, qs, most, a, n, g, nz, one, r4,
    Ac.over(c, m, left, pc, fp, alt, sp, two, acc, b, Md.Rest{ts, gs, xs, qs}, most, 0, a, n, g, l, st, i, j))

def wake.same5.of(up: Bool, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +left: U32, +b: Nat,
  +ts: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +g: Lo.Big(m), st: Ov.Reads(m, 0, 0, 0), one: Ov.Reads(m, 0, 1, 0), r4: Ov.Reads(m, 3, 4, two), nz: Ov.Yes(U32.is_ne(fp, 0)),
  l: Lv.Live(c, T.Kept{Bool.pick(U32, up, 1, 0), left, pc, fp, alt, sp, two, acc, m}, b, Md.Rest{ts, gs, xs, qs}),
  h: Bool.pick(Data, up, L.Le(1n+U32.to_nat(left), b), Unit)) ->
  WokeCalm5(c, m, pc, fp, alt, sp, two, acc, gs, xs, qs, most):
  match up l h:
    case True{} l0 h0:
      (0n, (m, (Nil{}, (left, (b, (ts, ({==}, ({==}, ((g, (st, (one, r4))), ({==}, (l0, h0)))))))))))
    case False{} l0 _:
      idle_s5.at(c, m, pc, fp, alt, sp, two, acc, left, b, ts, gs, xs, qs, most, g, nz, st, one, r4, l0,
        Aw.word(m, 3, g, {==}), Aw.word(m, 4, g, {==}))

def wake.same5(+c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  calm: Aw.Calm(m, two), nz: Ov.Yes(U32.is_ne(fp, 0)),
  at: Aw.At(c, m, pc, fp, alt, sp, two, acc, gs, xs, qs)) ->
  WokeCalm5(c, m, pc, fp, alt, sp, two, acc, gs, xs, qs, most):
  (g, (st, (one, r4))) = calm
  (+up, (+left, (+b, (+ts, (l, h))))) = at
  wake.same5.of(up, c, m, pc, fp, alt, sp, two, acc, left, b, ts, gs, xs, qs, most, g, st, one, r4, nz, l, h)

def same_mem.low(+vs: List<&2, Lo.Low>, +m: Mm.Buffers, +m2: Mm.Buffers, +sp: Nat, +top: Nat, +bank: Bool,
  +l: Lo.Lows(vs, m, m2), +er5: {Me.Read(m2, 0, 5) == Me.Read(m, 0, 5) : Maybe<&2, U32>},
  +hr: Fr.Room(m, top), +hsp: Li.Le(1n+sp, 16n)) -> SameMem(sp, top, bank, m, m2):
  (same1.low(vs, m, m2, l),
   (same2.low(vs, m, m2, l),
    (er5,
     ((%alt.eq.fp.not(sp, top, bank) : KeepBelow(top, m, m2, _); keep.low(vs, m, m2, sp, top, Bool.not(bank), l, hr, hsp)),
      {\{False: _ => Unit{}; \{True: eb0 => keep.low(vs, m, m2, 1n+sp, top, False{}, l, hr, lt16.le(1n+sp, eb0)); \{}}} : @b2: Bool -> @eb2: {Nat.is_lt(1n+sp, 16n) == b2 : Bool} -> KeepBelow(Bool.pick(Nat, b2, top, 0n), m, m2, Fr.Base(1n+sp, top))}(Nat.is_lt(1n+sp, 16n), {==})))))

def holds.same_slot(+m: Mm.Buffers, +m2: Mm.Buffers, +b: U32, +i: Nat, +lo: U32, +hi: U32,
  ss: SameSlot(m, m2, b, i), h: W.Holds(m, b, St.At(i), lo, hi)) -> W.Holds(m2, b, St.At(i), lo, hi):
  (a, c) = ss
  (x, y) = h
  (Equal.trans(Maybe<&2, U32>, Me.Read(m2, b, St.At(i)), Me.Read(m, b, St.At(i)), Some{lo}, a, x),
   (%y : {Me.Read(m2, b, U32.add(St.At(i), 1)) == _ : Maybe<&2, U32>}; c))

# Section 3: Operand representation, instruction decoding, and Exp.place/Exp.ref (Goal #1)
# ----------------------------------------------------------------------------------------

# A Ref r matches machine halves (lo, hi) in buffers m with frame pointer fp (pc-independent!)
def RefMatch(r: Cd.Ref, +n: Re.Nums, +m: Mm.Buffers, +fp: Nat, +lo: U32, +hi: U32) -> Data:
  match r:
    case Cd.Ref.local{i}:
      W.Holds(m, 0, St.At(Nat.add(i, fp)), lo, hi)
    case Cd.Ref.const{wl, wh}:
      K.P2({lo == Re.Number(n, wl) : U32}, {hi == Re.Number(n, wh) : U32})
    case Cd.Ref.cell{j, i}:
      Sigma<&2, &2, U32, p =>
        K.P2(K.Yes(Nat.is_lt(i, 1000n)),
          K.P2(F.At(m, 0, St.At(Nat.add(j, fp)), p),
            O.Two(m, 1, O.add.Left2(p, i), lo, hi)))>
    case Cd.Ref.reg{ridx}:
      Sigma<&2, &2, Nat, k =>
        K.P2({ridx == U32.add(8, U32.from_nat(k)) : U32},
          K.P2(Li.Le(1n+k, 8n), W.Holds(m, 0, St.At(Nat.add(k, 8n)), lo, hi)))>
    case Cd.Ref.any{}:
      Unit

# Upper bound on any local index referenced by r
def RefBound(r: Cd.Ref, +b: Nat) -> Data:
  match r:
    case Cd.Ref.local{i}:
      Li.Le(1n+i, b)
    case Cd.Ref.cell{j, _}:
      Li.Le(1n+j, b)
    case Cd.Ref.const{_, _}:
      Unit
    case Cd.Ref.reg{_}:
      Unit
    case Cd.Ref.any{}:
      Unit

def RefBound.of2(rf: Cd.Ref, vs: List<&2, Nt.Wd>) -> Data:
  RefBound(rf, List.length(&2, Nt.Wd, vs))


# r never reads any local slot (const, reg, or any)
def RefNoLocal(r: Cd.Ref) -> Data:
  match r:
    case Cd.Ref.const{_, _}:
      Unit
    case Cd.Ref.reg{_}:
      Unit
    case Cd.Ref.any{}:
      Unit
    case _:
      Empty

# Compatibility of two operands' cell field-indices (allows at most one cell, or identical index i < 1000)
def Compat(x: Cd.Ref, y: Cd.Ref) -> Data:
  match x y:
    case Cd.Ref.cell{_, +i} Cd.Ref.cell{_, +j}:
      K.P2({i == j : Nat}, K.Yes(Nat.is_lt(i, 1000n)))
    case Cd.Ref.cell{_, +i} _:
      K.Yes(Nat.is_lt(i, 1000n))
    case _ Cd.Ref.cell{_, +j}:
      K.Yes(Nat.is_lt(j, 1000n))
    case _ _:
      Unit

# Extra-field equality requirement for cell operands
def CellE(r: Cd.Ref, +e: U32) -> Data:
  match r:
    case Cd.Ref.cell{_, i}:
      {e == U32.from_nat(i) : U32}
    case _:
      Unit

# For non-any refs, the decoded halves equal (lo, hi); for Ref.any{}, they are arbitrary
def IsVal(r: Cd.Ref, +lo: U32, +hi: U32, +v1: U32, +v2: U32) -> Data:
  match r:
    case Cd.Ref.any{}:
      Unit
    case _:
      K.P2({v1 == lo : U32}, {v2 == hi : U32})

def NotAny(r: Cd.Ref) -> Data:
  match r:
    case Cd.Ref.any{}:
      Empty
    case _:
      Unit

def ref_bound.mono(r: Cd.Ref, +b1: Nat, +b2: Nat, hle: Li.Le(b1, b2), hb: RefBound(r, b1)) -> RefBound(r, b2):
  match r hb:
    case Cd.Ref.local{i} h0:
      K.le.trans(1n+i, b1, b2, h0, hle)
    case Cd.Ref.cell{j, _} h0:
      K.le.trans(1n+j, b1, b2, h0, hle)
    case Cd.Ref.const{_, _} _:
      Unit{}
    case Cd.Ref.reg{_} _:
      Unit{}
    case Cd.Ref.any{} _:
      Unit{}

def ref.match.keep_below(r: Cd.Ref, +n: Re.Nums, +m: Mm.Buffers, +m2: Mm.Buffers, +fp: Nat, +t: Nat, +lo: U32, +hi: U32,
  +s1: Same1(m, m2), sr: SameRegs(m, m2), kb: KeepBelow(t, m, m2, fp),
  rb: RefBound(r, t), rm: RefMatch(r, n, m, fp, lo, hi)) -> RefMatch(r, n, m2, fp, lo, hi):
  match r rb rm:
    case Cd.Ref.local{+i} +hi0 hh:
      holds.same_slot(m, m2, 0, Nat.add(i, fp), lo, hi, keep.below.at(t, i, m, m2, fp, hi0, kb), hh)
    case Cd.Ref.const{_, _} _ h0:
      h0
    case Cd.Ref.cell{+j, +i} +hj0 Tuple{+p, Tuple{+hlt, Tuple{hp, Tuple{hl, hh}}}}:
      -t1 = St.At(Nat.add(j, fp))
      +ss = keep.below.at(t, j, m, m2, fp, hj0, kb)
      +a = K.p2.fst({Me.Read(m2, 0, t1) == Me.Read(m, 0, t1) : Maybe<&2, U32>},
        {Me.Read(m2, 0, U32.add(t1, 1)) == Me.Read(m, 0, U32.add(t1, 1)) : Maybe<&2, U32>}, ss)
      +addr = O.add.Left2(p, i)
      (p, (hlt, (Equal.trans(Maybe<&2, U32>, Me.Read(m2, 0, t1), Me.Read(m, 0, t1), Some{p}, a, hp),
        (Equal.trans(Maybe<&2, U32>, Me.Read(m2, 1, addr), Me.Read(m, 1, addr), Some{lo}, same1.read(m, m2, addr, s1), hl),
         (%hh : {Me.Read(m2, 1, U32.add(addr, 1)) == _ : Maybe<&2, U32>}; same1.read(m, m2, U32.add(addr, 1), s1))))))
    case Cd.Ref.reg{_} _ Tuple{+k, Tuple{ek, Tuple{+hk, hh}}}:
      (k, (ek, (hk, holds.same_slot(m, m2, 0, Nat.add(k, 8n), lo, hi, keep.below.at(8n, k, m, m2, 8n, hk, sr), hh))))
    case Cd.Ref.any{} _ _:
      Unit{}

def ref.match.low(r: Cd.Ref, +n: Re.Nums, +ws: List<&2, Lo.Low>, +m: Mm.Buffers, +m2: Mm.Buffers,
  +sp: Nat, +top: Nat, +bank: Bool, +lo: U32, +hi: U32,
  +l: Lo.Lows(ws, m, m2), +hr: Fr.Room(m, top), +hsp: Li.Le(1n+sp, 16n),
  rb: RefBound(r, top), rm: RefMatch(r, n, m, Fr.Fp(sp, top, bank), lo, hi)) ->
  RefMatch(r, n, m2, Fr.Fp(sp, top, bank), lo, hi):
  ref.match.keep_below(r, n, m, m2, Fr.Fp(sp, top, bank), top, lo, hi,
    same1.low(ws, m, m2, l), same_regs.low(ws, m, m2, l), keep.low(ws, m, m2, sp, top, bank, l, hr, hsp), rb, rm)

def fits20.lt1000(+i: Nat, hlt: K.Yes(Nat.is_lt(i, 1000n))) ->
  K.Yes(N.fits(20n, U32.to_nat(U32.from_nat(i)))):
  +hle = K.lt.le(i, 1000n, hlt)
  +hf20 = N.fits.le(20n, i, 1000n, Li.le([i], [Li.F{Li.P{Li.C{1n}, Li.V{0n}}, Li.C{1000n}}], Li.V{0n}, Li.C{1000n}, (hle, {==})), {==})
  +hf32 = N.fits.more(20n, 12n, i, hf20)
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(i)), i, U321.to.from(i, hf32)) : K.Yes(N.fits(20n, _))
  hf20

def compat.e(x: Cd.Ref, y: Cd.Ref, +at: U32, +a2: U32, h: Compat(x, y)) ->
  K.Yes(N.fits(20n, U32.to_nat(U32.or(0, U32.or(De.Mode.e(Cd.Ref.mode(x, at)), De.Mode.e(Cd.Ref.mode(y, a2))))))):
  match x y h:
    case Cd.Ref.cell{_, +i} Cd.Ref.cell{_, _} Tuple{+eij, hlt}:
      %eij : K.Yes(N.fits(20n, U32.to_nat(U32.or(0, U32.or(U32.from_nat(i), U32.from_nat(_))))))
      %Equal.sym(U32, U32.or(U32.from_nat(i), U32.from_nat(i)), U32.from_nat(i), Lo1.u32.or.same(U32.from_nat(i))) : K.Yes(N.fits(20n, U32.to_nat(U32.or(0, _))))
      %Equal.sym(U32, U32.or(0, U32.from_nat(i)), U32.from_nat(i), or.of2(i)) : K.Yes(N.fits(20n, U32.to_nat(_)))
      fits20.lt1000(i, hlt)
    case Cd.Ref.cell{_, +i} Cd.Ref.local{_} hlt:
      %Equal.sym(U32, U32.or(U32.from_nat(i), 0), U32.from_nat(i), Zhalf.u32.or.zero(U32.from_nat(i))) : K.Yes(N.fits(20n, U32.to_nat(U32.or(0, _))))
      %Equal.sym(U32, U32.or(0, U32.from_nat(i)), U32.from_nat(i), or.of2(i)) : K.Yes(N.fits(20n, U32.to_nat(_)))
      fits20.lt1000(i, hlt)
    case Cd.Ref.cell{_, +i} Cd.Ref.const{_, _} hlt:
      %Equal.sym(U32, U32.or(U32.from_nat(i), 0), U32.from_nat(i), Zhalf.u32.or.zero(U32.from_nat(i))) : K.Yes(N.fits(20n, U32.to_nat(U32.or(0, _))))
      %Equal.sym(U32, U32.or(0, U32.from_nat(i)), U32.from_nat(i), or.of2(i)) : K.Yes(N.fits(20n, U32.to_nat(_)))
      fits20.lt1000(i, hlt)
    case Cd.Ref.cell{_, +i} Cd.Ref.reg{_} hlt:
      %Equal.sym(U32, U32.or(U32.from_nat(i), 0), U32.from_nat(i), Zhalf.u32.or.zero(U32.from_nat(i))) : K.Yes(N.fits(20n, U32.to_nat(U32.or(0, _))))
      %Equal.sym(U32, U32.or(0, U32.from_nat(i)), U32.from_nat(i), or.of2(i)) : K.Yes(N.fits(20n, U32.to_nat(_)))
      fits20.lt1000(i, hlt)
    case Cd.Ref.cell{_, +i} Cd.Ref.any{} hlt:
      %Equal.sym(U32, U32.or(U32.from_nat(i), 0), U32.from_nat(i), Zhalf.u32.or.zero(U32.from_nat(i))) : K.Yes(N.fits(20n, U32.to_nat(U32.or(0, _))))
      %Equal.sym(U32, U32.or(0, U32.from_nat(i)), U32.from_nat(i), or.of2(i)) : K.Yes(N.fits(20n, U32.to_nat(_)))
      fits20.lt1000(i, hlt)
    case Cd.Ref.local{_} Cd.Ref.cell{_, +j} hlt:
      %Equal.sym(U32, U32.or(0, U32.from_nat(j)), U32.from_nat(j), or.of2(j)) : K.Yes(N.fits(20n, U32.to_nat(U32.or(0, _))))
      %Equal.sym(U32, U32.or(0, U32.from_nat(j)), U32.from_nat(j), or.of2(j)) : K.Yes(N.fits(20n, U32.to_nat(_)))
      fits20.lt1000(j, hlt)
    case Cd.Ref.const{_, _} Cd.Ref.cell{_, +j} hlt:
      %Equal.sym(U32, U32.or(0, U32.from_nat(j)), U32.from_nat(j), or.of2(j)) : K.Yes(N.fits(20n, U32.to_nat(U32.or(0, _))))
      %Equal.sym(U32, U32.or(0, U32.from_nat(j)), U32.from_nat(j), or.of2(j)) : K.Yes(N.fits(20n, U32.to_nat(_)))
      fits20.lt1000(j, hlt)
    case Cd.Ref.reg{_} Cd.Ref.cell{_, +j} hlt:
      %Equal.sym(U32, U32.or(0, U32.from_nat(j)), U32.from_nat(j), or.of2(j)) : K.Yes(N.fits(20n, U32.to_nat(U32.or(0, _))))
      %Equal.sym(U32, U32.or(0, U32.from_nat(j)), U32.from_nat(j), or.of2(j)) : K.Yes(N.fits(20n, U32.to_nat(_)))
      fits20.lt1000(j, hlt)
    case Cd.Ref.any{} Cd.Ref.cell{_, +j} hlt:
      %Equal.sym(U32, U32.or(0, U32.from_nat(j)), U32.from_nat(j), or.of2(j)) : K.Yes(N.fits(20n, U32.to_nat(U32.or(0, _))))
      %Equal.sym(U32, U32.or(0, U32.from_nat(j)), U32.from_nat(j), or.of2(j)) : K.Yes(N.fits(20n, U32.to_nat(_)))
      fits20.lt1000(j, hlt)
    case Cd.Ref.local{_} Cd.Ref.local{_} _:
      {==}
    case Cd.Ref.local{_} Cd.Ref.const{_, _} _:
      {==}
    case Cd.Ref.local{_} Cd.Ref.reg{_} _:
      {==}
    case Cd.Ref.local{_} Cd.Ref.any{} _:
      {==}
    case Cd.Ref.const{_, _} Cd.Ref.local{_} _:
      {==}
    case Cd.Ref.const{_, _} Cd.Ref.const{_, _} _:
      {==}
    case Cd.Ref.const{_, _} Cd.Ref.reg{_} _:
      {==}
    case Cd.Ref.const{_, _} Cd.Ref.any{} _:
      {==}
    case Cd.Ref.reg{_} Cd.Ref.local{_} _:
      {==}
    case Cd.Ref.reg{_} Cd.Ref.const{_, _} _:
      {==}
    case Cd.Ref.reg{_} Cd.Ref.reg{_} _:
      {==}
    case Cd.Ref.reg{_} Cd.Ref.any{} _:
      {==}
    case Cd.Ref.any{} Cd.Ref.local{_} _:
      {==}
    case Cd.Ref.any{} Cd.Ref.const{_, _} _:
      {==}
    case Cd.Ref.any{} Cd.Ref.reg{_} _:
      {==}
    case Cd.Ref.any{} Cd.Ref.any{} _:
      {==}

def compat.ex(x: Cd.Ref, y: Cd.Ref, +at: U32, +a2: U32, h: Compat(x, y)) ->
  CellE(x, U32.or(0, U32.or(De.Mode.e(Cd.Ref.mode(x, at)), De.Mode.e(Cd.Ref.mode(y, a2))))):
  match x y h:
    case Cd.Ref.cell{_, +i} Cd.Ref.cell{_, _} Tuple{+eij, _}:
      %eij : {U32.or(0, U32.or(U32.from_nat(i), U32.from_nat(_))) == U32.from_nat(i) : U32}
      %Lo1.u32.or.same(U32.from_nat(i)) : {U32.or(0, U32.or(U32.from_nat(i), U32.from_nat(i))) == _ : U32}
      Zhalf.u32.zero.or(U32.or(U32.from_nat(i), U32.from_nat(i)))
    case Cd.Ref.cell{_, +i} Cd.Ref.local{_} _:
      %Zhalf.u32.or.zero(U32.from_nat(i)) : {U32.or(0, U32.or(U32.from_nat(i), 0)) == _ : U32}
      Zhalf.u32.zero.or(U32.or(U32.from_nat(i), 0))
    case Cd.Ref.cell{_, +i} Cd.Ref.const{_, _} _:
      %Zhalf.u32.or.zero(U32.from_nat(i)) : {U32.or(0, U32.or(U32.from_nat(i), 0)) == _ : U32}
      Zhalf.u32.zero.or(U32.or(U32.from_nat(i), 0))
    case Cd.Ref.cell{_, +i} Cd.Ref.reg{_} _:
      %Zhalf.u32.or.zero(U32.from_nat(i)) : {U32.or(0, U32.or(U32.from_nat(i), 0)) == _ : U32}
      Zhalf.u32.zero.or(U32.or(U32.from_nat(i), 0))
    case Cd.Ref.cell{_, +i} Cd.Ref.any{} _:
      %Zhalf.u32.or.zero(U32.from_nat(i)) : {U32.or(0, U32.or(U32.from_nat(i), 0)) == _ : U32}
      Zhalf.u32.zero.or(U32.or(U32.from_nat(i), 0))
    case Cd.Ref.local{_} _ _:
      Unit{}
    case Cd.Ref.const{_, _} _ _:
      Unit{}
    case Cd.Ref.reg{_} _ _:
      Unit{}
    case Cd.Ref.any{} _ _:
      Unit{}

def compat.ey(x: Cd.Ref, y: Cd.Ref, +at: U32, +a2: U32, h: Compat(x, y)) ->
  CellE(y, U32.or(0, U32.or(De.Mode.e(Cd.Ref.mode(x, at)), De.Mode.e(Cd.Ref.mode(y, a2))))):
  match x y h:
    case Cd.Ref.cell{_, +i} Cd.Ref.cell{_, _} Tuple{+eij, _}:
      %eij : {U32.or(0, U32.or(U32.from_nat(i), U32.from_nat(_))) == U32.from_nat(_) : U32}
      %Lo1.u32.or.same(U32.from_nat(i)) : {U32.or(0, U32.or(U32.from_nat(i), U32.from_nat(i))) == _ : U32}
      Zhalf.u32.zero.or(U32.or(U32.from_nat(i), U32.from_nat(i)))
    case Cd.Ref.local{_} Cd.Ref.cell{_, +j} _:
      %or.of2(j) : {U32.or(0, U32.or(0, U32.from_nat(j))) == _ : U32}
      Zhalf.u32.zero.or(U32.or(0, U32.from_nat(j)))
    case Cd.Ref.const{_, _} Cd.Ref.cell{_, +j} _:
      %or.of2(j) : {U32.or(0, U32.or(0, U32.from_nat(j))) == _ : U32}
      Zhalf.u32.zero.or(U32.or(0, U32.from_nat(j)))
    case Cd.Ref.reg{_} Cd.Ref.cell{_, +j} _:
      %or.of2(j) : {U32.or(0, U32.or(0, U32.from_nat(j))) == _ : U32}
      Zhalf.u32.zero.or(U32.or(0, U32.from_nat(j)))
    case Cd.Ref.any{} Cd.Ref.cell{_, +j} _:
      %or.of2(j) : {U32.or(0, U32.or(0, U32.from_nat(j))) == _ : U32}
      Zhalf.u32.zero.or(U32.or(0, U32.from_nat(j)))
    case _ Cd.Ref.local{_} _:
      Unit{}
    case _ Cd.Ref.const{_, _} _:
      Unit{}
    case _ Cd.Ref.reg{_} _:
      Unit{}
    case _ Cd.Ref.any{} _:
      Unit{}

def code.head2(ws: List<&2, U32>, +m: Mm.Buffers, +pc: U32, +e: U32, +fp: U32,
  hc: De.Code(ws, m, pc), hlen: {List.length(&2, U32, ws) == 4n : Nat}) ->
  Sigma<&2, &2, U32, w0 => Sigma<&2, &2, U32, w1 => O.Arg(O.Mode.const{}, 0, e, pc, fp, m, w0, w1)>>:
  match ws hc hlen:
    case Con{+w0, Con{+w1, Con{+w2, Con{+w3, Nil{}}}}} hc0 _:
      (w0, (w1, Bl.any.arg(w0, w1, w2, w3, m, e, pc, fp, hc0)))
    case Nil{} _ hl:
      K.ff(Sigma<&2, &2, U32, w0 => Sigma<&2, &2, U32, w1 => O.Arg(O.Mode.const{}, 0, e, pc, fp, m, w0, w1)>>, Equal.cong(Nat, Bool, k => Nat.is_eq(k, 4n), 0n, 4n, hl))
    case Con{_, Nil{}} _ hl:
      K.ff(Sigma<&2, &2, U32, w0 => Sigma<&2, &2, U32, w1 => O.Arg(O.Mode.const{}, 0, e, pc, fp, m, w0, w1)>>, Equal.cong(Nat, Bool, k => Nat.is_eq(k, 4n), 1n, 4n, hl))
    case Con{_, Con{_, Nil{}}} _ hl:
      K.ff(Sigma<&2, &2, U32, w0 => Sigma<&2, &2, U32, w1 => O.Arg(O.Mode.const{}, 0, e, pc, fp, m, w0, w1)>>, Equal.cong(Nat, Bool, k => Nat.is_eq(k, 4n), 2n, 4n, hl))
    case Con{_, Con{_, Con{_, Nil{}}}} _ hl:
      K.ff(Sigma<&2, &2, U32, w0 => Sigma<&2, &2, U32, w1 => O.Arg(O.Mode.const{}, 0, e, pc, fp, m, w0, w1)>>, Equal.cong(Nat, Bool, k => Nat.is_eq(k, 4n), 3n, 4n, hl))
    case Con{_, Con{_, Con{_, Con{_, Con{_, rest}}}}} _ hl:
      K.ff(Sigma<&2, &2, U32, w0 => Sigma<&2, &2, U32, w1 => O.Arg(O.Mode.const{}, 0, e, pc, fp, m, w0, w1)>>, Equal.cong(Nat, Bool, k => Nat.is_eq(k, 4n), 5n+List.length(&2, U32, rest), 4n, hl))

def ref.to.arg(r: Cd.Ref, +at: U32, +e: U32, +pc: U32, +fp: Nat, +kc: U32, +n: Re.Nums, +m: Mm.Buffers,
  +lo: U32, +hi: U32, +rest_k: List<&2, U32>, +ins_ws: List<&2, U32>,
  +eqkc: {U32.add(pc, at) == kc : U32},
  +he_cell: CellE(r, e),
  hc: De.Code(ins_ws, m, pc), hlen: {List.length(&2, U32, ins_ws) == 4n : Nat},
  hk: De.Code(De.Link.words(Cd.Mode.words(Cd.Ref.mode(r, at), Nil{}), n, rest_k), m, kc),
  rm: RefMatch(r, n, m, fp, lo, hi)) ->
  Sigma<&2, &2, O.Mode, mo => Sigma<&2, &2, U32, v1 => Sigma<&2, &2, U32, v2 =>
    K.P2(IsVal(r, lo, hi, v1, v2),
      K.P2({De.Mode.m(Cd.Ref.mode(r, at)) == O.Mode.number(mo) : U32},
        O.Arg(mo, De.Mode.a(Cd.Ref.mode(r, at)), e, pc, U32.from_nat(fp), m, v1, v2)))>>>:
  match r he_cell hk rm:
    case Cd.Ref.local{+i} _ _ hh:
      (O.Mode.local{}, (lo, (hi, (({==}, {==}), ({==}, (%St.at.place(i, fp) : O.Two(m, 0, _, lo, hi); hh))))))
    case Cd.Ref.const{+wl, +wh} _ hk0 Tuple{+el, +eh}:
      (O.Mode.const{}, (lo, (hi, (({==}, {==}), ({==},
        (%Equal.sym(U32, lo, Re.Number(n, wl), el) : O.Arg(O.Mode.const{}, at, e, pc, U32.from_nat(fp), m, _, hi);
         %Equal.sym(U32, hi, Re.Number(n, wh), eh) : O.Arg(O.Mode.const{}, at, e, pc, U32.from_nat(fp), m, Re.Number(n, wl), _);
         Bl.const.arg(wl, wh, rest_k, n, m, at, e, pc, U32.from_nat(fp), kc, eqkc, hk0)))))))
    case Cd.Ref.cell{+j, +i} +he0 _ Tuple{+p, Tuple{_, Tuple{hp, htwo}}}:
      +hp2 : F.At(m, 0, O.Left(Te.add.of7(fp, j), 1n), p) =
        (%St.at.place(fp, j) : F.At(m, 0, _, p); %K.add.comm(j, fp) : F.At(m, 0, St.At(_), p); hp)
      (O.Mode.cell{p}, (lo, (hi, (({==}, {==}), ({==},
        (hp2, (%Equal.sym(U32, e, U32.from_nat(i), he0) : O.Two(m, 1, U32.add(O.Right(p, 2n), O.Left(_, 1n)), lo, hi); htwo)))))))
    case Cd.Ref.reg{+ridx} _ _ Tuple{+k, Tuple{+er, Tuple{_, hh}}}:
      -t2 = U32.add(8, U32.from_nat(k))
      -t1 = U32.from_nat(Nat.add(k, 8n))
      +ea = {(%Equal.sym(U32, U32.from_nat(k), Gr.U(k), N.u32.from(k)) : {U32.add(U32.add(8, _), 0) == t1 : U32};
        %Equal.sym(U32, t1, Gr.U(Nat.add(k, 8n)), N.u32.from(Nat.add(k, 8n))) : {U32.add(U32.add(8, Gr.U(k)), 0) == _ : U32};
        Gr.eq([k], [], Gr.G.a{Gr.G.a{Gr.G.k{8}, Gr.G.n{Li.V{0n}}}, Gr.G.k{0}}, Gr.G.n{Li.P{Li.V{0n}, Li.C{8n}}}, {==})) :
        {U32.add(t2, 0) == t1 : U32}}
      (O.Mode.reg{}, (lo, (hi, (({==}, {==}), ({==},
        (%Equal.sym(U32, ridx, t2, er) : O.Two(m, 0, O.Left(U32.add(_, 0), 1n), lo, hi);
         %Equal.sym(U32, U32.add(t2, 0), t1, ea) : O.Two(m, 0, O.Left(_, 1n), lo, hi); hh))))))
    case Cd.Ref.any{} _ _ _:
      {\{Tuple: w0 => \{Tuple: w1 => ha => (O.Mode.const{}, (w0, (w1, (Unit{}, ({==}, ha))))); \{}}; \{}} : @h2: Sigma<&2, &2, U32, w02 => Sigma<&2, &2, U32, w12 => O.Arg(O.Mode.const{}, 0, e, pc, U32.from_nat(fp), m, w02, w12)>> -> Sigma<&2, &2, O.Mode, mo3 => Sigma<&2, &2, U32, v13 => Sigma<&2, &2, U32, v23 => K.P2(IsVal(Cd.Ref.any{}, lo, hi, v13, v23), K.P2({De.Mode.m(Cd.Ref.mode(Cd.Ref.any{}, at)) == O.Mode.number(mo3) : U32}, O.Arg(mo3, De.Mode.a(Cd.Ref.mode(Cd.Ref.any{}, at)), e, pc, U32.from_nat(fp), m, v13, v23)))>>>}(code.head2(ins_ws, m, pc, e, U32.from_nat(fp), hc, hlen))

def link.mode.split(+x: Cd.Ref, +y: Cd.Ref, +at: U32, +n: Re.Nums, +m: Mm.Buffers, +kc: U32,
  hk: De.Code(De.Link.words(Cd.Mode.words(Cd.Ref.mode(x, at), Cd.Mode.words(Te.mode.mode(y, at, x), Nil{})), n, Nil{}), m, kc)) ->
  K.P2(De.Code(De.Link.words(Cd.Mode.words(Cd.Ref.mode(x, at), Nil{}), n, De.Link.words(Cd.Mode.words(Te.mode.mode(y, at, x), Nil{}), n, Nil{})), m, kc),
       De.Code(De.Link.words(Cd.Mode.words(Te.mode.mode(y, at, x), Nil{}), n, Nil{}), m, U32.add(kc, Cd.Mode.size(Cd.Ref.mode(x, at))))):
  +mx = Cd.Ref.mode(x, at)
  +my = Cd.Ref.mode(y, U32.add(at, Cd.Mode.size(mx)))
  +wx = Cd.Mode.words(mx, Nil{})
  +wy = Cd.Mode.words(my, Nil{})
  +lx = De.Link.words(wx, n, Nil{})
  -t1 = Te.from_nat.of5(lx)
  +ly = De.Link.words(wy, n, Nil{})
  +hk1 : De.Code(De.Link.words(wx, n, ly), m, kc) =
    (%Bl.link.append(wx, wy, n, Nil{}) : De.Code(_, m, kc); %Equal.cong(List<&2, Cd.Word32>, List<&2, U32>, zs => De.Link.words(zs, n, Nil{}), Cd.Mode.words(mx, wy), Te2.append.of4(wx, wy), {\{Cd.Mode: _ => _ => _ => +ks => Equal.sym(List<&2, Cd.Word32>, List.append(&2, Cd.Word32, List.append(&2, Cd.Word32, ks, Nil{}), wy), Te2.append.of4(ks, wy), Equal.cong(List<&2, Cd.Word32>, List<&2, Cd.Word32>, zs2 => Te2.append.of4(zs2, wy), List.append(&2, Cd.Word32, ks, Nil{}), ks, K.app.nil(Cd.Word32, ks))); \{}} : @m2: Cd.Mode -> {Cd.Mode.words(m2, wy) == List.append(&2, Cd.Word32, Cd.Mode.words(m2, Nil{}), wy) : List<&2, Cd.Word32>}}(mx)) : De.Code(_, m, kc); hk)
  +hk2 : De.Code(List.append(&2, U32, lx, ly), m, kc) = (%Bl.link.words.app(wx, n, ly) : De.Code(_, m, kc); hk1)
  +hy0 = K.p2.snd(De.Code(lx, m, kc), De.Code(ly, m, U32.add(kc, t1)), Bl.code.split(lx, ly, m, kc, hk2))
  +elen : {t1 == Cd.Mode.size(mx) : U32} =
    %Zhalf.u32.add.zero(Cd.Mode.size(mx)) : {t1 == _ : U32}
    %La.mode.words.len(x, at, Nil{}) : {t1 == _ : U32}
    %La.link.len.nil(wx, n) : {t1 == U32.from_nat(_) : U32}
    {==}
  (hk1, (%elen : De.Code(ly, m, U32.add(kc, _)); hy0))

# LAW: decode any instruction with e=0 from Bl.Block + RefMatch + Compat into S.Ins
def decode.ins(+op: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Cd.Word32, +rest: List<&2, Cd.Instr>,
  +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: Nat, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +hcomp: Compat(x, y),
  rmx: RefMatch(x, n, m, fp, xl, xh), rmy: RefMatch(y, n, m, fp, yl, yh),
  hb: Bl.Block(Con{Cd.Instr{op, x, y, 0, d}, rest}, n, m, pc, kc)) ->
  Sigma<&2, &2, U32, x1 => Sigma<&2, &2, U32, x2 => Sigma<&2, &2, U32, y1 => Sigma<&2, &2, U32, y2 =>
    K.P2(IsVal(x, xl, xh, x1, x2), K.P2(IsVal(y, yl, yh, y1, y2),
      S.Ins(m, pc, U32.from_nat(fp), Ma.Op.number(op), U32.or(0, De.or.of2(x, kc, pc, y)), Re.Number(n, d), x1, x2, y1, y2)))>>>>:
  (+hc, hb1) = hb
  (hk, _) = hb1
  -t2 = U32.or(0, De.or.of2(x, kc, pc, y))
  +at = U32.sub(kc, pc)
  +mx = Cd.Ref.mode(x, at)
  +t4 = Cd.Mode.size(mx)
  +a2 = U32.add(at, t4)
  +my = Cd.Ref.mode(y, a2)
  +t5 = Cd.Modes.instr(mx, my, Ma.Op.number(op), 0, d, Nil{})
  +t1 = De.Link.words(Cd.Mode.words(my, Nil{}), n, Nil{})
  -t3 = De.Code(De.Link.words(Cd.Mode.words(mx, Nil{}), n, t1), m, kc)
  +ee = U32.or(0, De.or.e(mx, my))
  +ins_ws = De.Link.words(t5, n, Nil{})
  +hlen : {List.length(&2, U32, ins_ws) == 4n : Nat} =
    %La.modes.instr.len(mx, my, Ma.Op.number(op), 0, d) : {List.length(&2, U32, ins_ws) == _ : Nat}
    La.link.len.nil(t5, n)
  +sp_k = link.mode.split(x, y, at, n, m, kc, hk)
  +hkx = K.p2.fst(t3,
    De.Code(t1, m, U32.add(kc, t4)), sp_k)
  +hky = K.p2.snd(t3,
    De.Code(t1, m, U32.add(kc, t4)), sp_k)
  {\{Tuple: px => \{Tuple: +x12 => \{Tuple: +x22 => \{Tuple: vx => \{Tuple: hm => hx => \{Tuple: py => \{Tuple: +y12 => \{Tuple: +y22 => \{Tuple: vy => \{Tuple: hl => hy => (+at2 = U32.sub(kc, pc); +mx2 = Cd.Ref.mode(x, at2); +my2 = Cd.Ref.mode(y, U32.add(at2, Cd.Mode.size(mx2))); (x12, (x22, (y12, (y22, (vx, (vy, De.instr(m, pc, U32.from_nat(fp), op, mx2, my2, 0, d, Nil{}, n, px, py, x12, x22, y12, y22, hm, hl, compat.e(x, y, at, a2, hcomp), hc, hx, hy)))))))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @rx5: Sigma<&2, &2, O.Mode, mo => Sigma<&2, &2, U32, x13 => Sigma<&2, &2, U32, x23 => K.P2(IsVal(x, xl, xh, x13, x23), K.P2({De.Mode.m(Te.mode.of2(x, kc, pc)) == O.Mode.number(mo) : U32}, O.Arg(mo, De.Mode.a(Te.mode.of2(x, kc, pc)), t2, pc, U32.from_nat(fp), m, x13, x23)))>>> -> @ry5: Sigma<&2, &2, O.Mode, mo => Sigma<&2, &2, U32, y13 => Sigma<&2, &2, U32, y23 => K.P2(IsVal(y, yl, yh, y13, y23), K.P2({De.Mode.m(Te.mode.size(y, kc, pc, x)) == O.Mode.number(mo) : U32}, O.Arg(mo, De.Mode.a(Te.mode.size(y, kc, pc, x)), t2, pc, U32.from_nat(fp), m, y13, y23)))>>> -> Sigma<&2, &2, U32, x13 => Sigma<&2, &2, U32, x23 => Sigma<&2, &2, U32, y13 => Sigma<&2, &2, U32, y23 => K.P2(IsVal(x, xl, xh, x13, x23), K.P2(IsVal(y, yl, yh, y13, y23), S.Ins(m, pc, U32.from_nat(fp), Ma.Op.number(op), t2, Re.Number(n, d), x13, x23, y13, y23)))>>>>}(ref.to.arg(x, at, ee, pc, fp, kc, n, m, xl, xh, t1, ins_ws, Bl.u32.sub.cancel(pc, kc), compat.ex(x, y, at, a2, hcomp), hc, hlen, hkx, rmx), ref.to.arg(y, a2, ee, pc, fp, U32.add(kc, t4), n, m, yl, yh, Nil{}, ins_ws, Bl.u32.sub.cancel.off(pc, kc, t4), compat.ey(x, y, at, a2, hcomp), hc, hlen, hky, rmy))

# Reading heap words via Mem.has
# ------------------------------

def get.lt.len(ws: List<&2, Nt.Wd>, i: Nat, +w: Nt.Wd, h: {List.get(&2, Nt.Wd, ws, i) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  Li.Le(1n+i, List.length(&2, Nt.Wd, ws)):
  match ws i h:
    case Nil{} _ h0:
      K.none.some(Nt.Wd, Li.Le(1n+i, 0n), w, h0)
    case Con{_, rest} 0n _:
      K.le.of_zero(List.length(&2, Nt.Wd, rest))
    case Con{_, rest} 1n+p h0:
      get.lt.len(rest, p, w, h0)

def mem.has.get(+n: Re.Nums, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +oks: List<&2, Bool>,
  +m: Mm.Buffers, +b: Nat,
  hhas: K.Yes(Nt.Mem.has(b, pg)),
  his: St.Is(n, Nt.State{ws, gs, pg, cap, oks}, m)) ->
  K.P2(K.Yes(N.fits(29n, b)), St.Has(n, Nt.Mem.get(ws, b), m, 1, b)):
  (_, is1) = his
  (hmem, is2) = is1
  (hcnt, _) = is2
  (+q, c1) = hcnt
  (+hle_pq, c2) = c1
  (+hlt_q, c3) = c2
  (+hsz, _) = c3
  +fq : K.Yes(N.fits(16n, q)) = Wr.lt.fits.of(16n, q, K.lt.le(q, Q.times2(16n, 1n), hlt_q))
  +hlt_pg : Li.Le(1n+b, Q.times2(13n, pg)) =
    (%Dou.mul.times2(13n, pg) : Li.Le(1n+b, _); K.lt.le(b, Nat.mul(pg, 8192n), hhas))
  +hle_q : Li.Le(1n+b, Q.times2(13n, q)) =
    K.le.trans(1n+b, Q.times2(13n, pg), Q.times2(13n, q), hlt_pg,
      (%Dou.mul.times2(13n, pg) : Li.Le(_, Q.times2(13n, q));
       %Dou.mul.times2(13n, q) : Li.Le(Q.mul.of2(pg), _);
       Li.le.mul(pg, q, Q.times2(13n, 1n), hle_pq)))
  +f29q = Dou.fits.times2(13n, 16n, q, fq)
  +f29b = N.fits.le(29n, b, Q.times2(13n, q), Li.le([b, Q.times2(13n, q)], [Li.f.P()], Li.V{0n}, Li.V{1n}, (hle_q, {==})), f29q)
  +hin = Rf.buf.in.slot(m, 1, q, b, hsz, fq, hle_q)
  (f29b,
   (%Equal.sym(Maybe<&2, Nt.Wd>, Nt.Wds.get(ws, b), List.get(&2, Nt.Wd, ws, b), Rf.wds.get.eq(ws, b)) :
      St.Has(n, Maybe.default(&2, Nt.Wd, _, Nt.Wd.raw{Nil{}}), m, 1, b);
    {\{Some: +w => eg0 => _ => (%K.add.zero(b) : St.Has(n, w, m, 1, _); St.word.get(ws, b, n, m, 1, 0n, w, hmem, eg0)); \{None: _ => \{Tuple: in0 => in1 => Rf.has.raw.nil(n, m, 1, b, in0, in1); \{}}; \{}}} : @got2: Maybe<&2, Nt.Wd> -> @+eg2: {List.get(&2, Nt.Wd, ws, b) == got2 : Maybe<&2, Nt.Wd>} -> @hin2: K.P2(W.In(m, 1, St.At(b)), W.In(m, 1, U32.add(St.At(b), 1))) -> St.Has(n, Maybe.default(&2, Nt.Wd, got2, Nt.Wd.raw{Nil{}}), m, 1, b)}(List.get(&2, Nt.Wd, ws, b), {==}, hin)))

def mem.load.if.true(ok: Bool, +ws: List<&2, Nt.Wd>, +b: Nat, +w: Nt.Wd,
  h: {Nt.Mem.load.if(ok, ws, b) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  K.P2(K.Yes(ok), {Nt.Mem.get(ws, b) == w : Nt.Wd}):
  match ok h:
    case True{} h0:
      ({==}, K.some.inj(Nt.Wd, Nt.Mem.get(ws, b), w, h0))
    case False{} h0:
      K.none.some(Nt.Wd, K.P2(K.Yes(ok), {Nt.Mem.get(ws, b) == w : Nt.Wd}), w, h0)

def mem.load.decode.step(+n: Re.Nums, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +oks: List<&2, Bool>,
  +m: Mm.Buffers, +a: Nat, +i: Nat, +w: Nt.Wd, +xl: U32,
  +elo: {xl == Re.Number(n, Cd.Word32.k{Cd.Low8(a)}) : U32},
  his: St.Is(n, Nt.State{ws, gs, pg, cap, oks}, m),
  ht: K.P2(K.Yes(Nt.Mem.has(Nat.add(i, a), pg)), {Nt.Mem.get(ws, Nat.add(i, a)) == w : Nt.Wd})) ->
  Sigma<&2, &2, U32, wl => Sigma<&2, &2, U32, wh =>
    K.P2(Re.Is(n, w, wl, wh),
      O.Two(m, 1, O.add.Left2(xl, i), wl, wh))>>:
  (hhas, ew) = ht
  {\{Tuple: f29b => \{Tuple: +wl2 => \{Tuple: +wh2 => \{Tuple: rw => hholds => (+f29a = N.fits.le(29n, a, Nat.add(i, a), Li.le([i, a], [], Li.V{1n}, Li.P{Li.V{0n}, Li.V{1n}}, {==}), f29b); +f32a = Dou.fits.times2(3n, 29n, a, f29a); +el = {Equal.trans(U32, xl, Re.Number(n, Cd.Word32.k{Cd.Low8(a)}), Cd.Low8(a), elo, number.k(n, Cd.Low8(a))) : {xl == Cd.Low8(a) : U32}}; (wl2, (wh2, ((%ew : Re.Is(n, _, wl2, wh2); rw), (%Equal.sym(U32, xl, Cd.Low8(a), el) : O.Two(m, 1, U32.add(O.Right(_, 2n), O.Left(U32.from_nat(i), 1n)), wl2, wh2); %Equal.sym(U32, U32.add(O.Right(Cd.Low8(a), 2n), O.Left(U32.from_nat(i), 1n)), St.At(Nat.add(a, i)), Rf.cell.addr(a, i, f32a)) : O.Two(m, 1, _, wl2, wh2); %K.add.comm(i, a) : O.Two(m, 1, St.At(_), wl2, wh2); hholds))))); \{}}; \{}}; \{}}; \{}} : @got2: K.P2(K.Yes(N.fits(29n, Nat.add(i, a))), St.Has(n, Nt.Mem.get(ws, Nat.add(i, a)), m, 1, Nat.add(i, a))) -> Sigma<&2, &2, U32, wl3 => Sigma<&2, &2, U32, wh3 => K.P2(Re.Is(n, w, wl3, wh3), O.Two(m, 1, O.add.Left2(xl, i), wl3, wh3))>>}(mem.has.get(n, ws, gs, pg, cap, oks, m, Nat.add(i, a), hhas, his))

def mem.load.decode(+n: Re.Nums, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +oks: List<&2, Bool>,
  +m: Mm.Buffers, xw: Nt.Wd, +i: Nat, +w: Nt.Wd, +xl: U32, +xh: U32,
  rx: Re.Is(n, xw, xl, xh),
  hl: {Nt.Mem.load(ws, pg, xw, i) == Some{w} : Maybe<&2, Nt.Wd>},
  his: St.Is(n, Nt.State{ws, gs, pg, cap, oks}, m)) ->
  Sigma<&2, &2, U32, wl => Sigma<&2, &2, U32, wh =>
    K.P2(Re.Is(n, w, wl, wh),
      O.Two(m, 1, O.add.Left2(xl, i), wl, wh))>>:
  match xw rx hl:
    case Nt.Wd.ptr{_, _, +a, _} Tuple{_, Tuple{+elo, _}} hl0:
      mem.load.decode.step(n, ws, gs, pg, cap, oks, m, a, i, w, xl, elo, his,
        mem.load.if.true(Nt.Mem.has(Nat.add(i, a), pg), ws, Nat.add(i, a), w, hl0))
    case Nt.Wd.adr{+a} Tuple{_, Tuple{+elo, _}} hl0:
      mem.load.decode.step(n, ws, gs, pg, cap, oks, m, a, i, w, xl, elo, his,
        mem.load.if.true(Nt.Mem.has(Nat.add(i, a), pg), ws, Nat.add(i, a), w, hl0))
    case Nt.Wd.ctor{_} _ hl0: K.none.some(Nt.Wd, Sigma<&2, &2, U32, wl => Sigma<&2, &2, U32, wh => K.P2(Re.Is(n, w, wl, wh), O.Two(m, 1, U32.add(O.Right(xl, 2n), O.Left(U32.from_nat(i), 1n)), wl, wh))>>, w, hl0)
    case Nt.Wd.odd{_} _ hl0: K.none.some(Nt.Wd, Sigma<&2, &2, U32, wl => Sigma<&2, &2, U32, wh => K.P2(Re.Is(n, w, wl, wh), O.Two(m, 1, U32.add(O.Right(xl, 2n), O.Left(U32.from_nat(i), 1n)), wl, wh))>>, w, hl0)
    case Nt.Wd.lab{_} _ hl0: K.none.some(Nt.Wd, Sigma<&2, &2, U32, wl => Sigma<&2, &2, U32, wh => K.P2(Re.Is(n, w, wl, wh), O.Two(m, 1, U32.add(O.Right(xl, 2n), O.Left(U32.from_nat(i), 1n)), wl, wh))>>, w, hl0)
    case Nt.Wd.rfl{} _ hl0: K.none.some(Nt.Wd, Sigma<&2, &2, U32, wl => Sigma<&2, &2, U32, wh => K.P2(Re.Is(n, w, wl, wh), O.Two(m, 1, U32.add(O.Right(xl, 2n), O.Left(U32.from_nat(i), 1n)), wl, wh))>>, w, hl0)
    case Nt.Wd.opq{} _ hl0: K.none.some(Nt.Wd, Sigma<&2, &2, U32, wl => Sigma<&2, &2, U32, wh => K.P2(Re.Is(n, w, wl, wh), O.Two(m, 1, U32.add(O.Right(xl, 2n), O.Left(U32.from_nat(i), 1n)), wl, wh))>>, w, hl0)
    case Nt.Wd.nil{} _ hl0: K.none.some(Nt.Wd, Sigma<&2, &2, U32, wl => Sigma<&2, &2, U32, wh => K.P2(Re.Is(n, w, wl, wh), O.Two(m, 1, U32.add(O.Right(xl, 2n), O.Left(U32.from_nat(i), 1n)), wl, wh))>>, w, hl0)
    case Nt.Wd.nat{_} _ hl0: K.none.some(Nt.Wd, Sigma<&2, &2, U32, wl => Sigma<&2, &2, U32, wh => K.P2(Re.Is(n, w, wl, wh), O.Two(m, 1, U32.add(O.Right(xl, 2n), O.Left(U32.from_nat(i), 1n)), wl, wh))>>, w, hl0)
    case Nt.Wd.word{_, _} _ hl0: K.none.some(Nt.Wd, Sigma<&2, &2, U32, wl => Sigma<&2, &2, U32, wh => K.P2(Re.Is(n, w, wl, wh), O.Two(m, 1, U32.add(O.Right(xl, 2n), O.Left(U32.from_nat(i), 1n)), wl, wh))>>, w, hl0)
    case Nt.Wd.u32{_} _ hl0: K.none.some(Nt.Wd, Sigma<&2, &2, U32, wl => Sigma<&2, &2, U32, wh => K.P2(Re.Is(n, w, wl, wh), O.Two(m, 1, U32.add(O.Right(xl, 2n), O.Left(U32.from_nat(i), 1n)), wl, wh))>>, w, hl0)
    case Nt.Wd.fun{_} _ hl0: K.none.some(Nt.Wd, Sigma<&2, &2, U32, wl => Sigma<&2, &2, U32, wh => K.P2(Re.Is(n, w, wl, wh), O.Two(m, 1, U32.add(O.Right(xl, 2n), O.Left(U32.from_nat(i), 1n)), wl, wh))>>, w, hl0)
    case Nt.Wd.exp{_} _ hl0: K.none.some(Nt.Wd, Sigma<&2, &2, U32, wl => Sigma<&2, &2, U32, wh => K.P2(Re.Is(n, w, wl, wh), O.Two(m, 1, U32.add(O.Right(xl, 2n), O.Left(U32.from_nat(i), 1n)), wl, wh))>>, w, hl0)
    case Nt.Wd.none{} _ hl0: K.none.some(Nt.Wd, Sigma<&2, &2, U32, wl => Sigma<&2, &2, U32, wh => K.P2(Re.Is(n, w, wl, wh), O.Two(m, 1, U32.add(O.Right(xl, 2n), O.Left(U32.from_nat(i), 1n)), wl, wh))>>, w, hl0)
    case Nt.Wd.hdr{_, _} _ hl0: K.none.some(Nt.Wd, Sigma<&2, &2, U32, wl => Sigma<&2, &2, U32, wh => K.P2(Re.Is(n, w, wl, wh), O.Two(m, 1, U32.add(O.Right(xl, 2n), O.Left(U32.from_nat(i), 1n)), wl, wh))>>, w, hl0)
    case Nt.Wd.fwd{_} _ hl0: K.none.some(Nt.Wd, Sigma<&2, &2, U32, wl => Sigma<&2, &2, U32, wh => K.P2(Re.Is(n, w, wl, wh), O.Two(m, 1, U32.add(O.Right(xl, 2n), O.Left(U32.from_nat(i), 1n)), wl, wh))>>, w, hl0)
    case Nt.Wd.num{_} _ hl0: K.none.some(Nt.Wd, Sigma<&2, &2, U32, wl => Sigma<&2, &2, U32, wh => K.P2(Re.Is(n, w, wl, wh), O.Two(m, 1, U32.add(O.Right(xl, 2n), O.Left(U32.from_nat(i), 1n)), wl, wh))>>, w, hl0)
    case Nt.Wd.arr{_, _, _, _} _ hl0: K.none.some(Nt.Wd, Sigma<&2, &2, U32, wl => Sigma<&2, &2, U32, wh => K.P2(Re.Is(n, w, wl, wh), O.Two(m, 1, U32.add(O.Right(xl, 2n), O.Left(U32.from_nat(i), 1n)), wl, wh))>>, w, hl0)
    case Nt.Wd.flat{_, _} _ hl0: K.none.some(Nt.Wd, Sigma<&2, &2, U32, wl => Sigma<&2, &2, U32, wh => K.P2(Re.Is(n, w, wl, wh), O.Two(m, 1, U32.add(O.Right(xl, 2n), O.Left(U32.from_nat(i), 1n)), wl, wh))>>, w, hl0)
    case Nt.Wd.slot{_, _} _ hl0: K.none.some(Nt.Wd, Sigma<&2, &2, U32, wl => Sigma<&2, &2, U32, wh => K.P2(Re.Is(n, w, wl, wh), O.Two(m, 1, U32.add(O.Right(xl, 2n), O.Left(U32.from_nat(i), 1n)), wl, wh))>>, w, hl0)
    case Nt.Wd.raw{_} _ hl0: K.none.some(Nt.Wd, Sigma<&2, &2, U32, wl => Sigma<&2, &2, U32, wh => K.P2(Re.Is(n, w, wl, wh), O.Two(m, 1, U32.add(O.Right(xl, 2n), O.Left(U32.from_nat(i), 1n)), wl, wh))>>, w, hl0)

def TestOk(o: Nt.Test, +n: Re.Nums) -> Data:
  match o:
    case Nt.Test.ctor{k}:
      Re.Label(n, k)
    case Nt.Test.exact{k, _}:
      Re.Label(n, k)
    case Nt.Test.lab{k}:
      Re.Label(n, k)
    case _:
      Unit

# Every immediate constant and test label in e is valid in the linked program
def ExpOk(e: Nt.Exp, +n: Re.Nums) -> Data:
  match e:
    case Nt.Exp.imm{w}:
      Re.Ok(n, w)
    case Nt.Exp.load{x, _}:
      ExpOk(x, n)
    case Nt.Exp.field{_, x, _}:
      ExpOk(x, n)
    case Nt.Exp.byte{x, y}:
      K.P2(ExpOk(x, n), ExpOk(y, n))
    case Nt.Exp.op{_, x, y}:
      K.P2(ExpOk(x, n), ExpOk(y, n))
    case Nt.Exp.if{o, x, y, a, b}:
      K.P2(TestOk(o, n), K.P2(ExpOk(x, n), K.P2(ExpOk(y, n), K.P2(ExpOk(a, n), ExpOk(b, n)))))
    case _:
      Unit

def ok.is.whole(+n: Re.Nums, w: Nt.Wd, h: Re.Ok(n, w)) -> Re.Is(n, w, Re.Lo(n, Cd.Wd.ref(w)), Re.Hi(n, Cd.Wd.ref(w))):
  match w h:
    case Nt.Wd.raw{_} Tuple{_, e}:
      Empty.absurd(Re.Is(n, w, Re.Lo(n, Cd.Wd.ref(w)), Re.Hi(n, Cd.Wd.ref(w))), e)
    case Nt.Wd.flat{_, _} Tuple{_, e}:
      Empty.absurd(Re.Is(n, w, Re.Lo(n, Cd.Wd.ref(w)), Re.Hi(n, Cd.Wd.ref(w))), e)
    case Nt.Wd.ptr{_, _, _, _} h0: (h0, ({==}, {==}))
    case Nt.Wd.ctor{_} h0: (h0, ({==}, {==}))
    case Nt.Wd.odd{_} h0: (h0, ({==}, {==}))
    case Nt.Wd.lab{_} h0: (h0, ({==}, {==}))
    case Nt.Wd.rfl{} h0: (h0, ({==}, {==}))
    case Nt.Wd.opq{} h0: (h0, ({==}, {==}))
    case Nt.Wd.nil{} h0: (h0, ({==}, {==}))
    case Nt.Wd.nat{_} h0: (h0, ({==}, {==}))
    case Nt.Wd.word{_, _} h0: (h0, ({==}, {==}))
    case Nt.Wd.u32{_} h0: (h0, ({==}, {==}))
    case Nt.Wd.fun{_} h0: (h0, ({==}, {==}))
    case Nt.Wd.exp{_} h0: (h0, ({==}, {==}))
    case Nt.Wd.none{} h0: (h0, ({==}, {==}))
    case Nt.Wd.hdr{_, _} h0: (h0, ({==}, {==}))
    case Nt.Wd.fwd{_} h0: (h0, ({==}, {==}))
    case Nt.Wd.adr{_} h0: (h0, ({==}, {==}))
    case Nt.Wd.num{_} h0: (h0, ({==}, {==}))
    case Nt.Wd.arr{_, _, _, _} h0: (h0, ({==}, {==}))
    case Nt.Wd.slot{_, _} h0: (h0, ({==}, {==}))

def load.ref.place.go(ok: Bool, lt: Bool, x: Nt.Exp, +i: Nat, +rf: Cd.Ref,
  el: {Nat.is_lt(i, 1000n) == lt : Bool},
  ep: {Cd.Load.ref(ok && lt, x, i) == Some{rf} : Maybe<&2, Cd.Ref>}) ->
  Sigma<&2, &2, Nat, j => K.P2(K.Yes(ok), K.P2(K.Yes(Nat.is_lt(i, 1000n)), K.P2({x == Nt.Exp.loc{j} : Nt.Exp}, {rf == Cd.Ref.cell{j, i} : Cd.Ref})))>:
  match ok lt x el ep:
    case True{} True{} Nt.Exp.loc{+j} e1 ep1:
      (j, ({==}, (e1, ({==}, Equal.sym(Cd.Ref, Cd.Ref.cell{j, i}, rf, K.some.inj(Cd.Ref, Cd.Ref.cell{j, i}, rf, ep1))))))
    case False{} _ +x0 _ ep0:
      K.none.some(Cd.Ref, Sigma<&2, &2, Nat, j => K.P2(K.Yes(ok), K.P2(K.Yes(Nat.is_lt(i, 1000n)), K.P2({x0 == Nt.Exp.loc{j} : Nt.Exp}, {rf == Cd.Ref.cell{j, i} : Cd.Ref})))>, rf, ep0)
    case True{} False{} +x0 _ ep0:
      K.none.some(Cd.Ref, Sigma<&2, &2, Nat, j => K.P2({ok == ok : Bool}, K.P2({Nat.is_lt(i, 1000n) == ok : Bool}, K.P2({x0 == Nt.Exp.loc{j} : Nt.Exp}, {rf == Cd.Ref.cell{j, i} : Cd.Ref})))>, rf, ep0)
    case True{} True{} Nt.Exp.imm{+w0} _ ep0:
      K.none.some(Cd.Ref, Sigma<&2, &2, Nat, j => K.P2({ok == ok : Bool}, K.P2({Nat.is_lt(i, 1000n) == ok : Bool}, K.P2({x == Nt.Exp.loc{j} : Nt.Exp}, {rf == Cd.Ref.cell{j, i} : Cd.Ref})))>, rf, ep0)
    case True{} True{} Nt.Exp.reg{+k} _ ep0:
      K.none.some(Cd.Ref, Sigma<&2, &2, Nat, j => K.P2({ok == ok : Bool}, K.P2({Nat.is_lt(i, 1000n) == ok : Bool}, K.P2({x == Nt.Exp.loc{j} : Nt.Exp}, {rf == Cd.Ref.cell{j, i} : Cd.Ref})))>, rf, ep0)
    case True{} True{} Nt.Exp.load{+x0, +i0} _ ep0:
      K.none.some(Cd.Ref, Sigma<&2, &2, Nat, j => K.P2({ok == ok : Bool}, K.P2({Nat.is_lt(i, 1000n) == ok : Bool}, K.P2({x == Nt.Exp.loc{j} : Nt.Exp}, {rf == Cd.Ref.cell{j, i} : Cd.Ref})))>, rf, ep0)
    case True{} True{} Nt.Exp.field{+k, +x0, +i0} _ ep0:
      K.none.some(Cd.Ref, Sigma<&2, &2, Nat, j => K.P2({ok == ok : Bool}, K.P2({Nat.is_lt(i, 1000n) == ok : Bool}, K.P2({x == Nt.Exp.loc{j} : Nt.Exp}, {rf == Cd.Ref.cell{j, i} : Cd.Ref})))>, rf, ep0)
    case True{} True{} Nt.Exp.byte{+x0, +y0} _ ep0:
      K.none.some(Cd.Ref, Sigma<&2, &2, Nat, j => K.P2({ok == ok : Bool}, K.P2({Nat.is_lt(i, 1000n) == ok : Bool}, K.P2({x == Nt.Exp.loc{j} : Nt.Exp}, {rf == Cd.Ref.cell{j, i} : Cd.Ref})))>, rf, ep0)
    case True{} True{} Nt.Exp.op{+o, +x0, +y0} _ ep0:
      K.none.some(Cd.Ref, Sigma<&2, &2, Nat, j => K.P2({ok == ok : Bool}, K.P2({Nat.is_lt(i, 1000n) == ok : Bool}, K.P2({x == Nt.Exp.loc{j} : Nt.Exp}, {rf == Cd.Ref.cell{j, i} : Cd.Ref})))>, rf, ep0)
    case True{} True{} Nt.Exp.if{+o, +x0, +y0, +a0, +b0} _ ep0:
      K.none.some(Cd.Ref, Sigma<&2, &2, Nat, j => K.P2({ok == ok : Bool}, K.P2({Nat.is_lt(i, 1000n) == ok : Bool}, K.P2({x == Nt.Exp.loc{j} : Nt.Exp}, {rf == Cd.Ref.cell{j, i} : Cd.Ref})))>, rf, ep0)

def pick.leaves.true(ok: Bool, +r: Cd.Ref, h: K.Yes(Cd.Ref.leaves(r))) ->
  Bool.pick(Data, ok, Unit, K.Yes(Cd.Ref.leaves(r))):
  match ok:
    case True{}:
      Unit{}
    case False{}:
      h

def place.loc.of(+i: Nat, +ok: Bool, +rf: Cd.Ref, +w: Nt.Wd, +n: Re.Nums, +m: Mm.Buffers, +fp: Nat, +len_vs: Nat,
  +erf: {rf == Cd.Ref.local{i} : Cd.Ref}, hi: Li.Le(1n+i, len_vs),
  has: St.Has(n, w, m, 0, Nat.add(i, fp))) ->
  Sigma<&2, &2, U32, lo => Sigma<&2, &2, U32, hi =>
    K.P2(Re.Is(n, w, lo, hi),
      K.P2(RefMatch(rf, n, m, fp, lo, hi),
        K.P2(RefBound(rf, len_vs),
          K.P2(NotAny(rf), Bool.pick(Data, ok, Unit, K.Yes(Cd.Ref.leaves(rf)))))))>>:
  (+lo, h1) = has
  (+hi0, h2) = h1
  (rw, hh) = h2
  (lo, (hi0, (rw,
    (%Equal.sym(Cd.Ref, rf, Cd.Ref.local{i}, erf) : K.P2(RefMatch(_, n, m, fp, lo, hi0), K.P2(RefBound(_, len_vs), K.P2(NotAny(_), Bool.pick(Data, ok, Unit, K.Yes(Cd.Ref.leaves(_))))));
     (hh, (hi, (Unit{}, pick.leaves.true(ok, Cd.Ref.local{i}, {==}))))))))

# LAW (Goal #1): When Exp.place(e, ok) == Some{rf} and Exp.run(e, ...) == Some{w},
# rf directly matches machine halves (lo, hi) with Re.Is(n, w, lo, hi), RefBound < len(vs),
# NotAny(rf), and if ok == False then Ref.leaves(rf) == True.
def exp.place.match(e: Nt.Exp, +ok: Bool, +rf: Cd.Ref, +w: Nt.Wd,
  +n: Re.Nums, +top: Nat, +two: U32,
  +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +oks: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +m: Mm.Buffers,
  +hgs: Li.Le(List.length(&2, Nt.Wd, gs), 8n),
  +hok: ExpOk(e, n),
  ep: {Cd.Exp.place(e, ok) == Some{rf} : Maybe<&2, Cd.Ref>},
  ev: {Nt.Exp.run(e, vs, ws, gs, pg) == Some{w} : Maybe<&2, Nt.Wd>},
  hinv: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, m)) ->
  Sigma<&2, &2, U32, lo => Sigma<&2, &2, U32, hi =>
    K.P2(Re.Is(n, w, lo, hi),
      K.P2(RefMatch(rf, n, m, Fr.fp.of2(cs, top, bank), lo, hi),
        K.P2(RefBound.of2(rf, vs),
          K.P2(NotAny(rf), Bool.pick(Data, ok, Unit, K.Yes(Cd.Ref.leaves(rf)))))))>>:
  match e hok ep ev hinv:
    case Nt.Exp.loc{+i} _ ep0 ev0 Tuple{_, Tuple{_, Tuple{_, Tuple{hloc, _}}}}:
      +fp = Fr.fp.of2(cs, top, bank)
      +erf = Equal.sym(Cd.Ref, Cd.Ref.local{i}, rf, K.some.inj(Cd.Ref, Cd.Ref.local{i}, rf, ep0))
      +elg = Equal.trans(Maybe<&2, Nt.Wd>, List.get(&2, Nt.Wd, vs, i), Nt.Wds.get(vs, i), Some{w}, Equal.sym(Maybe<&2, Nt.Wd>, Nt.Wds.get(vs, i), List.get(&2, Nt.Wd, vs, i), Rf.wds.get.eq(vs, i)), ev0)
      place.loc.of(i, ok, rf, w, n, m, fp, List.length(&2, Nt.Wd, vs), erf, get.lt.len(vs, i, w, elg),
        St.word.get(vs, i, n, m, 0, fp, w, hloc, elg))
    case Nt.Exp.imm{+w0} hok0 ep0 ev0 _:
      -t3 = List.length(&2, Nt.Wd, vs)
      +t2 = Re.Hi(n, Cd.Wd.ref(w0))
      +t1 = Re.Lo(n, Cd.Wd.ref(w0))
      +fp = Fr.fp.of2(cs, top, bank)
      +ew = K.some.inj(Nt.Wd, w0, w, ev0)
      +erf = Equal.sym(Cd.Ref, Cd.Wd.ref(w0), rf, K.some.inj(Cd.Ref, Cd.Wd.ref(w0), rf, ep0))
      (t1, (t2,
        ((%ew : Re.Is(n, _, t1, t2); ok.is.whole(n, w0, hok0)),
         (%Equal.sym(Cd.Ref, rf, Cd.Wd.ref(w0), erf) : K.P2(RefMatch(_, n, m, fp, t1, t2), K.P2(RefBound(_, t3), K.P2(NotAny(_), Bool.pick(Data, ok, Unit, K.Yes(Cd.Ref.leaves(_))))));
          ({\{Tuple: wl => \{Tuple: wh => er => (%Equal.sym(Cd.Ref, Cd.Wd.ref(w0), Cd.Ref.const{wl, wh}, er) : RefMatch(_, n, m, fp, Re.Lo(n, _), Re.Hi(n, _)); ({==}, {==})); \{}}; \{}} : @hc2: Sigma<&2, &2, Cd.Word32, wl2 => Sigma<&2, &2, Cd.Word32, wh2 => {Cd.Wd.ref(w0) == Cd.Ref.const{wl2, wh2} : Cd.Ref}>> -> RefMatch(Cd.Wd.ref(w0), n, m, fp, t1, t2)}(Bl.wd.ref.is_const(w0)), ({\{Tuple: wl3 => \{Tuple: wh3 => er2 => (%Equal.sym(Cd.Ref, Cd.Wd.ref(w0), Cd.Ref.const{wl3, wh3}, er2) : RefBound(_, t3); Unit{}); \{}}; \{}} : @hc22: Sigma<&2, &2, Cd.Word32, wl22 => Sigma<&2, &2, Cd.Word32, wh22 => {Cd.Wd.ref(w0) == Cd.Ref.const{wl22, wh22} : Cd.Ref}>> -> RefBound(Cd.Wd.ref(w0), t3)}(Bl.wd.ref.is_const(w0)), ({\{Tuple: wl5 => \{Tuple: wh5 => er4 => (%Equal.sym(Cd.Ref, Cd.Wd.ref(w0), Cd.Ref.const{wl5, wh5}, er4) : NotAny(_); Unit{}); \{}}; \{}} : @hc24: Sigma<&2, &2, Cd.Word32, wl24 => Sigma<&2, &2, Cd.Word32, wh24 => {Cd.Wd.ref(w0) == Cd.Ref.const{wl24, wh24} : Cd.Ref}>> -> NotAny(Cd.Wd.ref(w0))}(Bl.wd.ref.is_const(w0)), pick.leaves.true(ok, Cd.Wd.ref(w0), {\{Tuple: wl4 => \{Tuple: wh4 => er3 => (%Equal.sym(Cd.Ref, Cd.Wd.ref(w0), Cd.Ref.const{wl4, wh4}, er3) : K.Yes(Cd.Ref.leaves(_)); {==}); \{}}; \{}} : @hc23: Sigma<&2, &2, Cd.Word32, wl23 => Sigma<&2, &2, Cd.Word32, wh23 => {Cd.Wd.ref(w0) == Cd.Ref.const{wl23, wh23} : Cd.Ref}>> -> K.Yes(Cd.Ref.leaves(Cd.Wd.ref(w0)))}(Bl.wd.ref.is_const(w0))))))))))
    case Nt.Exp.reg{+i} _ ep0 ev0 Tuple{_, Tuple{_, Tuple{Tuple{hreg, _}, _}}}:
      +fp = Fr.fp.of2(cs, top, bank)
      +erf = Equal.sym(Cd.Ref, Te.reg.of2(i), rf, K.some.inj(Cd.Ref, Te.reg.of2(i), rf, ep0))
      +elg = Equal.trans(Maybe<&2, Nt.Wd>, List.get(&2, Nt.Wd, gs, i), Nt.Wds.get(gs, i), Some{w}, Equal.sym(Maybe<&2, Nt.Wd>, Nt.Wds.get(gs, i), List.get(&2, Nt.Wd, gs, i), Rf.wds.get.eq(gs, i)), ev0)
      +hi8 = K.le.trans(1n+i, List.length(&2, Nt.Wd, gs), 8n, get.lt.len(gs, i, w, elg), hgs)
      {\{Tuple: +lo2 => \{Tuple: +hi0 => \{Tuple: rw => hh => (lo2, (hi0, (rw, (%Equal.sym(Cd.Ref, rf, Te.reg.of2(i), erf) : K.P2(RefMatch(_, n, m, fp, lo2, hi0), K.P2(RefBound(_, List.length(&2, Nt.Wd, vs)), K.P2(NotAny(_), Bool.pick(Data, ok, Unit, K.Yes(Cd.Ref.leaves(_)))))); ((i, ({==}, (hi8, hh))), (Unit{}, (Unit{}, pick.leaves.true(ok, Te.reg.of2(i), {==})))))))); \{}}; \{}}; \{}} : @has2: St.Has(n, w, m, 0, Nat.add(i, 8n)) -> Sigma<&2, &2, U32, lo3 => Sigma<&2, &2, U32, hi3 => K.P2(Re.Is(n, w, lo3, hi3), K.P2(RefMatch(rf, n, m, fp, lo3, hi3), K.P2(RefBound.of2(rf, vs), K.P2(NotAny(rf), Bool.pick(Data, ok, Unit, K.Yes(Cd.Ref.leaves(rf)))))))>>}(St.word.get(gs, i, n, m, 0, 8n, w, hreg, elg))
    case Nt.Exp.load{+x, +i} _ ep0 ev0 hinv0:
      -t8 = K.P2(RefBound.of2(rf, vs), K.P2(NotAny(rf), Bool.pick(Data, ok, Unit, K.Yes(Cd.Ref.leaves(rf)))))
      -t7 = K.Yes(Nat.is_lt(i, 1000n))
      {\{Tuple: +j => +lp1 => (+t9 = Nt.Wds.get(vs, j); (-t4: Cd.Ref = Cd.Ref.cell{j, i}; -t6 = RefBound(t4, List.length(&2, Nt.Wd, vs)); -t5 = K.P2({x == Nt.Exp.loc{j} : Nt.Exp}, {rf == t4 : Cd.Ref}); (+eok = K.p2.fst(K.Yes(ok), K.P2(t7, t5), lp1); +lp2 = K.p2.snd(K.Yes(ok), K.P2(t7, t5), lp1); +hlt = K.p2.fst(t7, t5, lp2); +lp3 = K.p2.snd(t7, t5, lp2); +ex = K.p2.fst({x == Nt.Exp.loc{j} : Nt.Exp}, {rf == t4 : Cd.Ref}, lp3); +erf2 = K.p2.snd({x == Nt.Exp.loc{j} : Nt.Exp}, {rf == t4 : Cd.Ref}, lp3); +ev2 : {Nt.Exp.load.run(ws, pg, t9, i) == Some{w} : Maybe<&2, Nt.Wd>} = (%ex : {Nt.Exp.load.run(ws, pg, Nt.Exp.run(_, vs, ws, gs, pg), i) == Some{w} : Maybe<&2, Nt.Wd>}; ev0); {\{Tuple: +lo6 => \{Tuple: +hi02 => \{Tuple: rw2 => \{Tuple: rm => rb => (lo6, (hi02, (rw2, (%Equal.sym(Cd.Ref, rf, t4, erf2) : K.P2(RefMatch(_, n, m, Fr.fp.of2(cs, top, bank), lo6, hi02), K.P2(RefBound(_, List.length(&2, Nt.Wd, vs)), K.P2(NotAny(_), Bool.pick(Data, ok, Unit, K.Yes(Cd.Ref.leaves(_)))))); (rm, (rb, (Unit{}, (%Equal.sym(Bool, ok, True{}, eok) : Bool.pick(Data, _, Unit, K.Yes(Cd.Ref.leaves(t4))); Unit{})))))))); \{}}; \{}}; \{}}; \{}} : @res2: Sigma<&2, &2, U32, lo7 => Sigma<&2, &2, U32, hi33 => K.P2(Re.Is(n, w, lo7, hi33), K.P2(RefMatch(t4, n, m, Fr.fp.of2(cs, top, bank), lo7, hi33), t6))>> -> Sigma<&2, &2, U32, lo7 => Sigma<&2, &2, U32, hi33 => K.P2(Re.Is(n, w, lo7, hi33), K.P2(RefMatch(rf, n, m, Fr.fp.of2(cs, top, bank), lo7, hi33), t8))>>}({\{Tuple: _ => \{Tuple: _ => \{Tuple: his => \{Tuple: hloc2 => _ => \{None: eg0 => K.none.some(Nt.Wd, Sigma<&2, &2, U32, lo22 => Sigma<&2, &2, U32, hi4 => K.P2(Re.Is(n, w, lo22, hi4), K.P2(RefMatch(t4, n, m, Fr.fp.of2(cs, top, bank), lo22, hi4), t6))>>, w, (%eg0 : {Nt.Exp.load.run(ws, pg, _, i) == Some{w} : Maybe<&2, Nt.Wd>}; ev2)); \{Some: +xw => eg0 => (+fp2 = Fr.fp.of2(cs, top, bank); +elg2 = Equal.trans(Maybe<&2, Nt.Wd>, List.get(&2, Nt.Wd, vs, j), t9, Some{xw}, Equal.sym(Maybe<&2, Nt.Wd>, t9, List.get(&2, Nt.Wd, vs, j), Rf.wds.get.eq(vs, j)), eg0); +hl : {Nt.Mem.load(ws, pg, xw, i) == Some{w} : Maybe<&2, Nt.Wd>} = (%eg0 : {Nt.Exp.load.run(ws, pg, _, i) == Some{w} : Maybe<&2, Nt.Wd>}; ev2); {\{Tuple: +xl => \{Tuple: xh => \{Tuple: rx => \{Tuple: hplo => _ => {\{Tuple: wl6 => \{Tuple: wh6 => \{Tuple: rw3 => htwo => (wl6, (wh6, (rw3, ((xl, (hlt, (hplo, htwo))), get.lt.len(vs, j, xw, elg2))))); \{}}; \{}}; \{}} : @dec2: Sigma<&2, &2, U32, wl25 => Sigma<&2, &2, U32, wh25 => K.P2(Re.Is(n, w, wl25, wh25), O.Two(m, 1, O.add.Left2(xl, i), wl25, wh25))>> -> Sigma<&2, &2, U32, lo32 => Sigma<&2, &2, U32, hi32 => K.P2(Re.Is(n, w, lo32, hi32), K.P2(RefMatch(t4, n, m, fp2, lo32, hi32), t6))>>}(mem.load.decode(n, ws, gs, pg, cap, oks, m, xw, i, w, xl, xh, rx, hl, his)); \{}}; \{}}; \{}}; \{}} : @has22: St.Has(n, xw, m, 0, Nat.add(j, fp2)) -> Sigma<&2, &2, U32, lo4 => Sigma<&2, &2, U32, hi5 => K.P2(Re.Is(n, w, lo4, hi5), K.P2(RefMatch(t4, n, m, fp2, lo4, hi5), t6))>>}(St.word.get(vs, j, n, m, 0, fp2, xw, hloc2, elg2))); \{}}}; \{}}; \{}}; \{}}; \{}} : @hinv2: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, m) -> @got2: Maybe<&2, Nt.Wd> -> @+eg2: {t9 == got2 : Maybe<&2, Nt.Wd>} -> Sigma<&2, &2, U32, lo5 => Sigma<&2, &2, U32, hi6 => K.P2(Re.Is(n, w, lo5, hi6), K.P2(RefMatch(t4, n, m, Fr.fp.of2(cs, top, bank), lo5, hi6), t6))>>}(hinv0, t9, {==}))))); \{}} : @lp4: Sigma<&2, &2, Nat, j2 => K.P2(K.Yes(ok), K.P2(t7, K.P2({x == Nt.Exp.loc{j2} : Nt.Exp}, {rf == Cd.Ref.cell{j2, i} : Cd.Ref})))> -> Sigma<&2, &2, U32, lo9 => Sigma<&2, &2, U32, hi7 => K.P2(Re.Is(n, w, lo9, hi7), K.P2(RefMatch(rf, n, m, Fr.fp.of2(cs, top, bank), lo9, hi7), t8))>>}(load.ref.place.go(ok, Nat.is_lt(i, 1000n), x, i, rf, {==}, ep0))
    case Nt.Exp.field{_, _, _} _ ep0 _ _:
      K.none.some(Cd.Ref, Sigma<&2, &2, U32, lo => Sigma<&2, &2, U32, hi => K.P2(Re.Is(n, w, lo, hi), K.P2(RefMatch(rf, n, m, Fr.fp.of2(cs, top, bank), lo, hi), K.P2(RefBound.of2(rf, vs), K.P2(NotAny(rf), Bool.pick(Data, ok, Unit, K.Yes(Cd.Ref.leaves(rf)))))))>>, rf, ep0)
    case Nt.Exp.byte{_, _} _ ep0 _ _:
      K.none.some(Cd.Ref, Sigma<&2, &2, U32, lo => Sigma<&2, &2, U32, hi => K.P2(Re.Is(n, w, lo, hi), K.P2(RefMatch(rf, n, m, Fr.fp.of2(cs, top, bank), lo, hi), K.P2(RefBound.of2(rf, vs), K.P2(NotAny(rf), Bool.pick(Data, ok, Unit, K.Yes(Cd.Ref.leaves(rf)))))))>>, rf, ep0)
    case Nt.Exp.op{_, _, _} _ ep0 _ _:
      K.none.some(Cd.Ref, Sigma<&2, &2, U32, lo => Sigma<&2, &2, U32, hi => K.P2(Re.Is(n, w, lo, hi), K.P2(RefMatch(rf, n, m, Fr.fp.of2(cs, top, bank), lo, hi), K.P2(RefBound.of2(rf, vs), K.P2(NotAny(rf), Bool.pick(Data, ok, Unit, K.Yes(Cd.Ref.leaves(rf)))))))>>, rf, ep0)
    case Nt.Exp.if{_, _, _, _, _} _ ep0 _ _:
      K.none.some(Cd.Ref, Sigma<&2, &2, U32, lo => Sigma<&2, &2, U32, hi => K.P2(Re.Is(n, w, lo, hi), K.P2(RefMatch(rf, n, m, Fr.fp.of2(cs, top, bank), lo, hi), K.P2(RefBound.of2(rf, vs), K.P2(NotAny(rf), Bool.pick(Data, ok, Unit, K.Yes(Cd.Ref.leaves(rf)))))))>>, rf, ep0)

# Section 4: Universal single-instruction runners and Steps.put (Goal #2)
# -----------------------------------------------------------------------

# Exact-halves execution result for writing (rl, rh) into local d (used by Calc.two)
def PutExact(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +rl: U32, +rh: U32, +d: Nat, +t: Nat, +r: Cd.Out, +o: Cd.Out, +budget: Nat,
  -c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, -gs: List<&2, Maybe<&2, Nat>>, -xs: Md.Bytes(), -qs: Md.Bytes(), -most: U32) -> Data:
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +pc2 = JumpTarget.count(pc, o, r)
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 => Sigma<&2, &2, U32, kc2 =>
    K.P2(L.Le(k, budget),
      K.P2(Bl.Same3(m, m2),
        K.P2(SameMem(sp, top, bank, m, m2),
          K.P2(SameRegs(m, m2),
            K.P2(KeepOther(t, d, m, m2, fp),
              K.P2(Sp.Inv(n, top, two, s, vs, cs, bank, m2),
                K.P2(W.Holds(m2, 0, St.At(Nat.add(d, fp)), rl, rh),
                  K.P2(Bl.Block(Out.xs(r), n, m2, pc2, kc2),
                    Aw.At(Md.Steps(k, c, most), m2, pc2, U32.from_nat(fp), Fr.of4.of2(sp, top, bank), U32.from_nat(sp), two, acc, gs, xs, qs)))))))))>>>

# Execution result for writing a word w into local d, landing at r (pure Data!)
def PutRes(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +w: Nt.Wd, +d: Nat, +t: Nat, +r: Cd.Out, +o: Cd.Out, +budget: Nat,
  -c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, -gs: List<&2, Maybe<&2, Nat>>, -xs: Md.Bytes(), -qs: Md.Bytes(), -most: U32) -> Data:
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +pc2 = JumpTarget.count(pc, o, r)
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 => Sigma<&2, &2, U32, kc2 =>
    K.P2(L.Le(k, budget),
      K.P2(Bl.Same3(m, m2),
        K.P2(SameMem(sp, top, bank, m, m2),
          K.P2(SameRegs(m, m2),
            K.P2(KeepOther(t, d, m, m2, fp),
              K.P2(Sp.Inv(n, top, two, s, vs, cs, bank, m2),
                K.P2(St.Has(n, w, m2, 0, Nat.add(d, fp)),
                  K.P2(Bl.Block(Out.xs(r), n, m2, pc2, kc2),
                    Aw.At(Md.Steps(k, c, most), m2, pc2, U32.from_nat(fp), Fr.of4.of2(sp, top, bank), U32.from_nat(sp), two, acc, gs, xs, qs)))))))))>>>

def some.PutRes(-n: Re.Nums, -top: Nat, -two: U32, -ws: List<&2, Nt.Wd>, -gs: List<&2, Nt.Wd>, -pg: Nat, -cap: Nat, -oks: List<&2, Bool>, -vs: List<&2, Nt.Wd>, -cs: List<&2, Fr.Saved>, -bank: Bool, -w: Nt.Wd, -d: Nat, -r: Cd.Out, -k: List<&2, Word(8n)>, -i: Nat, -xr: Cd.Ref, -c: Md.Cfg, -m: Mm.Buffers, -pc: U32, -acc: U32, -mgs: List<&2, Maybe<&2, Nat>>, -mxs: Md.Bytes(), -mqs: Md.Bytes(), -most: U32, hf0: {None{} == Some{w} : Maybe<&2, (Nt.Wd)>}) ->  PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Field.put(Nt.Special.of(k), i, xr, d, r), 6n, c, m, pc, acc, mgs, mxs, mqs, most):
  K.none.some(Nt.Wd, PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Field.put(Nt.Special.of(k), i, xr, d, r), 6n, c, m, pc, acc, mgs, mxs, mqs, most), w, hf0)


# Abstract 1-instruction machine turn writing (rl, rh) to local d
def GiveTurn(+op: Ma.Op, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +rl: U32, +rh: U32, +m: Mm.Buffers) -> Type:
  @+two: U32 -> @+pc: U32 -> @+fp: U32 -> @+alt: U32 -> @+sp: U32 -> @+acc: U32 -> @+e: U32 -> @+d: U32 ->
  @+m3: Mm.Buffers ->
  S.Ins(m, pc, fp, Ma.Op.number(op), e, d, x1, x2, y1, y2) ->
  {T.Puts(m, 0, S.Place(fp, d), rl, rh) == Some{m3} : Maybe<&2, Mm.Buffers>} ->
  S.Turns(two, pc, fp, alt, sp, acc, m, False{}, U32.add(pc, 4), fp, alt, sp, acc, m3)

# Construct GiveTurn from any plain V.Value proof
def give.turn.plain(+op: Ma.Op, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +rl: U32, +rh: U32, +m: Mm.Buffers,
  +hpl: S.Plain(Ma.Op.number(op)),
  hv: V.Value(Ma.Op.number(op), x1, x2, y1, y2, m, rl, rh)) -> GiveTurn(op, x1, x2, y1, y2, rl, rh, m):
  +two => +pc => +fp => +alt => +sp => +acc => +e => +d => m3 => ins => hw =>
    D.one(Ma.Op.number(op), two, pc, fp, alt, sp, acc, e, d, x1, x2, y1, y2, m, False{}, U32.add(pc, 4), fp, alt, sp, acc, d, rl, rh, fp, m, m3,
      ins, hv(two)(pc)(fp)(alt)(sp)(acc)(e)(d), hpl, hw)

def inv.room(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +m: Mm.Buffers, hi: Sp.Inv(n, top, two, s, vs, cs, bank, m)) -> Fr.Room(m, top):
  (_, h1) = hi
  (hr, _) = h1
  hr

def give.step.put(+op: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Nat, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +rh: U32,
  +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +ws: List<&2, Lo.Low>, +pc: U32, +kc: U32, +acc: U32,
  +left: U32, +b: Nat, +ts: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk: L.Le(k, 1n), +s3_1: Bl.Same3(m, m2), +s1_1: SameMem(List.length(&2, Fr.Saved, cs), top, bank, m, m2), +sr_1: SameRegs(m, m2),
  +kb_1: KeepBelow(top, m, m2, Fr.fp.of2(cs, top, bank)),
  +lw: Lo.Lows(ws, m, m2),
  +hgs: St.le.regs(s),
  +hvs_d: Li.Le(List.length(&2, Nt.Wd, vs), d),
  +hd: Li.Le(1n+d, top),
  +hsp: Fr.le.of2(cs),
  +hlt_end: Li.Le(1n+Nat.add(d, Fr.fp.of2(cs, top, bank)), Fr.Frame.end(top)),
  fturn: @+ws0: List<&2, Lo.Low> -> @+m0: Mm.Buffers -> @+x1: U32 -> @+x2: U32 -> @+y1: U32 -> @+y2: U32 ->
    Lo.Lows(ws0, m, m0) -> IsVal(x, xl, xh, x1, x2) -> IsVal(y, yl, yh, y1, y2) ->
    GiveTurn(op, x1, x2, y1, y2, rl, rh, m0),
  +hi2: Sp.Inv(n, top, two, s, vs, cs, bank, m2),
  up: Aw.Up(Md.Steps(k, c, most), m2, left, pc, Fr.of9.of2(cs, top, bank), Fr.of2.of2(cs, top, bank), Fr.from_nat.of3(cs), two, acc, b, Md.Rest{ts, gs, xs, qs}),
  hb: Bl.Block(Out.xs(Cd.Give(op, x, y, d, r)), n, m, pc, kc),
  dec: Sigma<&2, &2, U32, x1 => Sigma<&2, &2, U32, x2 => Sigma<&2, &2, U32, y1 => Sigma<&2, &2, U32, y2 =>
    K.P2(IsVal(x, xl, xh, x1, x2), K.P2(IsVal(y, yl, yh, y1, y2),
      S.Ins(m2, pc, Fr.of9.of2(cs, top, bank), Ma.Op.number(op), U32.or(0, De.or.of2(x, kc, pc, y)), Re.Number(n, Cd.Word32.k{U32.from_nat(d)}), x1, x2, y1, y2)))>>>>,
  can: W.Can.two(m2, 0, St.At(Nat.add(d, Fr.fp.of2(cs, top, bank))), rl, rh)) ->
  PutExact(n, top, two, s, vs, cs, bank, rl, rh, d, top, r, Cd.Give(op, x, y, d, r), 2n, c, m, pc, acc, gs, xs, qs, most):
  (+x1, d1) = dec
  (+x2, d2) = d1
  (+y1, d3) = d2
  (+y2, d4) = d3
  (vx, d5) = d4
  (vy, ins0) = d5
  (+m3, +hp) = can
  -t7 = Sp.Inv(n, top, two, s, vs, cs, bank, m3)
  +t3: Li.Hy = Li.F{Li.C{64n}, Li.V{1n}}
  +t2 = Cd.Give(op, x, y, d, r)
  +t1 = Cd.Out.count(r)
  +sp = List.length(&2, Fr.Saved, cs)
  +t5 = Fr.local.lt.end(sp, top, bank, d, hsp, hd)
  +t4 = Fr.of4.of2(sp, top, bank)
  +fp = Fr.Fp(sp, top, bank)
  +t6 = St.At(Nat.add(d, fp))
  +ee = U32.or(0, De.or.of2(x, kc, pc, y))
  +ins = {(%number.k(n, U32.from_nat(d)) : S.Ins(m2, pc, U32.from_nat(fp), Ma.Op.number(op), ee, _, x1, x2, y1, y2); ins0) :
    S.Ins(m2, pc, U32.from_nat(fp), Ma.Op.number(op), ee, U32.from_nat(d), x1, x2, y1, y2)}
  +hp2 = {(%Equal.sym(U32, S.Place.of2(fp, d), t6, Sp.place.comm(fp, d)) :
    {T.Puts(m2, 0, _, rl, rh) == Some{m3} : Maybe<&2, Mm.Buffers>}; hp) :
    {T.Puts(m2, 0, S.Place.of2(fp, d), rl, rh) == Some{m3} : Maybe<&2, Mm.Buffers>}}
  +at3 = Aw.going(Md.Steps(k, c, most), left, two, pc, U32.from_nat(fp), t4, U32.from_nat(sp), acc, m2, U32.add(pc, 4), U32.from_nat(fp), t4, U32.from_nat(sp), acc, m3, b, ts, gs, xs, qs, most, up,
    fturn(ws)(m2)(x1)(x2)(y1)(y2)(lw)(vx)(vy)(two)(pc)(U32.from_nat(fp))(t4)(U32.from_nat(sp))(acc)(ee)(U32.from_nat(d))(m3)(ins)(hp2))
  +s3_2 = Bl.same3.put(m2, 0, t6, rl, rh, m3, hp, {==})
  +s3 = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m3, 3), Mm.Buffers.at(m2, 3), Mm.Buffers.at(m, 3), s3_2, s3_1)
  +hr2 = inv.room(n, top, two, s, vs, cs, bank, m2, hi2)
  +s1 = same_mem.trans(sp, top, bank, m, m2, m3, s1_1, (+fp3 = Fr.Fp(sp, top, bank); +hd_end2 = {(%K.add.comm(fp3, d) : Li.Le(1n+_, Fr.Frame.end(top)); t5) : Li.Le(1n+Nat.add(d, fp3), Fr.Frame.end(top))}; +hfd3 = Fr.room.fits(m2, top, Nat.add(d, fp3), hr2, hd_end2); +hge6 = Li.le([d, fp3], [t3], Li.C{6n}, Li.P{Li.V{0n}, Li.V{1n}}, (Fr.fp.ge64(sp, top, bank), {==})); (same1.put(m2, 0, St.At(Nat.add(d, fp3)), rl, rh, m3, hp, {==}), (same2.put(m2, 0, St.At(Nat.add(d, fp3)), rl, rh, m3, hp, {==}), (read5.put.ctl(m2, Nat.add(d, fp3), rl, rh, m3, hp, hfd3, hge6), (keep.alt.put.go(top, m2, m3, sp, top, bank, d, rl, rh, hp, hr2, hsp, hd, hfd3, K.le.refl(top)), {\{False: _ => Unit{}; \{True: eb0 => keep.next.put.go(top, m2, m3, sp, top, bank, d, rl, rh, hp, hr2, lt16.le(1n+sp, eb0), hd, hfd3, K.le.refl(top)); \{}}} : @b2: Bool -> @eb2: {Nat.is_lt(1n+sp, 16n) == b2 : Bool} -> KeepBelow(Bool.pick(Nat, b2, top, 0n), m2, m3, Fr.Base(1n+sp, top))}(Nat.is_lt(1n+sp, 16n), {==})))))))
  +hfd = Fr.room.fits(m2, top, Nat.add(d, fp), hr2, hlt_end)
  +hge64 = Li.le([d, fp], [t3], Li.C{64n}, Li.P{Li.V{0n}, Li.V{1n}}, (Fr.fp.ge64(sp, top, bank), {==}))
  +sr = same_regs.trans(m, m2, m3, sr_1, same_regs.put.local.go(8n, m2, m3, Nat.add(d, fp), rl, rh, hp, hfd, hge64, {==}))
  +ko = keep.other.trans(top, d, m, m2, m3, fp, keep.below.to.other(top, d, m, m2, fp, kb_1), (+fp2 = Fr.Fp(sp, top, bank); +hd_end = {(%K.add.comm(fp2, d) : Li.Le(1n+_, Fr.Frame.end(top)); t5) : Li.Le(1n+Nat.add(d, fp2), Fr.Frame.end(top))}; +hfd2 = Fr.room.fits(m2, top, Nat.add(d, fp2), hr2, hd_end); keep.put.other.go(top, m2, m3, sp, top, bank, d, rl, rh, hp, hr2, hsp, hfd2, K.le.refl(top))))
  +hi3 = K.p2.fst(t7, St.Has(n, Nt.Wd.raw{Nil{}}, m3, 0, Nat.add(d, fp)),
    {\{Tuple: calm => \{Tuple: +hr => \{Tuple: his => \{Tuple: hloc => hcalls => (+sp2 = List.length(&2, Fr.Saved, cs); +fp4 = Fr.Fp(sp2, top, bank); +k2 = Nat.add(d, fp4); +hlt_end2 = {(%K.add.comm(fp4, d) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp2, top, bank, d, hsp, hd)) : Li.Le(1n+k2, Fr.Frame.end(top))}; +hk2 = Fr.room.fits(m2, top, k2, hr, hlt_end2); +hge642 = Li.le([d, fp4], [t3], Li.C{64n}, Li.P{Li.V{0n}, Li.V{1n}}, (Fr.fp.ge64(sp2, top, bank), {==})); +hge62 = Li.le([k2], [Li.F{Li.C{64n}, Li.V{0n}}], Li.C{6n}, Li.V{0n}, (hge642, {==})); +hge20 = Li.le([k2], [Li.F{Li.C{64n}, Li.V{0n}}], Li.C{20n}, Li.V{0n}, (hge642, {==})); +hgs_k = Li.le([St.length.of2(s), k2], [Li.F{Li.V{0n}, Li.C{8n}}, t3], Li.P{Li.V{0n}, Li.C{8n}}, Li.V{1n}, (hgs, (hge642, {==}))); +hvs_k = Li.le([List.length(&2, Nt.Wd, vs), d, fp4], [Li.F{Li.V{0n}, Li.V{1n}}], Li.P{Li.V{0n}, Li.V{2n}}, Li.P{Li.V{1n}, Li.V{2n}}, (hvs_d, {==})); +hge_base = Li.le([Fr.Base(sp2, top), fp4, d], [Li.F{Li.V{0n}, Li.V{1n}}], Li.V{0n}, Li.P{Li.V{2n}, Li.V{1n}}, (Fr.fp.ge.base(sp2, top, bank), {==})); +hsp16 = Li.le([sp2], [Li.f.V()], Li.V{0n}, Li.C{16n}, (hsp, {==})); ((St.calm.put.ctl(m2, k2, rl, rh, m3, two, hp, hk2, hge62, calm), (Fr.room.put(m2, 0, St.At(k2), rl, rh, m3, top, hp, hr), (St.is.put.ctl(m2, k2, rl, rh, m3, n, s, hp, hk2, hge20, hgs_k, his), (St.words.put.above(vs, m2, 0, k2, rl, rh, m3, n, fp4, hp, hk2, hvs_k, hloc), Fr.calls.put.above(cs, n, top, m2, k2, rl, rh, m3, hp, hk2, hsp16, hge_base, hcalls))))), (rl, (rh, (Unit{}, W.puts.there(m2, 0, St.At(k2), rl, rh, m3, St.at.ne.next(k2, hk2), hp)))))); \{}}; \{}}; \{}}; \{}} : @hi4: Sp.Inv(n, top, two, s, vs, cs, bank, m2) -> K.P2(t7, St.Has(n, Nt.Wd.raw{Nil{}}, m3, 0, Nat.add(d, Fr.fp.of2(cs, top, bank))))}(hi2))
  +hh3 = W.puts.there(m2, 0, t6, rl, rh, m3, St.at.ne.next(Nat.add(d, fp), hfd), hp)
  {\{Tuple: kc2 => hbr => (+sp3 = List.length(&2, Fr.Saved, cs); +fp5 = Fr.Fp(sp3, top, bank); +o = t2; +ecnt : {Cd.Out.count(o) == U32.inc(t1) : U32} = Equal.trans(U32, Cd.Out.count(o), Cd.Out.count(Cd.Put(op, x, y, d, r)), U32.inc(t1), {\{Cd.Out: _ => _ => _ => {==}; \{}} : @r2: Cd.Out -> {Cd.Out.count(Cd.Out.uses(r2, d)) == Cd.Out.count(r2) : U32}}(Cd.Put(op, x, y, d, r)), out.count.ins(r, Te2.Instr.k(op, x, y, d))); +epc : {U32.add(pc, 4) == JumpTarget.count(pc, o, r) : U32} = (%Equal.sym(U32, Cd.Out.count(o), U32.inc(t1), ecnt) : {U32.add(pc, 4) == JumpTarget(pc, _, t1) : U32}; jump.inc.self(pc, t1)); (1n+k, (m3, (kc2, (hk, (s3, (s1, (sr, (ko, (hi3, (hh3, (hbr, (%Equal.sym(Md.Cfg, Md.Steps(1n+k, c, most), Md.Step.Steps(k, c, most), Sp.steps.succ(k, c, most)) : Aw.At(_, m3, JumpTarget.count(pc, o, r), U32.from_nat(fp5), Fr.of4.of2(sp3, top, bank), U32.from_nat(sp3), two, acc, gs, xs, qs); %epc : Aw.At(Md.Step.Steps(k, c, most), m3, _, U32.from_nat(fp5), Fr.of4.of2(sp3, top, bank), U32.from_nat(sp3), two, acc, gs, xs, qs); at3))))))))))))); \{}} : @peeled2: Sigma<&2, &2, U32, kc22 => Bl.Block(Out.xs(r), n, m3, JumpTarget(pc, Cd.Out.count(t2), t1), kc22)> -> PutExact(n, top, two, s, vs, cs, bank, rl, rh, d, top, r, t2, 2n, c, m, pc, acc, gs, xs, qs, most)}(peel.give(op, x, y, d, r)(n)(m3)(pc)(kc)(Bl.block.same3(Out.xs(t2), n, m, m3, pc, kc, s3, hb)))

# LAW: Execute any Cd.Give(op, x, y, d, r) instruction in <= 2 model steps, yielding exact halves (rl, rh)
def give.step.exact(+op: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Nat, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +rh: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: St.le.regs(s),
  +hvs_d: Li.Le(List.length(&2, Nt.Wd, vs), d),
  +hd: Li.Le(1n+d, top),
  +hsp: Fr.le.of2(cs),
  +hcomp: Compat(x, y),
  +rbx: RefBound(x, top), +rby: RefBound(y, top),
  rmx: RefMatch(x, n, m, Fr.fp.of2(cs, top, bank), xl, xh),
  rmy: RefMatch(y, n, m, Fr.fp.of2(cs, top, bank), yl, yh),
  fturn: @+ws: List<&2, Lo.Low> -> @+m2: Mm.Buffers -> @+x1: U32 -> @+x2: U32 -> @+y1: U32 -> @+y2: U32 ->
    Lo.Lows(ws, m, m2) -> IsVal(x, xl, xh, x1, x2) -> IsVal(y, yl, yh, y1, y2) ->
    GiveTurn(op, x1, x2, y1, y2, rl, rh, m2),
  +hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  +hb: Bl.Block(Out.xs(Cd.Give(op, x, y, d, r)), n, m, pc, kc),
  at: Fr.at.Fp(c, m, pc, cs, top, bank, two, acc, gs, xs, qs)) ->
  PutExact(n, top, two, s, vs, cs, bank, rl, rh, d, top, r, Cd.Give(op, x, y, d, r), 2n, c, m, pc, acc, gs, xs, qs, most):
  (calm, hi1) = hi
  (hr, _) = hi1
  +sp = List.length(&2, Fr.Saved, cs)
  +htop = Li.le([d, top], [Li.f.P()], Li.C{1n}, Li.V{1n}, (hd, {==}))
  +nz = Fr.fp.ne0(m, sp, top, bank, hr, hsp, htop)
  {\{Tuple: k => \{Tuple: +m22 => \{Tuple: +ws2 => \{Tuple: left => \{Tuple: b => \{Tuple: ts => \{Tuple: hk => \{Tuple: +lw => \{Tuple: calm2 => \{Tuple: er5 => up => (+hr3 = inv.room(n, top, two, s, vs, cs, bank, m, hi); +sp2 = List.length(&2, Fr.Saved, cs); +fp = Fr.Fp(sp2, top, bank); +s3_1 = Bl.same3.low(ws2, m, m22, lw); +s1_1 = same_mem.low(ws2, m, m22, sp2, top, bank, lw, er5, hr3, hsp); +sr_1 = same_regs.low(ws2, m, m22, lw); +kb_1 = keep.low(ws2, m, m22, sp2, top, bank, lw, hr3, hsp); +hvs_le = Li.le([List.length(&2, Nt.Wd, vs), d, top], [Li.F{Li.V{0n}, Li.V{1n}}, Li.f.P6()], Li.V{0n}, Li.V{2n}, (hvs_d, (hd, {==}))); +hi2 = Sp.inv.low(n, top, two, s, vs, cs, bank, ws2, m, m22, lw, hgs, hvs_le, hsp, calm2, hi); +hr2 = inv.room(n, top, two, s, vs, cs, bank, m22, hi2); +rmx2 = ref.match.low(x, n, ws2, m, m22, sp2, top, bank, xl, xh, lw, hr3, hsp, rbx, rmx); +rmy2 = ref.match.low(y, n, ws2, m, m22, sp2, top, bank, yl, yh, lw, hr3, hsp, rby, rmy); +o = Cd.Give(op, x, y, d, r); +hb2 = Bl.block.same3(Out.xs(o), n, m, m22, pc, kc, s3_1, hb); +hb2_c : Bl.Block(Con{Te2.Instr.k(op, x, y, d), Out.xs(r)}, n, m22, pc, kc) = (%out.xs.ins(r, Te2.Instr.k(op, x, y, d)) : Bl.Block(_, n, m22, pc, kc); %out.xs.uses(Cd.Put(op, x, y, d, r), d) : Bl.Block(_, n, m22, pc, kc); hb2); +hlt_end = {(%K.add.comm(fp, d) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp2, top, bank, d, hsp, hd)) : Li.Le(1n+Nat.add(d, fp), Fr.Frame.end(top))}; give.step.put(op, x, y, d, r, n, top, two, s, vs, cs, bank, xl, xh, yl, yh, rl, rh, c, k, m, m22, ws2, pc, kc, acc, left, b, ts, gs, xs, qs, most, hk, s3_1, s1_1, sr_1, kb_1, lw, hgs, hvs_d, hd, hsp, hlt_end, fturn, hi2, up, hb, decode.ins(op, x, y, Cd.Word32.k{U32.from_nat(d)}, Out.xs(r), n, m22, pc, kc, fp, xl, xh, yl, yh, hcomp, rmx2, rmy2, hb2_c), Fr.room.can(m22, top, Nat.add(d, fp), rl, rh, hr2, hlt_end))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @wk9: WokeCalm5(c, m, pc, Fr.of9.of2(cs, top, bank), Fr.of2.of2(cs, top, bank), Fr.from_nat.of3(cs), two, acc, gs, xs, qs, most) -> PutExact(n, top, two, s, vs, cs, bank, rl, rh, d, top, r, Cd.Give(op, x, y, d, r), 2n, c, m, pc, acc, gs, xs, qs, most)}(wake.same5(c, m, pc, Fr.of6.of2(sp, top, bank), Fr.of4.of2(sp, top, bank), U32.from_nat(sp), two, acc, gs, xs, qs, most, calm, nz, at))

# LAW: Execute any Cd.Give(op, x, y, d, r) instruction in <= 2 model steps
def give.step(+op: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Nat, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +w: Nt.Wd, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +rh: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: St.le.regs(s),
  +hvs_d: Li.Le(List.length(&2, Nt.Wd, vs), d),
  +hd: Li.Le(1n+d, top),
  +hsp: Fr.le.of2(cs),
  +hcomp: Compat(x, y),
  +rbx: RefBound(x, top), +rby: RefBound(y, top),
  rmx: RefMatch(x, n, m, Fr.fp.of2(cs, top, bank), xl, xh),
  rmy: RefMatch(y, n, m, Fr.fp.of2(cs, top, bank), yl, yh),
  rw: Re.Is(n, w, rl, rh),
  fturn: @+ws: List<&2, Lo.Low> -> @+m2: Mm.Buffers -> @+x1: U32 -> @+x2: U32 -> @+y1: U32 -> @+y2: U32 ->
    Lo.Lows(ws, m, m2) -> IsVal(x, xl, xh, x1, x2) -> IsVal(y, yl, yh, y1, y2) ->
    GiveTurn(op, x1, x2, y1, y2, rl, rh, m2),
  +hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  hb: Bl.Block(Out.xs(Cd.Give(op, x, y, d, r)), n, m, pc, kc),
  at: Fr.at.Fp(c, m, pc, cs, top, bank, two, acc, gs, xs, qs)) ->
  PutRes(n, top, two, s, vs, cs, bank, w, d, top, r, Cd.Give(op, x, y, d, r), 2n, c, m, pc, acc, gs, xs, qs, most):
  {\{Tuple: k => \{Tuple: m22 => \{Tuple: kc2 => \{Tuple: hk => \{Tuple: s3 => \{Tuple: s1 => \{Tuple: sr => \{Tuple: ko => \{Tuple: hi2 => \{Tuple: hh => e10 => (k, (m22, (kc2, (hk, (s3, (s1, (sr, (ko, (hi2, ((rl, (rh, (rw, hh))), e10)))))))))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @ex2: PutExact(n, top, two, s, vs, cs, bank, rl, rh, d, top, r, Cd.Give(op, x, y, d, r), 2n, c, m, pc, acc, gs, xs, qs, most) -> PutRes(n, top, two, s, vs, cs, bank, w, d, top, r, Cd.Give(op, x, y, d, r), 2n, c, m, pc, acc, gs, xs, qs, most)}(give.step.exact(op, x, y, d, r, n, top, two, s, vs, cs, bank, xl, xh, yl, yh, rl, rh, c, m, pc, kc, acc, gs, xs, qs, most, hgs, hvs_d, hd, hsp, hcomp, rbx, rby, rmx, rmy, fturn, hi, hb, at))

# Pure jump result (no local/memory writes, preserves everything; pure Data!)
def JumpRes(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +pc_out: U32, +budget: Nat,
  -c: Md.Cfg, +m: Mm.Buffers, +acc: U32, -gs: List<&2, Maybe<&2, Nat>>, -xs: Md.Bytes(), -qs: Md.Bytes(), -most: U32) -> Data:
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 =>
    K.P2(L.Le(k, budget),
      K.P2(Bl.Same3(m, m2),
        K.P2(SameMem(sp, top, bank, m, m2),
          K.P2(SameRegs(m, m2),
            K.P2(KeepBelow(top, m, m2, fp),
              K.P2(Sp.Inv(n, top, two, s, vs, cs, bank, m2),
                Aw.At(Md.Steps(k, c, most), m2, pc_out, U32.from_nat(fp), Fr.of4.of2(sp, top, bank), U32.from_nat(sp), two, acc, gs, xs, qs)))))))>>

def go.step.woke(+k_tgt: U32, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: St.le.regs(s),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Fr.le.of2(cs),
  +hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  hb: Bl.Block(Out.xs(Cd.Go(k_tgt, r)), n, m, pc, kc),
  wk: WokeCalm5(c, m, pc, Fr.of9.of2(cs, top, bank), Fr.of2.of2(cs, top, bank), Fr.from_nat.of3(cs), two, acc, gs, xs, qs, most)) ->
  JumpRes(n, top, two, s, vs, cs, bank, JumpTarget(pc, Cd.Out.count(Cd.Go(k_tgt, r)), k_tgt), 2n, c, m, acc, gs, xs, qs, most):
  (+k, wk1) = wk
  (+m2, wk2) = wk1
  (+ws, wk3) = wk2
  (+left, wk4) = wk3
  (+b, wk5) = wk4
  (+ts, wk6) = wk5
  (+hk, wk7) = wk6
  (+lw, wk8) = wk7
  (calm2, (er5, up)) = wk8
  +t2 = Te2.Instr.go(k_tgt, r)
  +hr = inv.room(n, top, two, s, vs, cs, bank, m, hi)
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +s3 = Bl.same3.low(ws, m, m2, lw)
  +s1 = same_mem.low(ws, m, m2, sp, top, bank, lw, er5, hr, hsp)
  +sr = same_regs.low(ws, m, m2, lw)
  +kb = keep.low(ws, m, m2, sp, top, bank, lw, hr, hsp)
  +hi2 = Sp.inv.low(n, top, two, s, vs, cs, bank, ws, m, m2, lw, hgs, hvs, hsp, calm2, hi)
  +o = Cd.Go(k_tgt, r)
  +hb2 = Bl.block.same3(Out.xs(o), n, m, m2, pc, kc, s3, hb)
  +hb2_c : Bl.Block(Con{t2, Out.xs(r)}, n, m2, pc, kc) =
    (%out.xs.ins(r, t2) : Bl.Block(_, n, m2, pc, kc); hb2)
  {\{Tuple: +x1 => \{Tuple: +x2 => \{Tuple: +y1 => \{Tuple: +y2 => \{Tuple: _ => \{Tuple: _ => ins => (+sp2 = List.length(&2, Fr.Saved, cs); +t1 = Fr.of4.of2(sp2, top, bank); +fp2 = Fr.Fp(sp2, top, bank); +o2 = Cd.Go(k_tgt, r); +dv = Re.Number(n, Cd.Far(k_tgt, r)); +at2 = Aw.going(Md.Steps(k, c, most), left, two, pc, U32.from_nat(fp2), t1, U32.from_nat(sp2), acc, m2, U32.add(pc, dv), U32.from_nat(fp2), t1, U32.from_nat(sp2), acc, m2, b, ts, gs, xs, qs, most, up, D.none(61, two, pc, U32.from_nat(fp2), t1, U32.from_nat(sp2), acc, 0, dv, x1, x2, y1, y2, m2, False{}, U32.add(pc, dv), U32.from_nat(fp2), t1, U32.from_nat(sp2), acc, dv, x1, x2, U32.from_nat(fp2), m2, ins, Ch.go(two, pc, U32.from_nat(fp2), t1, U32.from_nat(sp2), acc, 0, dv, x1, x2, y1, y2, m2), ({==}, {==}))); +epc : {U32.add(pc, dv) == JumpTarget(pc, Cd.Out.count(o2), k_tgt) : U32} = (%Equal.sym(U32, Cd.Out.count(o2), U32.inc(Cd.Out.count(r)), out.count.ins(r, t2)) : {U32.add(pc, dv) == JumpTarget(pc, _, k_tgt) : U32}; jump.far(n, pc, k_tgt, r)); (1n+k, (m2, (hk, (s3, (s1, (sr, (kb, (hi2, (%Equal.sym(Md.Cfg, Md.Steps(1n+k, c, most), Md.Step.Steps(k, c, most), Sp.steps.succ(k, c, most)) : Aw.At(_, m2, JumpTarget(pc, Cd.Out.count(o2), k_tgt), U32.from_nat(fp2), t1, U32.from_nat(sp2), two, acc, gs, xs, qs); %epc : Aw.At(Md.Step.Steps(k, c, most), m2, _, U32.from_nat(fp2), t1, U32.from_nat(sp2), two, acc, gs, xs, qs); at2)))))))))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @dec2: Sigma<&2, &2, U32, x12 => Sigma<&2, &2, U32, x22 => Sigma<&2, &2, U32, y12 => Sigma<&2, &2, U32, y22 => K.P2(IsVal(Cd.Ref.any{}, 0, 0, x12, x22), K.P2(IsVal(Cd.Ref.any{}, 0, 0, y12, y22), S.Ins(m2, pc, Fr.of9.of2(cs, top, bank), 61, 0, Re.Number(n, Cd.Far(k_tgt, r)), x12, x22, y12, y22)))>>>> -> JumpRes(n, top, two, s, vs, cs, bank, JumpTarget(pc, Cd.Out.count(Cd.Go(k_tgt, r)), k_tgt), 2n, c, m, acc, gs, xs, qs, most)}(decode.ins(Ma.Op.go{}, Cd.Ref.any{}, Cd.Ref.any{}, Cd.Far(k_tgt, r), Out.xs(r), n, m2, pc, kc, fp, 0, 0, 0, 0, Unit{}, Unit{}, Unit{}, hb2_c))

# LAW: Execute Cd.Go(k_tgt, r) in <= 2 model steps, jumping to JumpTarget(pc, count, k_tgt)
def go.step(+k_tgt: U32, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: St.le.regs(s),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +htop: Li.Le(1n, top),
  +hsp: Fr.le.of2(cs),
  +hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  hb: Bl.Block(Out.xs(Cd.Go(k_tgt, r)), n, m, pc, kc),
  at: Fr.at.Fp(c, m, pc, cs, top, bank, two, acc, gs, xs, qs)) ->
  JumpRes(n, top, two, s, vs, cs, bank, JumpTarget(pc, Cd.Out.count(Cd.Go(k_tgt, r)), k_tgt), 2n, c, m, acc, gs, xs, qs, most):
  (calm, hi1) = hi
  (hr, _) = hi1
  +sp = List.length(&2, Fr.Saved, cs)
  +nz = Fr.fp.ne0(m, sp, top, bank, hr, hsp, htop)
  go.step.woke(k_tgt, r, n, top, two, s, vs, cs, bank, c, m, pc, kc, acc, gs, xs, qs, most, hgs, hvs, hsp, hi, hb,
    wake.same5(c, m, pc, Fr.of6.of2(sp, top, bank), Fr.of4.of2(sp, top, bank), U32.from_nat(sp), two, acc, gs, xs, qs, most, calm, nz, at))

# Test operations (clean 6-constructor BaseTest + TestOp) and Steps.put
# ---------------------------------------------------------------------

type BaseTest is Data:
  BaseTest.eq{}
  BaseTest.lt{}
  BaseTest.kind{}
  BaseTest.high{}
  BaseTest.low{}
  BaseTest.near{}

def BaseTest.op(bt: BaseTest) -> Ma.Op:
  match bt:
    case BaseTest.eq{}: Ma.Op.eq{}
    case BaseTest.lt{}: Ma.Op.lt{}
    case BaseTest.kind{}: Ma.Op.kind{}
    case BaseTest.high{}: Ma.Op.high{}
    case BaseTest.low{}: Ma.Op.low{}
    case BaseTest.near{}: Ma.Op.near{}

def BaseTest.eval(bt: BaseTest, +x1: U32, +x2: U32, +y1: U32, +y2: U32) -> Bool:
  match bt:
    case BaseTest.eq{}:
      U32.is_eq(x1, y1) && U32.is_eq(x2, y2)
    case BaseTest.lt{}:
      U32.is_lt(x2, y2) || (U32.is_eq(x2, y2) && U32.is_lt(x1, y1))
    case BaseTest.kind{}:
      U32.is_lt(U32.sub(O.Right(x2, 7n), y1), y2)
    case BaseTest.high{}:
      U32.is_eq(U32.and(x2, y1), y2)
    case BaseTest.low{}:
      U32.is_eq(U32.and(x1, y1), y2)
    case BaseTest.near{}:
      Me.is_eq.of2(x2, y2, x1, y1) && U32.is_ne(U32.sub(x1, y1), 4294967295)

type TestOp is Data:
  TestOp{bt: BaseTest, neg: Bool}

def TestOp.kind() -> TestOp:
  TestOp{BaseTest.kind{}, False{}}


def TestOp.op(to: TestOp) -> Ma.Op:
  match to:
    case TestOp{bt, False{}}:
      BaseTest.op(bt)
    case TestOp{bt, True{}}:
      Ma.Op.no{BaseTest.op(bt)}

def TestOp.eval(to: TestOp, x1: U32, x2: U32, y1: U32, y2: U32) -> Bool:
  match to:
    case TestOp{bt, False{}}:
      BaseTest.eval(bt, x1, x2, y1, y2)
    case TestOp{bt, True{}}:
      Bool.not(BaseTest.eval(bt, x1, x2, y1, y2))

def base.test.turn(bt: BaseTest, +neg: Bool, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers,
  +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e: U32, +d: U32,
  ins: S.Ins(m, pc, fp, Ts.Test(Ma.Op.number(BaseTest.op(bt)), neg), e, d, x1, x2, y1, y2)) ->
  S.Turns(two, pc, fp, alt, sp, acc, m, False{}, Ts.Next(neg, BaseTest.eval(bt, x1, x2, y1, y2), pc, d), fp, alt, sp, acc, m):
  match bt ins:
    case BaseTest.eq{} ins0:
      Ts.turn(0, neg, BaseTest.eval(bt, x1, x2, y1, y2), x1, x2, y1, y2, m, two, pc, fp, alt, sp, acc, e, d, ins0, Ts.eq(x1, x2, y1, y2, m, neg, two, pc, fp, alt, sp, acc, e, d), ({==}, ({==}, ({==}, {==}))))
    case BaseTest.lt{} ins0:
      Ts.turn(1, neg, BaseTest.eval(bt, x1, x2, y1, y2), x1, x2, y1, y2, m, two, pc, fp, alt, sp, acc, e, d, ins0, Ts.lt(x1, x2, y1, y2, m, neg, two, pc, fp, alt, sp, acc, e, d), ({==}, ({==}, ({==}, {==}))))
    case BaseTest.kind{} ins0:
      Ts.turn(2, neg, BaseTest.eval(bt, x1, x2, y1, y2), x1, x2, y1, y2, m, two, pc, fp, alt, sp, acc, e, d, ins0, Ts.kind(x1, x2, y1, y2, m, neg, two, pc, fp, alt, sp, acc, e, d), ({==}, ({==}, ({==}, {==}))))
    case BaseTest.high{} ins0:
      Ts.turn(3, neg, BaseTest.eval(bt, x1, x2, y1, y2), x1, x2, y1, y2, m, two, pc, fp, alt, sp, acc, e, d, ins0, Ts.high(x1, x2, y1, y2, m, neg, two, pc, fp, alt, sp, acc, e, d), ({==}, ({==}, ({==}, {==}))))
    case BaseTest.low{} ins0:
      Ts.turn(4, neg, BaseTest.eval(bt, x1, x2, y1, y2), x1, x2, y1, y2, m, two, pc, fp, alt, sp, acc, e, d, ins0, Ts.low(x1, x2, y1, y2, m, neg, two, pc, fp, alt, sp, acc, e, d), ({==}, ({==}, ({==}, {==}))))
    case BaseTest.near{} ins0:
      Ts.turn(5, neg, BaseTest.eval(bt, x1, x2, y1, y2), x1, x2, y1, y2, m, two, pc, fp, alt, sp, acc, e, d, ins0, Ts.near(x1, x2, y1, y2, m, neg, two, pc, fp, alt, sp, acc, e, d), ({==}, ({==}, ({==}, {==}))))

def isval.eq(r: Cd.Ref, +lo: U32, +hi: U32, +v1: U32, +v2: U32, na: NotAny(r), iv: IsVal(r, lo, hi, v1, v2)) ->
  K.P2({v1 == lo : U32}, {v2 == hi : U32}):
  match r na iv:
    case Cd.Ref.any{} e _: Empty.absurd(K.P2({v1 == lo : U32}, {v2 == hi : U32}), e)
    case Cd.Ref.local{_} _ p: p
    case Cd.Ref.const{_, _} _ p: p
    case Cd.Ref.cell{_, _} _ p: p
    case Cd.Ref.reg{_} _ p: p

def test.step.woke(+to: TestOp, +x: Cd.Ref, +y: Cd.Ref, +k_tgt: U32, +r: Cd.Out, +res: Bool,
  +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: St.le.regs(s),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Fr.le.of2(cs),
  +heval: {TestOp.eval(to, xl, xh, yl, yh) == res : Bool},
  +nax: NotAny(x), +nay: NotAny(y),
  +hcomp: Compat(x, y), +rbx: RefBound(x, top), +rby: RefBound(y, top),
  rmx: RefMatch(x, n, m, Fr.fp.of2(cs, top, bank), xl, xh),
  rmy: RefMatch(y, n, m, Fr.fp.of2(cs, top, bank), yl, yh),
  +hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  hb: Bl.Block(Out.xs(Cd.Test(TestOp.op(to), x, y, k_tgt, r)), n, m, pc, kc),
  wk: WokeCalm5(c, m, pc, Fr.of9.of2(cs, top, bank), Fr.of2.of2(cs, top, bank), Fr.from_nat.of3(cs), two, acc, gs, xs, qs, most)) ->
  JumpRes(n, top, two, s, vs, cs, bank, Bool.pick(U32, res, U32.add(pc, 4), JumpTarget(pc, Cd.Out.count(Cd.Test(TestOp.op(to), x, y, k_tgt, r)), k_tgt)), 2n, c, m, acc, gs, xs, qs, most):
  (+k, wk1) = wk
  (+m2, wk2) = wk1
  (+ws, wk3) = wk2
  (+left, wk4) = wk3
  (+b, wk5) = wk4
  (+ts, wk6) = wk5
  (+hk, wk7) = wk6
  (+lw, wk8) = wk7
  (calm2, (er5, up)) = wk8
  +t7 = Cd.Far(k_tgt, r)
  -t6 = Md.Step.Steps(k, c, most)
  +t4 = Cd.Test(TestOp.op(to), x, y, k_tgt, r)
  +t2: Cd.Instr = Cd.Instr{TestOp.op(to), x, y, 0, t7}
  +hr = inv.room(n, top, two, s, vs, cs, bank, m, hi)
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +s3 = Bl.same3.low(ws, m, m2, lw)
  +s1 = same_mem.low(ws, m, m2, sp, top, bank, lw, er5, hr, hsp)
  +sr = same_regs.low(ws, m, m2, lw)
  +kb = keep.low(ws, m, m2, sp, top, bank, lw, hr, hsp)
  +hi2 = Sp.inv.low(n, top, two, s, vs, cs, bank, ws, m, m2, lw, hgs, hvs, hsp, calm2, hi)
  +rmx2 = ref.match.low(x, n, ws, m, m2, sp, top, bank, xl, xh, lw, hr, hsp, rbx, rmx)
  +rmy2 = ref.match.low(y, n, ws, m, m2, sp, top, bank, yl, yh, lw, hr, hsp, rby, rmy)
  +o = t4
  +hb2 = Bl.block.same3(Out.xs(o), n, m, m2, pc, kc, s3, hb)
  +hb2_c : Bl.Block(Con{t2, Out.xs(r)}, n, m2, pc, kc) =
    (%out.xs.ins(r, t2) : Bl.Block(_, n, m2, pc, kc); hb2)
  {\{Tuple: +x1 => \{Tuple: +x2 => \{Tuple: +y1 => \{Tuple: +y2 => (+t5 = TestOp.eval(to, x1, x2, y1, y2); \{Tuple: vx => \{Tuple: vy => ins => (+sp2 = List.length(&2, Fr.Saved, cs); +t1 = Fr.of4.of2(sp2, top, bank); +fp2 = Fr.Fp(sp2, top, bank); +o2 = t4; -t3 = JumpTarget(pc, Cd.Out.count(o2), k_tgt); +eqx = isval.eq(x, xl, xh, x1, x2, nax, vx); +ex1 = K.p2.fst({x1 == xl : U32}, {x2 == xh : U32}, eqx); +ex2 = K.p2.snd({x1 == xl : U32}, {x2 == xh : U32}, eqx); +eqy = isval.eq(y, yl, yh, y1, y2, nay, vy); +ey1 = K.p2.fst({y1 == yl : U32}, {y2 == yh : U32}, eqy); +ey2 = K.p2.snd({y1 == yl : U32}, {y2 == yh : U32}, eqy); +dv = Re.Number(n, t7); +ee = U32.or(0, De.or.of2(x, kc, pc, y)); +at2 = Aw.going(Md.Steps(k, c, most), left, two, pc, U32.from_nat(fp2), t1, U32.from_nat(sp2), acc, m2, Bool.pick(U32, t5, U32.add(pc, 4), U32.add(pc, dv)), U32.from_nat(fp2), t1, U32.from_nat(sp2), acc, m2, b, ts, gs, xs, qs, most, up, {\{TestOp: +bt => \{False: ins0 => base.test.turn(bt, False{}, x1, x2, y1, y2, m2, two, pc, U32.from_nat(fp2), t1, U32.from_nat(sp2), acc, ee, dv, ins0); \{True: ins0 => base.test.turn(bt, True{}, x1, x2, y1, y2, m2, two, pc, U32.from_nat(fp2), t1, U32.from_nat(sp2), acc, ee, dv, ins0); \{}}}; \{}} : @to2: TestOp -> @ins2: S.Ins(m2, pc, U32.from_nat(fp2), Ma.Op.number(TestOp.op(to2)), ee, dv, x1, x2, y1, y2) -> S.Turns(two, pc, U32.from_nat(fp2), t1, U32.from_nat(sp2), acc, m2, False{}, Bool.pick(U32, TestOp.eval(to2, x1, x2, y1, y2), U32.add(pc, 4), U32.add(pc, dv)), U32.from_nat(fp2), t1, U32.from_nat(sp2), acc, m2)}(to, ins)); +eev : {t5 == res : Bool} = (%Equal.sym(U32, x1, xl, ex1) : {TestOp.eval(to, _, x2, y1, y2) == res : Bool}; %Equal.sym(U32, x2, xh, ex2) : {TestOp.eval(to, xl, _, y1, y2) == res : Bool}; %Equal.sym(U32, y1, yl, ey1) : {TestOp.eval(to, xl, xh, _, y2) == res : Bool}; %Equal.sym(U32, y2, yh, ey2) : {TestOp.eval(to, xl, xh, yl, _) == res : Bool}; heval); +efar : {U32.add(pc, dv) == t3 : U32} = (%Equal.sym(U32, Cd.Out.count(o2), U32.inc(Cd.Out.count(r)), out.count.ins(r, t2)) : {U32.add(pc, dv) == JumpTarget(pc, _, k_tgt) : U32}; jump.far(n, pc, k_tgt, r)); (1n+k, (m2, (hk, (s3, (s1, (sr, (kb, (hi2, (%Equal.sym(Md.Cfg, Md.Steps(1n+k, c, most), t6, Sp.steps.succ(k, c, most)) : Aw.At(_, m2, Bool.pick(U32, res, U32.add(pc, 4), t3), U32.from_nat(fp2), t1, U32.from_nat(sp2), two, acc, gs, xs, qs); %eev : Aw.At(t6, m2, Bool.pick(U32, _, U32.add(pc, 4), t3), U32.from_nat(fp2), t1, U32.from_nat(sp2), two, acc, gs, xs, qs); %efar : Aw.At(t6, m2, Bool.pick(U32, t5, U32.add(pc, 4), _), U32.from_nat(fp2), t1, U32.from_nat(sp2), two, acc, gs, xs, qs); at2)))))))))); \{}}; \{}}); \{}}; \{}}; \{}}; \{}} : @dec2: Sigma<&2, &2, U32, x12 => Sigma<&2, &2, U32, x22 => Sigma<&2, &2, U32, y12 => Sigma<&2, &2, U32, y22 => K.P2(IsVal(x, xl, xh, x12, x22), K.P2(IsVal(y, yl, yh, y12, y22), S.Ins(m2, pc, Fr.of9.of2(cs, top, bank), Ma.Op.number(TestOp.op(to)), U32.or(0, De.or.of2(x, kc, pc, y)), Re.Number(n, t7), x12, x22, y12, y22)))>>>> -> JumpRes(n, top, two, s, vs, cs, bank, Bool.pick(U32, res, U32.add(pc, 4), JumpTarget(pc, Cd.Out.count(t4), k_tgt)), 2n, c, m, acc, gs, xs, qs, most)}(decode.ins(TestOp.op(to), x, y, t7, Out.xs(r), n, m2, pc, kc, fp, xl, xh, yl, yh, hcomp, rmx2, rmy2, hb2_c))

# LAW: Execute Cd.Test(TestOp.op(to), x, y, k_tgt, r) in <= 2 model steps
def test.step(+to: TestOp, +x: Cd.Ref, +y: Cd.Ref, +k_tgt: U32, +r: Cd.Out, +res: Bool,
  +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: St.le.regs(s),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +htop: Li.Le(1n, top),
  +hsp: Fr.le.of2(cs),
  +heval: {TestOp.eval(to, xl, xh, yl, yh) == res : Bool},
  +nax: NotAny(x), +nay: NotAny(y),
  +hcomp: Compat(x, y), +rbx: RefBound(x, top), +rby: RefBound(y, top),
  rmx: RefMatch(x, n, m, Fr.fp.of2(cs, top, bank), xl, xh),
  rmy: RefMatch(y, n, m, Fr.fp.of2(cs, top, bank), yl, yh),
  +hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  hb: Bl.Block(Out.xs(Cd.Test(TestOp.op(to), x, y, k_tgt, r)), n, m, pc, kc),
  at: Fr.at.Fp(c, m, pc, cs, top, bank, two, acc, gs, xs, qs)) ->
  JumpRes(n, top, two, s, vs, cs, bank, Bool.pick(U32, res, U32.add(pc, 4), JumpTarget(pc, Cd.Out.count(Cd.Test(TestOp.op(to), x, y, k_tgt, r)), k_tgt)), 2n, c, m, acc, gs, xs, qs, most):
  (calm, hi1) = hi
  (hr, _) = hi1
  +sp = List.length(&2, Fr.Saved, cs)
  +nz = Fr.fp.ne0(m, sp, top, bank, hr, hsp, htop)
  test.step.woke(to, x, y, k_tgt, r, res, n, top, two, s, vs, cs, bank, xl, xh, yl, yh, c, m, pc, kc, acc, gs, xs, qs, most,
    hgs, hvs, hsp, heval, nax, nay, hcomp, rbx, rby, rmx, rmy, hi, hb,
    wake.same5(c, m, pc, Fr.of6.of2(sp, top, bank), Fr.of4.of2(sp, top, bank), U32.from_nat(sp), two, acc, gs, xs, qs, most, calm, nz, at))

# Step readiness and StepsEval for Steps.put
def StepReady(st: Cd.Step, +n: Re.Nums, +m: Mm.Buffers, +fp: Nat, +top: Nat, +b: Bool) -> Data:
  match st:
    case Cd.Step.need{o, x, y}:
      Sigma<&2, &2, TestOp, to => Sigma<&2, &2, U32, xl => Sigma<&2, &2, U32, xh => Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh =>
        K.P2({o == TestOp.op(to) : Ma.Op},
          K.P2({TestOp.eval(to, xl, xh, yl, yh) == b : Bool},
            K.P2(NotAny(x), K.P2(NotAny(y), K.P2(Compat(x, y), K.P2(RefBound(x, top), K.P2(RefBound(y, top),
              K.P2(RefMatch(x, n, m, fp, xl, xh), RefMatch(y, n, m, fp, yl, yh)))))))))>>>>>
    case Cd.Step.hit{o, x, y}:
      Sigma<&2, &2, BaseTest, bt => Sigma<&2, &2, U32, xl => Sigma<&2, &2, U32, xh => Sigma<&2, &2, U32, yl => Sigma<&2, &2, U32, yh =>
        K.P2({o == BaseTest.op(bt) : Ma.Op},
          K.P2({BaseTest.eval(bt, xl, xh, yl, yh) == b : Bool},
            K.P2(NotAny(x), K.P2(NotAny(y), K.P2(Compat(x, y), K.P2(RefBound(x, top), K.P2(RefBound(y, top),
              K.P2(RefMatch(x, n, m, fp, xl, xh), RefMatch(y, n, m, fp, yl, yh)))))))))>>>>>

def StepsEval(ss: List<&2, Cd.Step>, +n: Re.Nums, +m: Mm.Buffers, +fp: Nat, +top: Nat, +res: Bool) -> Data:
  match ss:
    case Nil{}:
      K.Yes(res)
    case Con{Cd.Step.need{o, x, y}, rest}:
      Sigma<&2, &2, Bool, b =>
        K.P2(StepReady(Cd.Step.need{o, x, y}, n, m, fp, top, b),
          Bool.pick(Data, b, StepsEval(rest, n, m, fp, top, res), K.No(res)))>
    case Con{Cd.Step.hit{o, x, y}, rest}:
      Sigma<&2, &2, Bool, b =>
        K.P2(StepReady(Cd.Step.hit{o, x, y}, n, m, fp, top, b),
          Bool.pick(Data, b, K.Yes(res), StepsEval(rest, n, m, fp, top, res)))>

def step.ready.keep(st: Cd.Step, +n: Re.Nums, +m: Mm.Buffers, +m2: Mm.Buffers, +fp: Nat, +top: Nat, +b: Bool,
  +s1: Same1(m, m2), +sr: SameRegs(m, m2), +kb: KeepBelow(top, m, m2, fp), h: StepReady(st, n, m, fp, top, b)) ->
  StepReady(st, n, m2, fp, top, b):
  match st h:
    case Cd.Step.need{_, +x, +y} Tuple{+to, Tuple{+xl, Tuple{+xh, Tuple{+yl, Tuple{+yh, Tuple{eo, Tuple{hev, Tuple{nax, Tuple{nay, Tuple{hc, Tuple{+rbx, Tuple{+rby, Tuple{rmx, rmy}}}}}}}}}}}}}:
      (to, (xl, (xh, (yl, (yh, (eo, (hev, (nax, (nay, (hc, (rbx, (rby,
        (ref.match.keep_below(x, n, m, m2, fp, top, xl, xh, s1, sr, kb, rbx, rmx),
         ref.match.keep_below(y, n, m, m2, fp, top, yl, yh, s1, sr, kb, rby, rmy))))))))))))))
    case Cd.Step.hit{_, +x, +y} Tuple{+bt, Tuple{+xl, Tuple{+xh, Tuple{+yl, Tuple{+yh, Tuple{eo, Tuple{hev, Tuple{nax, Tuple{nay, Tuple{hc, Tuple{+rbx, Tuple{+rby, Tuple{rmx, rmy}}}}}}}}}}}}}:
      (bt, (xl, (xh, (yl, (yh, (eo, (hev, (nax, (nay, (hc, (rbx, (rby,
        (ref.match.keep_below(x, n, m, m2, fp, top, xl, xh, s1, sr, kb, rbx, rmx),
         ref.match.keep_below(y, n, m, m2, fp, top, yl, yh, s1, sr, kb, rby, rmy))))))))))))))

def steps.eval.keep(ss: List<&2, Cd.Step>, +n: Re.Nums, +m: Mm.Buffers, +m2: Mm.Buffers, +fp: Nat, +top: Nat, +res: Bool,
  +s1: Same1(m, m2), +sr: SameRegs(m, m2), +kb: KeepBelow(top, m, m2, fp), h: StepsEval(ss, n, m, fp, top, res)) ->
  StepsEval(ss, n, m2, fp, top, res):
  match ss h:
    case Nil{} e:
      e
    case Con{Cd.Step.need{+o, +x, +y}, +rest} Tuple{True{}, Tuple{hs0, hr0}}:
      (True{}, (step.ready.keep(Cd.Step.need{o, x, y}, n, m, m2, fp, top, True{}, s1, sr, kb, hs0),
        steps.eval.keep(rest, n, m, m2, fp, top, res, s1, sr, kb, hr0)))
    case Con{Cd.Step.need{+o, +x, +y}, _} Tuple{False{}, Tuple{hs0, hr0}}:
      (False{}, (step.ready.keep(Cd.Step.need{o, x, y}, n, m, m2, fp, top, False{}, s1, sr, kb, hs0), hr0))
    case Con{Cd.Step.hit{+o, +x, +y}, _} Tuple{True{}, Tuple{hs0, hr0}}:
      (True{}, (step.ready.keep(Cd.Step.hit{o, x, y}, n, m, m2, fp, top, True{}, s1, sr, kb, hs0), hr0))
    case Con{Cd.Step.hit{+o, +x, +y}, +rest} Tuple{False{}, Tuple{hs0, hr0}}:
      (False{}, (step.ready.keep(Cd.Step.hit{o, x, y}, n, m, m2, fp, top, False{}, s1, sr, kb, hs0),
        steps.eval.keep(rest, n, m, m2, fp, top, res, s1, sr, kb, hr0)))

def jump.seq(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +pc1: U32, +pc2: U32, +b1: Nat, +b2: Nat, +c: Md.Cfg, +m: Mm.Buffers, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  r1: JumpRes(n, top, two, s, vs, cs, bank, pc1, b1, c, m, acc, gs, xs, qs, most),
  f2: @+k1: Nat -> @+m1: Mm.Buffers ->
    Bl.Same3(m, m1) -> Same1(m, m1) -> SameRegs(m, m1) -> KeepBelow(top, m, m1, Fr.fp.of2(cs, top, bank)) ->
    Sp.Inv(n, top, two, s, vs, cs, bank, m1) ->
    Aw.At(Md.Steps(k1, c, most), m1, pc1, Fr.of9.of2(cs, top, bank), Fr.of2.of2(cs, top, bank), Fr.from_nat.of3(cs), two, acc, gs, xs, qs) ->
    JumpRes(n, top, two, s, vs, cs, bank, pc2, b2, Md.Steps(k1, c, most), m1, acc, gs, xs, qs, most)) ->
  JumpRes(n, top, two, s, vs, cs, bank, pc2, Nat.add(b1, b2), c, m, acc, gs, xs, qs, most):
  (+k1, r1_1) = r1
  (+m1, r1_2) = r1_1
  (+hk1, r1_3) = r1_2
  (+s3_1, r1_4) = r1_3
  (+s1_1, r1_5) = r1_4
  (+sr_1, r1_6) = r1_5
  (+kb_1, r1_7) = r1_6
  (hi1, at1) = r1_7
  {\{Tuple: +k2 => \{Tuple: +m2 => \{Tuple: hk2 => \{Tuple: s3_2 => \{Tuple: s1_2 => \{Tuple: sr_2 => \{Tuple: kb_2 => \{Tuple: hi2 => at2 => (+sp = List.length(&2, Fr.Saved, cs); +fp = Fr.Fp(sp, top, bank); (Nat.add(k1, k2), (m2, (Li.le([k1, b1, k2, b2], [Li.F{Li.V{0n}, Li.V{1n}}, Li.F{Li.V{2n}, Li.V{3n}}], Li.P{Li.V{0n}, Li.V{2n}}, Li.P{Li.V{1n}, Li.V{3n}}, (hk1, (hk2, {==}))), (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), s3_2, s3_1), (same_mem.trans(sp, top, bank, m, m1, m2, s1_1, s1_2), (same_regs.trans(m, m1, m2, sr_1, sr_2), (keep.below.trans(top, m, m1, m2, fp, kb_1, kb_2), (hi2, (%Equal.sym(Md.Cfg, Md.Steps.of2(k1, k2, c, most), Md.Steps.of3(k2, k1, c, most), Shost_s.steps.add(k1, k2, c, most)) : Aw.At(_, m2, pc2, U32.from_nat(fp), Fr.of4.of2(sp, top, bank), U32.from_nat(sp), two, acc, gs, xs, qs); at2)))))))))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @r22: JumpRes(n, top, two, s, vs, cs, bank, pc2, b2, Md.Steps(k1, c, most), m1, acc, gs, xs, qs, most) -> JumpRes(n, top, two, s, vs, cs, bank, pc2, Nat.add(b1, b2), c, m, acc, gs, xs, qs, most)}(f2(k1)(m1)(s3_1)(same_mem.s1(List.length(&2, Fr.Saved, cs), top, bank, m, m1, s1_1))(sr_1)(kb_1)(hi1)(at1))

def jump.weaken(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +pc_out: U32, +b1: Nat, +b2: Nat, +c: Md.Cfg, +m: Mm.Buffers, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hle: Li.Le(b1, b2),
  r: JumpRes(n, top, two, s, vs, cs, bank, pc_out, b1, c, m, acc, gs, xs, qs, most)) ->
  JumpRes(n, top, two, s, vs, cs, bank, pc_out, b2, c, m, acc, gs, xs, qs, most):
  (+k, r1) = r
  (+m2, r2) = r1
  (+hk, rest) = r2
  (k, (m2, (K.le.trans(k, b1, b2, hk, hle), rest)))

# Extract tail of a Cd.Out.ins block cleanly without matching after statements
def block.ins.tail(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +e: U32, +d: Cd.Word32, +r: Cd.Out,
  +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32,
  hb: Bl.Block(Con{Cd.Instr{o, x, y, e, d}, Out.xs(r)}, n, m, pc, kc)) ->
  Bl.Block(Out.xs(r), n, m, U32.add(pc, 4), Bl.add.of2(kc, x, pc, y)):
  (_, hb1) = hb
  (_, hrest) = hb1
  hrest

# LAW (Goal #2): Steps.put(ss, h, k, r) branches to h when StepsEval says True and to k when False,
# preserving Inv, buffer 3, buffer 1, registers, and all locals < top, in <= 2 * len(ss) model steps.
def steps.put(ss: List<&2, Cd.Step>, +h: U32, +k_tgt: U32, +r: Cd.Out, +res: Bool,
  +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: St.le.regs(s),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +htop: Li.Le(1n, top),
  +hsp: Fr.le.of2(cs),
  +eh: {h == Cd.Out.count(r) : U32},
  hev: StepsEval(ss, n, m, Fr.fp.of2(cs, top, bank), top, res),
  hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  +hb: Bl.Block(Out.xs(Cd.Steps.put(ss, h, k_tgt, r)), n, m, pc, kc),
  at: Fr.at.Fp(c, m, pc, cs, top, bank, two, acc, gs, xs, qs)) ->
  JumpRes(n, top, two, s, vs, cs, bank, JumpTarget(pc, Cd.Out.count(Cd.Steps.put(ss, h, k_tgt, r)), Bool.pick(U32, res, h, k_tgt)), Te.double.of3(ss), c, m, acc, gs, xs, qs, most):
  match ss hev hb:
    case Nil{} +et _:
      +t1 = Cd.Out.count(r)
      -t2 = JumpTarget(pc, t1, Bool.pick(U32, res, h, k_tgt))
      +sp = List.length(&2, Fr.Saved, cs)
      +fp = Fr.Fp(sp, top, bank)
      +epc : {t2 == pc : U32} =
        (%Equal.sym(Bool, res, True{}, et) : {JumpTarget(pc, t1, Bool.pick(U32, _, h, k_tgt)) == pc : U32};
         %Equal.sym(U32, h, t1, eh) : {JumpTarget(pc, t1, _) == pc : U32};
         jump.refl(pc, t1))
      (0n, (m, ({==}, ({==}, (same_mem.refl(sp, top, bank, m), (same_regs.refl(m), (keep.refl(top, m, fp), (hi,
        (%Equal.sym(U32, t2, pc, epc) :
          Aw.At(c, m, _, U32.from_nat(fp), Fr.of4.of2(sp, top, bank), U32.from_nat(sp), two, acc, gs, xs, qs); at)))))))))
    case Con{Cd.Step.need{+op, +x, +y}, +rest} Tuple{True{}, Tuple{Tuple{+to, Tuple{+xl, Tuple{+xh, Tuple{+yl, Tuple{+yh, Tuple{+eo, Tuple{+hev1t, Tuple{+nax, Tuple{+nay, Tuple{+hc, Tuple{+rbx, Tuple{+rby, Tuple{rmx, rmy}}}}}}}}}}}}}, hrest_t}} +hb0:
      +sp = List.length(&2, Fr.Saved, cs)
      +fp = Fr.Fp(sp, top, bank)
      +rs = Cd.Steps.put(rest, h, k_tgt, r)
      +t6 = Cd.Out.count(rs)
      +t4: Cd.Instr = Cd.Instr{op, x, y, 0, Cd.Far(k_tgt, rs)}
      -t3 = JumpTarget(U32.add(pc, 4), t6, Bool.pick(U32, res, h, k_tgt))
      +cur = Cd.Test(op, x, y, k_tgt, rs)
      +t5 = Cd.Out.count(cur)
      +ecnt : {t5 == U32.inc(t6) : U32} = out.count.ins(rs, t4)
      +hb_to : Bl.Block(Out.xs(Cd.Test(TestOp.op(to), x, y, k_tgt, rs)), n, m, pc, kc) =
        (%eo : Bl.Block(Out.xs(Cd.Test(_, x, y, k_tgt, rs)), n, m, pc, kc); hb0)
      +r1 = test.step(to, x, y, k_tgt, rs, True{}, n, top, two, s, vs, cs, bank, xl, xh, yl, yh, c, m, pc, kc, acc, gs, xs, qs, most, hgs, hvs, htop, hsp, hev1t, nax, nay, hc, rbx, rby, rmx, rmy, hi, hb_to, at)
      +etgt : {t3 == JumpTarget(pc, t5, Bool.pick(U32, res, h, k_tgt)) : U32} =
        (%Equal.sym(U32, t5, U32.inc(t6), ecnt) : {t3 == JumpTarget(pc, _, Bool.pick(U32, res, h, k_tgt)) : U32};
         jump.step(pc, t6, Bool.pick(U32, res, h, k_tgt)))
      jump.seq(n, top, two, s, vs, cs, bank, U32.add(pc, 4), JumpTarget(pc, t5, Bool.pick(U32, res, h, k_tgt)), 2n, Te.double.of3(rest), c, m, acc, gs, xs, qs, most, r1,
        +k1 => +m1 => s3_1 => s1_1 => sr_1 => kb_1 => hi1 => at1 =>
          +hb_cur1 = Bl.block.same3(Out.xs(cur), n, m, m1, pc, kc, s3_1, hb0)
          +hb_c1 : Bl.Block(Con{t4, Out.xs(rs)}, n, m1, pc, kc) =
            (%out.xs.ins(rs, t4) : Bl.Block(_, n, m1, pc, kc); hb_cur1)
          +hb_rs1 = block.ins.tail(op, x, y, 0, Cd.Far(k_tgt, rs), rs, n, m1, pc, kc, hb_c1)
          +kc1 = Bl.add.of2(kc, x, pc, y)
          +hrest1 = steps.eval.keep(rest, n, m, m1, fp, top, res, s1_1, sr_1, kb_1, hrest_t)
          %etgt : JumpRes(n, top, two, s, vs, cs, bank, _, Te.double.of3(rest), Md.Steps(k1, c, most), m1, acc, gs, xs, qs, most)
          steps.put(rest, h, k_tgt, r, res, n, top, two, s, vs, cs, bank, Md.Steps(k1, c, most), m1, U32.add(pc, 4), kc1, acc, gs, xs, qs, most, hgs, hvs, htop, hsp, eh, hrest1, hi1, hb_rs1, at1))
    case Con{Cd.Step.need{+op, +x, +y}, +rest} Tuple{False{}, Tuple{Tuple{+to, Tuple{+xl, Tuple{+xh, Tuple{+yl, Tuple{+yh, Tuple{+eo, Tuple{+hev1f, Tuple{+nax, Tuple{+nay, Tuple{+hc, Tuple{+rbx, Tuple{+rby, Tuple{rmx, rmy}}}}}}}}}}}}}, +ef}} hb0:
      +rs = Cd.Steps.put(rest, h, k_tgt, r)
      +cur = Cd.Test(op, x, y, k_tgt, rs)
      +t7 = JumpTarget(pc, Cd.Out.count(cur), k_tgt)
      +hb_to : Bl.Block(Out.xs(Cd.Test(TestOp.op(to), x, y, k_tgt, rs)), n, m, pc, kc) =
        (%eo : Bl.Block(Out.xs(Cd.Test(_, x, y, k_tgt, rs)), n, m, pc, kc); hb0)
      +r1 = test.step(to, x, y, k_tgt, rs, False{}, n, top, two, s, vs, cs, bank, xl, xh, yl, yh, c, m, pc, kc, acc, gs, xs, qs, most, hgs, hvs, htop, hsp, hev1f, nax, nay, hc, rbx, rby, rmx, rmy, hi, hb_to, at)
      +r1_op : JumpRes(n, top, two, s, vs, cs, bank, t7, 2n, c, m, acc, gs, xs, qs, most) =
        (%Equal.sym(Ma.Op, op, TestOp.op(to), eo) : JumpRes(n, top, two, s, vs, cs, bank, JumpTarget(pc, Cd.Out.count(Cd.Test(_, x, y, k_tgt, rs)), k_tgt), 2n, c, m, acc, gs, xs, qs, most); r1)
      %Equal.sym(Bool, res, False{}, ef) : JumpRes(n, top, two, s, vs, cs, bank, JumpTarget(pc, Cd.Out.count(cur), Bool.pick(U32, _, h, k_tgt)), 2n+Te.double.of3(rest), c, m, acc, gs, xs, qs, most)
      jump.weaken(n, top, two, s, vs, cs, bank, t7, 2n, 2n+Te.double.of3(rest), c, m, acc, gs, xs, qs, most,
        Li.le([Te.double.of3(rest)], [], Li.C{2n}, Li.P{Li.C{2n}, Li.V{0n}}, {==}), r1_op)
    case Con{Cd.Step.hit{+op, +x, +y}, +rest} Tuple{True{}, Tuple{Tuple{+bt, Tuple{+xl, Tuple{+xh, Tuple{+yl, Tuple{+yh, Tuple{+eo, Tuple{+hev1t, Tuple{+nax, Tuple{+nay, Tuple{+hc, Tuple{+rbx, Tuple{+rby, Tuple{rmx, rmy}}}}}}}}}}}}}, +et}} hb0:
      +rs = Cd.Steps.put(rest, h, k_tgt, r)
      +cur = Cd.Test(Ma.Op.no{op}, x, y, h, rs)
      +to : TestOp = TestOp{bt, True{}}
      +eo_no : {Ma.Op.no{op} == TestOp.op(to) : Ma.Op} = Equal.cong(Ma.Op, Ma.Op, z => Ma.Op.no{z}, op, BaseTest.op(bt), eo)
      +hb_to : Bl.Block(Out.xs(Cd.Test(TestOp.op(to), x, y, h, rs)), n, m, pc, kc) =
        (%eo_no : Bl.Block(Out.xs(Cd.Test(_, x, y, h, rs)), n, m, pc, kc); hb0)
      +hev_no : K.No(TestOp.eval(to, xl, xh, yl, yh)) =
        %hev1t : {Bool.not(BaseTest.eval(bt, xl, xh, yl, yh)) == Bool.not(_) : Bool}
        {==}
      +r1 = test.step(to, x, y, h, rs, False{}, n, top, two, s, vs, cs, bank, xl, xh, yl, yh, c, m, pc, kc, acc, gs, xs, qs, most, hgs, hvs, htop, hsp, hev_no, nax, nay, hc, rbx, rby, rmx, rmy, hi, hb_to, at)
      +r1_op : JumpRes(n, top, two, s, vs, cs, bank, JumpTarget(pc, Cd.Out.count(cur), h), 2n, c, m, acc, gs, xs, qs, most) =
        (%Equal.sym(Ma.Op, Ma.Op.no{op}, TestOp.op(to), eo_no) : JumpRes(n, top, two, s, vs, cs, bank, JumpTarget(pc, Cd.Out.count(Cd.Test(_, x, y, h, rs)), h), 2n, c, m, acc, gs, xs, qs, most); r1)
      %Equal.sym(Bool, res, True{}, et) : JumpRes(n, top, two, s, vs, cs, bank, JumpTarget(pc, Cd.Out.count(cur), Bool.pick(U32, _, h, k_tgt)), 2n+Te.double.of3(rest), c, m, acc, gs, xs, qs, most)
      jump.weaken(n, top, two, s, vs, cs, bank, JumpTarget(pc, Cd.Out.count(cur), h), 2n, 2n+Te.double.of3(rest), c, m, acc, gs, xs, qs, most,
        Li.le([Te.double.of3(rest)], [], Li.C{2n}, Li.P{Li.C{2n}, Li.V{0n}}, {==}), r1_op)
    case Con{Cd.Step.hit{+op, +x, +y}, +rest} Tuple{False{}, Tuple{Tuple{+bt, Tuple{+xl, Tuple{+xh, Tuple{+yl, Tuple{+yh, Tuple{+eo, Tuple{+hev1f, Tuple{+nax, Tuple{+nay, Tuple{+hc, Tuple{+rbx, Tuple{+rby, Tuple{rmx, rmy}}}}}}}}}}}}}, hrest_f}} +hb0:
      +sp = List.length(&2, Fr.Saved, cs)
      +fp = Fr.Fp(sp, top, bank)
      +rs = Cd.Steps.put(rest, h, k_tgt, r)
      +t11 = Cd.Out.count(rs)
      -t9 = JumpTarget(U32.add(pc, 4), t11, Bool.pick(U32, res, h, k_tgt))
      +t8: Cd.Instr = Cd.Instr{Ma.Op.no{op}, x, y, 0, Cd.Far(h, rs)}
      +cur = Cd.Test(Ma.Op.no{op}, x, y, h, rs)
      +t10 = Cd.Out.count(cur)
      +to : TestOp = TestOp{bt, True{}}
      +eo_no : {Ma.Op.no{op} == TestOp.op(to) : Ma.Op} = Equal.cong(Ma.Op, Ma.Op, z => Ma.Op.no{z}, op, BaseTest.op(bt), eo)
      +hb_to : Bl.Block(Out.xs(Cd.Test(TestOp.op(to), x, y, h, rs)), n, m, pc, kc) =
        (%eo_no : Bl.Block(Out.xs(Cd.Test(_, x, y, h, rs)), n, m, pc, kc); hb0)
      +ecnt : {t10 == U32.inc(t11) : U32} = out.count.ins(rs, t8)
      +hev_no : K.Yes(TestOp.eval(to, xl, xh, yl, yh)) =
        %hev1f : {Bool.not(BaseTest.eval(bt, xl, xh, yl, yh)) == Bool.not(_) : Bool}
        {==}
      +r1 = test.step(to, x, y, h, rs, True{}, n, top, two, s, vs, cs, bank, xl, xh, yl, yh, c, m, pc, kc, acc, gs, xs, qs, most, hgs, hvs, htop, hsp, hev_no, nax, nay, hc, rbx, rby, rmx, rmy, hi, hb_to, at)
      +etgt : {t9 == JumpTarget(pc, t10, Bool.pick(U32, res, h, k_tgt)) : U32} =
        (%Equal.sym(U32, t10, U32.inc(t11), ecnt) : {t9 == JumpTarget(pc, _, Bool.pick(U32, res, h, k_tgt)) : U32};
         jump.step(pc, t11, Bool.pick(U32, res, h, k_tgt)))
      jump.seq(n, top, two, s, vs, cs, bank, U32.add(pc, 4), JumpTarget(pc, t10, Bool.pick(U32, res, h, k_tgt)), 2n, Te.double.of3(rest), c, m, acc, gs, xs, qs, most, r1,
        +k1 => +m1 => s3_1 => s1_1 => sr_1 => kb_1 => hi1 => at1 =>
          +hb_cur1 = Bl.block.same3(Out.xs(cur), n, m, m1, pc, kc, s3_1, hb0)
          +hb_c1 : Bl.Block(Con{t8, Out.xs(rs)}, n, m1, pc, kc) =
            (%out.xs.ins(rs, t8) : Bl.Block(_, n, m1, pc, kc); hb_cur1)
          +hb_rs1 = block.ins.tail(Ma.Op.no{op}, x, y, 0, Cd.Far(h, rs), rs, n, m1, pc, kc, hb_c1)
          +kc1 = Bl.add.of2(kc, x, pc, y)
          +hrest1 = steps.eval.keep(rest, n, m, m1, fp, top, res, s1_1, sr_1, kb_1, hrest_f)
          %etgt : JumpRes(n, top, two, s, vs, cs, bank, _, Te.double.of3(rest), Md.Steps(k1, c, most), m1, acc, gs, xs, qs, most)
          steps.put(rest, h, k_tgt, r, res, n, top, two, s, vs, cs, bank, Md.Steps(k1, c, most), m1, U32.add(pc, 4), kc1, acc, gs, xs, qs, most, hgs, hvs, htop, hsp, eh, hrest1, hi1, hb_rs1, at1))

# Section 5: PutRes combinators, Calc.put (Goal #4), Load.put, Field.put (Goal #3), Byte.put
# ------------------------------------------------------------------------------------------

def put.weaken(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +w: Nt.Wd, +d: Nat, +t: Nat, +r: Cd.Out, +o: Cd.Out, +b1: Nat, +b2: Nat,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hle: Li.Le(b1, b2),
  pr: PutRes(n, top, two, s, vs, cs, bank, w, d, t, r, o, b1, c, m, pc, acc, gs, xs, qs, most)) ->
  PutRes(n, top, two, s, vs, cs, bank, w, d, t, r, o, b2, c, m, pc, acc, gs, xs, qs, most):
  (+k, p1) = pr
  (+m2, p2) = p1
  (+kc2, p3) = p2
  (+hk, rest) = p3
  (k, (m2, (kc2, (K.le.trans(k, b1, b2, hk, hle), rest))))

def put.narrow(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +w: Nt.Wd, +d: Nat, +t1: Nat, +t2: Nat, +r: Cd.Out, +o: Cd.Out, +budget: Nat,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hle: Li.Le(t1, t2),
  pr: PutRes(n, top, two, s, vs, cs, bank, w, d, t2, r, o, budget, c, m, pc, acc, gs, xs, qs, most)) ->
  PutRes(n, top, two, s, vs, cs, bank, w, d, t1, r, o, budget, c, m, pc, acc, gs, xs, qs, most):
  (+k, p1) = pr
  (+m2, p2) = p1
  (+kc2, p3) = p2
  (hk, p4) = p3
  (s3, p5) = p4
  (s1, p6) = p5
  (sr, p7) = p6
  (ko, rest) = p7
  +fp = Fr.fp.of2(cs, top, bank)
  (k, (m2, (kc2, (hk, (s3, (s1, (sr, (keep.other.mono(t1, t2, d, m, m2, fp, hle, ko), rest))))))))

def put_exact.seq.put.of(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +w: Nt.Wd, +d: Nat, +t: Nat, +r1: Cd.Out, +r2: Cd.Out, +o: Cd.Out, +b1: Nat, +b2: Nat,
  +c: Md.Cfg, +k1: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +pc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk1: L.Le(k1, b1), +s3_1: Bl.Same3(m, m1), +s1_1: SameMem(List.length(&2, Fr.Saved, cs), top, bank, m, m1), +sr_1: SameRegs(m, m1),
  +ko_1: KeepOther(t, d, m, m1, Fr.fp.of2(cs, top, bank)),
  p2: PutRes(n, top, two, s, vs, cs, bank, w, d, t, r2, r1, b2, Md.Steps(k1, c, most), m1, JumpTarget.count(pc, o, r1), acc, gs, xs, qs, most)) ->
  PutRes(n, top, two, s, vs, cs, bank, w, d, t, r2, o, Nat.add(b1, b2), c, m, pc, acc, gs, xs, qs, most):
  (+k2, q1) = p2
  (+m2, q2) = q1
  (+kc2, q3) = q2
  (+hk2, q4) = q3
  (s3_2, q5) = q4
  (s1_2, q6) = q5
  (sr_2, q7) = q6
  (ko_2, q8) = q7
  (hi2, q9) = q8
  (hhas2, q10) = q9
  (hbr2, at2) = q10
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +et = jump.trans(pc, Cd.Out.count(o), Cd.Out.count(r1), Cd.Out.count(r2))
  (Nat.add(k1, k2), (m2, (kc2,
    (Li.le([k1, b1, k2, b2], [Li.F{Li.V{0n}, Li.V{1n}}, Li.F{Li.V{2n}, Li.V{3n}}], Li.P{Li.V{0n}, Li.V{2n}}, Li.P{Li.V{1n}, Li.V{3n}}, (hk1, (hk2, {==}))),
     (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), s3_2, s3_1),
      (same_mem.trans(sp, top, bank, m, m1, m2, s1_1, s1_2),
       (same_regs.trans(m, m1, m2, sr_1, sr_2),
        (keep.other.trans(t, d, m, m1, m2, fp, ko_1, ko_2),
         (hi2, (hhas2,
           ((%et : Bl.Block(Out.xs(r2), n, m2, _, kc2); hbr2),
            (%Equal.sym(Md.Cfg, Md.Steps.of2(k1, k2, c, most), Md.Steps.of3(k2, k1, c, most), Shost_s.steps.add(k1, k2, c, most)) :
              Aw.At(_, m2, JumpTarget.count(pc, o, r2), U32.from_nat(fp), Fr.of4.of2(sp, top, bank), U32.from_nat(sp), two, acc, gs, xs, qs);
             %et : Aw.At(Md.Steps.of3(k2, k1, c, most), m2, _, U32.from_nat(fp), Fr.of4.of2(sp, top, bank), U32.from_nat(sp), two, acc, gs, xs, qs);
             at2))))))))))))

def jump.then.put(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +w: Nt.Wd, +d: Nat, +t: Nat, +o1: Cd.Out, +r: Cd.Out, +o: Cd.Out, +b1: Nat, +b2: Nat,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +ht: Li.Le(t, top),
  jr: JumpRes(n, top, two, s, vs, cs, bank, JumpTarget.count(pc, o, o1), b1, c, m, acc, gs, xs, qs, most),
  f2: @+k1: Nat -> @+m1: Mm.Buffers ->
    Bl.Same3(m, m1) -> Same1(m, m1) -> SameRegs(m, m1) -> KeepBelow(top, m, m1, Fr.fp.of2(cs, top, bank)) ->
    Sp.Inv(n, top, two, s, vs, cs, bank, m1) ->
    Aw.At(Md.Steps(k1, c, most), m1, JumpTarget.count(pc, o, o1), Fr.of9.of2(cs, top, bank), Fr.of2.of2(cs, top, bank), Fr.from_nat.of3(cs), two, acc, gs, xs, qs) ->
    PutRes(n, top, two, s, vs, cs, bank, w, d, t, r, o1, b2, Md.Steps(k1, c, most), m1, JumpTarget.count(pc, o, o1), acc, gs, xs, qs, most)) ->
  PutRes(n, top, two, s, vs, cs, bank, w, d, t, r, o, Nat.add(b1, b2), c, m, pc, acc, gs, xs, qs, most):
  (+k1, j1) = jr
  (+m1, j2) = j1
  (+hk1, j3) = j2
  (+s3_1, j4) = j3
  (+s1_1, j5) = j4
  (+sr_1, j6) = j5
  (+kb_1, j7) = j6
  (hi1, at1) = j7
  +fp = Fr.fp.of2(cs, top, bank)
  +ko_td = keep.below.to.other(t, d, m, m1, fp, keep.below.mono(t, top, m, m1, fp, ht, kb_1))
  put_exact.seq.put.of(n, top, two, s, vs, cs, bank, w, d, t, o1, r, o, b1, b2, c, k1, m, m1, pc, acc, gs, xs, qs, most,
    hk1, s3_1, s1_1, sr_1, ko_td, f2(k1)(m1)(s3_1)(same_mem.s1(List.length(&2, Fr.Saved, cs), top, bank, m, m1, s1_1))(sr_1)(kb_1)(hi1)(at1))

def put.then.jump(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +w: Nt.Wd, +d: Nat, +t: Nat, +g: Cd.Out, +r: Cd.Out, +o: Cd.Out, +b1: Nat, +b2: Nat,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hd: Li.Le(1n+d, top), +ht: Li.Le(t, top),
  hb: Bl.Block(Out.xs(o), n, m, pc, kc),
  po: Peel(o, r),
  p1: PutRes(n, top, two, s, vs, cs, bank, w, d, t, g, o, b1, c, m, pc, acc, gs, xs, qs, most),
  f2: @+k1: Nat -> @+m1: Mm.Buffers -> @+kc1: U32 ->
    Sp.Inv(n, top, two, s, vs, cs, bank, m1) ->
    Bl.Block(Out.xs(g), n, m1, JumpTarget.count(pc, o, g), kc1) ->
    Aw.At(Md.Steps(k1, c, most), m1, JumpTarget.count(pc, o, g), Fr.of9.of2(cs, top, bank), Fr.of2.of2(cs, top, bank), Fr.from_nat.of3(cs), two, acc, gs, xs, qs) ->
    JumpRes(n, top, two, s, vs, cs, bank, JumpTarget.count(pc, o, r), b2, Md.Steps(k1, c, most), m1, acc, gs, xs, qs, most)) ->
  PutRes(n, top, two, s, vs, cs, bank, w, d, t, r, o, Nat.add(b1, b2), c, m, pc, acc, gs, xs, qs, most):
  (+k1, q1) = p1
  (+m1, q2) = q1
  (+kc1, q3) = q2
  (+hk1, q4) = q3
  (+s3_1, q5) = q4
  (+s1_1, q6) = q5
  (+sr_1, q7) = q6
  (+ko_1, q8) = q7
  (hi1, q9) = q8
  (hhas1, q10) = q9
  (hbg1, at1) = q10
  -t2 = JumpTarget.count(pc, o, r)
  -t1 = PutRes(n, top, two, s, vs, cs, bank, w, d, t, r, o, Nat.add(b1, b2), c, m, pc, acc, gs, xs, qs, most)
  {\{Tuple: +k2 => \{Tuple: +m2 => \{Tuple: hk2 => \{Tuple: s3_2 => \{Tuple: s1_2 => \{Tuple: sr_2 => \{Tuple: +kb_2 => \{Tuple: hi2 => at2 => (+sp = List.length(&2, Fr.Saved, cs); +fp = Fr.Fp(sp, top, bank); +s3 = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), s3_2, s3_1); +s1 = same_mem.trans(sp, top, bank, m, m1, m2, s1_1, s1_2); +sr = same_regs.trans(m, m1, m2, sr_1, sr_2); +ko = keep.other.trans(t, d, m, m1, m2, fp, ko_1, keep.below.to.other(t, d, m1, m2, fp, keep.below.mono(t, top, m1, m2, fp, ht, kb_2))); +hhas2 = {\{Tuple: +lo => \{Tuple: +hi => \{Tuple: rw => hh => (lo, (hi, (rw, holds.same_slot(m1, m2, 0, Nat.add(d, fp), lo, hi, keep.below.at(top, d, m1, m2, fp, hd, kb_2), hh)))); \{}}; \{}}; \{}} : @h3: St.Has(n, w, m1, 0, Nat.add(d, fp)) -> St.Has(n, w, m2, 0, Nat.add(d, fp))}(hhas1); {\{Tuple: kc2 => hbr => (+sp2 = List.length(&2, Fr.Saved, cs); +fp2 = Fr.Fp(sp2, top, bank); (Nat.add(k1, k2), (m2, (kc2, (Li.le([k1, b1, k2, b2], [Li.F{Li.V{0n}, Li.V{1n}}, Li.F{Li.V{2n}, Li.V{3n}}], Li.P{Li.V{0n}, Li.V{2n}}, Li.P{Li.V{1n}, Li.V{3n}}, (hk1, (hk2, {==}))), (s3, (s1, (sr, (ko, (hi2, (hhas2, (hbr, (%Equal.sym(Md.Cfg, Md.Steps.of2(k1, k2, c, most), Md.Steps.of3(k2, k1, c, most), Shost_s.steps.add(k1, k2, c, most)) : Aw.At(_, m2, t2, U32.from_nat(fp2), Fr.of4.of2(sp2, top, bank), U32.from_nat(sp2), two, acc, gs, xs, qs); at2))))))))))))); \{}} : @peeled2: Sigma<&2, &2, U32, kc22 => Bl.Block(Out.xs(r), n, m2, t2, kc22)> -> t1}(po(n)(m2)(pc)(kc)(Bl.block.same3(Out.xs(o), n, m, m2, pc, kc, s3, hb)))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @jr2: JumpRes(n, top, two, s, vs, cs, bank, t2, b2, Md.Steps(k1, c, most), m1, acc, gs, xs, qs, most) -> t1}(f2(k1)(m1)(kc1)(hi1)(hbg1)(at1))

# Operand compatibility helpers
# -----------------------------

def compat.const.r(x: Cd.Ref, +wl: Cd.Word32, +wh: Cd.Word32, +n: Re.Nums, +m: Mm.Buffers, +fp: Nat, +lo: U32, +hi: U32,
  rm: RefMatch(x, n, m, fp, lo, hi)) -> Compat(x, Cd.Ref.const{wl, wh}):
  match x rm:
    case Cd.Ref.cell{_, _} Tuple{_, Tuple{hlt, _}}:
      hlt
    case Cd.Ref.local{_} _:
      Unit{}
    case Cd.Ref.const{_, _} _:
      Unit{}
    case Cd.Ref.reg{_} _:
      Unit{}
    case Cd.Ref.any{} _:
      Unit{}

def compat.any.r(x: Cd.Ref, +n: Re.Nums, +m: Mm.Buffers, +fp: Nat, +lo: U32, +hi: U32,
  rm: RefMatch(x, n, m, fp, lo, hi)) -> Compat(x, Cd.Ref.any{}):
  match x rm:
    case Cd.Ref.cell{_, _} Tuple{_, Tuple{hlt, _}}:
      hlt
    case Cd.Ref.local{_} _:
      Unit{}
    case Cd.Ref.const{_, _} _:
      Unit{}
    case Cd.Ref.reg{_} _:
      Unit{}
    case Cd.Ref.any{} _:
      Unit{}

def compat.leaves.r(x: Cd.Ref, y: Cd.Ref, +n: Re.Nums, +m: Mm.Buffers, +fp: Nat, +lo: U32, +hi: U32,
  hl: K.Yes(Cd.Ref.leaves(y)), rm: RefMatch(x, n, m, fp, lo, hi)) -> Compat(x, y):
  match x y hl rm:
    case Cd.Ref.cell{_, _} Cd.Ref.cell{_, _} hf _:
      K.ff(Compat(x, y), hf)
    case Cd.Ref.cell{_, _} Cd.Ref.local{_} _ Tuple{_, Tuple{hlt, _}}:
      hlt
    case Cd.Ref.cell{_, _} Cd.Ref.const{_, _} _ Tuple{_, Tuple{hlt, _}}:
      hlt
    case Cd.Ref.cell{_, _} Cd.Ref.reg{_} _ Tuple{_, Tuple{hlt, _}}:
      hlt
    case Cd.Ref.cell{_, _} Cd.Ref.any{} _ Tuple{_, Tuple{hlt, _}}:
      hlt
    case Cd.Ref.local{_} Cd.Ref.cell{_, +i} hf _:
      K.ff(K.Yes(Nat.is_lt(i, 1000n)), hf)
    case Cd.Ref.const{_, _} Cd.Ref.cell{_, +i} hf _:
      K.ff(K.Yes(Nat.is_lt(i, 1000n)), hf)
    case Cd.Ref.reg{_} Cd.Ref.cell{_, +i} hf _:
      K.ff(K.Yes(Nat.is_lt(i, 1000n)), hf)
    case Cd.Ref.any{} Cd.Ref.cell{_, +i} hf _:
      K.ff(K.Yes(Nat.is_lt(i, 1000n)), hf)
    case Cd.Ref.local{_} Cd.Ref.local{_} _ _: Unit{}
    case Cd.Ref.local{_} Cd.Ref.const{_, _} _ _: Unit{}
    case Cd.Ref.local{_} Cd.Ref.reg{_} _ _: Unit{}
    case Cd.Ref.local{_} Cd.Ref.any{} _ _: Unit{}
    case Cd.Ref.const{_, _} Cd.Ref.local{_} _ _: Unit{}
    case Cd.Ref.const{_, _} Cd.Ref.const{_, _} _ _: Unit{}
    case Cd.Ref.const{_, _} Cd.Ref.reg{_} _ _: Unit{}
    case Cd.Ref.const{_, _} Cd.Ref.any{} _ _: Unit{}
    case Cd.Ref.reg{_} Cd.Ref.local{_} _ _: Unit{}
    case Cd.Ref.reg{_} Cd.Ref.const{_, _} _ _: Unit{}
    case Cd.Ref.reg{_} Cd.Ref.reg{_} _ _: Unit{}
    case Cd.Ref.reg{_} Cd.Ref.any{} _ _: Unit{}
    case Cd.Ref.any{} Cd.Ref.local{_} _ _: Unit{}
    case Cd.Ref.any{} Cd.Ref.const{_, _} _ _: Unit{}
    case Cd.Ref.any{} Cd.Ref.reg{_} _ _: Unit{}
    case Cd.Ref.any{} Cd.Ref.any{} _ _: Unit{}

def compat.leaves.l(x: Cd.Ref, y: Cd.Ref, +n: Re.Nums, +m: Mm.Buffers, +fp: Nat, +lo: U32, +hi: U32,
  hl: K.Yes(Cd.Ref.leaves(x)), rm: RefMatch(y, n, m, fp, lo, hi)) -> Compat(x, y):
  match x y hl rm:
    case Cd.Ref.cell{_, _} _ hf _:
      K.ff(Compat(x, y), hf)
    case Cd.Ref.local{_} Cd.Ref.cell{_, _} _ Tuple{_, Tuple{hlt, _}}: hlt
    case Cd.Ref.const{_, _} Cd.Ref.cell{_, _} _ Tuple{_, Tuple{hlt, _}}: hlt
    case Cd.Ref.reg{_} Cd.Ref.cell{_, _} _ Tuple{_, Tuple{hlt, _}}: hlt
    case Cd.Ref.any{} Cd.Ref.cell{_, _} _ Tuple{_, Tuple{hlt, _}}: hlt
    case Cd.Ref.local{_} Cd.Ref.local{_} _ _: Unit{}
    case Cd.Ref.local{_} Cd.Ref.const{_, _} _ _: Unit{}
    case Cd.Ref.local{_} Cd.Ref.reg{_} _ _: Unit{}
    case Cd.Ref.local{_} Cd.Ref.any{} _ _: Unit{}
    case Cd.Ref.const{_, _} Cd.Ref.local{_} _ _: Unit{}
    case Cd.Ref.const{_, _} Cd.Ref.const{_, _} _ _: Unit{}
    case Cd.Ref.const{_, _} Cd.Ref.reg{_} _ _: Unit{}
    case Cd.Ref.const{_, _} Cd.Ref.any{} _ _: Unit{}
    case Cd.Ref.reg{_} Cd.Ref.local{_} _ _: Unit{}
    case Cd.Ref.reg{_} Cd.Ref.const{_, _} _ _: Unit{}
    case Cd.Ref.reg{_} Cd.Ref.reg{_} _ _: Unit{}
    case Cd.Ref.reg{_} Cd.Ref.any{} _ _: Unit{}
    case Cd.Ref.any{} Cd.Ref.local{_} _ _: Unit{}
    case Cd.Ref.any{} Cd.Ref.const{_, _} _ _: Unit{}
    case Cd.Ref.any{} Cd.Ref.reg{_} _ _: Unit{}
    case Cd.Ref.any{} Cd.Ref.any{} _ _: Unit{}

# Calc.put (Goal #4)
# ------------------

# CPS readiness witness for a single Give(op, x, y, ...) producing exact halves (rl, rh)
def GiveReadyExact(+op: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +n: Re.Nums, +m: Mm.Buffers, +fp: Nat, +top: Nat, +rl: U32, +rh: U32) -> Type:
  @-R: Type ->
  (@+xl: U32 -> @+xh: U32 -> @+yl: U32 -> @+yh: U32 ->
   Compat(x, y) -> RefBound(x, top) -> RefBound(y, top) ->
   RefMatch(x, n, m, fp, xl, xh) -> RefMatch(y, n, m, fp, yl, yh) ->
   (@+ws: List<&2, Lo.Low> -> @+m2: Mm.Buffers -> @+x1: U32 -> @+x2: U32 -> @+y1: U32 -> @+y2: U32 ->
    Lo.Lows(ws, m, m2) -> IsVal(x, xl, xh, x1, x2) -> IsVal(y, yl, yh, y1, y2) ->
    GiveTurn(op, x1, x2, y1, y2, rl, rh, m2)) -> R) -> R

# Readiness witness for Cd.Calc (both 1-op Calc and 2-op Calc.two)
def CalcReady(c: Cd.Calc, +n: Re.Nums, +m: Mm.Buffers, +fp: Nat, +top: Nat, +w: Nt.Wd) -> Type:
  match c:
    case Cd.Calc{o, x, y}:
      @-R2: Type -> (@+rl2: U32 -> @+rh2: U32 -> Re.Is(n, w, rl2, rh2) -> GiveReadyExact(o, x, y, n, m, fp, top, rl2, rh2) -> R2) -> R2
    case Cd.Calc.two{o, x, y, p, z}:
      @-R: Type ->
      (@+ml: U32 -> @+mh: U32 -> @+zl: U32 -> @+zh: U32 -> @+rl: U32 -> @+rh: U32 ->
       GiveReadyExact(o, x, y, n, m, fp, top, ml, mh) ->
       RefNoLocal(z) -> RefMatch(z, n, m, fp, zl, zh) ->
       Re.Is(n, w, rl, rh) ->
       (@+m1: Mm.Buffers -> @+ws: List<&2, Lo.Low> -> @+m2: Mm.Buffers ->
        @+x1: U32 -> @+x2: U32 -> @+y1: U32 -> @+y2: U32 ->
        Same1(m, m1) -> Lo.Lows(ws, m1, m2) ->
        {x1 == ml : U32} -> {x2 == mh : U32} -> IsVal(z, zl, zh, y1, y2) ->
        GiveTurn(p, x1, x2, y1, y2, rl, rh, m2)) -> R) -> R

def Calc.budget(c: Cd.Calc) -> Nat:
  match c:
    case Cd.Calc{_, _, _}:
      2n
    case Cd.Calc.two{_, _, _, _, _}:
      4n

# LAW (Goal #4): Execute Cd.Calc.put(c, d, r) (both 1-op Calc and 2-op Calc.two) in <= Calc.budget(c) steps
def calc.put(c: Cd.Calc, +d: Nat, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +w: Nt.Wd, +cfg: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs_d: Li.Le(List.length(&2, Nt.Wd, vs), d),
  +hd: Li.Le(1n+d, top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  cr: CalcReady(c, n, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank), top, w),
  hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  hb: Bl.Block(Out.xs(Cd.Calc.put(c, d, r)), n, m, pc, kc),
  at: Aw.At(cfg, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs)) ->
  PutRes(n, top, two, s, vs, cs, bank, w, d, top, r, Cd.Calc.put(c, d, r), Calc.budget(c), cfg, m, pc, acc, gs, xs, qs, most):
  match c cr hb:
    case Cd.Calc{+o, +x, +y} cr0 hb0:
      cr0(PutRes(n, top, two, s, vs, cs, bank, w, d, top, r, Cd.Give(o, x, y, d, r), 2n, cfg, m, pc, acc, gs, xs, qs, most))(
        rl => rh => rw => gr =>
          gr(PutRes(n, top, two, s, vs, cs, bank, w, d, top, r, Cd.Give(o, x, y, d, r), 2n, cfg, m, pc, acc, gs, xs, qs, most))(
            xl => xh => yl => yh => hc => rbx => rby => rmx => rmy => ft =>
              give.step(o, x, y, d, r, n, top, two, s, vs, cs, bank, w, xl, xh, yl, yh, rl, rh, cfg, m, pc, kc, acc, gs, xs, qs, most,
                hgs, hvs_d, hd, hsp, hc, rbx, rby, rmx, rmy, rw, ft, hi, hb0, at)))
    case Cd.Calc.two{+o, +x, +y, +p, +z} cr0 hb0:
      +r1 = Cd.Give(p, Cd.Ref.local{d}, z, d, r)
      +o0 = Cd.Give(o, x, y, d, r1)
      +fp = Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)
      cr0(PutRes(n, top, two, s, vs, cs, bank, w, d, top, r, o0, 4n, cfg, m, pc, acc, gs, xs, qs, most))(
        +ml => +mh => +zl => +zh => rl => rh => gr1 => +nlz => rmz => rw => ft2 =>
          gr1(PutRes(n, top, two, s, vs, cs, bank, w, d, top, r, o0, 4n, cfg, m, pc, acc, gs, xs, qs, most))(
            xl => xh => yl => yh => hc1 => rbx1 => rby1 => rmx1 => rmy1 => ft1 =>
              {\{Tuple: +k12 => \{Tuple: +m12 => \{Tuple: kc12 => \{Tuple: hk1 => \{Tuple: s3_12 => \{Tuple: +s1_12 => \{Tuple: +sr_12 => \{Tuple: ko_1 => \{Tuple: hi12 => \{Tuple: hh12 => \{Tuple: hbr12 => at12 => put_exact.seq.put.of(n, top, two, s, vs, cs, bank, w, d, top, r1, r, o0, 2n, 2n, cfg, k12, m, m12, pc, acc, gs, xs, qs, most, hk1, s3_12, s1_12, sr_12, ko_1, give.step(p, Cd.Ref.local{d}, z, d, r, n, top, two, s, vs, cs, bank, w, ml, mh, zl, zh, rl, rh, Md.Steps(k12, cfg, most), m12, JumpTarget(pc, Cd.Out.count(o0), Cd.Out.count(r1)), kc12, acc, gs, xs, qs, most, hgs, hvs_d, hd, hsp, {\{Cd.Ref.const: _ => _ => _ => Unit{}; \{Cd.Ref.reg: _ => _ => Unit{}; \{Cd.Ref.any: _ => Unit{}; \{Cd.Ref.local: _ => e3 => Empty.absurd(Unit, e3); \{Cd.Ref.cell: _ => i2 => e3 => Empty.absurd(K.Yes(Nat.is_lt(i2, 1000n)), e3); \{}}}}}} : @r4: Cd.Ref -> @nl4: RefNoLocal(r4) -> Compat(Cd.Ref.local{d}, r4)}(z, nlz), hd, {\{Cd.Ref.const: _ => _ => _ => Unit{}; \{Cd.Ref.reg: _ => _ => Unit{}; \{Cd.Ref.any: _ => Unit{}; \{Cd.Ref.local: i => e2 => Empty.absurd(Li.Le(1n+i, top), e2); \{Cd.Ref.cell: j => _ => e2 => Empty.absurd(Li.Le(1n+j, top), e2); \{}}}}}} : @r3: Cd.Ref -> @nl3: RefNoLocal(r3) -> RefBound(r3, top)}(z, nlz), hh12, {\{Cd.Ref.const: _ => _ => _ => h0 => h0; \{Cd.Ref.reg: _ => _ => \{Tuple: +k => \{Tuple: ek => \{Tuple: +hk => hh => (k, (ek, (hk, holds.same_slot(m, m12, 0, Nat.add(k, 8n), zl, zh, keep.below.at(8n, k, m, m12, 8n, hk, sr_12), hh)))); \{}}; \{}}; \{}}; \{Cd.Ref.any: _ => _ => Unit{}; \{Cd.Ref.local: w2200 => e => _ => Empty.absurd(RefMatch(Cd.Ref.local{w2200}, n, m12, fp, zl, zh), e); \{Cd.Ref.cell: w2201 => w2202 => e => _ => Empty.absurd(RefMatch(Cd.Ref.cell{w2201, w2202}, n, m12, fp, zl, zh), e); \{}}}}}} : @r2: Cd.Ref -> @nl2: RefNoLocal(r2) -> @rm2: RefMatch(r2, n, m, fp, zl, zh) -> RefMatch(r2, n, m12, fp, zl, zh)}(z, nlz, rmz), rw, ws => m2 => +x1 => +x2 => y1 => y2 => lw => +vx => vy => ft2(m12)(ws)(m2)(x1)(x2)(y1)(y2)(same_mem.s1(List.length(&2, Fr.Saved, cs), top, bank, m, m12, s1_12))(lw)(K.p2.fst({x1 == ml : U32}, {x2 == mh : U32}, vx))(K.p2.snd({x1 == ml : U32}, {x2 == mh : U32}, vx))(vy), hi12, hbr12, at12)); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @p12: PutExact(n, top, two, s, vs, cs, bank, ml, mh, d, top, r1, o0, 2n, cfg, m, pc, acc, gs, xs, qs, most) -> PutRes(n, top, two, s, vs, cs, bank, w, d, top, r, o0, Nat.add(2n, 2n), cfg, m, pc, acc, gs, xs, qs, most)}(give.step.exact(o, x, y, d, r1, n, top, two, s, vs, cs, bank, xl, xh, yl, yh, ml, mh, cfg, m, pc, kc, acc, gs, xs, qs, most, hgs, hvs_d, hd, hsp, hc1, rbx1, rby1, rmx1, rmy1, ft1, hi, hb0, at))))

# LAW (Goal #3a): Execute Cd.Load.put(x, i, d, r) in <= 2 model steps
def load.put(+x: Cd.Ref, +i: Nat, +d: Nat, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32,
  +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +oks: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +xw: Nt.Wd, +w: Nt.Wd, +xl: U32, +xh: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +mgs: List<&2, Maybe<&2, Nat>>, +mxs: Md.Bytes(), +mqs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, gs), 8n),
  +hvs_d: Li.Le(List.length(&2, Nt.Wd, vs), d),
  +hd: Li.Le(1n+d, top),
  +hsp: Fr.le.of2(cs),
  +nax: NotAny(x), +rbx: RefBound(x, top),
  +rmx: RefMatch(x, n, m, Fr.fp.of2(cs, top, bank), xl, xh),
  rx: Re.Is(n, xw, xl, xh),
  hl: {Nt.Mem.load(ws, pg, xw, i) == Some{w} : Maybe<&2, Nt.Wd>},
  +hi: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, m),
  hb: Bl.Block(Out.xs(Cd.Load.put(x, i, d, r)), n, m, pc, kc),
  at: Fr.at.Fp(c, m, pc, cs, top, bank, two, acc, mgs, mxs, mqs)) ->
  PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Load.put(x, i, d, r), 2n, c, m, pc, acc, mgs, mxs, mqs, most):
  (_, hi1) = hi
  (_, hi2) = hi1
  (his, _) = hi2
  {\{Tuple: +wl => \{Tuple: +wh => \{Tuple: rw => +htwo => (+fp = Fr.fp.of2(cs, top, bank); +rmy : RefMatch(Cd.Num(i), n, m, fp, U32.from_nat(i), 0) = (Equal.sym(U32, Re.Number(n, Cd.Word32.k{U32.from_nat(i)}), U32.from_nat(i), number.k(n, U32.from_nat(i))), Equal.sym(U32, Re.Number(n, Cd.Word32.k{0}), 0, number.k(n, 0))); give.step(Ma.Op.load{}, x, Cd.Num(i), d, r, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, xl, xh, U32.from_nat(i), 0, wl, wh, c, m, pc, kc, acc, mgs, mxs, mqs, most, hgs, hvs_d, hd, hsp, compat.const.r(x, Cd.Word32.k{U32.from_nat(i)}, Cd.Word32.k{0}, n, m, fp, xl, xh, rmx), rbx, Unit{}, rmx, rmy, rw, ws2 => +m2 => +x1 => +x2 => +y1 => +y2 => lw => vx => vy => (+eqx = isval.eq(x, xl, xh, x1, x2, nax, vx); +ex1 = K.p2.fst({x1 == xl : U32}, {x2 == xh : U32}, eqx); +ey1 = K.p2.fst({y1 == U32.from_nat(i) : U32}, {y2 == 0 : U32}, vy); +s1 = same1.low(ws2, m, m2, lw); +addr = O.add.Left2(xl, i); +hl0 = K.p2.fst(F.At(m, 1, addr, wl), F.At(m, 1, U32.add(addr, 1), wh), htwo); +hh0 = K.p2.snd(F.At(m, 1, addr, wl), F.At(m, 1, U32.add(addr, 1), wh), htwo); +g2 : F.At(m2, 1, O.add.Left(x1, y1), wl) = (%Equal.sym(U32, x1, xl, ex1) : F.At(m2, 1, U32.add(O.Right(_, 2n), O.Left(y1, 1n)), wl); %Equal.sym(U32, y1, U32.from_nat(i), ey1) : F.At(m2, 1, U32.add(O.Right(xl, 2n), O.Left(_, 1n)), wl); (%hl0 : {Me.Read(m2, 1, addr) == _ : Maybe<&2, U32>}; same1.read(m, m2, addr, s1))); +q2 : F.At(m2, 1, U32.add(O.add.Left(x1, y1), 1), wh) = (%Equal.sym(U32, x1, xl, ex1) : F.At(m2, 1, U32.add(U32.add(O.Right(_, 2n), O.Left(y1, 1n)), 1), wh); %Equal.sym(U32, y1, U32.from_nat(i), ey1) : F.At(m2, 1, U32.add(U32.add(O.Right(xl, 2n), O.Left(_, 1n)), 1), wh); (%hh0 : {Me.Read(m2, 1, U32.add(addr, 1)) == _ : Maybe<&2, U32>}; same1.read(m, m2, U32.add(addr, 1), s1))); give.turn.plain(Ma.Op.load{}, x1, x2, y1, y2, wl, wh, m2, ({==}, {==}), Rs.load(x1, x2, y1, y2, m2, wl, wh, g2, q2))), hi, hb, at)); \{}}; \{}}; \{}} : @dec2: Sigma<&2, &2, U32, wl2 => Sigma<&2, &2, U32, wh2 => K.P2(Re.Is(n, w, wl2, wh2), O.Two(m, 1, O.add.Left2(xl, i), wl2, wh2))>> -> PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Load.put(x, i, d, r), 2n, c, m, pc, acc, mgs, mxs, mqs, most)}(mem.load.decode(n, ws, gs, pg, cap, oks, m, xw, i, w, xl, xh, rx, hl, his))

# Decomposition of N.from(k + m, r + 2^k * q) into cat(k, m, N.from(k, r), N.from(m, q)) when r fits in k bits
def from.cat(k: Nat, +m: Nat, +r: Nat, +q: Nat, hr: K.Yes(N.fits(k, r))) ->
  {N.from(Nat.add(k, m), Nat.add(r, Q.times2(k, q))) == Wd.cat(k, m, N.from(k, r), N.from(m, q)) : Word(Nat.add(k, m))}:
  match k hr:
    case 0n hr0:
      %Equal.sym(Nat, r, 0n, {\{Zero: _ => {==}; \{Succ: p2 => hf => K.ff({1n+p2 == 0n : Nat}, hf); \{}}} : @r2: Nat -> @h2: K.Yes(N.fits(0n, r2)) -> {r2 == 0n : Nat}}(r, hr0)) : {N.from(m, Nat.add(_, q)) == Wd.cat(0n, m, N.from(0n, _), N.from(m, q)) : Word(m)}
      {==}
    case 1n++p hr0:
      -t4 = Nat.double(Q.times2(p, q))
      +b = Q.odd(r)
      +h = Q.half(r)
      -t3 = N.from(Nat.add(p, m), Nat.add(h, Q.times2(p, q)))
      -t2 = Nat.add(Nat.double(h), t4)
      -t1 = Wd.cat(1n+p, m, N.from(1n+p, Q.bit(b, h)), N.from(m, q))
      +er : {Q.bit(b, h) == r : Nat} = Q.halves(r)
      +hr1 : K.Yes(N.fits(1n+p, Q.bit(b, h))) = (%Equal.sym(Nat, Q.bit(b, h), r, er) : K.Yes(N.fits(1n+p, _)); hr0)
      +hh : K.Yes(N.fits(p, h)) = Q.fits.unbit(b, h, p, hr1)
      %er : {N.from(1n+Nat.add(p, m), Nat.add(_, Q.times2(1n+p, q))) == Wd.cat(1n+p, m, N.from(1n+p, _), N.from(m, q)) : Word(1n+Nat.add(p, m))}
      %Q.times2.out(p, q) : {N.from(1n+Nat.add(p, m), Nat.add(Q.bit(b, h), _)) == t1 : Word(1n+Nat.add(p, m))}
      %Equal.sym(Nat, Nat.add(Q.bit(b, h), t4), Q.bit(b, Nat.add(h, Q.times2(p, q))), By.bool(b, b2 => {Nat.add(Q.bit(b2, h), t4) == Q.bit(b2, Nat.add(h, Q.times2(p, q))) : Nat}, (%Equal.sym(Nat, Nat.double(Nat.add(h, Q.times2(p, q))), t2, Dou.double.add(h, Q.times2(p, q))) : {1n+t2 == 1n+_ : Nat}; {==}), Equal.sym(Nat, Nat.double(Nat.add(h, Q.times2(p, q))), t2, Dou.double.add(h, Q.times2(p, q))))) :
        {N.from(1n+Nat.add(p, m), _) == t1 : Word(1n+Nat.add(p, m))}
      %Equal.sym(Word(1n+Nat.add(p, m)), N.from(1n+Nat.add(p, m), Q.bit(b, Nat.add(h, Q.times2(p, q)))), WCon{b, t3}, Q.from.bit(b, Nat.add(h, Q.times2(p, q)), Nat.add(p, m))) :
        {_ == t1 : Word(1n+Nat.add(p, m))}
      %Equal.sym(Word(1n+p), N.from(1n+p, Q.bit(b, h)), WCon{b, N.from(p, h)}, Q.from.bit(b, h, p)) :
        {WCon{b, t3} == Wd.cat(1n+p, m, _, N.from(m, q)) : Word(1n+Nat.add(p, m))}
      Wd.con.eq(Nat.add(p, m), b, t3, Wd.cat(p, m, N.from(p, h), N.from(m, q)), from.cat(p, m, h, q, hh))

def shl7.cat(x: U32) -> {U32.shln(x, 7n) == U32{Wd.cat(7n, 25n, Word.zero(7n), Sd.Word.low(25n, 7n, Zf32.Float32.bits(x)))} : U32}:
  match x:
    case U32{WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def right7.cat(x: U32) -> {O.Right(x, 7n) == U32{Wd.cat(25n, 7n, Sd.Word.high(7n, 25n, Zf32.Float32.bits(x)), Word.zero(7n))} : U32}:
  match x:
    case U32{WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def fits.u32.split(+k: Nat, +m: Nat, +x: U32, +esum: {Nat.add(k, m) == 32n : Nat},
  +hf: K.Yes(N.fits(k, U32.to_nat(x)))) ->
  {N.from(Nat.add(k, m), U32.to_nat(x)) == Wd.cat(k, m, N.from(k, U32.to_nat(x)), Word.zero(m)) : Word(Nat.add(k, m))}:
  +e0 : {Nat.add(U32.to_nat(x), Q.times2(k, 0n)) == U32.to_nat(x) : Nat} =
    %K.add.zero(U32.to_nat(x)) : {Nat.add(U32.to_nat(x), Q.times2(k, 0n)) == _ : Nat}
    Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(x), z), Q.times2(k, 0n), 0n,
        (%Dou.mul.times2(k, 0n) : {_ == 0n : Nat}; {==}))
  %e0 : {N.from(Nat.add(k, m), _) == Wd.cat(k, m, N.from(k, U32.to_nat(x)), Word.zero(m)) : Word(Nat.add(k, m))}
  from.cat(k, m, U32.to_nat(x), 0n, hf)

def high.add16(+k: U32) -> {Wo.High(k, 16) == U32.add(U32.shln(k, 7n), 16) : U32}:
  +kl = Sd.Word.low(25n, 7n, Zf32.Float32.bits(k))
  -t2 = Wd.cat.of4(kl)
  +fl : Word(7n) = N.from(7n, 16n)
  -t3 = Wd.cat(7n, 25n, fl, kl)
  -t1 = Word.adc(32n, t2, Wd.cat.of2(fl), False{}, False{})
  %Equal.sym(U32, U32.shln(k, 7n), U32{t2}, shl7.cat(k)) : {U32.or(_, 16) == U32.add(_, 16) : U32}
  %Equal.sym(Word(32n), t1, t3, (%Wd.adc.zero(25n, kl) : {t1 == Wd.cat(7n, 25n, fl, _) : Word(32n)}; Wd.adc.cat(7n, 25n, Word.zero(7n), fl, kl, Word.zero(25n), False{}, False{}))) : {U32.or(U32{t2}, U32{Wd.cat.of2(fl)}) == U32{_} : U32}
  %Equal.trans(Word(32n), Word.or(32n, t2, Wd.cat.of2(fl)),
        Wd.cat(7n, 25n, Word.or(7n, Word.zero(7n), fl), Te.or.of4(kl)),
        t3,
        Wd.or.cat(7n, 25n, Word.zero(7n), fl, kl, Word.zero(25n)),
        (%Equal.sym(Word(7n), Word.or(7n, Word.zero(7n), fl), fl, Wd.zero.or(7n, fl)) : {Wd.cat(7n, 25n, _, Te.or.of4(kl)) == t3 : Word(32n)};
         Equal.cong(Word(25n), Word(32n), w => Wd.cat(7n, 25n, fl, w), Te.or.of4(kl), kl, Wd.or.zero(25n, kl)))) : {U32{Word.or(32n, t2, Wd.cat.of2(fl))} == U32{_} : U32}
  {==}

def cmp.cat.gt(n: Nat, +m: Nat, a: Word(n), b: Word(n), +c: Word(m), +d: Word(m),
  h: {Word.cmp(m, c, d) == GT{} : Cmp}) -> {Word.cmp(Nat.add(n, m), Wd.cat(n, m, a, c), Wd.cat(n, m, b, d)) == GT{} : Cmp}:
  match n a b:
    case 0n WNil{} WNil{}:
      h
    case 1n++p WCon{+x, +t} WCon{+y, +u}:
      %Equal.sym(Cmp, Word.cmp(Nat.add(p, m), Wd.cat(p, m, t, c), Wd.cat(p, m, u, d)), GT{}, cmp.cat.gt(p, m, t, u, c, d, h)) :
        {Word.cmp.fin(x, y, _) == GT{} : Cmp}
      {==}

def ptr.flags.hi25.du(dd: Bool, u: Bool, +m: Nat,
  h0: {Sd.Word.high(7n, 25n, Zf32.Float32.bits(Cd.Ptr.flags(False{}, False{}, m))) == Word.zero(25n) : Word(25n)},
  h1: {Sd.Word.high(7n, 25n, Zf32.Float32.bits(Cd.Ptr.flags(False{}, True{}, m))) == Word.zero(25n) : Word(25n)},
  h2: {Sd.Word.high(7n, 25n, Zf32.Float32.bits(Cd.Ptr.flags(True{}, False{}, m))) == Word.zero(25n) : Word(25n)},
  h3: {Sd.Word.high(7n, 25n, Zf32.Float32.bits(Cd.Ptr.flags(True{}, True{}, m))) == Word.zero(25n) : Word(25n)}) ->
  {Sd.Word.high(7n, 25n, Zf32.Float32.bits(Cd.Ptr.flags(dd, u, m))) == Word.zero(25n) : Word(25n)}:
  match dd u:
    case False{} False{}: h0
    case False{} True{}: h1
    case True{} False{}: h2
    case True{} True{}: h3

def ptr.flags.hi25.m(+dd: Bool, +u: Bool, m: Nat, +hm: K.Yes(Nat.is_lt(m, 16n))) ->
  {Sd.Word.high(7n, 25n, Zf32.Float32.bits(Cd.Ptr.flags(dd, u, m))) == Word.zero(25n) : Word(25n)}:
  match m hm:
    case 0n _: ptr.flags.hi25.du(dd, u, 0n, {==}, {==}, {==}, {==})
    case 1n _: ptr.flags.hi25.du(dd, u, 1n, {==}, {==}, {==}, {==})
    case 2n _: ptr.flags.hi25.du(dd, u, 2n, {==}, {==}, {==}, {==})
    case 3n _: ptr.flags.hi25.du(dd, u, 3n, {==}, {==}, {==}, {==})
    case 4n _: ptr.flags.hi25.du(dd, u, 4n, {==}, {==}, {==}, {==})
    case 5n _: ptr.flags.hi25.du(dd, u, 5n, {==}, {==}, {==}, {==})
    case 6n _: ptr.flags.hi25.du(dd, u, 6n, {==}, {==}, {==}, {==})
    case 7n _: ptr.flags.hi25.du(dd, u, 7n, {==}, {==}, {==}, {==})
    case 8n _: ptr.flags.hi25.du(dd, u, 8n, {==}, {==}, {==}, {==})
    case 9n _: ptr.flags.hi25.du(dd, u, 9n, {==}, {==}, {==}, {==})
    case 10n _: ptr.flags.hi25.du(dd, u, 10n, {==}, {==}, {==}, {==})
    case 11n _: ptr.flags.hi25.du(dd, u, 11n, {==}, {==}, {==}, {==})
    case 12n _: ptr.flags.hi25.du(dd, u, 12n, {==}, {==}, {==}, {==})
    case 13n _: ptr.flags.hi25.du(dd, u, 13n, {==}, {==}, {==}, {==})
    case 14n _: ptr.flags.hi25.du(dd, u, 14n, {==}, {==}, {==}, {==})
    case 15n _: ptr.flags.hi25.du(dd, u, 15n, {==}, {==}, {==}, {==})
    case 16n++p hf: K.ff({Sd.Word.high(7n, 25n, Zf32.Float32.bits(Cd.Ptr.flags(dd, u, 16n+p))) == Word.zero(25n) : Word(25n)}, (%A1.lt.none(p) : {_ == True{} : Bool}; hf))

def shr.pad.resize(p: Nat, q: Nat, t: Word(p), hle: Li.Le(p, q)) ->
  {Word.shr.pad(q, Sd.Word.resize(p, q, t)) == Sd.Word.resize(p, 1n+q, t) : Word(1n+q)}:
  match p q t hle:
    case 0n +q0 WNil{} _:
      %Equal.sym(Word(q0), Sd.Word.resize(0n, q0, t), Word.zero(q0), Wd.resize.zero(q0)) : {Word.shr.pad(q0, _) == Word.zero(1n+q0) : Word(1n+q0)}
      Q.pad1.zero(q0)
    case 1n++p0 0n +t0 hf:
      K.ff({Word.shr.pad(0n, Sd.Word.resize(1n+p0, 0n, t0)) == Sd.Word.resize(1n+p0, 1n, t0) : Word(1n)}, hf)
    case 1n++p0 1n++q0 WCon{+b, +u} hle0:
      Wd.con.eq(1n+q0, b, Word.shr.pad(q0, Sd.Word.resize(p0, q0, u)), Sd.Word.resize(p0, 1n+q0, u), shr.pad.resize(p0, q0, u, hle0))

def u32.shl.add_dist(+a: U32, +b: U32) -> {U32.shl(U32.add(a, b)) == U32.add(U32.shl(a), U32.shl(b)) : U32}:
  -t1 = U32.add(U32.add(a, b), U32.add(a, b))
  %Equal.sym(U32, U32.shl(U32.add(a, b)), t1, u32.shl.add(U32.add(a, b))) : {_ == U32.add(U32.shl(a), U32.shl(b)) : U32}
  %Equal.sym(U32, U32.shl(a), U32.add(a, a), u32.shl.add(a)) : {t1 == U32.add(_, U32.shl(b)) : U32}
  %Equal.sym(U32, U32.shl(b), U32.add(b, b), u32.shl.add(b)) : {t1 == U32.add(U32.add(a, a), _) : U32}
  Gr.eq([], [a, b], Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.v{1n}}, Gr.G.a{Gr.G.v{0n}, Gr.G.v{1n}}}, Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.v{0n}}, Gr.G.a{Gr.G.v{1n}, Gr.G.v{1n}}}, {==})

def u32.shln.add_dist(k: Nat, +a: U32, +b: U32) -> {U32.shln(U32.add(a, b), k) == U32.add(U32.shln(a, k), U32.shln(b, k)) : U32}:
  match k:
    case 0n:
      {==}
    case 1n++q:
      %u32.shl.add_dist(U32.shln(a, q), U32.shln(b, q)) : {U32.shl(U32.shln(U32.add(a, b), q)) == _ : U32}
      %u32.shln.add_dist(q, a, b) : {U32.shl(U32.shln(U32.add(a, b), q)) == U32.shl(_) : U32}
      {==}

def name.is_eq.eq(a: Re.Bs(), b: Re.Bs(), h: K.Yes(Sd.Name.is_eq(a, b))) -> {a == b : Re.Bs()}:
  match a b h:
    case Nil{} Nil{} _:
      {==}
    case Nil{} Con{_, _} hf:
      K.ff({a == b : Re.Bs()}, hf)
    case Con{_, _} Nil{} hf:
      K.ff({a == b : Re.Bs()}, hf)
    case Con{+x, +xs} Con{+y, +ys} +h0:
      +ex = Wd.byte_same(x, y, K.and.l(Sd.Byte.is_eq(x, y), Sd.Name.is_eq(xs, ys), h0))
      +eq_xs = name.is_eq.eq(xs, ys, K.and.r(Sd.Byte.is_eq(x, y), Sd.Name.is_eq(xs, ys), h0))
      %ex : {a == Con{_, ys} : Re.Bs()}
      %eq_xs : {Con{x, xs} == Con{x, _} : Re.Bs()}
      {==}

def label.is.eq(+h: Re.Bs(), +k: Re.Bs(), e: K.Yes(Nt.Label.is(Some{h}, k))) -> {h == k : Re.Bs()}:
  name.is_eq.eq(h, k, e)

def word.kind.lt64(+p: Nat, hle: Li.Le(1n+p, 32n)) ->
  K.Yes(BaseTest.eval(BaseTest.kind{}, 0, Te.High.word(p), 0, 64)):
  -t5 = O.Right(Te.High.word(p), 7n)
  -t3 = U32.from_nat(19n+p)
  +t1 = Wo.Kind.word(1n+p)
  +e1 : {t1 == t3 : U32} =
    (%Equal.sym(U32, U32.from_nat(1n+p), Gr.U(1n+p), N.u32.from(1n+p)) : {U32.add(18, _) == t3 : U32};
     %Equal.sym(U32, t3, Gr.U(19n+p), N.u32.from(19n+p)) : {U32.add(18, Gr.U(1n+p)) == _ : U32};
     Gr.eq([p], [], Gr.G.a{Gr.G.k{18}, Gr.G.n{Li.P{Li.C{1n}, Li.V{0n}}}}, Gr.G.n{Li.P{Li.C{19n}, Li.V{0n}}}, {==}))
  +hle50 : Li.Le(19n+p, 50n) = Li.le([p], [Li.F{Li.P{Li.C{1n}, Li.V{0n}}, Li.C{32n}}], Li.P{Li.C{19n}, Li.V{0n}}, Li.C{50n}, (hle, {==}))
  +hf25 : K.Yes(N.fits(25n, 19n+p)) = N.fits.le(25n, 19n+p, 50n, hle50, {==})
  +hf32 : K.Yes(N.fits(32n, 19n+p)) = N.fits.more(25n, 7n, 19n+p, hf25)
  +eto : {U32.to_nat(t3) == 19n+p : Nat} = U321.to.from(19n+p, hf32)
  +hk25 : K.Yes(N.fits(25n, U32.to_nat(t1))) =
    (%Equal.sym(U32, t1, t3, e1) : K.Yes(N.fits(25n, U32.to_nat(_)));
     %Equal.sym(Nat, U32.to_nat(t3), 19n+p, eto) : K.Yes(N.fits(25n, _)); hf25)
  %Equal.sym(U32, t5, t1, (+kl = N.from(25n, U32.to_nat(t1)); -t6 = Wd.cat.of4(kl); -t2 = Wd.cat(25n, 7n, kl, Word.zero(7n)); +fl = N.from(7n, U32.to_nat(16)); -t7 = Wd.cat.of2(fl); +t4 = Wd.cat(7n, 25n, fl, kl); +ek : {t1 == U32{t2} : U32} = Equal.trans(U32, t1, U32{N.from(32n, U32.to_nat(t1))}, U32{t2}, Dv.U32.nat(t1), (%fits.u32.split(25n, 7n, t1, {==}, hk25) : {U32{N.from(32n, U32.to_nat(t1))} == U32{_} : U32}; {==})); +ef : {16 == U32{t7} : U32} = Equal.trans(U32, 16, U32{N.from(32n, U32.to_nat(16))}, U32{t7}, Dv.U32.nat(16), (%fits.u32.split(7n, 25n, 16, {==}, {==}) : {U32{N.from(32n, U32.to_nat(16))} == U32{_} : U32}; {==})); +eshl : {U32.shln(t1, 7n) == U32{t6} : U32} = Equal.trans(U32, U32.shln(t1, 7n), U32{Wd.cat(7n, 25n, Word.zero(7n), Sd.Word.low(25n, 7n, Zf32.Float32.bits(t1)))}, U32{t6}, shl7.cat(t1), (%Equal.sym(U32, t1, U32{t2}, ek) : {U32{Wd.cat(7n, 25n, Word.zero(7n), Sd.Word.low(25n, 7n, Zf32.Float32.bits(_)))} == U32{t6} : U32}; Equal.cong(Word(25n), U32, w => U32{Wd.cat.of4(w)}, Sd.Word.low(25n, 7n, t2), kl, Wd.low.cat(25n, 7n, kl, Word.zero(7n))))); +eor : {Te.High.word(p) == U32{t4} : U32} = (%Equal.sym(U32, U32.shln(t1, 7n), U32{t6}, eshl) : {U32.or(_, 16) == U32{t4} : U32}; %Equal.sym(U32, 16, U32{t7}, ef) : {U32.or(U32{t6}, _) == U32{t4} : U32}; (%Equal.trans(Word(32n), Word.or(32n, t6, t7), Wd.cat(7n, 25n, Word.or(7n, Word.zero(7n), fl), Te.or.of4(kl)), t4, Wd.or.cat(7n, 25n, Word.zero(7n), fl, kl, Word.zero(25n)), (%Equal.sym(Word(7n), Word.or(7n, Word.zero(7n), fl), fl, Wd.zero.or(7n, fl)) : {Wd.cat(7n, 25n, _, Te.or.of4(kl)) == t4 : Word(32n)}; Equal.cong(Word(25n), Word(32n), w => Wd.cat(7n, 25n, fl, w), Te.or.of4(kl), kl, Wd.or.zero(25n, kl)))) : {U32{Word.or(32n, t6, t7)} == U32{_} : U32}; {==})); (%Equal.sym(U32, t1, U32{t2}, ek) : {t5 == _ : U32}; %Wd.high.cat(7n, 25n, fl, kl) : {t5 == U32{Wd.cat(25n, 7n, _, Word.zero(7n))} : U32}; %right7.cat(U32{t4}) : {t5 == _ : U32}; %eor : {t5 == O.Right(_, 7n) : U32}; {==}))) :
    K.Yes(U32.is_lt(U32.sub(_, 0), 64))
  %Equal.sym(U32, U32.sub(t1, 0), t1, Zhalf.u32.sub.zero(t1)) : K.Yes(U32.is_lt(_, 64))
  %Equal.sym(U32, t1, t3, e1) : K.Yes(U32.is_lt(_, 64))
  %Equal.sym(U32, t3, Gr.U(19n+p), N.u32.from(19n+p)) : K.Yes(U32.is_lt(_, 64))
  Nu.lt.yes(19n+p, 64n, hf32, {==}, Li.le([19n+p], [Li.F{Li.V{0n}, Li.C{50n}}], Li.P{Li.C{1n}, Li.V{0n}}, Li.C{64n}, (hle50, {==})))

# Shared runner for the packed branch of Field.put (Test succeeds -> Calc.put -> Go(r))
def field.put.packed(+s0: Nt.Special, +i: Nat, +xr: Cd.Ref, +d: Nat, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +w: Nt.Wd, +xl: U32, +xh: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +mgs: List<&2, Maybe<&2, Nat>>, +mxs: Md.Bytes(), +mqs: Md.Bytes(), +most: U32,
  +hgs: St.le.regs(s),
  +hvs_d: Li.Le(List.length(&2, Nt.Wd, vs), d),
  +hd: Li.Le(1n+d, top),
  +hsp: Fr.le.of2(cs),
  +nax: NotAny(xr), +rbx: RefBound(xr, top),
  +rmx: RefMatch(xr, n, m, Fr.fp.of2(cs, top, bank), xl, xh),
  +htest: K.Yes(BaseTest.eval(BaseTest.kind{}, xl, xh, 0, 64)),
  +heq_put: {Cd.Field.put(s0, i, xr, d, r) == Te.Test.kind(xr, i, d, r, s0) : Cd.Out},
  fcr: @+m1: Mm.Buffers -> RefMatch(xr, n, m1, Fr.fp.of2(cs, top, bank), xl, xh) -> CalcReady(Cd.Special.field(s0, i, xr), n, m1, Fr.fp.of2(cs, top, bank), top, w),
  hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  +hb: Bl.Block(Out.xs(Cd.Field.put(s0, i, xr, d, r)), n, m, pc, kc),
  at: Fr.at.Fp(c, m, pc, cs, top, bank, two, acc, mgs, mxs, mqs)) ->
  PutRes(n, top, two, s, vs, cs, bank, w, d, top, r, Cd.Field.put(s0, i, xr, d, r), 6n, c, m, pc, acc, mgs, mxs, mqs, most):
  +t6 = Cd.Out.count(r)
  +t3 = Cd.Special.field(s0, i, xr)
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +cell = Cd.Load.put(xr, i, d, r)
  +g = Cd.Go(t6, cell)
  +cp = Cd.Calc.put(t3, d, g)
  +t4 = Te.Instr.kind(xr, cell, cp)
  +t2 = Cd.Out.count(cp)
  +o = Te2.Test.kind(xr, cell, cp)
  +t5 = JumpTarget.count(pc, o, cp)
  +hb0 : Bl.Block(Out.xs(o), n, m, pc, kc) = (%heq_put : Bl.Block(Out.xs(_), n, m, pc, kc); hb)
  +htop = Li.le([d, top], [Li.f.P()], Li.C{1n}, Li.V{1n}, (hd, {==}))
  +hvs = Li.le([List.length(&2, Nt.Wd, vs), d, top], [Li.F{Li.V{0n}, Li.V{1n}}, Li.f.P6()], Li.V{0n}, Li.V{2n}, (hvs_d, (hd, {==})))
  +rmp : RefMatch(Cd.Packed(), n, m, fp, 0, 64) =
    (Equal.sym(U32, Re.Number(n, Cd.Word32.k{0}), 0, number.k(n, 0)), Equal.sym(U32, Re.Number(n, Cd.Word32.k{64}), 64, number.k(n, 64)))
  +ecnt : {Cd.Out.count(o) == U32.inc(t2) : U32} = out.count.ins(cp, t4)
  +epc1 : {U32.add(pc, 4) == t5 : U32} =
    (%Equal.sym(U32, Cd.Out.count(o), U32.inc(t2), ecnt) : {U32.add(pc, 4) == JumpTarget(pc, _, t2) : U32};
     jump.inc.self(pc, t2))
  +j1 : JumpRes(n, top, two, s, vs, cs, bank, t5, 2n, c, m, acc, mgs, mxs, mqs, most) =
    (%epc1 : JumpRes(n, top, two, s, vs, cs, bank, _, 2n, c, m, acc, mgs, mxs, mqs, most);
     test.step(TestOp.kind(), xr, Cd.Packed(), Cd.Out.count(cell), cp, True{}, n, top, two, s, vs, cs, bank, xl, xh, 0, 64, c, m, pc, kc, acc, mgs, mxs, mqs, most,
       hgs, hvs, htop, hsp, htest, nax, Unit{}, compat.const.r(xr, Cd.Word32.k{0}, Cd.Word32.k{64}, n, m, fp, xl, xh, rmx), rbx, Unit{}, rmx, rmp, hi, hb0, at))
  +ec_sp = {\{Nt.Special.succ: _ => {==}; \{Nt.Special.wcon: \{Zero: {==}; \{Succ: _ => {==}; \{}}}; \{Nt.Special.u32: _ => {==}; \{Nt.Special.zero: _ => {==}; \{Nt.Special.wnil: _ => {==}; \{Nt.Special.none: _ => {==}; \{}}}}}}} : @s2: Nt.Special -> @i2: Nat -> {Calc.budget(Cd.Special.field(s2, i2, xr)) == 2n : Nat}}(s0, i)
  +res : PutRes(n, top, two, s, vs, cs, bank, w, d, top, r, o, 6n, c, m, pc, acc, mgs, mxs, mqs, most) =
    jump.then.put(n, top, two, s, vs, cs, bank, w, d, top, cp, r, o, 2n, 4n, c, m, pc, acc, mgs, mxs, mqs, most, K.le.refl(top), j1,
      +k1 => +m1 => s3_1 => s1_1 => sr_1 => kb_1 => hi1 => at1 =>
        (+t1 = Md.Steps(k1, c, most); +hb_o1 = Bl.block.same3(Out.xs(o), n, m, m1, pc, kc, s3_1, hb0)
        +hb_c1 : Bl.Block(Con{t4, Out.xs(cp)}, n, m1, pc, kc) =
          (%out.xs.ins(cp, t4) : Bl.Block(_, n, m1, pc, kc); hb_o1)
        +kc1 = U32.add(kc, Bl.Mode.consts(Te.mode.of2(xr, kc, pc), Cd.Ref.mode(Cd.Packed(), U32.add(U32.sub(kc, pc), Cd.Mode.size(Te.mode.of2(xr, kc, pc))))))
        +pc1 = t5
        +hb_cp1 : Bl.Block(Out.xs(cp), n, m1, pc1, kc1) =
          (%epc1 : Bl.Block(Out.xs(cp), n, m1, _, kc1); block.ins.tail(Ma.Op.kind{}, xr, Cd.Packed(), 0, Cd.Far(Cd.Out.count(cell), cp), cp, n, m1, pc, kc, hb_c1))
        +rmx1 = ref.match.keep_below(xr, n, m, m1, fp, top, xl, xh, s1_1, sr_1, kb_1, rbx, rmx)
        +p_cp : PutRes(n, top, two, s, vs, cs, bank, w, d, top, g, cp, 2n, t1, m1, pc1, acc, mgs, mxs, mqs, most) =
          (%ec_sp : PutRes(n, top, two, s, vs, cs, bank, w, d, top, g, cp, _, t1, m1, pc1, acc, mgs, mxs, mqs, most);
           calc.put(t3, d, g, n, top, two, s, vs, cs, bank, w, t1, m1, pc1, kc1, acc, mgs, mxs, mqs, most, hgs, hvs_d, hd, hsp, fcr(m1)(rmx1), hi1, hb_cp1, at1))
        put.then.jump(n, top, two, s, vs, cs, bank, w, d, top, g, r, cp, 2n, 2n, t1, m1, pc1, kc1, acc, mgs, mxs, mqs, most,
          hd, K.le.refl(top), hb_cp1,
          peel.trans(cp, g, r, peel.calc(t3, d, g), peel.trans(g, cell, r, peel.go(t6, cell), peel.give(Ma.Op.load{}, xr, Cd.Num(i), d, r))),
          p_cp,
          +k2 => +m2 => kc2 => hi2 => hbg2 => at2 =>
            %jump.trans(pc1, t2, Cd.Out.count(g), t6) : JumpRes(n, top, two, s, vs, cs, bank, _, 2n, Md.Steps.of3(k2, k1, c, most), m2, acc, mgs, mxs, mqs, most)
            go.step(t6, cell, n, top, two, s, vs, cs, bank, Md.Steps.of3(k2, k1, c, most), m2, JumpTarget.count(pc1, cp, g), kc2, acc, mgs, mxs, mqs, most, hgs, hvs, htop, hsp, hi2, hbg2, at2))))
  %Equal.sym(Cd.Out, Cd.Field.put(s0, i, xr, d, r), o, heq_put) : PutRes(n, top, two, s, vs, cs, bank, w, d, top, r, _, 6n, c, m, pc, acc, mgs, mxs, mqs, most)
  res

# Heap-pointer branch of Field.put when Special.of(k) != none (Test fails -> jumps to Load.put)
def field.put.ptr.sp(+s0: Nt.Special, +i: Nat, +xr: Cd.Ref, +d: Nat, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32,
  +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +oks: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +k0: Re.Bs(), +cm: Nat, +dd: Bool, +a: Nat, +u: Bool, +w: Nt.Wd, +xl: U32, +xh: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +mgs: List<&2, Maybe<&2, Nat>>, +mxs: Md.Bytes(), +mqs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, gs), 8n),
  +hvs_d: Li.Le(List.length(&2, Nt.Wd, vs), d),
  +hd: Li.Le(1n+d, top),
  +hsp: Fr.le.of2(cs),
  +nax: NotAny(xr), +rbx: RefBound(xr, top),
  +rmx: RefMatch(xr, n, m, Fr.fp.of2(cs, top, bank), xl, xh),
  +rx: Re.Is(n, Te4.ptr.ctor(k0, cm, dd, a, u), xl, xh),
  +hl: {Nt.Mem.load(ws, pg, Te4.ptr.ctor(k0, cm, dd, a, u), i) == Some{w} : Maybe<&2, Nt.Wd>},
  +heq_put: {Cd.Field.put(s0, i, xr, d, r) == Te.Test.kind(xr, i, d, r, s0) : Cd.Out},
  hi: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, m),
  +hb: Bl.Block(Out.xs(Cd.Field.put(s0, i, xr, d, r)), n, m, pc, kc),
  at: Fr.at.Fp(c, m, pc, cs, top, bank, two, acc, mgs, mxs, mqs)) ->
  PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Field.put(s0, i, xr, d, r), 6n, c, m, pc, acc, mgs, mxs, mqs, most):
  -t17 = O.Right(xh, 7n)
  +t15 = Cd.Load.put(xr, i, d, r)
  -t13 = Cd.Wd.ref(Nt.Wd.ptr{Nt.Cell.ctor{k0, cm}, dd, 0n, u})
  -t10 = K.P2(K.Yes(Nat.is_lt(0n, cm)), K.Yes(Nat.is_lt(cm, 16n)))
  +t2: Nt.State = Nt.State{ws, gs, pg, cap, oks}
  +t1 = Cd.Ptr.flags(dd, u, cm)
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +cell = t15
  +g = Cd.Go(Cd.Out.count(r), cell)
  +cp = Cd.Calc.put(Cd.Special.field(s0, i, xr), d, g)
  +o = Te2.Test.kind(xr, cell, cp)
  +t11 = JumpTarget.count(pc, o, cell)
  +hb0 : Bl.Block(Out.xs(o), n, m, pc, kc) = (%heq_put : Bl.Block(Out.xs(_), n, m, pc, kc); hb)
  +htop = Li.le([d, top], [Li.f.P()], Li.C{1n}, Li.V{1n}, (hd, {==}))
  +hvs = Li.le([List.length(&2, Nt.Wd, vs), d, top], [Li.F{Li.V{0n}, Li.V{1n}}, Li.f.P6()], Li.V{0n}, Li.V{2n}, (hvs_d, (hd, {==})))
  +rmp : RefMatch(Cd.Packed(), n, m, fp, 0, 64) =
    (Equal.sym(U32, Re.Number(n, Cd.Word32.k{0}), 0, number.k(n, 0)), Equal.sym(U32, Re.Number(n, Cd.Word32.k{64}), 64, number.k(n, 64)))
  +j1 = test.step(TestOp.kind(), xr, Cd.Packed(), Cd.Out.count(cell), cp, False{}, n, top, two, t2, vs, cs, bank, xl, xh, 0, 64, c, m, pc, kc, acc, mgs, mxs, mqs, most,
    hgs, hvs, htop, hsp, (+w : Nt.Wd = Te4.ptr.ctor(k0, cm, dd, a, u); -t7 = K.P2({xl == Re.Lo(n, Cd.Wd.ref(w)) : U32}, {xh == Re.Hi(n, Cd.Wd.ref(w)) : U32}); +hok = K.p2.fst(Re.Ok(n, w), t7, rx); +hhalves = K.p2.snd(Re.Ok(n, w), t7, rx); +ehi : {xh == Re.Hi(n, t13) : U32} = K.p2.snd({xl == Re.Lo(n, Cd.Wd.ref(w)) : U32}, {xh == Re.Hi(n, Cd.Wd.ref(w)) : U32}, hhalves); +hsnd = K.p2.snd({Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}, Re.Sound(n, w), hok); +hlbl = K.p2.fst(Re.Label(n, k0), t10, hsnd); +hm2 = K.p2.snd(Re.Label(n, k0), t10, hsnd); +hm = K.p2.snd(K.Yes(Nat.is_lt(0n, cm)), K.Yes(Nat.is_lt(cm, 16n)), hm2); {\{Re.Nums: ps => +ls => ehi0 => (-t16 = Nm.Trie.get(U32, k0, ls); \{Tuple: +lbl => +lat => (-t8 = K.Yes(U32.is_lt(63, lbl)); (-t6 = K.Yes(U32.is_lt(lbl, 16777216)); (-t3 = Wo.High(lbl, t1); -t12 = O.Right(t3, 7n); (+eg = K.p2.fst({t16 == Some{lbl} : Maybe<&2, U32>}, K.P2(t8, t6), lat); +hbounds = K.p2.snd({t16 == Some{lbl} : Maybe<&2, U32>}, K.P2(t8, t6), lat); +h63 = K.p2.fst(t8, t6, hbounds); +hlt16 = K.p2.snd(t8, t6, hbounds); +ehi2 : {xh == t3 : U32} = Equal.trans(U32, xh, Lk.Word32.number(Cd.Word32.high{k0, t1}, ps, ls), t3, ehi0, (%Equal.sym(Maybe<&2, U32>, t16, Some{lbl}, eg) : {Wo.High(Maybe.default(&2, U32, _, 0), t1) == t3 : U32}; {==})); +hhi7 = {\{EQ: x0 => ec0 => _ => Wd.eq.word(7n, high.bits2(x0), Word.zero(7n), ec0); \{LT: +x0 => ec0 => _ => (-t5 = Cmp.is_lt(Word.cmp(7n, high.bits2(x0), Word.zero(7n))); (+hfl : K.Yes(False{}) = Equal.trans(Bool, False{}, t5, True{}, Equal.sym(Bool, t5, False{}, Wd.lt.zero(7n, high.bits2(x0))), (%ec0 : {t5 == Cmp.is_lt(_) : Bool}; {==})); K.ff({high.bits2(x0) == Word.zero(7n) : Word(7n)}, hfl))); \{GT: \{U32: +w4 => ec0 => hlt0 => (+k16 = Zf32.Float32.bits(16777216); -t9 = Cmp.is_lt(Word.cmp(32n, w4, k16)); +egt : {Word.cmp(32n, w4, k16) == GT{} : Cmp} = (%Wd.cat.eta(25n, 7n, w4) : {Word.cmp(32n, _, k16) == GT{} : Cmp}; cmp.cat.gt(25n, 7n, Sd.Word.low(25n, 7n, w4), Sd.Word.low(25n, 7n, k16), Sd.Word.high(25n, 7n, w4), Word.zero(7n), ec0)); +hfl : K.Yes(False{}) = Equal.trans(Bool, False{}, t9, True{}, Equal.sym(Bool, t9, False{}, (%egt : {t9 == Cmp.is_lt(_) : Bool}; {==})), hlt0); K.ff({Sd.Word.high(25n, 7n, w4) == Word.zero(7n) : Word(7n)}, hfl)); \{}}; \{}}}} : @c2: Cmp -> @x4: U32 -> @ec2: {Word.cmp(7n, high.bits2(x4), Word.zero(7n)) == c2 : Cmp} -> @hlt2: K.Yes(U32.is_lt(x4, 16777216)) -> {high.bits2(x4) == Word.zero(7n) : Word(7n)}}(Word.cmp(7n, high.bits2(lbl), Word.zero(7n)), lbl, {==}, hlt16); +er7 : {t17 == lbl : U32} = Equal.trans(U32, t17, t12, lbl, (%ehi2 : {t17 == O.Right(_, 7n) : U32}; {==}), (+kl = Sd.Word.low(25n, 7n, Zf32.Float32.bits(lbl)); -t14 = Wd.cat.of4(kl); +fl = Sd.Word.low(7n, 25n, Zf32.Float32.bits(t1)); +t4 = Wd.cat(7n, 25n, fl, kl); +ek : {lbl == U32{Wd.cat(25n, 7n, kl, Word.zero(7n))} : U32} = {\{U32: +w2 => hz0 => (%hz0 : {U32{w2} == U32{Wd.cat(25n, 7n, Sd.Word.low(25n, 7n, w2), _)} : U32}; %Equal.sym(Word(32n), Wd.cat(25n, 7n, Sd.Word.low(25n, 7n, w2), Sd.Word.high(25n, 7n, w2)), w2, Wd.cat.eta(25n, 7n, w2)) : {U32{w2} == U32{_} : U32}; {==}); \{}} : @x2: U32 -> @hz2: {high.bits2(x2) == Word.zero(7n) : Word(7n)} -> {x2 == U32{Wd.cat(25n, 7n, Sd.Word.low(25n, 7n, Zf32.Float32.bits(x2)), Word.zero(7n))} : U32}}(lbl, hhi7); +ef : {t1 == U32{Wd.cat.of2(fl)} : U32} = {\{U32: +w3 => hz02 => (%hz02 : {U32{w3} == U32{Wd.cat(7n, 25n, Sd.Word.low(7n, 25n, w3), _)} : U32}; %Equal.sym(Word(32n), Wd.cat(7n, 25n, Sd.Word.low(7n, 25n, w3), Sd.Word.high(7n, 25n, w3)), w3, Wd.cat.eta(7n, 25n, w3)) : {U32{w3} == U32{_} : U32}; {==}); \{}} : @x3: U32 -> @hz3: {Sd.Word.high(7n, 25n, Zf32.Float32.bits(x3)) == Word.zero(25n) : Word(25n)} -> {x3 == U32{Wd.cat(7n, 25n, Sd.Word.low(7n, 25n, Zf32.Float32.bits(x3)), Word.zero(25n))} : U32}}(t1, ptr.flags.hi25.m(dd, u, cm, hm)); +eshl : {U32.shln(lbl, 7n) == U32{t14} : U32} = shl7.cat(lbl); +eor : {t3 == U32{t4} : U32} = (%Equal.sym(U32, U32.shln(lbl, 7n), U32{t14}, eshl) : {U32.or(_, t1) == U32{t4} : U32}; %Equal.sym(U32, t1, U32{Wd.cat.of2(fl)}, ef) : {U32.or(U32{t14}, _) == U32{t4} : U32}; (%Equal.trans(Word(32n), Word.or(32n, t14, Wd.cat.of2(fl)), Wd.cat(7n, 25n, Word.or(7n, Word.zero(7n), fl), Te.or.of4(kl)), t4, Wd.or.cat(7n, 25n, Word.zero(7n), fl, kl, Word.zero(25n)), (%Equal.sym(Word(7n), Word.or(7n, Word.zero(7n), fl), fl, Wd.zero.or(7n, fl)) : {Wd.cat(7n, 25n, _, Te.or.of4(kl)) == t4 : Word(32n)}; Equal.cong(Word(25n), Word(32n), w5 => Wd.cat(7n, 25n, fl, w5), Te.or.of4(kl), kl, Wd.or.zero(25n, kl)))) : {U32{Word.or(32n, t14, Wd.cat.of2(fl))} == U32{_} : U32}; {==})); (%Equal.sym(U32, lbl, U32{Wd.cat(25n, 7n, kl, Word.zero(7n))}, ek) : {t12 == _ : U32}; %Wd.high.cat(7n, 25n, fl, kl) : {t12 == U32{Wd.cat(25n, 7n, _, Word.zero(7n))} : U32}; %right7.cat(U32{t4}) : {t12 == _ : U32}; %eor : {t12 == O.Right(_, 7n) : U32}; {==}))); %Equal.sym(U32, t17, lbl, er7) : K.No(U32.is_lt(U32.sub(_, 0), 64)); %Equal.sym(U32, U32.sub(lbl, 0), lbl, Zhalf.u32.sub.zero(lbl)) : K.No(U32.is_lt(_, 64)); {\{U32: +wl => h63_0 => (+h64 : K.Yes(U32.is_le(64, U32{wl})) = (%Equal.sym(Cmp, Word.cmp(32n, Zf32.Float32.bits(64), wl), Nat.cmp(64n, N.to(32n, wl)), Q.cmp.to(32n, Zf32.Float32.bits(64), wl)) : K.Yes(Cmp.is_le(_)); K.lt.le(63n, U32.to_nat(U32{wl}), Q.lt.nat(63, U32{wl}, h63_0))); Q.le.not(64, U32{wl}, h64)); \{}} : @lbl2: U32 -> @+h632: K.Yes(U32.is_lt(63, lbl2)) -> K.No(U32.is_lt(lbl2, 64))}(lbl, h63))))); \{}}); \{}} : @n2: Re.Nums -> @+ehi3: {xh == Re.Hi(n2, t13) : U32} -> @hlbl2: Re.Label(n2, k0) -> K.No(BaseTest.eval(BaseTest.kind{}, xl, xh, 0, 64))}(n, ehi, hlbl)), nax, Unit{}, compat.const.r(xr, Cd.Word32.k{0}, Cd.Word32.k{64}, n, m, fp, xl, xh, rmx), rbx, Unit{}, rmx, rmp, hi, hb0, at)
  +res4 : PutRes(n, top, two, t2, vs, cs, bank, w, d, top, r, o, 4n, c, m, pc, acc, mgs, mxs, mqs, most) =
    jump.then.put(n, top, two, t2, vs, cs, bank, w, d, top, cell, r, o, 2n, 2n, c, m, pc, acc, mgs, mxs, mqs, most, K.le.refl(top), j1,
      +k1 => +m1 => s3_1 => s1_1 => sr_1 => kb_1 => hi1 => at1 =>
        peel_cell = peel.trans(o, cp, cell, peel.test(Ma.Op.kind{}, xr, Cd.Packed(), Cd.Out.count(cell), cp),
          peel.trans(cp, g, cell, peel.calc(Cd.Special.field(s0, i, xr), d, g), peel.go(Cd.Out.count(r), cell)))
        +pl = peel_cell(n)(m1)(pc)(kc)(Bl.block.same3(Out.xs(o), n, m, m1, pc, kc, s3_1, hb0))
        +rmx1 = ref.match.keep_below(xr, n, m, m1, fp, top, xl, xh, s1_1, sr_1, kb_1, rbx, rmx)
        {\{Tuple: kc_c => hb_c => load.put(xr, i, d, r, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, Te4.ptr.ctor(k0, cm, dd, a, u), w, xl, xh, Md.Steps(k1, c, most), m1, t11, kc_c, acc, mgs, mxs, mqs, most, hgs, hvs_d, hd, hsp, nax, rbx, rmx1, rx, hl, hi1, hb_c, at1); \{}} : @pl2: Sigma<&2, &2, U32, kc_c2 => Bl.Block(Out.xs(t15), n, m1, t11, kc_c2)> -> PutRes(n, top, two, t2, vs, cs, bank, w, d, top, r, t15, 2n, Md.Steps(k1, c, most), m1, t11, acc, mgs, mxs, mqs, most)}(pl))
  %Equal.sym(Cd.Out, Cd.Field.put(s0, i, xr, d, r), o, heq_put) : PutRes(n, top, two, t2, vs, cs, bank, w, d, top, r, _, 6n, c, m, pc, acc, mgs, mxs, mqs, most)
  put.weaken(n, top, two, t2, vs, cs, bank, w, d, top, r, o, 4n, 6n, c, m, pc, acc, mgs, mxs, mqs, most, {==}, res4)

def special.field.succ(+p: Nat, +xr: Cd.Ref, +n: Re.Nums, +m: Mm.Buffers, +fp: Nat, +top: Nat, +xl: U32, +xh: U32,
  +nax: NotAny(xr), +rbx: RefBound(xr, top), +rmx: RefMatch(xr, n, m, fp, xl, xh),
  +rx: Re.Is(n, Nt.Wd.nat{1n+p}, xl, xh)) ->
  CalcReady(Cd.Special.field(Nt.Special.succ{}, 0n, xr), n, m, fp, top, Nt.Wd.nat{p}):
  +w0 : Nt.Wd = Nt.Wd.nat{1n+p}
  +hok = K.p2.fst(Re.Ok(n, w0), K.P2({xl == Re.Lo(n, Cd.Wd.ref(w0)) : U32}, {xh == Re.Hi(n, Cd.Wd.ref(w0)) : U32}), rx)
  +r1 = K.p2.snd(Re.Ok(n, w0), K.P2({xl == Re.Lo(n, Cd.Wd.ref(w0)) : U32}, {xh == Re.Hi(n, Cd.Wd.ref(w0)) : U32}), rx)
  +hfit = K.p2.fst({Nt.Wd.fit(w0) == Some{w0} : Maybe<&2, Nt.Wd>}, Re.Sound(n, w0), hok)
  +elo = K.p2.fst({xl == Re.Lo(n, Cd.Wd.ref(w0)) : U32}, {xh == Re.Hi(n, Cd.Wd.ref(w0)) : U32}, r1)
  +ehi = K.p2.snd({xl == Re.Lo(n, Cd.Wd.ref(w0)) : U32}, {xh == Re.Hi(n, Cd.Wd.ref(w0)) : U32}, r1)
  +hf1 : K.Yes(N.fits(32n, 1n+p)) =
    (%Zlimits.fits.eq(1n+p) : K.Yes(_);
     Rf.op.fit.true(Nt.Nat.fits(1n+p), Nt.Wd.nat{1n+p}, Nt.Wd.nat{1n+p}, hfit))
  +hfp : K.Yes(Nt.Nat.fits(p)) =
    (%Equal.sym(Bool, Nt.Nat.fits(p), N.fits(32n, p), Zlimits.fits.eq(p)) : K.Yes(_);
     N.fits.le(32n, p, 1n+p, Li.le([p], [], Li.V{0n}, Li.P{Li.C{1n}, Li.V{0n}}, {==}), hf1))
  +exl : {xl == U32.from_nat(1n+p) : U32} = Equal.trans(U32, xl, Re.Number(n, Cd.Word32.k{U32.from_nat(1n+p)}), U32.from_nat(1n+p), elo, number.k(n, U32.from_nat(1n+p)))
  +exh : {xh == Wo.High(Wo.Kind.nat(), 16) : U32} = Equal.trans(U32, xh, Re.Number(n, Cd.Word32.k{Wo.High(Wo.Kind.nat(), 16)}), Wo.High(Wo.Kind.nat(), 16), ehi, number.k(n, Wo.High(Wo.Kind.nat(), 16)))
  +rw : Re.Is(n, Nt.Wd.nat{p}, U32.from_nat(p), Wo.High(Wo.Kind.nat(), 16)) =
    (((%Equal.sym(Bool, Nt.Nat.fits(p), True{}, hfp) : {Nt.Op.fit(_, Nt.Wd.nat{p}) == Some{Nt.Wd.nat{p}} : Maybe<&2, Nt.Wd>}; {==}), Unit{}),
     (Equal.sym(U32, Re.Number(n, Cd.Word32.k{U32.from_nat(p)}), U32.from_nat(p), number.k(n, U32.from_nat(p))),
      Equal.sym(U32, Re.Number(n, Cd.Word32.k{Wo.High(Wo.Kind.nat(), 16)}), Wo.High(Wo.Kind.nat(), 16), number.k(n, Wo.High(Wo.Kind.nat(), 16)))))
  +rmy : RefMatch(Cd.Const(1, 0), n, m, fp, 1, 0) =
    (Equal.sym(U32, Re.Number(n, Cd.Word32.k{1}), 1, number.k(n, 1)), Equal.sym(U32, Re.Number(n, Cd.Word32.k{0}), 0, number.k(n, 0)))
  R => k => k(U32.from_nat(p))(Wo.High(Wo.Kind.nat(), 16))(rw)(R2 => k2 =>
    k2(xl)(xh)(1)(0)(compat.const.r(xr, Cd.Word32.k{1}, Cd.Word32.k{0}, n, m, fp, xl, xh, rmx))(rbx)(Unit{})(rmx)(rmy)(
      +ws => +m2 => +x1 => +x2 => +y1 => +y2 => _ => vx => vy =>
        +eqx = isval.eq(xr, xl, xh, x1, x2, nax, vx)
        +ex1 = Equal.trans(U32, x1, xl, U32.from_nat(1n+p), K.p2.fst({x1 == xl : U32}, {x2 == xh : U32}, eqx), exl)
        +ex2 = Equal.trans(U32, x2, xh, Wo.High(Wo.Kind.nat(), 16), K.p2.snd({x1 == xl : U32}, {x2 == xh : U32}, eqx), exh)
        +ey1 = K.p2.fst({y1 == 1 : U32}, {y2 == 0 : U32}, vy)
        +erl : {U32.sub(x1, y1) == U32.from_nat(p) : U32} =
          (%Equal.sym(U32, x1, U32.from_nat(1n+p), ex1) : {U32.sub(_, y1) == U32.from_nat(p) : U32};
           %Equal.sym(U32, y1, 1, ey1) : {U32.sub(U32.from_nat(1n+p), _) == U32.from_nat(p) : U32}; U321.succ.pred(p))
        %erl : GiveTurn(Ma.Op.sub{}, x1, x2, y1, y2, _, Wo.High(Wo.Kind.nat(), 16), m2)
        %ex2 : GiveTurn(Ma.Op.sub{}, x1, x2, y1, y2, U32.sub(x1, y1), _, m2)
        give.turn.plain(Ma.Op.sub{}, x1, x2, y1, y2, U32.sub(x1, y1), x2, m2, ({==}, {==}), V.sub(x1, x2, y1, y2, m2))))

def field.put.nat(+k: Re.Bs(), i: Nat, +p: Nat, +xr: Cd.Ref, +d: Nat, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +w: Nt.Wd, +xl: U32, +xh: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +mgs: List<&2, Maybe<&2, Nat>>, +mxs: Md.Bytes(), +mqs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs_d: Li.Le(List.length(&2, Nt.Wd, vs), d),
  +hd: Li.Le(1n+d, top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +nax: NotAny(xr), +rbx: RefBound(xr, top),
  +rmx: RefMatch(xr, n, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank), xl, xh),
  +rx: Re.Is(n, Nt.Wd.nat{1n+p}, xl, xh),
  +ek: {Nt.Name.succ() == k : Re.Bs()},
  hf: {Nt.Wd.part(Nt.Wd.nat{1n+p}, i) == Some{w} : Maybe<&2, Nt.Wd>},
  hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  hb: Bl.Block(Out.xs(Cd.Field.put(Nt.Special.of(k), i, xr, d, r)), n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, mgs, mxs, mqs)) ->
  PutRes(n, top, two, s, vs, cs, bank, w, d, top, r, Cd.Field.put(Nt.Special.of(k), i, xr, d, r), 6n, c, m, pc, acc, mgs, mxs, mqs, most):
  match i hf hb:
    case 0n hf0 hb0:
      (_, r1) = rx
      (_, ehi) = r1
      +ew = K.some.inj(Nt.Wd, Nt.Wd.nat{p}, w, hf0)
      +fp = Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)
      +exh : {xh == Wo.High(Wo.Kind.nat(), 16) : U32} =
        Equal.trans(U32, xh, Re.Number(n, Cd.Word32.k{Wo.High(Wo.Kind.nat(), 16)}), Wo.High(Wo.Kind.nat(), 16), ehi, number.k(n, Wo.High(Wo.Kind.nat(), 16)))
      +htest : K.Yes(BaseTest.eval(BaseTest.kind{}, xl, xh, 0, 64)) =
        (%Equal.sym(U32, xh, Wo.High(Wo.Kind.nat(), 16), exh) : K.Yes(BaseTest.eval(BaseTest.kind{}, xl, _, 0, 64)); {==})
      +hb1 : Bl.Block(Out.xs(Cd.Field.put(Nt.Special.succ{}, 0n, xr, d, r)), n, m, pc, kc) =
        (%Equal.sym(Re.Bs(), Nt.Name.succ(), k, ek) : Bl.Block(Out.xs(Cd.Field.put(Nt.Special.of(_), 0n, xr, d, r)), n, m, pc, kc); hb0)
      %ek : PutRes(n, top, two, s, vs, cs, bank, w, d, top, r, Cd.Field.put(Nt.Special.of(_), 0n, xr, d, r), 6n, c, m, pc, acc, mgs, mxs, mqs, most)
      %ew : PutRes(n, top, two, s, vs, cs, bank, _, d, top, r, Cd.Field.put(Nt.Special.succ{}, 0n, xr, d, r), 6n, c, m, pc, acc, mgs, mxs, mqs, most)
      field.put.packed(Nt.Special.succ{}, 0n, xr, d, r, n, top, two, s, vs, cs, bank, Nt.Wd.nat{p}, xl, xh, c, m, pc, kc, acc, mgs, mxs, mqs, most,
        hgs, hvs_d, hd, hsp, nax, rbx, rmx, htest, {==},
        +m1 => rmx1 => special.field.succ(p, xr, n, m1, fp, top, xl, xh, nax, rbx, rmx1, rx), hi, hb1, at)
    case 1n++j hf0 _:
      K.none.some(Nt.Wd, PutRes(n, top, two, s, vs, cs, bank, w, d, top, r, Cd.Field.put(Nt.Special.of(k), 1n+j, xr, d, r), 6n, c, m, pc, acc, mgs, mxs, mqs, most), w, hf0)

def special.field.wcon1(+p: Nat, +b: Bool, +t: Word(p), +xr: Cd.Ref, +n: Re.Nums, +m: Mm.Buffers, +fp: Nat, +top: Nat, +xl: U32, +xh: U32,
  +nax: NotAny(xr), +rbx: RefBound(xr, top), +rmx: RefMatch(xr, n, m, fp, xl, xh),
  +rx: Re.Is(n, Nt.Wd.word{1n+p, WCon{b, t}}, xl, xh)) ->
  CalcReady(Cd.Special.field(Nt.Special.wcon{}, 1n, xr), n, m, fp, top, Nt.Wd.word{p, t}):
  +w0 : Nt.Wd = Nt.Wd.word{1n+p, WCon{b, t}}
  +hok = K.p2.fst(Re.Ok(n, w0), K.P2({xl == Re.Lo(n, Cd.Wd.ref(w0)) : U32}, {xh == Re.Hi(n, Cd.Wd.ref(w0)) : U32}), rx)
  +r1 = K.p2.snd(Re.Ok(n, w0), K.P2({xl == Re.Lo(n, Cd.Wd.ref(w0)) : U32}, {xh == Re.Hi(n, Cd.Wd.ref(w0)) : U32}), rx)
  +hfit = K.p2.fst({Nt.Wd.fit(w0) == Some{w0} : Maybe<&2, Nt.Wd>}, Re.Sound(n, w0), hok)
  +elo = K.p2.fst({xl == Re.Lo(n, Cd.Wd.ref(w0)) : U32}, {xh == Re.Hi(n, Cd.Wd.ref(w0)) : U32}, r1)
  +ehi = K.p2.snd({xl == Re.Lo(n, Cd.Wd.ref(w0)) : U32}, {xh == Re.Hi(n, Cd.Wd.ref(w0)) : U32}, r1)
  +hle32 : Li.Le(1n+p, 32n) = Rf.op.fit.true(Nat.is_le(1n+p, 32n), Nt.Wd.word{1n+p, WCon{b, t}}, Nt.Wd.word{1n+p, WCon{b, t}}, hfit)
  +hle_p : Li.Le(p, 32n) = Li.le([p], [Li.F{Li.P{Li.C{1n}, Li.V{0n}}, Li.C{32n}}], Li.V{0n}, Li.C{32n}, (hle32, {==}))
  +exl : {xl == U32{Sd.Word.resize(1n+p, 32n, WCon{b, t})} : U32} =
    Equal.trans(U32, xl, Re.Number(n, Cd.Word32.k{U32{Sd.Word.resize(1n+p, 32n, WCon{b, t})}}), U32{Sd.Word.resize(1n+p, 32n, WCon{b, t})},
      elo, number.k(n, U32{Sd.Word.resize(1n+p, 32n, WCon{b, t})}))
  +exh : {xh == Wo.High(Wo.Kind.word(1n+p), 16) : U32} =
    Equal.trans(U32, xh, Re.Number(n, Cd.Word32.k{Wo.High(Wo.Kind.word(1n+p), 16)}), Wo.High(Wo.Kind.word(1n+p), 16),
      ehi, number.k(n, Wo.High(Wo.Kind.word(1n+p), 16)))
  +rl : U32 = U32{Sd.Word.resize(p, 32n, t)}
  +rh = Wo.High(Wo.Kind.word(p), 16)
  +rw : Re.Is(n, Nt.Wd.word{p, t}, rl, rh) =
    (((%Equal.sym(Bool, Nat.is_le(p, 32n), True{}, hle_p) : {Nt.Op.fit(_, Nt.Wd.word{p, t}) == Some{Nt.Wd.word{p, t}} : Maybe<&2, Nt.Wd>}; {==}), Unit{}),
     (Equal.sym(U32, Re.Number(n, Cd.Word32.k{rl}), rl, number.k(n, rl)),
      Equal.sym(U32, Re.Number(n, Cd.Word32.k{rh}), rh, number.k(n, rh))))
  +rmy : RefMatch(Cd.Const(4294967295, 4294967168), n, m, fp, 4294967295, 4294967168) =
    (Equal.sym(U32, Re.Number(n, Cd.Word32.k{4294967295}), 4294967295, number.k(n, 4294967295)),
     Equal.sym(U32, Re.Number(n, Cd.Word32.k{4294967168}), 4294967168, number.k(n, 4294967168)))
  R => k => k(rl)(rh)(rw)(R2 => k2 =>
    k2(xl)(xh)(4294967295)(4294967168)(compat.const.r(xr, Cd.Word32.k{4294967295}, Cd.Word32.k{4294967168}, n, m, fp, xl, xh, rmx))(rbx)(Unit{})(rmx)(rmy)(
      +ws => +m2 => +x1 => +x2 => +y1 => +y2 => _ => vx => +vy =>
        +eqx = isval.eq(xr, xl, xh, x1, x2, nax, vx)
        +ex1 = Equal.trans(U32, x1, xl, U32{Sd.Word.resize(1n+p, 32n, WCon{b, t})}, K.p2.fst({x1 == xl : U32}, {x2 == xh : U32}, eqx), exl)
        +ex2 = Equal.trans(U32, x2, xh, Wo.High(Wo.Kind.word(1n+p), 16), K.p2.snd({x1 == xl : U32}, {x2 == xh : U32}, eqx), exh)
        +ey1 = K.p2.fst({y1 == 4294967295 : U32}, {y2 == 4294967168 : U32}, vy)
        +ey2 = K.p2.snd({y1 == 4294967295 : U32}, {y2 == 4294967168 : U32}, vy)
        +erl : {O.Right(x1, 1n) == rl : U32} =
          (%Equal.sym(U32, x1, U32{Sd.Word.resize(1n+p, 32n, WCon{b, t})}, ex1) : {O.Right(_, 1n) == rl : U32}; Equal.cong(Word(32n), U32, w => U32{w}, Word.shr.pad(31n, Sd.Word.resize(p, 31n, t)), Sd.Word.resize(p, 32n, t), shr.pad.resize(p, 31n, t, hle32)))
        +erh : {U32.add(U32.and(x2, y1), y2) == rh : U32} =
          (%Equal.sym(U32, x2, Wo.High(Wo.Kind.word(1n+p), 16), ex2) : {U32.add(U32.and(_, y1), y2) == rh : U32};
           %Equal.sym(U32, y1, 4294967295, ey1) : {U32.add(U32.and(Wo.High(Wo.Kind.word(1n+p), 16), _), y2) == rh : U32};
           %Equal.sym(U32, y2, 4294967168, ey2) : {U32.add(U32.and(Wo.High(Wo.Kind.word(1n+p), 16), 4294967295), _) == rh : U32};
           %Equal.sym(U32, U32.and(Wo.High(Wo.Kind.word(1n+p), 16), 4294967295), Wo.High(Wo.Kind.word(1n+p), 16), {\{U32: +w2 => Equal.cong(Word(32n), U32, v => U32{v}, Word.and(32n, w2, Wd.ones(32n)), w2, Wd.and.ones(32n, w2)); \{}} : @x3: U32 -> {U32.and(x3, 4294967295) == x3 : U32}}(Wo.High(Wo.Kind.word(1n+p), 16))) : {U32.add(_, 4294967168) == rh : U32};
           (+kp = Wo.Kind.word(p); +ek : {Wo.Kind.word(1n+p) == U32.add(kp, 1) : U32} = (%Equal.sym(U32, U32.inc(U32.from_nat(p)), U32.add(U32.from_nat(p), 1), Equal.sym(U32, U32.add(U32.from_nat(p), 1), U32.inc(U32.from_nat(p)), U321.add.one(U32.from_nat(p)))) : {U32.add(18, _) == U32.add(U32.add(18, U32.from_nat(p)), 1) : U32}; Gr.eq([], [U32.from_nat(p)], Gr.G.a{Gr.G.k{18}, Gr.G.a{Gr.G.v{0n}, Gr.G.k{1}}}, Gr.G.a{Gr.G.a{Gr.G.k{18}, Gr.G.v{0n}}, Gr.G.k{1}}, {==})); %Equal.sym(U32, Wo.High(Wo.Kind.word(1n+p), 16), U32.add(U32.shln(Wo.Kind.word(1n+p), 7n), 16), high.add16(Wo.Kind.word(1n+p))) : {U32.add(_, 4294967168) == Wo.High(kp, 16) : U32}; %Equal.sym(U32, Wo.High(kp, 16), U32.add(U32.shln(kp, 7n), 16), high.add16(kp)) : {U32.add(U32.add(U32.shln(Wo.Kind.word(1n+p), 7n), 16), 4294967168) == _ : U32}; %Equal.sym(U32, Wo.Kind.word(1n+p), U32.add(kp, 1), ek) : {U32.add(U32.add(U32.shln(_, 7n), 16), 4294967168) == U32.add(U32.shln(kp, 7n), 16) : U32}; %Equal.sym(U32, U32.shln(U32.add(kp, 1), 7n), U32.add(U32.shln(kp, 7n), 128), u32.shln.add_dist(7n, kp, 1)) : {U32.add(U32.add(_, 16), 4294967168) == U32.add(U32.shln(kp, 7n), 16) : U32}; Gr.eq([], [U32.shln(kp, 7n)], Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.k{128}}, Gr.G.k{16}}, Gr.G.k{4294967168}}, Gr.G.a{Gr.G.v{0n}, Gr.G.k{16}}, {==})))
        %erl : GiveTurn(Ma.Op.half{}, x1, x2, y1, y2, _, rh, m2)
        %erh : GiveTurn(Ma.Op.half{}, x1, x2, y1, y2, O.Right(x1, 1n), _, m2)
        give.turn.plain(Ma.Op.half{}, x1, x2, y1, y2, O.Right(x1, 1n), U32.add(U32.and(x2, y1), y2), m2, ({==}, {==}), V.half(x1, x2, y1, y2, m2))))

def field.put.wcon(+k: Re.Bs(), i: Nat, +p: Nat, +b: Bool, +t: Word(p), +xr: Cd.Ref, +d: Nat, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +w: Nt.Wd, +xl: U32, +xh: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +mgs: List<&2, Maybe<&2, Nat>>, +mxs: Md.Bytes(), +mqs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs_d: Li.Le(List.length(&2, Nt.Wd, vs), d),
  +hd: Li.Le(1n+d, top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hbool: Ln.Bools(Nums.ls(n)),
  +nax: NotAny(xr), +rbx: RefBound(xr, top),
  +rmx: RefMatch(xr, n, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank), xl, xh),
  +rx: Re.Is(n, Nt.Wd.word{1n+p, WCon{b, t}}, xl, xh),
  +ek: {Pg.Program.name.wcon() == k : Re.Bs()},
  hf: {Nt.Wd.part(Nt.Wd.word{1n+p, WCon{b, t}}, i) == Some{w} : Maybe<&2, Nt.Wd>},
  hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  hb: Bl.Block(Out.xs(Cd.Field.put(Nt.Special.of(k), i, xr, d, r)), n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, mgs, mxs, mqs)) ->
  PutRes(n, top, two, s, vs, cs, bank, w, d, top, r, Cd.Field.put(Nt.Special.of(k), i, xr, d, r), 6n, c, m, pc, acc, mgs, mxs, mqs, most):
  match i hf hb:
    case 0n hf0 hb0:
      (hok, r1) = rx
      (hfit, _) = hok
      (_, +ehi) = r1
      +ew = K.some.inj(Nt.Wd, Nt.Wd.ctor{Nt.Name.bool(b)}, w, hf0)
      +fp = Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)
      +hle32 = Rf.op.fit.true(Nat.is_le(1n+p, 32n), Nt.Wd.word{1n+p, WCon{b, t}}, Nt.Wd.word{1n+p, WCon{b, t}}, hfit)
      +exh : {xh == Wo.High(Wo.Kind.word(1n+p), 16) : U32} =
        Equal.trans(U32, xh, Re.Number(n, Cd.Word32.k{Wo.High(Wo.Kind.word(1n+p), 16)}), Wo.High(Wo.Kind.word(1n+p), 16), ehi, number.k(n, Wo.High(Wo.Kind.word(1n+p), 16)))
      +htest : K.Yes(BaseTest.eval(BaseTest.kind{}, xl, xh, 0, 64)) =
        (%Equal.sym(U32, xh, Wo.High(Wo.Kind.word(1n+p), 16), exh) : K.Yes(BaseTest.eval(BaseTest.kind{}, xl, _, 0, 64));
         word.kind.lt64(p, hle32))
      +hb1 : Bl.Block(Out.xs(Cd.Field.put(Nt.Special.wcon{}, 0n, xr, d, r)), n, m, pc, kc) =
        (%Equal.sym(Re.Bs(), Pg.Program.name.wcon(), k, ek) : Bl.Block(Out.xs(Cd.Field.put(Nt.Special.of(_), 0n, xr, d, r)), n, m, pc, kc); hb0)
      %ek : PutRes(n, top, two, s, vs, cs, bank, w, d, top, r, Cd.Field.put(Nt.Special.of(_), 0n, xr, d, r), 6n, c, m, pc, acc, mgs, mxs, mqs, most)
      %ew : PutRes(n, top, two, s, vs, cs, bank, _, d, top, r, Cd.Field.put(Nt.Special.wcon{}, 0n, xr, d, r), 6n, c, m, pc, acc, mgs, mxs, mqs, most)
      field.put.packed(Nt.Special.wcon{}, 0n, xr, d, r, n, top, two, s, vs, cs, bank, Nt.Wd.ctor{Nt.Name.bool(b)}, xl, xh, c, m, pc, kc, acc, mgs, mxs, mqs, most,
        hgs, hvs_d, hd, hsp, nax, rbx, rmx, htest, {==},
        +m1 => +rmx1 => {\{Tuple: _ => \{Tuple: +elo => _ => (+exl : {xl == U32{WCon{b, Sd.Word.resize(p, 31n, t)}} : U32} = Equal.trans(U32, xl, Re.Number(n, Cd.Word32.k{U32{WCon{b, Sd.Word.resize(p, 31n, t)}}}), U32{WCon{b, Sd.Word.resize(p, 31n, t)}}, elo, number.k(n, U32{WCon{b, Sd.Word.resize(p, 31n, t)}})); +rh = Me.Pick(Bool.to_u32(b), Wo.Word.true(), Wo.Word.false()); R => k3 => k3(0)(rh)({\{False: \{Re.Nums: _ => +ls => \{Tuple: +hf2 => _ => (({==}, (64, (hf2, ({==}, {==})))), ({==}, (%Equal.sym(Maybe<&2, U32>, Nm.Trie.get(U32, Nt.Name.bool(False{}), ls), Some{64}, hf2) : {Wo.Word.false() == Wo.High(Maybe.default(&2, U32, _, 0), 16) : U32}; {==}))); \{}}; \{}}; \{True: \{Re.Nums: _ => +ls => \{Tuple: _ => +ht => (({==}, (65, (ht, ({==}, {==})))), ({==}, (%Equal.sym(Maybe<&2, U32>, Nm.Trie.get(U32, Nt.Name.bool(True{}), ls), Some{65}, ht) : {Wo.Word.true() == Wo.High(Maybe.default(&2, U32, _, 0), 16) : U32}; {==}))); \{}}; \{}}; \{}}} : @b2: Bool -> @n2: Re.Nums -> @hb2: Ln.Bools(Nums.ls(n2)) -> Re.Is(n2, Nt.Wd.ctor{Nt.Name.bool(b2)}, 0, Me.Pick(Bool.to_u32(b2), Wo.Word.true(), Wo.Word.false()))}(b, n, hbool))(R2 => k2 => k2(xl)(xh)(0)(0)(compat.any.r(xr, n, m1, fp, xl, xh, rmx1))(rbx)(Unit{})(rmx1)(Unit{})( +ws => +m2 => +x1 => +x2 => +y1 => +y2 => _ => vx => _ => (+eqx = isval.eq(xr, xl, xh, x1, x2, nax, vx); +ex1 = Equal.trans(U32, x1, xl, U32{WCon{b, Sd.Word.resize(p, 31n, t)}}, K.p2.fst({x1 == xl : U32}, {x2 == xh : U32}, eqx), exl); +eand : {U32.and(x1, 1) == Bool.to_u32(b) : U32} = (%Equal.sym(U32, x1, U32{WCon{b, Sd.Word.resize(p, 31n, t)}}, ex1) : {U32.and(_, 1) == Bool.to_u32(b) : U32}; U321.and.one(U32{WCon{b, Sd.Word.resize(p, 31n, t)}})); %eand : GiveTurn(Ma.Op.bool{}, x1, x2, y1, y2, 0, Me.Pick(_, Wo.Word.true(), Wo.Word.false()), m2); give.turn.plain(Ma.Op.bool{}, x1, x2, y1, y2, 0, Me.Pick(U32.and(x1, 1), Wo.Word.true(), Wo.Word.false()), m2, ({==}, {==}), Rs.bool(x1, x2, y1, y2, m2)))))); \{}}; \{}} : @rx2: Re.Is(n, Nt.Wd.word{1n+p, WCon{b, t}}, xl, xh) -> CalcReady(Cd.Special.field(Nt.Special.wcon{}, 0n, xr), n, m1, fp, top, Nt.Wd.ctor{Nt.Name.bool(b)})}(rx), hi, hb1, at)
    case 1n hf0 hb0:
      (hok, r1) = rx
      (hfit, _) = hok
      (_, ehi) = r1
      +ew = K.some.inj(Nt.Wd, Nt.Wd.word{p, t}, w, hf0)
      +fp = Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)
      +hle32 = Rf.op.fit.true(Nat.is_le(1n+p, 32n), Nt.Wd.word{1n+p, WCon{b, t}}, Nt.Wd.word{1n+p, WCon{b, t}}, hfit)
      +exh : {xh == Wo.High(Wo.Kind.word(1n+p), 16) : U32} =
        Equal.trans(U32, xh, Re.Number(n, Cd.Word32.k{Wo.High(Wo.Kind.word(1n+p), 16)}), Wo.High(Wo.Kind.word(1n+p), 16), ehi, number.k(n, Wo.High(Wo.Kind.word(1n+p), 16)))
      +htest : K.Yes(BaseTest.eval(BaseTest.kind{}, xl, xh, 0, 64)) =
        (%Equal.sym(U32, xh, Wo.High(Wo.Kind.word(1n+p), 16), exh) : K.Yes(BaseTest.eval(BaseTest.kind{}, xl, _, 0, 64));
         word.kind.lt64(p, hle32))
      +hb1 : Bl.Block(Out.xs(Cd.Field.put(Nt.Special.wcon{}, 1n, xr, d, r)), n, m, pc, kc) =
        (%Equal.sym(Re.Bs(), Pg.Program.name.wcon(), k, ek) : Bl.Block(Out.xs(Cd.Field.put(Nt.Special.of(_), 1n, xr, d, r)), n, m, pc, kc); hb0)
      %ek : PutRes(n, top, two, s, vs, cs, bank, w, d, top, r, Cd.Field.put(Nt.Special.of(_), 1n, xr, d, r), 6n, c, m, pc, acc, mgs, mxs, mqs, most)
      %ew : PutRes(n, top, two, s, vs, cs, bank, _, d, top, r, Cd.Field.put(Nt.Special.wcon{}, 1n, xr, d, r), 6n, c, m, pc, acc, mgs, mxs, mqs, most)
      field.put.packed(Nt.Special.wcon{}, 1n, xr, d, r, n, top, two, s, vs, cs, bank, Nt.Wd.word{p, t}, xl, xh, c, m, pc, kc, acc, mgs, mxs, mqs, most,
        hgs, hvs_d, hd, hsp, nax, rbx, rmx, htest, {==},
        +m1 => rmx1 => special.field.wcon1(p, b, t, xr, n, m1, fp, top, xl, xh, nax, rbx, rmx1, rx), hi, hb1, at)
    case 2n++j hf0 _:
      K.none.some(Nt.Wd, PutRes(n, top, two, s, vs, cs, bank, w, d, top, r, Cd.Field.put(Nt.Special.of(k), 2n+j, xr, d, r), 6n, c, m, pc, acc, mgs, mxs, mqs, most), w, hf0)

def field.put.u32(+k: Re.Bs(), i: Nat, +w0: Word(32n), +xr: Cd.Ref, +d: Nat, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +w: Nt.Wd, +xl: U32, +xh: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +mgs: List<&2, Maybe<&2, Nat>>, +mxs: Md.Bytes(), +mqs: Md.Bytes(), +most: U32,
  +hgs: St.le.regs(s),
  +hvs_d: Li.Le(List.length(&2, Nt.Wd, vs), d),
  +hd: Li.Le(1n+d, top),
  +hsp: Fr.le.of2(cs),
  +nax: NotAny(xr), +rbx: RefBound(xr, top),
  +rmx: RefMatch(xr, n, m, Fr.fp.of2(cs, top, bank), xl, xh),
  +rx: Re.Is(n, Nt.Wd.u32{w0}, xl, xh),
  +ek: {Nt.Name.u32() == k : Re.Bs()},
  hf: {Nt.Wd.part(Nt.Wd.u32{w0}, i) == Some{w} : Maybe<&2, Nt.Wd>},
  hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  hb: Bl.Block(Out.xs(Cd.Field.put(Nt.Special.of(k), i, xr, d, r)), n, m, pc, kc),
  at: Fr.at.Fp(c, m, pc, cs, top, bank, two, acc, mgs, mxs, mqs)) ->
  PutRes(n, top, two, s, vs, cs, bank, w, d, top, r, Cd.Field.put(Nt.Special.of(k), i, xr, d, r), 6n, c, m, pc, acc, mgs, mxs, mqs, most):
  match i hf hb:
    case 0n hf0 hb0:
      (_, r1) = rx
      (_, ehi) = r1
      -t3 = Cd.Field.put(Nt.Special.u32{}, 0n, xr, d, r)
      +t2 = Wo.High(Wo.Kind.u32(), 16)
      +t1 = Sd.Word.resize(32n, 32n, w0)
      +ew = K.some.inj(Nt.Wd, Nt.Wd.word{32n, w0}, w, hf0)
      +fp = Fr.fp.of2(cs, top, bank)
      +exh : {xh == t2 : U32} =
        %number.k(n, t2) : {xh == _ : U32}
        ehi
      +htest : K.Yes(BaseTest.eval(BaseTest.kind{}, xl, xh, 0, 64)) =
        (%Equal.sym(U32, xh, t2, exh) : K.Yes(BaseTest.eval(BaseTest.kind{}, xl, _, 0, 64)); {==})
      +hb1 : Bl.Block(Out.xs(t3), n, m, pc, kc) =
        (%Equal.sym(Re.Bs(), Nt.Name.u32(), k, ek) : Bl.Block(Out.xs(Cd.Field.put(Nt.Special.of(_), 0n, xr, d, r)), n, m, pc, kc); hb0)
      %ek : PutRes(n, top, two, s, vs, cs, bank, w, d, top, r, Cd.Field.put(Nt.Special.of(_), 0n, xr, d, r), 6n, c, m, pc, acc, mgs, mxs, mqs, most)
      %ew : PutRes(n, top, two, s, vs, cs, bank, _, d, top, r, t3, 6n, c, m, pc, acc, mgs, mxs, mqs, most)
      field.put.packed(Nt.Special.u32{}, 0n, xr, d, r, n, top, two, s, vs, cs, bank, Nt.Wd.word{32n, w0}, xl, xh, c, m, pc, kc, acc, mgs, mxs, mqs, most,
        hgs, hvs_d, hd, hsp, nax, rbx, rmx, htest, {==},
        +m1 => +rmx1 => {\{Tuple: _ => \{Tuple: elo => _ => (+exl : {xl == U32{w0} : U32} = Equal.trans(U32, xl, Re.Number(n, Cd.Word32.k{U32{w0}}), U32{w0}, elo, number.k(n, U32{w0})); +rh = Wo.High(Wo.Kind.word(32n), 16); +rw : Re.Is(n, Nt.Wd.word{32n, w0}, U32{w0}, rh) = (({==}, Unit{}), (Equal.trans(U32, U32{w0}, U32{t1}, Re.Number(n, Cd.Word32.k{U32{t1}}), Equal.sym(U32, U32{t1}, U32{w0}, (%Zsized.same(32n, w0) : {U32{t1} == U32{_} : U32}; {==})), Equal.sym(U32, Re.Number(n, Cd.Word32.k{U32{t1}}), U32{t1}, number.k(n, U32{t1}))), Equal.sym(U32, Re.Number(n, Cd.Word32.k{rh}), rh, number.k(n, rh)))); +rmy : RefMatch(Cd.Const(0, rh), n, m1, fp, 0, rh) = (Equal.sym(U32, Re.Number(n, Cd.Word32.k{0}), 0, number.k(n, 0)), Equal.sym(U32, Re.Number(n, Cd.Word32.k{rh}), rh, number.k(n, rh))); R => k3 => k3(U32{w0})(rh)(rw)(R2 => k2 => k2(xl)(xh)(0)(rh)(compat.const.r(xr, Cd.Word32.k{0}, Cd.Word32.k{rh}, n, m1, fp, xl, xh, rmx1))(rbx)(Unit{})(rmx1)(rmy)( ws => +m2 => +x1 => +x2 => +y1 => +y2 => _ => vx => +vy => (+eqx = isval.eq(xr, xl, xh, x1, x2, nax, vx); +ex1 = Equal.trans(U32, x1, xl, U32{w0}, K.p2.fst({x1 == xl : U32}, {x2 == xh : U32}, eqx), exl); +ey1 = K.p2.fst({y1 == 0 : U32}, {y2 == rh : U32}, vy); +ey2 = K.p2.snd({y1 == 0 : U32}, {y2 == rh : U32}, vy); +erh : {U32.add(U32.and(x2, y1), y2) == rh : U32} = (%Equal.sym(U32, y1, 0, ey1) : {U32.add(U32.and(x2, _), y2) == rh : U32}; %Equal.sym(U32, y2, rh, ey2) : {U32.add(U32.and(x2, 0), _) == rh : U32}; %Equal.sym(U32, U32.and(x2, 0), 0, {\{U32: +w2 => (%Wd.and.zero(32n, w2) : {U32{Word.and(32n, w2, Word.zero(32n))} == U32{_} : U32}; {==}); \{}} : @x3: U32 -> {U32.and(x3, 0) == 0 : U32}}(x2)) : {U32.add(_, rh) == rh : U32}; Gr.eq([], [rh], Gr.G.a{Gr.G.k{0}, Gr.G.v{0n}}, Gr.G.v{0n}, {==})); %ex1 : GiveTurn(Ma.Op.tag{}, x1, x2, y1, y2, _, rh, m2); %erh : GiveTurn(Ma.Op.tag{}, x1, x2, y1, y2, x1, _, m2); give.turn.plain(Ma.Op.tag{}, x1, x2, y1, y2, x1, U32.add(U32.and(x2, y1), y2), m2, ({==}, {==}), V.tag(x1, x2, y1, y2, m2)))))); \{}}; \{}} : @rx2: Re.Is(n, Nt.Wd.u32{w0}, xl, xh) -> CalcReady(Cd.Special.field(Nt.Special.u32{}, 0n, xr), n, m1, fp, top, Nt.Wd.word{32n, w0})}(rx), hi, hb1, at)
    case 1n++j hf0 _:
      K.none.some(Nt.Wd, PutRes(n, top, two, s, vs, cs, bank, w, d, top, r, Cd.Field.put(Nt.Special.of(k), 1n+j, xr, d, r), 6n, c, m, pc, acc, mgs, mxs, mqs, most), w, hf0)

# LAW (Goal #3b): Execute Cd.Field.put(Nt.Special.of(k), i, xr, d, r) for both heap cells and packed constructors
def field.put(+k: Re.Bs(), +i: Nat, +xr: Cd.Ref, +d: Nat, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32,
  +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +oks: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +xw: Nt.Wd, +w: Nt.Wd, +xl: U32, +xh: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +mgs: List<&2, Maybe<&2, Nat>>, +mxs: Md.Bytes(), +mqs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, gs), 8n),
  +hvs_d: Li.Le(List.length(&2, Nt.Wd, vs), d),
  +hd: Li.Le(1n+d, top),
  +hsp: Fr.le.of2(cs),
  +hbool: Ln.Bools(Nums.ls(n)),
  +nax: NotAny(xr), +rbx: RefBound(xr, top),
  rmx: RefMatch(xr, n, m, Fr.fp.of2(cs, top, bank), xl, xh),
  rx: Re.Is(n, xw, xl, xh),
  +hf: {Nt.Exp.field.run(ws, pg, k, Some{xw}, i) == Some{w} : Maybe<&2, Nt.Wd>},
  hi: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, m),
  hb: Bl.Block(Out.xs(Cd.Field.put(Nt.Special.of(k), i, xr, d, r)), n, m, pc, kc),
  at: Fr.at.Fp(c, m, pc, cs, top, bank, two, acc, mgs, mxs, mqs)) ->
  PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Field.put(Nt.Special.of(k), i, xr, d, r), 6n, c, m, pc, acc, mgs, mxs, mqs, most):
  +t2: Nt.State = Nt.State{ws, gs, pg, cap, oks}
  -t1 = PutRes(n, top, two, t2, vs, cs, bank, w, d, top, r, Cd.Field.put(Nt.Special.of(k), i, xr, d, r), 6n, c, m, pc, acc, mgs, mxs, mqs, most)
  +ok = Nt.Label.is(Nt.Wd.label(xw), k) && Nat.is_lt(i, Nt.Wd.count(xw))
  +hok = {\{True: _ => {==}; \{False: h0 => K.none.some(Nt.Wd, K.Yes(False{}), w, h0); \{}}} : @ok2: Bool -> @h2: {Nt.Exp.field.if(ok2, ws, pg, xw, i) == Some{w} : Maybe<&2, Nt.Wd>} -> K.Yes(ok2)}(ok, hf)
  +hlab = K.and.l(Nt.Label.is(Nt.Wd.label(xw), k), Nat.is_lt(i, Nt.Wd.count(xw)), hok)
  +hf_t : {Nt.Exp.field.if(True{}, ws, pg, xw, i) == Some{w} : Maybe<&2, Nt.Wd>} =
    (%hok : {Nt.Exp.field.if(_, ws, pg, xw, i) == Some{w} : Maybe<&2, Nt.Wd>}; hf)
  {\{Nt.Wd.ptr: \{Nt.Cell.ctor: +k0 => +cm => +dd => +a => +u => rx0 => _ => hf0 => {\{Nt.Special.none: hb0 => put.weaken(n, top, two, t2, vs, cs, bank, w, d, top, r, Cd.Load.put(xr, i, d, r), 2n, 6n, c, m, pc, acc, mgs, mxs, mqs, most, {==}, load.put(xr, i, d, r, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, Te4.ptr.ctor(k0, cm, dd, a, u), w, xl, xh, c, m, pc, kc, acc, mgs, mxs, mqs, most, hgs, hvs_d, hd, hsp, nax, rbx, rmx, rx0, hf0, hi, hb0, at)); \{Nt.Special.zero: hb0 => field.put.ptr.sp(Nt.Special.zero{}, i, xr, d, r, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, k0, cm, dd, a, u, w, xl, xh, c, m, pc, kc, acc, mgs, mxs, mqs, most, hgs, hvs_d, hd, hsp, nax, rbx, rmx, rx0, hf0, {==}, hi, hb0, at); \{Nt.Special.succ: hb0 => field.put.ptr.sp(Nt.Special.succ{}, i, xr, d, r, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, k0, cm, dd, a, u, w, xl, xh, c, m, pc, kc, acc, mgs, mxs, mqs, most, hgs, hvs_d, hd, hsp, nax, rbx, rmx, rx0, hf0, {==}, hi, hb0, at); \{Nt.Special.wnil: hb0 => field.put.ptr.sp(Nt.Special.wnil{}, i, xr, d, r, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, k0, cm, dd, a, u, w, xl, xh, c, m, pc, kc, acc, mgs, mxs, mqs, most, hgs, hvs_d, hd, hsp, nax, rbx, rmx, rx0, hf0, {==}, hi, hb0, at); \{Nt.Special.wcon: hb0 => field.put.ptr.sp(Nt.Special.wcon{}, i, xr, d, r, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, k0, cm, dd, a, u, w, xl, xh, c, m, pc, kc, acc, mgs, mxs, mqs, most, hgs, hvs_d, hd, hsp, nax, rbx, rmx, rx0, hf0, {==}, hi, hb0, at); \{Nt.Special.u32: hb0 => field.put.ptr.sp(Nt.Special.u32{}, i, xr, d, r, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, k0, cm, dd, a, u, w, xl, xh, c, m, pc, kc, acc, mgs, mxs, mqs, most, hgs, hvs_d, hd, hsp, nax, rbx, rmx, rx0, hf0, {==}, hi, hb0, at); \{}}}}}}} : @sp02: Nt.Special -> @hb2: Bl.Block(Out.xs(Cd.Field.put(sp02, i, xr, d, r)), n, m, pc, kc) -> PutRes(n, top, two, t2, vs, cs, bank, w, d, top, r, Cd.Field.put(sp02, i, xr, d, r), 6n, c, m, pc, acc, mgs, mxs, mqs, most)}(Nt.Special.of(k), hb); \{Nt.Cell.pair: _ => _ => _ => _ => _ => hlab0 => _ => K.ff(t1, hlab0); \{Nt.Cell.con: _ => _ => _ => _ => hlab0 => _ => K.ff(t1, hlab0); \{Nt.Cell.fun: _ => _ => _ => _ => hlab0 => _ => K.ff(t1, hlab0); \{Nt.Cell.exp: _ => _ => _ => _ => hlab0 => _ => K.ff(t1, hlab0); \{Nt.Cell.frame: _ => _ => _ => _ => hlab0 => _ => K.ff(t1, hlab0); \{}}}}}}}; \{Nt.Wd.nat: \{Zero: _ => _ => hf0 => some.PutRes(n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, w, d, r, k, i, xr, c, m, pc, acc, mgs, mxs, mqs, most, hf0); \{Succ: p => rx0 => hlab0 => hf0 => field.put.nat(k, i, p, xr, d, r, n, top, two, t2, vs, cs, bank, w, xl, xh, c, m, pc, kc, acc, mgs, mxs, mqs, most, hgs, hvs_d, hd, hsp, nax, rbx, rmx, rx0, label.is.eq(Nt.Name.succ(), k, hlab0), hf0, hi, hb, at); \{}}}; \{Nt.Wd.word: \{Zero: _ => _ => _ => hf0 => some.PutRes(n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, w, d, r, k, i, xr, c, m, pc, acc, mgs, mxs, mqs, most, hf0); \{Succ: p => \{WCon: b => t => rx0 => hlab0 => hf0 => field.put.wcon(k, i, p, b, t, xr, d, r, n, top, two, t2, vs, cs, bank, w, xl, xh, c, m, pc, kc, acc, mgs, mxs, mqs, most, hgs, hvs_d, hd, hsp, hbool, nax, rbx, rmx, rx0, label.is.eq(Pg.Program.name.wcon(), k, hlab0), hf0, hi, hb, at); \{}}; \{}}}; \{Nt.Wd.u32: w0 => rx0 => hlab0 => hf0 => field.put.u32(k, i, w0, xr, d, r, n, top, two, t2, vs, cs, bank, w, xl, xh, c, m, pc, kc, acc, mgs, mxs, mqs, most, hgs, hvs_d, hd, hsp, nax, rbx, rmx, rx0, label.is.eq(Nt.Name.u32(), k, hlab0), hf0, hi, hb, at); \{Nt.Wd.ctor: _ => _ => _ => hf0 => some.PutRes(n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, w, d, r, k, i, xr, c, m, pc, acc, mgs, mxs, mqs, most, hf0); \{Nt.Wd.odd: _ => _ => _ => hf0 => some.PutRes(n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, w, d, r, k, i, xr, c, m, pc, acc, mgs, mxs, mqs, most, hf0); \{Nt.Wd.lab: _ => _ => _ => hf0 => some.PutRes(n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, w, d, r, k, i, xr, c, m, pc, acc, mgs, mxs, mqs, most, hf0); \{Nt.Wd.rfl: _ => _ => hf0 => some.PutRes(n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, w, d, r, k, i, xr, c, m, pc, acc, mgs, mxs, mqs, most, hf0); \{Nt.Wd.opq: _ => _ => hf0 => some.PutRes(n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, w, d, r, k, i, xr, c, m, pc, acc, mgs, mxs, mqs, most, hf0); \{Nt.Wd.nil: _ => _ => hf0 => some.PutRes(n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, w, d, r, k, i, xr, c, m, pc, acc, mgs, mxs, mqs, most, hf0); \{Nt.Wd.fun: _ => _ => _ => hf0 => some.PutRes(n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, w, d, r, k, i, xr, c, m, pc, acc, mgs, mxs, mqs, most, hf0); \{Nt.Wd.exp: _ => _ => _ => hf0 => some.PutRes(n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, w, d, r, k, i, xr, c, m, pc, acc, mgs, mxs, mqs, most, hf0); \{Nt.Wd.none: _ => _ => hf0 => some.PutRes(n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, w, d, r, k, i, xr, c, m, pc, acc, mgs, mxs, mqs, most, hf0); \{Nt.Wd.hdr: _ => _ => _ => _ => hf0 => some.PutRes(n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, w, d, r, k, i, xr, c, m, pc, acc, mgs, mxs, mqs, most, hf0); \{Nt.Wd.fwd: _ => _ => _ => hf0 => some.PutRes(n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, w, d, r, k, i, xr, c, m, pc, acc, mgs, mxs, mqs, most, hf0); \{Nt.Wd.adr: _ => _ => _ => hf0 => some.PutRes(n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, w, d, r, k, i, xr, c, m, pc, acc, mgs, mxs, mqs, most, hf0); \{Nt.Wd.num: _ => _ => _ => hf0 => some.PutRes(n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, w, d, r, k, i, xr, c, m, pc, acc, mgs, mxs, mqs, most, hf0); \{Nt.Wd.arr: _ => _ => _ => _ => _ => _ => hf0 => some.PutRes(n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, w, d, r, k, i, xr, c, m, pc, acc, mgs, mxs, mqs, most, hf0); \{Nt.Wd.flat: _ => _ => _ => _ => hf0 => some.PutRes(n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, w, d, r, k, i, xr, c, m, pc, acc, mgs, mxs, mqs, most, hf0); \{Nt.Wd.slot: _ => _ => _ => _ => hf0 => some.PutRes(n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, w, d, r, k, i, xr, c, m, pc, acc, mgs, mxs, mqs, most, hf0); \{Nt.Wd.raw: _ => _ => _ => hf0 => some.PutRes(n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, w, d, r, k, i, xr, c, m, pc, acc, mgs, mxs, mqs, most, hf0); \{}}}}}}}}}}}}}}}}}}}}}} : @xw2: Nt.Wd -> @rx2: Re.Is(n, xw2, xl, xh) -> @hlab2: K.Yes(Nt.Label.is(Nt.Wd.label(xw2), k)) -> @hf2: {Nt.Exp.field.if(True{}, ws, pg, xw2, i) == Some{w} : Maybe<&2, Nt.Wd>} -> t1}(xw, rx, hlab, hf_t)

# Exp.byte (Ma.Op.byte)
# ---------------------

def Place.a(p: Nt.Place) -> Nat:
  match p:
    case Nt.Place{a, _}:
      a

def Place.rem(p: Nt.Place) -> Nat:
  match p:
    case Nt.Place{_, rem}:
      rem

def place.of.spec(off: Nat, +b: Nat) ->
  K.P2(K.Yes(Nat.is_lt(Place.rem(Nt.Place.of(off, b)), 8n)),
       {Nat.add(Q.times2(3n, b), off) == Nat.add(Q.times2(3n, Place.a(Nt.Place.of(off, b))), Place.rem(Nt.Place.of(off, b))) : Nat}):
  match off:
    case 0n: ({==}, {==})
    case 1n: ({==}, {==})
    case 2n: ({==}, {==})
    case 3n: ({==}, {==})
    case 4n: ({==}, {==})
    case 5n: ({==}, {==})
    case 6n: ({==}, {==})
    case 7n: ({==}, {==})
    case 8n++p:
      +ih = place.of.spec(p, 1n+b)
      +p0 = Nt.Place.of(p, 1n+b)
      -t1 = Nat.add(Q.times2(3n, Place.a(p0)), Place.rem(p0))
      (K.p2.fst(K.Yes(Nat.is_lt(Place.rem(p0), 8n)), {Nat.add(Q.times2(3n, 1n+b), p) == t1 : Nat}, ih),
       (%K.p2.snd(K.Yes(Nat.is_lt(Place.rem(p0), 8n)), {Nat.add(Q.times2(3n, 1n+b), p) == t1 : Nat}, ih) : {Nat.add(Q.times2(3n, b), 8n+p) == _ : Nat}; K.add.swap(8n, Q.times2(3n, b), p)))

def shr2.cat(x: U32) -> {O.Right(x, 2n) == U32{Wd.cat(30n, 2n, Sd.Word.high(2n, 30n, Zf32.Float32.bits(x)), Word.zero(2n))} : U32}:
  match x:
    case U32{WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def and31.cat(+lo5: Word(5n), +hi27: Word(27n)) ->
  {U32.and(U32{Wd.cat(5n, 27n, lo5, hi27)}, 31) == U32{Wd.cat(5n, 27n, lo5, Word.zero(27n))} : U32}:
  -t2 = Word.zero(27n)
  -t3 = Word.and(27n, hi27, t2)
  -t1 = Word.and(32n, Wd.cat(5n, 27n, lo5, hi27), Wd.cat(5n, 27n, Wd.ones(5n), t2))
  %Equal.trans(Word(32n),
      t1,
      Wd.cat(5n, 27n, Word.and(5n, lo5, Wd.ones(5n)), t3),
      Wd.cat(5n, 27n, lo5, t2),
      Wd.and.cat(5n, 27n, lo5, Wd.ones(5n), hi27, t2),
      (%Equal.sym(Word(5n), Word.and(5n, lo5, Wd.ones(5n)), lo5, Wd.and.ones(5n, lo5)) :
         {Wd.cat(5n, 27n, _, t3) == Wd.cat(5n, 27n, lo5, t2) : Word(32n)};
       (%Wd.and.zero(27n, hi27) : {Wd.cat(5n, 27n, lo5, t3) == Wd.cat(5n, 27n, lo5, _) : Word(32n)}; {==}))) : {U32{t1} == U32{_} : U32}
  {==}

def and255.cat(+lo8: Word(8n), +hi24: Word(24n)) ->
  {U32.and(U32{Wd.cat(8n, 24n, lo8, hi24)}, 255) == U32{Wd.cat.of5(lo8)} : U32}:
  -t2 = Word.and(24n, hi24, Word.zero(24n))
  -t1 = Word.and(32n, Wd.cat(8n, 24n, lo8, hi24), Wd.cat(8n, 24n, Wd.ones(8n), Word.zero(24n)))
  %Equal.trans(Word(32n),
      t1,
      Wd.cat(8n, 24n, Word.and(8n, lo8, Wd.ones(8n)), t2),
      Wd.cat.of5(lo8),
      Wd.and.cat(8n, 24n, lo8, Wd.ones(8n), hi24, Word.zero(24n)),
      (%Equal.sym(Word(8n), Word.and(8n, lo8, Wd.ones(8n)), lo8, Wd.and.ones(8n, lo8)) :
         {Wd.cat(8n, 24n, _, t2) == Wd.cat.of5(lo8) : Word(32n)};
       (%Wd.and.zero(24n, hi24) : {Wd.cat(8n, 24n, lo8, t2) == Wd.cat(8n, 24n, lo8, _) : Word(32n)}; {==}))) : {U32{t1} == U32{_} : U32}
  {==}

def resize8.cat(b: Word(8n)) -> {Sd.Word.resize(8n, 32n, b) == Wd.cat.of5(b) : Word(32n)}:
  match b:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}:
      {==}

def shr0.cat(x: U32) -> {O.Right(x, 0n) == U32{Wd.cat(8n, 24n, Sd.Word.low(8n, 8n, Sd.Word.low(16n, 16n, Zf32.Float32.bits(x))), Sd.Word.high(8n, 24n, Zf32.Float32.bits(x)))} : U32}:
  match x:
    case U32{WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def shr8.cat(x: U32) -> {O.Right(x, 8n) == U32{Wd.cat(8n, 24n, Sd.Word.high(8n, 8n, Sd.Word.low(16n, 16n, Zf32.Float32.bits(x))), Wd.cat(16n, 8n, high.bits(x), Word.zero(8n)))} : U32}:
  match x:
    case U32{WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def shr16.cat(x: U32) -> {O.Right(x, 16n) == U32{Wd.cat(8n, 24n, Sd.Word.low(8n, 8n, high.bits(x)), Wd.cat(8n, 16n, Sd.Word.high(8n, 8n, high.bits(x)), Word.zero(16n)))} : U32}:
  match x:
    case U32{WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def shr24.cat(x: U32) -> {O.Right(x, 24n) == U32{Wd.cat(8n, 24n, Sd.Word.high(8n, 8n, high.bits(x)), Word.zero(24n))} : U32}:
  match x:
    case U32{WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def extract.byte0(+x: U32) -> {U32.and(O.Right(x, 0n), 255) == U32{Sd.Word.resize(8n, 32n, Sd.Word.low(8n, 8n, Sd.Word.low(16n, 16n, Zf32.Float32.bits(x))))} : U32}:
  -t1 = U32.and(O.Right(x, 0n), 255)
  +b = Sd.Word.low(8n, 8n, Sd.Word.low(16n, 16n, Zf32.Float32.bits(x)))
  +hi = Sd.Word.high(8n, 24n, Zf32.Float32.bits(x))
  %Equal.sym(Word(32n), Sd.Word.resize(8n, 32n, b), Wd.cat.of5(b), resize8.cat(b)) : {t1 == U32{_} : U32}
  %and255.cat(b, hi) : {t1 == _ : U32}
  %shr0.cat(x) : {t1 == U32.and(_, 255) : U32}
  {==}

def extract.byte1(+x: U32) -> {U32.and(O.Right(x, 8n), 255) == U32{Sd.Word.resize(8n, 32n, Sd.Word.high(8n, 8n, Sd.Word.low(16n, 16n, Zf32.Float32.bits(x))))} : U32}:
  -t1 = U32.and(O.Right(x, 8n), 255)
  +b = Sd.Word.high(8n, 8n, Sd.Word.low(16n, 16n, Zf32.Float32.bits(x)))
  +hi = Wd.cat(16n, 8n, high.bits(x), Word.zero(8n))
  %Equal.sym(Word(32n), Sd.Word.resize(8n, 32n, b), Wd.cat.of5(b), resize8.cat(b)) : {t1 == U32{_} : U32}
  %and255.cat(b, hi) : {t1 == _ : U32}
  %shr8.cat(x) : {t1 == U32.and(_, 255) : U32}
  {==}

def extract.byte2(+x: U32) -> {U32.and(O.Right(x, 16n), 255) == U32{Sd.Word.resize(8n, 32n, Sd.Word.low(8n, 8n, high.bits(x)))} : U32}:
  -t1 = U32.and(O.Right(x, 16n), 255)
  +b = Sd.Word.low(8n, 8n, high.bits(x))
  +hi = Wd.cat(8n, 16n, Sd.Word.high(8n, 8n, high.bits(x)), Word.zero(16n))
  %Equal.sym(Word(32n), Sd.Word.resize(8n, 32n, b), Wd.cat.of5(b), resize8.cat(b)) : {t1 == U32{_} : U32}
  %and255.cat(b, hi) : {t1 == _ : U32}
  %shr16.cat(x) : {t1 == U32.and(_, 255) : U32}
  {==}

def extract.byte3(+x: U32) -> {U32.and(O.Right(x, 24n), 255) == U32{Sd.Word.resize(8n, 32n, Sd.Word.high(8n, 8n, high.bits(x)))} : U32}:
  -t1 = U32.and(O.Right(x, 24n), 255)
  +b = Sd.Word.high(8n, 8n, high.bits(x))
  +hi = Word.zero(24n)
  %Equal.sym(Word(32n), Sd.Word.resize(8n, 32n, b), Wd.cat.of5(b), resize8.cat(b)) : {t1 == U32{_} : U32}
  %and255.cat(b, hi) : {t1 == _ : U32}
  %shr24.cat(x) : {t1 == U32.and(_, 255) : U32}
  {==}

def byte.word.idx(+r2: Nat, +widx: Nat, +hr2: K.Yes(N.fits(2n, r2)), +hwidx: K.Yes(N.fits(30n, widx))) ->
  {O.Right(Gr.U(Nat.add(r2, Q.times2(2n, widx))), 2n) == Gr.U(widx) : U32}:
  -t4 = Nat.add(widx, Q.times2(30n, 0n))
  -t3 = Nat.add(r2, Q.times2(2n, widx))
  -t5 = O.Right(Gr.U(t3), 2n)
  -t2 = Wd.cat(30n, 2n, N.from(30n, widx), Word.zero(2n))
  +t1 = Wd.cat(2n, 30n, N.from(2n, r2), N.from(30n, widx))
  +e1 : {Gr.U(t3) == U32{t1} : U32} =
    %from.cat(2n, 30n, r2, widx, hr2) : {U32{N.from(32n, t3)} == U32{_} : U32}
    {==}
  +e2 : {O.Right(U32{t1}, 2n) == U32{t2} : U32} =
    %Wd.high.cat(2n, 30n, N.from(2n, r2), N.from(30n, widx)) : {O.Right(U32{t1}, 2n) == U32{Wd.cat(30n, 2n, _, Word.zero(2n))} : U32}
    shr2.cat(U32{t1})
  +e0 : {t4 == widx : Nat} =
    %K.add.zero(widx) : {t4 == _ : Nat}
    %Equal.trans(Nat, Q.times2(30n, 0n), Nat.mul(0n, Q.times2(30n, 1n)), 0n, Equal.sym(Nat, Nat.mul(0n, Q.times2(30n, 1n)), Q.times2(30n, 0n), Dou.mul.times2(30n, 0n)), {==}) : {t4 == Nat.add(widx, _) : Nat}
    {==}
  +e3 : {Gr.U(widx) == U32{t2} : U32} =
    (%e0 : {U32{N.from(32n, _)} == U32{t2} : U32};
     (%from.cat(30n, 2n, widx, 0n, hwidx) : {U32{N.from(32n, t4)} == U32{_} : U32}; {==}))
  %Equal.sym(U32, Gr.U(widx), U32{t2}, e3) : {t5 == _ : U32}
  %e2 : {t5 == _ : U32}
  %e1 : {t5 == O.Right(_, 2n) : U32}
  {==}

def byte.shift.amt(+r2: Nat, +widx: Nat, +hr2_5: K.Yes(N.fits(5n, Q.times2(3n, r2)))) ->
  {Mw.Bits(O.Left(Gr.U(Nat.add(r2, Q.times2(2n, widx))), 3n)) == U32.to_nat(U32{Wd.cat(5n, 27n, N.from(5n, Q.times2(3n, r2)), Word.zero(27n))}) : Nat}:
  -t1 = O.Left(Gr.U(Nat.add(r2, Q.times2(2n, widx))), 3n)
  +el : {t1 == Gr.U(Q.times2(3n, Nat.add(r2, Q.times2(2n, widx)))) : U32} =
    Nu.left(3n, Nat.add(r2, Q.times2(2n, widx)))
  +ea : {Q.times2(3n, Nat.add(r2, Q.times2(2n, widx))) == Nat.add(Q.times2(3n, r2), Q.times2(5n, widx)) : Nat} =
    Dou.times2.sum(3n, r2, Q.times2(2n, widx))
  +ec : {t1 == U32{Wd.cat(5n, 27n, N.from(5n, Q.times2(3n, r2)), N.from(27n, widx))} : U32} =
    %from.cat(5n, 27n, Q.times2(3n, r2), widx, hr2_5) : {t1 == U32{_} : U32}
    %ea : {t1 == Gr.U(_) : U32}
    el
  %and31.cat(N.from(5n, Q.times2(3n, r2)), N.from(27n, widx)) : {U32.to_nat(U32.and(t1, 31)) == U32.to_nat(_) : Nat}
  %ec : {U32.to_nat(U32.and(t1, 31)) == U32.to_nat(U32.and(_, 31)) : Nat}
  {==}

def starts.get(bs: Re.Bs(), ys: Re.Bs(), i: Nat, +by: Word(8n), hs: Re.Starts(bs, ys),
  hg: {List.get(&2, Word(8n), bs, i) == Some{by} : Maybe<&2, Word(8n)>}) ->
  {List.get(&2, Word(8n), ys, i) == Some{by} : Maybe<&2, Word(8n)>}:
  match bs ys i hs hg:
    case Nil{} _ _ _ h0:
      K.none.some(Word(8n), {List.get(&2, Word(8n), ys, i) == Some{by} : Maybe<&2, Word(8n)>}, by, h0)
    case Con{_, _} Nil{} _ hf _:
      Empty.absurd({List.get(&2, Word(8n), ys, i) == Some{by} : Maybe<&2, Word(8n)>}, hf)
    case Con{+x, _} Con{+y, _} 0n Tuple{exy, _} h0:
      %Equal.trans(Word(8n), y, x, by, Equal.sym(Word(8n), x, y, exy), K.some.inj(Word(8n), x, by, h0)) : {Some{y} == Some{_} : Maybe<&2, Word(8n)>}
      {==}
    case Con{_, +br} Con{_, +yr} 1n++p Tuple{_, hsr} h0:
      starts.get(br, yr, p, by, hsr, h0)

def byte.four.extract(rem: Nat, +a: Nat, wl: U32, wh: U32, +m: Mm.Buffers, +by: Word(8n),
  +ha29: K.Yes(N.fits(29n, a)),
  hh: W.Holds(m, 1, St.At(a), wl, wh),
  hg: {List.get(&2, Word(8n), Re.Four(wl, Re.Four(wh, Nil{})), rem) == Some{by} : Maybe<&2, Word(8n)>},
  hrem: K.Yes(Nat.is_lt(rem, 8n))) ->
  Sigma<&2, &2, U32, l =>
    K.P2(at.Right(m, a, rem, l),
      {and.Bits(l, a, rem) == U32{Sd.Word.resize(8n, 32n, by)} : U32})>:
  match rem wl wh hh hg hrem:
    case 0n U32{+w0} _ Tuple{hlo0, _} hg0 _:
      -t2 = Nat.add(0n, Q.times2(2n, Nat.double(a)))
      -t1 = Nat.add(Q.times2(3n, a), 0n)
      +hf30_0 : K.Yes(N.fits(30n, Nat.double(a))) = Q.fits.double(a, 29n, ha29)
      +ecomm : {t1 == t2 : Nat} = K.add.zero(Q.times2(3n, a))
      +eidx : {O.Right(Gr.U(t1), 2n) == St.At(a) : U32} =
        (%Equal.sym(Nat, t1, t2, ecomm) : {O.Right(Gr.U(_), 2n) == St.At(a) : U32};
         (%Equal.sym(U32, St.At(a), Gr.U(Nat.double(a)), St.at.u(a)) : {O.Right(Gr.U(t2), 2n) == _ : U32}; byte.word.idx(0n, Nat.double(a), {==}, hf30_0)))
      +esh : {Mw.Bits(O.Left(Gr.U(t1), 3n)) == 0n : Nat} =
        (%Equal.sym(Nat, t1, t2, ecomm) : {Mw.Bits(O.Left(Gr.U(_), 3n)) == 0n : Nat};
         byte.shift.amt(0n, Nat.double(a), {==}))
      +eby = K.some.inj(Word(8n), Te.low.low(w0), by, hg0)
      (wl,
       ((%Equal.sym(U32, O.Right(Gr.U(t1), 2n), St.At(a), eidx) : F.At(m, 1, _, wl); hlo0),
        (%Equal.sym(Nat, Mw.Bits(O.Left(Gr.U(t1), 3n)), 0n, esh) : {U32.and(O.Right(wl, _), 255) == U32{Sd.Word.resize(8n, 32n, by)} : U32};
         %eby : {U32.and(O.Right(wl, 0n), 255) == U32{Sd.Word.resize(8n, 32n, _)} : U32};
         extract.byte0(wl))))
    case 1n U32{+w0} _ Tuple{hlo0, _} hg0 _:
      -t4 = Nat.add(1n, Q.times2(2n, Nat.double(a)))
      -t3 = Nat.add(Q.times2(3n, a), 1n)
      +hf30_0 : K.Yes(N.fits(30n, Nat.double(a))) = Q.fits.double(a, 29n, ha29)
      +ecomm : {t3 == t4 : Nat} = K.add.comm(Q.times2(3n, a), 1n)
      +eidx : {O.Right(Gr.U(t3), 2n) == St.At(a) : U32} =
        (%Equal.sym(Nat, t3, t4, ecomm) : {O.Right(Gr.U(_), 2n) == St.At(a) : U32};
         (%Equal.sym(U32, St.At(a), Gr.U(Nat.double(a)), St.at.u(a)) : {O.Right(Gr.U(t4), 2n) == _ : U32}; byte.word.idx(1n, Nat.double(a), {==}, hf30_0)))
      +esh : {Mw.Bits(O.Left(Gr.U(t3), 3n)) == 8n : Nat} =
        (%Equal.sym(Nat, t3, t4, ecomm) : {Mw.Bits(O.Left(Gr.U(_), 3n)) == 8n : Nat};
         byte.shift.amt(1n, Nat.double(a), {==}))
      +eby = K.some.inj(Word(8n), Te.high.low(w0), by, hg0)
      (wl,
       ((%Equal.sym(U32, O.Right(Gr.U(t3), 2n), St.At(a), eidx) : F.At(m, 1, _, wl); hlo0),
        (%Equal.sym(Nat, Mw.Bits(O.Left(Gr.U(t3), 3n)), 8n, esh) : {U32.and(O.Right(wl, _), 255) == U32{Sd.Word.resize(8n, 32n, by)} : U32};
         %eby : {U32.and(O.Right(wl, 8n), 255) == U32{Sd.Word.resize(8n, 32n, _)} : U32};
         extract.byte1(wl))))
    case 2n U32{+w0} _ Tuple{hlo0, _} hg0 _:
      -t6 = Nat.add(2n, Q.times2(2n, Nat.double(a)))
      -t5 = Nat.add(Q.times2(3n, a), 2n)
      +hf30_0 : K.Yes(N.fits(30n, Nat.double(a))) = Q.fits.double(a, 29n, ha29)
      +ecomm : {t5 == t6 : Nat} = K.add.comm(Q.times2(3n, a), 2n)
      +eidx : {O.Right(Gr.U(t5), 2n) == St.At(a) : U32} =
        (%Equal.sym(Nat, t5, t6, ecomm) : {O.Right(Gr.U(_), 2n) == St.At(a) : U32};
         (%Equal.sym(U32, St.At(a), Gr.U(Nat.double(a)), St.at.u(a)) : {O.Right(Gr.U(t6), 2n) == _ : U32}; byte.word.idx(2n, Nat.double(a), {==}, hf30_0)))
      +esh : {Mw.Bits(O.Left(Gr.U(t5), 3n)) == 16n : Nat} =
        (%Equal.sym(Nat, t5, t6, ecomm) : {Mw.Bits(O.Left(Gr.U(_), 3n)) == 16n : Nat};
         byte.shift.amt(2n, Nat.double(a), {==}))
      +eby = K.some.inj(Word(8n), Te.low.high(w0), by, hg0)
      (wl,
       ((%Equal.sym(U32, O.Right(Gr.U(t5), 2n), St.At(a), eidx) : F.At(m, 1, _, wl); hlo0),
        (%Equal.sym(Nat, Mw.Bits(O.Left(Gr.U(t5), 3n)), 16n, esh) : {U32.and(O.Right(wl, _), 255) == U32{Sd.Word.resize(8n, 32n, by)} : U32};
         %eby : {U32.and(O.Right(wl, 16n), 255) == U32{Sd.Word.resize(8n, 32n, _)} : U32};
         extract.byte2(wl))))
    case 3n U32{+w0} _ Tuple{hlo0, _} hg0 _:
      -t8 = Nat.add(3n, Q.times2(2n, Nat.double(a)))
      -t7 = Nat.add(Q.times2(3n, a), 3n)
      +hf30_0 : K.Yes(N.fits(30n, Nat.double(a))) = Q.fits.double(a, 29n, ha29)
      +ecomm : {t7 == t8 : Nat} = K.add.comm(Q.times2(3n, a), 3n)
      +eidx : {O.Right(Gr.U(t7), 2n) == St.At(a) : U32} =
        (%Equal.sym(Nat, t7, t8, ecomm) : {O.Right(Gr.U(_), 2n) == St.At(a) : U32};
         (%Equal.sym(U32, St.At(a), Gr.U(Nat.double(a)), St.at.u(a)) : {O.Right(Gr.U(t8), 2n) == _ : U32}; byte.word.idx(3n, Nat.double(a), {==}, hf30_0)))
      +esh : {Mw.Bits(O.Left(Gr.U(t7), 3n)) == 24n : Nat} =
        (%Equal.sym(Nat, t7, t8, ecomm) : {Mw.Bits(O.Left(Gr.U(_), 3n)) == 24n : Nat};
         byte.shift.amt(3n, Nat.double(a), {==}))
      +eby = K.some.inj(Word(8n), Te.high.high(w0), by, hg0)
      (wl,
       ((%Equal.sym(U32, O.Right(Gr.U(t7), 2n), St.At(a), eidx) : F.At(m, 1, _, wl); hlo0),
        (%Equal.sym(Nat, Mw.Bits(O.Left(Gr.U(t7), 3n)), 24n, esh) : {U32.and(O.Right(wl, _), 255) == U32{Sd.Word.resize(8n, 32n, by)} : U32};
         %eby : {U32.and(O.Right(wl, 24n), 255) == U32{Sd.Word.resize(8n, 32n, _)} : U32};
         extract.byte3(wl))))
    case 4n U32{_} U32{+w1} Tuple{_, hhi0} hg0 _:
      -t11 = U32.add(St.At(a), 1)
      -t10 = Nat.add(0n, times2.of2(a))
      -t9 = Nat.add(Q.times2(3n, a), 4n)
      +hf30_1 : K.Yes(N.fits(30n, 1n+Nat.double(a))) = Q.fits.bit(True{}, a, 29n, ha29)
      +ecomm : {t9 == t10 : Nat} = K.add.comm(Q.times2(3n, a), 4n)
      +eidx : {O.Right(Gr.U(t9), 2n) == t11 : U32} =
        (%Equal.sym(Nat, t9, t10, ecomm) : {O.Right(Gr.U(_), 2n) == t11 : U32};
         (%Equal.sym(U32, t11, Gr.U(1n+Nat.double(a)), St.at.next.u(a)) : {O.Right(Gr.U(t10), 2n) == _ : U32}; byte.word.idx(0n, 1n+Nat.double(a), {==}, hf30_1)))
      +esh : {Mw.Bits(O.Left(Gr.U(t9), 3n)) == 0n : Nat} =
        (%Equal.sym(Nat, t9, t10, ecomm) : {Mw.Bits(O.Left(Gr.U(_), 3n)) == 0n : Nat};
         byte.shift.amt(0n, 1n+Nat.double(a), {==}))
      +eby = K.some.inj(Word(8n), Te.low.low(w1), by, hg0)
      (wh,
       ((%Equal.sym(U32, O.Right(Gr.U(t9), 2n), t11, eidx) : F.At(m, 1, _, wh); hhi0),
        (%Equal.sym(Nat, Mw.Bits(O.Left(Gr.U(t9), 3n)), 0n, esh) : {U32.and(O.Right(wh, _), 255) == U32{Sd.Word.resize(8n, 32n, by)} : U32};
         %eby : {U32.and(O.Right(wh, 0n), 255) == U32{Sd.Word.resize(8n, 32n, _)} : U32};
         extract.byte0(wh))))
    case 5n U32{_} U32{+w1} Tuple{_, hhi0} hg0 _:
      -t14 = U32.add(St.At(a), 1)
      -t13 = Nat.add(1n, times2.of2(a))
      -t12 = Nat.add(Q.times2(3n, a), 5n)
      +hf30_1 : K.Yes(N.fits(30n, 1n+Nat.double(a))) = Q.fits.bit(True{}, a, 29n, ha29)
      +ecomm : {t12 == t13 : Nat} = K.add.comm(Q.times2(3n, a), 5n)
      +eidx : {O.Right(Gr.U(t12), 2n) == t14 : U32} =
        (%Equal.sym(Nat, t12, t13, ecomm) : {O.Right(Gr.U(_), 2n) == t14 : U32};
         (%Equal.sym(U32, t14, Gr.U(1n+Nat.double(a)), St.at.next.u(a)) : {O.Right(Gr.U(t13), 2n) == _ : U32}; byte.word.idx(1n, 1n+Nat.double(a), {==}, hf30_1)))
      +esh : {Mw.Bits(O.Left(Gr.U(t12), 3n)) == 8n : Nat} =
        (%Equal.sym(Nat, t12, t13, ecomm) : {Mw.Bits(O.Left(Gr.U(_), 3n)) == 8n : Nat};
         byte.shift.amt(1n, 1n+Nat.double(a), {==}))
      +eby = K.some.inj(Word(8n), Te.high.low(w1), by, hg0)
      (wh,
       ((%Equal.sym(U32, O.Right(Gr.U(t12), 2n), t14, eidx) : F.At(m, 1, _, wh); hhi0),
        (%Equal.sym(Nat, Mw.Bits(O.Left(Gr.U(t12), 3n)), 8n, esh) : {U32.and(O.Right(wh, _), 255) == U32{Sd.Word.resize(8n, 32n, by)} : U32};
         %eby : {U32.and(O.Right(wh, 8n), 255) == U32{Sd.Word.resize(8n, 32n, _)} : U32};
         extract.byte1(wh))))
    case 6n U32{_} U32{+w1} Tuple{_, hhi0} hg0 _:
      -t17 = U32.add(St.At(a), 1)
      -t16 = Nat.add(2n, times2.of2(a))
      -t15 = Nat.add(Q.times2(3n, a), 6n)
      +hf30_1 : K.Yes(N.fits(30n, 1n+Nat.double(a))) = Q.fits.bit(True{}, a, 29n, ha29)
      +ecomm : {t15 == t16 : Nat} = K.add.comm(Q.times2(3n, a), 6n)
      +eidx : {O.Right(Gr.U(t15), 2n) == t17 : U32} =
        (%Equal.sym(Nat, t15, t16, ecomm) : {O.Right(Gr.U(_), 2n) == t17 : U32};
         (%Equal.sym(U32, t17, Gr.U(1n+Nat.double(a)), St.at.next.u(a)) : {O.Right(Gr.U(t16), 2n) == _ : U32}; byte.word.idx(2n, 1n+Nat.double(a), {==}, hf30_1)))
      +esh : {Mw.Bits(O.Left(Gr.U(t15), 3n)) == 16n : Nat} =
        (%Equal.sym(Nat, t15, t16, ecomm) : {Mw.Bits(O.Left(Gr.U(_), 3n)) == 16n : Nat};
         byte.shift.amt(2n, 1n+Nat.double(a), {==}))
      +eby = K.some.inj(Word(8n), Te.low.high(w1), by, hg0)
      (wh,
       ((%Equal.sym(U32, O.Right(Gr.U(t15), 2n), t17, eidx) : F.At(m, 1, _, wh); hhi0),
        (%Equal.sym(Nat, Mw.Bits(O.Left(Gr.U(t15), 3n)), 16n, esh) : {U32.and(O.Right(wh, _), 255) == U32{Sd.Word.resize(8n, 32n, by)} : U32};
         %eby : {U32.and(O.Right(wh, 16n), 255) == U32{Sd.Word.resize(8n, 32n, _)} : U32};
         extract.byte2(wh))))
    case 7n U32{_} U32{+w1} Tuple{_, hhi0} hg0 _:
      -t20 = U32.add(St.At(a), 1)
      -t19 = Nat.add(3n, times2.of2(a))
      -t18 = Nat.add(Q.times2(3n, a), 7n)
      +hf30_1 : K.Yes(N.fits(30n, 1n+Nat.double(a))) = Q.fits.bit(True{}, a, 29n, ha29)
      +ecomm : {t18 == t19 : Nat} = K.add.comm(Q.times2(3n, a), 7n)
      +eidx : {O.Right(Gr.U(t18), 2n) == t20 : U32} =
        (%Equal.sym(Nat, t18, t19, ecomm) : {O.Right(Gr.U(_), 2n) == t20 : U32};
         (%Equal.sym(U32, t20, Gr.U(1n+Nat.double(a)), St.at.next.u(a)) : {O.Right(Gr.U(t19), 2n) == _ : U32}; byte.word.idx(3n, 1n+Nat.double(a), {==}, hf30_1)))
      +esh : {Mw.Bits(O.Left(Gr.U(t18), 3n)) == 24n : Nat} =
        (%Equal.sym(Nat, t18, t19, ecomm) : {Mw.Bits(O.Left(Gr.U(_), 3n)) == 24n : Nat};
         byte.shift.amt(3n, 1n+Nat.double(a), {==}))
      +eby = K.some.inj(Word(8n), Te.high.high(w1), by, hg0)
      (wh,
       ((%Equal.sym(U32, O.Right(Gr.U(t18), 2n), t20, eidx) : F.At(m, 1, _, wh); hhi0),
        (%Equal.sym(Nat, Mw.Bits(O.Left(Gr.U(t18), 3n)), 24n, esh) : {U32.and(O.Right(wh, _), 255) == U32{Sd.Word.resize(8n, 32n, by)} : U32};
         %eby : {U32.and(O.Right(wh, 24n), 255) == U32{Sd.Word.resize(8n, 32n, _)} : U32};
         extract.byte3(wh))))
    case 8n++p _ _ _ _ hf:
      K.ff(Sigma<&2, &2, U32, l =>
        K.P2(F.At(m, 1, O.Right(Gr.U(Nat.add(Q.times2(3n, a), 8n+p)), 2n), l),
          {U32.and(O.Right(l, Mw.Bits(O.Left(Gr.U(Nat.add(Q.times2(3n, a), 8n+p)), 3n))), 255) == U32{Sd.Word.resize(8n, 32n, by)} : U32})>,
        (%A1.lt.none(p) : {_ == True{} : Bool}; hf))

def mem.byte.decode.place(p: Nt.Place, +b: Nat, +off: Nat, +w: Nt.Wd, +xl: U32, +yl: U32,
  +n: Re.Nums, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +oks: List<&2, Bool>, +m: Mm.Buffers,
  +ep: {Nt.Place.of(off, b) == p : Nt.Place},
  +exl: {xl == U32.shln(U32.from_nat(b), 3n) : U32},
  +eyl: {yl == U32.from_nat(off) : U32},
  hb: {Nt.Mem.byte(ws, pg, p) == Some{w} : Maybe<&2, Nt.Wd>},
  his: St.Is(n, Nt.State{ws, gs, pg, cap, oks}, m)) ->
  Sigma<&2, &2, U32, rl => Sigma<&2, &2, U32, rh => Sigma<&2, &2, U32, l =>
    K.P2(Re.Is(n, w, rl, rh),
      K.P2(F.At(m, 1, O.Right(U32.add(xl, yl), 2n), l),
        K.P2({and.Left(l, xl, yl) == rl : U32},
             {Wo.High(Wo.Kind.word(8n), 16) == rh : U32})))>>>:
  match p ep hb:
    case Nt.Place{+a, +rem} ep0 hb0:
      -t8 = U32.from_nat(off)
      +t7 = Nt.Mem.get(ws, a)
      -t5 = U32.shln(U32.from_nat(b), 3n)
      -t4 = Nat.add(Q.times2(3n, b), off)
      -t3 = Nt.Place.of(off, b)
      -t6 = Nat.add(Q.times2(3n, Place.a(t3)), Place.rem(t3))
      -t2 = Nt.Raw.get(Some{t7}, rem)
      -t1 = Gr.u.times2(a, rem)
      +sp = place.of.spec(off, b)
      +hrem : K.Yes(Nat.is_lt(rem, 8n)) =
        (%ep0 : K.Yes(Nat.is_lt(Place.rem(_), 8n));
         K.p2.fst(K.Yes(Nat.is_lt(Place.rem(t3), 8n)), {t4 == t6 : Nat}, sp))
      +eq_sum : {t4 == Nat.add(Q.times2(3n, a), rem) : Nat} =
        (%ep0 : {t4 == Nat.add(Q.times2(3n, Place.a(_)), Place.rem(_)) : Nat};
         K.p2.snd(K.Yes(Nat.is_lt(Place.rem(t3), 8n)), {t4 == t6 : Nat}, sp))
      +eaddr : {U32.add(xl, yl) == t1 : U32} =
        (%Equal.sym(U32, xl, t5, exl) : {U32.add(_, yl) == t1 : U32};
         %Equal.sym(U32, yl, t8, eyl) : {U32.add(t5, _) == t1 : U32};
         (%Equal.sym(U32, t5, U32.from_nat(Q.times2(3n, b)), Q.u32.shl(3n, b)) : {U32.add(_, t8) == t1 : U32}; %Equal.sym(U32, U32.from_nat(Q.times2(3n, b)), Gr.U(Q.times2(3n, b)), N.u32.from(Q.times2(3n, b))) : {U32.add(_, t8) == t1 : U32}; %Equal.sym(U32, t8, Gr.U(off), N.u32.from(off)) : {U32.add(Gr.U(Q.times2(3n, b)), _) == t1 : U32}; (%Gr.nat(Q.times2(3n, b), off) : {_ == t1 : U32}; %eq_sum : {Gr.u.times2(b, off) == Gr.U(_) : U32}; {==})))
      +hit = {\{True: h03 => ({==}, h03); \{False: h03 => K.none.some(Nt.Wd, K.P2(K.Yes(False{}), {t2 == Some{w} : Maybe<&2, Nt.Wd>}), w, h03); \{}}} : @ok2: Bool -> @h3: {Nt.Raw.get(Nt.Mem.load.if(ok2, ws, a), rem) == Some{w} : Maybe<&2, Nt.Wd>} -> K.P2(K.Yes(ok2), {t2 == Some{w} : Maybe<&2, Nt.Wd>})}(Nt.Mem.has(a, pg), hb0)
      +hhas = K.p2.fst(K.Yes(Nt.Mem.has(a, pg)), {t2 == Some{w} : Maybe<&2, Nt.Wd>}, hit)
      +hrg = K.p2.snd(K.Yes(Nt.Mem.has(a, pg)), {t2 == Some{w} : Maybe<&2, Nt.Wd>}, hit)
      +got = mem.has.get(n, ws, gs, pg, cap, oks, m, a, hhas, his)
      +ha29 = K.p2.fst(K.Yes(N.fits(29n, a)), St.Has(n, t7, m, 1, a), got)
      +hhas_w = K.p2.snd(K.Yes(N.fits(29n, a)), St.Has(n, t7, m, 1, a), got)
      {\{Tuple: by7 => \{Tuple: +l7 => \{Tuple: ew2 => \{Tuple: hat => eext => (+rl2 : U32 = U32{Sd.Word.resize(8n, 32n, by7)}; +rh2 = Wo.High(Wo.Kind.word(8n), 16); +rw : Re.Is(n, w, rl2, rh2) = (%ew2 : Re.Is(n, _, rl2, rh2); (({==}, Unit{}), (Equal.sym(U32, Re.Number(n, Cd.Word32.k{rl2}), rl2, number.k(n, rl2)), Equal.sym(U32, Re.Number(n, Cd.Word32.k{rh2}), rh2, number.k(n, rh2))))); (rl2, (rh2, (l7, (rw, ((%Equal.sym(U32, U32.add(xl, yl), t1, eaddr) : F.At(m, 1, O.Right(_, 2n), l7); hat), ((%Equal.sym(U32, U32.add(xl, yl), t1, eaddr) : {U32.and(O.Right(l7, Mw.Bits(O.Left(_, 3n))), 255) == rl2 : U32}; eext), {==}))))))); \{}}; \{}}; \{}}; \{}} : @dec2: Sigma<&2, &2, Word(8n), by8 => Sigma<&2, &2, U32, l8 => K.P2({Nt.Wd.word{8n, by8} == w : Nt.Wd}, K.P2(at.Right(m, a, rem, l8), {and.Bits(l8, a, rem) == U32{Sd.Word.resize(8n, 32n, by8)} : U32}))>> -> Sigma<&2, &2, U32, rl3 => Sigma<&2, &2, U32, rh3 => Sigma<&2, &2, U32, l8 => K.P2(Re.Is(n, w, rl3, rh3), K.P2(F.At(m, 1, O.Right(U32.add(xl, yl), 2n), l8), K.P2({and.Left(l8, xl, yl) == rl3 : U32}, {Wo.High(Wo.Kind.word(8n), 16) == rh3 : U32})))>>>}({\{Nt.Wd.raw: +bs => \{Tuple: +wl => \{Tuple: +wh => \{Tuple: hstarts => hholds => hrg0 => {\{Tuple: +by4 => \{Tuple: elg => ew => (+hg4 = starts.get(bs, Re.Four(wl, Re.Four(wh, Nil{})), rem, by4, hstarts, elg); {\{Tuple: l2 => e1 => (by4, (l2, (ew, e1))); \{}} : @ext2: Sigma<&2, &2, U32, l3 => K.P2(at.Right(m, a, rem, l3), {and.Bits(l3, a, rem) == U32{Sd.Word.resize(8n, 32n, by4)} : U32})> -> Sigma<&2, &2, Word(8n), by0 => Sigma<&2, &2, U32, l3 => K.P2({Nt.Wd.word{8n, by0} == w : Nt.Wd}, K.P2(at.Right(m, a, rem, l3), {and.Bits(l3, a, rem) == U32{Sd.Word.resize(8n, 32n, by0)} : U32}))>>}(byte.four.extract(rem, a, wl, wh, m, by4, ha29, hholds, hg4, hrem))); \{}}; \{}} : @got2: Sigma<&2, &2, Word(8n), by5 => K.P2({List.get(&2, Word(8n), bs, rem) == Some{by5} : Maybe<&2, Word(8n)>}, {Nt.Wd.word{8n, by5} == w : Nt.Wd})> -> Sigma<&2, &2, Word(8n), by5 => Sigma<&2, &2, U32, l5 => K.P2({Nt.Wd.word{8n, by5} == w : Nt.Wd}, K.P2(at.Right(m, a, rem, l5), {and.Bits(l5, a, rem) == U32{Sd.Word.resize(8n, 32n, by5)} : U32}))>>}({\{Some: +by2 => h02 => (by2, ({==}, K.some.inj(Nt.Wd, Nt.Wd.word{8n, by2}, w, h02))); \{None: h02 => K.none.some(Nt.Wd, Sigma<&2, &2, Word(8n), by2 => K.P2({None{} == Some{by2} : Maybe<&2, Word(8n)>}, {Nt.Wd.word{8n, by2} == w : Nt.Wd})>, w, h02); \{}}} : @mw2: Maybe<&2, Word(8n)> -> @h2: {Maybe.map(&2, Word(8n), Nt.Wd, b2 => Nt.Wd.word{8n, b2}, mw2) == Some{w} : Maybe<&2, Nt.Wd>} -> Sigma<&2, &2, Word(8n), by3 => K.P2({mw2 == Some{by3} : Maybe<&2, Word(8n)>}, {Nt.Wd.word{8n, by3} == w : Nt.Wd})>}(List.get(&2, Word(8n), bs, rem), hrg0)); \{}}; \{}}; \{}}; \{Nt.Wd.ptr: _ => _ => _ => _ => _ => h0 => K.none.some(Nt.Wd, Sigma<&2, &2, Word(8n), by => Sigma<&2, &2, U32, l4 => K.P2({Nt.Wd.word{8n, by} == w : Nt.Wd}, K.P2(at.Right(m, a, rem, l4), {and.Bits(l4, a, rem) == U32{Sd.Word.resize(8n, 32n, by)} : U32}))>>, w, h0); \{Nt.Wd.ctor: _ => _ => h0 => K.none.some(Nt.Wd, Sigma<&2, &2, Word(8n), by => Sigma<&2, &2, U32, l4 => K.P2({Nt.Wd.word{8n, by} == w : Nt.Wd}, K.P2(at.Right(m, a, rem, l4), {and.Bits(l4, a, rem) == U32{Sd.Word.resize(8n, 32n, by)} : U32}))>>, w, h0); \{Nt.Wd.odd: _ => _ => h0 => K.none.some(Nt.Wd, Sigma<&2, &2, Word(8n), by => Sigma<&2, &2, U32, l4 => K.P2({Nt.Wd.word{8n, by} == w : Nt.Wd}, K.P2(at.Right(m, a, rem, l4), {and.Bits(l4, a, rem) == U32{Sd.Word.resize(8n, 32n, by)} : U32}))>>, w, h0); \{Nt.Wd.lab: _ => _ => h0 => K.none.some(Nt.Wd, Sigma<&2, &2, Word(8n), by => Sigma<&2, &2, U32, l4 => K.P2({Nt.Wd.word{8n, by} == w : Nt.Wd}, K.P2(at.Right(m, a, rem, l4), {and.Bits(l4, a, rem) == U32{Sd.Word.resize(8n, 32n, by)} : U32}))>>, w, h0); \{Nt.Wd.rfl: _ => h0 => K.none.some(Nt.Wd, Sigma<&2, &2, Word(8n), by => Sigma<&2, &2, U32, l4 => K.P2({Nt.Wd.word{8n, by} == w : Nt.Wd}, K.P2(at.Right(m, a, rem, l4), {and.Bits(l4, a, rem) == U32{Sd.Word.resize(8n, 32n, by)} : U32}))>>, w, h0); \{Nt.Wd.opq: _ => h0 => K.none.some(Nt.Wd, Sigma<&2, &2, Word(8n), by => Sigma<&2, &2, U32, l4 => K.P2({Nt.Wd.word{8n, by} == w : Nt.Wd}, K.P2(at.Right(m, a, rem, l4), {and.Bits(l4, a, rem) == U32{Sd.Word.resize(8n, 32n, by)} : U32}))>>, w, h0); \{Nt.Wd.nil: _ => h0 => K.none.some(Nt.Wd, Sigma<&2, &2, Word(8n), by => Sigma<&2, &2, U32, l4 => K.P2({Nt.Wd.word{8n, by} == w : Nt.Wd}, K.P2(at.Right(m, a, rem, l4), {and.Bits(l4, a, rem) == U32{Sd.Word.resize(8n, 32n, by)} : U32}))>>, w, h0); \{Nt.Wd.nat: _ => _ => h0 => K.none.some(Nt.Wd, Sigma<&2, &2, Word(8n), by => Sigma<&2, &2, U32, l4 => K.P2({Nt.Wd.word{8n, by} == w : Nt.Wd}, K.P2(at.Right(m, a, rem, l4), {and.Bits(l4, a, rem) == U32{Sd.Word.resize(8n, 32n, by)} : U32}))>>, w, h0); \{Nt.Wd.word: _ => _ => _ => h0 => K.none.some(Nt.Wd, Sigma<&2, &2, Word(8n), by => Sigma<&2, &2, U32, l4 => K.P2({Nt.Wd.word{8n, by} == w : Nt.Wd}, K.P2(at.Right(m, a, rem, l4), {and.Bits(l4, a, rem) == U32{Sd.Word.resize(8n, 32n, by)} : U32}))>>, w, h0); \{Nt.Wd.u32: _ => _ => h0 => K.none.some(Nt.Wd, Sigma<&2, &2, Word(8n), by => Sigma<&2, &2, U32, l4 => K.P2({Nt.Wd.word{8n, by} == w : Nt.Wd}, K.P2(at.Right(m, a, rem, l4), {and.Bits(l4, a, rem) == U32{Sd.Word.resize(8n, 32n, by)} : U32}))>>, w, h0); \{Nt.Wd.fun: _ => _ => h0 => K.none.some(Nt.Wd, Sigma<&2, &2, Word(8n), by => Sigma<&2, &2, U32, l4 => K.P2({Nt.Wd.word{8n, by} == w : Nt.Wd}, K.P2(at.Right(m, a, rem, l4), {and.Bits(l4, a, rem) == U32{Sd.Word.resize(8n, 32n, by)} : U32}))>>, w, h0); \{Nt.Wd.exp: _ => _ => h0 => K.none.some(Nt.Wd, Sigma<&2, &2, Word(8n), by => Sigma<&2, &2, U32, l4 => K.P2({Nt.Wd.word{8n, by} == w : Nt.Wd}, K.P2(at.Right(m, a, rem, l4), {and.Bits(l4, a, rem) == U32{Sd.Word.resize(8n, 32n, by)} : U32}))>>, w, h0); \{Nt.Wd.none: _ => h0 => K.none.some(Nt.Wd, Sigma<&2, &2, Word(8n), by => Sigma<&2, &2, U32, l4 => K.P2({Nt.Wd.word{8n, by} == w : Nt.Wd}, K.P2(at.Right(m, a, rem, l4), {and.Bits(l4, a, rem) == U32{Sd.Word.resize(8n, 32n, by)} : U32}))>>, w, h0); \{Nt.Wd.hdr: _ => _ => _ => h0 => K.none.some(Nt.Wd, Sigma<&2, &2, Word(8n), by => Sigma<&2, &2, U32, l4 => K.P2({Nt.Wd.word{8n, by} == w : Nt.Wd}, K.P2(at.Right(m, a, rem, l4), {and.Bits(l4, a, rem) == U32{Sd.Word.resize(8n, 32n, by)} : U32}))>>, w, h0); \{Nt.Wd.fwd: _ => _ => h0 => K.none.some(Nt.Wd, Sigma<&2, &2, Word(8n), by => Sigma<&2, &2, U32, l4 => K.P2({Nt.Wd.word{8n, by} == w : Nt.Wd}, K.P2(at.Right(m, a, rem, l4), {and.Bits(l4, a, rem) == U32{Sd.Word.resize(8n, 32n, by)} : U32}))>>, w, h0); \{Nt.Wd.adr: _ => _ => h0 => K.none.some(Nt.Wd, Sigma<&2, &2, Word(8n), by => Sigma<&2, &2, U32, l4 => K.P2({Nt.Wd.word{8n, by} == w : Nt.Wd}, K.P2(at.Right(m, a, rem, l4), {and.Bits(l4, a, rem) == U32{Sd.Word.resize(8n, 32n, by)} : U32}))>>, w, h0); \{Nt.Wd.num: _ => _ => h0 => K.none.some(Nt.Wd, Sigma<&2, &2, Word(8n), by => Sigma<&2, &2, U32, l4 => K.P2({Nt.Wd.word{8n, by} == w : Nt.Wd}, K.P2(at.Right(m, a, rem, l4), {and.Bits(l4, a, rem) == U32{Sd.Word.resize(8n, 32n, by)} : U32}))>>, w, h0); \{Nt.Wd.arr: _ => _ => _ => _ => _ => h0 => K.none.some(Nt.Wd, Sigma<&2, &2, Word(8n), by => Sigma<&2, &2, U32, l4 => K.P2({Nt.Wd.word{8n, by} == w : Nt.Wd}, K.P2(at.Right(m, a, rem, l4), {and.Bits(l4, a, rem) == U32{Sd.Word.resize(8n, 32n, by)} : U32}))>>, w, h0); \{Nt.Wd.flat: _ => _ => _ => h0 => K.none.some(Nt.Wd, Sigma<&2, &2, Word(8n), by => Sigma<&2, &2, U32, l4 => K.P2({Nt.Wd.word{8n, by} == w : Nt.Wd}, K.P2(at.Right(m, a, rem, l4), {and.Bits(l4, a, rem) == U32{Sd.Word.resize(8n, 32n, by)} : U32}))>>, w, h0); \{Nt.Wd.slot: _ => _ => _ => h0 => K.none.some(Nt.Wd, Sigma<&2, &2, Word(8n), by => Sigma<&2, &2, U32, l4 => K.P2({Nt.Wd.word{8n, by} == w : Nt.Wd}, K.P2(at.Right(m, a, rem, l4), {and.Bits(l4, a, rem) == U32{Sd.Word.resize(8n, 32n, by)} : U32}))>>, w, h0); \{}}}}}}}}}}}}}}}}}}}}}} : @mw3: Nt.Wd -> @hhas2: St.Has(n, mw3, m, 1, a) -> @hrg2: {Nt.Raw.get(Some{mw3}, rem) == Some{w} : Maybe<&2, Nt.Wd>} -> Sigma<&2, &2, Word(8n), by6 => Sigma<&2, &2, U32, l6 => K.P2({Nt.Wd.word{8n, by6} == w : Nt.Wd}, K.P2(at.Right(m, a, rem, l6), {and.Bits(l6, a, rem) == U32{Sd.Word.resize(8n, 32n, by6)} : U32}))>>}(t7, hhas_w, hrg))

# LAW: Execute Cd.Give(Ma.Op.byte{}, xr, yr, d, r) in <= 2 model steps
def byte.put(+xr: Cd.Ref, +yr: Cd.Ref, +d: Nat, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32,
  +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +oks: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +xw: Nt.Wd, +yw: Nt.Wd, +w: Nt.Wd, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +mgs: List<&2, Maybe<&2, Nat>>, +mxs: Md.Bytes(), +mqs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, gs), 8n),
  +hvs_d: Li.Le(List.length(&2, Nt.Wd, vs), d),
  +hd: Li.Le(1n+d, top),
  +hsp: Fr.le.of2(cs),
  +nax: NotAny(xr), +nay: NotAny(yr), +hcomp: Compat(xr, yr), +rbx: RefBound(xr, top), +rby: RefBound(yr, top),
  rmx: RefMatch(xr, n, m, Fr.fp.of2(cs, top, bank), xl, xh),
  rmy: RefMatch(yr, n, m, Fr.fp.of2(cs, top, bank), yl, yh),
  rx: Re.Is(n, xw, xl, xh), ry: Re.Is(n, yw, yl, yh),
  hb_run: {Nt.Exp.byte.run(ws, pg, Some{xw}, Some{yw}) == Some{w} : Maybe<&2, Nt.Wd>},
  +hi: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, m),
  hb: Bl.Block(Out.xs(Cd.Give(Ma.Op.byte{}, xr, yr, d, r)), n, m, pc, kc),
  at: Fr.at.Fp(c, m, pc, cs, top, bank, two, acc, mgs, mxs, mqs)) ->
  PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Give(Ma.Op.byte{}, xr, yr, d, r), 2n, c, m, pc, acc, mgs, mxs, mqs, most):
  match xw yw rx ry hb_run:
    case Nt.Wd.adr{+b} Nt.Wd.num{+off} Tuple{_, Tuple{+exlo, _}} Tuple{_, Tuple{+eylo, _}} hb0:
      (_, hi1) = hi
      (_, hi2) = hi1
      (his, _) = hi2
      +t7 = Ma.Shr(Ma.V(Ma.U()), 2)
      +t6 = O.Right(U32.add(xl, yl), 2n)
      +t3 = Ma.Shift(Imp.Bin.shr{}, Imp.Exp.at{1, t7}, Ma.Shl(Ma.V(Ma.U()), 3))
      +t2 = Wo.High(Wo.Kind.word(8n), 16)
      +t8 = Ma.Let(Ma.RH(), Ma.K(t2), Te3.Let.var())
      +exl : {xl == U32.shln(U32.from_nat(b), 3n) : U32} =
        %number.k(n, U32.shln(U32.from_nat(b), 3n)) : {xl == _ : U32}
        exlo
      +eyl : {yl == U32.from_nat(off) : U32} =
        %number.k(n, U32.from_nat(off)) : {yl == _ : U32}
        eylo
      {\{Tuple: +rl => \{Tuple: +rh => \{Tuple: +l => \{Tuple: rw => \{Tuple: hat => \{Tuple: erl => erh => give.step(Ma.Op.byte{}, xr, yr, d, r, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, xl, xh, yl, yh, rl, rh, c, m, pc, kc, acc, mgs, mxs, mqs, most, hgs, hvs_d, hd, hsp, hcomp, rbx, rby, rmx, rmy, rw, m_ws => +m2 => +x1 => +x2 => +y1 => +y2 => lw => vx => vy => (+t5 = O.Left(U32.add(x1, y1), 3n); (+t4 = and.Left(l, x1, y1); (+eqx = isval.eq(xr, xl, xh, x1, x2, nax, vx); +eqy = isval.eq(yr, yl, yh, y1, y2, nay, vy); +ex1 = K.p2.fst({x1 == xl : U32}, {x2 == xh : U32}, eqx); +ey1 = K.p2.fst({y1 == yl : U32}, {y2 == yh : U32}, eqy); +s1 = same1.low(m_ws, m, m2, lw); +hat2 : F.At(m2, 1, O.Right(U32.add(x1, y1), 2n), l) = (%Equal.sym(U32, x1, xl, ex1) : F.At(m2, 1, O.Right(U32.add(_, y1), 2n), l); %Equal.sym(U32, y1, yl, ey1) : F.At(m2, 1, O.Right(U32.add(xl, _), 2n), l); (%hat : {Me.Read(m2, 1, t6) == _ : Maybe<&2, U32>}; same1.read(m, m2, t6, s1))); +erl2 : {t4 == rl : U32} = (%Equal.sym(U32, x1, xl, ex1) : {U32.and(O.Right(l, Mw.Bits(O.Left(U32.add(_, y1), 3n))), 255) == rl : U32}; %Equal.sym(U32, y1, yl, ey1) : {U32.and(O.Right(l, Mw.Bits(O.Left(U32.add(xl, _), 3n))), 255) == rl : U32}; erl); %erl2 : GiveTurn(Ma.Op.byte{}, x1, x2, y1, y2, _, rh, m2); %erh : GiveTurn(Ma.Op.byte{}, x1, x2, y1, y2, t4, _, m2); give.turn.plain(Ma.Op.byte{}, x1, x2, y1, y2, t4, t2, m2, ({==}, {==}), +two => +pc => +fp => +alt => +sp => +acc => +e => +d => +run => +left => +pa => +pb => +ok => u => +w => +fs => +fe => +fm => (-t1: Me.St = Me.St{[Te3.pick.of2(run), left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 42, e, pa, pb, d, x1, x2, y1, y2, t4, t2, 1, fp, ok, U32.add(x1, y1), w, fs, fe, fm], m2}; (U32.add(x1, y1), (w, Run.set(e0 => {e0 == Some{t1} : Run.End()}, Ma.U(), Ma.Add(Ma.V(Ma.XL()), Ma.V(Ma.YL())), Ma.Let(Ma.RL(), Ma.And(t3, Ma.K(255)), t8), 42, 42, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 42, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm], m2, U32.add(x1, y1), {==}, Run.set(e0 => {e0 == Some{t1} : Run.End()}, Ma.RL(), Ma.And(t3, Ma.K(255)), t8, 42, 42, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 42, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, U32.add(x1, y1), w, fs, fe, fm], m2, t4, Run.bin(Imp.Bin.and{}, t3, Ma.K(255), [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 42, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, U32.add(x1, y1), w, fs, fe, fm], m2, O.Right(l, Mw.Bits(t5)), 255, t4, Run.bin(Imp.Bin.shr{}, Imp.Exp.at{1, t7}, Ma.And(Ma.Shl(Ma.V(Ma.U()), 3), Ma.K(31)), [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 42, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, U32.add(x1, y1), w, fs, fe, fm], m2, l, U32.and(t5, 31), O.Right(l, Mw.Bits(t5)), Run.at(1, t7, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 42, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, U32.add(x1, y1), w, fs, fe, fm], m2, O.Right(U32.add(x1, y1), 2n), l, {==}, hat2), {==}, Mw.shr(l, t5)), {==}, {==}), Run.set(e0 => {e0 == Some{t1} : Run.End()}, Ma.RH(), Ma.K(t2), Te3.Let.var(), 42, 42, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 42, e, pa, pb, d, x1, x2, y1, y2, t4, x2, 0, fp, ok, U32.add(x1, y1), w, fs, fe, fm], m2, t2, {==}, Run.set(e0 => {e0 == Some{t1} : Run.End()}, Ma.Many.var(), Ma.K(1), Ma.End(), 42, 42, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 42, e, pa, pb, d, x1, x2, y1, y2, t4, t2, 0, fp, ok, U32.add(x1, y1), w, fs, fe, fm], m2, 1, {==}, {==}))))))))))), hi, hb, at); \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @dec2: Sigma<&2, &2, U32, rl2 => Sigma<&2, &2, U32, rh2 => Sigma<&2, &2, U32, l2 => K.P2(Re.Is(n, w, rl2, rh2), K.P2(F.At(m, 1, t6, l2), K.P2({and.Left(l2, xl, yl) == rl2 : U32}, {t2 == rh2 : U32})))>>> -> PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Give(Ma.Op.byte{}, xr, yr, d, r), 2n, c, m, pc, acc, mgs, mxs, mqs, most)}(mem.byte.decode.place(Nt.Place.of(off, b), b, off, w, xl, yl, n, ws, gs, pg, cap, oks, m, {==}, exl, eyl, hb0, his))
    case Nt.Wd.adr{_} Nt.Wd.ptr{_, _, _, _} _ _ h0: K.none.some(Nt.Wd, PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Give(Ma.Op.byte{}, xr, yr, d, r), 2n, c, m, pc, acc, mgs, mxs, mqs, most), w, h0)
    case Nt.Wd.adr{_} Nt.Wd.ctor{_} _ _ h0: K.none.some(Nt.Wd, PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Give(Ma.Op.byte{}, xr, yr, d, r), 2n, c, m, pc, acc, mgs, mxs, mqs, most), w, h0)
    case Nt.Wd.adr{_} Nt.Wd.odd{_} _ _ h0: K.none.some(Nt.Wd, PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Give(Ma.Op.byte{}, xr, yr, d, r), 2n, c, m, pc, acc, mgs, mxs, mqs, most), w, h0)
    case Nt.Wd.adr{_} Nt.Wd.lab{_} _ _ h0: K.none.some(Nt.Wd, PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Give(Ma.Op.byte{}, xr, yr, d, r), 2n, c, m, pc, acc, mgs, mxs, mqs, most), w, h0)
    case Nt.Wd.adr{_} Nt.Wd.rfl{} _ _ h0: K.none.some(Nt.Wd, PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Give(Ma.Op.byte{}, xr, yr, d, r), 2n, c, m, pc, acc, mgs, mxs, mqs, most), w, h0)
    case Nt.Wd.adr{_} Nt.Wd.opq{} _ _ h0: K.none.some(Nt.Wd, PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Give(Ma.Op.byte{}, xr, yr, d, r), 2n, c, m, pc, acc, mgs, mxs, mqs, most), w, h0)
    case Nt.Wd.adr{_} Nt.Wd.nil{} _ _ h0: K.none.some(Nt.Wd, PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Give(Ma.Op.byte{}, xr, yr, d, r), 2n, c, m, pc, acc, mgs, mxs, mqs, most), w, h0)
    case Nt.Wd.adr{_} Nt.Wd.nat{_} _ _ h0: K.none.some(Nt.Wd, PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Give(Ma.Op.byte{}, xr, yr, d, r), 2n, c, m, pc, acc, mgs, mxs, mqs, most), w, h0)
    case Nt.Wd.adr{_} Nt.Wd.word{_, _} _ _ h0: K.none.some(Nt.Wd, PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Give(Ma.Op.byte{}, xr, yr, d, r), 2n, c, m, pc, acc, mgs, mxs, mqs, most), w, h0)
    case Nt.Wd.adr{_} Nt.Wd.u32{_} _ _ h0: K.none.some(Nt.Wd, PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Give(Ma.Op.byte{}, xr, yr, d, r), 2n, c, m, pc, acc, mgs, mxs, mqs, most), w, h0)
    case Nt.Wd.adr{_} Nt.Wd.fun{_} _ _ h0: K.none.some(Nt.Wd, PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Give(Ma.Op.byte{}, xr, yr, d, r), 2n, c, m, pc, acc, mgs, mxs, mqs, most), w, h0)
    case Nt.Wd.adr{_} Nt.Wd.exp{_} _ _ h0: K.none.some(Nt.Wd, PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Give(Ma.Op.byte{}, xr, yr, d, r), 2n, c, m, pc, acc, mgs, mxs, mqs, most), w, h0)
    case Nt.Wd.adr{_} Nt.Wd.none{} _ _ h0: K.none.some(Nt.Wd, PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Give(Ma.Op.byte{}, xr, yr, d, r), 2n, c, m, pc, acc, mgs, mxs, mqs, most), w, h0)
    case Nt.Wd.adr{_} Nt.Wd.hdr{_, _} _ _ h0: K.none.some(Nt.Wd, PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Give(Ma.Op.byte{}, xr, yr, d, r), 2n, c, m, pc, acc, mgs, mxs, mqs, most), w, h0)
    case Nt.Wd.adr{_} Nt.Wd.fwd{_} _ _ h0: K.none.some(Nt.Wd, PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Give(Ma.Op.byte{}, xr, yr, d, r), 2n, c, m, pc, acc, mgs, mxs, mqs, most), w, h0)
    case Nt.Wd.adr{_} Nt.Wd.adr{_} _ _ h0: K.none.some(Nt.Wd, PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Give(Ma.Op.byte{}, xr, yr, d, r), 2n, c, m, pc, acc, mgs, mxs, mqs, most), w, h0)
    case Nt.Wd.adr{_} Nt.Wd.arr{_, _, _, _} _ _ h0: K.none.some(Nt.Wd, PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Give(Ma.Op.byte{}, xr, yr, d, r), 2n, c, m, pc, acc, mgs, mxs, mqs, most), w, h0)
    case Nt.Wd.adr{_} Nt.Wd.flat{_, _} _ _ h0: K.none.some(Nt.Wd, PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Give(Ma.Op.byte{}, xr, yr, d, r), 2n, c, m, pc, acc, mgs, mxs, mqs, most), w, h0)
    case Nt.Wd.adr{_} Nt.Wd.slot{_, _} _ _ h0: K.none.some(Nt.Wd, PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Give(Ma.Op.byte{}, xr, yr, d, r), 2n, c, m, pc, acc, mgs, mxs, mqs, most), w, h0)
    case Nt.Wd.adr{_} Nt.Wd.raw{_} _ _ h0: K.none.some(Nt.Wd, PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Give(Ma.Op.byte{}, xr, yr, d, r), 2n, c, m, pc, acc, mgs, mxs, mqs, most), w, h0)
    case Nt.Wd.ptr{_, _, _, _} _ _ _ h0: K.none.some(Nt.Wd, PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Give(Ma.Op.byte{}, xr, yr, d, r), 2n, c, m, pc, acc, mgs, mxs, mqs, most), w, h0)
    case Nt.Wd.ctor{_} _ _ _ h0: K.none.some(Nt.Wd, PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Give(Ma.Op.byte{}, xr, yr, d, r), 2n, c, m, pc, acc, mgs, mxs, mqs, most), w, h0)
    case Nt.Wd.odd{_} _ _ _ h0: K.none.some(Nt.Wd, PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Give(Ma.Op.byte{}, xr, yr, d, r), 2n, c, m, pc, acc, mgs, mxs, mqs, most), w, h0)
    case Nt.Wd.lab{_} _ _ _ h0: K.none.some(Nt.Wd, PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Give(Ma.Op.byte{}, xr, yr, d, r), 2n, c, m, pc, acc, mgs, mxs, mqs, most), w, h0)
    case Nt.Wd.rfl{} _ _ _ h0: K.none.some(Nt.Wd, PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Give(Ma.Op.byte{}, xr, yr, d, r), 2n, c, m, pc, acc, mgs, mxs, mqs, most), w, h0)
    case Nt.Wd.opq{} _ _ _ h0: K.none.some(Nt.Wd, PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Give(Ma.Op.byte{}, xr, yr, d, r), 2n, c, m, pc, acc, mgs, mxs, mqs, most), w, h0)
    case Nt.Wd.nil{} _ _ _ h0: K.none.some(Nt.Wd, PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Give(Ma.Op.byte{}, xr, yr, d, r), 2n, c, m, pc, acc, mgs, mxs, mqs, most), w, h0)
    case Nt.Wd.nat{_} _ _ _ h0: K.none.some(Nt.Wd, PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Give(Ma.Op.byte{}, xr, yr, d, r), 2n, c, m, pc, acc, mgs, mxs, mqs, most), w, h0)
    case Nt.Wd.word{_, _} _ _ _ h0: K.none.some(Nt.Wd, PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Give(Ma.Op.byte{}, xr, yr, d, r), 2n, c, m, pc, acc, mgs, mxs, mqs, most), w, h0)
    case Nt.Wd.u32{_} _ _ _ h0: K.none.some(Nt.Wd, PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Give(Ma.Op.byte{}, xr, yr, d, r), 2n, c, m, pc, acc, mgs, mxs, mqs, most), w, h0)
    case Nt.Wd.fun{_} _ _ _ h0: K.none.some(Nt.Wd, PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Give(Ma.Op.byte{}, xr, yr, d, r), 2n, c, m, pc, acc, mgs, mxs, mqs, most), w, h0)
    case Nt.Wd.exp{_} _ _ _ h0: K.none.some(Nt.Wd, PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Give(Ma.Op.byte{}, xr, yr, d, r), 2n, c, m, pc, acc, mgs, mxs, mqs, most), w, h0)
    case Nt.Wd.none{} _ _ _ h0: K.none.some(Nt.Wd, PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Give(Ma.Op.byte{}, xr, yr, d, r), 2n, c, m, pc, acc, mgs, mxs, mqs, most), w, h0)
    case Nt.Wd.hdr{_, _} _ _ _ h0: K.none.some(Nt.Wd, PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Give(Ma.Op.byte{}, xr, yr, d, r), 2n, c, m, pc, acc, mgs, mxs, mqs, most), w, h0)
    case Nt.Wd.fwd{_} _ _ _ h0: K.none.some(Nt.Wd, PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Give(Ma.Op.byte{}, xr, yr, d, r), 2n, c, m, pc, acc, mgs, mxs, mqs, most), w, h0)
    case Nt.Wd.num{_} _ _ _ h0: K.none.some(Nt.Wd, PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Give(Ma.Op.byte{}, xr, yr, d, r), 2n, c, m, pc, acc, mgs, mxs, mqs, most), w, h0)
    case Nt.Wd.arr{_, _, _, _} _ _ _ h0: K.none.some(Nt.Wd, PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Give(Ma.Op.byte{}, xr, yr, d, r), 2n, c, m, pc, acc, mgs, mxs, mqs, most), w, h0)
    case Nt.Wd.flat{_, _} _ _ _ h0: K.none.some(Nt.Wd, PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Give(Ma.Op.byte{}, xr, yr, d, r), 2n, c, m, pc, acc, mgs, mxs, mqs, most), w, h0)
    case Nt.Wd.slot{_, _} _ _ _ h0: K.none.some(Nt.Wd, PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Give(Ma.Op.byte{}, xr, yr, d, r), 2n, c, m, pc, acc, mgs, mxs, mqs, most), w, h0)
    case Nt.Wd.raw{_} _ _ _ h0: K.none.some(Nt.Wd, PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Give(Ma.Op.byte{}, xr, yr, d, r), 2n, c, m, pc, acc, mgs, mxs, mqs, most), w, h0)

# Section 6: Abstract OpTurn / TestVal witnesses, Exp.put, and Exp.need (Goal #5)
# -------------------------------------------------------------------------------

# Church pair for Type-valued witnesses (keeps witness trees affine-safe in Bend2)
def PairT(-A: Type, -B: Type) -> Type:
  @-R: Type -> (A -> B -> R) -> R

def pair_t(-A: Type, -B: Type, a: A, b: B) -> PairT(A, B):
  R => k => k(a)(b)

# Abstract single-op witness (to be instantiated from ops_op.bend)
def OpTurn1(+o: Nt.Op, +n: Re.Nums) -> Type:
  @+xr: Cd.Ref -> @+yr: Cd.Ref -> @+xw: Nt.Wd -> @+yw: Nt.Wd -> @+w: Nt.Wd ->
  @+xl: U32 -> @+xh: U32 -> @+yl: U32 -> @+yh: U32 ->
  @+m: Mm.Buffers -> @+fp: Nat -> @+top: Nat ->
  Ln.Bools(Nums.ls(n)) ->
  NotAny(xr) -> NotAny(yr) -> Compat(xr, yr) -> RefBound(xr, top) -> RefBound(yr, top) ->
  RefMatch(xr, n, m, fp, xl, xh) -> RefMatch(yr, n, m, fp, yl, yh) ->
  Re.Is(n, xw, xl, xh) -> Re.Is(n, yw, yl, yh) ->
  {Nt.Op.run(o, xw, yw) == Some{w} : Maybe<&2, Nt.Wd>} ->
  CalcReady(Cd.Op.calc(o, xr, yr), n, m, fp, top, w)

# Abstract single-test witness (to be instantiated from tests.bend)
def TestVal1(+o: Nt.Test, +n: Re.Nums) -> Type:
  @+xr: Cd.Ref -> @+yr: Cd.Ref -> @+xw: Nt.Wd -> @+yw: Nt.Wd -> @+res: Bool ->
  @+xl: U32 -> @+xh: U32 -> @+yl: U32 -> @+yh: U32 ->
  @+m: Mm.Buffers -> @+fp: Nat -> @+top: Nat ->
  Ln.Bools(Nums.ls(n)) -> TestOk(o, n) ->
  NotAny(xr) -> NotAny(yr) -> Compat(xr, yr) -> RefBound(xr, top) -> RefBound(yr, top) ->
  RefMatch(xr, n, m, fp, xl, xh) -> RefMatch(yr, n, m, fp, yl, yh) ->
  Re.Is(n, xw, xl, xh) -> Re.Is(n, yw, yl, yh) ->
  {Nt.Test.run(o, xw, yw) == Some{res} : Maybe<&2, Bool>} ->
  StepsEval(Cd.Test.steps(o, xr, yr), n, m, fp, top, res)

# Structural witness tree matching e (affine-safe: each node consumes its witness at most once)
def ExpWits(e: Nt.Exp, +n: Re.Nums) -> Type:
  match e:
    case Nt.Exp.loc{_}:
      Unit
    case Nt.Exp.imm{_}:
      Unit
    case Nt.Exp.reg{_}:
      Unit
    case Nt.Exp.load{x, _}:
      ExpWits(x, n)
    case Nt.Exp.field{_, x, _}:
      ExpWits(x, n)
    case Nt.Exp.byte{x, y}:
      PairT(ExpWits(x, n), ExpWits(y, n))
    case Nt.Exp.op{o, x, y}:
      PairT(OpTurn1(o, n), PairT(ExpWits(x, n), ExpWits(y, n)))
    case Nt.Exp.if{o, x, y, a, b}:
      PairT(TestVal1(o, n), PairT(PairT(ExpWits(x, n), ExpWits(y, n)), PairT(ExpWits(a, n), ExpWits(b, n))))

# Step budget upper bound for Exp.put(e, d, t, r)
def Exp.budget(e: Nt.Exp) -> Nat:
  match e:
    case Nt.Exp.loc{_}:
      2n
    case Nt.Exp.imm{_}:
      2n
    case Nt.Exp.reg{_}:
      2n
    case Nt.Exp.load{x, _}:
      Nat.add(Exp.budget(x), 2n)
    case Nt.Exp.field{_, x, _}:
      Nat.add(Exp.budget(x), 6n)
    case Nt.Exp.byte{x, y}:
      Nat.add(Exp.budget(x), Nat.add(Exp.budget(y), 2n))
    case Nt.Exp.op{_, x, y}:
      Nat.add(Exp.budget(x), Nat.add(Exp.budget(y), 4n))
    case Nt.Exp.if{_, x, y, a, b}:
      Nat.add(Exp.budget(x), Nat.add(Exp.budget(y), Nat.add(6n, Nat.max(Exp.budget(a), Exp.budget(b)))))

def add.budget3(x: Nt.Exp, y: Nt.Exp, a: Nt.Exp, b: Nt.Exp) -> Nat:
  Nat.add(Exp.budget(x), Nat.add(Exp.budget(y), Nat.add(6n, Nat.max(Exp.budget(a), Exp.budget(b)))))


def add.budget2(x: Nt.Exp, y: Nt.Exp) -> Nat:
  Nat.add(Exp.budget(x), Nat.add(Exp.budget(y), 2n))


def add.budget(x: Nt.Exp, y: Nt.Exp) -> Nat:
  Nat.add(Exp.budget(x), Nat.add(Exp.budget(y), 4n))


def count.is.len1(n: Nat, +x: Cd.Ref) -> {List.length(&2, Cd.Step, Cd.Count.is(n, x)) == 1n : Nat}:
  match n:
    case 0n: {==}
    case 1n++p: By.bool(Nat.is_lt(p, 15n), b => {List.length(&2, Cd.Step, Bool.pick(List<&2, Cd.Step>, b, [Cd.Step.need{Ma.Op.high{}, x, Cd.Const(47, U32.or(32, U32.from_nat(1n+p)))}], Cd.Never(x))) == 1n : Nat}, {==}, {==})

def special.is.le1(s: Nt.Special, +x: Cd.Ref) -> Li.Le(List.length(&2, Cd.Step, Cd.Special.is(s, x)), 1n):
  match s:
    case Nt.Special.zero{}: {==}
    case Nt.Special.succ{}: {==}
    case Nt.Special.wnil{}: {==}
    case Nt.Special.wcon{}: {==}
    case Nt.Special.u32{}: {==}
    case Nt.Special.none{}: {==}

def double.le4(n: Nat, h: Li.Le(n, 2n)) -> Li.Le(Nat.double(n), 4n):
  match n h:
    case 0n _: {==}
    case 1n _: {==}
    case 2n _: {==}
    case 3n++p hf: K.ff(Li.Le(Nat.double(3n+p), 4n), hf)

def test.steps.budget(+o: Nt.Test, +x: Cd.Ref, +y: Cd.Ref) -> Li.Le(Nat.double(List.length(&2, Cd.Step, Cd.Test.steps(o, x, y))), 4n):
  double.le4(List.length(&2, Cd.Step, Cd.Test.steps(o, x, y)), {\{Nt.Test.eq: {==}; \{Nt.Test.lt: {==}; \{Nt.Test.is_ctor: {==}; \{Nt.Test.ctor: +k => (+p = Te.is.of(k, x); +c : List<&2, Cd.Step> = [Te.need.kind(x, k)]; %Equal.sym(Nat, List.length(&2, Cd.Step, List.append(&2, Cd.Step, p, c)), Nat.add(List.length(&2, Cd.Step, p), 1n), K.len.app(Cd.Step, p, c)) : Li.Le(_, 2n); Li.le([List.length(&2, Cd.Step, p)], [Li.F{Li.V{0n}, Li.C{1n}}], Li.P{Li.V{0n}, Li.C{1n}}, Li.C{2n}, (special.is.le1(Nt.Special.of(k), x), {==}))); \{Nt.Test.count: k => +n => (+t2 = count.is.len1(n, x); (-t1 = List.length(&2, Cd.Step, Cd.Count.is(n, x)); {\{Nt.Special.none: (%Equal.sym(Nat, t1, 1n, t2) : Li.Le(_, 2n); {==}); \{Nt.Special.zero: (%Equal.sym(Nat, t1, 1n, t2) : Li.Le(1n+_, 2n); {==}); \{Nt.Special.succ: (%Equal.sym(Nat, t1, 1n, t2) : Li.Le(1n+_, 2n); {==}); \{Nt.Special.wnil: (%Equal.sym(Nat, t1, 1n, t2) : Li.Le(1n+_, 2n); {==}); \{Nt.Special.wcon: (%Equal.sym(Nat, t1, 1n, t2) : Li.Le(1n+_, 2n); {==}); \{Nt.Special.u32: (%Equal.sym(Nat, t1, 1n, t2) : Li.Le(1n+_, 2n); {==}); \{}}}}}}} : @s2: Nt.Special -> Li.Le(List.length(&2, Cd.Step, Cd.Fields.is(s2, n, x)), 2n)}(Nt.Special.of(k)))); \{Nt.Test.exact: +k => +n => (+p3 = Bool.pick(List<&2, Cd.Step>, Te.is_eq.of(k, n), Te.is.of(k, x), Nil{}); +c2 = Cd.Cell.is(n, k, x); %Equal.sym(Nat, List.length(&2, Cd.Step, List.append(&2, Cd.Step, p3, c2)), Nat.add(List.length(&2, Cd.Step, p3), List.length(&2, Cd.Step, c2)), K.len.app(Cd.Step, p3, c2)) : Li.Le(_, 2n); %Equal.sym(Nat, List.length(&2, Cd.Step, c2), 1n, By.nat(n, n2 => {List.length(&2, Cd.Step, Cd.Cell.is(n2, k, x)) == 1n : Nat}, {==}, +p2 => By.bool(Nat.is_lt(p2, 15n), b => {List.length(&2, Cd.Step, Bool.pick(List<&2, Cd.Step>, b, [Te.need.high(x, k, p2)], Cd.Never(x))) == 1n : Nat}, {==}, {==}))) : Li.Le(Nat.add(List.length(&2, Cd.Step, p3), _), 2n); +hp = By.bool(Te.is_eq.of(k, n), b2 => Li.Le(List.length(&2, Cd.Step, Bool.pick(List<&2, Cd.Step>, b2, Te.is.of(k, x), Nil{})), 1n), special.is.le1(Nt.Special.of(k), x), {==}); Li.le([List.length(&2, Cd.Step, p3)], [Li.F{Li.V{0n}, Li.C{1n}}], Li.P{Li.V{0n}, Li.C{1n}}, Li.C{2n}, (hp, {==}))); \{Nt.Test.is_pair: {==}; \{Nt.Test.pair: _ => {==}; \{Nt.Test.live: {==}; \{Nt.Test.fun: {==}; \{Nt.Test.exp: {==}; \{Nt.Test.is_lab: {==}; \{Nt.Test.lab: _ => {==}; \{Nt.Test.same: {==}; \{Nt.Test.rfl: {==}; \{Nt.Test.nil: {==}; \{Nt.Test.con: {==}; \{Nt.Test.none: {==}; \{Nt.Test.small: {==}; \{Nt.Test.bits: {==}; \{Nt.Test.num: _ => {==}; \{Nt.Test.rel: \{Nt.Rel.eq: {==}; \{Nt.Rel.lt: {==}; \{Nt.Rel.bit: {==}; \{}}}}; \{Nt.Test.ptr: {==}; \{Nt.Test.data: {==}; \{Nt.Test.fwd: {==}; \{Nt.Test.arr: {==}; \{Nt.Test.unique: {==}; \{}}}}}}}}}}}}}}}}}}}}}}}}}}}} : @o2: Nt.Test -> Li.Le(List.length(&2, Cd.Step, Cd.Test.steps(o2, x, y)), 2n)}(o))

# Operand compatibility for Exp.ok2
def compat.ok2(ok: Bool, +xr: Cd.Ref, +yr: Cd.Ref, +n: Re.Nums, +m: Mm.Buffers, +fp: Nat,
  +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +eok: {Cd.Ref.leaves(xr) == ok : Bool},
  +hy: Bool.pick(Data, ok, Unit, K.Yes(Cd.Ref.leaves(yr))),
  rmx: RefMatch(xr, n, m, fp, xl, xh), rmy: RefMatch(yr, n, m, fp, yl, yh)) -> Compat(xr, yr):
  match ok eok hy:
    case True{} eok0 _:
      compat.leaves.l(xr, yr, n, m, fp, yl, yh, eok0, rmy)
    case False{} _ hy0:
      compat.leaves.r(xr, yr, n, m, fp, xl, xh, hy0, rmx)

# NeedRes: result of executing Cd.Exp.need(e, ok, t, r)
def NeedRes(+e: Nt.Exp, +ok: Bool, +t: Nat, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +ew: Nt.Wd, +budget: Nat, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32) -> Data:
  +rf = Cd.Exp.ref(e, ok, t)
  +u = Cd.Exp.next(e, ok, t)
  +o = Cd.Exp.need(e, ok, t, r)
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  Sigma<&2, &2, Nat, k =>
  Sigma<&2, &2, Mm.Buffers, m1 =>
  Sigma<&2, &2, U32, kc1 =>
  Sigma<&2, &2, U32, el =>
  Sigma<&2, &2, U32, eh =>
    K.P2(L.Le(k, budget),
      K.P2(Bl.Same3(m, m1),
        K.P2(SameMem(sp, top, bank, m, m1),
          K.P2(SameRegs(m, m1),
            K.P2(KeepBelow(t, m, m1, fp),
              K.P2(Sp.Inv(n, top, two, s, vs, cs, bank, m1),
                K.P2(Re.Is(n, ew, el, eh),
                  K.P2(RefMatch(rf, n, m1, fp, el, eh),
                    K.P2(RefBound(rf, u),
                      K.P2(NotAny(rf),
                        K.P2(Bool.pick(Data, ok, Unit, K.Yes(Cd.Ref.leaves(rf))),
                          K.P2(Li.Le(t, u),
                            K.P2(Li.Le(u, top),
                              K.P2(Li.Le(Out.top(r), top),
                                K.P2(Bl.Block(Out.xs(r), n, m1, JumpTarget.count(pc, o, r), kc1),
                                  Aw.At(Md.Steps(k, c, most), m1, JumpTarget.count(pc, o, r),
                                    U32.from_nat(fp), Fr.of4.of2(sp, top, bank), U32.from_nat(sp), two, acc, gs, xs, qs))))))))))))))))>>>>>

def need.of_put.none.pack(+e: Nt.Exp, +ok: Bool, +t: Nat, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +ew: Nt.Wd, +budget: Nat, +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +pc: U32, +kc1: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk: L.Le(k, budget), +s3: Bl.Same3(m, m1), +s1: SameMem(List.length(&2, Fr.Saved, cs), top, bank, m, m1), +sr: SameRegs(m, m1),
  +kb: KeepBelow(t, m, m1, Fr.fp.of2(cs, top, bank)),
  +ht1: Li.Le(1n+t, top), +htop_r: Li.Le(Out.top(r), top),
  +ep: {Cd.Exp.place(e, ok) == None{} : Maybe<&2, Cd.Ref>},
  hi1: Sp.Inv(n, top, two, s, vs, cs, bank, m1),
  hbr1: Bl.Block(Out.xs(r), n, m1, JumpTarget(pc, Cd.Out.count(Cd.Exp.put(e, t, t, r)), Cd.Out.count(r)), kc1),
  at1: Aw.At(Md.Steps(k, c, most), m1, JumpTarget(pc, Cd.Out.count(Cd.Exp.put(e, t, t, r)), Cd.Out.count(r)), Fr.of9.of2(cs, top, bank), Fr.of2.of2(cs, top, bank), Fr.from_nat.of3(cs), two, acc, gs, xs, qs),
  hhas: St.Has(n, ew, m1, 0, Nat.add(t, Fr.fp.of2(cs, top, bank)))) ->
  NeedRes(e, ok, t, r, n, top, two, s, vs, cs, bank, ew, budget, c, m, pc, acc, gs, xs, qs, most):
  (+el, h1) = hhas
  (+eh, +h2) = h1
  +t2: Cd.Ref = Cd.Ref.local{t}
  -t1 = Cd.Exp.put(e, t, t, r)
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  -t3 = W.Holds(m1, 0, St.At(Nat.add(t, fp)), el, eh)
  +rew = K.p2.fst(Re.Is(n, ew, el, eh), t3, h2)
  +hholds = K.p2.snd(Re.Is(n, ew, el, eh), t3, h2)
  +erf : {Cd.Exp.ref(e, ok, t) == t2 : Cd.Ref} = (%Equal.sym(Maybe<&2, Cd.Ref>, Cd.Exp.place(e, ok), None{}, ep) : {Maybe.default(&2, Cd.Ref, _, t2) == t2 : Cd.Ref}; {==})
  +eu : {Cd.Exp.next(e, ok, t) == 1n+t : Nat} = (%Equal.sym(Maybe<&2, Cd.Ref>, Cd.Exp.place(e, ok), None{}, ep) : {Bool.pick(Nat, Maybe.is_some(&2, Cd.Ref, _), t, 1n+t) == 1n+t : Nat}; {==})
  +eo : {Cd.Exp.need(e, ok, t, r) == t1 : Cd.Out} = (%Equal.sym(Maybe<&2, Cd.Ref>, Cd.Exp.place(e, ok), None{}, ep) : {Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, _), r, t1) == t1 : Cd.Out}; {==})
  +erf_s = Equal.sym(Cd.Ref, Cd.Exp.ref(e, ok, t), t2, erf)
  +eu_s = Equal.sym(Nat, Cd.Exp.next(e, ok, t), 1n+t, eu)
  +eo_s = Equal.sym(Cd.Out, Cd.Exp.need(e, ok, t, r), t1, eo)
  (k, (m1, (kc1, (el, (eh,
    (hk, (s3, (s1, (sr, (kb, (hi1, (rew,
      ((%erf_s : RefMatch(_, n, m1, fp, el, eh); hholds),
       ((%erf_s : RefBound(_, Cd.Exp.next(e, ok, t)); %eu_s : RefBound(t2, _); K.le.refl(1n+t)),
        ((%erf_s : NotAny(_); Unit{}),
         ((%erf_s : Bool.pick(Data, ok, Unit, K.Yes(Cd.Ref.leaves(_))); pick.leaves.true(ok, t2, {==})),
          ((%eu_s : Li.Le(t, _); Li.le([t], [], Li.V{0n}, Li.P{Li.C{1n}, Li.V{0n}}, {==})),
           ((%eu_s : Li.Le(_, top); ht1),
            (htop_r,
             ((%eo_s : Bl.Block(Out.xs(r), n, m1, JumpTarget(pc, Cd.Out.count(_), Cd.Out.count(r)), kc1); hbr1),
              (%eo_s : Aw.At(Md.Steps(k, c, most), m1, JumpTarget(pc, Cd.Out.count(_), Cd.Out.count(r)), U32.from_nat(fp), Fr.of4.of2(sp, top, bank), U32.from_nat(sp), two, acc, gs, xs, qs); at1)))))))))))))))))))))

def need.of_put.go(mp: Maybe<&2, Cd.Ref>, +e: Nt.Exp, +ok: Bool, +t: Nat, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32,
  +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +oks: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +ew: Nt.Wd, +budget: Nat, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +mgs: List<&2, Maybe<&2, Nat>>, +mxs: Md.Bytes(), +mqs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, gs), 8n),
  +hvs_t: Li.Le(List.length(&2, Nt.Wd, vs), t),
  +ht_top: Li.Le(t, top),
  +htop_o: Li.Le(Out.top(Cd.Exp.need(e, ok, t, r)), top),
  +hok: ExpOk(e, n),
  +ev: {Nt.Exp.run(e, vs, ws, gs, pg) == Some{ew} : Maybe<&2, Nt.Wd>},
  +ep: {Cd.Exp.place(e, ok) == mp : Maybe<&2, Cd.Ref>},
  +hi: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, m),
  hb: Bl.Block(Out.xs(Cd.Exp.need(e, ok, t, r)), n, m, pc, kc),
  at: Fr.at.Fp(c, m, pc, cs, top, bank, two, acc, mgs, mxs, mqs),
  fput: {Cd.Exp.place(e, ok) == None{} : Maybe<&2, Cd.Ref>} ->
    Li.Le(top.put(e, t, r), top) ->
    Bl.Block(Out.xs(Cd.Exp.put(e, t, t, r)), n, m, pc, kc) ->
    PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, ew, t, t, r, Cd.Exp.put(e, t, t, r), budget, c, m, pc, acc, mgs, mxs, mqs, most)) ->
  NeedRes(e, ok, t, r, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, ew, budget, c, m, pc, acc, mgs, mxs, mqs, most):
  match mp ep:
    case Some{+rf} +ep0:
      -t7 = Cd.Exp.need(e, ok, t, r)
      -t6 = Cd.Exp.place(e, ok)
      +t5 = Cd.Out.count(r)
      -t3 = Bool.pick(Data, ok, Unit, K.Yes(Cd.Ref.leaves(rf)))
      -t1 = K.P2(NotAny(rf), t3)
      -t2 = K.P2(RefBound.of2(rf, vs), t1)
      +eo : {t7 == r : Cd.Out} = (%Equal.sym(Maybe<&2, Cd.Ref>, t6, mp, ep0) : {Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, _), r, Cd.Exp.put(e, t, t, r)) == r : Cd.Out}; {==})
      +htop_r : Li.Le(Out.top(r), top) = (%eo : Li.Le(Out.top(_), top); htop_o)
      +hbr : Bl.Block(Out.xs(r), n, m, pc, kc) = (%eo : Bl.Block(Out.xs(_), n, m, pc, kc); hb)
      {\{Tuple: +el => \{Tuple: +eh => +p2 => (+sp = List.length(&2, Fr.Saved, cs); +fp = Fr.Fp(sp, top, bank); -t4 = RefMatch(rf, n, m, fp, el, eh); +rew = K.p2.fst(Re.Is(n, ew, el, eh), K.P2(t4, t2), p2); +p3 = K.p2.snd(Re.Is(n, ew, el, eh), K.P2(t4, t2), p2); +rm = K.p2.fst(t4, t2, p3); +p4 = K.p2.snd(t4, t2, p3); +rb_vs = K.p2.fst(RefBound.of2(rf, vs), t1, p4); +p5 = K.p2.snd(RefBound.of2(rf, vs), t1, p4); +na = K.p2.fst(NotAny(rf), t3, p5); +hlv = K.p2.snd(NotAny(rf), t3, p5); +rb_t = ref_bound.mono(rf, List.length(&2, Nt.Wd, vs), t, hvs_t, rb_vs); +ej = jump.refl(pc, t5); +erf : {Cd.Exp.ref(e, ok, t) == rf : Cd.Ref} = (%Equal.sym(Maybe<&2, Cd.Ref>, t6, Some{rf}, ep0) : {Maybe.default(&2, Cd.Ref, _, Cd.Ref.local{t}) == rf : Cd.Ref}; {==}); +eu : {Cd.Exp.next(e, ok, t) == t : Nat} = (%Equal.sym(Maybe<&2, Cd.Ref>, t6, Some{rf}, ep0) : {Bool.pick(Nat, Maybe.is_some(&2, Cd.Ref, _), t, 1n+t) == t : Nat}; {==}); +eo2 : {t7 == r : Cd.Out} = (%Equal.sym(Maybe<&2, Cd.Ref>, t6, Some{rf}, ep0) : {Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, _), r, Cd.Exp.put(e, t, t, r)) == r : Cd.Out}; {==}); +erf_s = Equal.sym(Cd.Ref, Cd.Exp.ref(e, ok, t), rf, erf); +eu_s = Equal.sym(Nat, Cd.Exp.next(e, ok, t), t, eu); +eo_s = Equal.sym(Cd.Out, t7, r, eo2); (0n, (m, (kc, (el, (eh, (K.le.of_zero(budget), ({==}, (same_mem.refl(sp, top, bank, m), (same_regs.refl(m), (keep.refl(t, m, fp), (hi, (rew, ((%erf_s : RefMatch(_, n, m, fp, el, eh); rm), ((%erf_s : RefBound(_, Cd.Exp.next(e, ok, t)); %eu_s : RefBound(rf, _); rb_t), ((%erf_s : NotAny(_); na), ((%erf_s : Bool.pick(Data, ok, Unit, K.Yes(Cd.Ref.leaves(_))); hlv), ((%eu_s : Li.Le(t, _); K.le.refl(t)), ((%eu_s : Li.Le(_, top); ht_top), (htop_r, ((%eo_s : Bl.Block(Out.xs(r), n, m, JumpTarget(pc, Cd.Out.count(_), t5), kc); %Equal.sym(U32, JumpTarget(pc, t5, t5), pc, ej) : Bl.Block(Out.xs(r), n, m, _, kc); hbr), (%eo_s : Aw.At(c, m, JumpTarget(pc, Cd.Out.count(_), t5), U32.from_nat(fp), Fr.of4.of2(sp, top, bank), U32.from_nat(sp), two, acc, mgs, mxs, mqs); %Equal.sym(U32, JumpTarget(pc, t5, t5), pc, ej) : Aw.At(c, m, _, U32.from_nat(fp), Fr.of4.of2(sp, top, bank), U32.from_nat(sp), two, acc, mgs, mxs, mqs); at)))))))))))))))))))))); \{}}; \{}} : @pm2: Sigma<&2, &2, U32, lo => Sigma<&2, &2, U32, hi0 => K.P2(Re.Is(n, ew, lo, hi0), K.P2(RefMatch(rf, n, m, Fr.fp.of2(cs, top, bank), lo, hi0), t2))>> -> NeedRes(e, ok, t, r, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, ew, budget, c, m, pc, acc, mgs, mxs, mqs, most)}(exp.place.match(e, ok, rf, ew, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, m, hgs, hok, ep0, ev, hi))
    case None{} ep0:
      +t9: Nt.State = Nt.State{ws, gs, pg, cap, oks}
      -t8 = Cd.Exp.put(e, t, t, r)
      +eo : {Cd.Exp.need(e, ok, t, r) == t8 : Cd.Out} = (%Equal.sym(Maybe<&2, Cd.Ref>, Cd.Exp.place(e, ok), mp, ep0) : {Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, _), r, t8) == t8 : Cd.Out}; {==})
      +htop_p : Li.Le(top.put(e, t, r), top) = (%eo : Li.Le(Out.top(_), top); htop_o)
      +hbp : Bl.Block(Out.xs(t8), n, m, pc, kc) = (%eo : Bl.Block(Out.xs(_), n, m, pc, kc); hb)
      {\{Tuple: k => \{Tuple: +m1 => \{Tuple: kc1 => \{Tuple: hk => \{Tuple: s3 => \{Tuple: s1 => \{Tuple: sr => \{Tuple: ko => \{Tuple: hi1 => \{Tuple: hhas => \{Tuple: hbr1 => at1 => (+fp2 = Fr.fp.of2(cs, top, bank); +ot = out.top.exp(e, t, t, r); +ht1 = K.le.trans(1n+t, top.put(e, t, r), top, K.p2.fst(Li.Le(1n+t, top.put(e, t, r)), Li.Le(Out.top(r), top.put(e, t, r)), ot), htop_p); +htop_r2 = K.le.trans(Out.top(r), top.put(e, t, r), top, K.p2.snd(Li.Le(1n+t, top.put(e, t, r)), Li.Le(Out.top(r), top.put(e, t, r)), ot), htop_p); need.of_put.none.pack(e, ok, t, r, n, top, two, t9, vs, cs, bank, ew, budget, c, k, m, m1, pc, kc1, acc, mgs, mxs, mqs, most, hk, s3, s1, sr, keep.other.to.below(t, t, m, m1, fp2, K.le.refl(t), ko), ht1, htop_r2, ep0, hi1, hbr1, at1, hhas)); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @pr2: PutRes(n, top, two, t9, vs, cs, bank, ew, t, t, r, t8, budget, c, m, pc, acc, mgs, mxs, mqs, most) -> NeedRes(e, ok, t, r, n, top, two, t9, vs, cs, bank, ew, budget, c, m, pc, acc, mgs, mxs, mqs, most)}(fput(ep0)(htop_p)(hbp))

def need.of_put(+e: Nt.Exp, +ok: Bool, +t: Nat, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32,
  +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +oks: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +ew: Nt.Wd, +budget: Nat, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +mgs: List<&2, Maybe<&2, Nat>>, +mxs: Md.Bytes(), +mqs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, gs), 8n),
  +hvs_t: Li.Le(List.length(&2, Nt.Wd, vs), t),
  +ht_top: Li.Le(t, top),
  +htop_o: Li.Le(Out.top(Cd.Exp.need(e, ok, t, r)), top),
  +hok: ExpOk(e, n),
  +ev: {Nt.Exp.run(e, vs, ws, gs, pg) == Some{ew} : Maybe<&2, Nt.Wd>},
  hi: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, m),
  hb: Bl.Block(Out.xs(Cd.Exp.need(e, ok, t, r)), n, m, pc, kc),
  at: Fr.at.Fp(c, m, pc, cs, top, bank, two, acc, mgs, mxs, mqs),
  fput: {Cd.Exp.place(e, ok) == None{} : Maybe<&2, Cd.Ref>} ->
    Li.Le(top.put(e, t, r), top) ->
    Bl.Block(Out.xs(Cd.Exp.put(e, t, t, r)), n, m, pc, kc) ->
    PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, ew, t, t, r, Cd.Exp.put(e, t, t, r), budget, c, m, pc, acc, mgs, mxs, mqs, most)) ->
  NeedRes(e, ok, t, r, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, ew, budget, c, m, pc, acc, mgs, mxs, mqs, most):
  need.of_put.go(Cd.Exp.place(e, ok), e, ok, t, r, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, ew, budget, c, m, pc, kc, acc, mgs, mxs, mqs, most,
    hgs, hvs_t, ht_top, htop_o, hok, ev, {==}, hi, hb, at, fput)

# Sequence a NeedRes(e, ok, t, p) with a PutRes(..., d, t_out, r, p) where t_out <= t
def need.seq.put(+e: Nt.Exp, +ok: Bool, +t: Nat, +t_out: Nat, +d: Nat, +p: Cd.Out, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +ew: Nt.Wd, +w: Nt.Wd, +b1: Nat, +b2: Nat,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hle_out: Li.Le(t_out, t),
  nr: NeedRes(e, ok, t, p, n, top, two, s, vs, cs, bank, ew, b1, c, m, pc, acc, gs, xs, qs, most),
  f2: @+k1: Nat -> @+m1: Mm.Buffers -> @+kc1: U32 -> @+el: U32 -> @+eh: U32 ->
    Bl.Same3(m, m1) -> Same1(m, m1) -> SameRegs(m, m1) ->
    KeepBelow(t, m, m1, Fr.fp.of2(cs, top, bank)) ->
    Sp.Inv(n, top, two, s, vs, cs, bank, m1) ->
    Re.Is(n, ew, el, eh) ->
    RefMatch(Cd.Exp.ref(e, ok, t), n, m1, Fr.fp.of2(cs, top, bank), el, eh) ->
    RefBound(Cd.Exp.ref(e, ok, t), Cd.Exp.next(e, ok, t)) ->
    NotAny(Cd.Exp.ref(e, ok, t)) ->
    Bool.pick(Data, ok, Unit, K.Yes(Cd.Ref.leaves(Cd.Exp.ref(e, ok, t)))) ->
    Li.Le(t, Cd.Exp.next(e, ok, t)) ->
    Li.Le(Cd.Exp.next(e, ok, t), top) ->
    Li.Le(Out.top(p), top) ->
    Bl.Block(Out.xs(p), n, m1, JumpTarget(pc, Cd.Out.count(Cd.Exp.need(e, ok, t, p)), Cd.Out.count(p)), kc1) ->
    Aw.At(Md.Steps(k1, c, most), m1, JumpTarget(pc, Cd.Out.count(Cd.Exp.need(e, ok, t, p)), Cd.Out.count(p)),
      Fr.of9.of2(cs, top, bank), Fr.of2.of2(cs, top, bank), Fr.from_nat.of3(cs), two, acc, gs, xs, qs) ->
    PutRes(n, top, two, s, vs, cs, bank, w, d, t_out, r, p, b2, Md.Steps(k1, c, most), m1, JumpTarget(pc, Cd.Out.count(Cd.Exp.need(e, ok, t, p)), Cd.Out.count(p)), acc, gs, xs, qs, most)) ->
  PutRes(n, top, two, s, vs, cs, bank, w, d, t_out, r, Cd.Exp.need(e, ok, t, p), Nat.add(b1, b2), c, m, pc, acc, gs, xs, qs, most):
  (+k1, n1) = nr
  (+m1, n2) = n1
  (+kc1, n3) = n2
  (+el, n4) = n3
  (+eh, n5) = n4
  (+hk1, n6) = n5
  (+s3_1, n7) = n6
  (+s1_1, n8) = n7
  (+sr_1, n9) = n8
  (+kb_1, n10) = n9
  (hi1, n11) = n10
  (rew, n12) = n11
  (rm, n13) = n12
  (rb, n14) = n13
  (na, n15) = n14
  (hlv, n16) = n15
  (htu, n17) = n16
  (hutop, n18) = n17
  (htop_p, n19) = n18
  (hbp1, at1) = n19
  +fp = Fr.fp.of2(cs, top, bank)
  +ko1 = keep.below.to.other(t_out, d, m, m1, fp, keep.below.mono(t_out, t, m, m1, fp, hle_out, kb_1))
  put_exact.seq.put.of(n, top, two, s, vs, cs, bank, w, d, t_out, p, r, Cd.Exp.need(e, ok, t, p), b1, b2, c, k1, m, m1, pc, acc, gs, xs, qs, most,
    hk1, s3_1, s1_1, sr_1, ko1,
    f2(k1)(m1)(kc1)(el)(eh)(s3_1)(same_mem.s1(List.length(&2, Fr.Saved, cs), top, bank, m, m1, s1_1))(sr_1)(kb_1)(hi1)(rew)(rm)(rb)(na)(hlv)(htu)(hutop)(htop_p)(hbp1)(at1))

# Inversion lemmas for Nt.Exp.*.run == Some{w}
def exp.load.some(mw: Maybe<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +pg: Nat, +i: Nat, +w: Nt.Wd,
  h: {Nt.Exp.load.run(ws, pg, mw, i) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  Sigma<&2, &2, Nt.Wd, xw => K.P2({mw == Some{xw} : Maybe<&2, Nt.Wd>}, {Nt.Mem.load(ws, pg, xw, i) == Some{w} : Maybe<&2, Nt.Wd>})>:
  match mw h:
    case Some{+xw} h0: (xw, ({==}, h0))
    case None{} h0: K.none.some(Nt.Wd, Sigma<&2, &2, Nt.Wd, xw => K.P2({None{} == Some{xw} : Maybe<&2, Nt.Wd>}, {Nt.Mem.load(ws, pg, xw, i) == Some{w} : Maybe<&2, Nt.Wd>})>, w, h0)

def exp.field.some(mw: Maybe<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +pg: Nat, +k: Re.Bs(), +i: Nat, +w: Nt.Wd,
  h: {Nt.Exp.field.run(ws, pg, k, mw, i) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  Sigma<&2, &2, Nt.Wd, xw => K.P2({mw == Some{xw} : Maybe<&2, Nt.Wd>}, {Nt.Exp.field.run(ws, pg, k, Some{xw}, i) == Some{w} : Maybe<&2, Nt.Wd>})>:
  match mw h:
    case Some{+xw} h0: (xw, ({==}, h0))
    case None{} h0: K.none.some(Nt.Wd, Sigma<&2, &2, Nt.Wd, xw => K.P2({None{} == Some{xw} : Maybe<&2, Nt.Wd>}, {Nt.Exp.field.run(ws, pg, k, Some{xw}, i) == Some{w} : Maybe<&2, Nt.Wd>})>, w, h0)

def exp.byte.some(mx: Maybe<&2, Nt.Wd>, my: Maybe<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +pg: Nat, +w: Nt.Wd,
  h: {Nt.Exp.byte.run(ws, pg, mx, my) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  Sigma<&2, &2, Nt.Wd, xw => Sigma<&2, &2, Nt.Wd, yw =>
    K.P2({mx == Some{xw} : Maybe<&2, Nt.Wd>}, K.P2({my == Some{yw} : Maybe<&2, Nt.Wd>}, {Nt.Exp.byte.run(ws, pg, Some{xw}, Some{yw}) == Some{w} : Maybe<&2, Nt.Wd>}))>>:
  match mx my h:
    case Some{+xw} Some{+yw} h0: (xw, (yw, ({==}, ({==}, h0))))
    case Some{+xw} None{} h0:
      K.none.some(Nt.Wd, Sigma<&2, &2, Nt.Wd, xw0 => Sigma<&2, &2, Nt.Wd, yw0 => K.P2({mx == Some{xw0} : Maybe<&2, Nt.Wd>}, K.P2({my == Some{yw0} : Maybe<&2, Nt.Wd>}, {Nt.Exp.byte.run(ws, pg, Some{xw0}, Some{yw0}) == Some{w} : Maybe<&2, Nt.Wd>}))>>, w,
        (%h0 : {my == _ : Maybe<&2, Nt.Wd>}; Equal.sym(Maybe<&2, Nt.Wd>, Nt.Exp.byte.run(ws, pg, mx, my), my, {\{Nt.Wd.ptr: _ => _ => _ => _ => {==}; \{Nt.Wd.ctor: _ => {==}; \{Nt.Wd.odd: _ => {==}; \{Nt.Wd.lab: _ => {==}; \{Nt.Wd.rfl: {==}; \{Nt.Wd.opq: {==}; \{Nt.Wd.nil: {==}; \{Nt.Wd.nat: _ => {==}; \{Nt.Wd.word: _ => _ => {==}; \{Nt.Wd.u32: _ => {==}; \{Nt.Wd.fun: _ => {==}; \{Nt.Wd.exp: _ => {==}; \{Nt.Wd.none: {==}; \{Nt.Wd.hdr: _ => _ => {==}; \{Nt.Wd.fwd: _ => {==}; \{Nt.Wd.adr: _ => {==}; \{Nt.Wd.num: _ => {==}; \{Nt.Wd.arr: _ => _ => _ => _ => {==}; \{Nt.Wd.flat: _ => _ => {==}; \{Nt.Wd.slot: _ => _ => {==}; \{Nt.Wd.raw: _ => {==}; \{}}}}}}}}}}}}}}}}}}}}}} : @xw2: Nt.Wd -> {Nt.Exp.byte.run(ws, pg, Some{xw2}, None{}) == None{} : Maybe<&2, Nt.Wd>}}(xw))))
    case None{} _ h0: K.none.some(Nt.Wd, Sigma<&2, &2, Nt.Wd, xw0 => Sigma<&2, &2, Nt.Wd, yw0 => K.P2({None{} == Some{xw0} : Maybe<&2, Nt.Wd>}, K.P2({my == Some{yw0} : Maybe<&2, Nt.Wd>}, {Nt.Exp.byte.run(ws, pg, Some{xw0}, Some{yw0}) == Some{w} : Maybe<&2, Nt.Wd>}))>>, w, h0)

def exp.op.some(+o: Nt.Op, mx: Maybe<&2, Nt.Wd>, my: Maybe<&2, Nt.Wd>, +w: Nt.Wd,
  h: {Nt.Exp.op.run(o, mx, my) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  Sigma<&2, &2, Nt.Wd, xw => Sigma<&2, &2, Nt.Wd, yw =>
    K.P2({mx == Some{xw} : Maybe<&2, Nt.Wd>}, K.P2({my == Some{yw} : Maybe<&2, Nt.Wd>}, {Nt.Op.run(o, xw, yw) == Some{w} : Maybe<&2, Nt.Wd>}))>>:
  match mx my h:
    case Some{+xw} Some{+yw} h0: (xw, (yw, ({==}, ({==}, h0))))
    case Some{+xw} None{} h0: K.none.some(Nt.Wd, Sigma<&2, &2, Nt.Wd, xw0 => Sigma<&2, &2, Nt.Wd, yw0 => K.P2({Some{xw} == Some{xw0} : Maybe<&2, Nt.Wd>}, K.P2({None{} == Some{yw0} : Maybe<&2, Nt.Wd>}, {Nt.Op.run(o, xw0, yw0) == Some{w} : Maybe<&2, Nt.Wd>}))>>, w, h0)
    case None{} _ h0: K.none.some(Nt.Wd, Sigma<&2, &2, Nt.Wd, xw0 => Sigma<&2, &2, Nt.Wd, yw0 => K.P2({None{} == Some{xw0} : Maybe<&2, Nt.Wd>}, K.P2({my == Some{yw0} : Maybe<&2, Nt.Wd>}, {Nt.Op.run(o, xw0, yw0) == Some{w} : Maybe<&2, Nt.Wd>}))>>, w, h0)

def exp.if.some(+o: Nt.Test, mx: Maybe<&2, Nt.Wd>, my: Maybe<&2, Nt.Wd>, +ma: Maybe<&2, Nt.Wd>, +mb: Maybe<&2, Nt.Wd>, +w: Nt.Wd,
  h: {Nt.Exp.if.run(Nt.Exp.test.run(o, mx, my), ma, mb) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  Sigma<&2, &2, Nt.Wd, xw => Sigma<&2, &2, Nt.Wd, yw => Sigma<&2, &2, Bool, res =>
    K.P2({mx == Some{xw} : Maybe<&2, Nt.Wd>}, K.P2({my == Some{yw} : Maybe<&2, Nt.Wd>}, K.P2({Nt.Test.run(o, xw, yw) == Some{res} : Maybe<&2, Bool>}, {Bool.pick(Maybe<&2, Nt.Wd>, res, ma, mb) == Some{w} : Maybe<&2, Nt.Wd>})))>>>:
  match mx my h:
    case Some{+xw} Some{+yw} h0:
      +st = {\{Some: \{True: h02 => (True{}, ({==}, h02)); \{False: h02 => (False{}, ({==}, h02)); \{}}}; \{None: h02 => K.none.some(Nt.Wd, Sigma<&2, &2, Bool, res2 => K.P2({None{} == Some{res2} : Maybe<&2, Bool>}, {Bool.pick(Maybe<&2, Nt.Wd>, res2, ma, mb) == Some{w} : Maybe<&2, Nt.Wd>})>, w, h02); \{}}} : @mt2: Maybe<&2, Bool> -> @h2: {Nt.Exp.if.run(mt2, ma, mb) == Some{w} : Maybe<&2, Nt.Wd>} -> Sigma<&2, &2, Bool, res3 => K.P2({mt2 == Some{res3} : Maybe<&2, Bool>}, {Bool.pick(Maybe<&2, Nt.Wd>, res3, ma, mb) == Some{w} : Maybe<&2, Nt.Wd>})>}(Nt.Test.run(o, xw, yw), h0)
      {\{Tuple: res4 => s1 => (xw, (yw, (res4, ({==}, ({==}, s1))))); \{}} : @st2: Sigma<&2, &2, Bool, res5 => K.P2({Nt.Test.run(o, xw, yw) == Some{res5} : Maybe<&2, Bool>}, {Bool.pick(Maybe<&2, Nt.Wd>, res5, ma, mb) == Some{w} : Maybe<&2, Nt.Wd>})> -> Sigma<&2, &2, Nt.Wd, xw03 => Sigma<&2, &2, Nt.Wd, yw03 => Sigma<&2, &2, Bool, res5 => K.P2({Some{xw} == Some{xw03} : Maybe<&2, Nt.Wd>}, K.P2({Some{yw} == Some{yw03} : Maybe<&2, Nt.Wd>}, K.P2({Nt.Test.run(o, xw03, yw03) == Some{res5} : Maybe<&2, Bool>}, {Bool.pick(Maybe<&2, Nt.Wd>, res5, ma, mb) == Some{w} : Maybe<&2, Nt.Wd>})))>>>}(st)
    case Some{+xw} None{} h0:
      K.none.some(Nt.Wd, Sigma<&2, &2, Nt.Wd, xw0 => Sigma<&2, &2, Nt.Wd, yw0 => Sigma<&2, &2, Bool, res => K.P2({mx == Some{xw0} : Maybe<&2, Nt.Wd>}, K.P2({my == Some{yw0} : Maybe<&2, Nt.Wd>}, K.P2({Nt.Test.run(o, xw0, yw0) == Some{res} : Maybe<&2, Bool>}, {Bool.pick(Maybe<&2, Nt.Wd>, res, ma, mb) == Some{w} : Maybe<&2, Nt.Wd>})))>>>, w, h0)
    case None{} _ h0:
      K.none.some(Nt.Wd, Sigma<&2, &2, Nt.Wd, xw0 => Sigma<&2, &2, Nt.Wd, yw0 => Sigma<&2, &2, Bool, res => K.P2({mx == Some{xw0} : Maybe<&2, Nt.Wd>}, K.P2({my == Some{yw0} : Maybe<&2, Nt.Wd>}, K.P2({Nt.Test.run(o, xw0, yw0) == Some{res} : Maybe<&2, Bool>}, {Bool.pick(Maybe<&2, Nt.Wd>, res, ma, mb) == Some{w} : Maybe<&2, Nt.Wd>})))>>>, w, h0)

# Helpers for each case of exp.put

def exp.put.place_move(+e: Nt.Exp, +rf: Cd.Ref, +d: Nat, +t: Nat, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +w: Nt.Wd, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +mgs: List<&2, Maybe<&2, Nat>>, +mxs: Md.Bytes(), +mqs: Md.Bytes(), +most: U32,
  +hgs: St.le.regs(s),
  +hvs_d: Li.Le(List.length(&2, Nt.Wd, vs), d),
  +ht_top: Li.Le(t, top),
  +hd: Li.Le(1n+d, top),
  +hsp: Fr.le.of2(cs),
  hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  hb: Bl.Block(Out.xs(Cd.Give(Ma.Op.move{}, rf, Cd.Ref.any{}, d, r)), n, m, pc, kc),
  at: Fr.at.Fp(c, m, pc, cs, top, bank, two, acc, mgs, mxs, mqs),
  pm: Sigma<&2, &2, U32, lo => Sigma<&2, &2, U32, hi0 =>
    K.P2(Re.Is(n, w, lo, hi0),
      K.P2(RefMatch(rf, n, m, Fr.fp.of2(cs, top, bank), lo, hi0),
        K.P2(RefBound.of2(rf, vs),
          K.P2(NotAny(rf), Unit))))>>) ->
  PutRes(n, top, two, s, vs, cs, bank, w, d, t, r, Cd.Give(Ma.Op.move{}, rf, Cd.Ref.any{}, d, r), 2n, c, m, pc, acc, mgs, mxs, mqs, most):
  (+xl, p1) = pm
  (+xh, +p2) = p1
  -t3 = K.P2(NotAny(rf), Unit)
  -t1 = K.P2(RefBound.of2(rf, vs), t3)
  +fp = Fr.fp.of2(cs, top, bank)
  -t2 = RefMatch(rf, n, m, fp, xl, xh)
  +rw = K.p2.fst(Re.Is(n, w, xl, xh), K.P2(t2, t1), p2)
  +p3 = K.p2.snd(Re.Is(n, w, xl, xh), K.P2(t2, t1), p2)
  +rmx = K.p2.fst(t2, t1, p3)
  +p4 = K.p2.snd(t2, t1, p3)
  +rb_vs = K.p2.fst(RefBound.of2(rf, vs), t3, p4)
  +p5 = K.p2.snd(RefBound.of2(rf, vs), t3, p4)
  +nax = K.p2.fst(NotAny(rf), Unit, p5)
  +hvs_top = Li.le([List.length(&2, Nt.Wd, vs), d, top], [Li.F{Li.V{0n}, Li.V{1n}}, Li.f.P6()], Li.V{0n}, Li.V{2n}, (hvs_d, (hd, {==})))
  +rbx = ref_bound.mono(rf, List.length(&2, Nt.Wd, vs), top, hvs_top, rb_vs)
  put.narrow(n, top, two, s, vs, cs, bank, w, d, t, top, r, Cd.Give(Ma.Op.move{}, rf, Cd.Ref.any{}, d, r), 2n, c, m, pc, acc, mgs, mxs, mqs, most, ht_top,
    (+fp2 = Fr.fp.of2(cs, top, bank); give.step(Ma.Op.move{}, rf, Cd.Ref.any{}, d, r, n, top, two, s, vs, cs, bank, w, xl, xh, 0, 0, xl, xh, c, m, pc, kc, acc, mgs, mxs, mqs, most, hgs, hvs_d, hd, hsp, compat.any.r(rf, n, m, fp2, xl, xh, rmx), rbx, Unit{}, rmx, Unit{}, rw, ws => +m2 => +x1 => +x2 => +y1 => +y2 => _ => vx => _ => (+eqx = isval.eq(rf, xl, xh, x1, x2, nax, vx); +ex1 = K.p2.fst({x1 == xl : U32}, {x2 == xh : U32}, eqx); +ex2 = K.p2.snd({x1 == xl : U32}, {x2 == xh : U32}, eqx); (%ex1 : GiveTurn(Ma.Op.move{}, x1, x2, y1, y2, _, xh, m2); %ex2 : GiveTurn(Ma.Op.move{}, x1, x2, y1, y2, x1, _, m2); give.turn.plain(Ma.Op.move{}, x1, x2, y1, y2, x1, x2, m2, ({==}, {==}), V.move(x1, x2, y1, y2, m2)))), hi, hb, at)))

def load.need.eq(mp: Maybe<&2, Cd.Ref>, +x: Nt.Exp, +i: Nat, +d: Nat, +t: Nat, +r: Cd.Out,
  ep: {Cd.Exp.place(x, False{}) == mp : Maybe<&2, Cd.Ref>}) ->
  {Bool.pick(Cd.Out, Te2.is_some.of4(x), Te.put.ref(x, t, i, d, r), Te.put.put(x, t, i, d, r)) ==
   Cd.Exp.need(x, False{}, t, Te.put.ref(x, t, i, d, r)) : Cd.Out}:
  match mp ep:
    case Some{+rf} ep0:
      %Equal.sym(Maybe<&2, Cd.Ref>, Cd.Exp.place(x, False{}), mp, ep0) :
        {Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, _), Cd.Load.put(Maybe.default(&2, Cd.Ref, _, Cd.Ref.local{t}), i, d, r), Te.put.put(x, t, i, d, r)) ==
         Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, _), Cd.Load.put(Maybe.default(&2, Cd.Ref, _, Cd.Ref.local{t}), i, d, r), Cd.Exp.put(x, t, t, Cd.Load.put(Maybe.default(&2, Cd.Ref, _, Cd.Ref.local{t}), i, d, r))) : Cd.Out}
      {==}
    case None{} ep0:
      %Equal.sym(Maybe<&2, Cd.Ref>, Cd.Exp.place(x, False{}), mp, ep0) :
        {Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, _), Cd.Load.put(Maybe.default(&2, Cd.Ref, _, Cd.Ref.local{t}), i, d, r), Te.put.put(x, t, i, d, r)) ==
         Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, _), Cd.Load.put(Maybe.default(&2, Cd.Ref, _, Cd.Ref.local{t}), i, d, r), Cd.Exp.put(x, t, t, Cd.Load.put(Maybe.default(&2, Cd.Ref, _, Cd.Ref.local{t}), i, d, r))) : Cd.Out}
      {==}

def exp.put.load.case(mp: Maybe<&2, Cd.Ref>, +x: Nt.Exp, +i: Nat, +d: Nat, +t: Nat, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32,
  +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +oks: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +w: Nt.Wd, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +mgs: List<&2, Maybe<&2, Nat>>, +mxs: Md.Bytes(), +mqs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, gs), 8n),
  +hvs_d: Li.Le(List.length(&2, Nt.Wd, vs), d),
  +hvs_t: Li.Le(List.length(&2, Nt.Wd, vs), t),
  +ht_top: Li.Le(t, top),
  +htop_o: Li.Le(Out.top(Cd.Exp.put(Nt.Exp.load{x, i}, d, t, r)), top),
  +hsp: Fr.le.of2(cs),
  +hok: ExpOk(x, n),
  +ev: {Nt.Exp.load.run(ws, pg, Nt.Exp.run(x, vs, ws, gs, pg), i) == Some{w} : Maybe<&2, Nt.Wd>},
  +ep: {Cd.Exp.place(Nt.Exp.load{x, i}, True{}) == mp : Maybe<&2, Cd.Ref>},
  +hi: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, m),
  hb: Bl.Block(Out.xs(Cd.Exp.put(Nt.Exp.load{x, i}, d, t, r)), n, m, pc, kc),
  at: Fr.at.Fp(c, m, pc, cs, top, bank, two, acc, mgs, mxs, mqs),
  frec: @+xw: Nt.Wd -> {Nt.Exp.run(x, vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>} ->
    Li.Le(Out.top(Cd.Exp.put(x, t, t, Te.put.ref(x, t, i, d, r))), top) ->
    Bl.Block(Out.xs(Cd.Exp.put(x, t, t, Te.put.ref(x, t, i, d, r))), n, m, pc, kc) ->
    PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, xw, t, t, Te.put.ref(x, t, i, d, r), Cd.Exp.put(x, t, t, Te.put.ref(x, t, i, d, r)), Exp.budget(x), c, m, pc, acc, mgs, mxs, mqs, most)) ->
  PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, t, r, Cd.Exp.put(Nt.Exp.load{x, i}, d, t, r), Nat.add(Exp.budget(x), 2n), c, m, pc, acc, mgs, mxs, mqs, most):
  match mp ep:
    case Some{+rf} ep0:
      +t4: Nt.State = Nt.State{ws, gs, pg, cap, oks}
      +t3: Nt.Exp = Nt.Exp.load{x, i}
      +t2 = Cd.Exp.put(t3, d, t, r)
      +t1 = Cd.Give(Ma.Op.move{}, rf, Cd.Ref.any{}, d, r)
      +eo : {t2 == t1 : Cd.Out} =
        (%Equal.sym(Maybe<&2, Cd.Ref>, Cd.Exp.place(t3, True{}), mp, ep0) :
          {Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, _), Cd.Give(Ma.Op.move{}, Maybe.default(&2, Cd.Ref, _, Cd.Ref.local{t}), Cd.Ref.any{}, d, r),
            Bool.pick(Cd.Out, Te2.is_some.of4(x), Te.put.ref(x, t, i, d, r), Te.put.put(x, t, i, d, r))) ==
           t1 : Cd.Out}; {==})
      +hd = K.le.trans(1n+d, Out.top(t2), top,
        K.p2.fst(Li.Le(1n+d, Out.top(t2)), Li.Le(Out.top(r), Out.top(t2)), out.top.exp(t3, d, t, r)), htop_o)
      +hb0 : Bl.Block(Out.xs(t1), n, m, pc, kc) = (%eo : Bl.Block(Out.xs(_), n, m, pc, kc); hb)
      +res2 = exp.put.place_move(t3, rf, d, t, r, n, top, two, t4, vs, cs, bank, w, c, m, pc, kc, acc, mgs, mxs, mqs, most,
        hgs, hvs_d, ht_top, hd, hsp, hi, hb0, at,
        exp.place.match(t3, True{}, rf, w, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, m, hgs, hok, ep0, ev, hi))
      %Equal.sym(Cd.Out, t2, t1, eo) :
        PutRes(n, top, two, t4, vs, cs, bank, w, d, t, r, _, Nat.add(Exp.budget(x), 2n), c, m, pc, acc, mgs, mxs, mqs, most)
      put.weaken(n, top, two, t4, vs, cs, bank, w, d, t, r, t1, 2n, Nat.add(Exp.budget(x), 2n), c, m, pc, acc, mgs, mxs, mqs, most,
        Li.le([Exp.budget(x)], [], Li.C{2n}, Li.P{Li.V{0n}, Li.C{2n}}, {==}), res2)
    case None{} ep0:
      +t10 = Te.put.ref(x, t, i, d, r)
      +t7: Nt.State = Nt.State{ws, gs, pg, cap, oks}
      +t6 = Nt.Exp.run(x, vs, ws, gs, pg)
      +t5 = Cd.Exp.put(Nt.Exp.load{x, i}, d, t, r)
      +ld = t10
      -t9 = Te2.need.of2(x, t, ld)
      -t8 = Bool.pick(Cd.Out, Te2.is_some.of4(x), ld, Te.put.put(x, t, i, d, r))
      +eo : {t5 == t9 : Cd.Out} =
        %load.need.eq(Cd.Exp.place(x, False{}), x, i, d, t, r, {==}) : {t5 == _ : Cd.Out}
        (%Equal.sym(Maybe<&2, Cd.Ref>, Cd.Exp.place(Nt.Exp.load{x, i}, True{}), mp, ep0) :
            {Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, _), Cd.Give(Ma.Op.move{}, Maybe.default(&2, Cd.Ref, _, Cd.Ref.local{t}), Cd.Ref.any{}, d, r),
              t8) ==
             t8 : Cd.Out}; {==})
      +hd = K.le.trans(1n+d, Out.top(t5), top,
        K.p2.fst(Li.Le(1n+d, Out.top(t5)), Li.Le(Out.top(r), Out.top(t5)), out.top.exp(Nt.Exp.load{x, i}, d, t, r)), htop_o)
      +htop_n : Li.Le(Out.top(t9), top) = (%eo : Li.Le(Out.top(_), top); htop_o)
      +hbn : Bl.Block(Out.xs(t9), n, m, pc, kc) = (%eo : Bl.Block(Out.xs(_), n, m, pc, kc); hb)
      %Equal.sym(Cd.Out, t5, t9, eo) :
        PutRes(n, top, two, t7, vs, cs, bank, w, d, t, r, _, Nat.add(Exp.budget(x), 2n), c, m, pc, acc, mgs, mxs, mqs, most)
      {\{Tuple: +xw2 => +sx1 => (+evx = K.p2.fst({t6 == Some{xw2} : Maybe<&2, Nt.Wd>}, {Nt.Mem.load(ws, pg, xw2, i) == Some{w} : Maybe<&2, Nt.Wd>}, sx1); +hl = K.p2.snd({t6 == Some{xw2} : Maybe<&2, Nt.Wd>}, {Nt.Mem.load(ws, pg, xw2, i) == Some{w} : Maybe<&2, Nt.Wd>}, sx1); +ld2 = t10; +nr = need.of_put(x, False{}, t, ld2, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, xw2, Exp.budget(x), c, m, pc, kc, acc, mgs, mxs, mqs, most, hgs, hvs_t, ht_top, htop_n, hok, evx, hi, hbn, at, _ => htop_p => hbp => frec(xw2)(evx)(htop_p)(hbp)); need.seq.put(x, False{}, t, t, d, ld2, r, n, top, two, t7, vs, cs, bank, xw2, w, Exp.budget(x), 2n, c, m, pc, acc, mgs, mxs, mqs, most, K.le.refl(t), nr, +k1 => +m1 => kc1 => xl => xh => _ => _ => _ => _ => hi1 => rx => rmx => rbx => nax => _ => _ => hutop => _ => hbp1 => at1 => put.narrow(n, top, two, t7, vs, cs, bank, w, d, t, top, r, ld2, 2n, Md.Steps(k1, c, most), m1, JumpTarget.need(pc, x, t, ld2), acc, mgs, mxs, mqs, most, ht_top, load.put(Cd.Exp.ref(x, False{}, t), i, d, r, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, xw2, w, xl, xh, Md.Steps(k1, c, most), m1, JumpTarget.need(pc, x, t, ld2), kc1, acc, mgs, mxs, mqs, most, hgs, hvs_d, hd, hsp, nax, ref_bound.mono(Cd.Exp.ref(x, False{}, t), Cd.Exp.next(x, False{}, t), top, hutop, rbx), rmx, rx, hl, hi1, hbp1, at1)))); \{}} : @sx2: Sigma<&2, &2, Nt.Wd, xw3 => K.P2({t6 == Some{xw3} : Maybe<&2, Nt.Wd>}, {Nt.Mem.load(ws, pg, xw3, i) == Some{w} : Maybe<&2, Nt.Wd>})> -> PutRes(n, top, two, t7, vs, cs, bank, w, d, t, r, Cd.Exp.need(x, False{}, t, t10), Nat.add(Exp.budget(x), 2n), c, m, pc, acc, mgs, mxs, mqs, most)}(exp.load.some(t6, ws, pg, i, w, ev))

def exp.put.if.branch(res: Bool, +ss: List<&2, Cd.Step>, +a: Nt.Exp, +b: Nt.Exp, +d: Nat, +t: Nat, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +w: Nt.Wd, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +mgs: List<&2, Maybe<&2, Nat>>, +mxs: Md.Bytes(), +mqs: Md.Bytes(), +most: U32,
  +hgs: St.le.regs(s),
  +hvs_d: Li.Le(List.length(&2, Nt.Wd, vs), d),
  +ht_top: Li.Le(t, top),
  +hd: Li.Le(1n+d, top),
  +htop_q: Li.Le(Out.top(put.count(ss, a, d, t, r, b)), top),
  +hsp: Fr.le.of2(cs),
  +hs_le4: Li.Le(Te.double.of3(ss), 4n),
  hev: StepsEval(ss, n, m, Fr.fp.of2(cs, top, bank), top, res),
  hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  +hb: Bl.Block(Out.xs(put.count(ss, a, d, t, r, b)), n, m, pc, kc),
  at: Fr.at.Fp(c, m, pc, cs, top, bank, two, acc, mgs, mxs, mqs),
  fa: K.Yes(res) -> @+k1: Nat -> @+m1: Mm.Buffers -> @+kc1: U32 ->
    Li.Le(Out.top(Te.put.Go(a, d, t, r, b)), top) ->
    Sp.Inv(n, top, two, s, vs, cs, bank, m1) ->
    Bl.Block(Out.xs(Te.put.Go(a, d, t, r, b)), n, m1, JumpTarget(pc, Cd.Out.count(put.count(ss, a, d, t, r, b)), Cd.Out.count(Te.put.Go(a, d, t, r, b))), kc1) ->
    Aw.At(Md.Steps(k1, c, most), m1, JumpTarget(pc, Cd.Out.count(put.count(ss, a, d, t, r, b)), Cd.Out.count(Te.put.Go(a, d, t, r, b))), Fr.of9.of2(cs, top, bank), Fr.of2.of2(cs, top, bank), Fr.from_nat.of3(cs), two, acc, mgs, mxs, mqs) ->
    PutRes(n, top, two, s, vs, cs, bank, w, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r)), Te.put.Go(a, d, t, r, b), Exp.budget(a), Md.Steps(k1, c, most), m1, JumpTarget(pc, Cd.Out.count(put.count(ss, a, d, t, r, b)), Cd.Out.count(Te.put.Go(a, d, t, r, b))), acc, mgs, mxs, mqs, most),
  fb: K.No(res) -> @+k1: Nat -> @+m1: Mm.Buffers -> @+kc1: U32 ->
    Li.Le(Out.top(Cd.Exp.put(b, d, t, r)), top) ->
    Sp.Inv(n, top, two, s, vs, cs, bank, m1) ->
    Bl.Block(Out.xs(Cd.Exp.put(b, d, t, r)), n, m1, JumpTarget(pc, Cd.Out.count(put.count(ss, a, d, t, r, b)), Cd.Out.count(Cd.Exp.put(b, d, t, r))), kc1) ->
    Aw.At(Md.Steps(k1, c, most), m1, JumpTarget(pc, Cd.Out.count(put.count(ss, a, d, t, r, b)), Cd.Out.count(Cd.Exp.put(b, d, t, r))), Fr.of9.of2(cs, top, bank), Fr.of2.of2(cs, top, bank), Fr.from_nat.of3(cs), two, acc, mgs, mxs, mqs) ->
    PutRes(n, top, two, s, vs, cs, bank, w, d, t, r, Cd.Exp.put(b, d, t, r), Exp.budget(b), Md.Steps(k1, c, most), m1, JumpTarget(pc, Cd.Out.count(put.count(ss, a, d, t, r, b)), Cd.Out.count(Cd.Exp.put(b, d, t, r))), acc, mgs, mxs, mqs, most)) ->
  PutRes(n, top, two, s, vs, cs, bank, w, d, t, r, put.count(ss, a, d, t, r, b), Nat.add(6n, Nat.max(Exp.budget(a), Exp.budget(b))), c, m, pc, acc, mgs, mxs, mqs, most):
  match res hev fa fb:
    case True{} hev0 fa0 _:
      +t3 = Cd.Out.count(r)
      +t2 = Li.le([d, top], [Li.f.P()], Li.C{1n}, Li.V{1n}, (hd, {==}))
      +t1 = Li.le([List.length(&2, Nt.Wd, vs), d, top], [Li.F{Li.V{0n}, Li.V{1n}}, Li.f.P6()], Li.V{0n}, Li.V{2n}, (hvs_d, (hd, {==})))
      +m0 = Cd.Exp.put(b, d, t, r)
      +t5 = Cd.Out.count(m0)
      +g0 = Cd.Go(t3, m0)
      +h0 = Cd.Exp.put(a, d, t, g0)
      +t4 = Cd.Out.count(h0)
      +q0 = Cd.Steps.put(ss, t4, t5, h0)
      +htop = t2
      +hvs = t1
      +eq_top = out.top.steps(ss, t4, t5, h0)
      +htop_h : Li.Le(Out.top(h0), top) = (%eq_top : Li.Le(_, top); htop_q)
      +j1 = jump.weaken(n, top, two, s, vs, cs, bank, JumpTarget.count(pc, q0, h0), Te.double.of3(ss), 4n, c, m, acc, mgs, mxs, mqs, most, hs_le4,
        steps.put(ss, t4, t5, h0, res, n, top, two, s, vs, cs, bank, c, m, pc, kc, acc, mgs, mxs, mqs, most, hgs, hvs, htop, hsp, {==}, hev0, hi, hb, at))
      +pr = jump.then.put(n, top, two, s, vs, cs, bank, w, d, t, h0, r, q0, 4n, Nat.add(Exp.budget(a), 2n), c, m, pc, acc, mgs, mxs, mqs, most, ht_top, j1,
        +k1 => +m1 => s3_1 => _ => _ => _ => hi1 => at1 =>
          +pc1 = JumpTarget.count(pc, q0, h0)
          +pl = peel.steps(ss, t4, t5, h0)(n)(m1)(pc)(kc)(Bl.block.same3(Out.xs(q0), n, m, m1, pc, kc, s3_1, hb))
          {\{Tuple: +kc_h => +hb_h => (+m02 = Cd.Exp.put(b, d, t, r); +g02 = Cd.Go(t3, m02); +h02 = Cd.Exp.put(a, d, t, g02); +htop2 = t2; +hvs2 = t1; put.then.jump(n, top, two, s, vs, cs, bank, w, d, t, g02, r, h02, Exp.budget(a), 2n, Md.Steps(k1, c, most), m1, pc1, kc_h, acc, mgs, mxs, mqs, most, hd, ht_top, hb_h, peel.trans(h02, g02, r, peel.exp(a, d, t, g02), peel.trans(g02, m02, r, peel.go(t3, m02), peel.exp(b, d, t, r))), fa0({==})(k1)(m1)(kc_h)(htop_h)(hi1)(hb_h)(at1), +ka => +ma => kca => hia => hbga => ata => (%jump.trans(pc1, Cd.Out.count(h02), Cd.Out.count(g02), t3) : JumpRes(n, top, two, s, vs, cs, bank, _, 2n, Md.Steps.of3(ka, k1, c, most), ma, acc, mgs, mxs, mqs, most); go.step(t3, m02, n, top, two, s, vs, cs, bank, Md.Steps.of3(ka, k1, c, most), ma, JumpTarget.count(pc1, h02, g02), kca, acc, mgs, mxs, mqs, most, hgs, hvs2, htop2, hsp, hia, hbga, ata)))); \{}} : @pl2: Sigma<&2, &2, U32, kc_h2 => Bl.Block(Out.xs(Te.put.Go(a, d, t, r, b)), n, m1, pc1, kc_h2)> -> PutRes(n, top, two, s, vs, cs, bank, w, d, t, r, Te.put.Go(a, d, t, r, b), Nat.add(Exp.budget(a), 2n), Md.Steps(k1, c, most), m1, pc1, acc, mgs, mxs, mqs, most)}(pl))
      +hle_b = Li.le([Exp.budget(a), Nat.max(Exp.budget(a), Exp.budget(b))], [Li.F{Li.V{0n}, Li.V{1n}}], Li.P{Li.C{4n}, Li.P{Li.V{0n}, Li.C{2n}}}, Li.P{Li.C{6n}, Li.V{1n}}, (A1.max.l(Exp.budget(a), Exp.budget(b)), {==}))
      put.weaken(n, top, two, s, vs, cs, bank, w, d, t, r, q0, Nat.add(4n, Nat.add(Exp.budget(a), 2n)), Nat.add(6n, Nat.max(Exp.budget(a), Exp.budget(b))), c, m, pc, acc, mgs, mxs, mqs, most, hle_b, pr)
    case False{} hev0 _ fb0:
      +m0 = Cd.Exp.put(b, d, t, r)
      +t7 = Cd.Out.count(m0)
      +g0 = Cd.Go(Cd.Out.count(r), m0)
      +h0 = Cd.Exp.put(a, d, t, g0)
      +t6 = Cd.Out.count(h0)
      +q0 = Cd.Steps.put(ss, t6, t7, h0)
      +htop = Li.le([d, top], [Li.f.P()], Li.C{1n}, Li.V{1n}, (hd, {==}))
      +hvs = Li.le([List.length(&2, Nt.Wd, vs), d, top], [Li.F{Li.V{0n}, Li.V{1n}}, Li.f.P6()], Li.V{0n}, Li.V{2n}, (hvs_d, (hd, {==})))
      +eq_top = out.top.steps(ss, t6, t7, h0)
      +htop_h : Li.Le(Out.top(h0), top) = (%eq_top : Li.Le(_, top); htop_q)
      +htop_g = K.le.trans(Out.top(g0), Out.top(h0), top, K.p2.snd(Li.Le(1n+d, Out.top(h0)), le.top(g0, h0), out.top.exp(a, d, t, g0)), htop_h)
      +htop_m : Li.Le(Out.top(m0), top) = (%out.top.ins(m0, Te.Instr.go(r, m0)) : Li.Le(_, top); htop_g)
      +j1 = jump.weaken(n, top, two, s, vs, cs, bank, JumpTarget.count(pc, q0, m0), Te.double.of3(ss), 4n, c, m, acc, mgs, mxs, mqs, most, hs_le4,
        steps.put(ss, t6, t7, h0, res, n, top, two, s, vs, cs, bank, c, m, pc, kc, acc, mgs, mxs, mqs, most, hgs, hvs, htop, hsp, {==}, hev0, hi, hb, at))
      +pr = jump.then.put(n, top, two, s, vs, cs, bank, w, d, t, m0, r, q0, 4n, Exp.budget(b), c, m, pc, acc, mgs, mxs, mqs, most, ht_top, j1,
        +k1 => +m1 => s3_1 => _ => _ => _ => hi1 => at1 =>
          +pc1 = JumpTarget.count(pc, q0, m0)
          peel_m = peel.trans(q0, h0, m0, peel.steps(ss, t6, t7, h0),
            peel.trans(h0, g0, m0, peel.exp(a, d, t, g0), peel.go(Cd.Out.count(r), m0)))
          +pl = peel_m(n)(m1)(pc)(kc)(Bl.block.same3(Out.xs(q0), n, m, m1, pc, kc, s3_1, hb))
          {\{Tuple: kc_m => hb_m => fb0({==})(k1)(m1)(kc_m)(htop_m)(hi1)(hb_m)(at1); \{}} : @pl3: Sigma<&2, &2, U32, kc_m2 => Bl.Block(Out.xs(Cd.Exp.put(b, d, t, r)), n, m1, pc1, kc_m2)> -> PutRes(n, top, two, s, vs, cs, bank, w, d, t, r, Cd.Exp.put(b, d, t, r), Exp.budget(b), Md.Steps(k1, c, most), m1, pc1, acc, mgs, mxs, mqs, most)}(pl))
      +hle_b = Li.le([Exp.budget(b), Nat.max(Exp.budget(a), Exp.budget(b))], [Li.F{Li.V{0n}, Li.V{1n}}], Li.P{Li.C{4n}, Li.V{0n}}, Li.P{Li.C{6n}, Li.V{1n}}, (A1.max.r(Exp.budget(a), Exp.budget(b)), {==}))
      put.weaken(n, top, two, s, vs, cs, bank, w, d, t, r, q0, Nat.add(4n, Exp.budget(b)), Nat.add(6n, Nat.max(Exp.budget(a), Exp.budget(b))), c, m, pc, acc, mgs, mxs, mqs, most, hle_b, pr)

def exp.put.if.of(+op: Nt.Test, +x: Nt.Exp, +y: Nt.Exp, +a: Nt.Exp, +b: Nt.Exp, +d: Nat, +t: Nat, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32,
  +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +oks: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +w: Nt.Wd, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +mgs: List<&2, Maybe<&2, Nat>>, +mxs: Md.Bytes(), +mqs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, gs), 8n),
  +hvs_d: Li.Le(List.length(&2, Nt.Wd, vs), d),
  +hvs_t: Li.Le(List.length(&2, Nt.Wd, vs), t),
  +ht_top: Li.Le(t, top),
  +hd: Li.Le(1n+d, top),
  +htop_o: Li.Le(Out.top(Cd.Exp.put(Nt.Exp.if{op, x, y, a, b}, d, t, r)), top),
  +hsp: Fr.le.of2(cs),
  +hbool: Ln.Bools(Nums.ls(n)),
  +htok: TestOk(op, n), +hokx: ExpOk(x, n), +hoky: ExpOk(y, n),
  test_val: TestVal1(op, n),
  hi: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, m),
  hb: Bl.Block(Out.xs(Cd.Exp.put(Nt.Exp.if{op, x, y, a, b}, d, t, r)), n, m, pc, kc),
  at: Fr.at.Fp(c, m, pc, cs, top, bank, two, acc, mgs, mxs, mqs),
  fx: @+xw: Nt.Wd -> {Nt.Exp.run(x, vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>} ->
    Li.Le(Out.top(Cd.Exp.put(x, t, t, Cd.Exp.need(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t), put.steps(op, x, t, y, a, d, r, b)))), top) ->
    Bl.Block(Out.xs(Cd.Exp.put(x, t, t, Cd.Exp.need(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t), put.steps(op, x, t, y, a, d, r, b)))), n, m, pc, kc) ->
    PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, xw, t, t, Cd.Exp.need(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t), put.steps(op, x, t, y, a, d, r, b)), Cd.Exp.put(x, t, t, Cd.Exp.need(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t), put.steps(op, x, t, y, a, d, r, b))), Exp.budget(x), c, m, pc, acc, mgs, mxs, mqs, most),
  fy: @+yw: Nt.Wd -> @+k1: Nat -> @+m1: Mm.Buffers -> @+pc1: U32 -> @+kc1: U32 ->
    {Nt.Exp.run(y, vs, ws, gs, pg) == Some{yw} : Maybe<&2, Nt.Wd>} ->
    Li.Le(List.length(&2, Nt.Wd, vs), Cd.Exp.next(x, True{}, t)) ->
    Li.Le(Cd.Exp.next(x, True{}, t), top) ->
    Li.Le(Out.top(Cd.Exp.put(y, Cd.Exp.next(x, True{}, t), Cd.Exp.next(x, True{}, t), put.steps(op, x, t, y, a, d, r, b))), top) ->
    Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, m1) ->
    Bl.Block(Out.xs(Cd.Exp.put(y, Cd.Exp.next(x, True{}, t), Cd.Exp.next(x, True{}, t), put.steps(op, x, t, y, a, d, r, b))), n, m1, pc1, kc1) ->
    Aw.At(Md.Steps(k1, c, most), m1, pc1, Fr.of9.of2(cs, top, bank), Fr.of2.of2(cs, top, bank), Fr.from_nat.of3(cs), two, acc, mgs, mxs, mqs) ->
    PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, yw, Cd.Exp.next(x, True{}, t), Cd.Exp.next(x, True{}, t), put.steps(op, x, t, y, a, d, r, b), Cd.Exp.put(y, Cd.Exp.next(x, True{}, t), Cd.Exp.next(x, True{}, t), put.steps(op, x, t, y, a, d, r, b)), Exp.budget(y), Md.Steps(k1, c, most), m1, pc1, acc, mgs, mxs, mqs, most),
  fa: @+ca: Md.Cfg -> @+ma: Mm.Buffers -> @+pca: U32 -> @+kca: U32 ->
    {Nt.Exp.run(a, vs, ws, gs, pg) == Some{w} : Maybe<&2, Nt.Wd>} ->
    Li.Le(Out.top(Te.put.Go(a, d, t, r, b)), top) ->
    Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, ma) ->
    Bl.Block(Out.xs(Te.put.Go(a, d, t, r, b)), n, ma, pca, kca) ->
    Fr.at.Fp(ca, ma, pca, cs, top, bank, two, acc, mgs, mxs, mqs) ->
    PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r)), Te.put.Go(a, d, t, r, b), Exp.budget(a), ca, ma, pca, acc, mgs, mxs, mqs, most),
  fb: @+cb: Md.Cfg -> @+mb: Mm.Buffers -> @+pcb: U32 -> @+kcb: U32 ->
    {Nt.Exp.run(b, vs, ws, gs, pg) == Some{w} : Maybe<&2, Nt.Wd>} ->
    Li.Le(Out.top(Cd.Exp.put(b, d, t, r)), top) ->
    Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, mb) ->
    Bl.Block(Out.xs(Cd.Exp.put(b, d, t, r)), n, mb, pcb, kcb) ->
    Fr.at.Fp(cb, mb, pcb, cs, top, bank, two, acc, mgs, mxs, mqs) ->
    PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, t, r, Cd.Exp.put(b, d, t, r), Exp.budget(b), cb, mb, pcb, acc, mgs, mxs, mqs, most),
  sxy: Sigma<&2, &2, Nt.Wd, xw => Sigma<&2, &2, Nt.Wd, yw => Sigma<&2, &2, Bool, res =>
    K.P2({Nt.Exp.run(x, vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>},
      K.P2({Nt.Exp.run(y, vs, ws, gs, pg) == Some{yw} : Maybe<&2, Nt.Wd>},
        K.P2({Nt.Test.run(op, xw, yw) == Some{res} : Maybe<&2, Bool>},
             {Te.pick.run(res, a, vs, ws, gs, pg, b) == Some{w} : Maybe<&2, Nt.Wd>})))>>>) ->
  PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, t, r, Cd.Exp.put(Nt.Exp.if{op, x, y, a, b}, d, t, r), add.budget3(x, y, a, b), c, m, pc, acc, mgs, mxs, mqs, most):
  (+xw, s1) = sxy
  (+yw, s2) = s1
  (+res, +s3) = s2
  -t8 = Nt.Test.run(op, xw, yw)
  +t7: Nt.State = Nt.State{ws, gs, pg, cap, oks}
  -t5 = Nt.Exp.run(b, vs, ws, gs, pg)
  -t4 = Nt.Exp.run(a, vs, ws, gs, pg)
  -t3 = Te.pick.run(res, a, vs, ws, gs, pg, b)
  -t2 = Nt.Exp.run(y, vs, ws, gs, pg)
  -t1 = K.P2({t8 == Some{res} : Maybe<&2, Bool>}, {t3 == Some{w} : Maybe<&2, Nt.Wd>})
  -t6 = K.P2({t2 == Some{yw} : Maybe<&2, Nt.Wd>}, t1)
  +fp = Fr.fp.of2(cs, top, bank)
  +u = Cd.Exp.next(x, True{}, t)
  +ok = Cd.Exp.ok2(x, True{}, t)
  +xr = Cd.Exp.ref(x, True{}, t)
  +yr = Cd.Exp.ref(y, ok, u)
  +m0 = Cd.Exp.put(b, d, t, r)
  +h0 = Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), m0))
  +ss = Cd.Test.steps(op, xr, yr)
  +q0 = Cd.Steps.put(ss, Cd.Out.count(h0), Cd.Out.count(m0), h0)
  +p0 = Cd.Exp.need(y, ok, u, q0)
  +evx = K.p2.fst({Nt.Exp.run(x, vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>}, t6, s3)
  +s4 = K.p2.snd({Nt.Exp.run(x, vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>}, t6, s3)
  +evy = K.p2.fst({t2 == Some{yw} : Maybe<&2, Nt.Wd>}, t1, s4)
  +s5 = K.p2.snd({t2 == Some{yw} : Maybe<&2, Nt.Wd>}, t1, s4)
  +htest = K.p2.fst({t8 == Some{res} : Maybe<&2, Bool>}, {t3 == Some{w} : Maybe<&2, Nt.Wd>}, s5)
  +hbr = K.p2.snd({t8 == Some{res} : Maybe<&2, Bool>}, {t3 == Some{w} : Maybe<&2, Nt.Wd>}, s5)
  +nrx = need.of_put(x, True{}, t, p0, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, xw, Exp.budget(x), c, m, pc, kc, acc, mgs, mxs, mqs, most,
    hgs, hvs_t, ht_top, htop_o, hokx, evx, hi, hb, at, _ => htop_px => hbpx => fx(xw)(evx)(htop_px)(hbpx))
  need.seq.put(x, True{}, t, t, d, p0, r, n, top, two, t7, vs, cs, bank, xw, w, Exp.budget(x), Nat.add(Exp.budget(y), Nat.add(6n, Nat.max(Exp.budget(a), Exp.budget(b)))), c, m, pc, acc, mgs, mxs, mqs, most, K.le.refl(t), nrx,
    +k1 => +m1 => +kc1 => +xl => +xh => _ => _ => _ => _ => +hi1 => rx => rmx1 => +rbx_u => nax => _ => +htu => +hutop => htop_p => hbp1 => +at1 =>
      +pc1 = JumpTarget.count2(pc, x, t, p0)
      +hvs_u = K.le.trans(List.length(&2, Nt.Wd, vs), t, u, hvs_t, htu)
      +nry = need.of_put(y, ok, u, q0, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, yw, Exp.budget(y), Md.Steps(k1, c, most), m1, pc1, kc1, acc, mgs, mxs, mqs, most,
        hgs, hvs_u, hutop, htop_p, hoky, evy, hi1, hbp1, at1, _ => htop_py => hbpy => fy(yw)(k1)(m1)(pc1)(kc1)(evy)(hvs_u)(hutop)(htop_py)(hi1)(hbpy)(at1))
      need.seq.put(y, ok, u, t, d, q0, r, n, top, two, t7, vs, cs, bank, yw, w, Exp.budget(y), Nat.add(6n, Nat.max(Exp.budget(a), Exp.budget(b))), Md.Steps(k1, c, most), m1, pc1, acc, mgs, mxs, mqs, most, htu, nry,
        +k2 => +m2 => kc2 => +yl => +yh => _ => s1_2 => sr_2 => kb_u => hi2 => ry => +rmy2 => rby_u2 => nay => hy_lv => _ => hu2top => htop_q => hbq2 => at2 =>
          +pc2 = JumpTarget.count(pc1, p0, q0)
          +rmx2 = ref.match.keep_below(xr, n, m1, m2, fp, u, xl, xh, s1_2, sr_2, kb_u, rbx_u, rmx1)
          +hcomp = compat.ok2(ok, xr, yr, n, m2, fp, xl, xh, yl, yh, {==}, hy_lv, rmx2, rmy2)
          +rbx_top = ref_bound.mono(xr, u, top, hutop, rbx_u)
          +rby_top = ref_bound.mono(yr, Cd.Exp.next(y, ok, u), top, hu2top, rby_u2)
          +hev = test_val(xr)(yr)(xw)(yw)(res)(xl)(xh)(yl)(yh)(m2)(fp)(top)(hbool)(htok)(nax)(nay)(hcomp)(rbx_top)(rby_top)(rmx2)(rmy2)(rx)(ry)(htest)
          exp.put.if.branch(res, ss, a, b, d, t, r, n, top, two, t7, vs, cs, bank, w, Md.Steps.of3(k2, k1, c, most), m2, pc2, kc2, acc, mgs, mxs, mqs, most,
            hgs, hvs_d, ht_top, hd, htop_q, hsp, test.steps.budget(op, xr, yr), hev, hi2, hbq2, at2,
            ert => +k3 => +m3 => +kc3 => htop_h => hi3 => hbh3 => at3 =>
              +eva : {t4 == Some{w} : Maybe<&2, Nt.Wd>} = (%ert : {Bool.pick(Maybe<&2, Nt.Wd>, _, t4, t5) == Some{w} : Maybe<&2, Nt.Wd>}; hbr)
              fa(Md.Steps.Steps2(k3, k2, k1, c, most))(m3)(JumpTarget.count(pc2, q0, h0))(kc3)(eva)(htop_h)(hi3)(hbh3)(at3),
            erf => k3 => m3 => kc3 => htop_m => hi3 => hbm3 => at3 =>
              +evb : {t5 == Some{w} : Maybe<&2, Nt.Wd>} = (%erf : {Bool.pick(Maybe<&2, Nt.Wd>, _, t4, t5) == Some{w} : Maybe<&2, Nt.Wd>}; hbr)
              fb(Md.Steps.Steps2(k3, k2, k1, c, most))(m3)(JumpTarget.count(pc2, q0, m0))(kc3)(evb)(htop_m)(hi3)(hbm3)(at3))))

# LAW (Goal #5a): Structural induction for Exp.put(e, d, t, r).
# Whenever Nt.Exp.run(e, vs, ws, gs, pg) == Some{w}, executing Exp.put(e, d, t, r) finishes in
# <= Exp.budget(e) model steps, preserves Inv, buffer 3, buffer 1, registers, and all locals < t
# except d, writes (lo, hi) with Re.Is(n, w, lo, hi) into local d, and lands at r.
def exp.put(e: Nt.Exp, +d: Nat, +t: Nat, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32,
  +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +oks: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +w: Nt.Wd, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +mgs: List<&2, Maybe<&2, Nat>>, +mxs: Md.Bytes(), +mqs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, gs), 8n),
  +hvs_d: Li.Le(List.length(&2, Nt.Wd, vs), d),
  +hvs_t: Li.Le(List.length(&2, Nt.Wd, vs), t),
  +ht_top: Li.Le(t, top),
  +htop_o: Li.Le(Out.top(Cd.Exp.put(e, d, t, r)), top),
  +hsp: Fr.le.of2(cs),
  +hbool: Ln.Bools(Nums.ls(n)),
  +hok: ExpOk(e, n),
  wits: ExpWits(e, n),
  +ev: {Nt.Exp.run(e, vs, ws, gs, pg) == Some{w} : Maybe<&2, Nt.Wd>},
  +hi: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, m),
  hb: Bl.Block(Out.xs(Cd.Exp.put(e, d, t, r)), n, m, pc, kc),
  +at: Fr.at.Fp(c, m, pc, cs, top, bank, two, acc, mgs, mxs, mqs)) ->
  PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, t, r, Cd.Exp.put(e, d, t, r), Exp.budget(e), c, m, pc, acc, mgs, mxs, mqs, most):
  match e htop_o hok wits ev hb:
    case Nt.Exp.loc{+i} htop0 hok0 _ ev0 hb0:
      +hd = K.le.trans(1n+d, Out.top(Cd.Exp.put(e, d, t, r)), top,
        fst.Le(d, e, t, r), htop0)
      exp.put.place_move(e, Cd.Ref.local{i}, d, t, r, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, c, m, pc, kc, acc, mgs, mxs, mqs, most,
        hgs, hvs_d, ht_top, hd, hsp, hi, hb0, at,
        exp.place.match(e, True{}, Cd.Ref.local{i}, w, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, m, hgs, hok0, {==}, ev0, hi))
    case Nt.Exp.imm{+w0} htop0 hok0 _ ev0 hb0:
      +hd = K.le.trans(1n+d, Out.top(Cd.Exp.put(e, d, t, r)), top,
        fst.Le(d, e, t, r), htop0)
      exp.put.place_move(e, Cd.Wd.ref(w0), d, t, r, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, c, m, pc, kc, acc, mgs, mxs, mqs, most,
        hgs, hvs_d, ht_top, hd, hsp, hi, hb0, at,
        exp.place.match(e, True{}, Cd.Wd.ref(w0), w, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, m, hgs, hok0, {==}, ev0, hi))
    case Nt.Exp.reg{+i} htop0 hok0 _ ev0 hb0:
      +hd = K.le.trans(1n+d, Out.top(Cd.Exp.put(e, d, t, r)), top,
        fst.Le(d, e, t, r), htop0)
      exp.put.place_move(e, Te.reg.of2(i), d, t, r, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, c, m, pc, kc, acc, mgs, mxs, mqs, most,
        hgs, hvs_d, ht_top, hd, hsp, hi, hb0, at,
        exp.place.match(e, True{}, Te.reg.of2(i), w, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, m, hgs, hok0, {==}, ev0, hi))
    case Nt.Exp.load{+x, +i} htop0 hok0 wx ev0 hb0:
      exp.put.load.case(Cd.Exp.place(e, True{}), x, i, d, t, r, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, w, c, m, pc, kc, acc, mgs, mxs, mqs, most,
        hgs, hvs_d, hvs_t, ht_top, htop0, hsp, hok0, ev0, {==}, hi, hb0, at,
        xw => evx => htop_p => hbp =>
          exp.put(x, t, t, Te.put.ref(x, t, i, d, r), n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, xw, c, m, pc, kc, acc, mgs, mxs, mqs, most,
            hgs, hvs_t, hvs_t, ht_top, htop_p, hsp, hbool, hok0, wx, evx, hi, hbp, at))
    case Nt.Exp.field{+k, +x, +i} htop0 hok0 wx ev0 hb0:
      +t4: Nt.State = Nt.State{ws, gs, pg, cap, oks}
      +t2 = Te.put.of(k, i, x, t, d, r)
      +t1 = Nt.Exp.run(x, vs, ws, gs, pg)
      +hd = K.le.trans(1n+d, Out.top(Cd.Exp.put(e, d, t, r)), top,
        fst.Le(d, e, t, r), htop0)
      {\{Tuple: +xw2 => +sx1 => (-t3 = Nt.Exp.field.run(ws, pg, k, Some{xw2}, i); (+evx2 = K.p2.fst({t1 == Some{xw2} : Maybe<&2, Nt.Wd>}, {t3 == Some{w} : Maybe<&2, Nt.Wd>}, sx1); +hf = K.p2.snd({t1 == Some{xw2} : Maybe<&2, Nt.Wd>}, {t3 == Some{w} : Maybe<&2, Nt.Wd>}, sx1); +fld = t2; +nr = need.of_put(x, False{}, t, fld, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, xw2, Exp.budget(x), c, m, pc, kc, acc, mgs, mxs, mqs, most, hgs, hvs_t, ht_top, htop0, hok0, evx2, hi, hb0, at, _ => htop_p2 => hbp2 => exp.put(x, t, t, t2, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, xw2, c, m, pc, kc, acc, mgs, mxs, mqs, most, hgs, hvs_t, hvs_t, ht_top, htop_p2, hsp, hbool, hok0, wx, evx2, hi, hbp2, at)); need.seq.put(x, False{}, t, t, d, fld, r, n, top, two, t4, vs, cs, bank, xw2, w, Exp.budget(x), 6n, c, m, pc, acc, mgs, mxs, mqs, most, K.le.refl(t), nr, +k12 => +m12 => kc12 => xl => xh => _ => _ => _ => _ => hi12 => rx => rmx => rbx => nax => _ => _ => hutop2 => _ => hbp1 => at12 => put.narrow(n, top, two, t4, vs, cs, bank, w, d, t, top, r, fld, 6n, Md.Steps(k12, c, most), m12, JumpTarget.need(pc, x, t, fld), acc, mgs, mxs, mqs, most, ht_top, field.put(k, i, Cd.Exp.ref(x, False{}, t), d, r, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, xw2, w, xl, xh, Md.Steps(k12, c, most), m12, JumpTarget.need(pc, x, t, fld), kc12, acc, mgs, mxs, mqs, most, hgs, hvs_d, hd, hsp, hbool, nax, ref_bound.mono(Cd.Exp.ref(x, False{}, t), Cd.Exp.next(x, False{}, t), top, hutop2, rbx), rmx, rx, hf, hi12, hbp1, at12))))); \{}} : @sx2: Sigma<&2, &2, Nt.Wd, xw3 => K.P2({t1 == Some{xw3} : Maybe<&2, Nt.Wd>}, {Nt.Exp.field.run(ws, pg, k, Some{xw3}, i) == Some{w} : Maybe<&2, Nt.Wd>})> -> PutRes(n, top, two, t4, vs, cs, bank, w, d, t, r, Cd.Exp.need(x, False{}, t, t2), Nat.add(Exp.budget(x), 6n), c, m, pc, acc, mgs, mxs, mqs, most)}(exp.field.some(t1, ws, pg, k, i, w, ev0))
    case Nt.Exp.byte{+x, +y} htop0 +hok0 wxy ev0 hb0:
      +t10 = Cd.Give(Ma.Op.byte{}, Cd.Exp.ref(x, True{}, t), Te.ref.ok2(y, x, t), d, r)
      +t9 = Nt.Exp.run(x, vs, ws, gs, pg)
      +t7: Nt.State = Nt.State{ws, gs, pg, cap, oks}
      +t6 = Nt.Exp.run(y, vs, ws, gs, pg)
      +hd = K.le.trans(1n+d, Out.top(Cd.Exp.put(e, d, t, r)), top,
        fst.Le(d, e, t, r), htop0)
      +hokx = K.p2.fst(ExpOk(x, n), ExpOk(y, n), hok0)
      +hoky = K.p2.snd(ExpOk(x, n), ExpOk(y, n), hok0)
      wxy(PutRes(n, top, two, t7, vs, cs, bank, w, d, t, r, Cd.Exp.put(e, d, t, r), add.budget2(x, y), c, m, pc, acc, mgs, mxs, mqs, most))(
        wx => wy =>
          {\{Tuple: +xw4 => \{Tuple: +yw2 => +s2 => (-t8 = Nt.Exp.byte.run(ws, pg, Some{xw4}, Some{yw2}); (-t5 = K.P2({t6 == Some{yw2} : Maybe<&2, Nt.Wd>}, {t8 == Some{w} : Maybe<&2, Nt.Wd>}); (+fp = Fr.fp.of2(cs, top, bank); +u = Cd.Exp.next(x, True{}, t); +ok = Cd.Exp.ok2(x, True{}, t); +xr = Cd.Exp.ref(x, True{}, t); +yr = Cd.Exp.ref(y, ok, u); +o0 = Cd.Give(Ma.Op.byte{}, xr, yr, d, r); +p0 = Cd.Exp.need(y, ok, u, o0); +evx3 = K.p2.fst({t9 == Some{xw4} : Maybe<&2, Nt.Wd>}, t5, s2); +s3 = K.p2.snd({t9 == Some{xw4} : Maybe<&2, Nt.Wd>}, t5, s2); +evy2 = K.p2.fst({t6 == Some{yw2} : Maybe<&2, Nt.Wd>}, {t8 == Some{w} : Maybe<&2, Nt.Wd>}, s3); +hb_run = K.p2.snd({t6 == Some{yw2} : Maybe<&2, Nt.Wd>}, {t8 == Some{w} : Maybe<&2, Nt.Wd>}, s3); +nrx = need.of_put(x, True{}, t, p0, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, xw4, Exp.budget(x), c, m, pc, kc, acc, mgs, mxs, mqs, most, hgs, hvs_t, ht_top, htop0, hokx, evx3, hi, hb0, at, _ => htop_px2 => hbpx2 => exp.put(x, t, t, Cd.Exp.need(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t), t10), n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, xw4, c, m, pc, kc, acc, mgs, mxs, mqs, most, hgs, hvs_t, hvs_t, ht_top, htop_px2, hsp, hbool, hokx, wx, evx3, hi, hbpx2, at)); need.seq.put(x, True{}, t, t, d, p0, r, n, top, two, t7, vs, cs, bank, xw4, w, Exp.budget(x), Nat.add(Exp.budget(y), 2n), c, m, pc, acc, mgs, mxs, mqs, most, K.le.refl(t), nrx, +k13 => +m13 => +kc13 => +xl2 => +xh2 => _ => _ => _ => _ => +hi13 => rx2 => rmx1 => +rbx_u => nax2 => _ => +htu => +hutop3 => htop_p3 => hbp12 => +at13 => (+t11 = Md.Steps(k13, c, most); (+pc12 = JumpTarget.count2(pc, x, t, p0); +hvs_u2 = K.le.trans(List.length(&2, Nt.Wd, vs), t, u, hvs_t, htu); +nry = need.of_put(y, ok, u, o0, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, yw2, Exp.budget(y), t11, m13, pc12, kc13, acc, mgs, mxs, mqs, most, hgs, hvs_u2, hutop3, htop_p3, hoky, evy2, hi13, hbp12, at13, _ => htop_py2 => hbpy2 => exp.put(y, Cd.Exp.next(x, True{}, t), Cd.Exp.next(x, True{}, t), t10, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, yw2, t11, m13, pc12, kc13, acc, mgs, mxs, mqs, most, hgs, hvs_u2, hvs_u2, hutop3, htop_py2, hsp, hbool, hoky, wy, evy2, hi13, hbpy2, at13)); need.seq.put(y, ok, u, t, d, o0, r, n, top, two, t7, vs, cs, bank, yw2, w, Exp.budget(y), 2n, t11, m13, pc12, acc, mgs, mxs, mqs, most, htu, nry, +k2 => +m2 => kc2 => +yl => +yh => _ => s1_2 => sr_2 => kb_u => hi2 => ry => +rmy2 => rby_u2 => nay => hy_lv => _ => hu2top => _ => hbo2 => at2 => (+pc2 = JumpTarget.count(pc12, p0, o0); +rmx2 = ref.match.keep_below(xr, n, m13, m2, fp, u, xl2, xh2, s1_2, sr_2, kb_u, rbx_u, rmx1); +hcomp = compat.ok2(ok, xr, yr, n, m2, fp, xl2, xh2, yl, yh, {==}, hy_lv, rmx2, rmy2); +rbx_top = ref_bound.mono(xr, u, top, hutop3, rbx_u); +rby_top = ref_bound.mono(yr, Cd.Exp.next(y, ok, u), top, hu2top, rby_u2); put.narrow(n, top, two, t7, vs, cs, bank, w, d, t, top, r, o0, 2n, Md.Steps.of3(k2, k13, c, most), m2, pc2, acc, mgs, mxs, mqs, most, ht_top, byte.put(xr, yr, d, r, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, xw4, yw2, w, xl2, xh2, yl, yh, Md.Steps.of3(k2, k13, c, most), m2, pc2, kc2, acc, mgs, mxs, mqs, most, hgs, hvs_d, hd, hsp, nax2, nay, hcomp, rbx_top, rby_top, rmx2, rmy2, rx2, ry, hb_run, hi2, hbo2, at2)))))))))); \{}}; \{}} : @sxy2: Sigma<&2, &2, Nt.Wd, xw5 => Sigma<&2, &2, Nt.Wd, yw3 => K.P2({t9 == Some{xw5} : Maybe<&2, Nt.Wd>}, K.P2({t6 == Some{yw3} : Maybe<&2, Nt.Wd>}, {Nt.Exp.byte.run(ws, pg, Some{xw5}, Some{yw3}) == Some{w} : Maybe<&2, Nt.Wd>}))>> -> PutRes(n, top, two, t7, vs, cs, bank, w, d, t, r, Cd.Exp.put(Nt.Exp.byte{x, y}, d, t, r), add.budget2(x, y), c, m, pc, acc, mgs, mxs, mqs, most)}(exp.byte.some(t9, t6, ws, pg, w, ev0)))
    case Nt.Exp.op{+op, +x, +y} htop0 +hok0 wop ev0 hb0:
      +t16 = Cd.Calc.put(Cd.Op.calc(op, Cd.Exp.ref(x, True{}, t), Te.ref.ok2(y, x, t)), d, r)
      +t15 = Nt.Exp.run(x, vs, ws, gs, pg)
      +t13 = Nt.Exp.run(y, vs, ws, gs, pg)
      +t12: Nt.State = Nt.State{ws, gs, pg, cap, oks}
      +hd = K.le.trans(1n+d, Out.top(Cd.Exp.put(e, d, t, r)), top,
        fst.Le(d, e, t, r), htop0)
      +hokx = K.p2.fst(ExpOk(x, n), ExpOk(y, n), hok0)
      +hoky = K.p2.snd(ExpOk(x, n), ExpOk(y, n), hok0)
      wop(PutRes(n, top, two, t12, vs, cs, bank, w, d, t, r, Cd.Exp.put(e, d, t, r), add.budget(x, y), c, m, pc, acc, mgs, mxs, mqs, most))(
        op_turn => wxy =>
          wxy(PutRes(n, top, two, t12, vs, cs, bank, w, d, t, r, Cd.Exp.put(e, d, t, r), add.budget(x, y), c, m, pc, acc, mgs, mxs, mqs, most))(
            wx => wy =>
              {\{Tuple: +xw6 => \{Tuple: +yw4 => +s22 => (-t18 = Nt.Op.run(op, xw6, yw4); (-t14 = K.P2({t13 == Some{yw4} : Maybe<&2, Nt.Wd>}, {t18 == Some{w} : Maybe<&2, Nt.Wd>}); (+fp2 = Fr.fp.of2(cs, top, bank); +u2 = Cd.Exp.next(x, True{}, t); +ok2 = Cd.Exp.ok2(x, True{}, t); +xr2 = Cd.Exp.ref(x, True{}, t); +yr2 = Cd.Exp.ref(y, ok2, u2); +calc = Cd.Op.calc(op, xr2, yr2); +q0 = Cd.Calc.put(calc, d, r); +p02 = Cd.Exp.need(y, ok2, u2, q0); +evx4 = K.p2.fst({t15 == Some{xw6} : Maybe<&2, Nt.Wd>}, t14, s22); +s32 = K.p2.snd({t15 == Some{xw6} : Maybe<&2, Nt.Wd>}, t14, s22); +evy3 = K.p2.fst({t13 == Some{yw4} : Maybe<&2, Nt.Wd>}, {t18 == Some{w} : Maybe<&2, Nt.Wd>}, s32); +hop = K.p2.snd({t13 == Some{yw4} : Maybe<&2, Nt.Wd>}, {t18 == Some{w} : Maybe<&2, Nt.Wd>}, s32); +nrx2 = need.of_put(x, True{}, t, p02, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, xw6, Exp.budget(x), c, m, pc, kc, acc, mgs, mxs, mqs, most, hgs, hvs_t, ht_top, htop0, hokx, evx4, hi, hb0, at, _ => htop_px3 => hbpx3 => exp.put(x, t, t, Cd.Exp.need(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t), t16), n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, xw6, c, m, pc, kc, acc, mgs, mxs, mqs, most, hgs, hvs_t, hvs_t, ht_top, htop_px3, hsp, hbool, hokx, wx, evx4, hi, hbpx3, at)); need.seq.put(x, True{}, t, t, d, p02, r, n, top, two, t12, vs, cs, bank, xw6, w, Exp.budget(x), Nat.add(Exp.budget(y), 4n), c, m, pc, acc, mgs, mxs, mqs, most, K.le.refl(t), nrx2, +k14 => +m14 => +kc14 => +xl3 => +xh3 => _ => _ => _ => _ => +hi14 => rx3 => rmx12 => +rbx_u2 => nax3 => _ => +htu2 => +hutop4 => htop_p4 => hbp13 => +at14 => (+t19 = Md.Steps(k14, c, most); (+pc13 = JumpTarget.count2(pc, x, t, p02); +hvs_u3 = K.le.trans(List.length(&2, Nt.Wd, vs), t, u2, hvs_t, htu2); +nry2 = need.of_put(y, ok2, u2, q0, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, yw4, Exp.budget(y), t19, m14, pc13, kc14, acc, mgs, mxs, mqs, most, hgs, hvs_u3, hutop4, htop_p4, hoky, evy3, hi14, hbp13, at14, _ => htop_py3 => hbpy3 => exp.put(y, Cd.Exp.next(x, True{}, t), Cd.Exp.next(x, True{}, t), t16, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, yw4, t19, m14, pc13, kc14, acc, mgs, mxs, mqs, most, hgs, hvs_u3, hvs_u3, hutop4, htop_py3, hsp, hbool, hoky, wy, evy3, hi14, hbpy3, at14)); need.seq.put(y, ok2, u2, t, d, q0, r, n, top, two, t12, vs, cs, bank, yw4, w, Exp.budget(y), 4n, t19, m14, pc13, acc, mgs, mxs, mqs, most, htu2, nry2, +k22 => +m22 => kc22 => +yl2 => +yh2 => _ => s1_22 => sr_22 => kb_u2 => hi22 => ry2 => +rmy22 => rby_u22 => nay2 => hy_lv2 => _ => hu2top2 => _ => hbq2 => at22 => (+t17 = Md.Steps.of3(k22, k14, c, most); (+pc22 = JumpTarget.count(pc13, p02, q0); +rmx22 = ref.match.keep_below(xr2, n, m14, m22, fp2, u2, xl3, xh3, s1_22, sr_22, kb_u2, rbx_u2, rmx12); +hcomp2 = compat.ok2(ok2, xr2, yr2, n, m22, fp2, xl3, xh3, yl2, yh2, {==}, hy_lv2, rmx22, rmy22); +rbx_top2 = ref_bound.mono(xr2, u2, top, hutop4, rbx_u2); +rby_top2 = ref_bound.mono(yr2, Cd.Exp.next(y, ok2, u2), top, hu2top2, rby_u22); +pr = calc.put(calc, d, r, n, top, two, t12, vs, cs, bank, w, t17, m22, pc22, kc22, acc, mgs, mxs, mqs, most, hgs, hvs_d, hd, hsp, op_turn(xr2)(yr2)(xw6)(yw4)(w)(xl3)(xh3)(yl2)(yh2)(m22)(fp2)(top)(hbool)(nax3)(nay2)(hcomp2)(rbx_top2)(rby_top2)(rmx22)(rmy22)(rx3)(ry2)(hop), hi22, hbq2, at22); put.narrow(n, top, two, t12, vs, cs, bank, w, d, t, top, r, q0, 4n, t17, m22, pc22, acc, mgs, mxs, mqs, most, ht_top, put.weaken(n, top, two, t12, vs, cs, bank, w, d, top, r, q0, Calc.budget(calc), 4n, t17, m22, pc22, acc, mgs, mxs, mqs, most, {\{Cd.Calc: _ => _ => _ => {==}; \{Cd.Calc.two: _ => _ => _ => _ => _ => {==}; \{}}} : @c2: Cd.Calc -> Li.Le(Calc.budget(c2), 4n)}(calc), pr))))))))))); \{}}; \{}} : @sxy3: Sigma<&2, &2, Nt.Wd, xw7 => Sigma<&2, &2, Nt.Wd, yw5 => K.P2({t15 == Some{xw7} : Maybe<&2, Nt.Wd>}, K.P2({t13 == Some{yw5} : Maybe<&2, Nt.Wd>}, {Nt.Op.run(op, xw7, yw5) == Some{w} : Maybe<&2, Nt.Wd>}))>> -> PutRes(n, top, two, t12, vs, cs, bank, w, d, t, r, Cd.Exp.put(Nt.Exp.op{op, x, y}, d, t, r), add.budget(x, y), c, m, pc, acc, mgs, mxs, mqs, most)}(exp.op.some(op, t15, t13, w, ev0))))
    case Nt.Exp.if{+op, +x, +y, +a, +b} htop0 +hok0 wif ev0 hb0:
      -t22 = K.P2(ExpOk(a, n), ExpOk(b, n))
      +t21: Nt.State = Nt.State{ws, gs, pg, cap, oks}
      -t20 = K.P2(ExpOk(y, n), t22)
      +hd = K.le.trans(1n+d, Out.top(Cd.Exp.put(e, d, t, r)), top,
        fst.Le(d, e, t, r), htop0)
      +htok = K.p2.fst(TestOk(op, n), K.P2(ExpOk(x, n), t20), hok0)
      +hok1 = K.p2.snd(TestOk(op, n), K.P2(ExpOk(x, n), t20), hok0)
      +hokx = K.p2.fst(ExpOk(x, n), t20, hok1)
      +hok2 = K.p2.snd(ExpOk(x, n), t20, hok1)
      +hoky = K.p2.fst(ExpOk(y, n), t22, hok2)
      +hok3 = K.p2.snd(ExpOk(y, n), t22, hok2)
      +hoka = K.p2.fst(ExpOk(a, n), ExpOk(b, n), hok3)
      +hokb = K.p2.snd(ExpOk(a, n), ExpOk(b, n), hok3)
      wif(PutRes(n, top, two, t21, vs, cs, bank, w, d, t, r, Cd.Exp.put(e, d, t, r), add.budget3(x, y, a, b), c, m, pc, acc, mgs, mxs, mqs, most))(
        test_val => w_all =>
          w_all(PutRes(n, top, two, t21, vs, cs, bank, w, d, t, r, Cd.Exp.put(e, d, t, r), add.budget3(x, y, a, b), c, m, pc, acc, mgs, mxs, mqs, most))(
            wxy => wab =>
              wxy(PutRes(n, top, two, t21, vs, cs, bank, w, d, t, r, Cd.Exp.put(e, d, t, r), add.budget3(x, y, a, b), c, m, pc, acc, mgs, mxs, mqs, most))(
                wx => wy =>
                  wab(PutRes(n, top, two, t21, vs, cs, bank, w, d, t, r, Cd.Exp.put(e, d, t, r), add.budget3(x, y, a, b), c, m, pc, acc, mgs, mxs, mqs, most))(
                    wa => wb =>
                      exp.put.if.of(op, x, y, a, b, d, t, r, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, w, c, m, pc, kc, acc, mgs, mxs, mqs, most,
                        hgs, hvs_d, hvs_t, ht_top, hd, htop0, hsp, hbool, htok, hokx, hoky, test_val, hi, hb0, at,
                        xw => evx => htop_px => hbpx =>
                          exp.put(x, t, t, Cd.Exp.need(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t), put.steps(op, x, t, y, a, d, r, b)), n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, xw, c, m, pc, kc, acc, mgs, mxs, mqs, most,
                            hgs, hvs_t, hvs_t, ht_top, htop_px, hsp, hbool, hokx, wx, evx, hi, hbpx, at),
                        yw => k1 => m1 => pc1 => kc1 => evy => +hvs_u => hutop => htop_py => hi1 => hbpy => at1 =>
                          exp.put(y, Cd.Exp.next(x, True{}, t), Cd.Exp.next(x, True{}, t), put.steps(op, x, t, y, a, d, r, b), n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, yw, Md.Steps(k1, c, most), m1, pc1, kc1, acc, mgs, mxs, mqs, most,
                            hgs, hvs_u, hvs_u, hutop, htop_py, hsp, hbool, hoky, wy, evy, hi1, hbpy, at1),
                        ca => ma => pca => kca => eva => htop_h => hia => hbha => ata =>
                          exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r)), n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, w, ca, ma, pca, kca, acc, mgs, mxs, mqs, most,
                            hgs, hvs_d, hvs_t, ht_top, htop_h, hsp, hbool, hoka, wa, eva, hia, hbha, ata),
                        cb => mb => pcb => kcb => evb => htop_m => hib => hbmb => atb =>
                          exp.put(b, d, t, r, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, w, cb, mb, pcb, kcb, acc, mgs, mxs, mqs, most,
                            hgs, hvs_d, hvs_t, ht_top, htop_m, hsp, hbool, hokb, wb, evb, hib, hbmb, atb),
                        exp.if.some(op, Nt.Exp.run(x, vs, ws, gs, pg), Nt.Exp.run(y, vs, ws, gs, pg), Nt.Exp.run(a, vs, ws, gs, pg), Nt.Exp.run(b, vs, ws, gs, pg), w, ev0))))))
