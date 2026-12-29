import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Program/impl.bend as Pg
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/word.bend as Wd
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/double.bend as Do
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Names/proof.bend as Nmp
import ../../../../Compiler/Native/impl.bend as Nt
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
import ../../Machine/proofs/floats/linear.bend as Li
import ../../Machine/proofs/floats/group.bend as Gr
import ../../Machine/proofs/floats/numbers.bend as Nu
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/live.bend as Lv
import ../../Machine/proofs/host/low.bend as Lo
import ../../Machine/proofs/host/rest.bend as Hr
import ../../Machine/proofs/host/over.bend as Ov
import ../../Machine/proofs/host/act.bend as Ac
import ../../Machine/proofs/host/awake.bend as Aw
import ../../Code/impl.bend as Cd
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

# L8 Expression Evaluation Simulation
# ===================================
#
# Proves machine simulation for Exp.place/Exp.ref, Steps.put, Load.put, Field.put
# (including Special.field), Calc.put, Exp.byte, Exp.put, and Exp.need, parameterized
# cleanly over abstract OpTurn and TestVal witnesses for Nt.Exp.op and Nt.Exp.if.

# Section 1: Out helpers, JumpTarget algebra, Block peeling, and Out.top monotonicity
# -----------------------------------------------------------------------------------

def Out.xs(o: Cd.Out) -> List<&2, Cd.Instr>:
  match o:
    case Cd.Out{_, _, xs}:
      xs

def Out.top(o: Cd.Out) -> Nat:
  match o:
    case Cd.Out{_, top, _}:
      top

def Nums.ls(n: Re.Nums) -> Nm.Trie<U32>:
  match n:
    case Re.Nums{_, ls}:
      ls

def u32.inc.add(+x: U32) -> {U32.inc(x) == U32.add(x, 1) : U32}:
  +n = U32.to_nat(x)
  +e1 : {x == Gr.U(n) : U32} =
    Equal.trans(U32, x, U32.from_nat(n), Gr.U(n), Equal.sym(U32, U32.from_nat(n), x, Na.from.to(x)), N.u32.from(n))
  %Na.from.to(x) : {U32.inc(_) == U32.add(x, 1) : U32}
  %Equal.sym(U32, x, Gr.U(n), e1) : {U32.from_nat(1n+n) == U32.add(_, 1) : U32}
  %Equal.sym(U32, U32.from_nat(1n+n), Gr.U(1n+n), N.u32.from(1n+n)) : {_ == U32.add(Gr.U(n), 1) : U32}
  Gr.eq([n], [], Gr.G.n{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}}, Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.k{1}}, {==})

def u32.shl.add(+x: U32) -> {U32.shl(x) == U32.add(x, x) : U32}:
  +n = U32.to_nat(x)
  +e1 : {x == Gr.U(n) : U32} =
    Equal.trans(U32, x, U32.from_nat(n), Gr.U(n), Equal.sym(U32, U32.from_nat(n), x, Na.from.to(x)), N.u32.from(n))
  %Equal.sym(U32, x, Gr.U(n), e1) : {U32.shl(_) == U32.add(_, _) : U32}
  Equal.trans(U32, U32.shl(Gr.U(n)), Gr.U(Nat.double(n)), U32.add(Gr.U(n), Gr.U(n)),
    Equal.cong(Word(32n), U32, w => U32{w}, Word.shl(32n, N.from(32n, n)), N.from(32n, Nat.double(n)), Q.shl.one(32n, n)),
    Equal.trans(U32, Gr.U(Nat.double(n)), Gr.U(Nat.add(n, n)), U32.add(Gr.U(n), Gr.U(n)),
      Equal.cong(Nat, U32, k => Gr.U(k), Nat.double(n), Nat.add(n, n), Fr.dbl.add(n)),
      Gr.nat(n, n)))

def u32.shln2.add(+x: U32) -> {U32.shln(x, 2n) == U32.add(U32.add(x, x), U32.add(x, x)) : U32}:
  Equal.trans(U32, U32.shl(U32.shl(x)), U32.add(U32.shl(x), U32.shl(x)), U32.add(U32.add(x, x), U32.add(x, x)),
    u32.shl.add(U32.shl(x)),
    (%Equal.sym(U32, U32.shl(x), U32.add(x, x), u32.shl.add(x)) : {U32.add(_, _) == U32.add(U32.add(x, x), U32.add(x, x)) : U32}; {==}))

def JumpTarget(pc: U32, cnt: U32, k: U32) -> U32:
  U32.add(pc, U32.shln(U32.sub(cnt, k), 2n))

def jump.refl(+pc: U32, +c: U32) -> {JumpTarget(pc, c, c) == pc : U32}:
  %Equal.sym(U32, U32.shln(U32.sub(c, c), 2n), U32.add(U32.add(U32.sub(c, c), U32.sub(c, c)), U32.add(U32.sub(c, c), U32.sub(c, c))), u32.shln2.add(U32.sub(c, c))) :
    {U32.add(pc, _) == pc : U32}
  Gr.eq([], [pc, c],
    Gr.G.a{Gr.G.v{0n}, Gr.G.a{Gr.G.a{Gr.G.s{Gr.G.v{1n}, Gr.G.v{1n}}, Gr.G.s{Gr.G.v{1n}, Gr.G.v{1n}}}, Gr.G.a{Gr.G.s{Gr.G.v{1n}, Gr.G.v{1n}}, Gr.G.s{Gr.G.v{1n}, Gr.G.v{1n}}}}},
    Gr.G.v{0n}, {==})

def jump.step(+pc: U32, +cnt: U32, +k: U32) -> {JumpTarget(U32.add(pc, 4), cnt, k) == JumpTarget(pc, U32.inc(cnt), k) : U32}:
  +d1 = U32.sub(cnt, k)
  +d2 = U32.sub(U32.inc(cnt), k)
  %Equal.sym(U32, U32.shln(d1, 2n), U32.add(U32.add(d1, d1), U32.add(d1, d1)), u32.shln2.add(d1)) :
    {U32.add(U32.add(pc, 4), _) == U32.add(pc, U32.shln(d2, 2n)) : U32}
  %Equal.sym(U32, U32.shln(d2, 2n), U32.add(U32.add(d2, d2), U32.add(d2, d2)), u32.shln2.add(d2)) :
    {U32.add(U32.add(pc, 4), U32.add(U32.add(d1, d1), U32.add(d1, d1))) == U32.add(pc, _) : U32}
  %Equal.sym(U32, U32.inc(cnt), U32.add(cnt, 1), u32.inc.add(cnt)) :
    {U32.add(U32.add(pc, 4), U32.add(U32.add(d1, d1), U32.add(d1, d1))) == U32.add(pc, U32.add(U32.add(U32.sub(_, k), U32.sub(_, k)), U32.add(U32.sub(_, k), U32.sub(_, k)))) : U32}
  Gr.eq([], [pc, cnt, k],
    Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.k{4}}, Gr.G.a{Gr.G.a{Gr.G.s{Gr.G.v{1n}, Gr.G.v{2n}}, Gr.G.s{Gr.G.v{1n}, Gr.G.v{2n}}}, Gr.G.a{Gr.G.s{Gr.G.v{1n}, Gr.G.v{2n}}, Gr.G.s{Gr.G.v{1n}, Gr.G.v{2n}}}}},
    Gr.G.a{Gr.G.v{0n}, Gr.G.a{Gr.G.a{Gr.G.s{Gr.G.a{Gr.G.v{1n}, Gr.G.k{1}}, Gr.G.v{2n}}, Gr.G.s{Gr.G.a{Gr.G.v{1n}, Gr.G.k{1}}, Gr.G.v{2n}}}, Gr.G.a{Gr.G.s{Gr.G.a{Gr.G.v{1n}, Gr.G.k{1}}, Gr.G.v{2n}}, Gr.G.s{Gr.G.a{Gr.G.v{1n}, Gr.G.k{1}}, Gr.G.v{2n}}}}},
    {==})

def jump.inc.self(+pc: U32, +cnt: U32) -> {U32.add(pc, 4) == JumpTarget(pc, U32.inc(cnt), cnt) : U32}:
  Equal.trans(U32, U32.add(pc, 4), JumpTarget(U32.add(pc, 4), cnt, cnt), JumpTarget(pc, U32.inc(cnt), cnt),
    Equal.sym(U32, JumpTarget(U32.add(pc, 4), cnt, cnt), U32.add(pc, 4), jump.refl(U32.add(pc, 4), cnt)),
    jump.step(pc, cnt, cnt))

def jump.trans(+pc: U32, +a: U32, +b: U32, +c: U32) -> {JumpTarget(JumpTarget(pc, a, b), b, c) == JumpTarget(pc, a, c) : U32}:
  +d1 = U32.sub(a, b)
  +d2 = U32.sub(b, c)
  +d3 = U32.sub(a, c)
  %Equal.sym(U32, U32.shln(d1, 2n), U32.add(U32.add(d1, d1), U32.add(d1, d1)), u32.shln2.add(d1)) :
    {U32.add(U32.add(pc, _), U32.shln(d2, 2n)) == U32.add(pc, U32.shln(d3, 2n)) : U32}
  %Equal.sym(U32, U32.shln(d2, 2n), U32.add(U32.add(d2, d2), U32.add(d2, d2)), u32.shln2.add(d2)) :
    {U32.add(U32.add(pc, U32.add(U32.add(d1, d1), U32.add(d1, d1))), _) == U32.add(pc, U32.shln(d3, 2n)) : U32}
  %Equal.sym(U32, U32.shln(d3, 2n), U32.add(U32.add(d3, d3), U32.add(d3, d3)), u32.shln2.add(d3)) :
    {U32.add(U32.add(pc, U32.add(U32.add(d1, d1), U32.add(d1, d1))), U32.add(U32.add(d2, d2), U32.add(d2, d2))) == U32.add(pc, _) : U32}
  Gr.eq([], [pc, a, b, c],
    Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.a{Gr.G.a{Gr.G.s{Gr.G.v{1n}, Gr.G.v{2n}}, Gr.G.s{Gr.G.v{1n}, Gr.G.v{2n}}}, Gr.G.a{Gr.G.s{Gr.G.v{1n}, Gr.G.v{2n}}, Gr.G.s{Gr.G.v{1n}, Gr.G.v{2n}}}}},
      Gr.G.a{Gr.G.a{Gr.G.s{Gr.G.v{2n}, Gr.G.v{3n}}, Gr.G.s{Gr.G.v{2n}, Gr.G.v{3n}}}, Gr.G.a{Gr.G.s{Gr.G.v{2n}, Gr.G.v{3n}}, Gr.G.s{Gr.G.v{2n}, Gr.G.v{3n}}}}},
    Gr.G.a{Gr.G.v{0n}, Gr.G.a{Gr.G.a{Gr.G.s{Gr.G.v{1n}, Gr.G.v{3n}}, Gr.G.s{Gr.G.v{1n}, Gr.G.v{3n}}}, Gr.G.a{Gr.G.s{Gr.G.v{1n}, Gr.G.v{3n}}, Gr.G.s{Gr.G.v{1n}, Gr.G.v{3n}}}}},
    {==})

def number.k(n: Re.Nums, +x: U32) -> {Re.Number(n, Cd.Word32.k{x}) == x : U32}:
  match n:
    case Re.Nums{_, _}:
      {==}

def jump.far(+n: Re.Nums, +pc: U32, +k: U32, +r: Cd.Out) ->
  {U32.add(pc, Re.Number(n, Cd.Far(k, r))) == JumpTarget(pc, U32.inc(Cd.Out.count(r)), k) : U32}:
  %Equal.sym(U32, Re.Number(n, Cd.Word32.k{U32.shln(U32.sub(U32.inc(Cd.Out.count(r)), k), 2n)}), U32.shln(U32.sub(U32.inc(Cd.Out.count(r)), k), 2n),
    number.k(n, U32.shln(U32.sub(U32.inc(Cd.Out.count(r)), k), 2n))) :
    {U32.add(pc, _) == JumpTarget(pc, U32.inc(Cd.Out.count(r)), k) : U32}
  {==}

def out.count.ins(r: Cd.Out, +i: Cd.Instr) -> {Cd.Out.count(Cd.Out.ins(r, i)) == U32.inc(Cd.Out.count(r)) : U32}:
  match r:
    case Cd.Out{_, _, _}:
      {==}

def out.count.uses(r: Cd.Out, +d: Nat) -> {Cd.Out.count(Cd.Out.uses(r, d)) == Cd.Out.count(r) : U32}:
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
    Sigma<&2, &2, U32, kc2 => Bl.Block(Out.xs(r), n, m, JumpTarget(pc, Cd.Out.count(o), Cd.Out.count(r)), kc2)>

def peel.refl(+r: Cd.Out) -> Peel(r, r):
  +n => +m => +pc => +kc => hb =>
    (kc, (%Equal.sym(U32, JumpTarget(pc, Cd.Out.count(r), Cd.Out.count(r)), pc, jump.refl(pc, Cd.Out.count(r))) : Bl.Block(Out.xs(r), n, m, _, kc); hb))

def peel.ins.of(+cnt: U32, +xs: List<&2, Cd.Instr>, +x: Cd.Ref, +y: Cd.Ref, +o: Ma.Op, +e: U32, +d: Cd.Word32,
  +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32,
  hb: Bl.Block(Con{Cd.Instr{o, x, y, e, d}, xs}, n, m, pc, kc)) ->
  Sigma<&2, &2, U32, kc2 => Bl.Block(xs, n, m, JumpTarget(pc, U32.inc(cnt), cnt), kc2)>:
  (_, hb1) = hb
  (_, hr) = hb1
  +at = U32.sub(kc, pc)
  +mx = Cd.Ref.mode(x, at)
  +my = Cd.Ref.mode(y, U32.add(at, Cd.Mode.size(mx)))
  (U32.add(kc, Bl.Mode.consts(mx, my)),
   (%jump.inc.self(pc, cnt) : Bl.Block(xs, n, m, _, U32.add(kc, Bl.Mode.consts(mx, my))); hr))

def peel.ins(r: Cd.Out, i: Cd.Instr) -> Peel(Cd.Out.ins(r, i), r):
  match r i:
    case Cd.Out{+cnt, _, +xs} Cd.Instr{+o, +x, +y, +e, +d}:
      +n => +m => +pc => +kc => hb => peel.ins.of(cnt, xs, x, y, o, e, d, n, m, pc, kc, hb)

def peel.uses(o: Cd.Out, +d: Nat) -> Peel(Cd.Out.uses(o, d), o):
  match o:
    case Cd.Out{+cnt, _, +xs}:
      +n => +m => +pc => +kc => hb =>
        (kc, (%Equal.sym(U32, JumpTarget(pc, cnt, cnt), pc, jump.refl(pc, cnt)) : Bl.Block(xs, n, m, _, kc); hb))

def peel.trans.of2(+a: Cd.Out, +b: Cd.Out, +c: Cd.Out, +n: Re.Nums, +m: Mm.Buffers, +pc: U32,
  r2: Sigma<&2, &2, U32, kc2 => Bl.Block(Out.xs(c), n, m, JumpTarget(JumpTarget(pc, Cd.Out.count(a), Cd.Out.count(b)), Cd.Out.count(b), Cd.Out.count(c)), kc2)>) ->
  Sigma<&2, &2, U32, kc2 => Bl.Block(Out.xs(c), n, m, JumpTarget(pc, Cd.Out.count(a), Cd.Out.count(c)), kc2)>:
  (+kc2, hb2) = r2
  (kc2, (%jump.trans(pc, Cd.Out.count(a), Cd.Out.count(b), Cd.Out.count(c)) : Bl.Block(Out.xs(c), n, m, _, kc2); hb2))

def peel.trans.of(+a: Cd.Out, +b: Cd.Out, +c: Cd.Out, +n: Re.Nums, +m: Mm.Buffers, +pc: U32,
  pb: Peel(b, c),
  r1: Sigma<&2, &2, U32, kc1 => Bl.Block(Out.xs(b), n, m, JumpTarget(pc, Cd.Out.count(a), Cd.Out.count(b)), kc1)>) ->
  Sigma<&2, &2, U32, kc2 => Bl.Block(Out.xs(c), n, m, JumpTarget(pc, Cd.Out.count(a), Cd.Out.count(c)), kc2)>:
  (+kc1, hb1) = r1
  peel.trans.of2(a, b, c, n, m, pc, pb(n)(m)(JumpTarget(pc, Cd.Out.count(a), Cd.Out.count(b)))(kc1)(hb1))

def peel.trans(+a: Cd.Out, +b: Cd.Out, +c: Cd.Out, pa: Peel(a, b), pb: Peel(b, c)) -> Peel(a, c):
  +n => +m => +pc => +kc => hb => peel.trans.of(a, b, c, n, m, pc, pb, pa(n)(m)(pc)(kc)(hb))

def peel.put(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Nat, +r: Cd.Out) -> Peel(Cd.Put(o, x, y, d, r), r):
  peel.ins(r, Cd.Instr{o, x, y, 0, Cd.Word32.k{U32.from_nat(d)}})

def peel.give(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Nat, +r: Cd.Out) -> Peel(Cd.Give(o, x, y, d, r), r):
  peel.trans(Cd.Give(o, x, y, d, r), Cd.Put(o, x, y, d, r), r,
    peel.uses(Cd.Put(o, x, y, d, r), d), peel.put(o, x, y, d, r))

def peel.test(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +k: U32, +r: Cd.Out) -> Peel(Cd.Test(o, x, y, k, r), r):
  peel.ins(r, Cd.Instr{o, x, y, 0, Cd.Far(k, r)})

def peel.go(+k: U32, +r: Cd.Out) -> Peel(Cd.Go(k, r), r):
  peel.ins(r, Cd.Instr{Ma.Op.go{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Far(k, r)})

def peel.calc(c: Cd.Calc, +d: Nat, +r: Cd.Out) -> Peel(Cd.Calc.put(c, d, r), r):
  match c:
    case Cd.Calc{+o, +x, +y}:
      peel.give(o, x, y, d, r)
    case Cd.Calc.two{+o, +x, +y, +p, +z}:
      peel.trans(Cd.Give(o, x, y, d, Cd.Give(p, Cd.Ref.local{d}, z, d, r)), Cd.Give(p, Cd.Ref.local{d}, z, d, r), r,
        peel.give(o, x, y, d, Cd.Give(p, Cd.Ref.local{d}, z, d, r)),
        peel.give(p, Cd.Ref.local{d}, z, d, r))

def peel.load(+x: Cd.Ref, +i: Nat, +d: Nat, +r: Cd.Out) -> Peel(Cd.Load.put(x, i, d, r), r):
  peel.give(Ma.Op.load{}, x, Cd.Num(i), d, r)

def peel.field.sp(+s0: Nt.Special, +i: Nat, +x: Cd.Ref, +d: Nat, +r: Cd.Out) ->
  Peel(Cd.Test(Ma.Op.kind{}, x, Cd.Packed(), Cd.Out.count(Cd.Load.put(x, i, d, r)), Cd.Calc.put(Cd.Special.field(s0, i, x), d, Cd.Go(Cd.Out.count(r), Cd.Load.put(x, i, d, r)))), r):
  +cell = Cd.Load.put(x, i, d, r)
  +g = Cd.Go(Cd.Out.count(r), cell)
  +cp = Cd.Calc.put(Cd.Special.field(s0, i, x), d, g)
  peel.trans(Cd.Test(Ma.Op.kind{}, x, Cd.Packed(), Cd.Out.count(cell), cp), cp, r,
    peel.test(Ma.Op.kind{}, x, Cd.Packed(), Cd.Out.count(cell), cp),
    peel.trans(cp, g, r, peel.calc(Cd.Special.field(s0, i, x), d, g),
      peel.trans(g, cell, r, peel.go(Cd.Out.count(r), cell), peel.load(x, i, d, r))))

def peel.field(s: Nt.Special, +i: Nat, +x: Cd.Ref, +d: Nat, +r: Cd.Out) -> Peel(Cd.Field.put(s, i, x, d, r), r):
  match s:
    case Nt.Special.none{}:
      peel.load(x, i, d, r)
    case Nt.Special.zero{}:
      peel.field.sp(Nt.Special.zero{}, i, x, d, r)
    case Nt.Special.succ{}:
      peel.field.sp(Nt.Special.succ{}, i, x, d, r)
    case Nt.Special.wnil{}:
      peel.field.sp(Nt.Special.wnil{}, i, x, d, r)
    case Nt.Special.wcon{}:
      peel.field.sp(Nt.Special.wcon{}, i, x, d, r)
    case Nt.Special.u32{}:
      peel.field.sp(Nt.Special.u32{}, i, x, d, r)

def peel.steps(ss: List<&2, Cd.Step>, +h: U32, +k: U32, +r: Cd.Out) -> Peel(Cd.Steps.put(ss, h, k, r), r):
  match ss:
    case Nil{}:
      peel.refl(r)
    case Con{Cd.Step.need{+o, +x, +y}, +rest}:
      peel.trans(Cd.Test(o, x, y, k, Cd.Steps.put(rest, h, k, r)), Cd.Steps.put(rest, h, k, r), r,
        peel.test(o, x, y, k, Cd.Steps.put(rest, h, k, r)), peel.steps(rest, h, k, r))
    case Con{Cd.Step.hit{+o, +x, +y}, +rest}:
      peel.trans(Cd.Test(Ma.Op.no{o}, x, y, h, Cd.Steps.put(rest, h, k, r)), Cd.Steps.put(rest, h, k, r), r,
        peel.test(Ma.Op.no{o}, x, y, h, Cd.Steps.put(rest, h, k, r)), peel.steps(rest, h, k, r))

def peel.pick(b: Bool, +a: Cd.Out, +c: Cd.Out, +r: Cd.Out, pa: Peel(a, r), pc: Peel(c, r)) -> Peel(Bool.pick(Cd.Out, b, a, c), r):
  match b:
    case True{}:
      pa
    case False{}:
      pc

def peel.need.if(b: Bool, +e: Nt.Exp, +t: Nat, +p: Cd.Out, +r: Cd.Out,
  pp: Peel(p, r), pe: Peel(Cd.Exp.put(e, t, t, p), p)) ->
  Peel(Bool.pick(Cd.Out, b, p, Cd.Exp.put(e, t, t, p)), r):
  match b:
    case True{}:
      pp
    case False{}:
      peel.trans(Cd.Exp.put(e, t, t, p), p, r, pe, pp)

def peel.exp(e: Nt.Exp, +d: Nat, +t: Nat, +r: Cd.Out) -> Peel(Cd.Exp.put(e, d, t, r), r):
  match e:
    case Nt.Exp.loc{+i}:
      peel.give(Ma.Op.move{}, Cd.Ref.local{i}, Cd.Ref.any{}, d, r)
    case Nt.Exp.imm{+w}:
      peel.give(Ma.Op.move{}, Cd.Wd.ref(w), Cd.Ref.any{}, d, r)
    case Nt.Exp.reg{+i}:
      peel.give(Ma.Op.move{}, Cd.Ref.reg{U32.add(8, U32.from_nat(i))}, Cd.Ref.any{}, d, r)
    case Nt.Exp.load{+x, +i}:
      peel.pick(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(Nt.Exp.load{x, i}, True{})),
        Cd.Give(Ma.Op.move{}, Cd.Exp.ref(Nt.Exp.load{x, i}, True{}, t), Cd.Ref.any{}, d, r),
        Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, False{})), Cd.Load.put(Cd.Exp.ref(x, False{}, t), i, d, r),
          Cd.Exp.put(x, t, t, Cd.Load.put(Cd.Ref.local{t}, i, d, r))),
        r,
        peel.give(Ma.Op.move{}, Cd.Exp.ref(Nt.Exp.load{x, i}, True{}, t), Cd.Ref.any{}, d, r),
        peel.pick(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, False{})),
          Cd.Load.put(Cd.Exp.ref(x, False{}, t), i, d, r),
          Cd.Exp.put(x, t, t, Cd.Load.put(Cd.Ref.local{t}, i, d, r)),
          r,
          peel.load(Cd.Exp.ref(x, False{}, t), i, d, r),
          peel.trans(Cd.Exp.put(x, t, t, Cd.Load.put(Cd.Ref.local{t}, i, d, r)), Cd.Load.put(Cd.Ref.local{t}, i, d, r), r,
            peel.exp(x, t, t, Cd.Load.put(Cd.Ref.local{t}, i, d, r)), peel.load(Cd.Ref.local{t}, i, d, r))))
    case Nt.Exp.field{+k, +x, +i}:
      +o = Cd.Field.put(Nt.Special.of(k), i, Cd.Exp.ref(x, False{}, t), d, r)
      peel.need.if(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, False{})), x, t, o, r,
        peel.field(Nt.Special.of(k), i, Cd.Exp.ref(x, False{}, t), d, r),
        peel.exp(x, t, t, o))
    case Nt.Exp.byte{+x, +y}:
      +u = Cd.Exp.next(x, True{}, t)
      +ok = Cd.Exp.ok2(x, True{}, t)
      +o = Cd.Give(Ma.Op.byte{}, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), d, r)
      +p = Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(y, ok)), o, Cd.Exp.put(y, u, u, o))
      peel.need.if(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, True{})), x, t, p, r,
        peel.need.if(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(y, ok)), y, u, o, r,
          peel.give(Ma.Op.byte{}, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), d, r),
          peel.exp(y, u, u, o)),
        peel.exp(x, t, t, p))
    case Nt.Exp.op{+op, +x, +y}:
      +u = Cd.Exp.next(x, True{}, t)
      +ok = Cd.Exp.ok2(x, True{}, t)
      +q = Cd.Calc.put(Cd.Op.calc(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u)), d, r)
      +p = Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(y, ok)), q, Cd.Exp.put(y, u, u, q))
      peel.need.if(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, True{})), x, t, p, r,
        peel.need.if(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(y, ok)), y, u, q, r,
          peel.calc(Cd.Op.calc(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u)), d, r),
          peel.exp(y, u, u, q)),
        peel.exp(x, t, t, p))
    case Nt.Exp.if{+op, +x, +y, +a, +b}:
      +u = Cd.Exp.next(x, True{}, t)
      +ok = Cd.Exp.ok2(x, True{}, t)
      +m0 = Cd.Exp.put(b, d, t, r)
      +g0 = Cd.Go(Cd.Out.count(r), m0)
      +h0 = Cd.Exp.put(a, d, t, g0)
      +q = Cd.Steps.put(Cd.Test.steps(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u)), Cd.Out.count(h0), Cd.Out.count(m0), h0)
      +p = Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(y, ok)), q, Cd.Exp.put(y, u, u, q))
      peel.need.if(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, True{})), x, t, p, r,
        peel.need.if(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(y, ok)), y, u, q, r,
          peel.trans(q, h0, r,
            peel.steps(Cd.Test.steps(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u)), Cd.Out.count(h0), Cd.Out.count(m0), h0),
            peel.trans(h0, g0, r, peel.exp(a, d, t, g0),
              peel.trans(g0, m0, r, peel.go(Cd.Out.count(r), m0), peel.exp(b, d, t, r)))),
          peel.exp(y, u, u, q)),
        peel.exp(x, t, t, p))

def peel.need(+e: Nt.Exp, +ok: Bool, +t: Nat, +r: Cd.Out) -> Peel(Cd.Exp.need(e, ok, t, r), r):
  peel.need.if(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(e, ok)), e, t, r, r, peel.refl(r), peel.exp(e, t, t, r))

# Nat.max and Out.top monotonicity
# --------------------------------

def max.ge.l(a: Nat, b: Nat) -> Li.Le(a, Nat.max(a, b)):
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+p 0n:
      K.le.refl(p)
    case 1n+p 1n+q:
      max.ge.l(p, q)

def max.ge.r(a: Nat, b: Nat) -> Li.Le(b, Nat.max(a, b)):
  match a b:
    case 0n +b0:
      K.le.refl(b0)
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+q:
      max.ge.r(p, q)

def out.top.ins(r: Cd.Out, +i: Cd.Instr) -> {Out.top(Cd.Out.ins(r, i)) == Out.top(r) : Nat}:
  match r:
    case Cd.Out{_, _, _}:
      {==}

def out.top.uses(r: Cd.Out, +d: Nat) -> K.P2(Li.Le(1n+d, Out.top(Cd.Out.uses(r, d))), Li.Le(Out.top(r), Out.top(Cd.Out.uses(r, d)))):
  match r:
    case Cd.Out{_, +tp, _}:
      (max.ge.l(1n+d, tp), max.ge.r(1n+d, tp))

def out.top.give(+o: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Nat, +r: Cd.Out) ->
  K.P2(Li.Le(1n+d, Out.top(Cd.Give(o, x, y, d, r))), Li.Le(Out.top(r), Out.top(Cd.Give(o, x, y, d, r)))):
  +p = Cd.Put(o, x, y, d, r)
  +u = out.top.uses(p, d)
  +h1 = K.p2.fst(Li.Le(1n+d, Out.top(Cd.Out.uses(p, d))), Li.Le(Out.top(p), Out.top(Cd.Out.uses(p, d))), u)
  +h2 = K.p2.snd(Li.Le(1n+d, Out.top(Cd.Out.uses(p, d))), Li.Le(Out.top(p), Out.top(Cd.Out.uses(p, d))), u)
  (h1, (%out.top.ins(r, Cd.Instr{o, x, y, 0, Cd.Word32.k{U32.from_nat(d)}}) : Li.Le(_, Out.top(Cd.Out.uses(p, d))); h2))

def out.top.calc(c: Cd.Calc, +d: Nat, +r: Cd.Out) ->
  K.P2(Li.Le(1n+d, Out.top(Cd.Calc.put(c, d, r))), Li.Le(Out.top(r), Out.top(Cd.Calc.put(c, d, r)))):
  match c:
    case Cd.Calc{+o, +x, +y}:
      out.top.give(o, x, y, d, r)
    case Cd.Calc.two{+o, +x, +y, +p, +z}:
      +r1 = Cd.Give(p, Cd.Ref.local{d}, z, d, r)
      +g1 = out.top.give(o, x, y, d, r1)
      +g2 = out.top.give(p, Cd.Ref.local{d}, z, d, r)
      +h1 = K.p2.fst(Li.Le(1n+d, Out.top(Cd.Give(o, x, y, d, r1))), Li.Le(Out.top(r1), Out.top(Cd.Give(o, x, y, d, r1))), g1)
      +h2 = K.p2.snd(Li.Le(1n+d, Out.top(Cd.Give(o, x, y, d, r1))), Li.Le(Out.top(r1), Out.top(Cd.Give(o, x, y, d, r1))), g1)
      +h3 = K.p2.snd(Li.Le(1n+d, Out.top(r1)), Li.Le(Out.top(r), Out.top(r1)), g2)
      (h1, K.le.trans(Out.top(r), Out.top(r1), Out.top(Cd.Give(o, x, y, d, r1)), h3, h2))

def out.top.load(+x: Cd.Ref, +i: Nat, +d: Nat, +r: Cd.Out) ->
  K.P2(Li.Le(1n+d, Out.top(Cd.Load.put(x, i, d, r))), Li.Le(Out.top(r), Out.top(Cd.Load.put(x, i, d, r)))):
  out.top.give(Ma.Op.load{}, x, Cd.Num(i), d, r)

def out.top.field.sp(+s0: Nt.Special, +i: Nat, +x: Cd.Ref, +d: Nat, +r: Cd.Out) ->
  K.P2(Li.Le(1n+d, Out.top(Cd.Test(Ma.Op.kind{}, x, Cd.Packed(), Cd.Out.count(Cd.Load.put(x, i, d, r)), Cd.Calc.put(Cd.Special.field(s0, i, x), d, Cd.Go(Cd.Out.count(r), Cd.Load.put(x, i, d, r)))))),
       Li.Le(Out.top(r), Out.top(Cd.Test(Ma.Op.kind{}, x, Cd.Packed(), Cd.Out.count(Cd.Load.put(x, i, d, r)), Cd.Calc.put(Cd.Special.field(s0, i, x), d, Cd.Go(Cd.Out.count(r), Cd.Load.put(x, i, d, r))))))):
  +cell = Cd.Load.put(x, i, d, r)
  +g = Cd.Go(Cd.Out.count(r), cell)
  +cp = Cd.Calc.put(Cd.Special.field(s0, i, x), d, g)
  +ins : Cd.Instr = Cd.Instr{Ma.Op.kind{}, x, Cd.Packed(), 0, Cd.Far(Cd.Out.count(cell), cp)}
  +gc = out.top.calc(Cd.Special.field(s0, i, x), d, g)
  +gl = out.top.load(x, i, d, r)
  +hc1 = K.p2.fst(Li.Le(1n+d, Out.top(cp)), Li.Le(Out.top(g), Out.top(cp)), gc)
  +hc2 = K.p2.snd(Li.Le(1n+d, Out.top(cp)), Li.Le(Out.top(g), Out.top(cp)), gc)
  +hl2 = K.p2.snd(Li.Le(1n+d, Out.top(cell)), Li.Le(Out.top(r), Out.top(cell)), gl)
  +et : {Out.top(Cd.Test(Ma.Op.kind{}, x, Cd.Packed(), Cd.Out.count(cell), cp)) == Out.top(cp) : Nat} = out.top.ins(cp, ins)
  +eg : {Out.top(g) == Out.top(cell) : Nat} = out.top.ins(cell, Cd.Instr{Ma.Op.go{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Far(Cd.Out.count(r), cell)})
  ((%Equal.sym(Nat, Out.top(Cd.Test(Ma.Op.kind{}, x, Cd.Packed(), Cd.Out.count(cell), cp)), Out.top(cp), et) : Li.Le(1n+d, _); hc1),
   (%Equal.sym(Nat, Out.top(Cd.Test(Ma.Op.kind{}, x, Cd.Packed(), Cd.Out.count(cell), cp)), Out.top(cp), et) : Li.Le(Out.top(r), _);
    K.le.trans(Out.top(r), Out.top(g), Out.top(cp), (%Equal.sym(Nat, Out.top(g), Out.top(cell), eg) : Li.Le(Out.top(r), _); hl2), hc2)))

def out.top.field(s: Nt.Special, +i: Nat, +x: Cd.Ref, +d: Nat, +r: Cd.Out) ->
  K.P2(Li.Le(1n+d, Out.top(Cd.Field.put(s, i, x, d, r))), Li.Le(Out.top(r), Out.top(Cd.Field.put(s, i, x, d, r)))):
  match s:
    case Nt.Special.none{}:
      out.top.load(x, i, d, r)
    case Nt.Special.zero{}:
      out.top.field.sp(Nt.Special.zero{}, i, x, d, r)
    case Nt.Special.succ{}:
      out.top.field.sp(Nt.Special.succ{}, i, x, d, r)
    case Nt.Special.wnil{}:
      out.top.field.sp(Nt.Special.wnil{}, i, x, d, r)
    case Nt.Special.wcon{}:
      out.top.field.sp(Nt.Special.wcon{}, i, x, d, r)
    case Nt.Special.u32{}:
      out.top.field.sp(Nt.Special.u32{}, i, x, d, r)

def out.top.steps(ss: List<&2, Cd.Step>, +h: U32, +k: U32, +r: Cd.Out) ->
  {Out.top(Cd.Steps.put(ss, h, k, r)) == Out.top(r) : Nat}:
  match ss:
    case Nil{}:
      {==}
    case Con{Cd.Step.need{+o, +x, +y}, +rest}:
      +rs = Cd.Steps.put(rest, h, k, r)
      Equal.trans(Nat, Out.top(Cd.Test(o, x, y, k, rs)), Out.top(rs), Out.top(r),
        out.top.ins(rs, Cd.Instr{o, x, y, 0, Cd.Far(k, rs)}), out.top.steps(rest, h, k, r))
    case Con{Cd.Step.hit{+o, +x, +y}, +rest}:
      +rs = Cd.Steps.put(rest, h, k, r)
      Equal.trans(Nat, Out.top(Cd.Test(Ma.Op.no{o}, x, y, h, rs)), Out.top(rs), Out.top(r),
        out.top.ins(rs, Cd.Instr{Ma.Op.no{o}, x, y, 0, Cd.Far(h, rs)}), out.top.steps(rest, h, k, r))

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
  he: K.P2(Li.Le(1n+t, Out.top(Cd.Exp.put(e, t, t, p))), Li.Le(Out.top(p), Out.top(Cd.Exp.put(e, t, t, p))))) ->
  K.P2(Li.Le(1n+d, Out.top(Bool.pick(Cd.Out, b, p, Cd.Exp.put(e, t, t, p)))),
       Li.Le(Out.top(r), Out.top(Bool.pick(Cd.Out, b, p, Cd.Exp.put(e, t, t, p))))):
  match b hp he:
    case True{} hp0 _:
      hp0
    case False{} Tuple{hp1, hp2} Tuple{_, +he2}:
      (K.le.trans(1n+d, Out.top(p), Out.top(Cd.Exp.put(e, t, t, p)), hp1, he2),
       K.le.trans(Out.top(r), Out.top(p), Out.top(Cd.Exp.put(e, t, t, p)), hp2, he2))

def out.top.exp(e: Nt.Exp, +d: Nat, +t: Nat, +r: Cd.Out) ->
  K.P2(Li.Le(1n+d, Out.top(Cd.Exp.put(e, d, t, r))), Li.Le(Out.top(r), Out.top(Cd.Exp.put(e, d, t, r)))):
  match e:
    case Nt.Exp.loc{+i}:
      out.top.give(Ma.Op.move{}, Cd.Ref.local{i}, Cd.Ref.any{}, d, r)
    case Nt.Exp.imm{+w}:
      out.top.give(Ma.Op.move{}, Cd.Wd.ref(w), Cd.Ref.any{}, d, r)
    case Nt.Exp.reg{+i}:
      out.top.give(Ma.Op.move{}, Cd.Ref.reg{U32.add(8, U32.from_nat(i))}, Cd.Ref.any{}, d, r)
    case Nt.Exp.load{+x, +i}:
      +b1 = Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(Nt.Exp.load{x, i}, True{}))
      +b2 = Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, False{}))
      +o1 = Cd.Give(Ma.Op.move{}, Cd.Exp.ref(Nt.Exp.load{x, i}, True{}, t), Cd.Ref.any{}, d, r)
      +o2 = Cd.Load.put(Cd.Exp.ref(x, False{}, t), i, d, r)
      +l3 = Cd.Load.put(Cd.Ref.local{t}, i, d, r)
      +o3 = Cd.Exp.put(x, t, t, l3)
      +gl = out.top.load(Cd.Ref.local{t}, i, d, r)
      +hl1 = K.p2.fst(Li.Le(1n+d, Out.top(l3)), Li.Le(Out.top(r), Out.top(l3)), gl)
      +hl2 = K.p2.snd(Li.Le(1n+d, Out.top(l3)), Li.Le(Out.top(r), Out.top(l3)), gl)
      +hx2 = K.p2.snd(Li.Le(1n+t, Out.top(o3)), Li.Le(Out.top(l3), Out.top(o3)), out.top.exp(x, t, t, l3))
      out.top.pick(b1, o1, Bool.pick(Cd.Out, b2, o2, o3), d, r,
        out.top.give(Ma.Op.move{}, Cd.Exp.ref(Nt.Exp.load{x, i}, True{}, t), Cd.Ref.any{}, d, r),
        out.top.pick(b2, o2, o3, d, r, out.top.load(Cd.Exp.ref(x, False{}, t), i, d, r),
          (K.le.trans(1n+d, Out.top(l3), Out.top(o3), hl1, hx2), K.le.trans(Out.top(r), Out.top(l3), Out.top(o3), hl2, hx2))))
    case Nt.Exp.field{+k, +x, +i}:
      +o = Cd.Field.put(Nt.Special.of(k), i, Cd.Exp.ref(x, False{}, t), d, r)
      out.top.need.if(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, False{})), x, t, o, d, r,
        out.top.field(Nt.Special.of(k), i, Cd.Exp.ref(x, False{}, t), d, r),
        out.top.exp(x, t, t, o))
    case Nt.Exp.byte{+x, +y}:
      +u = Cd.Exp.next(x, True{}, t)
      +ok = Cd.Exp.ok2(x, True{}, t)
      +o = Cd.Give(Ma.Op.byte{}, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), d, r)
      +p = Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(y, ok)), o, Cd.Exp.put(y, u, u, o))
      out.top.need.if(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, True{})), x, t, p, d, r,
        out.top.need.if(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(y, ok)), y, u, o, d, r,
          out.top.give(Ma.Op.byte{}, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u), d, r),
          out.top.exp(y, u, u, o)),
        out.top.exp(x, t, t, p))
    case Nt.Exp.op{+op, +x, +y}:
      +u = Cd.Exp.next(x, True{}, t)
      +ok = Cd.Exp.ok2(x, True{}, t)
      +q = Cd.Calc.put(Cd.Op.calc(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u)), d, r)
      +p = Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(y, ok)), q, Cd.Exp.put(y, u, u, q))
      out.top.need.if(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, True{})), x, t, p, d, r,
        out.top.need.if(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(y, ok)), y, u, q, d, r,
          out.top.calc(Cd.Op.calc(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u)), d, r),
          out.top.exp(y, u, u, q)),
        out.top.exp(x, t, t, p))
    case Nt.Exp.if{+op, +x, +y, +a, +b}:
      +u = Cd.Exp.next(x, True{}, t)
      +ok = Cd.Exp.ok2(x, True{}, t)
      +m0 = Cd.Exp.put(b, d, t, r)
      +g0 = Cd.Go(Cd.Out.count(r), m0)
      +h0 = Cd.Exp.put(a, d, t, g0)
      +q = Cd.Steps.put(Cd.Test.steps(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u)), Cd.Out.count(h0), Cd.Out.count(m0), h0)
      +p = Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(y, ok)), q, Cd.Exp.put(y, u, u, q))
      +hm2 = K.p2.snd(Li.Le(1n+d, Out.top(m0)), Li.Le(Out.top(r), Out.top(m0)), out.top.exp(b, d, t, r))
      +eg = out.top.ins(m0, Cd.Instr{Ma.Op.go{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Far(Cd.Out.count(r), m0)})
      +gh = out.top.exp(a, d, t, g0)
      +hh1 = K.p2.fst(Li.Le(1n+d, Out.top(h0)), Li.Le(Out.top(g0), Out.top(h0)), gh)
      +hh2 = K.p2.snd(Li.Le(1n+d, Out.top(h0)), Li.Le(Out.top(g0), Out.top(h0)), gh)
      +eq = out.top.steps(Cd.Test.steps(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, ok, u)), Cd.Out.count(h0), Cd.Out.count(m0), h0)
      +hq1 = {(%Equal.sym(Nat, Out.top(q), Out.top(h0), eq) : Li.Le(1n+d, _); hh1) : Li.Le(1n+d, Out.top(q))}
      +hq2 = {(%Equal.sym(Nat, Out.top(q), Out.top(h0), eq) : Li.Le(Out.top(r), _); K.le.trans(Out.top(r), Out.top(g0), Out.top(h0), (%Equal.sym(Nat, Out.top(g0), Out.top(m0), eg) : Li.Le(Out.top(r), _); hm2), hh2)) : Li.Le(Out.top(r), Out.top(q))}
      out.top.need.if(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, True{})), x, t, p, d, r,
        out.top.need.if(Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(y, ok)), y, u, q, d, r,
          (hq1, hq2),
          out.top.exp(y, u, u, q)),
        out.top.exp(x, t, t, p))

# Section 2: Local frame preservation (all Data) and arbitrary local write
# ------------------------------------------------------------------------

def SameSlot(+m: Mm.Buffers, +m2: Mm.Buffers, +b: U32, +i: Nat) -> Data:
  K.P2({Me.Read(m2, b, St.At(i)) == Me.Read(m, b, St.At(i)) : Maybe<&2, U32>},
       {Me.Read(m2, b, U32.add(St.At(i), 1)) == Me.Read(m, b, U32.add(St.At(i), 1)) : Maybe<&2, U32>})

def same_slot.refl(+m: Mm.Buffers, +b: U32, +i: Nat) -> SameSlot(m, m, b, i):
  ({==}, {==})

def same_slot.trans(+m: Mm.Buffers, +m1: Mm.Buffers, +m2: Mm.Buffers, +b: U32, +i: Nat,
  s1: SameSlot(m, m1, b, i), s2: SameSlot(m1, m2, b, i)) -> SameSlot(m, m2, b, i):
  (a1, b1) = s1
  (a2, b2) = s2
  (Equal.trans(Maybe<&2, U32>, Me.Read(m2, b, St.At(i)), Me.Read(m1, b, St.At(i)), Me.Read(m, b, St.At(i)), a2, a1),
   Equal.trans(Maybe<&2, U32>, Me.Read(m2, b, U32.add(St.At(i), 1)), Me.Read(m1, b, U32.add(St.At(i), 1)), Me.Read(m, b, U32.add(St.At(i), 1)), b2, b1))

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

def le.ne.lt(a: Nat, b: Nat, hle: Li.Le(a, b), hne: {Nat.is_eq(a, b) == False{} : Bool}) -> Li.Le(1n+a, b):
  match a b hle hne:
    case 0n 0n _ hf:
      K.ft(Li.Le(1n, 0n), hf)
    case 0n 1n+q _ _:
      K.le.of_zero(q)
    case 1n++p 0n h0 _:
      K.ff(Li.Le(2n+p, 0n), h0)
    case 1n+p 1n+q h0 h1:
      le.ne.lt(p, q, h0, h1)

def keep.below.at.if(b: Bool, +p: Nat, +k: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +fp: Nat,
  eb: {Nat.is_eq(k, p) == b : Bool}, hle: Li.Le(k, p),
  hp: SameSlot(m, m2, 0, Nat.add(p, fp)),
  rec: Li.Le(1n+k, p) -> SameSlot(m, m2, 0, Nat.add(k, fp))) -> SameSlot(m, m2, 0, Nat.add(k, fp)):
  match b eb:
    case True{} et:
      %Equal.sym(Nat, k, p, K.eq.nat(k, p, et)) : SameSlot(m, m2, 0, Nat.add(_, fp))
      hp
    case False{} ef:
      rec(le.ne.lt(k, p, hle, ef))

def keep.below.at(t: Nat, +k: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +fp: Nat,
  hlt: Li.Le(1n+k, t), kb: KeepBelow(t, m, m2, fp)) -> SameSlot(m, m2, 0, Nat.add(k, fp)):
  match t hlt kb:
    case 0n h0 _:
      K.ff(SameSlot(m, m2, 0, Nat.add(k, fp)), h0)
    case 1n++p hle Tuple{hp, rest}:
      keep.below.at.if(Nat.is_eq(k, p), p, k, m, m2, fp, {==}, hle, hp, h => keep.below.at(p, k, m, m2, fp, h, rest))

def keep.other.at.if(b: Bool, +p: Nat, +k: Nat, +d: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +fp: Nat,
  eb: {Nat.is_eq(k, p) == b : Bool}, hle: Li.Le(k, p), hne: {Nat.is_eq(k, d) == False{} : Bool},
  hp: Bool.pick(Data, Nat.is_eq(p, d), Unit, SameSlot(m, m2, 0, Nat.add(p, fp))),
  rec: Li.Le(1n+k, p) -> SameSlot(m, m2, 0, Nat.add(k, fp))) -> SameSlot(m, m2, 0, Nat.add(k, fp)):
  match b eb:
    case True{} et:
      +ekp = K.eq.nat(k, p, et)
      +hne_p : {Nat.is_eq(p, d) == False{} : Bool} = (%ekp : {Nat.is_eq(_, d) == False{} : Bool}; hne)
      %Equal.sym(Nat, k, p, ekp) : SameSlot(m, m2, 0, Nat.add(_, fp))
      %hne_p : Bool.pick(Data, _, Unit, SameSlot(m, m2, 0, Nat.add(p, fp)))
      hp
    case False{} ef:
      rec(le.ne.lt(k, p, hle, ef))

def keep.other.at(t: Nat, +k: Nat, +d: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +fp: Nat,
  hlt: Li.Le(1n+k, t), +hne: {Nat.is_eq(k, d) == False{} : Bool}, ko: KeepOther(t, d, m, m2, fp)) ->
  SameSlot(m, m2, 0, Nat.add(k, fp)):
  match t hlt ko:
    case 0n h0 _:
      K.ff(SameSlot(m, m2, 0, Nat.add(k, fp)), h0)
    case 1n++p hle Tuple{hp, rest}:
      keep.other.at.if(Nat.is_eq(k, p), p, k, d, m, m2, fp, {==}, hle, hne, hp, h => keep.other.at(p, k, d, m, m2, fp, h, hne, rest))

def keep.other.slot(b: Bool, +p: Nat, +d: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +fp: Nat,
  eb: {Nat.is_eq(p, d) == b : Bool},
  f: {Nat.is_eq(p, d) == False{} : Bool} -> SameSlot(m, m2, 0, Nat.add(p, fp))) ->
  Bool.pick(Data, b, Unit, SameSlot(m, m2, 0, Nat.add(p, fp))):
  match b eb:
    case True{} _:
      Unit{}
    case False{} ef:
      f(ef)

def keep.other.slot.trans(b: Bool, +p: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +m2: Mm.Buffers, +fp: Nat,
  s1: Bool.pick(Data, b, Unit, SameSlot(m, m1, 0, Nat.add(p, fp))),
  s2: Bool.pick(Data, b, Unit, SameSlot(m1, m2, 0, Nat.add(p, fp)))) ->
  Bool.pick(Data, b, Unit, SameSlot(m, m2, 0, Nat.add(p, fp))):
  match b s1 s2:
    case True{} _ _:
      Unit{}
    case False{} a1 a2:
      same_slot.trans(m, m1, m2, 0, Nat.add(p, fp), a1, a2)

def same1.read(+m: Mm.Buffers, +m2: Mm.Buffers, +i: U32, s1: Same1(m, m2)) ->
  {Me.Read(m2, 1, i) == Me.Read(m, 1, i) : Maybe<&2, U32>}:
  Equal.cong(Maybe<&2, Mm.Buffer>, Maybe<&2, U32>, d => Maybe.bind(&2, Mm.Buffer, U32, d, c => Me.Read.of(c, i)),
    Mm.Buffers.at(m2, 1), Mm.Buffers.at(m, 1), s1)

def same1.write.made(+m: Mm.Buffers, +b: U32, +j: U32, +v: U32, +m2: Mm.Buffers, +d: Mm.Buffer,
  +hne: {U32.is_eq(1, b) == False{} : Bool},
  hm: K.P2({Me.Has(d, j) == True{} : Bool}, {W.Written(m, b, j, v, d) == m2 : Mm.Buffers})) -> Same1(m, m2):
  (_, em) = hm
  %em : Same1(m, _)
  W.with.other(m, b, Mm.Buffer.with_word(d, j, Me.Word.of(v)), 1, hne)

def same1.write.of(a: Maybe<&2, Mm.Buffer>, +m: Mm.Buffers, +b: U32, +j: U32, +v: U32, +m2: Mm.Buffers,
  +hne: {U32.is_eq(1, b) == False{} : Bool},
  w: {Maybe.bind(&2, Mm.Buffer, Mm.Buffers, a, d => Me.Write.of(m, b, j, v, d)) == Some{m2} : Maybe<&2, Mm.Buffers>}) -> Same1(m, m2):
  match a:
    case None{}:
      K.none.some(Mm.Buffers, Same1(m, m2), m2, w)
    case Some{+d}:
      same1.write.made(m, b, j, v, m2, d, hne, W.made(Me.Has(d, j), W.Written(m, b, j, v, d), m2, w))

def same1.write(+m: Mm.Buffers, +b: U32, +j: U32, +v: U32, +m2: Mm.Buffers,
  w: {Me.Write(m, b, j, v) == Some{m2} : Maybe<&2, Mm.Buffers>}, +hne: {U32.is_eq(1, b) == False{} : Bool}) -> Same1(m, m2):
  same1.write.of(Mm.Buffers.at(m, b), m, b, j, v, m2, hne, w)

def same1.put.of(+m: Mm.Buffers, +b: U32, +j: U32, +l0: U32, +h0: U32, +m2: Mm.Buffers,
  +hne: {U32.is_eq(1, b) == False{} : Bool}, f: W.First(m, b, j, l0, h0, m2)) -> Same1(m, m2):
  (+c, f1) = f
  (w1, w2) = f1
  Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 1), Mm.Buffers.at(c, 1), Mm.Buffers.at(m, 1),
    same1.write(c, b, U32.add(j, 1), h0, m2, w2, hne), same1.write(m, b, j, l0, c, w1, hne))

def same1.put(+m: Mm.Buffers, +b: U32, +j: U32, +l0: U32, +h0: U32, +m2: Mm.Buffers,
  p: W.Put(m, b, j, l0, h0, m2), +hne: {U32.is_eq(1, b) == False{} : Bool}) -> Same1(m, m2):
  same1.put.of(m, b, j, l0, h0, m2, hne, W.first(m, b, j, l0, h0, m2, p))

def same1.low(vs: List<&2, Lo.Low>, +m: Mm.Buffers, +m2: Mm.Buffers, l: Lo.Lows(vs, m, m2)) -> Same1(m, m2):
  match vs l:
    case Nil{} e:
      %e : Same1(m, _)
      {==}
    case Con{Lo.Low{+i, +x}, rest} Tuple{+m1, Tuple{_, Tuple{w, more}}}:
      Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 1), Mm.Buffers.at(m1, 1), Mm.Buffers.at(m, 1),
        same1.low(rest, m1, m2, more), same1.write(m, 0, i, x, m1, w, {==}))

# Every buffer-2 word is unchanged (expression evaluation never writes to flat arrays)
def Same2(+m: Mm.Buffers, +m2: Mm.Buffers) -> Data:
  {Mm.Buffers.at(m2, 2) == Mm.Buffers.at(m, 2) : Maybe<&2, Mm.Buffer>}

def same2.write.made(+m: Mm.Buffers, +b: U32, +j: U32, +v: U32, +m2: Mm.Buffers, +d: Mm.Buffer,
  +hne: {U32.is_eq(2, b) == False{} : Bool},
  hm: K.P2({Me.Has(d, j) == True{} : Bool}, {W.Written(m, b, j, v, d) == m2 : Mm.Buffers})) -> Same2(m, m2):
  (_, em) = hm
  %em : Same2(m, _)
  W.with.other(m, b, Mm.Buffer.with_word(d, j, Me.Word.of(v)), 2, hne)

def same2.write.of(a: Maybe<&2, Mm.Buffer>, +m: Mm.Buffers, +b: U32, +j: U32, +v: U32, +m2: Mm.Buffers,
  +hne: {U32.is_eq(2, b) == False{} : Bool},
  w: {Maybe.bind(&2, Mm.Buffer, Mm.Buffers, a, d => Me.Write.of(m, b, j, v, d)) == Some{m2} : Maybe<&2, Mm.Buffers>}) -> Same2(m, m2):
  match a w:
    case None{} w:
      K.none.some(Mm.Buffers, Same2(m, m2), m2, w)
    case Some{+d} w:
      same2.write.made(m, b, j, v, m2, d, hne, W.made(Me.Has(d, j), W.Written(m, b, j, v, d), m2, w))

def same2.write(+m: Mm.Buffers, +b: U32, +j: U32, +v: U32, +m2: Mm.Buffers,
  w: {Me.Write(m, b, j, v) == Some{m2} : Maybe<&2, Mm.Buffers>}, +hne: {U32.is_eq(2, b) == False{} : Bool}) -> Same2(m, m2):
  same2.write.of(Mm.Buffers.at(m, b), m, b, j, v, m2, hne, w)

def same2.put.of(+m: Mm.Buffers, +b: U32, +j: U32, +l0: U32, +h0: U32, +m2: Mm.Buffers,
  +hne: {U32.is_eq(2, b) == False{} : Bool}, f: W.First(m, b, j, l0, h0, m2)) -> Same2(m, m2):
  (+c, h1) = f
  (w1, w2) = h1
  Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 2), Mm.Buffers.at(c, 2), Mm.Buffers.at(m, 2),
    same2.write(c, b, U32.add(j, 1), h0, m2, w2, hne), same2.write(m, b, j, l0, c, w1, hne))

def same2.put(+m: Mm.Buffers, +b: U32, +j: U32, +l0: U32, +h0: U32, +m2: Mm.Buffers,
  p: W.Put(m, b, j, l0, h0, m2), +hne: {U32.is_eq(2, b) == False{} : Bool}) -> Same2(m, m2):
  same2.put.of(m, b, j, l0, h0, m2, hne, W.first(m, b, j, l0, h0, m2, p))

def same2.low(vs: List<&2, Lo.Low>, +m: Mm.Buffers, +m2: Mm.Buffers, l: Lo.Lows(vs, m, m2)) -> Same2(m, m2):
  match vs l:
    case Nil{} e:
      %e : Same2(m, _)
      {==}
    case Con{Lo.Low{+i, +x}, rest} Tuple{+m1, Tuple{_, Tuple{w, more}}}:
      Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 2), Mm.Buffers.at(m1, 2), Mm.Buffers.at(m, 2),
        same2.low(rest, m1, m2, more), same2.write(m, 0, i, x, m1, w, {==}))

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

def same_mem.buf2(+sp: Nat, +top: Nat, +bank: Bool, +m: Mm.Buffers, +m2: Mm.Buffers,
  sm: SameMem(sp, top, bank, m, m2)) -> Same2(m, m2):
  (_, (s2, _)) = sm
  s2

def same_mem.read5(+sp: Nat, +top: Nat, +bank: Bool, +m: Mm.Buffers, +m2: Mm.Buffers,
  sm: SameMem(sp, top, bank, m, m2)) -> {Me.Read(m2, 0, 5) == Me.Read(m, 0, 5) : Maybe<&2, U32>}:
  (_, (_, (r5, _))) = sm
  r5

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
      (same_slot.refl(m, 0, Nat.add(p, fp)), keep.refl(p, m, fp))

def keep.below.mono(t1: Nat, +t2: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +fp: Nat,
  +hle: Li.Le(t1, t2), +kb: KeepBelow(t2, m, m2, fp)) -> KeepBelow(t1, m, m2, fp):
  match t1 hle:
    case 0n _:
      Unit{}
    case 1n++p +hle0:
      (keep.below.at(t2, p, m, m2, fp, hle0, kb),
       keep.below.mono(p, t2, m, m2, fp,
         Li.le([p, t2], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hle0, Unit{}), {==}), kb))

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
         Li.le([p, d], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hle0, Unit{}), {==}), r))

def keep.other.mono(t1: Nat, +t2: Nat, +d: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +fp: Nat,
  +hle: Li.Le(t1, t2), +ko: KeepOther(t2, d, m, m2, fp)) -> KeepOther(t1, d, m, m2, fp):
  match t1 hle:
    case 0n _:
      Unit{}
    case 1n++p +hle0:
      (keep.other.slot(Nat.is_eq(p, d), p, d, m, m2, fp, {==}, hne => keep.other.at(t2, p, d, m, m2, fp, hle0, hne, ko)),
       keep.other.mono(p, t2, d, m, m2, fp,
         Li.le([p, t2], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hle0, Unit{}), {==}), ko))

def keep.other.trans(t: Nat, +d: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +m2: Mm.Buffers, +fp: Nat,
  k1: KeepOther(t, d, m, m1, fp), k2: KeepOther(t, d, m1, m2, fp)) -> KeepOther(t, d, m, m2, fp):
  match t k1 k2:
    case 0n _ _:
      Unit{}
    case 1n++p Tuple{s1, r1} Tuple{s2, r2}:
      (keep.other.slot.trans(Nat.is_eq(p, d), p, m, m1, m2, fp, s1, s2), keep.other.trans(p, d, m, m1, m2, fp, r1, r2))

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
      +hfit = N.fits.le(31n, Nat.add(i, 8n), 16n, Li.le([i], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{8n}}], Li.E.a{Li.E.v{0n}, Li.E.k{8n}}, Li.E.k{16n}, (hi, Unit{}), {==}), {==})
      +hge6 = Li.le([i], [], Li.E.k{6n}, Li.E.a{Li.E.v{0n}, Li.E.k{8n}}, Unit{}, {==})
      ((Lo.other(vs, m, m2, 0, St.At(Nat.add(i, 8n)), l, St.at.far.lo(Nat.add(i, 8n), hfit, hge6)),
        Lo.other(vs, m, m2, 0, U32.add(St.At(Nat.add(i, 8n)), 1), l, St.at.far.hi(Nat.add(i, 8n), hfit, hge6))),
       same_regs.low.go(i, vs, m, m2, l, Li.le([i], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{8n}}], Li.E.v{0n}, Li.E.k{8n}, (hi, Unit{}), {==})))

def same_regs.low(+vs: List<&2, Lo.Low>, +m: Mm.Buffers, +m2: Mm.Buffers, +l: Lo.Lows(vs, m, m2)) -> SameRegs(m, m2):
  same_regs.low.go(8n, vs, m, m2, l, {==})

def same_regs.put.local.go(t: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +k: Nat, +l0: U32, +h0: U32,
  +p: W.Put(m, 0, St.At(k), l0, h0, m2), +hk: {N.fits(31n, k) == True{} : Bool}, +hge64: Li.Le(64n, k), +ht: Li.Le(t, 8n)) ->
  KeepBelow(t, m, m2, 8n):
  match t ht:
    case 0n _:
      Unit{}
    case 1n++i +hi:
      +r = Nat.add(i, 8n)
      +hfit = N.fits.le(31n, r, 16n, Li.le([i], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{8n}}], Li.E.a{Li.E.v{0n}, Li.E.k{8n}}, Li.E.k{16n}, (hi, Unit{}), {==}), {==})
      +hlt = Li.le([i, k], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{8n}}, Li.Two{Li.E.k{64n}, Li.E.v{1n}}],
        Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.k{8n}}}, Li.E.v{1n}, (hi, (hge64, Unit{})), {==})
      +hne = K.lt.ne(r, k, K.le.lt(r, k, hlt))
      ((W.puts.other(m, 0, St.At(k), l0, h0, m2, 0, St.At(r), p, St.apart.at.ll(0, k, r, hk, hfit, hne), St.apart.at.hl(0, k, r, hk, hfit)),
        W.puts.other(m, 0, St.At(k), l0, h0, m2, 0, U32.add(St.At(r), 1), p, St.apart.at.lh(0, k, r, hk, hfit), St.apart.at.hh(0, k, r, hk, hfit, hne))),
       same_regs.put.local.go(i, m, m2, k, l0, h0, p, hk, hge64, Li.le([i], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{8n}}], Li.E.v{0n}, Li.E.k{8n}, (hi, Unit{}), {==})))

def same_regs.put.local(+m: Mm.Buffers, +m2: Mm.Buffers, +k: Nat, +l0: U32, +h0: U32,
  +p: W.Put(m, 0, St.At(k), l0, h0, m2), +hk: {N.fits(31n, k) == True{} : Bool}, +hge64: Li.Le(64n, k)) -> SameRegs(m, m2):
  same_regs.put.local.go(8n, m, m2, k, l0, h0, p, hk, hge64, {==})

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
      +hge6 = Li.le([k, fp], [Li.Two{Li.E.k{64n}, Li.E.v{1n}}], Li.E.k{6n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==})
      ((Lo.other(vs, m, m2, 0, St.At(Nat.add(k, fp)), l, St.at.far.lo(Nat.add(k, fp), hfit, hge6)),
        Lo.other(vs, m, m2, 0, U32.add(St.At(Nat.add(k, fp)), 1), l, St.at.far.hi(Nat.add(k, fp), hfit, hge6))),
       keep.low.go(k, vs, m, m2, sp, top, bank, l, hr, hsp, Li.le([k, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hk, Unit{}), {==})))

def keep.low(+vs: List<&2, Lo.Low>, +m: Mm.Buffers, +m2: Mm.Buffers, +sp: Nat, +top: Nat, +bank: Bool,
  +l: Lo.Lows(vs, m, m2), +hr: Fr.Room(m, top), +hsp: Li.Le(1n+sp, 16n)) -> KeepBelow(top, m, m2, Fr.Fp(sp, top, bank)):
  keep.low.go(top, vs, m, m2, sp, top, bank, l, hr, hsp, K.le.refl(top))

def eq.add.r(a: Nat, b: Nat, +c: Nat) -> {Nat.is_eq(Nat.add(a, c), Nat.add(b, c)) == Nat.is_eq(a, b) : Bool}:
  match a b:
    case 0n 0n:
      K.eq.refl(c)
    case 0n 1n++q:
      K.lt.ne(c, 1n+Nat.add(q, c), K.le.lt(c, 1n+Nat.add(q, c), Li.le([q, c], [], Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Unit{}, {==})))
    case 1n++p 0n:
      Equal.trans(Bool, Nat.is_eq(1n+Nat.add(p, c), c), Nat.is_eq(c, 1n+Nat.add(p, c)), False{}, Q.neq.sym(1n+Nat.add(p, c), c),
        K.lt.ne(c, 1n+Nat.add(p, c), K.le.lt(c, 1n+Nat.add(p, c), Li.le([p, c], [], Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Unit{}, {==}))))
    case 1n+p 1n+q:
      eq.add.r(p, q, c)

def keep.put.other.go(t: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +sp: Nat, +top: Nat, +bank: Bool, +d: Nat, +rl: U32, +rh: U32,
  +p: W.Put(m, 0, St.At(Nat.add(d, Fr.Fp(sp, top, bank))), rl, rh, m2),
  +hr: Fr.Room(m, top), +hsp: Li.Le(1n+sp, 16n), +hfd: {N.fits(31n, Nat.add(d, Fr.Fp(sp, top, bank))) == True{} : Bool}, +ht: Li.Le(t, top)) ->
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
       keep.put.other.go(k, m, m2, sp, top, bank, d, rl, rh, p, hr, hsp, hfd, Li.le([k, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hk, Unit{}), {==})))

def keep.put.other(+m: Mm.Buffers, +m2: Mm.Buffers, +sp: Nat, +top: Nat, +bank: Bool, +d: Nat, +rl: U32, +rh: U32,
  +p: W.Put(m, 0, St.At(Nat.add(d, Fr.Fp(sp, top, bank))), rl, rh, m2),
  +hr: Fr.Room(m, top), +hsp: Li.Le(1n+sp, 16n), +hd: Li.Le(1n+d, top)) -> KeepOther(top, d, m, m2, Fr.Fp(sp, top, bank)):
  +fp = Fr.Fp(sp, top, bank)
  +hd_end = {(%K.add.comm(fp, d) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, d, hsp, hd)) : Li.Le(1n+Nat.add(d, fp), Fr.Frame.end(top))}
  +hfd = Fr.room.fits(m, top, Nat.add(d, fp), hr, hd_end)
  keep.put.other.go(top, m, m2, sp, top, bank, d, rl, rh, p, hr, hsp, hfd, K.le.refl(top))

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

def keep.alt.low(+vs: List<&2, Lo.Low>, +m: Mm.Buffers, +m2: Mm.Buffers, +sp: Nat, +top: Nat, +bank: Bool,
  +l: Lo.Lows(vs, m, m2), +hr: Fr.Room(m, top), +hsp: Li.Le(1n+sp, 16n)) -> KeepBelow(top, m, m2, Fr.Alt(sp, top, bank)):
  %alt.eq.fp.not(sp, top, bank) : KeepBelow(top, m, m2, _)
  keep.low(vs, m, m2, sp, top, Bool.not(bank), l, hr, hsp)

def lt16.le(k: Nat, h: {Nat.is_lt(k, 16n) == True{} : Bool}) -> Li.Le(1n+k, 16n):
  K.lt.le(k, 16n, h)

def keep.next.low.if(b: Bool, +vs: List<&2, Lo.Low>, +m: Mm.Buffers, +m2: Mm.Buffers, +sp: Nat, +top: Nat,
  eb: {Nat.is_lt(1n+sp, 16n) == b : Bool},
  +l: Lo.Lows(vs, m, m2), +hr: Fr.Room(m, top)) ->
  KeepBelow(Bool.pick(Nat, b, top, 0n), m, m2, Fr.Base(1n+sp, top)):
  match b eb:
    case False{} _:
      Unit{}
    case True{} eb0:
      keep.low(vs, m, m2, 1n+sp, top, False{}, l, hr, lt16.le(1n+sp, eb0))

def keep.next.low(+vs: List<&2, Lo.Low>, +m: Mm.Buffers, +m2: Mm.Buffers, +sp: Nat, +top: Nat,
  +l: Lo.Lows(vs, m, m2), +hr: Fr.Room(m, top)) ->
  KeepBelow(NextLen(sp, top), m, m2, Fr.Base(1n+sp, top)):
  keep.next.low.if(Nat.is_lt(1n+sp, 16n), vs, m, m2, sp, top, {==}, l, hr)

def alt.ne.fp(+sp: Nat, +top: Nat, bank: Bool, +d: Nat, +k: Nat, +hd: Li.Le(1n+d, top), +hk: Li.Le(1n+k, top)) ->
  {Nat.is_eq(Nat.add(k, Fr.Alt(sp, top, bank)), Nat.add(d, Fr.Fp(sp, top, bank))) == False{} : Bool}:
  match bank:
    case False{}:
      +hlt = K.le.lt(Nat.add(d, Fr.Base(sp, top)), Nat.add(k, Nat.add(Fr.Base(sp, top), top)),
        Li.le([d, k, top, Fr.Base(sp, top)], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{2n}}],
          Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{3n}}}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{3n}, Li.E.v{2n}}}, (hd, Unit{}), {==}))
      Equal.trans(Bool, Nat.is_eq(Nat.add(k, Nat.add(Fr.Base(sp, top), top)), Nat.add(d, Fr.Base(sp, top))),
        Nat.is_eq(Nat.add(d, Fr.Base(sp, top)), Nat.add(k, Nat.add(Fr.Base(sp, top), top))), False{},
        Q.neq.sym(Nat.add(k, Nat.add(Fr.Base(sp, top), top)), Nat.add(d, Fr.Base(sp, top))),
        K.lt.ne(Nat.add(d, Fr.Base(sp, top)), Nat.add(k, Nat.add(Fr.Base(sp, top), top)), hlt))
    case True{}:
      +hlt = K.le.lt(Nat.add(k, Fr.Base(sp, top)), Nat.add(d, Nat.add(Fr.Base(sp, top), top)),
        Li.le([d, k, top, Fr.Base(sp, top)], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{2n}}],
          Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{1n}, Li.E.v{3n}}}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{3n}, Li.E.v{2n}}}, (hk, Unit{}), {==}))
      K.lt.ne(Nat.add(k, Fr.Base(sp, top)), Nat.add(d, Nat.add(Fr.Base(sp, top), top)), hlt)

def fp.lt.next(+sp: Nat, +top: Nat, bank: Bool, +d: Nat, +hd: Li.Le(1n+d, top)) ->
  Li.Le(1n+Nat.add(d, Fr.Fp(sp, top, bank)), Fr.Base(1n+sp, top)):
  match bank:
    case False{}:
      %Equal.sym(Nat, Nat.double(top), Nat.add(top, top), Fr.dbl.add(top)) : Li.Le(1n+Nat.add(d, Fr.Base(sp, top)), Nat.add(64n, Nat.add(_, Nat.mul(sp, Nat.double(top)))))
      Li.le([d, top, Nat.mul(sp, Nat.double(top))], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}],
        Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{64n}, Li.E.v{2n}}}},
        Li.E.a{Li.E.k{64n}, Li.E.a{Li.E.a{Li.E.v{1n}, Li.E.v{1n}}, Li.E.v{2n}}}, (hd, Unit{}), {==})
    case True{}:
      %Equal.sym(Nat, Nat.double(top), Nat.add(top, top), Fr.dbl.add(top)) : Li.Le(1n+Nat.add(d, Nat.add(Fr.Base(sp, top), top)), Nat.add(64n, Nat.add(_, Nat.mul(sp, Nat.double(top)))))
      Li.le([d, top, Nat.mul(sp, Nat.double(top))], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}],
        Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.a{Li.E.k{64n}, Li.E.v{2n}}, Li.E.v{1n}}}},
        Li.E.a{Li.E.k{64n}, Li.E.a{Li.E.a{Li.E.v{1n}, Li.E.v{1n}}, Li.E.v{2n}}}, (hd, Unit{}), {==})

def next.ne.fp(+sp: Nat, +top: Nat, +bank: Bool, +d: Nat, +k: Nat, +hd: Li.Le(1n+d, top)) ->
  {Nat.is_eq(Nat.add(k, Fr.Base(1n+sp, top)), Nat.add(d, Fr.Fp(sp, top, bank))) == False{} : Bool}:
  +h1 = fp.lt.next(sp, top, bank, d, hd)
  +hlt = K.le.lt(Nat.add(d, Fr.Fp(sp, top, bank)), Nat.add(k, Fr.Base(1n+sp, top)),
    Li.le([Nat.add(d, Fr.Fp(sp, top, bank)), Fr.Base(1n+sp, top), k], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}],
      Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.v{2n}, Li.E.v{1n}}, (h1, Unit{}), {==}))
  Equal.trans(Bool, Nat.is_eq(Nat.add(k, Fr.Base(1n+sp, top)), Nat.add(d, Fr.Fp(sp, top, bank))),
    Nat.is_eq(Nat.add(d, Fr.Fp(sp, top, bank)), Nat.add(k, Fr.Base(1n+sp, top))), False{},
    Q.neq.sym(Nat.add(k, Fr.Base(1n+sp, top)), Nat.add(d, Fr.Fp(sp, top, bank))),
    K.lt.ne(Nat.add(d, Fr.Fp(sp, top, bank)), Nat.add(k, Fr.Base(1n+sp, top)), hlt))

def keep.alt.put.go(t: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +sp: Nat, +top: Nat, +bank: Bool, +d: Nat, +rl: U32, +rh: U32,
  +p: W.Put(m, 0, St.At(Nat.add(d, Fr.Fp(sp, top, bank))), rl, rh, m2),
  +hr: Fr.Room(m, top), +hsp: Li.Le(1n+sp, 16n), +hd: Li.Le(1n+d, top),
  +hfd: {N.fits(31n, Nat.add(d, Fr.Fp(sp, top, bank))) == True{} : Bool}, +ht: Li.Le(t, top)) ->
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
      +hne = alt.ne.fp(sp, top, bank, d, k, hd, hk)
      ((W.puts.other(m, 0, St.At(Nat.add(d, fp)), rl, rh, m2, 0, St.At(Nat.add(k, alt)), p,
         St.apart.at.ll(0, Nat.add(d, fp), Nat.add(k, alt), hfd, hfk, hne), St.apart.at.hl(0, Nat.add(d, fp), Nat.add(k, alt), hfd, hfk)),
        W.puts.other(m, 0, St.At(Nat.add(d, fp)), rl, rh, m2, 0, U32.add(St.At(Nat.add(k, alt)), 1), p,
         St.apart.at.lh(0, Nat.add(d, fp), Nat.add(k, alt), hfd, hfk), St.apart.at.hh(0, Nat.add(d, fp), Nat.add(k, alt), hfd, hfk, hne))),
       keep.alt.put.go(k, m, m2, sp, top, bank, d, rl, rh, p, hr, hsp, hd, hfd,
         Li.le([k, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hk, Unit{}), {==})))

def keep.next.put.go(t: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +sp: Nat, +top: Nat, +bank: Bool, +d: Nat, +rl: U32, +rh: U32,
  +p: W.Put(m, 0, St.At(Nat.add(d, Fr.Fp(sp, top, bank))), rl, rh, m2),
  +hr: Fr.Room(m, top), +hsp2: Li.Le(1n+(1n+sp), 16n), +hd: Li.Le(1n+d, top),
  +hfd: {N.fits(31n, Nat.add(d, Fr.Fp(sp, top, bank))) == True{} : Bool}, +ht: Li.Le(t, top)) ->
  KeepBelow(t, m, m2, Fr.Base(1n+sp, top)):
  match t ht:
    case 0n _:
      Unit{}
    case 1n++k +hk:
      +fp = Fr.Fp(sp, top, bank)
      +nb = Fr.Base(1n+sp, top)
      +hk_end : Li.Le(1n+Nat.add(k, nb), Fr.Frame.end(top)) =
        (%K.add.comm(nb, k) : Li.Le(1n+_, Fr.Frame.end(top));
         Fr.local.lt.end(1n+sp, top, False{}, k, hsp2, hk))
      +hfk = Fr.room.fits(m, top, Nat.add(k, nb), hr, hk_end)
      +hne = next.ne.fp(sp, top, bank, d, k, hd)
      ((W.puts.other(m, 0, St.At(Nat.add(d, fp)), rl, rh, m2, 0, St.At(Nat.add(k, nb)), p,
         St.apart.at.ll(0, Nat.add(d, fp), Nat.add(k, nb), hfd, hfk, hne), St.apart.at.hl(0, Nat.add(d, fp), Nat.add(k, nb), hfd, hfk)),
        W.puts.other(m, 0, St.At(Nat.add(d, fp)), rl, rh, m2, 0, U32.add(St.At(Nat.add(k, nb)), 1), p,
         St.apart.at.lh(0, Nat.add(d, fp), Nat.add(k, nb), hfd, hfk), St.apart.at.hh(0, Nat.add(d, fp), Nat.add(k, nb), hfd, hfk, hne))),
       keep.next.put.go(k, m, m2, sp, top, bank, d, rl, rh, p, hr, hsp2, hd, hfd,
         Li.le([k, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hk, Unit{}), {==})))

def keep.next.put.if(b: Bool, +m: Mm.Buffers, +m2: Mm.Buffers, +sp: Nat, +top: Nat, +bank: Bool, +d: Nat, +rl: U32, +rh: U32,
  eb: {Nat.is_lt(1n+sp, 16n) == b : Bool},
  +p: W.Put(m, 0, St.At(Nat.add(d, Fr.Fp(sp, top, bank))), rl, rh, m2),
  +hr: Fr.Room(m, top), +hd: Li.Le(1n+d, top),
  +hfd: {N.fits(31n, Nat.add(d, Fr.Fp(sp, top, bank))) == True{} : Bool}) ->
  KeepBelow(Bool.pick(Nat, b, top, 0n), m, m2, Fr.Base(1n+sp, top)):
  match b eb:
    case False{} _:
      Unit{}
    case True{} eb0:
      keep.next.put.go(top, m, m2, sp, top, bank, d, rl, rh, p, hr, lt16.le(1n+sp, eb0), hd, hfd, K.le.refl(top))

def read5.put.ctl(+m: Mm.Buffers, +k: Nat, +l0: U32, +h0: U32, +m2: Mm.Buffers,
  +p: W.Put(m, 0, St.At(k), l0, h0, m2), +hk: {N.fits(31n, k) == True{} : Bool}, +hge: Li.Le(6n, k)) ->
  {Me.Read(m2, 0, 5) == Me.Read(m, 0, 5) : Maybe<&2, U32>}:
  +ne2 = K.lt.ne(2n, k, K.le.lt(2n, k, Li.le([k], [Li.Two{Li.E.k{6n}, Li.E.v{0n}}], Li.E.k{3n}, Li.E.v{0n}, (hge, Unit{}), {==})))
  W.puts.other(m, 0, St.At(k), l0, h0, m2, 0, 5, p, St.apart.at.lh(0, k, 2n, hk, {==}), St.apart.at.hh(0, k, 2n, hk, {==}, ne2))

def same_mem.put(+m: Mm.Buffers, +m2: Mm.Buffers, +sp: Nat, +top: Nat, +bank: Bool, +d: Nat, +rl: U32, +rh: U32,
  +p: W.Put(m, 0, St.At(Nat.add(d, Fr.Fp(sp, top, bank))), rl, rh, m2),
  +hr: Fr.Room(m, top), +hsp: Li.Le(1n+sp, 16n), +hd: Li.Le(1n+d, top)) ->
  SameMem(sp, top, bank, m, m2):
  +fp = Fr.Fp(sp, top, bank)
  +hd_end = {(%K.add.comm(fp, d) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, d, hsp, hd)) : Li.Le(1n+Nat.add(d, fp), Fr.Frame.end(top))}
  +hfd = Fr.room.fits(m, top, Nat.add(d, fp), hr, hd_end)
  +hge6 = Li.le([d, fp], [Li.Two{Li.E.k{64n}, Li.E.v{1n}}], Li.E.k{6n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==})
  (same1.put(m, 0, St.At(Nat.add(d, fp)), rl, rh, m2, p, {==}),
   (same2.put(m, 0, St.At(Nat.add(d, fp)), rl, rh, m2, p, {==}),
    (read5.put.ctl(m, Nat.add(d, fp), rl, rh, m2, p, hfd, hge6),
     (keep.alt.put.go(top, m, m2, sp, top, bank, d, rl, rh, p, hr, hsp, hd, hfd, K.le.refl(top)),
      keep.next.put.if(Nat.is_lt(1n+sp, 16n), m, m2, sp, top, bank, d, rl, rh, {==}, p, hr, hd, hfd)))))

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

def WokeCalm5(-c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32,
  -gs: List<&2, Maybe<&2, Nat>>, -xs: Md.Bytes(), -qs: Md.Bytes(), -most: U32) -> Data:
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 => Sigma<&2, &2, List<&2, Lo.Low>, ws =>
    Sigma<&2, &2, U32, left => Sigma<&2, &2, Nat, b => Sigma<&2, &2, List<&2, Nat>, ts =>
      K.P2(L.Le(k, 1n), K.P2(Lo.Lows(ws, m, m2), K.P2(Aw.Calm(m2, two),
        K.P2({Me.Read(m2, 0, 5) == Me.Read(m, 0, 5) : Maybe<&2, U32>},
          Aw.Up(Md.Steps(k, c, most), m2, left, pc, fp, alt, sp, two, acc, b, Md.Rest{ts, gs, xs, qs})))))>>>>>>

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
     (keep.alt.low(vs, m, m2, sp, top, bank, l, hr, hsp),
      keep.next.low(vs, m, m2, sp, top, l, hr)))))

def holds.same_slot(+m: Mm.Buffers, +m2: Mm.Buffers, +b: U32, +i: Nat, +lo: U32, +hi: U32,
  ss: SameSlot(m, m2, b, i), h: W.Holds(m, b, St.At(i), lo, hi)) -> W.Holds(m2, b, St.At(i), lo, hi):
  (a, c) = ss
  (x, y) = h
  (Equal.trans(Maybe<&2, U32>, Me.Read(m2, b, St.At(i)), Me.Read(m, b, St.At(i)), Some{lo}, a, x),
   Equal.trans(Maybe<&2, U32>, Me.Read(m2, b, U32.add(St.At(i), 1)), Me.Read(m, b, U32.add(St.At(i), 1)), Some{hi}, c, y))

def has.same_slot(+n: Re.Nums, +w: Nt.Wd, +m: Mm.Buffers, +m2: Mm.Buffers, +b: U32, +i: Nat,
  ss: SameSlot(m, m2, b, i), h: St.Has(n, w, m, b, i)) -> St.Has(n, w, m2, b, i):
  (+lo, h1) = h
  (+hi, h2) = h1
  (rw, hh) = h2
  (lo, (hi, (rw, holds.same_slot(m, m2, b, i, lo, hi, ss, hh))))

# LAW: writing (rl, rh) at any free local d >= len(vs), d < top preserves Inv and writes St.Has at d
def inv.put.local(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +d: Nat, +w: Nt.Wd, +rl: U32, +rh: U32, +m: Mm.Buffers, +m2: Mm.Buffers,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs_d: Li.Le(List.length(&2, Nt.Wd, vs), d),
  +hd: Li.Le(1n+d, top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +p: W.Put(m, 0, St.At(Nat.add(d, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))), rl, rh, m2),
  rw: Re.Is(n, w, rl, rh), hi: Sp.Inv(n, top, two, s, vs, cs, bank, m)) ->
  K.P2(Sp.Inv(n, top, two, s, vs, cs, bank, m2), St.Has(n, w, m2, 0, Nat.add(d, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)))):
  (calm, hi1) = hi
  (+hr, hi2) = hi1
  (his, hi3) = hi2
  (hloc, hcalls) = hi3
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +k = Nat.add(d, fp)
  +hlt_end = {(%K.add.comm(fp, d) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, d, hsp, hd)) : Li.Le(1n+k, Fr.Frame.end(top))}
  +hk = Fr.room.fits(m, top, k, hr, hlt_end)
  +hge64 = Li.le([d, fp], [Li.Two{Li.E.k{64n}, Li.E.v{1n}}], Li.E.k{64n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==})
  +hge6 = Li.le([k], [Li.Two{Li.E.k{64n}, Li.E.v{0n}}], Li.E.k{6n}, Li.E.v{0n}, (hge64, Unit{}), {==})
  +hge20 = Li.le([k], [Li.Two{Li.E.k{64n}, Li.E.v{0n}}], Li.E.k{20n}, Li.E.v{0n}, (hge64, Unit{}), {==})
  +hgs_k = Li.le([List.length(&2, Nt.Wd, St.State.regs(s)), k], [Li.Two{Li.E.v{0n}, Li.E.k{8n}}, Li.Two{Li.E.k{64n}, Li.E.v{1n}}], Li.E.a{Li.E.v{0n}, Li.E.k{8n}}, Li.E.v{1n}, (hgs, (hge64, Unit{})), {==})
  +hvs_k = Li.le([List.length(&2, Nt.Wd, vs), d, fp], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}], Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}, (hvs_d, Unit{}), {==})
  +hge_base = Li.le([Fr.Base(sp, top), fp, d], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.a{Li.E.v{2n}, Li.E.v{1n}}, (Fr.fp.ge.base(sp, top, bank), Unit{}), {==})
  +hsp16 = Li.le([sp], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{16n}}], Li.E.v{0n}, Li.E.k{16n}, (hsp, Unit{}), {==})
  ((St.calm.put.ctl(m, k, rl, rh, m2, two, p, hk, hge6, calm),
    (Fr.room.put(m, 0, St.At(k), rl, rh, m2, top, p, hr),
     (St.is.put.ctl(m, k, rl, rh, m2, n, s, p, hk, hge20, hgs_k, his),
      (St.words.put.above(vs, m, 0, k, rl, rh, m2, n, fp, p, hk, hvs_k, hloc),
       Fr.calls.put.above(cs, n, top, m, k, rl, rh, m2, p, hk, hsp16, hge_base, hcalls))))),
   (rl, (rh, (rw, W.puts.there(m, 0, St.At(k), rl, rh, m2, St.at.ne.next(k, hk), p)))))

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
        K.P2({Nat.is_lt(i, 1000n) == True{} : Bool},
          K.P2(F.At(m, 0, St.At(Nat.add(j, fp)), p),
            O.Two(m, 1, U32.add(O.Right(p, 2n), O.Left(U32.from_nat(i), 1n)), lo, hi)))>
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
      K.P2({i == j : Nat}, {Nat.is_lt(i, 1000n) == True{} : Bool})
    case Cd.Ref.cell{_, +i} _:
      {Nat.is_lt(i, 1000n) == True{} : Bool}
    case _ Cd.Ref.cell{_, +j}:
      {Nat.is_lt(j, 1000n) == True{} : Bool}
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
      +ss = keep.below.at(t, j, m, m2, fp, hj0, kb)
      +a = K.p2.fst({Me.Read(m2, 0, St.At(Nat.add(j, fp))) == Me.Read(m, 0, St.At(Nat.add(j, fp))) : Maybe<&2, U32>},
        {Me.Read(m2, 0, U32.add(St.At(Nat.add(j, fp)), 1)) == Me.Read(m, 0, U32.add(St.At(Nat.add(j, fp)), 1)) : Maybe<&2, U32>}, ss)
      +addr = U32.add(O.Right(p, 2n), O.Left(U32.from_nat(i), 1n))
      (p, (hlt, (Equal.trans(Maybe<&2, U32>, Me.Read(m2, 0, St.At(Nat.add(j, fp))), Me.Read(m, 0, St.At(Nat.add(j, fp))), Some{p}, a, hp),
        (Equal.trans(Maybe<&2, U32>, Me.Read(m2, 1, addr), Me.Read(m, 1, addr), Some{lo}, same1.read(m, m2, addr, s1), hl),
         Equal.trans(Maybe<&2, U32>, Me.Read(m2, 1, U32.add(addr, 1)), Me.Read(m, 1, U32.add(addr, 1)), Some{hi}, same1.read(m, m2, U32.add(addr, 1), s1), hh)))))
    case Cd.Ref.reg{_} _ Tuple{+k, Tuple{ek, Tuple{+hk, hh}}}:
      (k, (ek, (hk, holds.same_slot(m, m2, 0, Nat.add(k, 8n), lo, hi, keep.below.at(8n, k, m, m2, 8n, hk, sr), hh))))
    case Cd.Ref.any{} _ _:
      Unit{}

def ref.match.no_local(r: Cd.Ref, +n: Re.Nums, +m: Mm.Buffers, +m2: Mm.Buffers, +fp: Nat, +lo: U32, +hi: U32,
  sr: SameRegs(m, m2), nl: RefNoLocal(r), rm: RefMatch(r, n, m, fp, lo, hi)) -> RefMatch(r, n, m2, fp, lo, hi):
  match r nl rm:
    case Cd.Ref.const{_, _} _ h0:
      h0
    case Cd.Ref.reg{_} _ Tuple{+k, Tuple{ek, Tuple{+hk, hh}}}:
      (k, (ek, (hk, holds.same_slot(m, m2, 0, Nat.add(k, 8n), lo, hi, keep.below.at(8n, k, m, m2, 8n, hk, sr), hh))))
    case Cd.Ref.any{} _ _:
      Unit{}
    case Cd.Ref.local{+i} e _:
      Empty.absurd(RefMatch(Cd.Ref.local{i}, n, m2, fp, lo, hi), e)
    case Cd.Ref.cell{+j, +i} e _:
      Empty.absurd(RefMatch(Cd.Ref.cell{j, i}, n, m2, fp, lo, hi), e)

def ref.match.low(r: Cd.Ref, +n: Re.Nums, +ws: List<&2, Lo.Low>, +m: Mm.Buffers, +m2: Mm.Buffers,
  +sp: Nat, +top: Nat, +bank: Bool, +lo: U32, +hi: U32,
  +l: Lo.Lows(ws, m, m2), +hr: Fr.Room(m, top), +hsp: Li.Le(1n+sp, 16n),
  rb: RefBound(r, top), rm: RefMatch(r, n, m, Fr.Fp(sp, top, bank), lo, hi)) ->
  RefMatch(r, n, m2, Fr.Fp(sp, top, bank), lo, hi):
  ref.match.keep_below(r, n, m, m2, Fr.Fp(sp, top, bank), top, lo, hi,
    same1.low(ws, m, m2, l), same_regs.low(ws, m, m2, l), keep.low(ws, m, m2, sp, top, bank, l, hr, hsp), rb, rm)

# Decoding a single Ref into O.Arg
def u32.or.zero(+x: U32) -> {U32.or(x, 0) == x : U32}:
  match x:
    case U32{+w}:
      Equal.cong(Word(32n), U32, v => U32{v}, Word.or(32n, w, Word.zero(32n)), w, Wd.or.zero(32n, w))

def u32.zero.or(+x: U32) -> {U32.or(0, x) == x : U32}:
  match x:
    case U32{+w}:
      Equal.cong(Word(32n), U32, v => U32{v}, Word.or(32n, Word.zero(32n), w), w, Wd.zero.or(32n, w))

def word.or.self(n: Nat, w: Word(n)) -> {Word.or(n, w, w) == w : Word(n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{False{}, +t}:
      Wd.con.eq(p, False{}, Word.or(p, t, t), t, word.or.self(p, t))
    case 1n++p WCon{True{}, +t}:
      Wd.con.eq(p, True{}, Word.or(p, t, t), t, word.or.self(p, t))

def u32.or.self(+x: U32) -> {U32.or(x, x) == x : U32}:
  match x:
    case U32{+w}:
      Equal.cong(Word(32n), U32, v => U32{v}, Word.or(32n, w, w), w, word.or.self(32n, w))

def fits20.lt1000(+i: Nat, hlt: {Nat.is_lt(i, 1000n) == True{} : Bool}) ->
  {N.fits(20n, U32.to_nat(U32.from_nat(i))) == True{} : Bool}:
  +hle = K.lt.le(i, 1000n, hlt)
  +hf20 = N.fits.le(20n, i, 1000n, Li.le([i], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{1000n}}], Li.E.v{0n}, Li.E.k{1000n}, (hle, Unit{}), {==}), {==})
  +hf32 = N.fits.more(20n, 12n, i, hf20)
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(i)), i, U321.to.from(i, hf32)) : {N.fits(20n, _) == True{} : Bool}
  hf20

def compat.e(x: Cd.Ref, y: Cd.Ref, +at: U32, +a2: U32, h: Compat(x, y)) ->
  {N.fits(20n, U32.to_nat(U32.or(0, U32.or(De.Mode.e(Cd.Ref.mode(x, at)), De.Mode.e(Cd.Ref.mode(y, a2)))))) == True{} : Bool}:
  match x y h:
    case Cd.Ref.cell{_, +i} Cd.Ref.cell{_, +j} Tuple{+eij, hlt}:
      %eij : {N.fits(20n, U32.to_nat(U32.or(0, U32.or(U32.from_nat(i), U32.from_nat(_))))) == True{} : Bool}
      %Equal.sym(U32, U32.or(U32.from_nat(i), U32.from_nat(i)), U32.from_nat(i), u32.or.self(U32.from_nat(i))) : {N.fits(20n, U32.to_nat(U32.or(0, _))) == True{} : Bool}
      %Equal.sym(U32, U32.or(0, U32.from_nat(i)), U32.from_nat(i), u32.zero.or(U32.from_nat(i))) : {N.fits(20n, U32.to_nat(_)) == True{} : Bool}
      fits20.lt1000(i, hlt)
    case Cd.Ref.cell{_, +i} Cd.Ref.local{_} hlt:
      %Equal.sym(U32, U32.or(U32.from_nat(i), 0), U32.from_nat(i), u32.or.zero(U32.from_nat(i))) : {N.fits(20n, U32.to_nat(U32.or(0, _))) == True{} : Bool}
      %Equal.sym(U32, U32.or(0, U32.from_nat(i)), U32.from_nat(i), u32.zero.or(U32.from_nat(i))) : {N.fits(20n, U32.to_nat(_)) == True{} : Bool}
      fits20.lt1000(i, hlt)
    case Cd.Ref.cell{_, +i} Cd.Ref.const{_, _} hlt:
      %Equal.sym(U32, U32.or(U32.from_nat(i), 0), U32.from_nat(i), u32.or.zero(U32.from_nat(i))) : {N.fits(20n, U32.to_nat(U32.or(0, _))) == True{} : Bool}
      %Equal.sym(U32, U32.or(0, U32.from_nat(i)), U32.from_nat(i), u32.zero.or(U32.from_nat(i))) : {N.fits(20n, U32.to_nat(_)) == True{} : Bool}
      fits20.lt1000(i, hlt)
    case Cd.Ref.cell{_, +i} Cd.Ref.reg{_} hlt:
      %Equal.sym(U32, U32.or(U32.from_nat(i), 0), U32.from_nat(i), u32.or.zero(U32.from_nat(i))) : {N.fits(20n, U32.to_nat(U32.or(0, _))) == True{} : Bool}
      %Equal.sym(U32, U32.or(0, U32.from_nat(i)), U32.from_nat(i), u32.zero.or(U32.from_nat(i))) : {N.fits(20n, U32.to_nat(_)) == True{} : Bool}
      fits20.lt1000(i, hlt)
    case Cd.Ref.cell{_, +i} Cd.Ref.any{} hlt:
      %Equal.sym(U32, U32.or(U32.from_nat(i), 0), U32.from_nat(i), u32.or.zero(U32.from_nat(i))) : {N.fits(20n, U32.to_nat(U32.or(0, _))) == True{} : Bool}
      %Equal.sym(U32, U32.or(0, U32.from_nat(i)), U32.from_nat(i), u32.zero.or(U32.from_nat(i))) : {N.fits(20n, U32.to_nat(_)) == True{} : Bool}
      fits20.lt1000(i, hlt)
    case Cd.Ref.local{_} Cd.Ref.cell{_, +j} hlt:
      %Equal.sym(U32, U32.or(0, U32.from_nat(j)), U32.from_nat(j), u32.zero.or(U32.from_nat(j))) : {N.fits(20n, U32.to_nat(U32.or(0, _))) == True{} : Bool}
      %Equal.sym(U32, U32.or(0, U32.from_nat(j)), U32.from_nat(j), u32.zero.or(U32.from_nat(j))) : {N.fits(20n, U32.to_nat(_)) == True{} : Bool}
      fits20.lt1000(j, hlt)
    case Cd.Ref.const{_, _} Cd.Ref.cell{_, +j} hlt:
      %Equal.sym(U32, U32.or(0, U32.from_nat(j)), U32.from_nat(j), u32.zero.or(U32.from_nat(j))) : {N.fits(20n, U32.to_nat(U32.or(0, _))) == True{} : Bool}
      %Equal.sym(U32, U32.or(0, U32.from_nat(j)), U32.from_nat(j), u32.zero.or(U32.from_nat(j))) : {N.fits(20n, U32.to_nat(_)) == True{} : Bool}
      fits20.lt1000(j, hlt)
    case Cd.Ref.reg{_} Cd.Ref.cell{_, +j} hlt:
      %Equal.sym(U32, U32.or(0, U32.from_nat(j)), U32.from_nat(j), u32.zero.or(U32.from_nat(j))) : {N.fits(20n, U32.to_nat(U32.or(0, _))) == True{} : Bool}
      %Equal.sym(U32, U32.or(0, U32.from_nat(j)), U32.from_nat(j), u32.zero.or(U32.from_nat(j))) : {N.fits(20n, U32.to_nat(_)) == True{} : Bool}
      fits20.lt1000(j, hlt)
    case Cd.Ref.any{} Cd.Ref.cell{_, +j} hlt:
      %Equal.sym(U32, U32.or(0, U32.from_nat(j)), U32.from_nat(j), u32.zero.or(U32.from_nat(j))) : {N.fits(20n, U32.to_nat(U32.or(0, _))) == True{} : Bool}
      %Equal.sym(U32, U32.or(0, U32.from_nat(j)), U32.from_nat(j), u32.zero.or(U32.from_nat(j))) : {N.fits(20n, U32.to_nat(_)) == True{} : Bool}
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
    case Cd.Ref.cell{_, +i} Cd.Ref.cell{_, +j} Tuple{+eij, _}:
      %eij : {U32.or(0, U32.or(U32.from_nat(i), U32.from_nat(_))) == U32.from_nat(i) : U32}
      Equal.trans(U32, U32.or(0, U32.or(U32.from_nat(i), U32.from_nat(i))), U32.or(U32.from_nat(i), U32.from_nat(i)), U32.from_nat(i),
        u32.zero.or(U32.or(U32.from_nat(i), U32.from_nat(i))), u32.or.self(U32.from_nat(i)))
    case Cd.Ref.cell{_, +i} Cd.Ref.local{_} _:
      Equal.trans(U32, U32.or(0, U32.or(U32.from_nat(i), 0)), U32.or(U32.from_nat(i), 0), U32.from_nat(i),
        u32.zero.or(U32.or(U32.from_nat(i), 0)), u32.or.zero(U32.from_nat(i)))
    case Cd.Ref.cell{_, +i} Cd.Ref.const{_, _} _:
      Equal.trans(U32, U32.or(0, U32.or(U32.from_nat(i), 0)), U32.or(U32.from_nat(i), 0), U32.from_nat(i),
        u32.zero.or(U32.or(U32.from_nat(i), 0)), u32.or.zero(U32.from_nat(i)))
    case Cd.Ref.cell{_, +i} Cd.Ref.reg{_} _:
      Equal.trans(U32, U32.or(0, U32.or(U32.from_nat(i), 0)), U32.or(U32.from_nat(i), 0), U32.from_nat(i),
        u32.zero.or(U32.or(U32.from_nat(i), 0)), u32.or.zero(U32.from_nat(i)))
    case Cd.Ref.cell{_, +i} Cd.Ref.any{} _:
      Equal.trans(U32, U32.or(0, U32.or(U32.from_nat(i), 0)), U32.or(U32.from_nat(i), 0), U32.from_nat(i),
        u32.zero.or(U32.or(U32.from_nat(i), 0)), u32.or.zero(U32.from_nat(i)))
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
    case Cd.Ref.cell{_, +i} Cd.Ref.cell{_, +j} Tuple{+eij, _}:
      %eij : {U32.or(0, U32.or(U32.from_nat(i), U32.from_nat(_))) == U32.from_nat(_) : U32}
      Equal.trans(U32, U32.or(0, U32.or(U32.from_nat(i), U32.from_nat(i))), U32.or(U32.from_nat(i), U32.from_nat(i)), U32.from_nat(i),
        u32.zero.or(U32.or(U32.from_nat(i), U32.from_nat(i))), u32.or.self(U32.from_nat(i)))
    case Cd.Ref.local{_} Cd.Ref.cell{_, +j} _:
      Equal.trans(U32, U32.or(0, U32.or(0, U32.from_nat(j))), U32.or(0, U32.from_nat(j)), U32.from_nat(j),
        u32.zero.or(U32.or(0, U32.from_nat(j))), u32.zero.or(U32.from_nat(j)))
    case Cd.Ref.const{_, _} Cd.Ref.cell{_, +j} _:
      Equal.trans(U32, U32.or(0, U32.or(0, U32.from_nat(j))), U32.or(0, U32.from_nat(j)), U32.from_nat(j),
        u32.zero.or(U32.or(0, U32.from_nat(j))), u32.zero.or(U32.from_nat(j)))
    case Cd.Ref.reg{_} Cd.Ref.cell{_, +j} _:
      Equal.trans(U32, U32.or(0, U32.or(0, U32.from_nat(j))), U32.or(0, U32.from_nat(j)), U32.from_nat(j),
        u32.zero.or(U32.or(0, U32.from_nat(j))), u32.zero.or(U32.from_nat(j)))
    case Cd.Ref.any{} Cd.Ref.cell{_, +j} _:
      Equal.trans(U32, U32.or(0, U32.or(0, U32.from_nat(j))), U32.or(0, U32.from_nat(j)), U32.from_nat(j),
        u32.zero.or(U32.or(0, U32.from_nat(j))), u32.zero.or(U32.from_nat(j)))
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

def ref.to.arg.any(+e: U32, +pc: U32, +fp: Nat, +m: Mm.Buffers, +lo: U32, +hi: U32, +at: U32,
  h: Sigma<&2, &2, U32, w0 => Sigma<&2, &2, U32, w1 => O.Arg(O.Mode.const{}, 0, e, pc, U32.from_nat(fp), m, w0, w1)>>) ->
  Sigma<&2, &2, O.Mode, mo => Sigma<&2, &2, U32, v1 => Sigma<&2, &2, U32, v2 =>
    K.P2(IsVal(Cd.Ref.any{}, lo, hi, v1, v2),
      K.P2({De.Mode.m(Cd.Ref.mode(Cd.Ref.any{}, at)) == O.Mode.number(mo) : U32},
        O.Arg(mo, De.Mode.a(Cd.Ref.mode(Cd.Ref.any{}, at)), e, pc, U32.from_nat(fp), m, v1, v2)))>>>:
  (+w0, h1) = h
  (+w1, ha) = h1
  (O.Mode.const{}, (w0, (w1, (Unit{}, ({==}, ha)))))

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
      +hp2 : F.At(m, 0, O.Left(U32.add(U32.from_nat(fp), U32.from_nat(j)), 1n), p) =
        (%St.at.place(fp, j) : F.At(m, 0, _, p); %K.add.comm(j, fp) : F.At(m, 0, St.At(_), p); hp)
      (O.Mode.cell{p}, (lo, (hi, (({==}, {==}), ({==},
        (hp2, (%Equal.sym(U32, e, U32.from_nat(i), he0) : O.Two(m, 1, U32.add(O.Right(p, 2n), O.Left(_, 1n)), lo, hi); htwo)))))))
    case Cd.Ref.reg{+ridx} _ _ Tuple{+k, Tuple{+er, Tuple{_, hh}}}:
      +ea = {(%Equal.sym(U32, U32.from_nat(k), Gr.U(k), N.u32.from(k)) : {U32.add(U32.add(8, _), 0) == U32.from_nat(Nat.add(k, 8n)) : U32};
        %Equal.sym(U32, U32.from_nat(Nat.add(k, 8n)), Gr.U(Nat.add(k, 8n)), N.u32.from(Nat.add(k, 8n))) : {U32.add(U32.add(8, Gr.U(k)), 0) == _ : U32};
        Gr.eq([k], [], Gr.G.a{Gr.G.a{Gr.G.k{8}, Gr.G.n{Li.E.v{0n}}}, Gr.G.k{0}}, Gr.G.n{Li.E.a{Li.E.v{0n}, Li.E.k{8n}}}, {==})) :
        {U32.add(U32.add(8, U32.from_nat(k)), 0) == U32.from_nat(Nat.add(k, 8n)) : U32}}
      (O.Mode.reg{}, (lo, (hi, (({==}, {==}), ({==},
        (%Equal.sym(U32, ridx, U32.add(8, U32.from_nat(k)), er) : O.Two(m, 0, O.Left(U32.add(_, 0), 1n), lo, hi);
         %Equal.sym(U32, U32.add(U32.add(8, U32.from_nat(k)), 0), U32.from_nat(Nat.add(k, 8n)), ea) : O.Two(m, 0, O.Left(_, 1n), lo, hi); hh))))))
    case Cd.Ref.any{} _ _ _:
      ref.to.arg.any(e, pc, fp, m, lo, hi, at, code.head2(ins_ws, m, pc, e, U32.from_nat(fp), hc, hlen))

def mode.words.nil.app(m: Cd.Mode, +r: List<&2, Cd.Word32>) ->
  {Cd.Mode.words(m, r) == List.append(&2, Cd.Word32, Cd.Mode.words(m, Nil{}), r) : List<&2, Cd.Word32>}:
  match m:
    case Cd.Mode{_, _, _, +ks}:
      Equal.sym(List<&2, Cd.Word32>, List.append(&2, Cd.Word32, List.append(&2, Cd.Word32, ks, Nil{}), r), List.append(&2, Cd.Word32, ks, r),
        Equal.cong(List<&2, Cd.Word32>, List<&2, Cd.Word32>, zs => List.append(&2, Cd.Word32, zs, r), List.append(&2, Cd.Word32, ks, Nil{}), ks, K.app.nil(Cd.Word32, ks)))

def link.mode.split(+x: Cd.Ref, +y: Cd.Ref, +at: U32, +n: Re.Nums, +m: Mm.Buffers, +kc: U32,
  hk: De.Code(De.Link.words(Cd.Mode.words(Cd.Ref.mode(x, at), Cd.Mode.words(Cd.Ref.mode(y, U32.add(at, Cd.Mode.size(Cd.Ref.mode(x, at)))), Nil{})), n, Nil{}), m, kc)) ->
  K.P2(De.Code(De.Link.words(Cd.Mode.words(Cd.Ref.mode(x, at), Nil{}), n, De.Link.words(Cd.Mode.words(Cd.Ref.mode(y, U32.add(at, Cd.Mode.size(Cd.Ref.mode(x, at)))), Nil{}), n, Nil{})), m, kc),
       De.Code(De.Link.words(Cd.Mode.words(Cd.Ref.mode(y, U32.add(at, Cd.Mode.size(Cd.Ref.mode(x, at)))), Nil{}), n, Nil{}), m, U32.add(kc, Cd.Mode.size(Cd.Ref.mode(x, at))))):
  +mx = Cd.Ref.mode(x, at)
  +my = Cd.Ref.mode(y, U32.add(at, Cd.Mode.size(mx)))
  +wx = Cd.Mode.words(mx, Nil{})
  +wy = Cd.Mode.words(my, Nil{})
  +lx = De.Link.words(wx, n, Nil{})
  +ly = De.Link.words(wy, n, Nil{})
  +hk1 : De.Code(De.Link.words(wx, n, ly), m, kc) =
    (%Equal.trans(List<&2, U32>, De.Link.words(Cd.Mode.words(mx, wy), n, Nil{}),
      De.Link.words(List.append(&2, Cd.Word32, wx, wy), n, Nil{}),
      De.Link.words(wx, n, ly),
      Equal.cong(List<&2, Cd.Word32>, List<&2, U32>, zs => De.Link.words(zs, n, Nil{}), Cd.Mode.words(mx, wy), List.append(&2, Cd.Word32, wx, wy), mode.words.nil.app(mx, wy)),
      Bl.link.append(wx, wy, n, Nil{})) : De.Code(_, m, kc); hk)
  +hk2 : De.Code(List.append(&2, U32, lx, ly), m, kc) = (%Bl.link.words.app(wx, n, ly) : De.Code(_, m, kc); hk1)
  +hy0 = K.p2.snd(De.Code(lx, m, kc), De.Code(ly, m, U32.add(kc, U32.from_nat(List.length(&2, U32, lx)))), Bl.code.split(lx, ly, m, kc, hk2))
  +elen : {U32.from_nat(List.length(&2, U32, lx)) == Cd.Mode.size(mx) : U32} =
    Equal.trans(U32, U32.from_nat(List.length(&2, U32, lx)), U32.from_nat(List.length(&2, Cd.Word32, wx)), Cd.Mode.size(mx),
      Equal.cong(Nat, U32, k => U32.from_nat(k), List.length(&2, U32, lx), List.length(&2, Cd.Word32, wx), La.link.len.nil(wx, n)),
      Equal.trans(U32, U32.from_nat(List.length(&2, Cd.Word32, wx)), U32.add(Cd.Mode.size(mx), 0), Cd.Mode.size(mx),
        La.mode.words.len(x, at, Nil{}), Bl.u32.add.zero(Cd.Mode.size(mx))))
  (hk1, (%elen : De.Code(ly, m, U32.add(kc, _)); hy0))

def decode.ins.of(+op: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Cd.Word32, +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: Nat,
  +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +he: {N.fits(20n, U32.to_nat(U32.or(0, U32.or(De.Mode.e(Cd.Ref.mode(x, U32.sub(kc, pc))), De.Mode.e(Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(x, U32.sub(kc, pc)))))))))) == True{} : Bool},
  hc: De.Code(De.Link.words(Cd.Modes.instr(Cd.Ref.mode(x, U32.sub(kc, pc)), Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(x, U32.sub(kc, pc))))), Ma.Op.number(op), 0, d, Nil{}), n, Nil{}), m, pc),
  rx: Sigma<&2, &2, O.Mode, mo => Sigma<&2, &2, U32, x1 => Sigma<&2, &2, U32, x2 =>
    K.P2(IsVal(x, xl, xh, x1, x2), K.P2({De.Mode.m(Cd.Ref.mode(x, U32.sub(kc, pc))) == O.Mode.number(mo) : U32},
      O.Arg(mo, De.Mode.a(Cd.Ref.mode(x, U32.sub(kc, pc))), U32.or(0, U32.or(De.Mode.e(Cd.Ref.mode(x, U32.sub(kc, pc))), De.Mode.e(Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(x, U32.sub(kc, pc)))))))), pc, U32.from_nat(fp), m, x1, x2)))>>>,
  ry: Sigma<&2, &2, O.Mode, mo => Sigma<&2, &2, U32, y1 => Sigma<&2, &2, U32, y2 =>
    K.P2(IsVal(y, yl, yh, y1, y2), K.P2({De.Mode.m(Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(x, U32.sub(kc, pc)))))) == O.Mode.number(mo) : U32},
      O.Arg(mo, De.Mode.a(Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(x, U32.sub(kc, pc)))))), U32.or(0, U32.or(De.Mode.e(Cd.Ref.mode(x, U32.sub(kc, pc))), De.Mode.e(Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(x, U32.sub(kc, pc)))))))), pc, U32.from_nat(fp), m, y1, y2)))>>>) ->
  Sigma<&2, &2, U32, x1 => Sigma<&2, &2, U32, x2 => Sigma<&2, &2, U32, y1 => Sigma<&2, &2, U32, y2 =>
    K.P2(IsVal(x, xl, xh, x1, x2), K.P2(IsVal(y, yl, yh, y1, y2),
      S.Ins(m, pc, U32.from_nat(fp), Ma.Op.number(op), U32.or(0, U32.or(De.Mode.e(Cd.Ref.mode(x, U32.sub(kc, pc))), De.Mode.e(Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(x, U32.sub(kc, pc)))))))), Re.Number(n, d), x1, x2, y1, y2)))>>>>:
  (+px, rx1) = rx
  (+x1, rx2) = rx1
  (+x2, rx3) = rx2
  (vx, rx4) = rx3
  (hm, hx) = rx4
  (+py, ry1) = ry
  (+y1, ry2) = ry1
  (+y2, ry3) = ry2
  (vy, ry4) = ry3
  (hl, hy) = ry4
  +at = U32.sub(kc, pc)
  +mx = Cd.Ref.mode(x, at)
  +my = Cd.Ref.mode(y, U32.add(at, Cd.Mode.size(mx)))
  (x1, (x2, (y1, (y2, (vx, (vy,
    De.instr(m, pc, U32.from_nat(fp), op, mx, my, 0, d, Nil{}, n, px, py, x1, x2, y1, y2, hm, hl, he, hc, hx, hy)))))))

# LAW: decode any instruction with e=0 from Bl.Block + RefMatch + Compat into S.Ins
def decode.ins(+op: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Cd.Word32, +rest: List<&2, Cd.Instr>,
  +n: Re.Nums, +m: Mm.Buffers, +pc: U32, +kc: U32, +fp: Nat, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +hcomp: Compat(x, y),
  rmx: RefMatch(x, n, m, fp, xl, xh), rmy: RefMatch(y, n, m, fp, yl, yh),
  hb: Bl.Block(Con{Cd.Instr{op, x, y, 0, d}, rest}, n, m, pc, kc)) ->
  Sigma<&2, &2, U32, x1 => Sigma<&2, &2, U32, x2 => Sigma<&2, &2, U32, y1 => Sigma<&2, &2, U32, y2 =>
    K.P2(IsVal(x, xl, xh, x1, x2), K.P2(IsVal(y, yl, yh, y1, y2),
      S.Ins(m, pc, U32.from_nat(fp), Ma.Op.number(op), U32.or(0, U32.or(De.Mode.e(Cd.Ref.mode(x, U32.sub(kc, pc))), De.Mode.e(Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(x, U32.sub(kc, pc)))))))), Re.Number(n, d), x1, x2, y1, y2)))>>>>:
  (+hc, hb1) = hb
  (hk, _) = hb1
  +at = U32.sub(kc, pc)
  +mx = Cd.Ref.mode(x, at)
  +a2 = U32.add(at, Cd.Mode.size(mx))
  +my = Cd.Ref.mode(y, a2)
  +ee = U32.or(0, U32.or(De.Mode.e(mx), De.Mode.e(my)))
  +ins_ws = De.Link.words(Cd.Modes.instr(mx, my, Ma.Op.number(op), 0, d, Nil{}), n, Nil{})
  +hlen : {List.length(&2, U32, ins_ws) == 4n : Nat} =
    Equal.trans(Nat, List.length(&2, U32, ins_ws), List.length(&2, Cd.Word32, Cd.Modes.instr(mx, my, Ma.Op.number(op), 0, d, Nil{})), 4n,
      La.link.len.nil(Cd.Modes.instr(mx, my, Ma.Op.number(op), 0, d, Nil{}), n),
      La.modes.instr.len(mx, my, Ma.Op.number(op), 0, d))
  +sp_k = link.mode.split(x, y, at, n, m, kc, hk)
  +hkx = K.p2.fst(De.Code(De.Link.words(Cd.Mode.words(mx, Nil{}), n, De.Link.words(Cd.Mode.words(my, Nil{}), n, Nil{})), m, kc),
    De.Code(De.Link.words(Cd.Mode.words(my, Nil{}), n, Nil{}), m, U32.add(kc, Cd.Mode.size(mx))), sp_k)
  +hky = K.p2.snd(De.Code(De.Link.words(Cd.Mode.words(mx, Nil{}), n, De.Link.words(Cd.Mode.words(my, Nil{}), n, Nil{})), m, kc),
    De.Code(De.Link.words(Cd.Mode.words(my, Nil{}), n, Nil{}), m, U32.add(kc, Cd.Mode.size(mx))), sp_k)
  decode.ins.of(op, x, y, d, n, m, pc, kc, fp, xl, xh, yl, yh, compat.e(x, y, at, a2, hcomp), hc,
    ref.to.arg(x, at, ee, pc, fp, kc, n, m, xl, xh, De.Link.words(Cd.Mode.words(my, Nil{}), n, Nil{}), ins_ws,
      Bl.u32.sub.cancel(pc, kc), compat.ex(x, y, at, a2, hcomp), hc, hlen, hkx, rmx),
    ref.to.arg(y, a2, ee, pc, fp, U32.add(kc, Cd.Mode.size(mx)), n, m, yl, yh, Nil{}, ins_ws,
      Bl.u32.sub.cancel.off(pc, kc, Cd.Mode.size(mx)), compat.ey(x, y, at, a2, hcomp), hc, hlen, hky, rmy))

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

def mem.has.get.of(got: Maybe<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +b: Nat, +q: Nat, +n: Re.Nums, +m: Mm.Buffers,
  +eg: {List.get(&2, Nt.Wd, ws, b) == got : Maybe<&2, Nt.Wd>},
  hmem: St.Words(ws, n, m, 1, 0n),
  hin: K.P2(W.In(m, 1, St.At(b)), W.In(m, 1, U32.add(St.At(b), 1)))) ->
  St.Has(n, Maybe.default(&2, Nt.Wd, got, Nt.Wd.raw{Nil{}}), m, 1, b):
  match got eg hin:
    case Some{+w} eg0 _:
      %K.add.zero(b) : St.Has(n, w, m, 1, _)
      St.word.get(ws, b, n, m, 1, 0n, w, hmem, eg0)
    case None{} _ Tuple{in0, in1}:
      Rf.has.raw.nil(n, m, 1, b, in0, in1)

def mem.has.get(+n: Re.Nums, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +oks: List<&2, Bool>,
  +m: Mm.Buffers, +b: Nat,
  hhas: {Nt.Mem.has(b, pg) == True{} : Bool},
  his: St.Is(n, Nt.State{ws, gs, pg, cap, oks}, m)) ->
  K.P2({N.fits(29n, b) == True{} : Bool}, St.Has(n, Nt.Mem.get(ws, b), m, 1, b)):
  (_, is1) = his
  (hmem, is2) = is1
  (hcnt, _) = is2
  (+q, c1) = hcnt
  (+hle_pq, c2) = c1
  (+hlt_q, c3) = c2
  (+hsz, _) = c3
  +fq : {N.fits(16n, q) == True{} : Bool} = Wr.lt.fits.of(16n, q, K.lt.le(q, Q.times2(16n, 1n), hlt_q))
  +hlt_pg : Li.Le(1n+b, Q.times2(13n, pg)) =
    (%Fr.mul.times2(13n, pg) : Li.Le(1n+b, _); K.lt.le(b, Nat.mul(pg, 8192n), hhas))
  +hle_q : Li.Le(1n+b, Q.times2(13n, q)) =
    K.le.trans(1n+b, Q.times2(13n, pg), Q.times2(13n, q), hlt_pg,
      (%Fr.mul.times2(13n, pg) : Li.Le(_, Q.times2(13n, q));
       %Fr.mul.times2(13n, q) : Li.Le(Nat.mul(pg, Q.times2(13n, 1n)), _);
       Fr.mul.le.l(pg, q, Q.times2(13n, 1n), hle_pq)))
  +f29q = Fr.fits.times2(13n, 16n, q, fq)
  +f29b = N.fits.le(29n, b, Q.times2(13n, q), Li.le([b, Q.times2(13n, q)], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hle_q, Unit{}), {==}), f29q)
  +hin = Rf.buf.in.slot(m, 1, q, b, hsz, fq, hle_q)
  (f29b,
   (%Equal.sym(Maybe<&2, Nt.Wd>, Nt.Wds.get(ws, b), List.get(&2, Nt.Wd, ws, b), Rf.wds.get.eq(ws, b)) :
      St.Has(n, Maybe.default(&2, Nt.Wd, _, Nt.Wd.raw{Nil{}}), m, 1, b);
    mem.has.get.of(List.get(&2, Nt.Wd, ws, b), ws, b, q, n, m, {==}, hmem, hin)))

def mem.load.if.true(ok: Bool, +ws: List<&2, Nt.Wd>, +b: Nat, +w: Nt.Wd,
  h: {Nt.Mem.load.if(ok, ws, b) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  K.P2({ok == True{} : Bool}, {Nt.Mem.get(ws, b) == w : Nt.Wd}):
  match ok h:
    case True{} h0:
      ({==}, K.some.inj(Nt.Wd, Nt.Mem.get(ws, b), w, h0))
    case False{} h0:
      K.none.some(Nt.Wd, K.P2({False{} == True{} : Bool}, {Nt.Mem.get(ws, b) == w : Nt.Wd}), w, h0)

def mem.load.decode.hit(+n: Re.Nums, +ws: List<&2, Nt.Wd>, +m: Mm.Buffers, +a: Nat, +i: Nat, +w: Nt.Wd, +xl: U32,
  +elo: {xl == Re.Number(n, Cd.Word32.k{Cd.Low8(a)}) : U32},
  +ew: {Nt.Mem.get(ws, Nat.add(i, a)) == w : Nt.Wd},
  got: K.P2({N.fits(29n, Nat.add(i, a)) == True{} : Bool}, St.Has(n, Nt.Mem.get(ws, Nat.add(i, a)), m, 1, Nat.add(i, a)))) ->
  Sigma<&2, &2, U32, wl => Sigma<&2, &2, U32, wh =>
    K.P2(Re.Is(n, w, wl, wh),
      O.Two(m, 1, U32.add(O.Right(xl, 2n), O.Left(U32.from_nat(i), 1n)), wl, wh))>>:
  (+f29b, hhas) = got
  (+wl, h1) = hhas
  (+wh, h2) = h1
  (rw, hholds) = h2
  +f29a = N.fits.le(29n, a, Nat.add(i, a), Li.le([i, a], [], Li.E.v{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Unit{}, {==}), f29b)
  +f32a = Fr.fits.times2(3n, 29n, a, f29a)
  +el = {Equal.trans(U32, xl, Re.Number(n, Cd.Word32.k{Cd.Low8(a)}), Cd.Low8(a), elo, number.k(n, Cd.Low8(a))) : {xl == Cd.Low8(a) : U32}}
  (wl, (wh,
    ((%ew : Re.Is(n, _, wl, wh); rw),
     (%Equal.sym(U32, xl, Cd.Low8(a), el) : O.Two(m, 1, U32.add(O.Right(_, 2n), O.Left(U32.from_nat(i), 1n)), wl, wh);
      %Equal.sym(U32, U32.add(O.Right(Cd.Low8(a), 2n), O.Left(U32.from_nat(i), 1n)), St.At(Nat.add(a, i)), Rf.cell.addr(a, i, f32a)) : O.Two(m, 1, _, wl, wh);
      %K.add.comm(i, a) : O.Two(m, 1, St.At(_), wl, wh); hholds))))

def mem.load.decode.step(+n: Re.Nums, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +oks: List<&2, Bool>,
  +m: Mm.Buffers, +a: Nat, +i: Nat, +w: Nt.Wd, +xl: U32,
  +elo: {xl == Re.Number(n, Cd.Word32.k{Cd.Low8(a)}) : U32},
  his: St.Is(n, Nt.State{ws, gs, pg, cap, oks}, m),
  ht: K.P2({Nt.Mem.has(Nat.add(i, a), pg) == True{} : Bool}, {Nt.Mem.get(ws, Nat.add(i, a)) == w : Nt.Wd})) ->
  Sigma<&2, &2, U32, wl => Sigma<&2, &2, U32, wh =>
    K.P2(Re.Is(n, w, wl, wh),
      O.Two(m, 1, U32.add(O.Right(xl, 2n), O.Left(U32.from_nat(i), 1n)), wl, wh))>>:
  (hhas, ew) = ht
  mem.load.decode.hit(n, ws, m, a, i, w, xl, elo, ew, mem.has.get(n, ws, gs, pg, cap, oks, m, Nat.add(i, a), hhas, his))

def mem.load.decode(+n: Re.Nums, +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +oks: List<&2, Bool>,
  +m: Mm.Buffers, xw: Nt.Wd, +i: Nat, +w: Nt.Wd, +xl: U32, +xh: U32,
  rx: Re.Is(n, xw, xl, xh),
  hl: {Nt.Mem.load(ws, pg, xw, i) == Some{w} : Maybe<&2, Nt.Wd>},
  his: St.Is(n, Nt.State{ws, gs, pg, cap, oks}, m)) ->
  Sigma<&2, &2, U32, wl => Sigma<&2, &2, U32, wh =>
    K.P2(Re.Is(n, w, wl, wh),
      O.Two(m, 1, U32.add(O.Right(xl, 2n), O.Left(U32.from_nat(i), 1n)), wl, wh))>>:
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
    case Nt.Wd.raw{+bs} Tuple{_, e}:
      Empty.absurd(Re.Is(n, Nt.Wd.raw{bs}, Re.Lo(n, Cd.Wd.ref(Nt.Wd.raw{bs})), Re.Hi(n, Cd.Wd.ref(Nt.Wd.raw{bs}))), e)
    case Nt.Wd.flat{+fws, +fpg} Tuple{_, e}:
      Empty.absurd(Re.Is(n, Nt.Wd.flat{fws, fpg}, Re.Lo(n, Cd.Wd.ref(Nt.Wd.flat{fws, fpg})), Re.Hi(n, Cd.Wd.ref(Nt.Wd.flat{fws, fpg}))), e)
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

def wd.ref.match.of(+n: Re.Nums, +w: Nt.Wd, +m: Mm.Buffers, +fp: Nat,
  hc: Sigma<&2, &2, Cd.Word32, wl => Sigma<&2, &2, Cd.Word32, wh => {Cd.Wd.ref(w) == Cd.Ref.const{wl, wh} : Cd.Ref}>>) ->
  RefMatch(Cd.Wd.ref(w), n, m, fp, Re.Lo(n, Cd.Wd.ref(w)), Re.Hi(n, Cd.Wd.ref(w))):
  (+wl, h1) = hc
  (+wh, er) = h1
  %Equal.sym(Cd.Ref, Cd.Wd.ref(w), Cd.Ref.const{wl, wh}, er) : RefMatch(_, n, m, fp, Re.Lo(n, _), Re.Hi(n, _))
  ({==}, {==})

def wd.ref.match(+n: Re.Nums, +w: Nt.Wd, +m: Mm.Buffers, +fp: Nat) ->
  RefMatch(Cd.Wd.ref(w), n, m, fp, Re.Lo(n, Cd.Wd.ref(w)), Re.Hi(n, Cd.Wd.ref(w))):
  wd.ref.match.of(n, w, m, fp, Bl.wd.ref.is_const(w))

def wd.ref.bound.of(+w: Nt.Wd, +b: Nat,
  hc: Sigma<&2, &2, Cd.Word32, wl => Sigma<&2, &2, Cd.Word32, wh => {Cd.Wd.ref(w) == Cd.Ref.const{wl, wh} : Cd.Ref}>>) ->
  RefBound(Cd.Wd.ref(w), b):
  (+wl, h1) = hc
  (+wh, er) = h1
  %Equal.sym(Cd.Ref, Cd.Wd.ref(w), Cd.Ref.const{wl, wh}, er) : RefBound(_, b)
  Unit{}

def wd.ref.bound(+w: Nt.Wd, +b: Nat) -> RefBound(Cd.Wd.ref(w), b):
  wd.ref.bound.of(w, b, Bl.wd.ref.is_const(w))

def wd.ref.leaves.of(+w: Nt.Wd,
  hc: Sigma<&2, &2, Cd.Word32, wl => Sigma<&2, &2, Cd.Word32, wh => {Cd.Wd.ref(w) == Cd.Ref.const{wl, wh} : Cd.Ref}>>) ->
  {Cd.Ref.leaves(Cd.Wd.ref(w)) == True{} : Bool}:
  (+wl, h1) = hc
  (+wh, er) = h1
  %Equal.sym(Cd.Ref, Cd.Wd.ref(w), Cd.Ref.const{wl, wh}, er) : {Cd.Ref.leaves(_) == True{} : Bool}
  {==}

def wd.ref.leaves(+w: Nt.Wd) -> {Cd.Ref.leaves(Cd.Wd.ref(w)) == True{} : Bool}:
  wd.ref.leaves.of(w, Bl.wd.ref.is_const(w))

def wd.ref.not_any.of(+w: Nt.Wd,
  hc: Sigma<&2, &2, Cd.Word32, wl => Sigma<&2, &2, Cd.Word32, wh => {Cd.Wd.ref(w) == Cd.Ref.const{wl, wh} : Cd.Ref}>>) ->
  NotAny(Cd.Wd.ref(w)):
  (+wl, h1) = hc
  (+wh, er) = h1
  %Equal.sym(Cd.Ref, Cd.Wd.ref(w), Cd.Ref.const{wl, wh}, er) : NotAny(_)
  Unit{}

def wd.ref.not_any(+w: Nt.Wd) -> NotAny(Cd.Wd.ref(w)):
  wd.ref.not_any.of(w, Bl.wd.ref.is_const(w))

def load.place.pack(+j: Nat, +i: Nat, +w: Nt.Wd, +n: Re.Nums, +m: Mm.Buffers, +fp: Nat, +len_vs: Nat,
  +xl: U32, +hlt: {Nat.is_lt(i, 1000n) == True{} : Bool},
  hplo: F.At(m, 0, St.At(Nat.add(j, fp)), xl),
  hj: Li.Le(1n+j, len_vs),
  dec: Sigma<&2, &2, U32, wl => Sigma<&2, &2, U32, wh =>
    K.P2(Re.Is(n, w, wl, wh), O.Two(m, 1, U32.add(O.Right(xl, 2n), O.Left(U32.from_nat(i), 1n)), wl, wh))>>) ->
  Sigma<&2, &2, U32, lo => Sigma<&2, &2, U32, hi =>
    K.P2(Re.Is(n, w, lo, hi),
      K.P2(RefMatch(Cd.Ref.cell{j, i}, n, m, fp, lo, hi),
        RefBound(Cd.Ref.cell{j, i}, len_vs)))>>:
  (+wl, d1) = dec
  (+wh, d2) = d1
  (rw, htwo) = d2
  (wl, (wh, (rw, ((xl, (hlt, (hplo, htwo))), hj))))

def load.place.has(+j: Nat, +i: Nat, +xw: Nt.Wd, +w: Nt.Wd, +n: Re.Nums,
  +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +oks: List<&2, Bool>,
  +m: Mm.Buffers, +fp: Nat, +len_vs: Nat,
  +hlt: {Nat.is_lt(i, 1000n) == True{} : Bool},
  +hl: {Nt.Mem.load(ws, pg, xw, i) == Some{w} : Maybe<&2, Nt.Wd>},
  hj: Li.Le(1n+j, len_vs),
  his: St.Is(n, Nt.State{ws, gs, pg, cap, oks}, m),
  has: St.Has(n, xw, m, 0, Nat.add(j, fp))) ->
  Sigma<&2, &2, U32, lo => Sigma<&2, &2, U32, hi =>
    K.P2(Re.Is(n, w, lo, hi),
      K.P2(RefMatch(Cd.Ref.cell{j, i}, n, m, fp, lo, hi),
        RefBound(Cd.Ref.cell{j, i}, len_vs)))>>:
  (+xl, h1) = has
  (+xh, h2) = h1
  (rx, h3) = h2
  (hplo, _) = h3
  load.place.pack(j, i, w, n, m, fp, len_vs, xl, hlt, hplo, hj,
    mem.load.decode(n, ws, gs, pg, cap, oks, m, xw, i, w, xl, xh, rx, hl, his))

def load.place.match(+j: Nat, +i: Nat, +w: Nt.Wd, +n: Re.Nums, +top: Nat, +two: U32,
  +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +oks: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +m: Mm.Buffers,
  +hlt: {Nat.is_lt(i, 1000n) == True{} : Bool},
  +he: {Nt.Exp.load.run(ws, pg, Nt.Wds.get(vs, j), i) == Some{w} : Maybe<&2, Nt.Wd>},
  hinv: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, m),
  got: Maybe<&2, Nt.Wd>, +eg: {Nt.Wds.get(vs, j) == got : Maybe<&2, Nt.Wd>}) ->
  Sigma<&2, &2, U32, lo => Sigma<&2, &2, U32, hi =>
    K.P2(Re.Is(n, w, lo, hi),
      K.P2(RefMatch(Cd.Ref.cell{j, i}, n, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank), lo, hi),
        RefBound(Cd.Ref.cell{j, i}, List.length(&2, Nt.Wd, vs))))>>:
  (_, hi1) = hinv
  (_, hi2) = hi1
  (his, hi3) = hi2
  (hloc, _) = hi3
  match got eg:
    case None{} eg0:
      K.none.some(Nt.Wd, Sigma<&2, &2, U32, lo => Sigma<&2, &2, U32, hi => K.P2(Re.Is(n, w, lo, hi), K.P2(RefMatch(Cd.Ref.cell{j, i}, n, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank), lo, hi), RefBound(Cd.Ref.cell{j, i}, List.length(&2, Nt.Wd, vs))))>>,
        w, (%eg0 : {Nt.Exp.load.run(ws, pg, _, i) == Some{w} : Maybe<&2, Nt.Wd>}; he))
    case Some{+xw} eg0:
      +fp = Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)
      +elg = Equal.trans(Maybe<&2, Nt.Wd>, List.get(&2, Nt.Wd, vs, j), Nt.Wds.get(vs, j), Some{xw}, Equal.sym(Maybe<&2, Nt.Wd>, Nt.Wds.get(vs, j), List.get(&2, Nt.Wd, vs, j), Rf.wds.get.eq(vs, j)), eg0)
      +hl : {Nt.Mem.load(ws, pg, xw, i) == Some{w} : Maybe<&2, Nt.Wd>} = (%eg0 : {Nt.Exp.load.run(ws, pg, _, i) == Some{w} : Maybe<&2, Nt.Wd>}; he)
      load.place.has(j, i, xw, w, n, ws, gs, pg, cap, oks, m, fp, List.length(&2, Nt.Wd, vs), hlt, hl,
        get.lt.len(vs, j, xw, elg), his, St.word.get(vs, j, n, m, 0, fp, xw, hloc, elg))

def load.ref.place.go(ok: Bool, lt: Bool, x: Nt.Exp, +i: Nat, +rf: Cd.Ref,
  el: {Nat.is_lt(i, 1000n) == lt : Bool},
  ep: {Cd.Load.ref(ok && lt, x, i) == Some{rf} : Maybe<&2, Cd.Ref>}) ->
  Sigma<&2, &2, Nat, j => K.P2({ok == True{} : Bool}, K.P2({Nat.is_lt(i, 1000n) == True{} : Bool}, K.P2({x == Nt.Exp.loc{j} : Nt.Exp}, {rf == Cd.Ref.cell{j, i} : Cd.Ref})))>:
  match ok lt x el ep:
    case True{} True{} Nt.Exp.loc{+j} e1 ep1:
      (j, ({==}, (e1, ({==}, Equal.sym(Cd.Ref, Cd.Ref.cell{j, i}, rf, K.some.inj(Cd.Ref, Cd.Ref.cell{j, i}, rf, ep1))))))
    case False{} _ +x0 _ ep0:
      K.none.some(Cd.Ref, Sigma<&2, &2, Nat, j => K.P2({False{} == True{} : Bool}, K.P2({Nat.is_lt(i, 1000n) == True{} : Bool}, K.P2({x0 == Nt.Exp.loc{j} : Nt.Exp}, {rf == Cd.Ref.cell{j, i} : Cd.Ref})))>, rf, ep0)
    case True{} False{} +x0 _ ep0:
      K.none.some(Cd.Ref, Sigma<&2, &2, Nat, j => K.P2({True{} == True{} : Bool}, K.P2({Nat.is_lt(i, 1000n) == True{} : Bool}, K.P2({x0 == Nt.Exp.loc{j} : Nt.Exp}, {rf == Cd.Ref.cell{j, i} : Cd.Ref})))>, rf, ep0)
    case True{} True{} Nt.Exp.imm{+w0} _ ep0:
      K.none.some(Cd.Ref, Sigma<&2, &2, Nat, j => K.P2({True{} == True{} : Bool}, K.P2({Nat.is_lt(i, 1000n) == True{} : Bool}, K.P2({Nt.Exp.imm{w0} == Nt.Exp.loc{j} : Nt.Exp}, {rf == Cd.Ref.cell{j, i} : Cd.Ref})))>, rf, ep0)
    case True{} True{} Nt.Exp.reg{+k} _ ep0:
      K.none.some(Cd.Ref, Sigma<&2, &2, Nat, j => K.P2({True{} == True{} : Bool}, K.P2({Nat.is_lt(i, 1000n) == True{} : Bool}, K.P2({Nt.Exp.reg{k} == Nt.Exp.loc{j} : Nt.Exp}, {rf == Cd.Ref.cell{j, i} : Cd.Ref})))>, rf, ep0)
    case True{} True{} Nt.Exp.load{+x0, +i0} _ ep0:
      K.none.some(Cd.Ref, Sigma<&2, &2, Nat, j => K.P2({True{} == True{} : Bool}, K.P2({Nat.is_lt(i, 1000n) == True{} : Bool}, K.P2({Nt.Exp.load{x0, i0} == Nt.Exp.loc{j} : Nt.Exp}, {rf == Cd.Ref.cell{j, i} : Cd.Ref})))>, rf, ep0)
    case True{} True{} Nt.Exp.field{+k, +x0, +i0} _ ep0:
      K.none.some(Cd.Ref, Sigma<&2, &2, Nat, j => K.P2({True{} == True{} : Bool}, K.P2({Nat.is_lt(i, 1000n) == True{} : Bool}, K.P2({Nt.Exp.field{k, x0, i0} == Nt.Exp.loc{j} : Nt.Exp}, {rf == Cd.Ref.cell{j, i} : Cd.Ref})))>, rf, ep0)
    case True{} True{} Nt.Exp.byte{+x0, +y0} _ ep0:
      K.none.some(Cd.Ref, Sigma<&2, &2, Nat, j => K.P2({True{} == True{} : Bool}, K.P2({Nat.is_lt(i, 1000n) == True{} : Bool}, K.P2({Nt.Exp.byte{x0, y0} == Nt.Exp.loc{j} : Nt.Exp}, {rf == Cd.Ref.cell{j, i} : Cd.Ref})))>, rf, ep0)
    case True{} True{} Nt.Exp.op{+o, +x0, +y0} _ ep0:
      K.none.some(Cd.Ref, Sigma<&2, &2, Nat, j => K.P2({True{} == True{} : Bool}, K.P2({Nat.is_lt(i, 1000n) == True{} : Bool}, K.P2({Nt.Exp.op{o, x0, y0} == Nt.Exp.loc{j} : Nt.Exp}, {rf == Cd.Ref.cell{j, i} : Cd.Ref})))>, rf, ep0)
    case True{} True{} Nt.Exp.if{+o, +x0, +y0, +a0, +b0} _ ep0:
      K.none.some(Cd.Ref, Sigma<&2, &2, Nat, j => K.P2({True{} == True{} : Bool}, K.P2({Nat.is_lt(i, 1000n) == True{} : Bool}, K.P2({Nt.Exp.if{o, x0, y0, a0, b0} == Nt.Exp.loc{j} : Nt.Exp}, {rf == Cd.Ref.cell{j, i} : Cd.Ref})))>, rf, ep0)

def load.ref.place(+ok: Bool, +x: Nt.Exp, +i: Nat, +rf: Cd.Ref,
  ep: {Cd.Load.ref(ok && Nat.is_lt(i, 1000n), x, i) == Some{rf} : Maybe<&2, Cd.Ref>}) ->
  Sigma<&2, &2, Nat, j => K.P2({ok == True{} : Bool}, K.P2({Nat.is_lt(i, 1000n) == True{} : Bool}, K.P2({x == Nt.Exp.loc{j} : Nt.Exp}, {rf == Cd.Ref.cell{j, i} : Cd.Ref})))>:
  load.ref.place.go(ok, Nat.is_lt(i, 1000n), x, i, rf, {==}, ep)

def pick.leaves.true(ok: Bool, +r: Cd.Ref, h: {Cd.Ref.leaves(r) == True{} : Bool}) ->
  Bool.pick(Data, ok, Unit, {Cd.Ref.leaves(r) == True{} : Bool}):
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
          K.P2(NotAny(rf), Bool.pick(Data, ok, Unit, {Cd.Ref.leaves(rf) == True{} : Bool})))))>>:
  (+lo, h1) = has
  (+hi0, h2) = h1
  (rw, hh) = h2
  (lo, (hi0, (rw,
    (%Equal.sym(Cd.Ref, rf, Cd.Ref.local{i}, erf) : K.P2(RefMatch(_, n, m, fp, lo, hi0), K.P2(RefBound(_, len_vs), K.P2(NotAny(_), Bool.pick(Data, ok, Unit, {Cd.Ref.leaves(_) == True{} : Bool}))));
     (hh, (hi, (Unit{}, pick.leaves.true(ok, Cd.Ref.local{i}, {==}))))))))

def place.reg.of(+i: Nat, +ok: Bool, +rf: Cd.Ref, +w: Nt.Wd, +n: Re.Nums, +m: Mm.Buffers, +fp: Nat, +len_vs: Nat,
  +erf: {rf == Cd.Ref.reg{U32.add(8, U32.from_nat(i))} : Cd.Ref}, hi8: Li.Le(1n+i, 8n),
  has: St.Has(n, w, m, 0, Nat.add(i, 8n))) ->
  Sigma<&2, &2, U32, lo => Sigma<&2, &2, U32, hi =>
    K.P2(Re.Is(n, w, lo, hi),
      K.P2(RefMatch(rf, n, m, fp, lo, hi),
        K.P2(RefBound(rf, len_vs),
          K.P2(NotAny(rf), Bool.pick(Data, ok, Unit, {Cd.Ref.leaves(rf) == True{} : Bool})))))>>:
  (+lo, h1) = has
  (+hi0, h2) = h1
  (rw, hh) = h2
  (lo, (hi0, (rw,
    (%Equal.sym(Cd.Ref, rf, Cd.Ref.reg{U32.add(8, U32.from_nat(i))}, erf) : K.P2(RefMatch(_, n, m, fp, lo, hi0), K.P2(RefBound(_, len_vs), K.P2(NotAny(_), Bool.pick(Data, ok, Unit, {Cd.Ref.leaves(_) == True{} : Bool}))));
     ((i, ({==}, (hi8, hh))), (Unit{}, (Unit{}, pick.leaves.true(ok, Cd.Ref.reg{U32.add(8, U32.from_nat(i))}, {==}))))))))

def place.load.pack(+ok: Bool, +rf: Cd.Ref, +j: Nat, +i: Nat, +w: Nt.Wd, +n: Re.Nums, +m: Mm.Buffers, +fp: Nat, +len_vs: Nat,
  +eok: {ok == True{} : Bool}, +erf: {rf == Cd.Ref.cell{j, i} : Cd.Ref},
  res: Sigma<&2, &2, U32, lo => Sigma<&2, &2, U32, hi =>
    K.P2(Re.Is(n, w, lo, hi),
      K.P2(RefMatch(Cd.Ref.cell{j, i}, n, m, fp, lo, hi), RefBound(Cd.Ref.cell{j, i}, len_vs)))>>) ->
  Sigma<&2, &2, U32, lo => Sigma<&2, &2, U32, hi =>
    K.P2(Re.Is(n, w, lo, hi),
      K.P2(RefMatch(rf, n, m, fp, lo, hi),
        K.P2(RefBound(rf, len_vs),
          K.P2(NotAny(rf), Bool.pick(Data, ok, Unit, {Cd.Ref.leaves(rf) == True{} : Bool})))))>>:
  (+lo, r1) = res
  (+hi0, r2) = r1
  (rw, r3) = r2
  (rm, rb) = r3
  (lo, (hi0, (rw,
    (%Equal.sym(Cd.Ref, rf, Cd.Ref.cell{j, i}, erf) : K.P2(RefMatch(_, n, m, fp, lo, hi0), K.P2(RefBound(_, len_vs), K.P2(NotAny(_), Bool.pick(Data, ok, Unit, {Cd.Ref.leaves(_) == True{} : Bool}))));
     (rm, (rb, (Unit{}, (%Equal.sym(Bool, ok, True{}, eok) : Bool.pick(Data, _, Unit, {Cd.Ref.leaves(Cd.Ref.cell{j, i}) == True{} : Bool}); Unit{}))))))))

def place.load.of(+ok: Bool, +x: Nt.Exp, +i: Nat, +rf: Cd.Ref, +w: Nt.Wd,
  +n: Re.Nums, +top: Nat, +two: U32,
  +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +oks: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool, +m: Mm.Buffers,
  ev: {Nt.Exp.load.run(ws, pg, Nt.Exp.run(x, vs, ws, gs, pg), i) == Some{w} : Maybe<&2, Nt.Wd>},
  hinv: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, m),
  lp: Sigma<&2, &2, Nat, j => K.P2({ok == True{} : Bool}, K.P2({Nat.is_lt(i, 1000n) == True{} : Bool}, K.P2({x == Nt.Exp.loc{j} : Nt.Exp}, {rf == Cd.Ref.cell{j, i} : Cd.Ref})))>) ->
  Sigma<&2, &2, U32, lo => Sigma<&2, &2, U32, hi =>
    K.P2(Re.Is(n, w, lo, hi),
      K.P2(RefMatch(rf, n, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank), lo, hi),
        K.P2(RefBound(rf, List.length(&2, Nt.Wd, vs)),
          K.P2(NotAny(rf), Bool.pick(Data, ok, Unit, {Cd.Ref.leaves(rf) == True{} : Bool})))))>>:
  (+j, +lp1) = lp
  +eok = K.p2.fst({ok == True{} : Bool}, K.P2({Nat.is_lt(i, 1000n) == True{} : Bool}, K.P2({x == Nt.Exp.loc{j} : Nt.Exp}, {rf == Cd.Ref.cell{j, i} : Cd.Ref})), lp1)
  +lp2 = K.p2.snd({ok == True{} : Bool}, K.P2({Nat.is_lt(i, 1000n) == True{} : Bool}, K.P2({x == Nt.Exp.loc{j} : Nt.Exp}, {rf == Cd.Ref.cell{j, i} : Cd.Ref})), lp1)
  +hlt = K.p2.fst({Nat.is_lt(i, 1000n) == True{} : Bool}, K.P2({x == Nt.Exp.loc{j} : Nt.Exp}, {rf == Cd.Ref.cell{j, i} : Cd.Ref}), lp2)
  +lp3 = K.p2.snd({Nat.is_lt(i, 1000n) == True{} : Bool}, K.P2({x == Nt.Exp.loc{j} : Nt.Exp}, {rf == Cd.Ref.cell{j, i} : Cd.Ref}), lp2)
  +ex = K.p2.fst({x == Nt.Exp.loc{j} : Nt.Exp}, {rf == Cd.Ref.cell{j, i} : Cd.Ref}, lp3)
  +erf = K.p2.snd({x == Nt.Exp.loc{j} : Nt.Exp}, {rf == Cd.Ref.cell{j, i} : Cd.Ref}, lp3)
  +ev2 : {Nt.Exp.load.run(ws, pg, Nt.Wds.get(vs, j), i) == Some{w} : Maybe<&2, Nt.Wd>} =
    (%ex : {Nt.Exp.load.run(ws, pg, Nt.Exp.run(_, vs, ws, gs, pg), i) == Some{w} : Maybe<&2, Nt.Wd>}; ev)
  place.load.pack(ok, rf, j, i, w, n, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank), List.length(&2, Nt.Wd, vs), eok, erf,
    load.place.match(j, i, w, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, m, hlt, ev2, hinv, Nt.Wds.get(vs, j), {==}))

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
      K.P2(RefMatch(rf, n, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank), lo, hi),
        K.P2(RefBound(rf, List.length(&2, Nt.Wd, vs)),
          K.P2(NotAny(rf), Bool.pick(Data, ok, Unit, {Cd.Ref.leaves(rf) == True{} : Bool})))))>>:
  match e hok ep ev hinv:
    case Nt.Exp.loc{+i} _ ep0 ev0 Tuple{_, Tuple{_, Tuple{_, Tuple{hloc, _}}}}:
      +fp = Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)
      +erf = Equal.sym(Cd.Ref, Cd.Ref.local{i}, rf, K.some.inj(Cd.Ref, Cd.Ref.local{i}, rf, ep0))
      +elg = Equal.trans(Maybe<&2, Nt.Wd>, List.get(&2, Nt.Wd, vs, i), Nt.Wds.get(vs, i), Some{w}, Equal.sym(Maybe<&2, Nt.Wd>, Nt.Wds.get(vs, i), List.get(&2, Nt.Wd, vs, i), Rf.wds.get.eq(vs, i)), ev0)
      place.loc.of(i, ok, rf, w, n, m, fp, List.length(&2, Nt.Wd, vs), erf, get.lt.len(vs, i, w, elg),
        St.word.get(vs, i, n, m, 0, fp, w, hloc, elg))
    case Nt.Exp.imm{+w0} hok0 ep0 ev0 _:
      +fp = Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)
      +ew = K.some.inj(Nt.Wd, w0, w, ev0)
      +erf = Equal.sym(Cd.Ref, Cd.Wd.ref(w0), rf, K.some.inj(Cd.Ref, Cd.Wd.ref(w0), rf, ep0))
      (Re.Lo(n, Cd.Wd.ref(w0)), (Re.Hi(n, Cd.Wd.ref(w0)),
        ((%ew : Re.Is(n, _, Re.Lo(n, Cd.Wd.ref(w0)), Re.Hi(n, Cd.Wd.ref(w0))); ok.is.whole(n, w0, hok0)),
         (%Equal.sym(Cd.Ref, rf, Cd.Wd.ref(w0), erf) : K.P2(RefMatch(_, n, m, fp, Re.Lo(n, Cd.Wd.ref(w0)), Re.Hi(n, Cd.Wd.ref(w0))), K.P2(RefBound(_, List.length(&2, Nt.Wd, vs)), K.P2(NotAny(_), Bool.pick(Data, ok, Unit, {Cd.Ref.leaves(_) == True{} : Bool}))));
          (wd.ref.match(n, w0, m, fp), (wd.ref.bound(w0, List.length(&2, Nt.Wd, vs)), (wd.ref.not_any(w0), pick.leaves.true(ok, Cd.Wd.ref(w0), wd.ref.leaves(w0)))))))))
    case Nt.Exp.reg{+i} _ ep0 ev0 Tuple{_, Tuple{_, Tuple{Tuple{hreg, _}, _}}}:
      +fp = Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)
      +erf = Equal.sym(Cd.Ref, Cd.Ref.reg{U32.add(8, U32.from_nat(i))}, rf, K.some.inj(Cd.Ref, Cd.Ref.reg{U32.add(8, U32.from_nat(i))}, rf, ep0))
      +elg = Equal.trans(Maybe<&2, Nt.Wd>, List.get(&2, Nt.Wd, gs, i), Nt.Wds.get(gs, i), Some{w}, Equal.sym(Maybe<&2, Nt.Wd>, Nt.Wds.get(gs, i), List.get(&2, Nt.Wd, gs, i), Rf.wds.get.eq(gs, i)), ev0)
      +hi8 = K.le.trans(1n+i, List.length(&2, Nt.Wd, gs), 8n, get.lt.len(gs, i, w, elg), hgs)
      place.reg.of(i, ok, rf, w, n, m, fp, List.length(&2, Nt.Wd, vs), erf, hi8,
        St.word.get(gs, i, n, m, 0, 8n, w, hreg, elg))
    case Nt.Exp.load{+x, +i} _ ep0 ev0 hinv0:
      place.load.of(ok, x, i, rf, w, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, m, ev0, hinv0,
        load.ref.place(ok, x, i, rf, ep0))
    case Nt.Exp.field{_, _, _} _ ep0 _ _:
      K.none.some(Cd.Ref, Sigma<&2, &2, U32, lo => Sigma<&2, &2, U32, hi => K.P2(Re.Is(n, w, lo, hi), K.P2(RefMatch(rf, n, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank), lo, hi), K.P2(RefBound(rf, List.length(&2, Nt.Wd, vs)), K.P2(NotAny(rf), Bool.pick(Data, ok, Unit, {Cd.Ref.leaves(rf) == True{} : Bool})))))>>, rf, ep0)
    case Nt.Exp.byte{_, _} _ ep0 _ _:
      K.none.some(Cd.Ref, Sigma<&2, &2, U32, lo => Sigma<&2, &2, U32, hi => K.P2(Re.Is(n, w, lo, hi), K.P2(RefMatch(rf, n, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank), lo, hi), K.P2(RefBound(rf, List.length(&2, Nt.Wd, vs)), K.P2(NotAny(rf), Bool.pick(Data, ok, Unit, {Cd.Ref.leaves(rf) == True{} : Bool})))))>>, rf, ep0)
    case Nt.Exp.op{_, _, _} _ ep0 _ _:
      K.none.some(Cd.Ref, Sigma<&2, &2, U32, lo => Sigma<&2, &2, U32, hi => K.P2(Re.Is(n, w, lo, hi), K.P2(RefMatch(rf, n, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank), lo, hi), K.P2(RefBound(rf, List.length(&2, Nt.Wd, vs)), K.P2(NotAny(rf), Bool.pick(Data, ok, Unit, {Cd.Ref.leaves(rf) == True{} : Bool})))))>>, rf, ep0)
    case Nt.Exp.if{_, _, _, _, _} _ ep0 _ _:
      K.none.some(Cd.Ref, Sigma<&2, &2, U32, lo => Sigma<&2, &2, U32, hi => K.P2(Re.Is(n, w, lo, hi), K.P2(RefMatch(rf, n, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank), lo, hi), K.P2(RefBound(rf, List.length(&2, Nt.Wd, vs)), K.P2(NotAny(rf), Bool.pick(Data, ok, Unit, {Cd.Ref.leaves(rf) == True{} : Bool})))))>>, rf, ep0)

# Section 4: Universal single-instruction runners and Steps.put (Goal #2)
# -----------------------------------------------------------------------

# Exact-halves execution result for writing (rl, rh) into local d (used by Calc.two)
def PutExact(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +rl: U32, +rh: U32, +d: Nat, +t: Nat, +r: Cd.Out, +o: Cd.Out, +budget: Nat,
  -c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, -gs: List<&2, Maybe<&2, Nat>>, -xs: Md.Bytes(), -qs: Md.Bytes(), -most: U32) -> Data:
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +pc2 = JumpTarget(pc, Cd.Out.count(o), Cd.Out.count(r))
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 => Sigma<&2, &2, U32, kc2 =>
    K.P2(L.Le(k, budget),
      K.P2(Bl.Same3(m, m2),
        K.P2(SameMem(sp, top, bank, m, m2),
          K.P2(SameRegs(m, m2),
            K.P2(KeepOther(t, d, m, m2, fp),
              K.P2(Sp.Inv(n, top, two, s, vs, cs, bank, m2),
                K.P2(W.Holds(m2, 0, St.At(Nat.add(d, fp)), rl, rh),
                  K.P2(Bl.Block(Out.xs(r), n, m2, pc2, kc2),
                    Aw.At(Md.Steps(k, c, most), m2, pc2, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs)))))))))>>>

# Execution result for writing a word w into local d, landing at r (pure Data!)
def PutRes(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +w: Nt.Wd, +d: Nat, +t: Nat, +r: Cd.Out, +o: Cd.Out, +budget: Nat,
  -c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, -gs: List<&2, Maybe<&2, Nat>>, -xs: Md.Bytes(), -qs: Md.Bytes(), -most: U32) -> Data:
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +pc2 = JumpTarget(pc, Cd.Out.count(o), Cd.Out.count(r))
  Sigma<&2, &2, Nat, k => Sigma<&2, &2, Mm.Buffers, m2 => Sigma<&2, &2, U32, kc2 =>
    K.P2(L.Le(k, budget),
      K.P2(Bl.Same3(m, m2),
        K.P2(SameMem(sp, top, bank, m, m2),
          K.P2(SameRegs(m, m2),
            K.P2(KeepOther(t, d, m, m2, fp),
              K.P2(Sp.Inv(n, top, two, s, vs, cs, bank, m2),
                K.P2(St.Has(n, w, m2, 0, Nat.add(d, fp)),
                  K.P2(Bl.Block(Out.xs(r), n, m2, pc2, kc2),
                    Aw.At(Md.Steps(k, c, most), m2, pc2, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs)))))))))>>>

def put_exact.to_res(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +w: Nt.Wd, +rl: U32, +rh: U32, +d: Nat, +t: Nat, +r: Cd.Out, +o: Cd.Out, +budget: Nat,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  rw: Re.Is(n, w, rl, rh),
  ex: PutExact(n, top, two, s, vs, cs, bank, rl, rh, d, t, r, o, budget, c, m, pc, acc, gs, xs, qs, most)) ->
  PutRes(n, top, two, s, vs, cs, bank, w, d, t, r, o, budget, c, m, pc, acc, gs, xs, qs, most):
  (+k, e1) = ex
  (+m2, e2) = e1
  (+kc2, e3) = e2
  (hk, e4) = e3
  (s3, e5) = e4
  (s1, e6) = e5
  (sr, e7) = e6
  (ko, e8) = e7
  (hi, e9) = e8
  (hh, e10) = e9
  (k, (m2, (kc2, (hk, (s3, (s1, (sr, (ko, (hi, ((rl, (rh, (rw, hh))), e10))))))))))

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
  +two => +pc => +fp => +alt => +sp => +acc => +e => +d => +m3 => ins => hw =>
    D.one(Ma.Op.number(op), two, pc, fp, alt, sp, acc, e, d, x1, x2, y1, y2, m, False{}, U32.add(pc, 4), fp, alt, sp, acc, d, rl, rh, fp, m, m3,
      ins, hv(two)(pc)(fp)(alt)(sp)(acc)(e)(d), hpl, hw)

def inv.room(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +m: Mm.Buffers, hi: Sp.Inv(n, top, two, s, vs, cs, bank, m)) -> Fr.Room(m, top):
  (_, h1) = hi
  (hr, _) = h1
  hr

def give.step.pack(+op: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Nat, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +rl: U32, +rh: U32,
  +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +m3: Mm.Buffers, +pc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk: L.Le(k, 1n), +s3: Bl.Same3(m, m3), +s1: SameMem(List.length(&2, Fr.Saved, cs), top, bank, m, m3), +sr: SameRegs(m, m3),
  +ko: KeepOther(top, d, m, m3, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  hi3: Sp.Inv(n, top, two, s, vs, cs, bank, m3),
  hh3: W.Holds(m3, 0, St.At(Nat.add(d, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))), rl, rh),
  at3: Aw.At(Md.Step(Md.Steps(k, c, most), most), m3, U32.add(pc, 4), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs),
  peeled: Sigma<&2, &2, U32, kc2 => Bl.Block(Out.xs(r), n, m3, JumpTarget(pc, Cd.Out.count(Cd.Give(op, x, y, d, r)), Cd.Out.count(r)), kc2)>) ->
  PutExact(n, top, two, s, vs, cs, bank, rl, rh, d, top, r, Cd.Give(op, x, y, d, r), 2n, c, m, pc, acc, gs, xs, qs, most):
  (+kc2, hbr) = peeled
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +o = Cd.Give(op, x, y, d, r)
  +ecnt : {Cd.Out.count(o) == U32.inc(Cd.Out.count(r)) : U32} =
    Equal.trans(U32, Cd.Out.count(o), Cd.Out.count(Cd.Put(op, x, y, d, r)), U32.inc(Cd.Out.count(r)),
      out.count.uses(Cd.Put(op, x, y, d, r), d), out.count.ins(r, Cd.Instr{op, x, y, 0, Cd.Word32.k{U32.from_nat(d)}}))
  +epc : {U32.add(pc, 4) == JumpTarget(pc, Cd.Out.count(o), Cd.Out.count(r)) : U32} =
    (%Equal.sym(U32, Cd.Out.count(o), U32.inc(Cd.Out.count(r)), ecnt) : {U32.add(pc, 4) == JumpTarget(pc, _, Cd.Out.count(r)) : U32};
     jump.inc.self(pc, Cd.Out.count(r)))
  (1n+k, (m3, (kc2, (hk, (s3, (s1, (sr, (ko, (hi3, (hh3, (hbr,
    (%Equal.sym(Md.Cfg, Md.Steps(1n+k, c, most), Md.Step(Md.Steps(k, c, most), most), Sp.steps.succ(k, c, most)) :
      Aw.At(_, m3, JumpTarget(pc, Cd.Out.count(o), Cd.Out.count(r)), U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs);
     %epc : Aw.At(Md.Step(Md.Steps(k, c, most), most), m3, _, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs);
     at3))))))))))))

def give.step.put(+op: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Nat, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +rh: U32,
  +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +ws: List<&2, Lo.Low>, +pc: U32, +kc: U32, +acc: U32,
  +left: U32, +b: Nat, +ts: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk: L.Le(k, 1n), +s3_1: Bl.Same3(m, m2), +s1_1: SameMem(List.length(&2, Fr.Saved, cs), top, bank, m, m2), +sr_1: SameRegs(m, m2),
  +kb_1: KeepBelow(top, m, m2, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  +lw: Lo.Lows(ws, m, m2),
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs_d: Li.Le(List.length(&2, Nt.Wd, vs), d),
  +hd: Li.Le(1n+d, top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hlt_end: Li.Le(1n+Nat.add(d, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), Fr.Frame.end(top)),
  fturn: @+ws0: List<&2, Lo.Low> -> @+m0: Mm.Buffers -> @+x1: U32 -> @+x2: U32 -> @+y1: U32 -> @+y2: U32 ->
    Lo.Lows(ws0, m, m0) -> IsVal(x, xl, xh, x1, x2) -> IsVal(y, yl, yh, y1, y2) ->
    GiveTurn(op, x1, x2, y1, y2, rl, rh, m0),
  +hi2: Sp.Inv(n, top, two, s, vs, cs, bank, m2),
  up: Aw.Up(Md.Steps(k, c, most), m2, left, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, b, Md.Rest{ts, gs, xs, qs}),
  hb: Bl.Block(Out.xs(Cd.Give(op, x, y, d, r)), n, m, pc, kc),
  dec: Sigma<&2, &2, U32, x1 => Sigma<&2, &2, U32, x2 => Sigma<&2, &2, U32, y1 => Sigma<&2, &2, U32, y2 =>
    K.P2(IsVal(x, xl, xh, x1, x2), K.P2(IsVal(y, yl, yh, y1, y2),
      S.Ins(m2, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), Ma.Op.number(op), U32.or(0, U32.or(De.Mode.e(Cd.Ref.mode(x, U32.sub(kc, pc))), De.Mode.e(Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(x, U32.sub(kc, pc)))))))), Re.Number(n, Cd.Word32.k{U32.from_nat(d)}), x1, x2, y1, y2)))>>>>,
  can: W.Can.two(m2, 0, St.At(Nat.add(d, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))), rl, rh)) ->
  PutExact(n, top, two, s, vs, cs, bank, rl, rh, d, top, r, Cd.Give(op, x, y, d, r), 2n, c, m, pc, acc, gs, xs, qs, most):
  (+x1, d1) = dec
  (+x2, d2) = d1
  (+y1, d3) = d2
  (+y2, d4) = d3
  (vx, d5) = d4
  (vy, ins0) = d5
  (+m3, +hp) = can
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +ee = U32.or(0, U32.or(De.Mode.e(Cd.Ref.mode(x, U32.sub(kc, pc))), De.Mode.e(Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(x, U32.sub(kc, pc))))))))
  +ins = {(%number.k(n, U32.from_nat(d)) : S.Ins(m2, pc, U32.from_nat(fp), Ma.Op.number(op), ee, _, x1, x2, y1, y2); ins0) :
    S.Ins(m2, pc, U32.from_nat(fp), Ma.Op.number(op), ee, U32.from_nat(d), x1, x2, y1, y2)}
  +hp2 = {(%Equal.sym(U32, S.Place(U32.from_nat(fp), U32.from_nat(d)), St.At(Nat.add(d, fp)), Sp.place.comm(fp, d)) :
    {T.Puts(m2, 0, _, rl, rh) == Some{m3} : Maybe<&2, Mm.Buffers>}; hp) :
    {T.Puts(m2, 0, S.Place(U32.from_nat(fp), U32.from_nat(d)), rl, rh) == Some{m3} : Maybe<&2, Mm.Buffers>}}
  +at3 = Aw.going(Md.Steps(k, c, most), left, two, pc, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), acc, m2, U32.add(pc, 4), U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), acc, m3, b, ts, gs, xs, qs, most, up,
    fturn(ws)(m2)(x1)(x2)(y1)(y2)(lw)(vx)(vy)(two)(pc)(U32.from_nat(fp))(U32.from_nat(Fr.Alt(sp, top, bank)))(U32.from_nat(sp))(acc)(ee)(U32.from_nat(d))(m3)(ins)(hp2))
  +s3_2 = Bl.same3.put(m2, 0, St.At(Nat.add(d, fp)), rl, rh, m3, hp, {==})
  +s3 = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m3, 3), Mm.Buffers.at(m2, 3), Mm.Buffers.at(m, 3), s3_2, s3_1)
  +hr2 = inv.room(n, top, two, s, vs, cs, bank, m2, hi2)
  +s1 = same_mem.trans(sp, top, bank, m, m2, m3, s1_1, same_mem.put(m2, m3, sp, top, bank, d, rl, rh, hp, hr2, hsp, hd))
  +hfd = Fr.room.fits(m2, top, Nat.add(d, fp), hr2, hlt_end)
  +hge64 = Li.le([d, fp], [Li.Two{Li.E.k{64n}, Li.E.v{1n}}], Li.E.k{64n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (Fr.fp.ge64(sp, top, bank), Unit{}), {==})
  +sr = same_regs.trans(m, m2, m3, sr_1, same_regs.put.local(m2, m3, Nat.add(d, fp), rl, rh, hp, hfd, hge64))
  +ko = keep.other.trans(top, d, m, m2, m3, fp, keep.below.to.other(top, d, m, m2, fp, kb_1), keep.put.other(m2, m3, sp, top, bank, d, rl, rh, hp, hr2, hsp, hd))
  +hi3 = K.p2.fst(Sp.Inv(n, top, two, s, vs, cs, bank, m3), St.Has(n, Nt.Wd.raw{Nil{}}, m3, 0, Nat.add(d, fp)),
    inv.put.local(n, top, two, s, vs, cs, bank, d, Nt.Wd.raw{Nil{}}, rl, rh, m2, m3, hgs, hvs_d, hd, hsp, hp, Unit{}, hi2))
  +hh3 = W.puts.there(m2, 0, St.At(Nat.add(d, fp)), rl, rh, m3, St.at.ne.next(Nat.add(d, fp), hfd), hp)
  give.step.pack(op, x, y, d, r, n, top, two, s, vs, cs, bank, rl, rh, c, k, m, m2, m3, pc, acc, gs, xs, qs, most,
    hk, s3, s1, sr, ko, hi3, hh3, at3,
    peel.give(op, x, y, d, r)(n)(m3)(pc)(kc)(Bl.block.same3(Out.xs(Cd.Give(op, x, y, d, r)), n, m, m3, pc, kc, s3, hb)))

def give.step.woke(+op: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Nat, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +rh: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs_d: Li.Le(List.length(&2, Nt.Wd, vs), d),
  +hd: Li.Le(1n+d, top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hcomp: Compat(x, y),
  +rbx: RefBound(x, top), +rby: RefBound(y, top),
  rmx: RefMatch(x, n, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank), xl, xh),
  rmy: RefMatch(y, n, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank), yl, yh),
  fturn: @+ws: List<&2, Lo.Low> -> @+m2: Mm.Buffers -> @+x1: U32 -> @+x2: U32 -> @+y1: U32 -> @+y2: U32 ->
    Lo.Lows(ws, m, m2) -> IsVal(x, xl, xh, x1, x2) -> IsVal(y, yl, yh, y1, y2) ->
    GiveTurn(op, x1, x2, y1, y2, rl, rh, m2),
  +hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  +hb: Bl.Block(Out.xs(Cd.Give(op, x, y, d, r)), n, m, pc, kc),
  wk: WokeCalm5(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs, most)) ->
  PutExact(n, top, two, s, vs, cs, bank, rl, rh, d, top, r, Cd.Give(op, x, y, d, r), 2n, c, m, pc, acc, gs, xs, qs, most):
  (+k, wk1) = wk
  (+m2, wk2) = wk1
  (+ws, wk3) = wk2
  (+left, wk4) = wk3
  (+b, wk5) = wk4
  (+ts, wk6) = wk5
  (+hk, wk7) = wk6
  (+lw, wk8) = wk7
  (calm2, (er5, up)) = wk8
  +hr = inv.room(n, top, two, s, vs, cs, bank, m, hi)
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +s3_1 = Bl.same3.low(ws, m, m2, lw)
  +s1_1 = same_mem.low(ws, m, m2, sp, top, bank, lw, er5, hr, hsp)
  +sr_1 = same_regs.low(ws, m, m2, lw)
  +kb_1 = keep.low(ws, m, m2, sp, top, bank, lw, hr, hsp)
  +hvs_le = Li.le([List.length(&2, Nt.Wd, vs), d, top], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.v{0n}, Li.E.v{2n}, (hvs_d, (hd, Unit{})), {==})
  +hi2 = Sp.inv.low(n, top, two, s, vs, cs, bank, ws, m, m2, lw, hgs, hvs_le, hsp, calm2, hi)
  +hr2 = inv.room(n, top, two, s, vs, cs, bank, m2, hi2)
  +rmx2 = ref.match.low(x, n, ws, m, m2, sp, top, bank, xl, xh, lw, hr, hsp, rbx, rmx)
  +rmy2 = ref.match.low(y, n, ws, m, m2, sp, top, bank, yl, yh, lw, hr, hsp, rby, rmy)
  +o = Cd.Give(op, x, y, d, r)
  +hb2 = Bl.block.same3(Out.xs(o), n, m, m2, pc, kc, s3_1, hb)
  +hb2_c : Bl.Block(Con{Cd.Instr{op, x, y, 0, Cd.Word32.k{U32.from_nat(d)}}, Out.xs(r)}, n, m2, pc, kc) =
    (%Equal.trans(List<&2, Cd.Instr>, Out.xs(o), Out.xs(Cd.Put(op, x, y, d, r)), Con{Cd.Instr{op, x, y, 0, Cd.Word32.k{U32.from_nat(d)}}, Out.xs(r)},
      out.xs.uses(Cd.Put(op, x, y, d, r), d), out.xs.ins(r, Cd.Instr{op, x, y, 0, Cd.Word32.k{U32.from_nat(d)}})) : Bl.Block(_, n, m2, pc, kc); hb2)
  +hlt_end = {(%K.add.comm(fp, d) : Li.Le(1n+_, Fr.Frame.end(top)); Fr.local.lt.end(sp, top, bank, d, hsp, hd)) : Li.Le(1n+Nat.add(d, fp), Fr.Frame.end(top))}
  give.step.put(op, x, y, d, r, n, top, two, s, vs, cs, bank, xl, xh, yl, yh, rl, rh, c, k, m, m2, ws, pc, kc, acc, left, b, ts, gs, xs, qs, most,
    hk, s3_1, s1_1, sr_1, kb_1, lw, hgs, hvs_d, hd, hsp, hlt_end, fturn, hi2, up, hb,
    decode.ins(op, x, y, Cd.Word32.k{U32.from_nat(d)}, Out.xs(r), n, m2, pc, kc, fp, xl, xh, yl, yh, hcomp, rmx2, rmy2, hb2_c),
    Fr.room.can(m2, top, Nat.add(d, fp), rl, rh, hr2, hlt_end))

# LAW: Execute any Cd.Give(op, x, y, d, r) instruction in <= 2 model steps, yielding exact halves (rl, rh)
def give.step.exact(+op: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Nat, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +rh: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs_d: Li.Le(List.length(&2, Nt.Wd, vs), d),
  +hd: Li.Le(1n+d, top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hcomp: Compat(x, y),
  +rbx: RefBound(x, top), +rby: RefBound(y, top),
  rmx: RefMatch(x, n, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank), xl, xh),
  rmy: RefMatch(y, n, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank), yl, yh),
  fturn: @+ws: List<&2, Lo.Low> -> @+m2: Mm.Buffers -> @+x1: U32 -> @+x2: U32 -> @+y1: U32 -> @+y2: U32 ->
    Lo.Lows(ws, m, m2) -> IsVal(x, xl, xh, x1, x2) -> IsVal(y, yl, yh, y1, y2) ->
    GiveTurn(op, x1, x2, y1, y2, rl, rh, m2),
  +hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  hb: Bl.Block(Out.xs(Cd.Give(op, x, y, d, r)), n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs)) ->
  PutExact(n, top, two, s, vs, cs, bank, rl, rh, d, top, r, Cd.Give(op, x, y, d, r), 2n, c, m, pc, acc, gs, xs, qs, most):
  (calm, hi1) = hi
  (hr, _) = hi1
  +sp = List.length(&2, Fr.Saved, cs)
  +htop = Li.le([d, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (hd, Unit{}), {==})
  +nz = Fr.fp.ne0(m, sp, top, bank, hr, hsp, htop)
  give.step.woke(op, x, y, d, r, n, top, two, s, vs, cs, bank, xl, xh, yl, yh, rl, rh, c, m, pc, kc, acc, gs, xs, qs, most,
    hgs, hvs_d, hd, hsp, hcomp, rbx, rby, rmx, rmy, fturn, hi, hb,
    wake.same5(c, m, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs, most, calm, nz, at))

# LAW: Execute any Cd.Give(op, x, y, d, r) instruction in <= 2 model steps
def give.step(+op: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +d: Nat, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +w: Nt.Wd, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +rh: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs_d: Li.Le(List.length(&2, Nt.Wd, vs), d),
  +hd: Li.Le(1n+d, top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hcomp: Compat(x, y),
  +rbx: RefBound(x, top), +rby: RefBound(y, top),
  rmx: RefMatch(x, n, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank), xl, xh),
  rmy: RefMatch(y, n, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank), yl, yh),
  rw: Re.Is(n, w, rl, rh),
  fturn: @+ws: List<&2, Lo.Low> -> @+m2: Mm.Buffers -> @+x1: U32 -> @+x2: U32 -> @+y1: U32 -> @+y2: U32 ->
    Lo.Lows(ws, m, m2) -> IsVal(x, xl, xh, x1, x2) -> IsVal(y, yl, yh, y1, y2) ->
    GiveTurn(op, x1, x2, y1, y2, rl, rh, m2),
  +hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  hb: Bl.Block(Out.xs(Cd.Give(op, x, y, d, r)), n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs)) ->
  PutRes(n, top, two, s, vs, cs, bank, w, d, top, r, Cd.Give(op, x, y, d, r), 2n, c, m, pc, acc, gs, xs, qs, most):
  put_exact.to_res(n, top, two, s, vs, cs, bank, w, rl, rh, d, top, r, Cd.Give(op, x, y, d, r), 2n, c, m, pc, acc, gs, xs, qs, most, rw,
    give.step.exact(op, x, y, d, r, n, top, two, s, vs, cs, bank, xl, xh, yl, yh, rl, rh, c, m, pc, kc, acc, gs, xs, qs, most,
      hgs, hvs_d, hd, hsp, hcomp, rbx, rby, rmx, rmy, fturn, hi, hb, at))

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
                Aw.At(Md.Steps(k, c, most), m2, pc_out, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs)))))))>>

def go.step.dec(+k_tgt: U32, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +left: U32, +b: Nat, +ts: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk: L.Le(k, 1n), +s3: Bl.Same3(m, m2), +s1: SameMem(List.length(&2, Fr.Saved, cs), top, bank, m, m2), +sr: SameRegs(m, m2),
  +kb: KeepBelow(top, m, m2, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  hi2: Sp.Inv(n, top, two, s, vs, cs, bank, m2),
  up: Aw.Up(Md.Steps(k, c, most), m2, left, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, b, Md.Rest{ts, gs, xs, qs}),
  dec: Sigma<&2, &2, U32, x1 => Sigma<&2, &2, U32, x2 => Sigma<&2, &2, U32, y1 => Sigma<&2, &2, U32, y2 =>
    K.P2(IsVal(Cd.Ref.any{}, 0, 0, x1, x2), K.P2(IsVal(Cd.Ref.any{}, 0, 0, y1, y2),
      S.Ins(m2, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), 61, 0, Re.Number(n, Cd.Far(k_tgt, r)), x1, x2, y1, y2)))>>>>) ->
  JumpRes(n, top, two, s, vs, cs, bank, JumpTarget(pc, Cd.Out.count(Cd.Go(k_tgt, r)), k_tgt), 2n, c, m, acc, gs, xs, qs, most):
  (+x1, d1) = dec
  (+x2, d2) = d1
  (+y1, d3) = d2
  (+y2, d4) = d3
  (_, d5) = d4
  (_, ins) = d5
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +o = Cd.Go(k_tgt, r)
  +dv = Re.Number(n, Cd.Far(k_tgt, r))
  +at2 = Aw.going(Md.Steps(k, c, most), left, two, pc, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), acc, m2, U32.add(pc, dv), U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), acc, m2, b, ts, gs, xs, qs, most, up,
    D.none(61, two, pc, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), acc, 0, dv, x1, x2, y1, y2, m2, False{}, U32.add(pc, dv), U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), acc, dv, x1, x2, U32.from_nat(fp), m2, ins, Ch.go(two, pc, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), acc, 0, dv, x1, x2, y1, y2, m2), ({==}, {==})))
  +epc : {U32.add(pc, dv) == JumpTarget(pc, Cd.Out.count(o), k_tgt) : U32} =
    (%Equal.sym(U32, Cd.Out.count(o), U32.inc(Cd.Out.count(r)), out.count.ins(r, Cd.Instr{Ma.Op.go{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Far(k_tgt, r)})) : {U32.add(pc, dv) == JumpTarget(pc, _, k_tgt) : U32};
     jump.far(n, pc, k_tgt, r))
  (1n+k, (m2, (hk, (s3, (s1, (sr, (kb, (hi2,
    (%Equal.sym(Md.Cfg, Md.Steps(1n+k, c, most), Md.Step(Md.Steps(k, c, most), most), Sp.steps.succ(k, c, most)) :
      Aw.At(_, m2, JumpTarget(pc, Cd.Out.count(o), k_tgt), U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs);
     %epc : Aw.At(Md.Step(Md.Steps(k, c, most), most), m2, _, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs);
     at2)))))))))

def go.step.woke(+k_tgt: U32, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  hb: Bl.Block(Out.xs(Cd.Go(k_tgt, r)), n, m, pc, kc),
  wk: WokeCalm5(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs, most)) ->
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
  +hb2_c : Bl.Block(Con{Cd.Instr{Ma.Op.go{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Far(k_tgt, r)}, Out.xs(r)}, n, m2, pc, kc) =
    (%out.xs.ins(r, Cd.Instr{Ma.Op.go{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Far(k_tgt, r)}) : Bl.Block(_, n, m2, pc, kc); hb2)
  go.step.dec(k_tgt, r, n, top, two, s, vs, cs, bank, c, k, m, m2, pc, kc, acc, left, b, ts, gs, xs, qs, most,
    hk, s3, s1, sr, kb, hi2, up,
    decode.ins(Ma.Op.go{}, Cd.Ref.any{}, Cd.Ref.any{}, Cd.Far(k_tgt, r), Out.xs(r), n, m2, pc, kc, fp, 0, 0, 0, 0, Unit{}, Unit{}, Unit{}, hb2_c))

# LAW: Execute Cd.Go(k_tgt, r) in <= 2 model steps, jumping to JumpTarget(pc, count, k_tgt)
def go.step(+k_tgt: U32, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +htop: Li.Le(1n, top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  hb: Bl.Block(Out.xs(Cd.Go(k_tgt, r)), n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs)) ->
  JumpRes(n, top, two, s, vs, cs, bank, JumpTarget(pc, Cd.Out.count(Cd.Go(k_tgt, r)), k_tgt), 2n, c, m, acc, gs, xs, qs, most):
  (calm, hi1) = hi
  (hr, _) = hi1
  +sp = List.length(&2, Fr.Saved, cs)
  +nz = Fr.fp.ne0(m, sp, top, bank, hr, hsp, htop)
  go.step.woke(k_tgt, r, n, top, two, s, vs, cs, bank, c, m, pc, kc, acc, gs, xs, qs, most, hgs, hvs, hsp, hi, hb,
    wake.same5(c, m, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs, most, calm, nz, at))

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
      U32.is_eq(U32.sub(U32.sub(x2, y2), Me.Bit(U32.is_lt(x1, y1))), 0) && U32.is_ne(U32.sub(x1, y1), 4294967295)

type TestOp is Data:
  TestOp{bt: BaseTest, neg: Bool}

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
      Ts.turn(0, neg, BaseTest.eval(BaseTest.eq{}, x1, x2, y1, y2), x1, x2, y1, y2, m, two, pc, fp, alt, sp, acc, e, d, ins0, Ts.eq(x1, x2, y1, y2, m, neg, two, pc, fp, alt, sp, acc, e, d), ({==}, ({==}, ({==}, {==}))))
    case BaseTest.lt{} ins0:
      Ts.turn(1, neg, BaseTest.eval(BaseTest.lt{}, x1, x2, y1, y2), x1, x2, y1, y2, m, two, pc, fp, alt, sp, acc, e, d, ins0, Ts.lt(x1, x2, y1, y2, m, neg, two, pc, fp, alt, sp, acc, e, d), ({==}, ({==}, ({==}, {==}))))
    case BaseTest.kind{} ins0:
      Ts.turn(2, neg, BaseTest.eval(BaseTest.kind{}, x1, x2, y1, y2), x1, x2, y1, y2, m, two, pc, fp, alt, sp, acc, e, d, ins0, Ts.kind(x1, x2, y1, y2, m, neg, two, pc, fp, alt, sp, acc, e, d), ({==}, ({==}, ({==}, {==}))))
    case BaseTest.high{} ins0:
      Ts.turn(3, neg, BaseTest.eval(BaseTest.high{}, x1, x2, y1, y2), x1, x2, y1, y2, m, two, pc, fp, alt, sp, acc, e, d, ins0, Ts.high(x1, x2, y1, y2, m, neg, two, pc, fp, alt, sp, acc, e, d), ({==}, ({==}, ({==}, {==}))))
    case BaseTest.low{} ins0:
      Ts.turn(4, neg, BaseTest.eval(BaseTest.low{}, x1, x2, y1, y2), x1, x2, y1, y2, m, two, pc, fp, alt, sp, acc, e, d, ins0, Ts.low(x1, x2, y1, y2, m, neg, two, pc, fp, alt, sp, acc, e, d), ({==}, ({==}, ({==}, {==}))))
    case BaseTest.near{} ins0:
      Ts.turn(5, neg, BaseTest.eval(BaseTest.near{}, x1, x2, y1, y2), x1, x2, y1, y2, m, two, pc, fp, alt, sp, acc, e, d, ins0, Ts.near(x1, x2, y1, y2, m, neg, two, pc, fp, alt, sp, acc, e, d), ({==}, ({==}, ({==}, {==}))))

def test.op.turn(to: TestOp, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers,
  +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e: U32, +d: U32,
  ins: S.Ins(m, pc, fp, Ma.Op.number(TestOp.op(to)), e, d, x1, x2, y1, y2)) ->
  S.Turns(two, pc, fp, alt, sp, acc, m, False{}, Bool.pick(U32, TestOp.eval(to, x1, x2, y1, y2), U32.add(pc, 4), U32.add(pc, d)), fp, alt, sp, acc, m):
  match to ins:
    case TestOp{+bt, False{}} ins0:
      base.test.turn(bt, False{}, x1, x2, y1, y2, m, two, pc, fp, alt, sp, acc, e, d, ins0)
    case TestOp{+bt, True{}} ins0:
      base.test.turn(bt, True{}, x1, x2, y1, y2, m, two, pc, fp, alt, sp, acc, e, d, ins0)

def isval.eq(r: Cd.Ref, +lo: U32, +hi: U32, +v1: U32, +v2: U32, na: NotAny(r), iv: IsVal(r, lo, hi, v1, v2)) ->
  K.P2({v1 == lo : U32}, {v2 == hi : U32}):
  match r na iv:
    case Cd.Ref.any{} e _: Empty.absurd(K.P2({v1 == lo : U32}, {v2 == hi : U32}), e)
    case Cd.Ref.local{_} _ p: p
    case Cd.Ref.const{_, _} _ p: p
    case Cd.Ref.cell{_, _} _ p: p
    case Cd.Ref.reg{_} _ p: p

def test.step.dec(+to: TestOp, +x: Cd.Ref, +y: Cd.Ref, +k_tgt: U32, +r: Cd.Out, +res: Bool,
  +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m2: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +left: U32, +b: Nat, +ts: List<&2, Nat>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk: L.Le(k, 1n), +s3: Bl.Same3(m, m2), +s1: SameMem(List.length(&2, Fr.Saved, cs), top, bank, m, m2), +sr: SameRegs(m, m2),
  +kb: KeepBelow(top, m, m2, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  +heval: {TestOp.eval(to, xl, xh, yl, yh) == res : Bool},
  +nax: NotAny(x), +nay: NotAny(y),
  hi2: Sp.Inv(n, top, two, s, vs, cs, bank, m2),
  up: Aw.Up(Md.Steps(k, c, most), m2, left, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, b, Md.Rest{ts, gs, xs, qs}),
  dec: Sigma<&2, &2, U32, x1 => Sigma<&2, &2, U32, x2 => Sigma<&2, &2, U32, y1 => Sigma<&2, &2, U32, y2 =>
    K.P2(IsVal(x, xl, xh, x1, x2), K.P2(IsVal(y, yl, yh, y1, y2),
      S.Ins(m2, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), Ma.Op.number(TestOp.op(to)), U32.or(0, U32.or(De.Mode.e(Cd.Ref.mode(x, U32.sub(kc, pc))), De.Mode.e(Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(x, U32.sub(kc, pc)))))))), Re.Number(n, Cd.Far(k_tgt, r)), x1, x2, y1, y2)))>>>>) ->
  JumpRes(n, top, two, s, vs, cs, bank, Bool.pick(U32, res, U32.add(pc, 4), JumpTarget(pc, Cd.Out.count(Cd.Test(TestOp.op(to), x, y, k_tgt, r)), k_tgt)), 2n, c, m, acc, gs, xs, qs, most):
  (+x1, d1) = dec
  (+x2, d2) = d1
  (+y1, d3) = d2
  (+y2, d4) = d3
  (vx, d5) = d4
  (vy, ins) = d5
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +o = Cd.Test(TestOp.op(to), x, y, k_tgt, r)
  +eqx = isval.eq(x, xl, xh, x1, x2, nax, vx)
  +ex1 = K.p2.fst({x1 == xl : U32}, {x2 == xh : U32}, eqx)
  +ex2 = K.p2.snd({x1 == xl : U32}, {x2 == xh : U32}, eqx)
  +eqy = isval.eq(y, yl, yh, y1, y2, nay, vy)
  +ey1 = K.p2.fst({y1 == yl : U32}, {y2 == yh : U32}, eqy)
  +ey2 = K.p2.snd({y1 == yl : U32}, {y2 == yh : U32}, eqy)
  +dv = Re.Number(n, Cd.Far(k_tgt, r))
  +ee = U32.or(0, U32.or(De.Mode.e(Cd.Ref.mode(x, U32.sub(kc, pc))), De.Mode.e(Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(x, U32.sub(kc, pc))))))))
  +at2 = Aw.going(Md.Steps(k, c, most), left, two, pc, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), acc, m2, Bool.pick(U32, TestOp.eval(to, x1, x2, y1, y2), U32.add(pc, 4), U32.add(pc, dv)), U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), acc, m2, b, ts, gs, xs, qs, most, up,
    test.op.turn(to, x1, x2, y1, y2, m2, two, pc, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), acc, ee, dv, ins))
  +eev : {TestOp.eval(to, x1, x2, y1, y2) == res : Bool} =
    (%Equal.sym(U32, x1, xl, ex1) : {TestOp.eval(to, _, x2, y1, y2) == res : Bool};
     %Equal.sym(U32, x2, xh, ex2) : {TestOp.eval(to, xl, _, y1, y2) == res : Bool};
     %Equal.sym(U32, y1, yl, ey1) : {TestOp.eval(to, xl, xh, _, y2) == res : Bool};
     %Equal.sym(U32, y2, yh, ey2) : {TestOp.eval(to, xl, xh, yl, _) == res : Bool}; heval)
  +efar : {U32.add(pc, dv) == JumpTarget(pc, Cd.Out.count(o), k_tgt) : U32} =
    (%Equal.sym(U32, Cd.Out.count(o), U32.inc(Cd.Out.count(r)), out.count.ins(r, Cd.Instr{TestOp.op(to), x, y, 0, Cd.Far(k_tgt, r)})) : {U32.add(pc, dv) == JumpTarget(pc, _, k_tgt) : U32};
     jump.far(n, pc, k_tgt, r))
  (1n+k, (m2, (hk, (s3, (s1, (sr, (kb, (hi2,
    (%Equal.sym(Md.Cfg, Md.Steps(1n+k, c, most), Md.Step(Md.Steps(k, c, most), most), Sp.steps.succ(k, c, most)) :
      Aw.At(_, m2, Bool.pick(U32, res, U32.add(pc, 4), JumpTarget(pc, Cd.Out.count(o), k_tgt)), U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs);
     %eev : Aw.At(Md.Step(Md.Steps(k, c, most), most), m2, Bool.pick(U32, _, U32.add(pc, 4), JumpTarget(pc, Cd.Out.count(o), k_tgt)), U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs);
     %efar : Aw.At(Md.Step(Md.Steps(k, c, most), most), m2, Bool.pick(U32, TestOp.eval(to, x1, x2, y1, y2), U32.add(pc, 4), _), U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs);
     at2)))))))))

def test.step.woke(+to: TestOp, +x: Cd.Ref, +y: Cd.Ref, +k_tgt: U32, +r: Cd.Out, +res: Bool,
  +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +heval: {TestOp.eval(to, xl, xh, yl, yh) == res : Bool},
  +nax: NotAny(x), +nay: NotAny(y),
  +hcomp: Compat(x, y), +rbx: RefBound(x, top), +rby: RefBound(y, top),
  rmx: RefMatch(x, n, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank), xl, xh),
  rmy: RefMatch(y, n, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank), yl, yh),
  +hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  hb: Bl.Block(Out.xs(Cd.Test(TestOp.op(to), x, y, k_tgt, r)), n, m, pc, kc),
  wk: WokeCalm5(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs, most)) ->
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
  +o = Cd.Test(TestOp.op(to), x, y, k_tgt, r)
  +hb2 = Bl.block.same3(Out.xs(o), n, m, m2, pc, kc, s3, hb)
  +hb2_c : Bl.Block(Con{Cd.Instr{TestOp.op(to), x, y, 0, Cd.Far(k_tgt, r)}, Out.xs(r)}, n, m2, pc, kc) =
    (%out.xs.ins(r, Cd.Instr{TestOp.op(to), x, y, 0, Cd.Far(k_tgt, r)}) : Bl.Block(_, n, m2, pc, kc); hb2)
  test.step.dec(to, x, y, k_tgt, r, res, n, top, two, s, vs, cs, bank, xl, xh, yl, yh, c, k, m, m2, pc, kc, acc, left, b, ts, gs, xs, qs, most,
    hk, s3, s1, sr, kb, heval, nax, nay, hi2, up,
    decode.ins(TestOp.op(to), x, y, Cd.Far(k_tgt, r), Out.xs(r), n, m2, pc, kc, fp, xl, xh, yl, yh, hcomp, rmx2, rmy2, hb2_c))

# LAW: Execute Cd.Test(TestOp.op(to), x, y, k_tgt, r) in <= 2 model steps
def test.step(+to: TestOp, +x: Cd.Ref, +y: Cd.Ref, +k_tgt: U32, +r: Cd.Out, +res: Bool,
  +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +htop: Li.Le(1n, top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +heval: {TestOp.eval(to, xl, xh, yl, yh) == res : Bool},
  +nax: NotAny(x), +nay: NotAny(y),
  +hcomp: Compat(x, y), +rbx: RefBound(x, top), +rby: RefBound(y, top),
  rmx: RefMatch(x, n, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank), xl, xh),
  rmy: RefMatch(y, n, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank), yl, yh),
  +hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  hb: Bl.Block(Out.xs(Cd.Test(TestOp.op(to), x, y, k_tgt, r)), n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs)) ->
  JumpRes(n, top, two, s, vs, cs, bank, Bool.pick(U32, res, U32.add(pc, 4), JumpTarget(pc, Cd.Out.count(Cd.Test(TestOp.op(to), x, y, k_tgt, r)), k_tgt)), 2n, c, m, acc, gs, xs, qs, most):
  (calm, hi1) = hi
  (hr, _) = hi1
  +sp = List.length(&2, Fr.Saved, cs)
  +nz = Fr.fp.ne0(m, sp, top, bank, hr, hsp, htop)
  test.step.woke(to, x, y, k_tgt, r, res, n, top, two, s, vs, cs, bank, xl, xh, yl, yh, c, m, pc, kc, acc, gs, xs, qs, most,
    hgs, hvs, hsp, heval, nax, nay, hcomp, rbx, rby, rmx, rmy, hi, hb,
    wake.same5(c, m, pc, U32.from_nat(Fr.Fp(sp, top, bank)), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs, most, calm, nz, at))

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
      {res == True{} : Bool}
    case Con{Cd.Step.need{o, x, y}, rest}:
      Sigma<&2, &2, Bool, b =>
        K.P2(StepReady(Cd.Step.need{o, x, y}, n, m, fp, top, b),
          Bool.pick(Data, b, StepsEval(rest, n, m, fp, top, res), {res == False{} : Bool}))>
    case Con{Cd.Step.hit{o, x, y}, rest}:
      Sigma<&2, &2, Bool, b =>
        K.P2(StepReady(Cd.Step.hit{o, x, y}, n, m, fp, top, b),
          Bool.pick(Data, b, {res == True{} : Bool}, StepsEval(rest, n, m, fp, top, res)))>

def step.ready.keep(st: Cd.Step, +n: Re.Nums, +m: Mm.Buffers, +m2: Mm.Buffers, +fp: Nat, +top: Nat, +b: Bool,
  +s1: Same1(m, m2), +sr: SameRegs(m, m2), +kb: KeepBelow(top, m, m2, fp), h: StepReady(st, n, m, fp, top, b)) ->
  StepReady(st, n, m2, fp, top, b):
  match st h:
    case Cd.Step.need{+o, +x, +y} Tuple{+to, Tuple{+xl, Tuple{+xh, Tuple{+yl, Tuple{+yh, Tuple{eo, Tuple{hev, Tuple{nax, Tuple{nay, Tuple{hc, Tuple{+rbx, Tuple{+rby, Tuple{rmx, rmy}}}}}}}}}}}}}:
      (to, (xl, (xh, (yl, (yh, (eo, (hev, (nax, (nay, (hc, (rbx, (rby,
        (ref.match.keep_below(x, n, m, m2, fp, top, xl, xh, s1, sr, kb, rbx, rmx),
         ref.match.keep_below(y, n, m, m2, fp, top, yl, yh, s1, sr, kb, rby, rmy))))))))))))))
    case Cd.Step.hit{+o, +x, +y} Tuple{+bt, Tuple{+xl, Tuple{+xh, Tuple{+yl, Tuple{+yh, Tuple{eo, Tuple{hev, Tuple{nax, Tuple{nay, Tuple{hc, Tuple{+rbx, Tuple{+rby, Tuple{rmx, rmy}}}}}}}}}}}}}:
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
    case Con{Cd.Step.need{+o, +x, +y}, +rest} Tuple{False{}, Tuple{hs0, hr0}}:
      (False{}, (step.ready.keep(Cd.Step.need{o, x, y}, n, m, m2, fp, top, False{}, s1, sr, kb, hs0), hr0))
    case Con{Cd.Step.hit{+o, +x, +y}, +rest} Tuple{True{}, Tuple{hs0, hr0}}:
      (True{}, (step.ready.keep(Cd.Step.hit{o, x, y}, n, m, m2, fp, top, True{}, s1, sr, kb, hs0), hr0))
    case Con{Cd.Step.hit{+o, +x, +y}, +rest} Tuple{False{}, Tuple{hs0, hr0}}:
      (False{}, (step.ready.keep(Cd.Step.hit{o, x, y}, n, m, m2, fp, top, False{}, s1, sr, kb, hs0),
        steps.eval.keep(rest, n, m, m2, fp, top, res, s1, sr, kb, hr0)))

def steps.add(a: Nat, +b: Nat, +c: Md.Cfg, +most: U32) -> {Md.Steps(Nat.add(a, b), c, most) == Md.Steps(b, Md.Steps(a, c, most), most) : Md.Cfg}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      steps.add(p, b, Md.Step(c, most), most)

def jump.seq.of(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +pc2: U32, +b1: Nat, +b2: Nat, +c: Md.Cfg, +k1: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk1: L.Le(k1, b1), +s3_1: Bl.Same3(m, m1), +s1_1: SameMem(List.length(&2, Fr.Saved, cs), top, bank, m, m1), +sr_1: SameRegs(m, m1),
  +kb_1: KeepBelow(top, m, m1, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  r2: JumpRes(n, top, two, s, vs, cs, bank, pc2, b2, Md.Steps(k1, c, most), m1, acc, gs, xs, qs, most)) ->
  JumpRes(n, top, two, s, vs, cs, bank, pc2, Nat.add(b1, b2), c, m, acc, gs, xs, qs, most):
  (+k2, r2_1) = r2
  (+m2, r2_2) = r2_1
  (+hk2, r2_3) = r2_2
  (s3_2, r2_4) = r2_3
  (s1_2, r2_5) = r2_4
  (sr_2, r2_6) = r2_5
  (kb_2, r2_7) = r2_6
  (hi2, at2) = r2_7
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  (Nat.add(k1, k2), (m2,
    (Li.le([k1, b1, k2, b2], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.v{2n}, Li.E.v{3n}}], Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.a{Li.E.v{1n}, Li.E.v{3n}}, (hk1, (hk2, Unit{})), {==}),
     (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), s3_2, s3_1),
      (same_mem.trans(sp, top, bank, m, m1, m2, s1_1, s1_2),
       (same_regs.trans(m, m1, m2, sr_1, sr_2),
        (keep.below.trans(top, m, m1, m2, fp, kb_1, kb_2),
         (hi2,
          (%Equal.sym(Md.Cfg, Md.Steps(Nat.add(k1, k2), c, most), Md.Steps(k2, Md.Steps(k1, c, most), most), steps.add(k1, k2, c, most)) :
            Aw.At(_, m2, pc2, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs); at2)))))))))

def jump.seq(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +pc1: U32, +pc2: U32, +b1: Nat, +b2: Nat, +c: Md.Cfg, +m: Mm.Buffers, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  r1: JumpRes(n, top, two, s, vs, cs, bank, pc1, b1, c, m, acc, gs, xs, qs, most),
  f2: @+k1: Nat -> @+m1: Mm.Buffers ->
    Bl.Same3(m, m1) -> Same1(m, m1) -> SameRegs(m, m1) -> KeepBelow(top, m, m1, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)) ->
    Sp.Inv(n, top, two, s, vs, cs, bank, m1) ->
    Aw.At(Md.Steps(k1, c, most), m1, pc1, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs) ->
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
  jump.seq.of(n, top, two, s, vs, cs, bank, pc2, b1, b2, c, k1, m, m1, acc, gs, xs, qs, most, hk1, s3_1, s1_1, sr_1, kb_1,
    f2(k1)(m1)(s3_1)(same_mem.s1(List.length(&2, Fr.Saved, cs), top, bank, m, m1, s1_1))(sr_1)(kb_1)(hi1)(at1))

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
  Bl.Block(Out.xs(r), n, m, U32.add(pc, 4), U32.add(kc, Bl.Mode.consts(Cd.Ref.mode(x, U32.sub(kc, pc)), Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(x, U32.sub(kc, pc)))))))):
  (_, hb1) = hb
  (_, hrest) = hb1
  hrest

# LAW (Goal #2): Steps.put(ss, h, k, r) branches to h when StepsEval says True and to k when False,
# preserving Inv, buffer 3, buffer 1, registers, and all locals < top, in <= 2 * len(ss) model steps.
def steps.put(ss: List<&2, Cd.Step>, +h: U32, +k_tgt: U32, +r: Cd.Out, +res: Bool,
  +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs: Li.Le(List.length(&2, Nt.Wd, vs), top),
  +htop: Li.Le(1n, top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +eh: {h == Cd.Out.count(r) : U32},
  hev: StepsEval(ss, n, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank), top, res),
  hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  +hb: Bl.Block(Out.xs(Cd.Steps.put(ss, h, k_tgt, r)), n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs)) ->
  JumpRes(n, top, two, s, vs, cs, bank, JumpTarget(pc, Cd.Out.count(Cd.Steps.put(ss, h, k_tgt, r)), Bool.pick(U32, res, h, k_tgt)), Nat.double(List.length(&2, Cd.Step, ss)), c, m, acc, gs, xs, qs, most):
  match ss hev hb:
    case Nil{} +et _:
      +sp = List.length(&2, Fr.Saved, cs)
      +fp = Fr.Fp(sp, top, bank)
      +epc : {JumpTarget(pc, Cd.Out.count(r), Bool.pick(U32, res, h, k_tgt)) == pc : U32} =
        (%Equal.sym(Bool, res, True{}, et) : {JumpTarget(pc, Cd.Out.count(r), Bool.pick(U32, _, h, k_tgt)) == pc : U32};
         %Equal.sym(U32, h, Cd.Out.count(r), eh) : {JumpTarget(pc, Cd.Out.count(r), _) == pc : U32};
         jump.refl(pc, Cd.Out.count(r)))
      (0n, (m, ({==}, ({==}, (same_mem.refl(sp, top, bank, m), (same_regs.refl(m), (keep.refl(top, m, fp), (hi,
        (%Equal.sym(U32, JumpTarget(pc, Cd.Out.count(r), Bool.pick(U32, res, h, k_tgt)), pc, epc) :
          Aw.At(c, m, _, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs); at)))))))))
    case Con{Cd.Step.need{+op, +x, +y}, +rest} Tuple{True{}, Tuple{Tuple{+to, Tuple{+xl, Tuple{+xh, Tuple{+yl, Tuple{+yh, Tuple{+eo, Tuple{+hev1t, Tuple{+nax, Tuple{+nay, Tuple{+hc, Tuple{+rbx, Tuple{+rby, Tuple{rmx, rmy}}}}}}}}}}}}}, hrest_t}} +hb0:
      +sp = List.length(&2, Fr.Saved, cs)
      +fp = Fr.Fp(sp, top, bank)
      +rs = Cd.Steps.put(rest, h, k_tgt, r)
      +cur = Cd.Test(op, x, y, k_tgt, rs)
      +ecnt : {Cd.Out.count(cur) == U32.inc(Cd.Out.count(rs)) : U32} = out.count.ins(rs, Cd.Instr{op, x, y, 0, Cd.Far(k_tgt, rs)})
      +hb_to : Bl.Block(Out.xs(Cd.Test(TestOp.op(to), x, y, k_tgt, rs)), n, m, pc, kc) =
        (%eo : Bl.Block(Out.xs(Cd.Test(_, x, y, k_tgt, rs)), n, m, pc, kc); hb0)
      +r1 = test.step(to, x, y, k_tgt, rs, True{}, n, top, two, s, vs, cs, bank, xl, xh, yl, yh, c, m, pc, kc, acc, gs, xs, qs, most, hgs, hvs, htop, hsp, hev1t, nax, nay, hc, rbx, rby, rmx, rmy, hi, hb_to, at)
      +etgt : {JumpTarget(U32.add(pc, 4), Cd.Out.count(rs), Bool.pick(U32, res, h, k_tgt)) == JumpTarget(pc, Cd.Out.count(cur), Bool.pick(U32, res, h, k_tgt)) : U32} =
        (%Equal.sym(U32, Cd.Out.count(cur), U32.inc(Cd.Out.count(rs)), ecnt) : {JumpTarget(U32.add(pc, 4), Cd.Out.count(rs), Bool.pick(U32, res, h, k_tgt)) == JumpTarget(pc, _, Bool.pick(U32, res, h, k_tgt)) : U32};
         jump.step(pc, Cd.Out.count(rs), Bool.pick(U32, res, h, k_tgt)))
      jump.seq(n, top, two, s, vs, cs, bank, U32.add(pc, 4), JumpTarget(pc, Cd.Out.count(cur), Bool.pick(U32, res, h, k_tgt)), 2n, Nat.double(List.length(&2, Cd.Step, rest)), c, m, acc, gs, xs, qs, most, r1,
        +k1 => +m1 => s3_1 => s1_1 => sr_1 => kb_1 => hi1 => at1 =>
          +hb_cur1 = Bl.block.same3(Out.xs(cur), n, m, m1, pc, kc, s3_1, hb0)
          +hb_c1 : Bl.Block(Con{Cd.Instr{op, x, y, 0, Cd.Far(k_tgt, rs)}, Out.xs(rs)}, n, m1, pc, kc) =
            (%out.xs.ins(rs, Cd.Instr{op, x, y, 0, Cd.Far(k_tgt, rs)}) : Bl.Block(_, n, m1, pc, kc); hb_cur1)
          +hb_rs1 = block.ins.tail(op, x, y, 0, Cd.Far(k_tgt, rs), rs, n, m1, pc, kc, hb_c1)
          +kc1 = U32.add(kc, Bl.Mode.consts(Cd.Ref.mode(x, U32.sub(kc, pc)), Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(x, U32.sub(kc, pc)))))))
          +hrest1 = steps.eval.keep(rest, n, m, m1, fp, top, res, s1_1, sr_1, kb_1, hrest_t)
          %etgt : JumpRes(n, top, two, s, vs, cs, bank, _, Nat.double(List.length(&2, Cd.Step, rest)), Md.Steps(k1, c, most), m1, acc, gs, xs, qs, most)
          steps.put(rest, h, k_tgt, r, res, n, top, two, s, vs, cs, bank, Md.Steps(k1, c, most), m1, U32.add(pc, 4), kc1, acc, gs, xs, qs, most, hgs, hvs, htop, hsp, eh, hrest1, hi1, hb_rs1, at1))
    case Con{Cd.Step.need{+op, +x, +y}, +rest} Tuple{False{}, Tuple{Tuple{+to, Tuple{+xl, Tuple{+xh, Tuple{+yl, Tuple{+yh, Tuple{+eo, Tuple{+hev1f, Tuple{+nax, Tuple{+nay, Tuple{+hc, Tuple{+rbx, Tuple{+rby, Tuple{rmx, rmy}}}}}}}}}}}}}, +ef}} hb0:
      +rs = Cd.Steps.put(rest, h, k_tgt, r)
      +cur = Cd.Test(op, x, y, k_tgt, rs)
      +hb_to : Bl.Block(Out.xs(Cd.Test(TestOp.op(to), x, y, k_tgt, rs)), n, m, pc, kc) =
        (%eo : Bl.Block(Out.xs(Cd.Test(_, x, y, k_tgt, rs)), n, m, pc, kc); hb0)
      +r1 = test.step(to, x, y, k_tgt, rs, False{}, n, top, two, s, vs, cs, bank, xl, xh, yl, yh, c, m, pc, kc, acc, gs, xs, qs, most, hgs, hvs, htop, hsp, hev1f, nax, nay, hc, rbx, rby, rmx, rmy, hi, hb_to, at)
      +r1_op : JumpRes(n, top, two, s, vs, cs, bank, JumpTarget(pc, Cd.Out.count(cur), k_tgt), 2n, c, m, acc, gs, xs, qs, most) =
        (%Equal.sym(Ma.Op, op, TestOp.op(to), eo) : JumpRes(n, top, two, s, vs, cs, bank, JumpTarget(pc, Cd.Out.count(Cd.Test(_, x, y, k_tgt, rs)), k_tgt), 2n, c, m, acc, gs, xs, qs, most); r1)
      %Equal.sym(Bool, res, False{}, ef) : JumpRes(n, top, two, s, vs, cs, bank, JumpTarget(pc, Cd.Out.count(cur), Bool.pick(U32, _, h, k_tgt)), 2n+Nat.double(List.length(&2, Cd.Step, rest)), c, m, acc, gs, xs, qs, most)
      jump.weaken(n, top, two, s, vs, cs, bank, JumpTarget(pc, Cd.Out.count(cur), k_tgt), 2n, 2n+Nat.double(List.length(&2, Cd.Step, rest)), c, m, acc, gs, xs, qs, most,
        Li.le([Nat.double(List.length(&2, Cd.Step, rest))], [], Li.E.k{2n}, Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Unit{}, {==}), r1_op)
    case Con{Cd.Step.hit{+op, +x, +y}, +rest} Tuple{True{}, Tuple{Tuple{+bt, Tuple{+xl, Tuple{+xh, Tuple{+yl, Tuple{+yh, Tuple{+eo, Tuple{+hev1t, Tuple{+nax, Tuple{+nay, Tuple{+hc, Tuple{+rbx, Tuple{+rby, Tuple{rmx, rmy}}}}}}}}}}}}}, +et}} hb0:
      +rs = Cd.Steps.put(rest, h, k_tgt, r)
      +cur = Cd.Test(Ma.Op.no{op}, x, y, h, rs)
      +to : TestOp = TestOp{bt, True{}}
      +eo_no : {Ma.Op.no{op} == TestOp.op(to) : Ma.Op} = Equal.cong(Ma.Op, Ma.Op, z => Ma.Op.no{z}, op, BaseTest.op(bt), eo)
      +hb_to : Bl.Block(Out.xs(Cd.Test(TestOp.op(to), x, y, h, rs)), n, m, pc, kc) =
        (%eo_no : Bl.Block(Out.xs(Cd.Test(_, x, y, h, rs)), n, m, pc, kc); hb0)
      +hev_no : {TestOp.eval(to, xl, xh, yl, yh) == False{} : Bool} =
        Equal.cong(Bool, Bool, z => Bool.not(z), BaseTest.eval(bt, xl, xh, yl, yh), True{}, hev1t)
      +r1 = test.step(to, x, y, h, rs, False{}, n, top, two, s, vs, cs, bank, xl, xh, yl, yh, c, m, pc, kc, acc, gs, xs, qs, most, hgs, hvs, htop, hsp, hev_no, nax, nay, hc, rbx, rby, rmx, rmy, hi, hb_to, at)
      +r1_op : JumpRes(n, top, two, s, vs, cs, bank, JumpTarget(pc, Cd.Out.count(cur), h), 2n, c, m, acc, gs, xs, qs, most) =
        (%Equal.sym(Ma.Op, Ma.Op.no{op}, TestOp.op(to), eo_no) : JumpRes(n, top, two, s, vs, cs, bank, JumpTarget(pc, Cd.Out.count(Cd.Test(_, x, y, h, rs)), h), 2n, c, m, acc, gs, xs, qs, most); r1)
      %Equal.sym(Bool, res, True{}, et) : JumpRes(n, top, two, s, vs, cs, bank, JumpTarget(pc, Cd.Out.count(cur), Bool.pick(U32, _, h, k_tgt)), 2n+Nat.double(List.length(&2, Cd.Step, rest)), c, m, acc, gs, xs, qs, most)
      jump.weaken(n, top, two, s, vs, cs, bank, JumpTarget(pc, Cd.Out.count(cur), h), 2n, 2n+Nat.double(List.length(&2, Cd.Step, rest)), c, m, acc, gs, xs, qs, most,
        Li.le([Nat.double(List.length(&2, Cd.Step, rest))], [], Li.E.k{2n}, Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Unit{}, {==}), r1_op)
    case Con{Cd.Step.hit{+op, +x, +y}, +rest} Tuple{False{}, Tuple{Tuple{+bt, Tuple{+xl, Tuple{+xh, Tuple{+yl, Tuple{+yh, Tuple{+eo, Tuple{+hev1f, Tuple{+nax, Tuple{+nay, Tuple{+hc, Tuple{+rbx, Tuple{+rby, Tuple{rmx, rmy}}}}}}}}}}}}}, hrest_f}} +hb0:
      +sp = List.length(&2, Fr.Saved, cs)
      +fp = Fr.Fp(sp, top, bank)
      +rs = Cd.Steps.put(rest, h, k_tgt, r)
      +cur = Cd.Test(Ma.Op.no{op}, x, y, h, rs)
      +to : TestOp = TestOp{bt, True{}}
      +eo_no : {Ma.Op.no{op} == TestOp.op(to) : Ma.Op} = Equal.cong(Ma.Op, Ma.Op, z => Ma.Op.no{z}, op, BaseTest.op(bt), eo)
      +hb_to : Bl.Block(Out.xs(Cd.Test(TestOp.op(to), x, y, h, rs)), n, m, pc, kc) =
        (%eo_no : Bl.Block(Out.xs(Cd.Test(_, x, y, h, rs)), n, m, pc, kc); hb0)
      +ecnt : {Cd.Out.count(cur) == U32.inc(Cd.Out.count(rs)) : U32} = out.count.ins(rs, Cd.Instr{Ma.Op.no{op}, x, y, 0, Cd.Far(h, rs)})
      +hev_no : {TestOp.eval(to, xl, xh, yl, yh) == True{} : Bool} =
        Equal.cong(Bool, Bool, z => Bool.not(z), BaseTest.eval(bt, xl, xh, yl, yh), False{}, hev1f)
      +r1 = test.step(to, x, y, h, rs, True{}, n, top, two, s, vs, cs, bank, xl, xh, yl, yh, c, m, pc, kc, acc, gs, xs, qs, most, hgs, hvs, htop, hsp, hev_no, nax, nay, hc, rbx, rby, rmx, rmy, hi, hb_to, at)
      +etgt : {JumpTarget(U32.add(pc, 4), Cd.Out.count(rs), Bool.pick(U32, res, h, k_tgt)) == JumpTarget(pc, Cd.Out.count(cur), Bool.pick(U32, res, h, k_tgt)) : U32} =
        (%Equal.sym(U32, Cd.Out.count(cur), U32.inc(Cd.Out.count(rs)), ecnt) : {JumpTarget(U32.add(pc, 4), Cd.Out.count(rs), Bool.pick(U32, res, h, k_tgt)) == JumpTarget(pc, _, Bool.pick(U32, res, h, k_tgt)) : U32};
         jump.step(pc, Cd.Out.count(rs), Bool.pick(U32, res, h, k_tgt)))
      jump.seq(n, top, two, s, vs, cs, bank, U32.add(pc, 4), JumpTarget(pc, Cd.Out.count(cur), Bool.pick(U32, res, h, k_tgt)), 2n, Nat.double(List.length(&2, Cd.Step, rest)), c, m, acc, gs, xs, qs, most, r1,
        +k1 => +m1 => s3_1 => s1_1 => sr_1 => kb_1 => hi1 => at1 =>
          +hb_cur1 = Bl.block.same3(Out.xs(cur), n, m, m1, pc, kc, s3_1, hb0)
          +hb_c1 : Bl.Block(Con{Cd.Instr{Ma.Op.no{op}, x, y, 0, Cd.Far(h, rs)}, Out.xs(rs)}, n, m1, pc, kc) =
            (%out.xs.ins(rs, Cd.Instr{Ma.Op.no{op}, x, y, 0, Cd.Far(h, rs)}) : Bl.Block(_, n, m1, pc, kc); hb_cur1)
          +hb_rs1 = block.ins.tail(Ma.Op.no{op}, x, y, 0, Cd.Far(h, rs), rs, n, m1, pc, kc, hb_c1)
          +kc1 = U32.add(kc, Bl.Mode.consts(Cd.Ref.mode(x, U32.sub(kc, pc)), Cd.Ref.mode(y, U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(x, U32.sub(kc, pc)))))))
          +hrest1 = steps.eval.keep(rest, n, m, m1, fp, top, res, s1_1, sr_1, kb_1, hrest_f)
          %etgt : JumpRes(n, top, two, s, vs, cs, bank, _, Nat.double(List.length(&2, Cd.Step, rest)), Md.Steps(k1, c, most), m1, acc, gs, xs, qs, most)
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
  +fp = Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)
  (k, (m2, (kc2, (hk, (s3, (s1, (sr, (keep.other.mono(t1, t2, d, m, m2, fp, hle, ko), rest))))))))

def put_exact.seq.put.of(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +w: Nt.Wd, +d: Nat, +t: Nat, +r1: Cd.Out, +r2: Cd.Out, +o: Cd.Out, +b1: Nat, +b2: Nat,
  +c: Md.Cfg, +k1: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +pc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk1: L.Le(k1, b1), +s3_1: Bl.Same3(m, m1), +s1_1: SameMem(List.length(&2, Fr.Saved, cs), top, bank, m, m1), +sr_1: SameRegs(m, m1),
  +ko_1: KeepOther(t, d, m, m1, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  p2: PutRes(n, top, two, s, vs, cs, bank, w, d, t, r2, r1, b2, Md.Steps(k1, c, most), m1, JumpTarget(pc, Cd.Out.count(o), Cd.Out.count(r1)), acc, gs, xs, qs, most)) ->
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
    (Li.le([k1, b1, k2, b2], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.v{2n}, Li.E.v{3n}}], Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.a{Li.E.v{1n}, Li.E.v{3n}}, (hk1, (hk2, Unit{})), {==}),
     (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), s3_2, s3_1),
      (same_mem.trans(sp, top, bank, m, m1, m2, s1_1, s1_2),
       (same_regs.trans(m, m1, m2, sr_1, sr_2),
        (keep.other.trans(t, d, m, m1, m2, fp, ko_1, ko_2),
         (hi2, (hhas2,
           ((%et : Bl.Block(Out.xs(r2), n, m2, _, kc2); hbr2),
            (%Equal.sym(Md.Cfg, Md.Steps(Nat.add(k1, k2), c, most), Md.Steps(k2, Md.Steps(k1, c, most), most), steps.add(k1, k2, c, most)) :
              Aw.At(_, m2, JumpTarget(pc, Cd.Out.count(o), Cd.Out.count(r2)), U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs);
             %et : Aw.At(Md.Steps(k2, Md.Steps(k1, c, most), most), m2, _, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs);
             at2))))))))))))

def put_exact.seq.put(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +ml: U32, +mh: U32, +w: Nt.Wd, +d: Nat, +t: Nat, +r1: Cd.Out, +r2: Cd.Out, +o: Cd.Out, +b1: Nat, +b2: Nat,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  p1: PutExact(n, top, two, s, vs, cs, bank, ml, mh, d, t, r1, o, b1, c, m, pc, acc, gs, xs, qs, most),
  f2: @+k1: Nat -> @+m1: Mm.Buffers -> @+kc1: U32 ->
    Bl.Same3(m, m1) -> Same1(m, m1) -> SameRegs(m, m1) -> KeepOther(t, d, m, m1, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)) ->
    Sp.Inv(n, top, two, s, vs, cs, bank, m1) ->
    W.Holds(m1, 0, St.At(Nat.add(d, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))), ml, mh) ->
    Bl.Block(Out.xs(r1), n, m1, JumpTarget(pc, Cd.Out.count(o), Cd.Out.count(r1)), kc1) ->
    Aw.At(Md.Steps(k1, c, most), m1, JumpTarget(pc, Cd.Out.count(o), Cd.Out.count(r1)), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs) ->
    PutRes(n, top, two, s, vs, cs, bank, w, d, t, r2, r1, b2, Md.Steps(k1, c, most), m1, JumpTarget(pc, Cd.Out.count(o), Cd.Out.count(r1)), acc, gs, xs, qs, most)) ->
  PutRes(n, top, two, s, vs, cs, bank, w, d, t, r2, o, Nat.add(b1, b2), c, m, pc, acc, gs, xs, qs, most):
  (+k1, q1) = p1
  (+m1, q2) = q1
  (+kc1, q3) = q2
  (+hk1, q4) = q3
  (+s3_1, q5) = q4
  (+s1_1, q6) = q5
  (+sr_1, q7) = q6
  (+ko_1, q8) = q7
  (hi1, q9) = q8
  (hh1, q10) = q9
  (hbr1, at1) = q10
  put_exact.seq.put.of(n, top, two, s, vs, cs, bank, w, d, t, r1, r2, o, b1, b2, c, k1, m, m1, pc, acc, gs, xs, qs, most,
    hk1, s3_1, s1_1, sr_1, ko_1, f2(k1)(m1)(kc1)(s3_1)(same_mem.s1(List.length(&2, Fr.Saved, cs), top, bank, m, m1, s1_1))(sr_1)(ko_1)(hi1)(hh1)(hbr1)(at1))

def put.seq.temp(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +uw: Nt.Wd, +w: Nt.Wd, +u: Nat, +d: Nat, +t: Nat, +p: Cd.Out, +r: Cd.Out, +o: Cd.Out, +b1: Nat, +b2: Nat,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hle: Li.Le(t, u),
  p1: PutRes(n, top, two, s, vs, cs, bank, uw, u, u, p, o, b1, c, m, pc, acc, gs, xs, qs, most),
  f2: @+k1: Nat -> @+m1: Mm.Buffers -> @+kc1: U32 ->
    Bl.Same3(m, m1) -> Same1(m, m1) -> SameRegs(m, m1) -> KeepBelow(u, m, m1, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)) ->
    Sp.Inv(n, top, two, s, vs, cs, bank, m1) ->
    St.Has(n, uw, m1, 0, Nat.add(u, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))) ->
    Bl.Block(Out.xs(p), n, m1, JumpTarget(pc, Cd.Out.count(o), Cd.Out.count(p)), kc1) ->
    Aw.At(Md.Steps(k1, c, most), m1, JumpTarget(pc, Cd.Out.count(o), Cd.Out.count(p)), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs) ->
    PutRes(n, top, two, s, vs, cs, bank, w, d, t, r, p, b2, Md.Steps(k1, c, most), m1, JumpTarget(pc, Cd.Out.count(o), Cd.Out.count(p)), acc, gs, xs, qs, most)) ->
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
  (hbp1, at1) = q10
  +fp = Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)
  +kb_u = keep.other.to.below(u, u, m, m1, fp, K.le.refl(u), ko_1)
  +ko_td = keep.below.to.other(t, d, m, m1, fp, keep.below.mono(t, u, m, m1, fp, hle, kb_u))
  put_exact.seq.put.of(n, top, two, s, vs, cs, bank, w, d, t, p, r, o, b1, b2, c, k1, m, m1, pc, acc, gs, xs, qs, most,
    hk1, s3_1, s1_1, sr_1, ko_td, f2(k1)(m1)(kc1)(s3_1)(same_mem.s1(List.length(&2, Fr.Saved, cs), top, bank, m, m1, s1_1))(sr_1)(kb_u)(hi1)(hhas1)(hbp1)(at1))

def jump.then.put(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +w: Nt.Wd, +d: Nat, +t: Nat, +o1: Cd.Out, +r: Cd.Out, +o: Cd.Out, +b1: Nat, +b2: Nat,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +ht: Li.Le(t, top),
  jr: JumpRes(n, top, two, s, vs, cs, bank, JumpTarget(pc, Cd.Out.count(o), Cd.Out.count(o1)), b1, c, m, acc, gs, xs, qs, most),
  f2: @+k1: Nat -> @+m1: Mm.Buffers ->
    Bl.Same3(m, m1) -> Same1(m, m1) -> SameRegs(m, m1) -> KeepBelow(top, m, m1, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)) ->
    Sp.Inv(n, top, two, s, vs, cs, bank, m1) ->
    Aw.At(Md.Steps(k1, c, most), m1, JumpTarget(pc, Cd.Out.count(o), Cd.Out.count(o1)), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs) ->
    PutRes(n, top, two, s, vs, cs, bank, w, d, t, r, o1, b2, Md.Steps(k1, c, most), m1, JumpTarget(pc, Cd.Out.count(o), Cd.Out.count(o1)), acc, gs, xs, qs, most)) ->
  PutRes(n, top, two, s, vs, cs, bank, w, d, t, r, o, Nat.add(b1, b2), c, m, pc, acc, gs, xs, qs, most):
  (+k1, j1) = jr
  (+m1, j2) = j1
  (+hk1, j3) = j2
  (+s3_1, j4) = j3
  (+s1_1, j5) = j4
  (+sr_1, j6) = j5
  (+kb_1, j7) = j6
  (hi1, at1) = j7
  +fp = Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)
  +ko_td = keep.below.to.other(t, d, m, m1, fp, keep.below.mono(t, top, m, m1, fp, ht, kb_1))
  put_exact.seq.put.of(n, top, two, s, vs, cs, bank, w, d, t, o1, r, o, b1, b2, c, k1, m, m1, pc, acc, gs, xs, qs, most,
    hk1, s3_1, s1_1, sr_1, ko_td, f2(k1)(m1)(s3_1)(same_mem.s1(List.length(&2, Fr.Saved, cs), top, bank, m, m1, s1_1))(sr_1)(kb_1)(hi1)(at1))

def put.then.jump.pack(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +w: Nt.Wd, +d: Nat, +t: Nat, +r: Cd.Out, +o: Cd.Out, +b1: Nat, +b2: Nat,
  +c: Md.Cfg, +k1: Nat, +k2: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +m2: Mm.Buffers, +pc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk1: L.Le(k1, b1), +hk2: L.Le(k2, b2),
  +s3: Bl.Same3(m, m2), +s1: SameMem(List.length(&2, Fr.Saved, cs), top, bank, m, m2), +sr: SameRegs(m, m2),
  +ko: KeepOther(t, d, m, m2, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  hi2: Sp.Inv(n, top, two, s, vs, cs, bank, m2),
  hhas2: St.Has(n, w, m2, 0, Nat.add(d, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))),
  at2: Aw.At(Md.Steps(k2, Md.Steps(k1, c, most), most), m2, JumpTarget(pc, Cd.Out.count(o), Cd.Out.count(r)), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs),
  peeled: Sigma<&2, &2, U32, kc2 => Bl.Block(Out.xs(r), n, m2, JumpTarget(pc, Cd.Out.count(o), Cd.Out.count(r)), kc2)>) ->
  PutRes(n, top, two, s, vs, cs, bank, w, d, t, r, o, Nat.add(b1, b2), c, m, pc, acc, gs, xs, qs, most):
  (+kc2, hbr) = peeled
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  (Nat.add(k1, k2), (m2, (kc2,
    (Li.le([k1, b1, k2, b2], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.v{2n}, Li.E.v{3n}}], Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.a{Li.E.v{1n}, Li.E.v{3n}}, (hk1, (hk2, Unit{})), {==}),
     (s3, (s1, (sr, (ko, (hi2, (hhas2, (hbr,
       (%Equal.sym(Md.Cfg, Md.Steps(Nat.add(k1, k2), c, most), Md.Steps(k2, Md.Steps(k1, c, most), most), steps.add(k1, k2, c, most)) :
         Aw.At(_, m2, JumpTarget(pc, Cd.Out.count(o), Cd.Out.count(r)), U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs); at2))))))))))))

def put.then.jump.of(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +w: Nt.Wd, +d: Nat, +t: Nat, +r: Cd.Out, +o: Cd.Out, +b1: Nat, +b2: Nat,
  +c: Md.Cfg, +k1: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hd: Li.Le(1n+d, top), +ht: Li.Le(t, top),
  +hk1: L.Le(k1, b1), +s3_1: Bl.Same3(m, m1), +s1_1: SameMem(List.length(&2, Fr.Saved, cs), top, bank, m, m1), +sr_1: SameRegs(m, m1),
  +ko_1: KeepOther(t, d, m, m1, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  hhas1: St.Has(n, w, m1, 0, Nat.add(d, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank))),
  hb: Bl.Block(Out.xs(o), n, m, pc, kc),
  po: Peel(o, r),
  jr: JumpRes(n, top, two, s, vs, cs, bank, JumpTarget(pc, Cd.Out.count(o), Cd.Out.count(r)), b2, Md.Steps(k1, c, most), m1, acc, gs, xs, qs, most)) ->
  PutRes(n, top, two, s, vs, cs, bank, w, d, t, r, o, Nat.add(b1, b2), c, m, pc, acc, gs, xs, qs, most):
  (+k2, j1) = jr
  (+m2, j2) = j1
  (+hk2, j3) = j2
  (s3_2, j4) = j3
  (s1_2, j5) = j4
  (sr_2, j6) = j5
  (+kb_2, j7) = j6
  (hi2, at2) = j7
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +s3 = Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, 3), Mm.Buffers.at(m1, 3), Mm.Buffers.at(m, 3), s3_2, s3_1)
  +s1 = same_mem.trans(sp, top, bank, m, m1, m2, s1_1, s1_2)
  +sr = same_regs.trans(m, m1, m2, sr_1, sr_2)
  +ko = keep.other.trans(t, d, m, m1, m2, fp, ko_1, keep.below.to.other(t, d, m1, m2, fp, keep.below.mono(t, top, m1, m2, fp, ht, kb_2)))
  +hhas2 = has.same_slot(n, w, m1, m2, 0, Nat.add(d, fp), keep.below.at(top, d, m1, m2, fp, hd, kb_2), hhas1)
  put.then.jump.pack(n, top, two, s, vs, cs, bank, w, d, t, r, o, b1, b2, c, k1, k2, m, m1, m2, pc, acc, gs, xs, qs, most,
    hk1, hk2, s3, s1, sr, ko, hi2, hhas2, at2, po(n)(m2)(pc)(kc)(Bl.block.same3(Out.xs(o), n, m, m2, pc, kc, s3, hb)))

def put.then.jump(+n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +w: Nt.Wd, +d: Nat, +t: Nat, +g: Cd.Out, +r: Cd.Out, +o: Cd.Out, +b1: Nat, +b2: Nat,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hd: Li.Le(1n+d, top), +ht: Li.Le(t, top),
  hb: Bl.Block(Out.xs(o), n, m, pc, kc),
  po: Peel(o, r),
  p1: PutRes(n, top, two, s, vs, cs, bank, w, d, t, g, o, b1, c, m, pc, acc, gs, xs, qs, most),
  f2: @+k1: Nat -> @+m1: Mm.Buffers -> @+kc1: U32 ->
    Sp.Inv(n, top, two, s, vs, cs, bank, m1) ->
    Bl.Block(Out.xs(g), n, m1, JumpTarget(pc, Cd.Out.count(o), Cd.Out.count(g)), kc1) ->
    Aw.At(Md.Steps(k1, c, most), m1, JumpTarget(pc, Cd.Out.count(o), Cd.Out.count(g)), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs) ->
    JumpRes(n, top, two, s, vs, cs, bank, JumpTarget(pc, Cd.Out.count(o), Cd.Out.count(r)), b2, Md.Steps(k1, c, most), m1, acc, gs, xs, qs, most)) ->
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
  put.then.jump.of(n, top, two, s, vs, cs, bank, w, d, t, r, o, b1, b2, c, k1, m, m1, pc, kc, acc, gs, xs, qs, most,
    hd, ht, hk1, s3_1, s1_1, sr_1, ko_1, hhas1, hb, po, f2(k1)(m1)(kc1)(hi1)(hbg1)(at1))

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
  hl: {Cd.Ref.leaves(y) == True{} : Bool}, rm: RefMatch(x, n, m, fp, lo, hi)) -> Compat(x, y):
  match x y hl rm:
    case Cd.Ref.cell{+j1, +i1} Cd.Ref.cell{+j2, +i2} hf _:
      K.ff(Compat(Cd.Ref.cell{j1, i1}, Cd.Ref.cell{j2, i2}), hf)
    case Cd.Ref.cell{_, _} Cd.Ref.local{_} _ Tuple{_, Tuple{hlt, _}}:
      hlt
    case Cd.Ref.cell{_, _} Cd.Ref.const{_, _} _ Tuple{_, Tuple{hlt, _}}:
      hlt
    case Cd.Ref.cell{_, _} Cd.Ref.reg{_} _ Tuple{_, Tuple{hlt, _}}:
      hlt
    case Cd.Ref.cell{_, _} Cd.Ref.any{} _ Tuple{_, Tuple{hlt, _}}:
      hlt
    case Cd.Ref.local{_} Cd.Ref.cell{_, +i} hf _:
      K.ff({Nat.is_lt(i, 1000n) == True{} : Bool}, hf)
    case Cd.Ref.const{_, _} Cd.Ref.cell{_, +i} hf _:
      K.ff({Nat.is_lt(i, 1000n) == True{} : Bool}, hf)
    case Cd.Ref.reg{_} Cd.Ref.cell{_, +i} hf _:
      K.ff({Nat.is_lt(i, 1000n) == True{} : Bool}, hf)
    case Cd.Ref.any{} Cd.Ref.cell{_, +i} hf _:
      K.ff({Nat.is_lt(i, 1000n) == True{} : Bool}, hf)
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
  hl: {Cd.Ref.leaves(x) == True{} : Bool}, rm: RefMatch(y, n, m, fp, lo, hi)) -> Compat(x, y):
  match x y hl rm:
    case Cd.Ref.cell{+j, +i} _ hf _:
      K.ff(Compat(Cd.Ref.cell{j, i}, y), hf)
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

def ref.no_local.bound(r: Cd.Ref, +b: Nat, nl: RefNoLocal(r)) -> RefBound(r, b):
  match r nl:
    case Cd.Ref.const{_, _} _: Unit{}
    case Cd.Ref.reg{_} _: Unit{}
    case Cd.Ref.any{} _: Unit{}
    case Cd.Ref.local{+i} e: Empty.absurd(Li.Le(1n+i, b), e)
    case Cd.Ref.cell{+j, _} e: Empty.absurd(Li.Le(1n+j, b), e)

def ref.no_local.compat_local(+d: Nat, r: Cd.Ref, nl: RefNoLocal(r)) -> Compat(Cd.Ref.local{d}, r):
  match r nl:
    case Cd.Ref.const{_, _} _: Unit{}
    case Cd.Ref.reg{_} _: Unit{}
    case Cd.Ref.any{} _: Unit{}
    case Cd.Ref.local{_} e: Empty.absurd(Unit, e)
    case Cd.Ref.cell{_, +i} e: Empty.absurd({Nat.is_lt(i, 1000n) == True{} : Bool}, e)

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

# CPS readiness witness for a single Give(op, x, y, ...) producing a Native word w
def GiveReady(+op: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +n: Re.Nums, +m: Mm.Buffers, +fp: Nat, +top: Nat, +w: Nt.Wd) -> Type:
  @-R: Type ->
  (@+rl: U32 -> @+rh: U32 -> Re.Is(n, w, rl, rh) -> GiveReadyExact(op, x, y, n, m, fp, top, rl, rh) -> R) -> R

# Readiness witness for Cd.Calc (both 1-op Calc and 2-op Calc.two)
def CalcReady(c: Cd.Calc, +n: Re.Nums, +m: Mm.Buffers, +fp: Nat, +top: Nat, +w: Nt.Wd) -> Type:
  match c:
    case Cd.Calc{o, x, y}:
      GiveReady(o, x, y, n, m, fp, top, w)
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

def calc.budget.le4(c: Cd.Calc) -> Li.Le(Calc.budget(c), 4n):
  match c:
    case Cd.Calc{_, _, _}:
      {==}
    case Cd.Calc.two{_, _, _, _, _}:
      {==}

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
        +rl => +rh => rw => gr =>
          gr(PutRes(n, top, two, s, vs, cs, bank, w, d, top, r, Cd.Give(o, x, y, d, r), 2n, cfg, m, pc, acc, gs, xs, qs, most))(
            +xl => +xh => +yl => +yh => hc => rbx => rby => rmx => rmy => ft =>
              give.step(o, x, y, d, r, n, top, two, s, vs, cs, bank, w, xl, xh, yl, yh, rl, rh, cfg, m, pc, kc, acc, gs, xs, qs, most,
                hgs, hvs_d, hd, hsp, hc, rbx, rby, rmx, rmy, rw, ft, hi, hb0, at)))
    case Cd.Calc.two{+o, +x, +y, +p, +z} cr0 hb0:
      +r1 = Cd.Give(p, Cd.Ref.local{d}, z, d, r)
      +o0 = Cd.Give(o, x, y, d, r1)
      +fp = Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)
      cr0(PutRes(n, top, two, s, vs, cs, bank, w, d, top, r, o0, 4n, cfg, m, pc, acc, gs, xs, qs, most))(
        +ml => +mh => +zl => +zh => +rl => +rh => gr1 => +nlz => +rmz => rw => ft2 =>
          gr1(PutRes(n, top, two, s, vs, cs, bank, w, d, top, r, o0, 4n, cfg, m, pc, acc, gs, xs, qs, most))(
            +xl => +xh => +yl => +yh => hc1 => rbx1 => rby1 => rmx1 => rmy1 => ft1 =>
              put_exact.seq.put(n, top, two, s, vs, cs, bank, ml, mh, w, d, top, r1, r, o0, 2n, 2n, cfg, m, pc, acc, gs, xs, qs, most,
                give.step.exact(o, x, y, d, r1, n, top, two, s, vs, cs, bank, xl, xh, yl, yh, ml, mh, cfg, m, pc, kc, acc, gs, xs, qs, most,
                  hgs, hvs_d, hd, hsp, hc1, rbx1, rby1, rmx1, rmy1, ft1, hi, hb0, at),
                +k1 => +m1 => +kc1 => s3_1 => +s1_1 => sr_1 => _ => hi1 => hh1 => hbr1 => at1 =>
                  give.step(p, Cd.Ref.local{d}, z, d, r, n, top, two, s, vs, cs, bank, w, ml, mh, zl, zh, rl, rh, Md.Steps(k1, cfg, most), m1, JumpTarget(pc, Cd.Out.count(o0), Cd.Out.count(r1)), kc1, acc, gs, xs, qs, most,
                    hgs, hvs_d, hd, hsp, ref.no_local.compat_local(d, z, nlz), hd, ref.no_local.bound(z, top, nlz),
                    hh1, ref.match.no_local(z, n, m, m1, fp, zl, zh, sr_1, nlz, rmz), rw,
                    +ws => +m2 => +x1 => +x2 => +y1 => +y2 => lw => +vx => vy =>
                      ft2(m1)(ws)(m2)(x1)(x2)(y1)(y2)(s1_1)(lw)(K.p2.fst({x1 == ml : U32}, {x2 == mh : U32}, vx))(K.p2.snd({x1 == ml : U32}, {x2 == mh : U32}, vx))(vy),
                    hi1, hbr1, at1))))

# Load.put (Goal #3a)
# -------------------

def load.turn(+x: Cd.Ref, +i: Nat, +xl: U32, +xh: U32, +wl: U32, +wh: U32, +m: Mm.Buffers,
  +nax: NotAny(x),
  +htwo: O.Two(m, 1, U32.add(O.Right(xl, 2n), O.Left(U32.from_nat(i), 1n)), wl, wh),
  +ws: List<&2, Lo.Low>, +m2: Mm.Buffers, +x1: U32, +x2: U32, +y1: U32, +y2: U32,
  +lw: Lo.Lows(ws, m, m2), vx: IsVal(x, xl, xh, x1, x2), vy: IsVal(Cd.Num(i), U32.from_nat(i), 0, y1, y2)) ->
  GiveTurn(Ma.Op.load{}, x1, x2, y1, y2, wl, wh, m2):
  +eqx = isval.eq(x, xl, xh, x1, x2, nax, vx)
  +ex1 = K.p2.fst({x1 == xl : U32}, {x2 == xh : U32}, eqx)
  +ey1 = K.p2.fst({y1 == U32.from_nat(i) : U32}, {y2 == 0 : U32}, vy)
  +s1 = same1.low(ws, m, m2, lw)
  +addr = U32.add(O.Right(xl, 2n), O.Left(U32.from_nat(i), 1n))
  +hl0 = K.p2.fst(F.At(m, 1, addr, wl), F.At(m, 1, U32.add(addr, 1), wh), htwo)
  +hh0 = K.p2.snd(F.At(m, 1, addr, wl), F.At(m, 1, U32.add(addr, 1), wh), htwo)
  +g2 : F.At(m2, 1, U32.add(O.Right(x1, 2n), O.Left(y1, 1n)), wl) =
    (%Equal.sym(U32, x1, xl, ex1) : F.At(m2, 1, U32.add(O.Right(_, 2n), O.Left(y1, 1n)), wl);
     %Equal.sym(U32, y1, U32.from_nat(i), ey1) : F.At(m2, 1, U32.add(O.Right(xl, 2n), O.Left(_, 1n)), wl);
     Equal.trans(Maybe<&2, U32>, Me.Read(m2, 1, addr), Me.Read(m, 1, addr), Some{wl}, same1.read(m, m2, addr, s1), hl0))
  +q2 : F.At(m2, 1, U32.add(U32.add(O.Right(x1, 2n), O.Left(y1, 1n)), 1), wh) =
    (%Equal.sym(U32, x1, xl, ex1) : F.At(m2, 1, U32.add(U32.add(O.Right(_, 2n), O.Left(y1, 1n)), 1), wh);
     %Equal.sym(U32, y1, U32.from_nat(i), ey1) : F.At(m2, 1, U32.add(U32.add(O.Right(xl, 2n), O.Left(_, 1n)), 1), wh);
     Equal.trans(Maybe<&2, U32>, Me.Read(m2, 1, U32.add(addr, 1)), Me.Read(m, 1, U32.add(addr, 1)), Some{wh}, same1.read(m, m2, U32.add(addr, 1), s1), hh0))
  give.turn.plain(Ma.Op.load{}, x1, x2, y1, y2, wl, wh, m2, ({==}, {==}), Rs.load(x1, x2, y1, y2, m2, wl, wh, g2, q2))

def load.put.of(+x: Cd.Ref, +i: Nat, +d: Nat, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +w: Nt.Wd, +xl: U32, +xh: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs_d: Li.Le(List.length(&2, Nt.Wd, vs), d),
  +hd: Li.Le(1n+d, top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +nax: NotAny(x), +rbx: RefBound(x, top),
  +rmx: RefMatch(x, n, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank), xl, xh),
  hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  hb: Bl.Block(Out.xs(Cd.Load.put(x, i, d, r)), n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs),
  dec: Sigma<&2, &2, U32, wl => Sigma<&2, &2, U32, wh =>
    K.P2(Re.Is(n, w, wl, wh), O.Two(m, 1, U32.add(O.Right(xl, 2n), O.Left(U32.from_nat(i), 1n)), wl, wh))>>) ->
  PutRes(n, top, two, s, vs, cs, bank, w, d, top, r, Cd.Load.put(x, i, d, r), 2n, c, m, pc, acc, gs, xs, qs, most):
  (+wl, d1) = dec
  (+wh, d2) = d1
  (rw, htwo) = d2
  +fp = Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)
  +rmy : RefMatch(Cd.Num(i), n, m, fp, U32.from_nat(i), 0) =
    (Equal.sym(U32, Re.Number(n, Cd.Word32.k{U32.from_nat(i)}), U32.from_nat(i), number.k(n, U32.from_nat(i))),
     Equal.sym(U32, Re.Number(n, Cd.Word32.k{0}), 0, number.k(n, 0)))
  give.step(Ma.Op.load{}, x, Cd.Num(i), d, r, n, top, two, s, vs, cs, bank, w, xl, xh, U32.from_nat(i), 0, wl, wh, c, m, pc, kc, acc, gs, xs, qs, most,
    hgs, hvs_d, hd, hsp, compat.const.r(x, Cd.Word32.k{U32.from_nat(i)}, Cd.Word32.k{0}, n, m, fp, xl, xh, rmx), rbx, Unit{}, rmx, rmy, rw,
    +ws => +m2 => +x1 => +x2 => +y1 => +y2 => lw => vx => vy => load.turn(x, i, xl, xh, wl, wh, m, nax, htwo, ws, m2, x1, x2, y1, y2, lw, vx, vy),
    hi, hb, at)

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
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +nax: NotAny(x), +rbx: RefBound(x, top),
  rmx: RefMatch(x, n, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank), xl, xh),
  rx: Re.Is(n, xw, xl, xh),
  hl: {Nt.Mem.load(ws, pg, xw, i) == Some{w} : Maybe<&2, Nt.Wd>},
  +hi: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, m),
  hb: Bl.Block(Out.xs(Cd.Load.put(x, i, d, r)), n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, mgs, mxs, mqs)) ->
  PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Load.put(x, i, d, r), 2n, c, m, pc, acc, mgs, mxs, mqs, most):
  (_, hi1) = hi
  (_, hi2) = hi1
  (his, _) = hi2
  load.put.of(x, i, d, r, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, xl, xh, c, m, pc, kc, acc, mgs, mxs, mqs, most,
    hgs, hvs_d, hd, hsp, nax, rbx, rmx, hi, hb, at, mem.load.decode(n, ws, gs, pg, cap, oks, m, xw, i, w, xl, xh, rx, hl, his))

# Bit/word algebra for Special.field, Field.put, and Exp.byte
# -----------------------------------------------------------

def bit.add.double(b: Bool, +h: Nat, +x: Nat) -> {Nat.add(Q.bit(b, h), Nat.double(x)) == Q.bit(b, Nat.add(h, x)) : Nat}:
  match b:
    case False{}:
      Equal.sym(Nat, Nat.double(Nat.add(h, x)), Nat.add(Nat.double(h), Nat.double(x)), Rf.double.add(h, x))
    case True{}:
      Equal.cong(Nat, Nat, y => 1n+y, Nat.add(Nat.double(h), Nat.double(x)), Nat.double(Nat.add(h, x)),
        Equal.sym(Nat, Nat.double(Nat.add(h, x)), Nat.add(Nat.double(h), Nat.double(x)), Rf.double.add(h, x)))

def fits.zero.eq(r: Nat, h: {N.fits(0n, r) == True{} : Bool}) -> {r == 0n : Nat}:
  match r h:
    case 0n _:
      {==}
    case 1n+p hf:
      K.ff({1n+p == 0n : Nat}, hf)

def fits.bit.half(b: Bool, +p: Nat, +h: Nat, hf: {N.fits(1n+p, Q.bit(b, h)) == True{} : Bool}) -> {N.fits(p, h) == True{} : Bool}:
  match b hf:
    case False{} hf0:
      +e1 : {N.to(1n+p, N.from(1n+p, Nat.double(h))) == Nat.double(h) : Nat} = N.fits.eq(1n+p, Nat.double(h), hf0)
      +e2 : {Nat.double(N.to(p, N.from(p, h))) == Nat.double(h) : Nat} =
        (%Q.from.double(h, p) : {N.to(1n+p, _) == Nat.double(h) : Nat}; e1)
      %Equal.sym(Nat, N.to(p, N.from(p, h)), h,
        Equal.trans(Nat, N.to(p, N.from(p, h)), Q.half(Nat.double(N.to(p, N.from(p, h)))), h,
          Equal.sym(Nat, Q.half(Nat.double(N.to(p, N.from(p, h)))), N.to(p, N.from(p, h)), Rf.half.double(N.to(p, N.from(p, h)))),
          Equal.trans(Nat, Q.half(Nat.double(N.to(p, N.from(p, h)))), Q.half(Nat.double(h)), h,
            Equal.cong(Nat, Nat, x => Q.half(x), Nat.double(N.to(p, N.from(p, h))), Nat.double(h), e2), Rf.half.double(h)))) : {Nat.is_eq(_, h) == True{} : Bool}
      K.eq.refl(h)
    case True{} hf0:
      +e1 : {N.to(1n+p, N.from(1n+p, 1n+Nat.double(h))) == 1n+Nat.double(h) : Nat} = N.fits.eq(1n+p, 1n+Nat.double(h), hf0)
      +e2 : {1n+Nat.double(N.to(p, N.from(p, h))) == 1n+Nat.double(h) : Nat} =
        (%Q.from.bit(True{}, h, p) : {N.to(1n+p, _) == 1n+Nat.double(h) : Nat}; e1)
      +e3 : {Nat.double(N.to(p, N.from(p, h))) == Nat.double(h) : Nat} = K.succ.inj(Nat.double(N.to(p, N.from(p, h))), Nat.double(h), e2)
      %Equal.sym(Nat, N.to(p, N.from(p, h)), h,
        Equal.trans(Nat, N.to(p, N.from(p, h)), Q.half(Nat.double(N.to(p, N.from(p, h)))), h,
          Equal.sym(Nat, Q.half(Nat.double(N.to(p, N.from(p, h)))), N.to(p, N.from(p, h)), Rf.half.double(N.to(p, N.from(p, h)))),
          Equal.trans(Nat, Q.half(Nat.double(N.to(p, N.from(p, h)))), Q.half(Nat.double(h)), h,
            Equal.cong(Nat, Nat, x => Q.half(x), Nat.double(N.to(p, N.from(p, h))), Nat.double(h), e3), Rf.half.double(h)))) : {Nat.is_eq(_, h) == True{} : Bool}
      K.eq.refl(h)

# Decomposition of N.from(k + m, r + 2^k * q) into cat(k, m, N.from(k, r), N.from(m, q)) when r fits in k bits
def from.cat(k: Nat, +m: Nat, +r: Nat, +q: Nat, hr: {N.fits(k, r) == True{} : Bool}) ->
  {N.from(Nat.add(k, m), Nat.add(r, Q.times2(k, q))) == Wd.cat(k, m, N.from(k, r), N.from(m, q)) : Word(Nat.add(k, m))}:
  match k hr:
    case 0n hr0:
      %Equal.sym(Nat, r, 0n, fits.zero.eq(r, hr0)) : {N.from(m, Nat.add(_, q)) == Wd.cat(0n, m, N.from(0n, _), N.from(m, q)) : Word(m)}
      {==}
    case 1n++p hr0:
      +b = Q.odd(r)
      +h = Q.half(r)
      +er : {Q.bit(b, h) == r : Nat} = Q.halves(r)
      +hr1 : {N.fits(1n+p, Q.bit(b, h)) == True{} : Bool} = (%Equal.sym(Nat, Q.bit(b, h), r, er) : {N.fits(1n+p, _) == True{} : Bool}; hr0)
      +hh : {N.fits(p, h) == True{} : Bool} = fits.bit.half(b, p, h, hr1)
      %er : {N.from(1n+Nat.add(p, m), Nat.add(_, Q.times2(1n+p, q))) == Wd.cat(1n+p, m, N.from(1n+p, _), N.from(m, q)) : Word(1n+Nat.add(p, m))}
      %Q.times2.out(p, q) : {N.from(1n+Nat.add(p, m), Nat.add(Q.bit(b, h), _)) == Wd.cat(1n+p, m, N.from(1n+p, Q.bit(b, h)), N.from(m, q)) : Word(1n+Nat.add(p, m))}
      %Equal.sym(Nat, Nat.add(Q.bit(b, h), Nat.double(Q.times2(p, q))), Q.bit(b, Nat.add(h, Q.times2(p, q))), bit.add.double(b, h, Q.times2(p, q))) :
        {N.from(1n+Nat.add(p, m), _) == Wd.cat(1n+p, m, N.from(1n+p, Q.bit(b, h)), N.from(m, q)) : Word(1n+Nat.add(p, m))}
      %Equal.sym(Word(1n+Nat.add(p, m)), N.from(1n+Nat.add(p, m), Q.bit(b, Nat.add(h, Q.times2(p, q)))), WCon{b, N.from(Nat.add(p, m), Nat.add(h, Q.times2(p, q)))}, Q.from.bit(b, Nat.add(h, Q.times2(p, q)), Nat.add(p, m))) :
        {_ == Wd.cat(1n+p, m, N.from(1n+p, Q.bit(b, h)), N.from(m, q)) : Word(1n+Nat.add(p, m))}
      %Equal.sym(Word(1n+p), N.from(1n+p, Q.bit(b, h)), WCon{b, N.from(p, h)}, Q.from.bit(b, h, p)) :
        {WCon{b, N.from(Nat.add(p, m), Nat.add(h, Q.times2(p, q)))} == Wd.cat(1n+p, m, _, N.from(m, q)) : Word(1n+Nat.add(p, m))}
      Wd.con.eq(Nat.add(p, m), b, N.from(Nat.add(p, m), Nat.add(h, Q.times2(p, q))), Wd.cat(p, m, N.from(p, h), N.from(m, q)), from.cat(p, m, h, q, hh))

def shl7.cat(x: U32) -> {U32.shln(x, 7n) == U32{Wd.cat(7n, 25n, Word.zero(7n), Sd.Word.low(25n, 7n, Me.Word.of(x)))} : U32}:
  match x:
    case U32{WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, WCon{+b7, WCon{+b8, WCon{+b9, WCon{+b10, WCon{+b11, WCon{+b12, WCon{+b13, WCon{+b14, WCon{+b15, WCon{+b16, WCon{+b17, WCon{+b18, WCon{+b19, WCon{+b20, WCon{+b21, WCon{+b22, WCon{+b23, WCon{+b24, WCon{+b25, WCon{+b26, WCon{+b27, WCon{+b28, WCon{+b29, WCon{+b30, WCon{+b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def right7.cat(x: U32) -> {O.Right(x, 7n) == U32{Wd.cat(25n, 7n, Sd.Word.high(7n, 25n, Me.Word.of(x)), Word.zero(7n))} : U32}:
  match x:
    case U32{WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, WCon{+b7, WCon{+b8, WCon{+b9, WCon{+b10, WCon{+b11, WCon{+b12, WCon{+b13, WCon{+b14, WCon{+b15, WCon{+b16, WCon{+b17, WCon{+b18, WCon{+b19, WCon{+b20, WCon{+b21, WCon{+b22, WCon{+b23, WCon{+b24, WCon{+b25, WCon{+b26, WCon{+b27, WCon{+b28, WCon{+b29, WCon{+b30, WCon{+b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def fits.u32.split(+k: Nat, +m: Nat, +x: U32, +esum: {Nat.add(k, m) == 32n : Nat},
  +hf: {N.fits(k, U32.to_nat(x)) == True{} : Bool}) ->
  {N.from(Nat.add(k, m), U32.to_nat(x)) == Wd.cat(k, m, N.from(k, U32.to_nat(x)), Word.zero(m)) : Word(Nat.add(k, m))}:
  +e0 : {Nat.add(U32.to_nat(x), Q.times2(k, 0n)) == U32.to_nat(x) : Nat} =
    Equal.trans(Nat, Nat.add(U32.to_nat(x), Q.times2(k, 0n)), Nat.add(U32.to_nat(x), 0n), U32.to_nat(x),
      Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(x), z), Q.times2(k, 0n), 0n,
        Equal.trans(Nat, Q.times2(k, 0n), Nat.mul(0n, Q.times2(k, 1n)), 0n, Equal.sym(Nat, Nat.mul(0n, Q.times2(k, 1n)), Q.times2(k, 0n), Fr.mul.times2(k, 0n)), {==})),
      K.add.zero(U32.to_nat(x)))
  %e0 : {N.from(Nat.add(k, m), _) == Wd.cat(k, m, N.from(k, U32.to_nat(x)), Word.zero(m)) : Word(Nat.add(k, m))}
  from.cat(k, m, U32.to_nat(x), 0n, hf)

def u32.eq.from(+x: U32) -> {x == U32{N.from(32n, U32.to_nat(x))} : U32}:
  Equal.trans(U32, x, U32.from_nat(U32.to_nat(x)), U32{N.from(32n, U32.to_nat(x))},
    Equal.sym(U32, U32.from_nat(U32.to_nat(x)), x, Na.from.to(x)), N.u32.from(U32.to_nat(x)))

# LAW: O.Right(Wo.High(k, f), 7n) == k whenever k < 2^25 and f < 128
def high.right7(+k: U32, +f: U32, +hk: {N.fits(25n, U32.to_nat(k)) == True{} : Bool}, +hf: {N.fits(7n, U32.to_nat(f)) == True{} : Bool}) ->
  {O.Right(Wo.High(k, f), 7n) == k : U32}:
  +kl = N.from(25n, U32.to_nat(k))
  +fl = N.from(7n, U32.to_nat(f))
  +ek : {k == U32{Wd.cat(25n, 7n, kl, Word.zero(7n))} : U32} =
    Equal.trans(U32, k, U32{N.from(32n, U32.to_nat(k))}, U32{Wd.cat(25n, 7n, kl, Word.zero(7n))},
      u32.eq.from(k), Equal.cong(Word(32n), U32, w => U32{w}, N.from(32n, U32.to_nat(k)), Wd.cat(25n, 7n, kl, Word.zero(7n)), fits.u32.split(25n, 7n, k, {==}, hk)))
  +ef : {f == U32{Wd.cat(7n, 25n, fl, Word.zero(25n))} : U32} =
    Equal.trans(U32, f, U32{N.from(32n, U32.to_nat(f))}, U32{Wd.cat(7n, 25n, fl, Word.zero(25n))},
      u32.eq.from(f), Equal.cong(Word(32n), U32, w => U32{w}, N.from(32n, U32.to_nat(f)), Wd.cat(7n, 25n, fl, Word.zero(25n)), fits.u32.split(7n, 25n, f, {==}, hf)))
  +eshl : {U32.shln(k, 7n) == U32{Wd.cat(7n, 25n, Word.zero(7n), kl)} : U32} =
    Equal.trans(U32, U32.shln(k, 7n), U32{Wd.cat(7n, 25n, Word.zero(7n), Sd.Word.low(25n, 7n, Me.Word.of(k)))}, U32{Wd.cat(7n, 25n, Word.zero(7n), kl)},
      shl7.cat(k),
      (%Equal.sym(U32, k, U32{Wd.cat(25n, 7n, kl, Word.zero(7n))}, ek) : {U32{Wd.cat(7n, 25n, Word.zero(7n), Sd.Word.low(25n, 7n, Me.Word.of(_)))} == U32{Wd.cat(7n, 25n, Word.zero(7n), kl)} : U32};
       Equal.cong(Word(25n), U32, w => U32{Wd.cat(7n, 25n, Word.zero(7n), w)}, Sd.Word.low(25n, 7n, Wd.cat(25n, 7n, kl, Word.zero(7n))), kl, Wd.low.cat(25n, 7n, kl, Word.zero(7n)))))
  +eor : {Wo.High(k, f) == U32{Wd.cat(7n, 25n, fl, kl)} : U32} =
    (%Equal.sym(U32, U32.shln(k, 7n), U32{Wd.cat(7n, 25n, Word.zero(7n), kl)}, eshl) : {U32.or(_, f) == U32{Wd.cat(7n, 25n, fl, kl)} : U32};
     %Equal.sym(U32, f, U32{Wd.cat(7n, 25n, fl, Word.zero(25n))}, ef) : {U32.or(U32{Wd.cat(7n, 25n, Word.zero(7n), kl)}, _) == U32{Wd.cat(7n, 25n, fl, kl)} : U32};
     Equal.cong(Word(32n), U32, w => U32{w}, Word.or(32n, Wd.cat(7n, 25n, Word.zero(7n), kl), Wd.cat(7n, 25n, fl, Word.zero(25n))), Wd.cat(7n, 25n, fl, kl),
       Equal.trans(Word(32n), Word.or(32n, Wd.cat(7n, 25n, Word.zero(7n), kl), Wd.cat(7n, 25n, fl, Word.zero(25n))),
         Wd.cat(7n, 25n, Word.or(7n, Word.zero(7n), fl), Word.or(25n, kl, Word.zero(25n))),
         Wd.cat(7n, 25n, fl, kl),
         Wd.or.cat(7n, 25n, Word.zero(7n), fl, kl, Word.zero(25n)),
         (%Equal.sym(Word(7n), Word.or(7n, Word.zero(7n), fl), fl, Wd.zero.or(7n, fl)) : {Wd.cat(7n, 25n, _, Word.or(25n, kl, Word.zero(25n))) == Wd.cat(7n, 25n, fl, kl) : Word(32n)};
          Equal.cong(Word(25n), Word(32n), w => Wd.cat(7n, 25n, fl, w), Word.or(25n, kl, Word.zero(25n)), kl, Wd.or.zero(25n, kl))))))
  Equal.trans(U32, O.Right(Wo.High(k, f), 7n), O.Right(U32{Wd.cat(7n, 25n, fl, kl)}, 7n), k,
    Equal.cong(U32, U32, u => O.Right(u, 7n), Wo.High(k, f), U32{Wd.cat(7n, 25n, fl, kl)}, eor),
    Equal.trans(U32, O.Right(U32{Wd.cat(7n, 25n, fl, kl)}, 7n), U32{Wd.cat(25n, 7n, kl, Word.zero(7n))}, k,
      Equal.trans(U32, O.Right(U32{Wd.cat(7n, 25n, fl, kl)}, 7n), U32{Wd.cat(25n, 7n, Sd.Word.high(7n, 25n, Wd.cat(7n, 25n, fl, kl)), Word.zero(7n))}, U32{Wd.cat(25n, 7n, kl, Word.zero(7n))},
        right7.cat(U32{Wd.cat(7n, 25n, fl, kl)}),
        Equal.cong(Word(25n), U32, w => U32{Wd.cat(25n, 7n, w, Word.zero(7n))}, Sd.Word.high(7n, 25n, Wd.cat(7n, 25n, fl, kl)), kl, Wd.high.cat(7n, 25n, fl, kl))),
      Equal.sym(U32, k, U32{Wd.cat(25n, 7n, kl, Word.zero(7n))}, ek)))

def high.add16(+k: U32) -> {Wo.High(k, 16) == U32.add(U32.shln(k, 7n), 16) : U32}:
  +kl = Sd.Word.low(25n, 7n, Me.Word.of(k))
  +fl : Word(7n) = N.from(7n, 16n)
  %Equal.sym(U32, U32.shln(k, 7n), U32{Wd.cat(7n, 25n, Word.zero(7n), kl)}, shl7.cat(k)) : {U32.or(_, 16) == U32.add(_, 16) : U32}
  Equal.trans(U32, U32.or(U32{Wd.cat(7n, 25n, Word.zero(7n), kl)}, U32{Wd.cat(7n, 25n, fl, Word.zero(25n))}),
    U32{Wd.cat(7n, 25n, fl, kl)},
    U32.add(U32{Wd.cat(7n, 25n, Word.zero(7n), kl)}, U32{Wd.cat(7n, 25n, fl, Word.zero(25n))}),
    Equal.cong(Word(32n), U32, w => U32{w}, Word.or(32n, Wd.cat(7n, 25n, Word.zero(7n), kl), Wd.cat(7n, 25n, fl, Word.zero(25n))), Wd.cat(7n, 25n, fl, kl),
      Equal.trans(Word(32n), Word.or(32n, Wd.cat(7n, 25n, Word.zero(7n), kl), Wd.cat(7n, 25n, fl, Word.zero(25n))),
        Wd.cat(7n, 25n, Word.or(7n, Word.zero(7n), fl), Word.or(25n, kl, Word.zero(25n))),
        Wd.cat(7n, 25n, fl, kl),
        Wd.or.cat(7n, 25n, Word.zero(7n), fl, kl, Word.zero(25n)),
        (%Equal.sym(Word(7n), Word.or(7n, Word.zero(7n), fl), fl, Wd.zero.or(7n, fl)) : {Wd.cat(7n, 25n, _, Word.or(25n, kl, Word.zero(25n))) == Wd.cat(7n, 25n, fl, kl) : Word(32n)};
         Equal.cong(Word(25n), Word(32n), w => Wd.cat(7n, 25n, fl, w), Word.or(25n, kl, Word.zero(25n)), kl, Wd.or.zero(25n, kl))))),
    Equal.sym(U32, U32.add(U32{Wd.cat(7n, 25n, Word.zero(7n), kl)}, U32{Wd.cat(7n, 25n, fl, Word.zero(25n))}), U32{Wd.cat(7n, 25n, fl, kl)},
      Equal.cong(Word(32n), U32, w => U32{w}, Word.adc(32n, Wd.cat(7n, 25n, Word.zero(7n), kl), Wd.cat(7n, 25n, fl, Word.zero(25n)), False{}, False{}), Wd.cat(7n, 25n, fl, kl),
        Equal.trans(Word(32n), Word.adc(32n, Wd.cat(7n, 25n, Word.zero(7n), kl), Wd.cat(7n, 25n, fl, Word.zero(25n)), False{}, False{}),
          Wd.cat(7n, 25n, fl, Word.adc(25n, kl, Word.zero(25n), False{}, False{})),
          Wd.cat(7n, 25n, fl, kl),
          Wd.adc.cat(7n, 25n, Word.zero(7n), fl, kl, Word.zero(25n), False{}, False{}),
          Equal.cong(Word(25n), Word(32n), w => Wd.cat(7n, 25n, fl, w), Word.adc(25n, kl, Word.zero(25n), False{}, False{}), kl, Wd.adc.zero(25n, kl))))))

def ptr.flags.fits7.du(dd: Bool, u: Bool, +m: Nat,
  h0: {N.fits(7n, U32.to_nat(Cd.Ptr.flags(False{}, False{}, m))) == True{} : Bool},
  h1: {N.fits(7n, U32.to_nat(Cd.Ptr.flags(False{}, True{}, m))) == True{} : Bool},
  h2: {N.fits(7n, U32.to_nat(Cd.Ptr.flags(True{}, False{}, m))) == True{} : Bool},
  h3: {N.fits(7n, U32.to_nat(Cd.Ptr.flags(True{}, True{}, m))) == True{} : Bool}) ->
  {N.fits(7n, U32.to_nat(Cd.Ptr.flags(dd, u, m))) == True{} : Bool}:
  match dd u:
    case False{} False{}: h0
    case False{} True{}: h1
    case True{} False{}: h2
    case True{} True{}: h3

def lt.zero.false(p: Nat) -> {Nat.is_lt(p, 0n) == False{} : Bool}:
  match p:
    case 0n: {==}
    case 1n+_: {==}

def ptr.flags.fits7.m(+dd: Bool, +u: Bool, m: Nat, +hm: {Nat.is_lt(m, 16n) == True{} : Bool}) ->
  {N.fits(7n, U32.to_nat(Cd.Ptr.flags(dd, u, m))) == True{} : Bool}:
  match m hm:
    case 0n _: ptr.flags.fits7.du(dd, u, 0n, {==}, {==}, {==}, {==})
    case 1n _: ptr.flags.fits7.du(dd, u, 1n, {==}, {==}, {==}, {==})
    case 2n _: ptr.flags.fits7.du(dd, u, 2n, {==}, {==}, {==}, {==})
    case 3n _: ptr.flags.fits7.du(dd, u, 3n, {==}, {==}, {==}, {==})
    case 4n _: ptr.flags.fits7.du(dd, u, 4n, {==}, {==}, {==}, {==})
    case 5n _: ptr.flags.fits7.du(dd, u, 5n, {==}, {==}, {==}, {==})
    case 6n _: ptr.flags.fits7.du(dd, u, 6n, {==}, {==}, {==}, {==})
    case 7n _: ptr.flags.fits7.du(dd, u, 7n, {==}, {==}, {==}, {==})
    case 8n _: ptr.flags.fits7.du(dd, u, 8n, {==}, {==}, {==}, {==})
    case 9n _: ptr.flags.fits7.du(dd, u, 9n, {==}, {==}, {==}, {==})
    case 10n _: ptr.flags.fits7.du(dd, u, 10n, {==}, {==}, {==}, {==})
    case 11n _: ptr.flags.fits7.du(dd, u, 11n, {==}, {==}, {==}, {==})
    case 12n _: ptr.flags.fits7.du(dd, u, 12n, {==}, {==}, {==}, {==})
    case 13n _: ptr.flags.fits7.du(dd, u, 13n, {==}, {==}, {==}, {==})
    case 14n _: ptr.flags.fits7.du(dd, u, 14n, {==}, {==}, {==}, {==})
    case 15n _: ptr.flags.fits7.du(dd, u, 15n, {==}, {==}, {==}, {==})
    case 16n++p hf: K.ff({N.fits(7n, U32.to_nat(Cd.Ptr.flags(dd, u, 16n+p))) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(p, 0n), True{}, Equal.sym(Bool, Nat.is_lt(p, 0n), False{}, lt.zero.false(p)), hf))

def u32.sub.zero(+x: U32) -> {U32.sub(x, 0) == x : U32}:
  match x:
    case U32{+w}:
      Equal.cong(Word(32n), U32, v => U32{v}, Word.adc(32n, w, Word.zero(32n), True{}, True{}), w, Wd.sbc.zero(32n, w))

def cmp.cat.gt(n: Nat, +m: Nat, a: Word(n), b: Word(n), +c: Word(m), +d: Word(m),
  h: {Word.cmp(m, c, d) == GT{} : Cmp}) -> {Word.cmp(Nat.add(n, m), Wd.cat(n, m, a, c), Wd.cat(n, m, b, d)) == GT{} : Cmp}:
  match n a b:
    case 0n WNil{} WNil{}:
      h
    case 1n++p WCon{+x, +t} WCon{+y, +u}:
      %Equal.sym(Cmp, Word.cmp(Nat.add(p, m), Wd.cat(p, m, t, c), Wd.cat(p, m, u, d)), GT{}, cmp.cat.gt(p, m, t, u, c, d, h)) :
        {Word.cmp.fin(x, y, _) == GT{} : Cmp}
      {==}

def cmp.zero.fin(x: Bool, c: Cmp, h: {Cmp.is_lt(c) == False{} : Bool}) -> {Cmp.is_lt(Word.cmp.fin(x, False{}, c)) == False{} : Bool}:
  match x c h:
    case False{} LT{} h0: h0
    case True{} LT{} h0: h0
    case False{} EQ{} _: {==}
    case True{} EQ{} _: {==}
    case False{} GT{} _: {==}
    case True{} GT{} _: {==}

def cmp.zero.not_lt(n: Nat, w: Word(n)) -> {Cmp.is_lt(Word.cmp(n, w, Word.zero(n))) == False{} : Bool}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{+x, +t}:
      cmp.zero.fin(x, Word.cmp(p, t, Word.zero(p)), cmp.zero.not_lt(p, t))

def u32.eq.cat25(x: U32, hz: {Sd.Word.high(25n, 7n, Me.Word.of(x)) == Word.zero(7n) : Word(7n)}) ->
  {x == U32{Wd.cat(25n, 7n, Sd.Word.low(25n, 7n, Me.Word.of(x)), Word.zero(7n))} : U32}:
  match x hz:
    case U32{+w} hz0:
      Equal.cong(Word(32n), U32, z => U32{z}, w, Wd.cat(25n, 7n, Sd.Word.low(25n, 7n, w), Word.zero(7n)),
        Equal.trans(Word(32n), w, Wd.cat(25n, 7n, Sd.Word.low(25n, 7n, w), Sd.Word.high(25n, 7n, w)), Wd.cat(25n, 7n, Sd.Word.low(25n, 7n, w), Word.zero(7n)),
          Equal.sym(Word(32n), Wd.cat(25n, 7n, Sd.Word.low(25n, 7n, w), Sd.Word.high(25n, 7n, w)), w, Wd.cat.eta(25n, 7n, w)),
          Equal.cong(Word(7n), Word(32n), z => Wd.cat(25n, 7n, Sd.Word.low(25n, 7n, w), z), Sd.Word.high(25n, 7n, w), Word.zero(7n), hz0)))

def u32.eq.cat7(x: U32, hz: {Sd.Word.high(7n, 25n, Me.Word.of(x)) == Word.zero(25n) : Word(25n)}) ->
  {x == U32{Wd.cat(7n, 25n, Sd.Word.low(7n, 25n, Me.Word.of(x)), Word.zero(25n))} : U32}:
  match x hz:
    case U32{+w} hz0:
      Equal.cong(Word(32n), U32, z => U32{z}, w, Wd.cat(7n, 25n, Sd.Word.low(7n, 25n, w), Word.zero(25n)),
        Equal.trans(Word(32n), w, Wd.cat(7n, 25n, Sd.Word.low(7n, 25n, w), Sd.Word.high(7n, 25n, w)), Wd.cat(7n, 25n, Sd.Word.low(7n, 25n, w), Word.zero(25n)),
          Equal.sym(Word(32n), Wd.cat(7n, 25n, Sd.Word.low(7n, 25n, w), Sd.Word.high(7n, 25n, w)), w, Wd.cat.eta(7n, 25n, w)),
          Equal.cong(Word(25n), Word(32n), z => Wd.cat(7n, 25n, Sd.Word.low(7n, 25n, w), z), Sd.Word.high(7n, 25n, w), Word.zero(25n), hz0)))

def high.right7.bits(+k: U32, +f: U32,
  +hk: {Sd.Word.high(25n, 7n, Me.Word.of(k)) == Word.zero(7n) : Word(7n)},
  +hf: {Sd.Word.high(7n, 25n, Me.Word.of(f)) == Word.zero(25n) : Word(25n)}) ->
  {O.Right(Wo.High(k, f), 7n) == k : U32}:
  +kl = Sd.Word.low(25n, 7n, Me.Word.of(k))
  +fl = Sd.Word.low(7n, 25n, Me.Word.of(f))
  +ek : {k == U32{Wd.cat(25n, 7n, kl, Word.zero(7n))} : U32} = u32.eq.cat25(k, hk)
  +ef : {f == U32{Wd.cat(7n, 25n, fl, Word.zero(25n))} : U32} = u32.eq.cat7(f, hf)
  +eshl : {U32.shln(k, 7n) == U32{Wd.cat(7n, 25n, Word.zero(7n), kl)} : U32} = shl7.cat(k)
  +eor : {Wo.High(k, f) == U32{Wd.cat(7n, 25n, fl, kl)} : U32} =
    (%Equal.sym(U32, U32.shln(k, 7n), U32{Wd.cat(7n, 25n, Word.zero(7n), kl)}, eshl) : {U32.or(_, f) == U32{Wd.cat(7n, 25n, fl, kl)} : U32};
     %Equal.sym(U32, f, U32{Wd.cat(7n, 25n, fl, Word.zero(25n))}, ef) : {U32.or(U32{Wd.cat(7n, 25n, Word.zero(7n), kl)}, _) == U32{Wd.cat(7n, 25n, fl, kl)} : U32};
     Equal.cong(Word(32n), U32, w => U32{w}, Word.or(32n, Wd.cat(7n, 25n, Word.zero(7n), kl), Wd.cat(7n, 25n, fl, Word.zero(25n))), Wd.cat(7n, 25n, fl, kl),
       Equal.trans(Word(32n), Word.or(32n, Wd.cat(7n, 25n, Word.zero(7n), kl), Wd.cat(7n, 25n, fl, Word.zero(25n))),
         Wd.cat(7n, 25n, Word.or(7n, Word.zero(7n), fl), Word.or(25n, kl, Word.zero(25n))),
         Wd.cat(7n, 25n, fl, kl),
         Wd.or.cat(7n, 25n, Word.zero(7n), fl, kl, Word.zero(25n)),
         (%Equal.sym(Word(7n), Word.or(7n, Word.zero(7n), fl), fl, Wd.zero.or(7n, fl)) : {Wd.cat(7n, 25n, _, Word.or(25n, kl, Word.zero(25n))) == Wd.cat(7n, 25n, fl, kl) : Word(32n)};
          Equal.cong(Word(25n), Word(32n), w => Wd.cat(7n, 25n, fl, w), Word.or(25n, kl, Word.zero(25n)), kl, Wd.or.zero(25n, kl))))))
  Equal.trans(U32, O.Right(Wo.High(k, f), 7n), O.Right(U32{Wd.cat(7n, 25n, fl, kl)}, 7n), k,
    Equal.cong(U32, U32, u => O.Right(u, 7n), Wo.High(k, f), U32{Wd.cat(7n, 25n, fl, kl)}, eor),
    Equal.trans(U32, O.Right(U32{Wd.cat(7n, 25n, fl, kl)}, 7n), U32{Wd.cat(25n, 7n, kl, Word.zero(7n))}, k,
      Equal.trans(U32, O.Right(U32{Wd.cat(7n, 25n, fl, kl)}, 7n), U32{Wd.cat(25n, 7n, Sd.Word.high(7n, 25n, Wd.cat(7n, 25n, fl, kl)), Word.zero(7n))}, U32{Wd.cat(25n, 7n, kl, Word.zero(7n))},
        right7.cat(U32{Wd.cat(7n, 25n, fl, kl)}),
        Equal.cong(Word(25n), U32, w => U32{Wd.cat(25n, 7n, w, Word.zero(7n))}, Sd.Word.high(7n, 25n, Wd.cat(7n, 25n, fl, kl)), kl, Wd.high.cat(7n, 25n, fl, kl))),
      Equal.sym(U32, k, U32{Wd.cat(25n, 7n, kl, Word.zero(7n))}, ek)))

def lt16m.hi7.cmp(c: Cmp, x: U32,
  ec: {Word.cmp(7n, Sd.Word.high(25n, 7n, Me.Word.of(x)), Word.zero(7n)) == c : Cmp},
  hlt: {U32.is_lt(x, 16777216) == True{} : Bool}) ->
  {Sd.Word.high(25n, 7n, Me.Word.of(x)) == Word.zero(7n) : Word(7n)}:
  match c x ec hlt:
    case EQ{} +x0 ec0 _:
      Wd.eq.word(7n, Sd.Word.high(25n, 7n, Me.Word.of(x0)), Word.zero(7n), ec0)
    case LT{} +x0 ec0 _:
      +hfl : {False{} == True{} : Bool} =
        Equal.trans(Bool, False{}, Cmp.is_lt(Word.cmp(7n, Sd.Word.high(25n, 7n, Me.Word.of(x0)), Word.zero(7n))), True{},
          Equal.sym(Bool, Cmp.is_lt(Word.cmp(7n, Sd.Word.high(25n, 7n, Me.Word.of(x0)), Word.zero(7n))), False{}, cmp.zero.not_lt(7n, Sd.Word.high(25n, 7n, Me.Word.of(x0)))),
          Equal.cong(Cmp, Bool, z => Cmp.is_lt(z), Word.cmp(7n, Sd.Word.high(25n, 7n, Me.Word.of(x0)), Word.zero(7n)), LT{}, ec0))
      K.ff({Sd.Word.high(25n, 7n, Me.Word.of(x0)) == Word.zero(7n) : Word(7n)}, hfl)
    case GT{} U32{+w} ec0 hlt0:
      +k16 = Me.Word.of(16777216)
      +egt : {Word.cmp(32n, w, k16) == GT{} : Cmp} =
        (%Wd.cat.eta(25n, 7n, w) : {Word.cmp(32n, _, k16) == GT{} : Cmp};
         cmp.cat.gt(25n, 7n, Sd.Word.low(25n, 7n, w), Sd.Word.low(25n, 7n, k16), Sd.Word.high(25n, 7n, w), Word.zero(7n), ec0))
      +hfl : {False{} == True{} : Bool} =
        Equal.trans(Bool, False{}, Cmp.is_lt(Word.cmp(32n, w, k16)), True{},
          Equal.sym(Bool, Cmp.is_lt(Word.cmp(32n, w, k16)), False{}, Equal.cong(Cmp, Bool, z => Cmp.is_lt(z), Word.cmp(32n, w, k16), GT{}, egt)),
          hlt0)
      K.ff({Sd.Word.high(25n, 7n, w) == Word.zero(7n) : Word(7n)}, hfl)

def ptr.flags.hi25.du(dd: Bool, u: Bool, +m: Nat,
  h0: {Sd.Word.high(7n, 25n, Me.Word.of(Cd.Ptr.flags(False{}, False{}, m))) == Word.zero(25n) : Word(25n)},
  h1: {Sd.Word.high(7n, 25n, Me.Word.of(Cd.Ptr.flags(False{}, True{}, m))) == Word.zero(25n) : Word(25n)},
  h2: {Sd.Word.high(7n, 25n, Me.Word.of(Cd.Ptr.flags(True{}, False{}, m))) == Word.zero(25n) : Word(25n)},
  h3: {Sd.Word.high(7n, 25n, Me.Word.of(Cd.Ptr.flags(True{}, True{}, m))) == Word.zero(25n) : Word(25n)}) ->
  {Sd.Word.high(7n, 25n, Me.Word.of(Cd.Ptr.flags(dd, u, m))) == Word.zero(25n) : Word(25n)}:
  match dd u:
    case False{} False{}: h0
    case False{} True{}: h1
    case True{} False{}: h2
    case True{} True{}: h3

def ptr.flags.hi25.m(+dd: Bool, +u: Bool, m: Nat, +hm: {Nat.is_lt(m, 16n) == True{} : Bool}) ->
  {Sd.Word.high(7n, 25n, Me.Word.of(Cd.Ptr.flags(dd, u, m))) == Word.zero(25n) : Word(25n)}:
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
    case 16n++p hf: K.ff({Sd.Word.high(7n, 25n, Me.Word.of(Cd.Ptr.flags(dd, u, 16n+p))) == Word.zero(25n) : Word(25n)}, Equal.trans(Bool, False{}, Nat.is_lt(p, 0n), True{}, Equal.sym(Bool, Nat.is_lt(p, 0n), False{}, lt.zero.false(p)), hf))

def u32.lt63.ge64(lbl: U32, +h63: {U32.is_lt(63, lbl) == True{} : Bool}) -> {U32.is_lt(lbl, 64) == False{} : Bool}:
  match lbl h63:
    case U32{+wl} h63_0:
      +h64 : {U32.is_le(64, U32{wl}) == True{} : Bool} =
        (%Equal.sym(Cmp, Word.cmp(32n, Me.Word.of(64), wl), Nat.cmp(64n, N.to(32n, wl)), Q.cmp.to(32n, Me.Word.of(64), wl)) : {Cmp.is_le(_) == True{} : Bool};
         K.lt.le(63n, U32.to_nat(U32{wl}), Q.lt.nat(63, U32{wl}, h63_0)))
      Q.le.not(64, U32{wl}, h64)

def ctor.ptr.not_packed.lbl(n: Re.Nums, +k: Re.Bs(), +m: Nat, +dd: Bool, +u: Bool, +xl: U32, +xh: U32,
  +hm: {Nat.is_lt(m, 16n) == True{} : Bool},
  +ehi: {xh == Re.Hi(n, Cd.Wd.ref(Nt.Wd.ptr{Nt.Cell.ctor{k, m}, dd, 0n, u})) : U32},
  hlbl: Re.Label(n, k)) ->
  {BaseTest.eval(BaseTest.kind{}, xl, xh, 0, 64) == False{} : Bool}:
  match n ehi hlbl:
    case Re.Nums{+ps, +ls} +ehi0 Tuple{+lbl, +lat}:
      +eg = K.p2.fst({Nm.Trie.get(U32, k, ls) == Some{lbl} : Maybe<&2, U32>}, K.P2({U32.is_lt(63, lbl) == True{} : Bool}, {U32.is_lt(lbl, 16777216) == True{} : Bool}), lat)
      +hbounds = K.p2.snd({Nm.Trie.get(U32, k, ls) == Some{lbl} : Maybe<&2, U32>}, K.P2({U32.is_lt(63, lbl) == True{} : Bool}, {U32.is_lt(lbl, 16777216) == True{} : Bool}), lat)
      +h63 = K.p2.fst({U32.is_lt(63, lbl) == True{} : Bool}, {U32.is_lt(lbl, 16777216) == True{} : Bool}, hbounds)
      +hlt16 = K.p2.snd({U32.is_lt(63, lbl) == True{} : Bool}, {U32.is_lt(lbl, 16777216) == True{} : Bool}, hbounds)
      +ehi2 : {xh == Wo.High(lbl, Cd.Ptr.flags(dd, u, m)) : U32} =
        Equal.trans(U32, xh, Lk.Word32.number(Cd.Word32.high{k, Cd.Ptr.flags(dd, u, m)}, ps, ls), Wo.High(lbl, Cd.Ptr.flags(dd, u, m)),
          ehi0,
          (%Equal.sym(Maybe<&2, U32>, Nm.Trie.get(U32, k, ls), Some{lbl}, eg) : {Wo.High(Maybe.default(&2, U32, _, 0), Cd.Ptr.flags(dd, u, m)) == Wo.High(lbl, Cd.Ptr.flags(dd, u, m)) : U32}; {==}))
      +hhi7 = lt16m.hi7.cmp(Word.cmp(7n, Sd.Word.high(25n, 7n, Me.Word.of(lbl)), Word.zero(7n)), lbl, {==}, hlt16)
      +er7 : {O.Right(xh, 7n) == lbl : U32} =
        Equal.trans(U32, O.Right(xh, 7n), O.Right(Wo.High(lbl, Cd.Ptr.flags(dd, u, m)), 7n), lbl,
          Equal.cong(U32, U32, z => O.Right(z, 7n), xh, Wo.High(lbl, Cd.Ptr.flags(dd, u, m)), ehi2),
          high.right7.bits(lbl, Cd.Ptr.flags(dd, u, m), hhi7, ptr.flags.hi25.m(dd, u, m, hm)))
      %Equal.sym(U32, O.Right(xh, 7n), lbl, er7) : {U32.is_lt(U32.sub(_, 0), 64) == False{} : Bool}
      %Equal.sym(U32, U32.sub(lbl, 0), lbl, u32.sub.zero(lbl)) : {U32.is_lt(_, 64) == False{} : Bool}
      u32.lt63.ge64(lbl, h63)

# LAW: Any heap pointer to a constructor cell fails Test(kind, x, Packed())
def ctor.ptr.not_packed(+n: Re.Nums, +k: Re.Bs(), +m: Nat, +dd: Bool, +a: Nat, +u: Bool, +xl: U32, +xh: U32,
  +rx: Re.Is(n, Nt.Wd.ptr{Nt.Cell.ctor{k, m}, dd, a, u}, xl, xh)) ->
  {BaseTest.eval(BaseTest.kind{}, xl, xh, 0, 64) == False{} : Bool}:
  +w : Nt.Wd = Nt.Wd.ptr{Nt.Cell.ctor{k, m}, dd, a, u}
  +hok = K.p2.fst(Re.Ok(n, w), K.P2({xl == Re.Lo(n, Cd.Wd.ref(w)) : U32}, {xh == Re.Hi(n, Cd.Wd.ref(w)) : U32}), rx)
  +hhalves = K.p2.snd(Re.Ok(n, w), K.P2({xl == Re.Lo(n, Cd.Wd.ref(w)) : U32}, {xh == Re.Hi(n, Cd.Wd.ref(w)) : U32}), rx)
  +ehi : {xh == Re.Hi(n, Cd.Wd.ref(Nt.Wd.ptr{Nt.Cell.ctor{k, m}, dd, 0n, u})) : U32} =
    K.p2.snd({xl == Re.Lo(n, Cd.Wd.ref(w)) : U32}, {xh == Re.Hi(n, Cd.Wd.ref(w)) : U32}, hhalves)
  +hsnd = K.p2.snd({Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}, Re.Sound(n, w), hok)
  +hlbl = K.p2.fst(Re.Label(n, k), K.P2({Nat.is_lt(0n, m) == True{} : Bool}, {Nat.is_lt(m, 16n) == True{} : Bool}), hsnd)
  +hm2 = K.p2.snd(Re.Label(n, k), K.P2({Nat.is_lt(0n, m) == True{} : Bool}, {Nat.is_lt(m, 16n) == True{} : Bool}), hsnd)
  +hm = K.p2.snd({Nat.is_lt(0n, m) == True{} : Bool}, {Nat.is_lt(m, 16n) == True{} : Bool}, hm2)
  ctor.ptr.not_packed.lbl(n, k, m, dd, u, xl, xh, hm, ehi, hlbl)

def resize.same(n: Nat, w: Word(n)) -> {Sd.Word.resize(n, n, w) == w : Word(n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{+b, +t}:
      Wd.con.eq(p, b, Sd.Word.resize(p, p, t), t, resize.same(p, t))

def shr.pad.zero(q: Nat) -> {Word.shr.pad(q, Word.zero(q)) == Word.zero(1n+q) : Word(1n+q)}:
  match q:
    case 0n:
      {==}
    case 1n++r:
      Wd.con.eq(1n+r, False{}, Word.shr.pad(r, Word.zero(r)), Word.zero(1n+r), shr.pad.zero(r))

def shr.pad.resize(p: Nat, q: Nat, t: Word(p), hle: Li.Le(p, q)) ->
  {Word.shr.pad(q, Sd.Word.resize(p, q, t)) == Sd.Word.resize(p, 1n+q, t) : Word(1n+q)}:
  match p q t hle:
    case 0n +q0 WNil{} _:
      %Equal.sym(Word(q0), Sd.Word.resize(0n, q0, WNil{}), Word.zero(q0), Wd.resize.zero(q0)) : {Word.shr.pad(q0, _) == Word.zero(1n+q0) : Word(1n+q0)}
      shr.pad.zero(q0)
    case 1n++p0 0n +t0 hf:
      K.ff({Word.shr.pad(0n, Sd.Word.resize(1n+p0, 0n, t0)) == Sd.Word.resize(1n+p0, 1n, t0) : Word(1n)}, hf)
    case 1n++p0 1n++q0 WCon{+b, +u} hle0:
      Wd.con.eq(1n+q0, b, Word.shr.pad(q0, Sd.Word.resize(p0, q0, u)), Sd.Word.resize(p0, 1n+q0, u), shr.pad.resize(p0, q0, u, hle0))

def shr.resize32(+p: Nat, +b: Bool, +t: Word(p), hle: Li.Le(p, 31n)) ->
  {O.Right(U32{Sd.Word.resize(1n+p, 32n, WCon{b, t})}, 1n) == U32{Sd.Word.resize(p, 32n, t)} : U32}:
  Equal.cong(Word(32n), U32, w => U32{w}, Word.shr.pad(31n, Sd.Word.resize(p, 31n, t)), Sd.Word.resize(p, 32n, t), shr.pad.resize(p, 31n, t, hle))

def u32.and.max(x: U32) -> {U32.and(x, 4294967295) == x : U32}:
  match x:
    case U32{+w}:
      Equal.cong(Word(32n), U32, v => U32{v}, Word.and(32n, w, Wd.ones(32n)), w, Wd.and.ones(32n, w))

def u32.and.zero(x: U32) -> {U32.and(x, 0) == 0 : U32}:
  match x:
    case U32{+w}:
      Equal.cong(Word(32n), U32, v => U32{v}, Word.and(32n, w, Word.zero(32n)), Word.zero(32n), Wd.and.zero(32n, w))

def u32.zero.add(+x: U32) -> {U32.add(0, x) == x : U32}:
  Gr.eq([], [x], Gr.G.a{Gr.G.k{0}, Gr.G.v{0n}}, Gr.G.v{0n}, {==})

def u32.shl.add_dist(+a: U32, +b: U32) -> {U32.shl(U32.add(a, b)) == U32.add(U32.shl(a), U32.shl(b)) : U32}:
  %Equal.sym(U32, U32.shl(U32.add(a, b)), U32.add(U32.add(a, b), U32.add(a, b)), u32.shl.add(U32.add(a, b))) : {_ == U32.add(U32.shl(a), U32.shl(b)) : U32}
  %Equal.sym(U32, U32.shl(a), U32.add(a, a), u32.shl.add(a)) : {U32.add(U32.add(a, b), U32.add(a, b)) == U32.add(_, U32.shl(b)) : U32}
  %Equal.sym(U32, U32.shl(b), U32.add(b, b), u32.shl.add(b)) : {U32.add(U32.add(a, b), U32.add(a, b)) == U32.add(U32.add(a, a), _) : U32}
  Gr.eq([], [a, b], Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.v{1n}}, Gr.G.a{Gr.G.v{0n}, Gr.G.v{1n}}}, Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.v{0n}}, Gr.G.a{Gr.G.v{1n}, Gr.G.v{1n}}}, {==})

def u32.shln.add_dist(k: Nat, +a: U32, +b: U32) -> {U32.shln(U32.add(a, b), k) == U32.add(U32.shln(a, k), U32.shln(b, k)) : U32}:
  match k:
    case 0n:
      {==}
    case 1n++q:
      Equal.trans(U32, U32.shl(U32.shln(U32.add(a, b), q)), U32.shl(U32.add(U32.shln(a, q), U32.shln(b, q))), U32.add(U32.shl(U32.shln(a, q)), U32.shl(U32.shln(b, q))),
        Equal.cong(U32, U32, z => U32.shl(z), U32.shln(U32.add(a, b), q), U32.add(U32.shln(a, q), U32.shln(b, q)), u32.shln.add_dist(q, a, b)),
        u32.shl.add_dist(U32.shln(a, q), U32.shln(b, q)))

def word.high.pred(+p: Nat) ->
  {U32.add(Wo.High(Wo.Kind.word(1n+p), 16), 4294967168) == Wo.High(Wo.Kind.word(p), 16) : U32}:
  +kp = Wo.Kind.word(p)
  +ek : {Wo.Kind.word(1n+p) == U32.add(kp, 1) : U32} =
    (%Equal.sym(U32, U32.inc(U32.from_nat(p)), U32.add(U32.from_nat(p), 1), u32.inc.add(U32.from_nat(p))) : {U32.add(18, _) == U32.add(U32.add(18, U32.from_nat(p)), 1) : U32};
     Gr.eq([], [U32.from_nat(p)], Gr.G.a{Gr.G.k{18}, Gr.G.a{Gr.G.v{0n}, Gr.G.k{1}}}, Gr.G.a{Gr.G.a{Gr.G.k{18}, Gr.G.v{0n}}, Gr.G.k{1}}, {==}))
  %Equal.sym(U32, Wo.High(Wo.Kind.word(1n+p), 16), U32.add(U32.shln(Wo.Kind.word(1n+p), 7n), 16), high.add16(Wo.Kind.word(1n+p))) :
    {U32.add(_, 4294967168) == Wo.High(kp, 16) : U32}
  %Equal.sym(U32, Wo.High(kp, 16), U32.add(U32.shln(kp, 7n), 16), high.add16(kp)) :
    {U32.add(U32.add(U32.shln(Wo.Kind.word(1n+p), 7n), 16), 4294967168) == _ : U32}
  %Equal.sym(U32, Wo.Kind.word(1n+p), U32.add(kp, 1), ek) :
    {U32.add(U32.add(U32.shln(_, 7n), 16), 4294967168) == U32.add(U32.shln(kp, 7n), 16) : U32}
  %Equal.sym(U32, U32.shln(U32.add(kp, 1), 7n), U32.add(U32.shln(kp, 7n), 128), u32.shln.add_dist(7n, kp, 1)) :
    {U32.add(U32.add(_, 16), 4294967168) == U32.add(U32.shln(kp, 7n), 16) : U32}
  Gr.eq([], [U32.shln(kp, 7n)],
    Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.v{0n}, Gr.G.k{128}}, Gr.G.k{16}}, Gr.G.k{4294967168}},
    Gr.G.a{Gr.G.v{0n}, Gr.G.k{16}}, {==})

def name.is_eq.eq(a: Re.Bs(), b: Re.Bs(), h: {Sd.Name.is_eq(a, b) == True{} : Bool}) -> {a == b : Re.Bs()}:
  match a b h:
    case Nil{} Nil{} _:
      {==}
    case Nil{} Con{+y, +ys} hf:
      K.ff({Nil{} == Con{y, ys} : Re.Bs()}, hf)
    case Con{+x, +xs} Nil{} hf:
      K.ff({Con{x, xs} == Nil{} : Re.Bs()}, hf)
    case Con{+x, +xs} Con{+y, +ys} +h0:
      +ex = Wd.byte_same(x, y, K.and.l(Sd.Byte.is_eq(x, y), Sd.Name.is_eq(xs, ys), h0))
      +eq_xs = name.is_eq.eq(xs, ys, K.and.r(Sd.Byte.is_eq(x, y), Sd.Name.is_eq(xs, ys), h0))
      %ex : {Con{x, xs} == Con{_, ys} : Re.Bs()}
      Equal.cong(Re.Bs(), Re.Bs(), zs => Con{x, zs}, xs, ys, eq_xs)

def label.is.eq(+h: Re.Bs(), +k: Re.Bs(), e: {Nt.Label.is(Some{h}, k) == True{} : Bool}) -> {h == k : Re.Bs()}:
  name.is_eq.eq(h, k, e)

def word.kind.lt64(+p: Nat, hle: Li.Le(1n+p, 32n)) ->
  {BaseTest.eval(BaseTest.kind{}, 0, Wo.High(Wo.Kind.word(1n+p), 16), 0, 64) == True{} : Bool}:
  +e1 : {Wo.Kind.word(1n+p) == U32.from_nat(19n+p) : U32} =
    (%Equal.sym(U32, U32.from_nat(1n+p), Gr.U(1n+p), N.u32.from(1n+p)) : {U32.add(18, _) == U32.from_nat(19n+p) : U32};
     %Equal.sym(U32, U32.from_nat(19n+p), Gr.U(19n+p), N.u32.from(19n+p)) : {U32.add(18, Gr.U(1n+p)) == _ : U32};
     Gr.eq([p], [], Gr.G.a{Gr.G.k{18}, Gr.G.n{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}}}, Gr.G.n{Li.E.a{Li.E.k{19n}, Li.E.v{0n}}}, {==}))
  +hle50 : Li.Le(19n+p, 50n) = Li.le([p], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{32n}}], Li.E.a{Li.E.k{19n}, Li.E.v{0n}}, Li.E.k{50n}, (hle, Unit{}), {==})
  +hf25 : {N.fits(25n, 19n+p) == True{} : Bool} = N.fits.le(25n, 19n+p, 50n, hle50, {==})
  +hf32 : {N.fits(32n, 19n+p) == True{} : Bool} = N.fits.more(25n, 7n, 19n+p, hf25)
  +eto : {U32.to_nat(U32.from_nat(19n+p)) == 19n+p : Nat} = U321.to.from(19n+p, hf32)
  +hk25 : {N.fits(25n, U32.to_nat(Wo.Kind.word(1n+p))) == True{} : Bool} =
    (%Equal.sym(U32, Wo.Kind.word(1n+p), U32.from_nat(19n+p), e1) : {N.fits(25n, U32.to_nat(_)) == True{} : Bool};
     %Equal.sym(Nat, U32.to_nat(U32.from_nat(19n+p)), 19n+p, eto) : {N.fits(25n, _) == True{} : Bool}; hf25)
  %Equal.sym(U32, O.Right(Wo.High(Wo.Kind.word(1n+p), 16), 7n), Wo.Kind.word(1n+p), high.right7(Wo.Kind.word(1n+p), 16, hk25, {==})) :
    {U32.is_lt(U32.sub(_, 0), 64) == True{} : Bool}
  %Equal.sym(U32, U32.sub(Wo.Kind.word(1n+p), 0), Wo.Kind.word(1n+p), u32.sub.zero(Wo.Kind.word(1n+p))) : {U32.is_lt(_, 64) == True{} : Bool}
  %Equal.sym(U32, Wo.Kind.word(1n+p), U32.from_nat(19n+p), e1) : {U32.is_lt(_, 64) == True{} : Bool}
  %Equal.sym(U32, U32.from_nat(19n+p), Gr.U(19n+p), N.u32.from(19n+p)) : {U32.is_lt(_, 64) == True{} : Bool}
  Nu.lt.yes(19n+p, 64n, hf32, {==}, Li.le([19n+p], [Li.Two{Li.E.v{0n}, Li.E.k{50n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{64n}, (hle50, Unit{}), {==}))

# Special.field correctness for packed constructors (succ, wcon@0, wcon@1, u32@0)
# -------------------------------------------------------------------------------

def bool.ctor.is(b: Bool, n: Re.Nums, hb: Ln.Bools(Nums.ls(n))) ->
  Re.Is(n, Nt.Wd.ctor{Nt.Name.bool(b)}, 0, Me.Pick(Bool.to_u32(b), Wo.Word.true(), Wo.Word.false())):
  match b n hb:
    case False{} Re.Nums{+ps, +ls} Tuple{+hf, _}:
      (({==}, (64, (hf, ({==}, {==})))), ({==},
        (%Equal.sym(Maybe<&2, U32>, Nm.Trie.get(U32, Nt.Name.bool(False{}), ls), Some{64}, hf) : {Wo.Word.false() == Wo.High(Maybe.default(&2, U32, _, 0), 16) : U32}; {==})))
    case True{} Re.Nums{+ps, +ls} Tuple{_, +ht}:
      (({==}, (65, (ht, ({==}, {==})))), ({==},
        (%Equal.sym(Maybe<&2, U32>, Nm.Trie.get(U32, Nt.Name.bool(True{}), ls), Some{65}, ht) : {Wo.Word.true() == Wo.High(Maybe.default(&2, U32, _, 0), 16) : U32}; {==})))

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
  +hf1 : {N.fits(32n, 1n+p) == True{} : Bool} =
    (%Rf.fits.u32.nat(1n+p) : {_ == True{} : Bool};
     Rf.op.fit.true(Nt.Nat.fits(1n+p), Nt.Wd.nat{1n+p}, Nt.Wd.nat{1n+p}, hfit))
  +hfp : {Nt.Nat.fits(p) == True{} : Bool} =
    (%Equal.sym(Bool, Nt.Nat.fits(p), N.fits(32n, p), Rf.fits.u32.nat(p)) : {_ == True{} : Bool};
     N.fits.le(32n, p, 1n+p, Li.le([p], [], Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Unit{}, {==}), hf1))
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

def special.field.wcon0(+p: Nat, +b: Bool, +t: Word(p), +xr: Cd.Ref, +n: Re.Nums, +m: Mm.Buffers, +fp: Nat, +top: Nat, +xl: U32, +xh: U32,
  +hb: Ln.Bools(Nums.ls(n)), +nax: NotAny(xr), +rbx: RefBound(xr, top), +rmx: RefMatch(xr, n, m, fp, xl, xh),
  rx: Re.Is(n, Nt.Wd.word{1n+p, WCon{b, t}}, xl, xh)) ->
  CalcReady(Cd.Special.field(Nt.Special.wcon{}, 0n, xr), n, m, fp, top, Nt.Wd.ctor{Nt.Name.bool(b)}):
  (_, r1) = rx
  (+elo, _) = r1
  +exl : {xl == U32{WCon{b, Sd.Word.resize(p, 31n, t)}} : U32} =
    Equal.trans(U32, xl, Re.Number(n, Cd.Word32.k{U32{WCon{b, Sd.Word.resize(p, 31n, t)}}}), U32{WCon{b, Sd.Word.resize(p, 31n, t)}},
      elo, number.k(n, U32{WCon{b, Sd.Word.resize(p, 31n, t)}}))
  +rh = Me.Pick(Bool.to_u32(b), Wo.Word.true(), Wo.Word.false())
  R => k => k(0)(rh)(bool.ctor.is(b, n, hb))(R2 => k2 =>
    k2(xl)(xh)(0)(0)(compat.any.r(xr, n, m, fp, xl, xh, rmx))(rbx)(Unit{})(rmx)(Unit{})(
      +ws => +m2 => +x1 => +x2 => +y1 => +y2 => _ => vx => _ =>
        +eqx = isval.eq(xr, xl, xh, x1, x2, nax, vx)
        +ex1 = Equal.trans(U32, x1, xl, U32{WCon{b, Sd.Word.resize(p, 31n, t)}}, K.p2.fst({x1 == xl : U32}, {x2 == xh : U32}, eqx), exl)
        +eand : {U32.and(x1, 1) == Bool.to_u32(b) : U32} =
          (%Equal.sym(U32, x1, U32{WCon{b, Sd.Word.resize(p, 31n, t)}}, ex1) : {U32.and(_, 1) == Bool.to_u32(b) : U32};
           U321.and.one(U32{WCon{b, Sd.Word.resize(p, 31n, t)}}))
        %eand : GiveTurn(Ma.Op.bool{}, x1, x2, y1, y2, 0, Me.Pick(_, Wo.Word.true(), Wo.Word.false()), m2)
        give.turn.plain(Ma.Op.bool{}, x1, x2, y1, y2, 0, Me.Pick(U32.and(x1, 1), Wo.Word.true(), Wo.Word.false()), m2, ({==}, {==}), Rs.bool(x1, x2, y1, y2, m2))))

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
  +hle_p : Li.Le(p, 32n) = Li.le([p], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{32n}}], Li.E.v{0n}, Li.E.k{32n}, (hle32, Unit{}), {==})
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
          (%Equal.sym(U32, x1, U32{Sd.Word.resize(1n+p, 32n, WCon{b, t})}, ex1) : {O.Right(_, 1n) == rl : U32}; shr.resize32(p, b, t, hle32))
        +erh : {U32.add(U32.and(x2, y1), y2) == rh : U32} =
          (%Equal.sym(U32, x2, Wo.High(Wo.Kind.word(1n+p), 16), ex2) : {U32.add(U32.and(_, y1), y2) == rh : U32};
           %Equal.sym(U32, y1, 4294967295, ey1) : {U32.add(U32.and(Wo.High(Wo.Kind.word(1n+p), 16), _), y2) == rh : U32};
           %Equal.sym(U32, y2, 4294967168, ey2) : {U32.add(U32.and(Wo.High(Wo.Kind.word(1n+p), 16), 4294967295), _) == rh : U32};
           %Equal.sym(U32, U32.and(Wo.High(Wo.Kind.word(1n+p), 16), 4294967295), Wo.High(Wo.Kind.word(1n+p), 16), u32.and.max(Wo.High(Wo.Kind.word(1n+p), 16))) : {U32.add(_, 4294967168) == rh : U32};
           word.high.pred(p))
        %erl : GiveTurn(Ma.Op.half{}, x1, x2, y1, y2, _, rh, m2)
        %erh : GiveTurn(Ma.Op.half{}, x1, x2, y1, y2, O.Right(x1, 1n), _, m2)
        give.turn.plain(Ma.Op.half{}, x1, x2, y1, y2, O.Right(x1, 1n), U32.add(U32.and(x2, y1), y2), m2, ({==}, {==}), V.half(x1, x2, y1, y2, m2))))

def special.field.u32(+w0: Word(32n), +xr: Cd.Ref, +n: Re.Nums, +m: Mm.Buffers, +fp: Nat, +top: Nat, +xl: U32, +xh: U32,
  +nax: NotAny(xr), +rbx: RefBound(xr, top), +rmx: RefMatch(xr, n, m, fp, xl, xh),
  rx: Re.Is(n, Nt.Wd.u32{w0}, xl, xh)) ->
  CalcReady(Cd.Special.field(Nt.Special.u32{}, 0n, xr), n, m, fp, top, Nt.Wd.word{32n, w0}):
  (_, r1) = rx
  (+elo, _) = r1
  +exl : {xl == U32{w0} : U32} = Equal.trans(U32, xl, Re.Number(n, Cd.Word32.k{U32{w0}}), U32{w0}, elo, number.k(n, U32{w0}))
  +rh = Wo.High(Wo.Kind.word(32n), 16)
  +rw : Re.Is(n, Nt.Wd.word{32n, w0}, U32{w0}, rh) =
    (({==}, Unit{}),
     (Equal.trans(U32, U32{w0}, U32{Sd.Word.resize(32n, 32n, w0)}, Re.Number(n, Cd.Word32.k{U32{Sd.Word.resize(32n, 32n, w0)}}),
        Equal.sym(U32, U32{Sd.Word.resize(32n, 32n, w0)}, U32{w0}, Equal.cong(Word(32n), U32, z => U32{z}, Sd.Word.resize(32n, 32n, w0), w0, resize.same(32n, w0))),
        Equal.sym(U32, Re.Number(n, Cd.Word32.k{U32{Sd.Word.resize(32n, 32n, w0)}}), U32{Sd.Word.resize(32n, 32n, w0)}, number.k(n, U32{Sd.Word.resize(32n, 32n, w0)}))),
      Equal.sym(U32, Re.Number(n, Cd.Word32.k{rh}), rh, number.k(n, rh))))
  +rmy : RefMatch(Cd.Const(0, rh), n, m, fp, 0, rh) =
    (Equal.sym(U32, Re.Number(n, Cd.Word32.k{0}), 0, number.k(n, 0)), Equal.sym(U32, Re.Number(n, Cd.Word32.k{rh}), rh, number.k(n, rh)))
  R => k => k(U32{w0})(rh)(rw)(R2 => k2 =>
    k2(xl)(xh)(0)(rh)(compat.const.r(xr, Cd.Word32.k{0}, Cd.Word32.k{rh}, n, m, fp, xl, xh, rmx))(rbx)(Unit{})(rmx)(rmy)(
      +ws => +m2 => +x1 => +x2 => +y1 => +y2 => _ => vx => +vy =>
        +eqx = isval.eq(xr, xl, xh, x1, x2, nax, vx)
        +ex1 = Equal.trans(U32, x1, xl, U32{w0}, K.p2.fst({x1 == xl : U32}, {x2 == xh : U32}, eqx), exl)
        +ey1 = K.p2.fst({y1 == 0 : U32}, {y2 == rh : U32}, vy)
        +ey2 = K.p2.snd({y1 == 0 : U32}, {y2 == rh : U32}, vy)
        +erh : {U32.add(U32.and(x2, y1), y2) == rh : U32} =
          (%Equal.sym(U32, y1, 0, ey1) : {U32.add(U32.and(x2, _), y2) == rh : U32};
           %Equal.sym(U32, y2, rh, ey2) : {U32.add(U32.and(x2, 0), _) == rh : U32};
           %Equal.sym(U32, U32.and(x2, 0), 0, u32.and.zero(x2)) : {U32.add(_, rh) == rh : U32}; u32.zero.add(rh))
        %ex1 : GiveTurn(Ma.Op.tag{}, x1, x2, y1, y2, _, rh, m2)
        %erh : GiveTurn(Ma.Op.tag{}, x1, x2, y1, y2, x1, _, m2)
        give.turn.plain(Ma.Op.tag{}, x1, x2, y1, y2, x1, U32.add(U32.and(x2, y1), y2), m2, ({==}, {==}), V.tag(x1, x2, y1, y2, m2))))

def special.field.budget(s: Nt.Special, i: Nat, +xr: Cd.Ref) -> {Calc.budget(Cd.Special.field(s, i, xr)) == 2n : Nat}:
  match s i:
    case Nt.Special.succ{} _: {==}
    case Nt.Special.wcon{} 0n: {==}
    case Nt.Special.wcon{} 1n+_: {==}
    case Nt.Special.u32{} _: {==}
    case Nt.Special.zero{} _: {==}
    case Nt.Special.wnil{} _: {==}
    case Nt.Special.none{} _: {==}

# Shared runner for the packed branch of Field.put (Test succeeds -> Calc.put -> Go(r))
def field.put.packed(+s0: Nt.Special, +i: Nat, +xr: Cd.Ref, +d: Nat, +r: Cd.Out,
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
  +htest: {BaseTest.eval(BaseTest.kind{}, xl, xh, 0, 64) == True{} : Bool},
  +heq_put: {Cd.Field.put(s0, i, xr, d, r) == Cd.Test(Ma.Op.kind{}, xr, Cd.Packed(), Cd.Out.count(Cd.Load.put(xr, i, d, r)), Cd.Calc.put(Cd.Special.field(s0, i, xr), d, Cd.Go(Cd.Out.count(r), Cd.Load.put(xr, i, d, r)))) : Cd.Out},
  fcr: @+m1: Mm.Buffers -> RefMatch(xr, n, m1, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank), xl, xh) -> CalcReady(Cd.Special.field(s0, i, xr), n, m1, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank), top, w),
  hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  +hb: Bl.Block(Out.xs(Cd.Field.put(s0, i, xr, d, r)), n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, mgs, mxs, mqs)) ->
  PutRes(n, top, two, s, vs, cs, bank, w, d, top, r, Cd.Field.put(s0, i, xr, d, r), 6n, c, m, pc, acc, mgs, mxs, mqs, most):
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +cell = Cd.Load.put(xr, i, d, r)
  +g = Cd.Go(Cd.Out.count(r), cell)
  +cp = Cd.Calc.put(Cd.Special.field(s0, i, xr), d, g)
  +o = Cd.Test(Ma.Op.kind{}, xr, Cd.Packed(), Cd.Out.count(cell), cp)
  +hb0 : Bl.Block(Out.xs(o), n, m, pc, kc) = (%heq_put : Bl.Block(Out.xs(_), n, m, pc, kc); hb)
  +htop = Li.le([d, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (hd, Unit{}), {==})
  +hvs = Li.le([List.length(&2, Nt.Wd, vs), d, top], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.v{0n}, Li.E.v{2n}, (hvs_d, (hd, Unit{})), {==})
  +rmp : RefMatch(Cd.Packed(), n, m, fp, 0, 64) =
    (Equal.sym(U32, Re.Number(n, Cd.Word32.k{0}), 0, number.k(n, 0)), Equal.sym(U32, Re.Number(n, Cd.Word32.k{64}), 64, number.k(n, 64)))
  +ecnt : {Cd.Out.count(o) == U32.inc(Cd.Out.count(cp)) : U32} = out.count.ins(cp, Cd.Instr{Ma.Op.kind{}, xr, Cd.Packed(), 0, Cd.Far(Cd.Out.count(cell), cp)})
  +epc1 : {U32.add(pc, 4) == JumpTarget(pc, Cd.Out.count(o), Cd.Out.count(cp)) : U32} =
    (%Equal.sym(U32, Cd.Out.count(o), U32.inc(Cd.Out.count(cp)), ecnt) : {U32.add(pc, 4) == JumpTarget(pc, _, Cd.Out.count(cp)) : U32};
     jump.inc.self(pc, Cd.Out.count(cp)))
  +j1 : JumpRes(n, top, two, s, vs, cs, bank, JumpTarget(pc, Cd.Out.count(o), Cd.Out.count(cp)), 2n, c, m, acc, mgs, mxs, mqs, most) =
    (%epc1 : JumpRes(n, top, two, s, vs, cs, bank, _, 2n, c, m, acc, mgs, mxs, mqs, most);
     test.step(TestOp{BaseTest.kind{}, False{}}, xr, Cd.Packed(), Cd.Out.count(cell), cp, True{}, n, top, two, s, vs, cs, bank, xl, xh, 0, 64, c, m, pc, kc, acc, mgs, mxs, mqs, most,
       hgs, hvs, htop, hsp, htest, nax, Unit{}, compat.const.r(xr, Cd.Word32.k{0}, Cd.Word32.k{64}, n, m, fp, xl, xh, rmx), rbx, Unit{}, rmx, rmp, hi, hb0, at))
  +ec_sp = special.field.budget(s0, i, xr)
  +res : PutRes(n, top, two, s, vs, cs, bank, w, d, top, r, o, 6n, c, m, pc, acc, mgs, mxs, mqs, most) =
    jump.then.put(n, top, two, s, vs, cs, bank, w, d, top, cp, r, o, 2n, 4n, c, m, pc, acc, mgs, mxs, mqs, most, K.le.refl(top), j1,
      +k1 => +m1 => s3_1 => s1_1 => sr_1 => kb_1 => hi1 => at1 =>
        +hb_o1 = Bl.block.same3(Out.xs(o), n, m, m1, pc, kc, s3_1, hb0)
        +hb_c1 : Bl.Block(Con{Cd.Instr{Ma.Op.kind{}, xr, Cd.Packed(), 0, Cd.Far(Cd.Out.count(cell), cp)}, Out.xs(cp)}, n, m1, pc, kc) =
          (%out.xs.ins(cp, Cd.Instr{Ma.Op.kind{}, xr, Cd.Packed(), 0, Cd.Far(Cd.Out.count(cell), cp)}) : Bl.Block(_, n, m1, pc, kc); hb_o1)
        +kc1 = U32.add(kc, Bl.Mode.consts(Cd.Ref.mode(xr, U32.sub(kc, pc)), Cd.Ref.mode(Cd.Packed(), U32.add(U32.sub(kc, pc), Cd.Mode.size(Cd.Ref.mode(xr, U32.sub(kc, pc)))))))
        +pc1 = JumpTarget(pc, Cd.Out.count(o), Cd.Out.count(cp))
        +hb_cp1 : Bl.Block(Out.xs(cp), n, m1, pc1, kc1) =
          (%epc1 : Bl.Block(Out.xs(cp), n, m1, _, kc1); block.ins.tail(Ma.Op.kind{}, xr, Cd.Packed(), 0, Cd.Far(Cd.Out.count(cell), cp), cp, n, m1, pc, kc, hb_c1))
        +rmx1 = ref.match.keep_below(xr, n, m, m1, fp, top, xl, xh, s1_1, sr_1, kb_1, rbx, rmx)
        +p_cp : PutRes(n, top, two, s, vs, cs, bank, w, d, top, g, cp, 2n, Md.Steps(k1, c, most), m1, pc1, acc, mgs, mxs, mqs, most) =
          (%ec_sp : PutRes(n, top, two, s, vs, cs, bank, w, d, top, g, cp, _, Md.Steps(k1, c, most), m1, pc1, acc, mgs, mxs, mqs, most);
           calc.put(Cd.Special.field(s0, i, xr), d, g, n, top, two, s, vs, cs, bank, w, Md.Steps(k1, c, most), m1, pc1, kc1, acc, mgs, mxs, mqs, most, hgs, hvs_d, hd, hsp, fcr(m1)(rmx1), hi1, hb_cp1, at1))
        put.then.jump(n, top, two, s, vs, cs, bank, w, d, top, g, r, cp, 2n, 2n, Md.Steps(k1, c, most), m1, pc1, kc1, acc, mgs, mxs, mqs, most,
          hd, K.le.refl(top), hb_cp1,
          peel.trans(cp, g, r, peel.calc(Cd.Special.field(s0, i, xr), d, g), peel.trans(g, cell, r, peel.go(Cd.Out.count(r), cell), peel.load(xr, i, d, r))),
          p_cp,
          +k2 => +m2 => +kc2 => hi2 => hbg2 => at2 =>
            %jump.trans(pc1, Cd.Out.count(cp), Cd.Out.count(g), Cd.Out.count(r)) : JumpRes(n, top, two, s, vs, cs, bank, _, 2n, Md.Steps(k2, Md.Steps(k1, c, most), most), m2, acc, mgs, mxs, mqs, most)
            go.step(Cd.Out.count(r), cell, n, top, two, s, vs, cs, bank, Md.Steps(k2, Md.Steps(k1, c, most), most), m2, JumpTarget(pc1, Cd.Out.count(cp), Cd.Out.count(g)), kc2, acc, mgs, mxs, mqs, most, hgs, hvs, htop, hsp, hi2, hbg2, at2)))
  %Equal.sym(Cd.Out, Cd.Field.put(s0, i, xr, d, r), o, heq_put) : PutRes(n, top, two, s, vs, cs, bank, w, d, top, r, _, 6n, c, m, pc, acc, mgs, mxs, mqs, most)
  res

def field.put.ptr.load(+xr: Cd.Ref, +i: Nat, +d: Nat, +r: Cd.Out, +pc_cell: U32,
  +n: Re.Nums, +top: Nat, +two: U32,
  +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +oks: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +xw: Nt.Wd, +w: Nt.Wd, +xl: U32, +xh: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +acc: U32,
  +mgs: List<&2, Maybe<&2, Nat>>, +mxs: Md.Bytes(), +mqs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, gs), 8n),
  +hvs_d: Li.Le(List.length(&2, Nt.Wd, vs), d),
  +hd: Li.Le(1n+d, top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +nax: NotAny(xr), +rbx: RefBound(xr, top),
  rmx: RefMatch(xr, n, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank), xl, xh),
  rx: Re.Is(n, xw, xl, xh),
  hl: {Nt.Mem.load(ws, pg, xw, i) == Some{w} : Maybe<&2, Nt.Wd>},
  hi: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, m),
  pl: Sigma<&2, &2, U32, kc_c => Bl.Block(Out.xs(Cd.Load.put(xr, i, d, r)), n, m, pc_cell, kc_c)>,
  at: Aw.At(c, m, pc_cell, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, mgs, mxs, mqs)) ->
  PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Load.put(xr, i, d, r), 2n, c, m, pc_cell, acc, mgs, mxs, mqs, most):
  (+kc_c, hb_c) = pl
  load.put(xr, i, d, r, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, xw, w, xl, xh, c, m, pc_cell, kc_c, acc, mgs, mxs, mqs, most,
    hgs, hvs_d, hd, hsp, nax, rbx, rmx, rx, hl, hi, hb_c, at)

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
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +nax: NotAny(xr), +rbx: RefBound(xr, top),
  +rmx: RefMatch(xr, n, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank), xl, xh),
  +rx: Re.Is(n, Nt.Wd.ptr{Nt.Cell.ctor{k0, cm}, dd, a, u}, xl, xh),
  +hl: {Nt.Mem.load(ws, pg, Nt.Wd.ptr{Nt.Cell.ctor{k0, cm}, dd, a, u}, i) == Some{w} : Maybe<&2, Nt.Wd>},
  +heq_put: {Cd.Field.put(s0, i, xr, d, r) == Cd.Test(Ma.Op.kind{}, xr, Cd.Packed(), Cd.Out.count(Cd.Load.put(xr, i, d, r)), Cd.Calc.put(Cd.Special.field(s0, i, xr), d, Cd.Go(Cd.Out.count(r), Cd.Load.put(xr, i, d, r)))) : Cd.Out},
  hi: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, m),
  +hb: Bl.Block(Out.xs(Cd.Field.put(s0, i, xr, d, r)), n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, mgs, mxs, mqs)) ->
  PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Field.put(s0, i, xr, d, r), 6n, c, m, pc, acc, mgs, mxs, mqs, most):
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +cell = Cd.Load.put(xr, i, d, r)
  +g = Cd.Go(Cd.Out.count(r), cell)
  +cp = Cd.Calc.put(Cd.Special.field(s0, i, xr), d, g)
  +o = Cd.Test(Ma.Op.kind{}, xr, Cd.Packed(), Cd.Out.count(cell), cp)
  +hb0 : Bl.Block(Out.xs(o), n, m, pc, kc) = (%heq_put : Bl.Block(Out.xs(_), n, m, pc, kc); hb)
  +htop = Li.le([d, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (hd, Unit{}), {==})
  +hvs = Li.le([List.length(&2, Nt.Wd, vs), d, top], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.v{0n}, Li.E.v{2n}, (hvs_d, (hd, Unit{})), {==})
  +rmp : RefMatch(Cd.Packed(), n, m, fp, 0, 64) =
    (Equal.sym(U32, Re.Number(n, Cd.Word32.k{0}), 0, number.k(n, 0)), Equal.sym(U32, Re.Number(n, Cd.Word32.k{64}), 64, number.k(n, 64)))
  +j1 = test.step(TestOp{BaseTest.kind{}, False{}}, xr, Cd.Packed(), Cd.Out.count(cell), cp, False{}, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, xl, xh, 0, 64, c, m, pc, kc, acc, mgs, mxs, mqs, most,
    hgs, hvs, htop, hsp, ctor.ptr.not_packed(n, k0, cm, dd, a, u, xl, xh, rx), nax, Unit{}, compat.const.r(xr, Cd.Word32.k{0}, Cd.Word32.k{64}, n, m, fp, xl, xh, rmx), rbx, Unit{}, rmx, rmp, hi, hb0, at)
  +res4 : PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, o, 4n, c, m, pc, acc, mgs, mxs, mqs, most) =
    jump.then.put(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, cell, r, o, 2n, 2n, c, m, pc, acc, mgs, mxs, mqs, most, K.le.refl(top), j1,
      +k1 => +m1 => s3_1 => s1_1 => sr_1 => kb_1 => hi1 => at1 =>
        peel_cell = peel.trans(o, cp, cell, peel.test(Ma.Op.kind{}, xr, Cd.Packed(), Cd.Out.count(cell), cp),
          peel.trans(cp, g, cell, peel.calc(Cd.Special.field(s0, i, xr), d, g), peel.go(Cd.Out.count(r), cell)))
        +pl = peel_cell(n)(m1)(pc)(kc)(Bl.block.same3(Out.xs(o), n, m, m1, pc, kc, s3_1, hb0))
        +rmx1 = ref.match.keep_below(xr, n, m, m1, fp, top, xl, xh, s1_1, sr_1, kb_1, rbx, rmx)
        field.put.ptr.load(xr, i, d, r, JumpTarget(pc, Cd.Out.count(o), Cd.Out.count(cell)), n, top, two, ws, gs, pg, cap, oks, vs, cs, bank,
          Nt.Wd.ptr{Nt.Cell.ctor{k0, cm}, dd, a, u}, w, xl, xh, Md.Steps(k1, c, most), m1, acc, mgs, mxs, mqs, most,
          hgs, hvs_d, hd, hsp, nax, rbx, rmx1, rx, hl, hi1, pl, at1))
  %Equal.sym(Cd.Out, Cd.Field.put(s0, i, xr, d, r), o, heq_put) : PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, _, 6n, c, m, pc, acc, mgs, mxs, mqs, most)
  put.weaken(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, o, 4n, 6n, c, m, pc, acc, mgs, mxs, mqs, most, {==}, res4)


# Top-level Field.put (Goal #3b)
# ------------------------------

def field.if.true(ok: Bool, +ws: List<&2, Nt.Wd>, +pg: Nat, +xw: Nt.Wd, +i: Nat, +w: Nt.Wd,
  h: {Nt.Exp.field.if(ok, ws, pg, xw, i) == Some{w} : Maybe<&2, Nt.Wd>}) -> {ok == True{} : Bool}:
  match ok h:
    case True{} _:
      {==}
    case False{} h0:
      K.none.some(Nt.Wd, {False{} == True{} : Bool}, w, h0)

def field.put.ptr.case(sp0: Nt.Special, +i: Nat, +xr: Cd.Ref, +d: Nat, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32,
  +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +oks: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +k0: Re.Bs(), +cm: Nat, +dd: Bool, +a: Nat, +u: Bool, +w: Nt.Wd, +xl: U32, +xh: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +mgs: List<&2, Maybe<&2, Nat>>, +mxs: Md.Bytes(), +mqs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, gs), 8n),
  +hvs_d: Li.Le(List.length(&2, Nt.Wd, vs), d),
  +hd: Li.Le(1n+d, top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +nax: NotAny(xr), +rbx: RefBound(xr, top),
  rmx: RefMatch(xr, n, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank), xl, xh),
  rx: Re.Is(n, Nt.Wd.ptr{Nt.Cell.ctor{k0, cm}, dd, a, u}, xl, xh),
  hl: {Nt.Mem.load(ws, pg, Nt.Wd.ptr{Nt.Cell.ctor{k0, cm}, dd, a, u}, i) == Some{w} : Maybe<&2, Nt.Wd>},
  hi: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, m),
  hb: Bl.Block(Out.xs(Cd.Field.put(sp0, i, xr, d, r)), n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, mgs, mxs, mqs)) ->
  PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Field.put(sp0, i, xr, d, r), 6n, c, m, pc, acc, mgs, mxs, mqs, most):
  match sp0 hb:
    case Nt.Special.none{} hb0:
      put.weaken(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Load.put(xr, i, d, r), 2n, 6n, c, m, pc, acc, mgs, mxs, mqs, most, {==},
        load.put(xr, i, d, r, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, Nt.Wd.ptr{Nt.Cell.ctor{k0, cm}, dd, a, u}, w, xl, xh, c, m, pc, kc, acc, mgs, mxs, mqs, most,
          hgs, hvs_d, hd, hsp, nax, rbx, rmx, rx, hl, hi, hb0, at))
    case Nt.Special.zero{} hb0:
      field.put.ptr.sp(Nt.Special.zero{}, i, xr, d, r, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, k0, cm, dd, a, u, w, xl, xh, c, m, pc, kc, acc, mgs, mxs, mqs, most,
        hgs, hvs_d, hd, hsp, nax, rbx, rmx, rx, hl, {==}, hi, hb0, at)
    case Nt.Special.succ{} hb0:
      field.put.ptr.sp(Nt.Special.succ{}, i, xr, d, r, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, k0, cm, dd, a, u, w, xl, xh, c, m, pc, kc, acc, mgs, mxs, mqs, most,
        hgs, hvs_d, hd, hsp, nax, rbx, rmx, rx, hl, {==}, hi, hb0, at)
    case Nt.Special.wnil{} hb0:
      field.put.ptr.sp(Nt.Special.wnil{}, i, xr, d, r, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, k0, cm, dd, a, u, w, xl, xh, c, m, pc, kc, acc, mgs, mxs, mqs, most,
        hgs, hvs_d, hd, hsp, nax, rbx, rmx, rx, hl, {==}, hi, hb0, at)
    case Nt.Special.wcon{} hb0:
      field.put.ptr.sp(Nt.Special.wcon{}, i, xr, d, r, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, k0, cm, dd, a, u, w, xl, xh, c, m, pc, kc, acc, mgs, mxs, mqs, most,
        hgs, hvs_d, hd, hsp, nax, rbx, rmx, rx, hl, {==}, hi, hb0, at)
    case Nt.Special.u32{} hb0:
      field.put.ptr.sp(Nt.Special.u32{}, i, xr, d, r, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, k0, cm, dd, a, u, w, xl, xh, c, m, pc, kc, acc, mgs, mxs, mqs, most,
        hgs, hvs_d, hd, hsp, nax, rbx, rmx, rx, hl, {==}, hi, hb0, at)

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
      (_, +ehi) = r1
      +ew = K.some.inj(Nt.Wd, Nt.Wd.nat{p}, w, hf0)
      +fp = Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)
      +exh : {xh == Wo.High(Wo.Kind.nat(), 16) : U32} =
        Equal.trans(U32, xh, Re.Number(n, Cd.Word32.k{Wo.High(Wo.Kind.nat(), 16)}), Wo.High(Wo.Kind.nat(), 16), ehi, number.k(n, Wo.High(Wo.Kind.nat(), 16)))
      +htest : {BaseTest.eval(BaseTest.kind{}, xl, xh, 0, 64) == True{} : Bool} =
        (%Equal.sym(U32, xh, Wo.High(Wo.Kind.nat(), 16), exh) : {BaseTest.eval(BaseTest.kind{}, xl, _, 0, 64) == True{} : Bool}; {==})
      +hb1 : Bl.Block(Out.xs(Cd.Field.put(Nt.Special.succ{}, 0n, xr, d, r)), n, m, pc, kc) =
        (%Equal.sym(Re.Bs(), Nt.Name.succ(), k, ek) : Bl.Block(Out.xs(Cd.Field.put(Nt.Special.of(_), 0n, xr, d, r)), n, m, pc, kc); hb0)
      %ek : PutRes(n, top, two, s, vs, cs, bank, w, d, top, r, Cd.Field.put(Nt.Special.of(_), 0n, xr, d, r), 6n, c, m, pc, acc, mgs, mxs, mqs, most)
      %ew : PutRes(n, top, two, s, vs, cs, bank, _, d, top, r, Cd.Field.put(Nt.Special.succ{}, 0n, xr, d, r), 6n, c, m, pc, acc, mgs, mxs, mqs, most)
      field.put.packed(Nt.Special.succ{}, 0n, xr, d, r, n, top, two, s, vs, cs, bank, Nt.Wd.nat{p}, xl, xh, c, m, pc, kc, acc, mgs, mxs, mqs, most,
        hgs, hvs_d, hd, hsp, nax, rbx, rmx, htest, {==},
        +m1 => rmx1 => special.field.succ(p, xr, n, m1, fp, top, xl, xh, nax, rbx, rmx1, rx), hi, hb1, at)
    case 1n++j hf0 _:
      K.none.some(Nt.Wd, PutRes(n, top, two, s, vs, cs, bank, w, d, top, r, Cd.Field.put(Nt.Special.of(k), 1n+j, xr, d, r), 6n, c, m, pc, acc, mgs, mxs, mqs, most), w, hf0)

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
      +htest : {BaseTest.eval(BaseTest.kind{}, xl, xh, 0, 64) == True{} : Bool} =
        (%Equal.sym(U32, xh, Wo.High(Wo.Kind.word(1n+p), 16), exh) : {BaseTest.eval(BaseTest.kind{}, xl, _, 0, 64) == True{} : Bool};
         word.kind.lt64(p, hle32))
      +hb1 : Bl.Block(Out.xs(Cd.Field.put(Nt.Special.wcon{}, 0n, xr, d, r)), n, m, pc, kc) =
        (%Equal.sym(Re.Bs(), Pg.Program.name.wcon(), k, ek) : Bl.Block(Out.xs(Cd.Field.put(Nt.Special.of(_), 0n, xr, d, r)), n, m, pc, kc); hb0)
      %ek : PutRes(n, top, two, s, vs, cs, bank, w, d, top, r, Cd.Field.put(Nt.Special.of(_), 0n, xr, d, r), 6n, c, m, pc, acc, mgs, mxs, mqs, most)
      %ew : PutRes(n, top, two, s, vs, cs, bank, _, d, top, r, Cd.Field.put(Nt.Special.wcon{}, 0n, xr, d, r), 6n, c, m, pc, acc, mgs, mxs, mqs, most)
      field.put.packed(Nt.Special.wcon{}, 0n, xr, d, r, n, top, two, s, vs, cs, bank, Nt.Wd.ctor{Nt.Name.bool(b)}, xl, xh, c, m, pc, kc, acc, mgs, mxs, mqs, most,
        hgs, hvs_d, hd, hsp, nax, rbx, rmx, htest, {==},
        +m1 => rmx1 => special.field.wcon0(p, b, t, xr, n, m1, fp, top, xl, xh, hbool, nax, rbx, rmx1, rx), hi, hb1, at)
    case 1n hf0 hb0:
      (hok, r1) = rx
      (hfit, _) = hok
      (_, +ehi) = r1
      +ew = K.some.inj(Nt.Wd, Nt.Wd.word{p, t}, w, hf0)
      +fp = Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)
      +hle32 = Rf.op.fit.true(Nat.is_le(1n+p, 32n), Nt.Wd.word{1n+p, WCon{b, t}}, Nt.Wd.word{1n+p, WCon{b, t}}, hfit)
      +exh : {xh == Wo.High(Wo.Kind.word(1n+p), 16) : U32} =
        Equal.trans(U32, xh, Re.Number(n, Cd.Word32.k{Wo.High(Wo.Kind.word(1n+p), 16)}), Wo.High(Wo.Kind.word(1n+p), 16), ehi, number.k(n, Wo.High(Wo.Kind.word(1n+p), 16)))
      +htest : {BaseTest.eval(BaseTest.kind{}, xl, xh, 0, 64) == True{} : Bool} =
        (%Equal.sym(U32, xh, Wo.High(Wo.Kind.word(1n+p), 16), exh) : {BaseTest.eval(BaseTest.kind{}, xl, _, 0, 64) == True{} : Bool};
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
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs_d: Li.Le(List.length(&2, Nt.Wd, vs), d),
  +hd: Li.Le(1n+d, top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +nax: NotAny(xr), +rbx: RefBound(xr, top),
  +rmx: RefMatch(xr, n, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank), xl, xh),
  +rx: Re.Is(n, Nt.Wd.u32{w0}, xl, xh),
  +ek: {Nt.Name.u32() == k : Re.Bs()},
  hf: {Nt.Wd.part(Nt.Wd.u32{w0}, i) == Some{w} : Maybe<&2, Nt.Wd>},
  hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  hb: Bl.Block(Out.xs(Cd.Field.put(Nt.Special.of(k), i, xr, d, r)), n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, mgs, mxs, mqs)) ->
  PutRes(n, top, two, s, vs, cs, bank, w, d, top, r, Cd.Field.put(Nt.Special.of(k), i, xr, d, r), 6n, c, m, pc, acc, mgs, mxs, mqs, most):
  match i hf hb:
    case 0n hf0 hb0:
      (_, r1) = rx
      (_, +ehi) = r1
      +ew = K.some.inj(Nt.Wd, Nt.Wd.word{32n, w0}, w, hf0)
      +fp = Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)
      +exh : {xh == Wo.High(Wo.Kind.u32(), 16) : U32} =
        Equal.trans(U32, xh, Re.Number(n, Cd.Word32.k{Wo.High(Wo.Kind.u32(), 16)}), Wo.High(Wo.Kind.u32(), 16), ehi, number.k(n, Wo.High(Wo.Kind.u32(), 16)))
      +htest : {BaseTest.eval(BaseTest.kind{}, xl, xh, 0, 64) == True{} : Bool} =
        (%Equal.sym(U32, xh, Wo.High(Wo.Kind.u32(), 16), exh) : {BaseTest.eval(BaseTest.kind{}, xl, _, 0, 64) == True{} : Bool}; {==})
      +hb1 : Bl.Block(Out.xs(Cd.Field.put(Nt.Special.u32{}, 0n, xr, d, r)), n, m, pc, kc) =
        (%Equal.sym(Re.Bs(), Nt.Name.u32(), k, ek) : Bl.Block(Out.xs(Cd.Field.put(Nt.Special.of(_), 0n, xr, d, r)), n, m, pc, kc); hb0)
      %ek : PutRes(n, top, two, s, vs, cs, bank, w, d, top, r, Cd.Field.put(Nt.Special.of(_), 0n, xr, d, r), 6n, c, m, pc, acc, mgs, mxs, mqs, most)
      %ew : PutRes(n, top, two, s, vs, cs, bank, _, d, top, r, Cd.Field.put(Nt.Special.u32{}, 0n, xr, d, r), 6n, c, m, pc, acc, mgs, mxs, mqs, most)
      field.put.packed(Nt.Special.u32{}, 0n, xr, d, r, n, top, two, s, vs, cs, bank, Nt.Wd.word{32n, w0}, xl, xh, c, m, pc, kc, acc, mgs, mxs, mqs, most,
        hgs, hvs_d, hd, hsp, nax, rbx, rmx, htest, {==},
        +m1 => rmx1 => special.field.u32(w0, xr, n, m1, fp, top, xl, xh, nax, rbx, rmx1, rx), hi, hb1, at)
    case 1n++j hf0 _:
      K.none.some(Nt.Wd, PutRes(n, top, two, s, vs, cs, bank, w, d, top, r, Cd.Field.put(Nt.Special.of(k), 1n+j, xr, d, r), 6n, c, m, pc, acc, mgs, mxs, mqs, most), w, hf0)

def field.put.of(+k: Re.Bs(), +i: Nat, +xr: Cd.Ref, +d: Nat, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32,
  +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +oks: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  xw: Nt.Wd, +w: Nt.Wd, +xl: U32, +xh: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +mgs: List<&2, Maybe<&2, Nat>>, +mxs: Md.Bytes(), +mqs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, gs), 8n),
  +hvs_d: Li.Le(List.length(&2, Nt.Wd, vs), d),
  +hd: Li.Le(1n+d, top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hbool: Ln.Bools(Nums.ls(n)),
  +nax: NotAny(xr), +rbx: RefBound(xr, top),
  rmx: RefMatch(xr, n, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank), xl, xh),
  rx: Re.Is(n, xw, xl, xh),
  hlab: {Nt.Label.is(Nt.Wd.label(xw), k) == True{} : Bool},
  hf: {Nt.Exp.field.if(True{}, ws, pg, xw, i) == Some{w} : Maybe<&2, Nt.Wd>},
  hi: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, m),
  hb: Bl.Block(Out.xs(Cd.Field.put(Nt.Special.of(k), i, xr, d, r)), n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, mgs, mxs, mqs)) ->
  PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Field.put(Nt.Special.of(k), i, xr, d, r), 6n, c, m, pc, acc, mgs, mxs, mqs, most):
  match xw rx hlab hf:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k0, +cm}, +dd, +a, +u} rx0 _ hf0:
      field.put.ptr.case(Nt.Special.of(k), i, xr, d, r, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, k0, cm, dd, a, u, w, xl, xh, c, m, pc, kc, acc, mgs, mxs, mqs, most,
        hgs, hvs_d, hd, hsp, nax, rbx, rmx, rx0, hf0, hi, hb, at)
    case Nt.Wd.ptr{Nt.Cell.pair{_}, _, _, _} _ hlab0 _:
      K.ff(PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Field.put(Nt.Special.of(k), i, xr, d, r), 6n, c, m, pc, acc, mgs, mxs, mqs, most), hlab0)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _, _} _ hlab0 _:
      K.ff(PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Field.put(Nt.Special.of(k), i, xr, d, r), 6n, c, m, pc, acc, mgs, mxs, mqs, most), hlab0)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _, _} _ hlab0 _:
      K.ff(PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Field.put(Nt.Special.of(k), i, xr, d, r), 6n, c, m, pc, acc, mgs, mxs, mqs, most), hlab0)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _, _} _ hlab0 _:
      K.ff(PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Field.put(Nt.Special.of(k), i, xr, d, r), 6n, c, m, pc, acc, mgs, mxs, mqs, most), hlab0)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _, _} _ hlab0 _:
      K.ff(PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Field.put(Nt.Special.of(k), i, xr, d, r), 6n, c, m, pc, acc, mgs, mxs, mqs, most), hlab0)
    case Nt.Wd.nat{0n} _ _ hf0:
      K.none.some(Nt.Wd, PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Field.put(Nt.Special.of(k), i, xr, d, r), 6n, c, m, pc, acc, mgs, mxs, mqs, most), w, hf0)
    case Nt.Wd.nat{1n++p} rx0 hlab0 hf0:
      field.put.nat(k, i, p, xr, d, r, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, xl, xh, c, m, pc, kc, acc, mgs, mxs, mqs, most,
        hgs, hvs_d, hd, hsp, nax, rbx, rmx, rx0, label.is.eq(Nt.Name.succ(), k, hlab0), hf0, hi, hb, at)
    case Nt.Wd.word{0n, _} _ _ hf0:
      K.none.some(Nt.Wd, PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Field.put(Nt.Special.of(k), i, xr, d, r), 6n, c, m, pc, acc, mgs, mxs, mqs, most), w, hf0)
    case Nt.Wd.word{1n++p, WCon{+b, +t}} rx0 hlab0 hf0:
      field.put.wcon(k, i, p, b, t, xr, d, r, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, xl, xh, c, m, pc, kc, acc, mgs, mxs, mqs, most,
        hgs, hvs_d, hd, hsp, hbool, nax, rbx, rmx, rx0, label.is.eq(Pg.Program.name.wcon(), k, hlab0), hf0, hi, hb, at)
    case Nt.Wd.u32{+w0} rx0 hlab0 hf0:
      field.put.u32(k, i, w0, xr, d, r, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, xl, xh, c, m, pc, kc, acc, mgs, mxs, mqs, most,
        hgs, hvs_d, hd, hsp, nax, rbx, rmx, rx0, label.is.eq(Nt.Name.u32(), k, hlab0), hf0, hi, hb, at)
    case Nt.Wd.ctor{_} _ _ hf0:
      K.none.some(Nt.Wd, PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Field.put(Nt.Special.of(k), i, xr, d, r), 6n, c, m, pc, acc, mgs, mxs, mqs, most), w, hf0)
    case Nt.Wd.odd{_} _ _ hf0:
      K.none.some(Nt.Wd, PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Field.put(Nt.Special.of(k), i, xr, d, r), 6n, c, m, pc, acc, mgs, mxs, mqs, most), w, hf0)
    case Nt.Wd.lab{_} _ _ hf0:
      K.none.some(Nt.Wd, PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Field.put(Nt.Special.of(k), i, xr, d, r), 6n, c, m, pc, acc, mgs, mxs, mqs, most), w, hf0)
    case Nt.Wd.rfl{} _ _ hf0:
      K.none.some(Nt.Wd, PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Field.put(Nt.Special.of(k), i, xr, d, r), 6n, c, m, pc, acc, mgs, mxs, mqs, most), w, hf0)
    case Nt.Wd.opq{} _ _ hf0:
      K.none.some(Nt.Wd, PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Field.put(Nt.Special.of(k), i, xr, d, r), 6n, c, m, pc, acc, mgs, mxs, mqs, most), w, hf0)
    case Nt.Wd.nil{} _ _ hf0:
      K.none.some(Nt.Wd, PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Field.put(Nt.Special.of(k), i, xr, d, r), 6n, c, m, pc, acc, mgs, mxs, mqs, most), w, hf0)
    case Nt.Wd.fun{_} _ _ hf0:
      K.none.some(Nt.Wd, PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Field.put(Nt.Special.of(k), i, xr, d, r), 6n, c, m, pc, acc, mgs, mxs, mqs, most), w, hf0)
    case Nt.Wd.exp{_} _ _ hf0:
      K.none.some(Nt.Wd, PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Field.put(Nt.Special.of(k), i, xr, d, r), 6n, c, m, pc, acc, mgs, mxs, mqs, most), w, hf0)
    case Nt.Wd.none{} _ _ hf0:
      K.none.some(Nt.Wd, PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Field.put(Nt.Special.of(k), i, xr, d, r), 6n, c, m, pc, acc, mgs, mxs, mqs, most), w, hf0)
    case Nt.Wd.hdr{_, _} _ _ hf0:
      K.none.some(Nt.Wd, PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Field.put(Nt.Special.of(k), i, xr, d, r), 6n, c, m, pc, acc, mgs, mxs, mqs, most), w, hf0)
    case Nt.Wd.fwd{_} _ _ hf0:
      K.none.some(Nt.Wd, PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Field.put(Nt.Special.of(k), i, xr, d, r), 6n, c, m, pc, acc, mgs, mxs, mqs, most), w, hf0)
    case Nt.Wd.adr{_} _ _ hf0:
      K.none.some(Nt.Wd, PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Field.put(Nt.Special.of(k), i, xr, d, r), 6n, c, m, pc, acc, mgs, mxs, mqs, most), w, hf0)
    case Nt.Wd.num{_} _ _ hf0:
      K.none.some(Nt.Wd, PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Field.put(Nt.Special.of(k), i, xr, d, r), 6n, c, m, pc, acc, mgs, mxs, mqs, most), w, hf0)
    case Nt.Wd.arr{_, _, _, _} _ _ hf0:
      K.none.some(Nt.Wd, PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Field.put(Nt.Special.of(k), i, xr, d, r), 6n, c, m, pc, acc, mgs, mxs, mqs, most), w, hf0)
    case Nt.Wd.flat{_, _} _ _ hf0:
      K.none.some(Nt.Wd, PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Field.put(Nt.Special.of(k), i, xr, d, r), 6n, c, m, pc, acc, mgs, mxs, mqs, most), w, hf0)
    case Nt.Wd.slot{_, _} _ _ hf0:
      K.none.some(Nt.Wd, PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Field.put(Nt.Special.of(k), i, xr, d, r), 6n, c, m, pc, acc, mgs, mxs, mqs, most), w, hf0)
    case Nt.Wd.raw{_} _ _ hf0:
      K.none.some(Nt.Wd, PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Field.put(Nt.Special.of(k), i, xr, d, r), 6n, c, m, pc, acc, mgs, mxs, mqs, most), w, hf0)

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
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hbool: Ln.Bools(Nums.ls(n)),
  +nax: NotAny(xr), +rbx: RefBound(xr, top),
  rmx: RefMatch(xr, n, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank), xl, xh),
  rx: Re.Is(n, xw, xl, xh),
  +hf: {Nt.Exp.field.run(ws, pg, k, Some{xw}, i) == Some{w} : Maybe<&2, Nt.Wd>},
  hi: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, m),
  hb: Bl.Block(Out.xs(Cd.Field.put(Nt.Special.of(k), i, xr, d, r)), n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, mgs, mxs, mqs)) ->
  PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Field.put(Nt.Special.of(k), i, xr, d, r), 6n, c, m, pc, acc, mgs, mxs, mqs, most):
  +ok = Nt.Label.is(Nt.Wd.label(xw), k) && Nat.is_lt(i, Nt.Wd.count(xw))
  +hok = field.if.true(ok, ws, pg, xw, i, w, hf)
  +hlab = K.and.l(Nt.Label.is(Nt.Wd.label(xw), k), Nat.is_lt(i, Nt.Wd.count(xw)), hok)
  +hf_t : {Nt.Exp.field.if(True{}, ws, pg, xw, i) == Some{w} : Maybe<&2, Nt.Wd>} =
    (%hok : {Nt.Exp.field.if(_, ws, pg, xw, i) == Some{w} : Maybe<&2, Nt.Wd>}; hf)
  field.put.of(k, i, xr, d, r, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, xw, w, xl, xh, c, m, pc, kc, acc, mgs, mxs, mqs, most,
    hgs, hvs_d, hd, hsp, hbool, nax, rbx, rmx, rx, hlab, hf_t, hi, hb, at)

# Exp.byte (Ma.Op.byte)
# ---------------------

def add.shift8(x: Nat, +p: Nat) -> {Nat.add(x, 8n+p) == Nat.add(8n+x, p) : Nat}:
  match x:
    case 0n:
      {==}
    case 1n+q:
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(q, 8n+p), Nat.add(8n+q, p), add.shift8(q, p))

def Place.a(p: Nt.Place) -> Nat:
  match p:
    case Nt.Place{a, _}:
      a

def Place.rem(p: Nt.Place) -> Nat:
  match p:
    case Nt.Place{_, rem}:
      rem

def place.of.spec(off: Nat, +b: Nat) ->
  K.P2({Nat.is_lt(Place.rem(Nt.Place.of(off, b)), 8n) == True{} : Bool},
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
      (K.p2.fst({Nat.is_lt(Place.rem(p0), 8n) == True{} : Bool}, {Nat.add(Q.times2(3n, 1n+b), p) == Nat.add(Q.times2(3n, Place.a(p0)), Place.rem(p0)) : Nat}, ih),
       Equal.trans(Nat, Nat.add(Q.times2(3n, b), 8n+p), Nat.add(Q.times2(3n, 1n+b), p), Nat.add(Q.times2(3n, Place.a(p0)), Place.rem(p0)),
         add.shift8(Q.times2(3n, b), p),
         K.p2.snd({Nat.is_lt(Place.rem(p0), 8n) == True{} : Bool}, {Nat.add(Q.times2(3n, 1n+b), p) == Nat.add(Q.times2(3n, Place.a(p0)), Place.rem(p0)) : Nat}, ih)))

def shr2.cat(x: U32) -> {O.Right(x, 2n) == U32{Wd.cat(30n, 2n, Sd.Word.high(2n, 30n, Me.Word.of(x)), Word.zero(2n))} : U32}:
  match x:
    case U32{WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, WCon{+b7, WCon{+b8, WCon{+b9, WCon{+b10, WCon{+b11, WCon{+b12, WCon{+b13, WCon{+b14, WCon{+b15, WCon{+b16, WCon{+b17, WCon{+b18, WCon{+b19, WCon{+b20, WCon{+b21, WCon{+b22, WCon{+b23, WCon{+b24, WCon{+b25, WCon{+b26, WCon{+b27, WCon{+b28, WCon{+b29, WCon{+b30, WCon{+b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def and31.cat(+lo5: Word(5n), +hi27: Word(27n)) ->
  {U32.and(U32{Wd.cat(5n, 27n, lo5, hi27)}, 31) == U32{Wd.cat(5n, 27n, lo5, Word.zero(27n))} : U32}:
  Equal.cong(Word(32n), U32, w => U32{w},
    Word.and(32n, Wd.cat(5n, 27n, lo5, hi27), Wd.cat(5n, 27n, Wd.ones(5n), Word.zero(27n))),
    Wd.cat(5n, 27n, lo5, Word.zero(27n)),
    Equal.trans(Word(32n),
      Word.and(32n, Wd.cat(5n, 27n, lo5, hi27), Wd.cat(5n, 27n, Wd.ones(5n), Word.zero(27n))),
      Wd.cat(5n, 27n, Word.and(5n, lo5, Wd.ones(5n)), Word.and(27n, hi27, Word.zero(27n))),
      Wd.cat(5n, 27n, lo5, Word.zero(27n)),
      Wd.and.cat(5n, 27n, lo5, Wd.ones(5n), hi27, Word.zero(27n)),
      (%Equal.sym(Word(5n), Word.and(5n, lo5, Wd.ones(5n)), lo5, Wd.and.ones(5n, lo5)) :
         {Wd.cat(5n, 27n, _, Word.and(27n, hi27, Word.zero(27n))) == Wd.cat(5n, 27n, lo5, Word.zero(27n)) : Word(32n)};
       Equal.cong(Word(27n), Word(32n), w => Wd.cat(5n, 27n, lo5, w), Word.and(27n, hi27, Word.zero(27n)), Word.zero(27n), Wd.and.zero(27n, hi27)))))

def and255.cat(+lo8: Word(8n), +hi24: Word(24n)) ->
  {U32.and(U32{Wd.cat(8n, 24n, lo8, hi24)}, 255) == U32{Wd.cat(8n, 24n, lo8, Word.zero(24n))} : U32}:
  Equal.cong(Word(32n), U32, w => U32{w},
    Word.and(32n, Wd.cat(8n, 24n, lo8, hi24), Wd.cat(8n, 24n, Wd.ones(8n), Word.zero(24n))),
    Wd.cat(8n, 24n, lo8, Word.zero(24n)),
    Equal.trans(Word(32n),
      Word.and(32n, Wd.cat(8n, 24n, lo8, hi24), Wd.cat(8n, 24n, Wd.ones(8n), Word.zero(24n))),
      Wd.cat(8n, 24n, Word.and(8n, lo8, Wd.ones(8n)), Word.and(24n, hi24, Word.zero(24n))),
      Wd.cat(8n, 24n, lo8, Word.zero(24n)),
      Wd.and.cat(8n, 24n, lo8, Wd.ones(8n), hi24, Word.zero(24n)),
      (%Equal.sym(Word(8n), Word.and(8n, lo8, Wd.ones(8n)), lo8, Wd.and.ones(8n, lo8)) :
         {Wd.cat(8n, 24n, _, Word.and(24n, hi24, Word.zero(24n))) == Wd.cat(8n, 24n, lo8, Word.zero(24n)) : Word(32n)};
       Equal.cong(Word(24n), Word(32n), w => Wd.cat(8n, 24n, lo8, w), Word.and(24n, hi24, Word.zero(24n)), Word.zero(24n), Wd.and.zero(24n, hi24)))))

def resize8.cat(b: Word(8n)) -> {Sd.Word.resize(8n, 32n, b) == Wd.cat(8n, 24n, b, Word.zero(24n)) : Word(32n)}:
  match b:
    case WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, WCon{+b7, WNil{}}}}}}}}}:
      {==}

def shr0.cat(x: U32) -> {O.Right(x, 0n) == U32{Wd.cat(8n, 24n, Sd.Word.low(8n, 8n, Sd.Word.low(16n, 16n, Me.Word.of(x))), Sd.Word.high(8n, 24n, Me.Word.of(x)))} : U32}:
  match x:
    case U32{WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, WCon{+b7, WCon{+b8, WCon{+b9, WCon{+b10, WCon{+b11, WCon{+b12, WCon{+b13, WCon{+b14, WCon{+b15, WCon{+b16, WCon{+b17, WCon{+b18, WCon{+b19, WCon{+b20, WCon{+b21, WCon{+b22, WCon{+b23, WCon{+b24, WCon{+b25, WCon{+b26, WCon{+b27, WCon{+b28, WCon{+b29, WCon{+b30, WCon{+b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def shr8.cat(x: U32) -> {O.Right(x, 8n) == U32{Wd.cat(8n, 24n, Sd.Word.high(8n, 8n, Sd.Word.low(16n, 16n, Me.Word.of(x))), Wd.cat(16n, 8n, Sd.Word.high(16n, 16n, Me.Word.of(x)), Word.zero(8n)))} : U32}:
  match x:
    case U32{WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, WCon{+b7, WCon{+b8, WCon{+b9, WCon{+b10, WCon{+b11, WCon{+b12, WCon{+b13, WCon{+b14, WCon{+b15, WCon{+b16, WCon{+b17, WCon{+b18, WCon{+b19, WCon{+b20, WCon{+b21, WCon{+b22, WCon{+b23, WCon{+b24, WCon{+b25, WCon{+b26, WCon{+b27, WCon{+b28, WCon{+b29, WCon{+b30, WCon{+b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def shr16.cat(x: U32) -> {O.Right(x, 16n) == U32{Wd.cat(8n, 24n, Sd.Word.low(8n, 8n, Sd.Word.high(16n, 16n, Me.Word.of(x))), Wd.cat(8n, 16n, Sd.Word.high(8n, 8n, Sd.Word.high(16n, 16n, Me.Word.of(x))), Word.zero(16n)))} : U32}:
  match x:
    case U32{WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, WCon{+b7, WCon{+b8, WCon{+b9, WCon{+b10, WCon{+b11, WCon{+b12, WCon{+b13, WCon{+b14, WCon{+b15, WCon{+b16, WCon{+b17, WCon{+b18, WCon{+b19, WCon{+b20, WCon{+b21, WCon{+b22, WCon{+b23, WCon{+b24, WCon{+b25, WCon{+b26, WCon{+b27, WCon{+b28, WCon{+b29, WCon{+b30, WCon{+b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def shr24.cat(x: U32) -> {O.Right(x, 24n) == U32{Wd.cat(8n, 24n, Sd.Word.high(8n, 8n, Sd.Word.high(16n, 16n, Me.Word.of(x))), Word.zero(24n))} : U32}:
  match x:
    case U32{WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, WCon{+b7, WCon{+b8, WCon{+b9, WCon{+b10, WCon{+b11, WCon{+b12, WCon{+b13, WCon{+b14, WCon{+b15, WCon{+b16, WCon{+b17, WCon{+b18, WCon{+b19, WCon{+b20, WCon{+b21, WCon{+b22, WCon{+b23, WCon{+b24, WCon{+b25, WCon{+b26, WCon{+b27, WCon{+b28, WCon{+b29, WCon{+b30, WCon{+b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def extract.byte0(+x: U32) -> {U32.and(O.Right(x, 0n), 255) == U32{Sd.Word.resize(8n, 32n, Sd.Word.low(8n, 8n, Sd.Word.low(16n, 16n, Me.Word.of(x))))} : U32}:
  +b = Sd.Word.low(8n, 8n, Sd.Word.low(16n, 16n, Me.Word.of(x)))
  +hi = Sd.Word.high(8n, 24n, Me.Word.of(x))
  Equal.trans(U32, U32.and(O.Right(x, 0n), 255), U32{Wd.cat(8n, 24n, b, Word.zero(24n))}, U32{Sd.Word.resize(8n, 32n, b)},
    Equal.trans(U32, U32.and(O.Right(x, 0n), 255), U32.and(U32{Wd.cat(8n, 24n, b, hi)}, 255), U32{Wd.cat(8n, 24n, b, Word.zero(24n))},
      Equal.cong(U32, U32, u => U32.and(u, 255), O.Right(x, 0n), U32{Wd.cat(8n, 24n, b, hi)}, shr0.cat(x)),
      and255.cat(b, hi)),
    Equal.sym(U32, U32{Sd.Word.resize(8n, 32n, b)}, U32{Wd.cat(8n, 24n, b, Word.zero(24n))}, Equal.cong(Word(32n), U32, w => U32{w}, Sd.Word.resize(8n, 32n, b), Wd.cat(8n, 24n, b, Word.zero(24n)), resize8.cat(b))))

def extract.byte1(+x: U32) -> {U32.and(O.Right(x, 8n), 255) == U32{Sd.Word.resize(8n, 32n, Sd.Word.high(8n, 8n, Sd.Word.low(16n, 16n, Me.Word.of(x))))} : U32}:
  +b = Sd.Word.high(8n, 8n, Sd.Word.low(16n, 16n, Me.Word.of(x)))
  +hi = Wd.cat(16n, 8n, Sd.Word.high(16n, 16n, Me.Word.of(x)), Word.zero(8n))
  Equal.trans(U32, U32.and(O.Right(x, 8n), 255), U32{Wd.cat(8n, 24n, b, Word.zero(24n))}, U32{Sd.Word.resize(8n, 32n, b)},
    Equal.trans(U32, U32.and(O.Right(x, 8n), 255), U32.and(U32{Wd.cat(8n, 24n, b, hi)}, 255), U32{Wd.cat(8n, 24n, b, Word.zero(24n))},
      Equal.cong(U32, U32, u => U32.and(u, 255), O.Right(x, 8n), U32{Wd.cat(8n, 24n, b, hi)}, shr8.cat(x)),
      and255.cat(b, hi)),
    Equal.sym(U32, U32{Sd.Word.resize(8n, 32n, b)}, U32{Wd.cat(8n, 24n, b, Word.zero(24n))}, Equal.cong(Word(32n), U32, w => U32{w}, Sd.Word.resize(8n, 32n, b), Wd.cat(8n, 24n, b, Word.zero(24n)), resize8.cat(b))))

def extract.byte2(+x: U32) -> {U32.and(O.Right(x, 16n), 255) == U32{Sd.Word.resize(8n, 32n, Sd.Word.low(8n, 8n, Sd.Word.high(16n, 16n, Me.Word.of(x))))} : U32}:
  +b = Sd.Word.low(8n, 8n, Sd.Word.high(16n, 16n, Me.Word.of(x)))
  +hi = Wd.cat(8n, 16n, Sd.Word.high(8n, 8n, Sd.Word.high(16n, 16n, Me.Word.of(x))), Word.zero(16n))
  Equal.trans(U32, U32.and(O.Right(x, 16n), 255), U32{Wd.cat(8n, 24n, b, Word.zero(24n))}, U32{Sd.Word.resize(8n, 32n, b)},
    Equal.trans(U32, U32.and(O.Right(x, 16n), 255), U32.and(U32{Wd.cat(8n, 24n, b, hi)}, 255), U32{Wd.cat(8n, 24n, b, Word.zero(24n))},
      Equal.cong(U32, U32, u => U32.and(u, 255), O.Right(x, 16n), U32{Wd.cat(8n, 24n, b, hi)}, shr16.cat(x)),
      and255.cat(b, hi)),
    Equal.sym(U32, U32{Sd.Word.resize(8n, 32n, b)}, U32{Wd.cat(8n, 24n, b, Word.zero(24n))}, Equal.cong(Word(32n), U32, w => U32{w}, Sd.Word.resize(8n, 32n, b), Wd.cat(8n, 24n, b, Word.zero(24n)), resize8.cat(b))))

def extract.byte3(+x: U32) -> {U32.and(O.Right(x, 24n), 255) == U32{Sd.Word.resize(8n, 32n, Sd.Word.high(8n, 8n, Sd.Word.high(16n, 16n, Me.Word.of(x))))} : U32}:
  +b = Sd.Word.high(8n, 8n, Sd.Word.high(16n, 16n, Me.Word.of(x)))
  +hi = Word.zero(24n)
  Equal.trans(U32, U32.and(O.Right(x, 24n), 255), U32{Wd.cat(8n, 24n, b, Word.zero(24n))}, U32{Sd.Word.resize(8n, 32n, b)},
    Equal.trans(U32, U32.and(O.Right(x, 24n), 255), U32.and(U32{Wd.cat(8n, 24n, b, hi)}, 255), U32{Wd.cat(8n, 24n, b, Word.zero(24n))},
      Equal.cong(U32, U32, u => U32.and(u, 255), O.Right(x, 24n), U32{Wd.cat(8n, 24n, b, hi)}, shr24.cat(x)),
      and255.cat(b, hi)),
    Equal.sym(U32, U32{Sd.Word.resize(8n, 32n, b)}, U32{Wd.cat(8n, 24n, b, Word.zero(24n))}, Equal.cong(Word(32n), U32, w => U32{w}, Sd.Word.resize(8n, 32n, b), Wd.cat(8n, 24n, b, Word.zero(24n)), resize8.cat(b))))

def byte.word.idx(+r2: Nat, +widx: Nat, +hr2: {N.fits(2n, r2) == True{} : Bool}, +hwidx: {N.fits(30n, widx) == True{} : Bool}) ->
  {O.Right(Gr.U(Nat.add(r2, Q.times2(2n, widx))), 2n) == Gr.U(widx) : U32}:
  +e1 : {Gr.U(Nat.add(r2, Q.times2(2n, widx))) == U32{Wd.cat(2n, 30n, N.from(2n, r2), N.from(30n, widx))} : U32} =
    Equal.cong(Word(32n), U32, w => U32{w}, N.from(32n, Nat.add(r2, Q.times2(2n, widx))), Wd.cat(2n, 30n, N.from(2n, r2), N.from(30n, widx)), from.cat(2n, 30n, r2, widx, hr2))
  +e2 : {O.Right(U32{Wd.cat(2n, 30n, N.from(2n, r2), N.from(30n, widx))}, 2n) == U32{Wd.cat(30n, 2n, N.from(30n, widx), Word.zero(2n))} : U32} =
    Equal.trans(U32,
      O.Right(U32{Wd.cat(2n, 30n, N.from(2n, r2), N.from(30n, widx))}, 2n),
      U32{Wd.cat(30n, 2n, Sd.Word.high(2n, 30n, Wd.cat(2n, 30n, N.from(2n, r2), N.from(30n, widx))), Word.zero(2n))},
      U32{Wd.cat(30n, 2n, N.from(30n, widx), Word.zero(2n))},
      shr2.cat(U32{Wd.cat(2n, 30n, N.from(2n, r2), N.from(30n, widx))}),
      Equal.cong(Word(30n), U32, w => U32{Wd.cat(30n, 2n, w, Word.zero(2n))}, Sd.Word.high(2n, 30n, Wd.cat(2n, 30n, N.from(2n, r2), N.from(30n, widx))), N.from(30n, widx), Wd.high.cat(2n, 30n, N.from(2n, r2), N.from(30n, widx))))
  +e0 : {Nat.add(widx, Q.times2(30n, 0n)) == widx : Nat} =
    Equal.trans(Nat, Nat.add(widx, Q.times2(30n, 0n)), Nat.add(widx, 0n), widx,
      Equal.cong(Nat, Nat, z => Nat.add(widx, z), Q.times2(30n, 0n), 0n,
        Equal.trans(Nat, Q.times2(30n, 0n), Nat.mul(0n, Q.times2(30n, 1n)), 0n, Equal.sym(Nat, Nat.mul(0n, Q.times2(30n, 1n)), Q.times2(30n, 0n), Fr.mul.times2(30n, 0n)), {==})),
      K.add.zero(widx))
  +e3 : {Gr.U(widx) == U32{Wd.cat(30n, 2n, N.from(30n, widx), Word.zero(2n))} : U32} =
    (%e0 : {U32{N.from(32n, _)} == U32{Wd.cat(30n, 2n, N.from(30n, widx), Word.zero(2n))} : U32};
     Equal.cong(Word(32n), U32, w => U32{w}, N.from(32n, Nat.add(widx, Q.times2(30n, 0n))), Wd.cat(30n, 2n, N.from(30n, widx), Word.zero(2n)), from.cat(30n, 2n, widx, 0n, hwidx)))
  Equal.trans(U32, O.Right(Gr.U(Nat.add(r2, Q.times2(2n, widx))), 2n), U32{Wd.cat(30n, 2n, N.from(30n, widx), Word.zero(2n))}, Gr.U(widx),
    Equal.trans(U32, O.Right(Gr.U(Nat.add(r2, Q.times2(2n, widx))), 2n), O.Right(U32{Wd.cat(2n, 30n, N.from(2n, r2), N.from(30n, widx))}, 2n), U32{Wd.cat(30n, 2n, N.from(30n, widx), Word.zero(2n))},
      Equal.cong(U32, U32, u => O.Right(u, 2n), Gr.U(Nat.add(r2, Q.times2(2n, widx))), U32{Wd.cat(2n, 30n, N.from(2n, r2), N.from(30n, widx))}, e1), e2),
    Equal.sym(U32, Gr.U(widx), U32{Wd.cat(30n, 2n, N.from(30n, widx), Word.zero(2n))}, e3))

def times2.add(k: Nat, +a: Nat, +b: Nat) -> {Q.times2(k, Nat.add(a, b)) == Nat.add(Q.times2(k, a), Q.times2(k, b)) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      Equal.trans(Nat, Q.times2(p, Nat.double(Nat.add(a, b))), Q.times2(p, Nat.add(Nat.double(a), Nat.double(b))), Nat.add(Q.times2(p, Nat.double(a)), Q.times2(p, Nat.double(b))),
        Equal.cong(Nat, Nat, z => Q.times2(p, z), Nat.double(Nat.add(a, b)), Nat.add(Nat.double(a), Nat.double(b)), Rf.double.add(a, b)),
        times2.add(p, Nat.double(a), Nat.double(b)))

def byte.shift.amt(+r2: Nat, +widx: Nat, +hr2_5: {N.fits(5n, Q.times2(3n, r2)) == True{} : Bool}) ->
  {Mw.Bits(O.Left(Gr.U(Nat.add(r2, Q.times2(2n, widx))), 3n)) == U32.to_nat(U32{Wd.cat(5n, 27n, N.from(5n, Q.times2(3n, r2)), Word.zero(27n))}) : Nat}:
  +el : {O.Left(Gr.U(Nat.add(r2, Q.times2(2n, widx))), 3n) == Gr.U(Q.times2(3n, Nat.add(r2, Q.times2(2n, widx)))) : U32} =
    Nu.left(3n, Nat.add(r2, Q.times2(2n, widx)))
  +ea : {Q.times2(3n, Nat.add(r2, Q.times2(2n, widx))) == Nat.add(Q.times2(3n, r2), Q.times2(5n, widx)) : Nat} =
    times2.add(3n, r2, Q.times2(2n, widx))
  +ec : {O.Left(Gr.U(Nat.add(r2, Q.times2(2n, widx))), 3n) == U32{Wd.cat(5n, 27n, N.from(5n, Q.times2(3n, r2)), N.from(27n, widx))} : U32} =
    Equal.trans(U32, O.Left(Gr.U(Nat.add(r2, Q.times2(2n, widx))), 3n), Gr.U(Nat.add(Q.times2(3n, r2), Q.times2(5n, widx))), U32{Wd.cat(5n, 27n, N.from(5n, Q.times2(3n, r2)), N.from(27n, widx))},
      Equal.trans(U32, O.Left(Gr.U(Nat.add(r2, Q.times2(2n, widx))), 3n), Gr.U(Q.times2(3n, Nat.add(r2, Q.times2(2n, widx)))), Gr.U(Nat.add(Q.times2(3n, r2), Q.times2(5n, widx))),
        el, Equal.cong(Nat, U32, k => Gr.U(k), Q.times2(3n, Nat.add(r2, Q.times2(2n, widx))), Nat.add(Q.times2(3n, r2), Q.times2(5n, widx)), ea)),
      Equal.cong(Word(32n), U32, w => U32{w}, N.from(32n, Nat.add(Q.times2(3n, r2), Q.times2(5n, widx))), Wd.cat(5n, 27n, N.from(5n, Q.times2(3n, r2)), N.from(27n, widx)), from.cat(5n, 27n, Q.times2(3n, r2), widx, hr2_5)))
  Equal.cong(U32, Nat, u => U32.to_nat(u),
    U32.and(O.Left(Gr.U(Nat.add(r2, Q.times2(2n, widx))), 3n), 31),
    U32{Wd.cat(5n, 27n, N.from(5n, Q.times2(3n, r2)), Word.zero(27n))},
    Equal.trans(U32,
      U32.and(O.Left(Gr.U(Nat.add(r2, Q.times2(2n, widx))), 3n), 31),
      U32.and(U32{Wd.cat(5n, 27n, N.from(5n, Q.times2(3n, r2)), N.from(27n, widx))}, 31),
      U32{Wd.cat(5n, 27n, N.from(5n, Q.times2(3n, r2)), Word.zero(27n))},
      Equal.cong(U32, U32, u => U32.and(u, 31), O.Left(Gr.U(Nat.add(r2, Q.times2(2n, widx))), 3n), U32{Wd.cat(5n, 27n, N.from(5n, Q.times2(3n, r2)), N.from(27n, widx))}, ec),
      and31.cat(N.from(5n, Q.times2(3n, r2)), N.from(27n, widx))))

def byte.addr.u32(+b: Nat, +off: Nat, +a: Nat, +rem: Nat, +eq: {Nat.add(Q.times2(3n, b), off) == Nat.add(Q.times2(3n, a), rem) : Nat}) ->
  {U32.add(U32.shln(U32.from_nat(b), 3n), U32.from_nat(off)) == Gr.U(Nat.add(Q.times2(3n, a), rem)) : U32}:
  %Equal.sym(U32, U32.shln(U32.from_nat(b), 3n), U32.from_nat(Q.times2(3n, b)), Q.u32.shl(3n, b)) : {U32.add(_, U32.from_nat(off)) == Gr.U(Nat.add(Q.times2(3n, a), rem)) : U32}
  %Equal.sym(U32, U32.from_nat(Q.times2(3n, b)), Gr.U(Q.times2(3n, b)), N.u32.from(Q.times2(3n, b))) : {U32.add(_, U32.from_nat(off)) == Gr.U(Nat.add(Q.times2(3n, a), rem)) : U32}
  %Equal.sym(U32, U32.from_nat(off), Gr.U(off), N.u32.from(off)) : {U32.add(Gr.U(Q.times2(3n, b)), _) == Gr.U(Nat.add(Q.times2(3n, a), rem)) : U32}
  Equal.trans(U32, U32.add(Gr.U(Q.times2(3n, b)), Gr.U(off)), Gr.U(Nat.add(Q.times2(3n, b), off)), Gr.U(Nat.add(Q.times2(3n, a), rem)),
    Equal.sym(U32, Gr.U(Nat.add(Q.times2(3n, b), off)), U32.add(Gr.U(Q.times2(3n, b)), Gr.U(off)), Gr.nat(Q.times2(3n, b), off)),
    Equal.cong(Nat, U32, k => Gr.U(k), Nat.add(Q.times2(3n, b), off), Nat.add(Q.times2(3n, a), rem), eq))

def starts.get(bs: Re.Bs(), ys: Re.Bs(), i: Nat, +by: Word(8n), hs: Re.Starts(bs, ys),
  hg: {List.get(&2, Word(8n), bs, i) == Some{by} : Maybe<&2, Word(8n)>}) ->
  {List.get(&2, Word(8n), ys, i) == Some{by} : Maybe<&2, Word(8n)>}:
  match bs ys i hs hg:
    case Nil{} _ _ _ h0:
      K.none.some(Word(8n), {List.get(&2, Word(8n), ys, i) == Some{by} : Maybe<&2, Word(8n)>}, by, h0)
    case Con{_, _} Nil{} _ hf _:
      Empty.absurd({List.get(&2, Word(8n), Nil{}, i) == Some{by} : Maybe<&2, Word(8n)>}, hf)
    case Con{+x, _} Con{+y, _} 0n Tuple{exy, _} h0:
      Equal.cong(Word(8n), Maybe<&2, Word(8n)>, z => Some{z}, y, by,
        Equal.trans(Word(8n), y, x, by, Equal.sym(Word(8n), x, y, exy), K.some.inj(Word(8n), x, by, h0)))
    case Con{_, +br} Con{_, +yr} 1n++p Tuple{_, hsr} h0:
      starts.get(br, yr, p, by, hsr, h0)

def byte.four.extract(rem: Nat, +a: Nat, wl: U32, wh: U32, +m: Mm.Buffers, +by: Word(8n),
  +ha29: {N.fits(29n, a) == True{} : Bool},
  hh: W.Holds(m, 1, St.At(a), wl, wh),
  hg: {List.get(&2, Word(8n), Re.Four(wl, Re.Four(wh, Nil{})), rem) == Some{by} : Maybe<&2, Word(8n)>},
  hrem: {Nat.is_lt(rem, 8n) == True{} : Bool}) ->
  Sigma<&2, &2, U32, l =>
    K.P2(F.At(m, 1, O.Right(Gr.U(Nat.add(Q.times2(3n, a), rem)), 2n), l),
      {U32.and(O.Right(l, Mw.Bits(O.Left(Gr.U(Nat.add(Q.times2(3n, a), rem)), 3n))), 255) == U32{Sd.Word.resize(8n, 32n, by)} : U32})>:
  match rem wl wh hh hg hrem:
    case 0n U32{+w0} _ Tuple{hlo0, _} hg0 _:
      +hf30_0 : {N.fits(30n, Nat.double(a)) == True{} : Bool} = Q.fits.double(a, 29n, ha29)
      +ecomm : {Nat.add(Q.times2(3n, a), 0n) == Nat.add(0n, Q.times2(2n, Nat.double(a))) : Nat} = K.add.zero(Q.times2(3n, a))
      +eidx : {O.Right(Gr.U(Nat.add(Q.times2(3n, a), 0n)), 2n) == St.At(a) : U32} =
        (%Equal.sym(Nat, Nat.add(Q.times2(3n, a), 0n), Nat.add(0n, Q.times2(2n, Nat.double(a))), ecomm) : {O.Right(Gr.U(_), 2n) == St.At(a) : U32};
         Equal.trans(U32, O.Right(Gr.U(Nat.add(0n, Q.times2(2n, Nat.double(a)))), 2n), Gr.U(Nat.double(a)), St.At(a),
           byte.word.idx(0n, Nat.double(a), {==}, hf30_0), Equal.sym(U32, St.At(a), Gr.U(Nat.double(a)), St.at.u(a))))
      +esh : {Mw.Bits(O.Left(Gr.U(Nat.add(Q.times2(3n, a), 0n)), 3n)) == 0n : Nat} =
        (%Equal.sym(Nat, Nat.add(Q.times2(3n, a), 0n), Nat.add(0n, Q.times2(2n, Nat.double(a))), ecomm) : {Mw.Bits(O.Left(Gr.U(_), 3n)) == 0n : Nat};
         byte.shift.amt(0n, Nat.double(a), {==}))
      +eby = K.some.inj(Word(8n), Sd.Word.low(8n, 8n, Sd.Word.low(16n, 16n, w0)), by, hg0)
      (U32{w0},
       ((%Equal.sym(U32, O.Right(Gr.U(Nat.add(Q.times2(3n, a), 0n)), 2n), St.At(a), eidx) : F.At(m, 1, _, U32{w0}); hlo0),
        (%Equal.sym(Nat, Mw.Bits(O.Left(Gr.U(Nat.add(Q.times2(3n, a), 0n)), 3n)), 0n, esh) : {U32.and(O.Right(U32{w0}, _), 255) == U32{Sd.Word.resize(8n, 32n, by)} : U32};
         %eby : {U32.and(O.Right(U32{w0}, 0n), 255) == U32{Sd.Word.resize(8n, 32n, _)} : U32};
         extract.byte0(U32{w0}))))
    case 1n U32{+w0} _ Tuple{hlo0, _} hg0 _:
      +hf30_0 : {N.fits(30n, Nat.double(a)) == True{} : Bool} = Q.fits.double(a, 29n, ha29)
      +ecomm : {Nat.add(Q.times2(3n, a), 1n) == Nat.add(1n, Q.times2(2n, Nat.double(a))) : Nat} = K.add.comm(Q.times2(3n, a), 1n)
      +eidx : {O.Right(Gr.U(Nat.add(Q.times2(3n, a), 1n)), 2n) == St.At(a) : U32} =
        (%Equal.sym(Nat, Nat.add(Q.times2(3n, a), 1n), Nat.add(1n, Q.times2(2n, Nat.double(a))), ecomm) : {O.Right(Gr.U(_), 2n) == St.At(a) : U32};
         Equal.trans(U32, O.Right(Gr.U(Nat.add(1n, Q.times2(2n, Nat.double(a)))), 2n), Gr.U(Nat.double(a)), St.At(a),
           byte.word.idx(1n, Nat.double(a), {==}, hf30_0), Equal.sym(U32, St.At(a), Gr.U(Nat.double(a)), St.at.u(a))))
      +esh : {Mw.Bits(O.Left(Gr.U(Nat.add(Q.times2(3n, a), 1n)), 3n)) == 8n : Nat} =
        (%Equal.sym(Nat, Nat.add(Q.times2(3n, a), 1n), Nat.add(1n, Q.times2(2n, Nat.double(a))), ecomm) : {Mw.Bits(O.Left(Gr.U(_), 3n)) == 8n : Nat};
         byte.shift.amt(1n, Nat.double(a), {==}))
      +eby = K.some.inj(Word(8n), Sd.Word.high(8n, 8n, Sd.Word.low(16n, 16n, w0)), by, hg0)
      (U32{w0},
       ((%Equal.sym(U32, O.Right(Gr.U(Nat.add(Q.times2(3n, a), 1n)), 2n), St.At(a), eidx) : F.At(m, 1, _, U32{w0}); hlo0),
        (%Equal.sym(Nat, Mw.Bits(O.Left(Gr.U(Nat.add(Q.times2(3n, a), 1n)), 3n)), 8n, esh) : {U32.and(O.Right(U32{w0}, _), 255) == U32{Sd.Word.resize(8n, 32n, by)} : U32};
         %eby : {U32.and(O.Right(U32{w0}, 8n), 255) == U32{Sd.Word.resize(8n, 32n, _)} : U32};
         extract.byte1(U32{w0}))))
    case 2n U32{+w0} _ Tuple{hlo0, _} hg0 _:
      +hf30_0 : {N.fits(30n, Nat.double(a)) == True{} : Bool} = Q.fits.double(a, 29n, ha29)
      +ecomm : {Nat.add(Q.times2(3n, a), 2n) == Nat.add(2n, Q.times2(2n, Nat.double(a))) : Nat} = K.add.comm(Q.times2(3n, a), 2n)
      +eidx : {O.Right(Gr.U(Nat.add(Q.times2(3n, a), 2n)), 2n) == St.At(a) : U32} =
        (%Equal.sym(Nat, Nat.add(Q.times2(3n, a), 2n), Nat.add(2n, Q.times2(2n, Nat.double(a))), ecomm) : {O.Right(Gr.U(_), 2n) == St.At(a) : U32};
         Equal.trans(U32, O.Right(Gr.U(Nat.add(2n, Q.times2(2n, Nat.double(a)))), 2n), Gr.U(Nat.double(a)), St.At(a),
           byte.word.idx(2n, Nat.double(a), {==}, hf30_0), Equal.sym(U32, St.At(a), Gr.U(Nat.double(a)), St.at.u(a))))
      +esh : {Mw.Bits(O.Left(Gr.U(Nat.add(Q.times2(3n, a), 2n)), 3n)) == 16n : Nat} =
        (%Equal.sym(Nat, Nat.add(Q.times2(3n, a), 2n), Nat.add(2n, Q.times2(2n, Nat.double(a))), ecomm) : {Mw.Bits(O.Left(Gr.U(_), 3n)) == 16n : Nat};
         byte.shift.amt(2n, Nat.double(a), {==}))
      +eby = K.some.inj(Word(8n), Sd.Word.low(8n, 8n, Sd.Word.high(16n, 16n, w0)), by, hg0)
      (U32{w0},
       ((%Equal.sym(U32, O.Right(Gr.U(Nat.add(Q.times2(3n, a), 2n)), 2n), St.At(a), eidx) : F.At(m, 1, _, U32{w0}); hlo0),
        (%Equal.sym(Nat, Mw.Bits(O.Left(Gr.U(Nat.add(Q.times2(3n, a), 2n)), 3n)), 16n, esh) : {U32.and(O.Right(U32{w0}, _), 255) == U32{Sd.Word.resize(8n, 32n, by)} : U32};
         %eby : {U32.and(O.Right(U32{w0}, 16n), 255) == U32{Sd.Word.resize(8n, 32n, _)} : U32};
         extract.byte2(U32{w0}))))
    case 3n U32{+w0} _ Tuple{hlo0, _} hg0 _:
      +hf30_0 : {N.fits(30n, Nat.double(a)) == True{} : Bool} = Q.fits.double(a, 29n, ha29)
      +ecomm : {Nat.add(Q.times2(3n, a), 3n) == Nat.add(3n, Q.times2(2n, Nat.double(a))) : Nat} = K.add.comm(Q.times2(3n, a), 3n)
      +eidx : {O.Right(Gr.U(Nat.add(Q.times2(3n, a), 3n)), 2n) == St.At(a) : U32} =
        (%Equal.sym(Nat, Nat.add(Q.times2(3n, a), 3n), Nat.add(3n, Q.times2(2n, Nat.double(a))), ecomm) : {O.Right(Gr.U(_), 2n) == St.At(a) : U32};
         Equal.trans(U32, O.Right(Gr.U(Nat.add(3n, Q.times2(2n, Nat.double(a)))), 2n), Gr.U(Nat.double(a)), St.At(a),
           byte.word.idx(3n, Nat.double(a), {==}, hf30_0), Equal.sym(U32, St.At(a), Gr.U(Nat.double(a)), St.at.u(a))))
      +esh : {Mw.Bits(O.Left(Gr.U(Nat.add(Q.times2(3n, a), 3n)), 3n)) == 24n : Nat} =
        (%Equal.sym(Nat, Nat.add(Q.times2(3n, a), 3n), Nat.add(3n, Q.times2(2n, Nat.double(a))), ecomm) : {Mw.Bits(O.Left(Gr.U(_), 3n)) == 24n : Nat};
         byte.shift.amt(3n, Nat.double(a), {==}))
      +eby = K.some.inj(Word(8n), Sd.Word.high(8n, 8n, Sd.Word.high(16n, 16n, w0)), by, hg0)
      (U32{w0},
       ((%Equal.sym(U32, O.Right(Gr.U(Nat.add(Q.times2(3n, a), 3n)), 2n), St.At(a), eidx) : F.At(m, 1, _, U32{w0}); hlo0),
        (%Equal.sym(Nat, Mw.Bits(O.Left(Gr.U(Nat.add(Q.times2(3n, a), 3n)), 3n)), 24n, esh) : {U32.and(O.Right(U32{w0}, _), 255) == U32{Sd.Word.resize(8n, 32n, by)} : U32};
         %eby : {U32.and(O.Right(U32{w0}, 24n), 255) == U32{Sd.Word.resize(8n, 32n, _)} : U32};
         extract.byte3(U32{w0}))))
    case 4n U32{_} U32{+w1} Tuple{_, hhi0} hg0 _:
      +hf30_1 : {N.fits(30n, 1n+Nat.double(a)) == True{} : Bool} = Q.fits.bit(True{}, a, 29n, ha29)
      +ecomm : {Nat.add(Q.times2(3n, a), 4n) == Nat.add(0n, Q.times2(2n, 1n+Nat.double(a))) : Nat} = K.add.comm(Q.times2(3n, a), 4n)
      +eidx : {O.Right(Gr.U(Nat.add(Q.times2(3n, a), 4n)), 2n) == U32.add(St.At(a), 1) : U32} =
        (%Equal.sym(Nat, Nat.add(Q.times2(3n, a), 4n), Nat.add(0n, Q.times2(2n, 1n+Nat.double(a))), ecomm) : {O.Right(Gr.U(_), 2n) == U32.add(St.At(a), 1) : U32};
         Equal.trans(U32, O.Right(Gr.U(Nat.add(0n, Q.times2(2n, 1n+Nat.double(a)))), 2n), Gr.U(1n+Nat.double(a)), U32.add(St.At(a), 1),
           byte.word.idx(0n, 1n+Nat.double(a), {==}, hf30_1), Equal.sym(U32, U32.add(St.At(a), 1), Gr.U(1n+Nat.double(a)), St.at.next.u(a))))
      +esh : {Mw.Bits(O.Left(Gr.U(Nat.add(Q.times2(3n, a), 4n)), 3n)) == 0n : Nat} =
        (%Equal.sym(Nat, Nat.add(Q.times2(3n, a), 4n), Nat.add(0n, Q.times2(2n, 1n+Nat.double(a))), ecomm) : {Mw.Bits(O.Left(Gr.U(_), 3n)) == 0n : Nat};
         byte.shift.amt(0n, 1n+Nat.double(a), {==}))
      +eby = K.some.inj(Word(8n), Sd.Word.low(8n, 8n, Sd.Word.low(16n, 16n, w1)), by, hg0)
      (U32{w1},
       ((%Equal.sym(U32, O.Right(Gr.U(Nat.add(Q.times2(3n, a), 4n)), 2n), U32.add(St.At(a), 1), eidx) : F.At(m, 1, _, U32{w1}); hhi0),
        (%Equal.sym(Nat, Mw.Bits(O.Left(Gr.U(Nat.add(Q.times2(3n, a), 4n)), 3n)), 0n, esh) : {U32.and(O.Right(U32{w1}, _), 255) == U32{Sd.Word.resize(8n, 32n, by)} : U32};
         %eby : {U32.and(O.Right(U32{w1}, 0n), 255) == U32{Sd.Word.resize(8n, 32n, _)} : U32};
         extract.byte0(U32{w1}))))
    case 5n U32{_} U32{+w1} Tuple{_, hhi0} hg0 _:
      +hf30_1 : {N.fits(30n, 1n+Nat.double(a)) == True{} : Bool} = Q.fits.bit(True{}, a, 29n, ha29)
      +ecomm : {Nat.add(Q.times2(3n, a), 5n) == Nat.add(1n, Q.times2(2n, 1n+Nat.double(a))) : Nat} = K.add.comm(Q.times2(3n, a), 5n)
      +eidx : {O.Right(Gr.U(Nat.add(Q.times2(3n, a), 5n)), 2n) == U32.add(St.At(a), 1) : U32} =
        (%Equal.sym(Nat, Nat.add(Q.times2(3n, a), 5n), Nat.add(1n, Q.times2(2n, 1n+Nat.double(a))), ecomm) : {O.Right(Gr.U(_), 2n) == U32.add(St.At(a), 1) : U32};
         Equal.trans(U32, O.Right(Gr.U(Nat.add(1n, Q.times2(2n, 1n+Nat.double(a)))), 2n), Gr.U(1n+Nat.double(a)), U32.add(St.At(a), 1),
           byte.word.idx(1n, 1n+Nat.double(a), {==}, hf30_1), Equal.sym(U32, U32.add(St.At(a), 1), Gr.U(1n+Nat.double(a)), St.at.next.u(a))))
      +esh : {Mw.Bits(O.Left(Gr.U(Nat.add(Q.times2(3n, a), 5n)), 3n)) == 8n : Nat} =
        (%Equal.sym(Nat, Nat.add(Q.times2(3n, a), 5n), Nat.add(1n, Q.times2(2n, 1n+Nat.double(a))), ecomm) : {Mw.Bits(O.Left(Gr.U(_), 3n)) == 8n : Nat};
         byte.shift.amt(1n, 1n+Nat.double(a), {==}))
      +eby = K.some.inj(Word(8n), Sd.Word.high(8n, 8n, Sd.Word.low(16n, 16n, w1)), by, hg0)
      (U32{w1},
       ((%Equal.sym(U32, O.Right(Gr.U(Nat.add(Q.times2(3n, a), 5n)), 2n), U32.add(St.At(a), 1), eidx) : F.At(m, 1, _, U32{w1}); hhi0),
        (%Equal.sym(Nat, Mw.Bits(O.Left(Gr.U(Nat.add(Q.times2(3n, a), 5n)), 3n)), 8n, esh) : {U32.and(O.Right(U32{w1}, _), 255) == U32{Sd.Word.resize(8n, 32n, by)} : U32};
         %eby : {U32.and(O.Right(U32{w1}, 8n), 255) == U32{Sd.Word.resize(8n, 32n, _)} : U32};
         extract.byte1(U32{w1}))))
    case 6n U32{_} U32{+w1} Tuple{_, hhi0} hg0 _:
      +hf30_1 : {N.fits(30n, 1n+Nat.double(a)) == True{} : Bool} = Q.fits.bit(True{}, a, 29n, ha29)
      +ecomm : {Nat.add(Q.times2(3n, a), 6n) == Nat.add(2n, Q.times2(2n, 1n+Nat.double(a))) : Nat} = K.add.comm(Q.times2(3n, a), 6n)
      +eidx : {O.Right(Gr.U(Nat.add(Q.times2(3n, a), 6n)), 2n) == U32.add(St.At(a), 1) : U32} =
        (%Equal.sym(Nat, Nat.add(Q.times2(3n, a), 6n), Nat.add(2n, Q.times2(2n, 1n+Nat.double(a))), ecomm) : {O.Right(Gr.U(_), 2n) == U32.add(St.At(a), 1) : U32};
         Equal.trans(U32, O.Right(Gr.U(Nat.add(2n, Q.times2(2n, 1n+Nat.double(a)))), 2n), Gr.U(1n+Nat.double(a)), U32.add(St.At(a), 1),
           byte.word.idx(2n, 1n+Nat.double(a), {==}, hf30_1), Equal.sym(U32, U32.add(St.At(a), 1), Gr.U(1n+Nat.double(a)), St.at.next.u(a))))
      +esh : {Mw.Bits(O.Left(Gr.U(Nat.add(Q.times2(3n, a), 6n)), 3n)) == 16n : Nat} =
        (%Equal.sym(Nat, Nat.add(Q.times2(3n, a), 6n), Nat.add(2n, Q.times2(2n, 1n+Nat.double(a))), ecomm) : {Mw.Bits(O.Left(Gr.U(_), 3n)) == 16n : Nat};
         byte.shift.amt(2n, 1n+Nat.double(a), {==}))
      +eby = K.some.inj(Word(8n), Sd.Word.low(8n, 8n, Sd.Word.high(16n, 16n, w1)), by, hg0)
      (U32{w1},
       ((%Equal.sym(U32, O.Right(Gr.U(Nat.add(Q.times2(3n, a), 6n)), 2n), U32.add(St.At(a), 1), eidx) : F.At(m, 1, _, U32{w1}); hhi0),
        (%Equal.sym(Nat, Mw.Bits(O.Left(Gr.U(Nat.add(Q.times2(3n, a), 6n)), 3n)), 16n, esh) : {U32.and(O.Right(U32{w1}, _), 255) == U32{Sd.Word.resize(8n, 32n, by)} : U32};
         %eby : {U32.and(O.Right(U32{w1}, 16n), 255) == U32{Sd.Word.resize(8n, 32n, _)} : U32};
         extract.byte2(U32{w1}))))
    case 7n U32{_} U32{+w1} Tuple{_, hhi0} hg0 _:
      +hf30_1 : {N.fits(30n, 1n+Nat.double(a)) == True{} : Bool} = Q.fits.bit(True{}, a, 29n, ha29)
      +ecomm : {Nat.add(Q.times2(3n, a), 7n) == Nat.add(3n, Q.times2(2n, 1n+Nat.double(a))) : Nat} = K.add.comm(Q.times2(3n, a), 7n)
      +eidx : {O.Right(Gr.U(Nat.add(Q.times2(3n, a), 7n)), 2n) == U32.add(St.At(a), 1) : U32} =
        (%Equal.sym(Nat, Nat.add(Q.times2(3n, a), 7n), Nat.add(3n, Q.times2(2n, 1n+Nat.double(a))), ecomm) : {O.Right(Gr.U(_), 2n) == U32.add(St.At(a), 1) : U32};
         Equal.trans(U32, O.Right(Gr.U(Nat.add(3n, Q.times2(2n, 1n+Nat.double(a)))), 2n), Gr.U(1n+Nat.double(a)), U32.add(St.At(a), 1),
           byte.word.idx(3n, 1n+Nat.double(a), {==}, hf30_1), Equal.sym(U32, U32.add(St.At(a), 1), Gr.U(1n+Nat.double(a)), St.at.next.u(a))))
      +esh : {Mw.Bits(O.Left(Gr.U(Nat.add(Q.times2(3n, a), 7n)), 3n)) == 24n : Nat} =
        (%Equal.sym(Nat, Nat.add(Q.times2(3n, a), 7n), Nat.add(3n, Q.times2(2n, 1n+Nat.double(a))), ecomm) : {Mw.Bits(O.Left(Gr.U(_), 3n)) == 24n : Nat};
         byte.shift.amt(3n, 1n+Nat.double(a), {==}))
      +eby = K.some.inj(Word(8n), Sd.Word.high(8n, 8n, Sd.Word.high(16n, 16n, w1)), by, hg0)
      (U32{w1},
       ((%Equal.sym(U32, O.Right(Gr.U(Nat.add(Q.times2(3n, a), 7n)), 2n), U32.add(St.At(a), 1), eidx) : F.At(m, 1, _, U32{w1}); hhi0),
        (%Equal.sym(Nat, Mw.Bits(O.Left(Gr.U(Nat.add(Q.times2(3n, a), 7n)), 3n)), 24n, esh) : {U32.and(O.Right(U32{w1}, _), 255) == U32{Sd.Word.resize(8n, 32n, by)} : U32};
         %eby : {U32.and(O.Right(U32{w1}, 24n), 255) == U32{Sd.Word.resize(8n, 32n, _)} : U32};
         extract.byte3(U32{w1}))))
    case 8n++p _ _ _ _ hf:
      K.ff(Sigma<&2, &2, U32, l =>
        K.P2(F.At(m, 1, O.Right(Gr.U(Nat.add(Q.times2(3n, a), 8n+p)), 2n), l),
          {U32.and(O.Right(l, Mw.Bits(O.Left(Gr.U(Nat.add(Q.times2(3n, a), 8n+p)), 3n))), 255) == U32{Sd.Word.resize(8n, 32n, by)} : U32})>,
        Equal.trans(Bool, False{}, Nat.is_lt(p, 0n), True{}, Equal.sym(Bool, Nat.is_lt(p, 0n), False{}, lt.zero.false(p)), hf))

def raw.get.by(mw: Maybe<&2, Word(8n)>, +w: Nt.Wd, h: {Maybe.map(&2, Word(8n), Nt.Wd, b => Nt.Wd.word{8n, b}, mw) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  Sigma<&2, &2, Word(8n), by => K.P2({mw == Some{by} : Maybe<&2, Word(8n)>}, {Nt.Wd.word{8n, by} == w : Nt.Wd})>:
  match mw h:
    case Some{+by} h0:
      (by, ({==}, K.some.inj(Nt.Wd, Nt.Wd.word{8n, by}, w, h0)))
    case None{} h0:
      K.none.some(Nt.Wd, Sigma<&2, &2, Word(8n), by => K.P2({None{} == Some{by} : Maybe<&2, Word(8n)>}, {Nt.Wd.word{8n, by} == w : Nt.Wd})>, w, h0)

def mem.byte.decode.word.ext(+a: Nat, +rem: Nat, +w: Nt.Wd, +m: Mm.Buffers, +by: Word(8n),
  +ew: {Nt.Wd.word{8n, by} == w : Nt.Wd},
  ext: Sigma<&2, &2, U32, l =>
    K.P2(F.At(m, 1, O.Right(Gr.U(Nat.add(Q.times2(3n, a), rem)), 2n), l),
      {U32.and(O.Right(l, Mw.Bits(O.Left(Gr.U(Nat.add(Q.times2(3n, a), rem)), 3n))), 255) == U32{Sd.Word.resize(8n, 32n, by)} : U32})>) ->
  Sigma<&2, &2, Word(8n), by0 => Sigma<&2, &2, U32, l =>
    K.P2({Nt.Wd.word{8n, by0} == w : Nt.Wd},
      K.P2(F.At(m, 1, O.Right(Gr.U(Nat.add(Q.times2(3n, a), rem)), 2n), l),
        {U32.and(O.Right(l, Mw.Bits(O.Left(Gr.U(Nat.add(Q.times2(3n, a), rem)), 3n))), 255) == U32{Sd.Word.resize(8n, 32n, by0)} : U32}))>>:
  (+l, e1) = ext
  (by, (l, (ew, e1)))

def mem.byte.decode.word.got(+bs: Re.Bs(), +a: Nat, +rem: Nat, +w: Nt.Wd, +wl: U32, +wh: U32, +m: Mm.Buffers,
  +ha29: {N.fits(29n, a) == True{} : Bool}, +hrem: {Nat.is_lt(rem, 8n) == True{} : Bool},
  hstarts: Re.Starts(bs, Re.Four(wl, Re.Four(wh, Nil{}))),
  hholds: W.Holds(m, 1, St.At(a), wl, wh),
  got: Sigma<&2, &2, Word(8n), by => K.P2({List.get(&2, Word(8n), bs, rem) == Some{by} : Maybe<&2, Word(8n)>}, {Nt.Wd.word{8n, by} == w : Nt.Wd})>) ->
  Sigma<&2, &2, Word(8n), by => Sigma<&2, &2, U32, l =>
    K.P2({Nt.Wd.word{8n, by} == w : Nt.Wd},
      K.P2(F.At(m, 1, O.Right(Gr.U(Nat.add(Q.times2(3n, a), rem)), 2n), l),
        {U32.and(O.Right(l, Mw.Bits(O.Left(Gr.U(Nat.add(Q.times2(3n, a), rem)), 3n))), 255) == U32{Sd.Word.resize(8n, 32n, by)} : U32}))>>:
  (+by, g1) = got
  (+elg, ew) = g1
  +hg4 = starts.get(bs, Re.Four(wl, Re.Four(wh, Nil{})), rem, by, hstarts, elg)
  mem.byte.decode.word.ext(a, rem, w, m, by, ew, byte.four.extract(rem, a, wl, wh, m, by, ha29, hholds, hg4, hrem))

def mem.byte.decode.word(mw: Nt.Wd, +a: Nat, +rem: Nat, +w: Nt.Wd, +n: Re.Nums, +m: Mm.Buffers,
  +ha29: {N.fits(29n, a) == True{} : Bool}, +hrem: {Nat.is_lt(rem, 8n) == True{} : Bool},
  hhas: St.Has(n, mw, m, 1, a),
  hrg: {Nt.Raw.get(Some{mw}, rem) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  Sigma<&2, &2, Word(8n), by => Sigma<&2, &2, U32, l =>
    K.P2({Nt.Wd.word{8n, by} == w : Nt.Wd},
      K.P2(F.At(m, 1, O.Right(Gr.U(Nat.add(Q.times2(3n, a), rem)), 2n), l),
        {U32.and(O.Right(l, Mw.Bits(O.Left(Gr.U(Nat.add(Q.times2(3n, a), rem)), 3n))), 255) == U32{Sd.Word.resize(8n, 32n, by)} : U32}))>>:
  match mw hhas hrg:
    case Nt.Wd.raw{+bs} Tuple{+wl, Tuple{+wh, Tuple{hstarts, hholds}}} hrg0:
      mem.byte.decode.word.got(bs, a, rem, w, wl, wh, m, ha29, hrem, hstarts, hholds, raw.get.by(List.get(&2, Word(8n), bs, rem), w, hrg0))
    case Nt.Wd.ptr{_, _, _, _} _ h0: K.none.some(Nt.Wd, Sigma<&2, &2, Word(8n), by => Sigma<&2, &2, U32, l => K.P2({Nt.Wd.word{8n, by} == w : Nt.Wd}, K.P2(F.At(m, 1, O.Right(Gr.U(Nat.add(Q.times2(3n, a), rem)), 2n), l), {U32.and(O.Right(l, Mw.Bits(O.Left(Gr.U(Nat.add(Q.times2(3n, a), rem)), 3n))), 255) == U32{Sd.Word.resize(8n, 32n, by)} : U32}))>>, w, h0)
    case Nt.Wd.ctor{_} _ h0: K.none.some(Nt.Wd, Sigma<&2, &2, Word(8n), by => Sigma<&2, &2, U32, l => K.P2({Nt.Wd.word{8n, by} == w : Nt.Wd}, K.P2(F.At(m, 1, O.Right(Gr.U(Nat.add(Q.times2(3n, a), rem)), 2n), l), {U32.and(O.Right(l, Mw.Bits(O.Left(Gr.U(Nat.add(Q.times2(3n, a), rem)), 3n))), 255) == U32{Sd.Word.resize(8n, 32n, by)} : U32}))>>, w, h0)
    case Nt.Wd.odd{_} _ h0: K.none.some(Nt.Wd, Sigma<&2, &2, Word(8n), by => Sigma<&2, &2, U32, l => K.P2({Nt.Wd.word{8n, by} == w : Nt.Wd}, K.P2(F.At(m, 1, O.Right(Gr.U(Nat.add(Q.times2(3n, a), rem)), 2n), l), {U32.and(O.Right(l, Mw.Bits(O.Left(Gr.U(Nat.add(Q.times2(3n, a), rem)), 3n))), 255) == U32{Sd.Word.resize(8n, 32n, by)} : U32}))>>, w, h0)
    case Nt.Wd.lab{_} _ h0: K.none.some(Nt.Wd, Sigma<&2, &2, Word(8n), by => Sigma<&2, &2, U32, l => K.P2({Nt.Wd.word{8n, by} == w : Nt.Wd}, K.P2(F.At(m, 1, O.Right(Gr.U(Nat.add(Q.times2(3n, a), rem)), 2n), l), {U32.and(O.Right(l, Mw.Bits(O.Left(Gr.U(Nat.add(Q.times2(3n, a), rem)), 3n))), 255) == U32{Sd.Word.resize(8n, 32n, by)} : U32}))>>, w, h0)
    case Nt.Wd.rfl{} _ h0: K.none.some(Nt.Wd, Sigma<&2, &2, Word(8n), by => Sigma<&2, &2, U32, l => K.P2({Nt.Wd.word{8n, by} == w : Nt.Wd}, K.P2(F.At(m, 1, O.Right(Gr.U(Nat.add(Q.times2(3n, a), rem)), 2n), l), {U32.and(O.Right(l, Mw.Bits(O.Left(Gr.U(Nat.add(Q.times2(3n, a), rem)), 3n))), 255) == U32{Sd.Word.resize(8n, 32n, by)} : U32}))>>, w, h0)
    case Nt.Wd.opq{} _ h0: K.none.some(Nt.Wd, Sigma<&2, &2, Word(8n), by => Sigma<&2, &2, U32, l => K.P2({Nt.Wd.word{8n, by} == w : Nt.Wd}, K.P2(F.At(m, 1, O.Right(Gr.U(Nat.add(Q.times2(3n, a), rem)), 2n), l), {U32.and(O.Right(l, Mw.Bits(O.Left(Gr.U(Nat.add(Q.times2(3n, a), rem)), 3n))), 255) == U32{Sd.Word.resize(8n, 32n, by)} : U32}))>>, w, h0)
    case Nt.Wd.nil{} _ h0: K.none.some(Nt.Wd, Sigma<&2, &2, Word(8n), by => Sigma<&2, &2, U32, l => K.P2({Nt.Wd.word{8n, by} == w : Nt.Wd}, K.P2(F.At(m, 1, O.Right(Gr.U(Nat.add(Q.times2(3n, a), rem)), 2n), l), {U32.and(O.Right(l, Mw.Bits(O.Left(Gr.U(Nat.add(Q.times2(3n, a), rem)), 3n))), 255) == U32{Sd.Word.resize(8n, 32n, by)} : U32}))>>, w, h0)
    case Nt.Wd.nat{_} _ h0: K.none.some(Nt.Wd, Sigma<&2, &2, Word(8n), by => Sigma<&2, &2, U32, l => K.P2({Nt.Wd.word{8n, by} == w : Nt.Wd}, K.P2(F.At(m, 1, O.Right(Gr.U(Nat.add(Q.times2(3n, a), rem)), 2n), l), {U32.and(O.Right(l, Mw.Bits(O.Left(Gr.U(Nat.add(Q.times2(3n, a), rem)), 3n))), 255) == U32{Sd.Word.resize(8n, 32n, by)} : U32}))>>, w, h0)
    case Nt.Wd.word{_, _} _ h0: K.none.some(Nt.Wd, Sigma<&2, &2, Word(8n), by => Sigma<&2, &2, U32, l => K.P2({Nt.Wd.word{8n, by} == w : Nt.Wd}, K.P2(F.At(m, 1, O.Right(Gr.U(Nat.add(Q.times2(3n, a), rem)), 2n), l), {U32.and(O.Right(l, Mw.Bits(O.Left(Gr.U(Nat.add(Q.times2(3n, a), rem)), 3n))), 255) == U32{Sd.Word.resize(8n, 32n, by)} : U32}))>>, w, h0)
    case Nt.Wd.u32{_} _ h0: K.none.some(Nt.Wd, Sigma<&2, &2, Word(8n), by => Sigma<&2, &2, U32, l => K.P2({Nt.Wd.word{8n, by} == w : Nt.Wd}, K.P2(F.At(m, 1, O.Right(Gr.U(Nat.add(Q.times2(3n, a), rem)), 2n), l), {U32.and(O.Right(l, Mw.Bits(O.Left(Gr.U(Nat.add(Q.times2(3n, a), rem)), 3n))), 255) == U32{Sd.Word.resize(8n, 32n, by)} : U32}))>>, w, h0)
    case Nt.Wd.fun{_} _ h0: K.none.some(Nt.Wd, Sigma<&2, &2, Word(8n), by => Sigma<&2, &2, U32, l => K.P2({Nt.Wd.word{8n, by} == w : Nt.Wd}, K.P2(F.At(m, 1, O.Right(Gr.U(Nat.add(Q.times2(3n, a), rem)), 2n), l), {U32.and(O.Right(l, Mw.Bits(O.Left(Gr.U(Nat.add(Q.times2(3n, a), rem)), 3n))), 255) == U32{Sd.Word.resize(8n, 32n, by)} : U32}))>>, w, h0)
    case Nt.Wd.exp{_} _ h0: K.none.some(Nt.Wd, Sigma<&2, &2, Word(8n), by => Sigma<&2, &2, U32, l => K.P2({Nt.Wd.word{8n, by} == w : Nt.Wd}, K.P2(F.At(m, 1, O.Right(Gr.U(Nat.add(Q.times2(3n, a), rem)), 2n), l), {U32.and(O.Right(l, Mw.Bits(O.Left(Gr.U(Nat.add(Q.times2(3n, a), rem)), 3n))), 255) == U32{Sd.Word.resize(8n, 32n, by)} : U32}))>>, w, h0)
    case Nt.Wd.none{} _ h0: K.none.some(Nt.Wd, Sigma<&2, &2, Word(8n), by => Sigma<&2, &2, U32, l => K.P2({Nt.Wd.word{8n, by} == w : Nt.Wd}, K.P2(F.At(m, 1, O.Right(Gr.U(Nat.add(Q.times2(3n, a), rem)), 2n), l), {U32.and(O.Right(l, Mw.Bits(O.Left(Gr.U(Nat.add(Q.times2(3n, a), rem)), 3n))), 255) == U32{Sd.Word.resize(8n, 32n, by)} : U32}))>>, w, h0)
    case Nt.Wd.hdr{_, _} _ h0: K.none.some(Nt.Wd, Sigma<&2, &2, Word(8n), by => Sigma<&2, &2, U32, l => K.P2({Nt.Wd.word{8n, by} == w : Nt.Wd}, K.P2(F.At(m, 1, O.Right(Gr.U(Nat.add(Q.times2(3n, a), rem)), 2n), l), {U32.and(O.Right(l, Mw.Bits(O.Left(Gr.U(Nat.add(Q.times2(3n, a), rem)), 3n))), 255) == U32{Sd.Word.resize(8n, 32n, by)} : U32}))>>, w, h0)
    case Nt.Wd.fwd{_} _ h0: K.none.some(Nt.Wd, Sigma<&2, &2, Word(8n), by => Sigma<&2, &2, U32, l => K.P2({Nt.Wd.word{8n, by} == w : Nt.Wd}, K.P2(F.At(m, 1, O.Right(Gr.U(Nat.add(Q.times2(3n, a), rem)), 2n), l), {U32.and(O.Right(l, Mw.Bits(O.Left(Gr.U(Nat.add(Q.times2(3n, a), rem)), 3n))), 255) == U32{Sd.Word.resize(8n, 32n, by)} : U32}))>>, w, h0)
    case Nt.Wd.adr{_} _ h0: K.none.some(Nt.Wd, Sigma<&2, &2, Word(8n), by => Sigma<&2, &2, U32, l => K.P2({Nt.Wd.word{8n, by} == w : Nt.Wd}, K.P2(F.At(m, 1, O.Right(Gr.U(Nat.add(Q.times2(3n, a), rem)), 2n), l), {U32.and(O.Right(l, Mw.Bits(O.Left(Gr.U(Nat.add(Q.times2(3n, a), rem)), 3n))), 255) == U32{Sd.Word.resize(8n, 32n, by)} : U32}))>>, w, h0)
    case Nt.Wd.num{_} _ h0: K.none.some(Nt.Wd, Sigma<&2, &2, Word(8n), by => Sigma<&2, &2, U32, l => K.P2({Nt.Wd.word{8n, by} == w : Nt.Wd}, K.P2(F.At(m, 1, O.Right(Gr.U(Nat.add(Q.times2(3n, a), rem)), 2n), l), {U32.and(O.Right(l, Mw.Bits(O.Left(Gr.U(Nat.add(Q.times2(3n, a), rem)), 3n))), 255) == U32{Sd.Word.resize(8n, 32n, by)} : U32}))>>, w, h0)
    case Nt.Wd.arr{_, _, _, _} _ h0: K.none.some(Nt.Wd, Sigma<&2, &2, Word(8n), by => Sigma<&2, &2, U32, l => K.P2({Nt.Wd.word{8n, by} == w : Nt.Wd}, K.P2(F.At(m, 1, O.Right(Gr.U(Nat.add(Q.times2(3n, a), rem)), 2n), l), {U32.and(O.Right(l, Mw.Bits(O.Left(Gr.U(Nat.add(Q.times2(3n, a), rem)), 3n))), 255) == U32{Sd.Word.resize(8n, 32n, by)} : U32}))>>, w, h0)
    case Nt.Wd.flat{_, _} _ h0: K.none.some(Nt.Wd, Sigma<&2, &2, Word(8n), by => Sigma<&2, &2, U32, l => K.P2({Nt.Wd.word{8n, by} == w : Nt.Wd}, K.P2(F.At(m, 1, O.Right(Gr.U(Nat.add(Q.times2(3n, a), rem)), 2n), l), {U32.and(O.Right(l, Mw.Bits(O.Left(Gr.U(Nat.add(Q.times2(3n, a), rem)), 3n))), 255) == U32{Sd.Word.resize(8n, 32n, by)} : U32}))>>, w, h0)
    case Nt.Wd.slot{_, _} _ h0: K.none.some(Nt.Wd, Sigma<&2, &2, Word(8n), by => Sigma<&2, &2, U32, l => K.P2({Nt.Wd.word{8n, by} == w : Nt.Wd}, K.P2(F.At(m, 1, O.Right(Gr.U(Nat.add(Q.times2(3n, a), rem)), 2n), l), {U32.and(O.Right(l, Mw.Bits(O.Left(Gr.U(Nat.add(Q.times2(3n, a), rem)), 3n))), 255) == U32{Sd.Word.resize(8n, 32n, by)} : U32}))>>, w, h0)

def mem.byte.if.true(ok: Bool, +ws: List<&2, Nt.Wd>, +a: Nat, +rem: Nat, +w: Nt.Wd,
  h: {Nt.Raw.get(Nt.Mem.load.if(ok, ws, a), rem) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  K.P2({ok == True{} : Bool}, {Nt.Raw.get(Some{Nt.Mem.get(ws, a)}, rem) == Some{w} : Maybe<&2, Nt.Wd>}):
  match ok h:
    case True{} h0:
      ({==}, h0)
    case False{} h0:
      K.none.some(Nt.Wd, K.P2({False{} == True{} : Bool}, {Nt.Raw.get(Some{Nt.Mem.get(ws, a)}, rem) == Some{w} : Maybe<&2, Nt.Wd>}), w, h0)

def mem.byte.decode.place.pack(+a: Nat, +rem: Nat, +w: Nt.Wd, +xl: U32, +yl: U32, +n: Re.Nums, +m: Mm.Buffers,
  +eaddr: {U32.add(xl, yl) == Gr.U(Nat.add(Q.times2(3n, a), rem)) : U32},
  dec: Sigma<&2, &2, Word(8n), by => Sigma<&2, &2, U32, l =>
    K.P2({Nt.Wd.word{8n, by} == w : Nt.Wd},
      K.P2(F.At(m, 1, O.Right(Gr.U(Nat.add(Q.times2(3n, a), rem)), 2n), l),
        {U32.and(O.Right(l, Mw.Bits(O.Left(Gr.U(Nat.add(Q.times2(3n, a), rem)), 3n))), 255) == U32{Sd.Word.resize(8n, 32n, by)} : U32}))>>) ->
  Sigma<&2, &2, U32, rl => Sigma<&2, &2, U32, rh => Sigma<&2, &2, U32, l =>
    K.P2(Re.Is(n, w, rl, rh),
      K.P2(F.At(m, 1, O.Right(U32.add(xl, yl), 2n), l),
        K.P2({U32.and(O.Right(l, Mw.Bits(O.Left(U32.add(xl, yl), 3n))), 255) == rl : U32},
             {Wo.High(Wo.Kind.word(8n), 16) == rh : U32})))>>>:
  (+by, d1) = dec
  (+l, d2) = d1
  (+ew, d3) = d2
  (hat, eext) = d3
  +rl : U32 = U32{Sd.Word.resize(8n, 32n, by)}
  +rh = Wo.High(Wo.Kind.word(8n), 16)
  +rw : Re.Is(n, w, rl, rh) =
    (%ew : Re.Is(n, _, rl, rh);
     (({==}, Unit{}),
      (Equal.sym(U32, Re.Number(n, Cd.Word32.k{rl}), rl, number.k(n, rl)),
       Equal.sym(U32, Re.Number(n, Cd.Word32.k{rh}), rh, number.k(n, rh)))))
  (rl, (rh, (l, (rw,
    ((%Equal.sym(U32, U32.add(xl, yl), Gr.U(Nat.add(Q.times2(3n, a), rem)), eaddr) : F.At(m, 1, O.Right(_, 2n), l); hat),
     ((%Equal.sym(U32, U32.add(xl, yl), Gr.U(Nat.add(Q.times2(3n, a), rem)), eaddr) : {U32.and(O.Right(l, Mw.Bits(O.Left(_, 3n))), 255) == rl : U32}; eext),
      {==}))))))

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
        K.P2({U32.and(O.Right(l, Mw.Bits(O.Left(U32.add(xl, yl), 3n))), 255) == rl : U32},
             {Wo.High(Wo.Kind.word(8n), 16) == rh : U32})))>>>:
  match p ep hb:
    case Nt.Place{+a, +rem} ep0 hb0:
      +sp = place.of.spec(off, b)
      +hrem : {Nat.is_lt(rem, 8n) == True{} : Bool} =
        (%ep0 : {Nat.is_lt(Place.rem(_), 8n) == True{} : Bool};
         K.p2.fst({Nat.is_lt(Place.rem(Nt.Place.of(off, b)), 8n) == True{} : Bool}, {Nat.add(Q.times2(3n, b), off) == Nat.add(Q.times2(3n, Place.a(Nt.Place.of(off, b))), Place.rem(Nt.Place.of(off, b))) : Nat}, sp))
      +eq_sum : {Nat.add(Q.times2(3n, b), off) == Nat.add(Q.times2(3n, a), rem) : Nat} =
        (%ep0 : {Nat.add(Q.times2(3n, b), off) == Nat.add(Q.times2(3n, Place.a(_)), Place.rem(_)) : Nat};
         K.p2.snd({Nat.is_lt(Place.rem(Nt.Place.of(off, b)), 8n) == True{} : Bool}, {Nat.add(Q.times2(3n, b), off) == Nat.add(Q.times2(3n, Place.a(Nt.Place.of(off, b))), Place.rem(Nt.Place.of(off, b))) : Nat}, sp))
      +eaddr : {U32.add(xl, yl) == Gr.U(Nat.add(Q.times2(3n, a), rem)) : U32} =
        (%Equal.sym(U32, xl, U32.shln(U32.from_nat(b), 3n), exl) : {U32.add(_, yl) == Gr.U(Nat.add(Q.times2(3n, a), rem)) : U32};
         %Equal.sym(U32, yl, U32.from_nat(off), eyl) : {U32.add(U32.shln(U32.from_nat(b), 3n), _) == Gr.U(Nat.add(Q.times2(3n, a), rem)) : U32};
         byte.addr.u32(b, off, a, rem, eq_sum))
      +hit = mem.byte.if.true(Nt.Mem.has(a, pg), ws, a, rem, w, hb0)
      +hhas = K.p2.fst({Nt.Mem.has(a, pg) == True{} : Bool}, {Nt.Raw.get(Some{Nt.Mem.get(ws, a)}, rem) == Some{w} : Maybe<&2, Nt.Wd>}, hit)
      +hrg = K.p2.snd({Nt.Mem.has(a, pg) == True{} : Bool}, {Nt.Raw.get(Some{Nt.Mem.get(ws, a)}, rem) == Some{w} : Maybe<&2, Nt.Wd>}, hit)
      +got = mem.has.get(n, ws, gs, pg, cap, oks, m, a, hhas, his)
      +ha29 = K.p2.fst({N.fits(29n, a) == True{} : Bool}, St.Has(n, Nt.Mem.get(ws, a), m, 1, a), got)
      +hhas_w = K.p2.snd({N.fits(29n, a) == True{} : Bool}, St.Has(n, Nt.Mem.get(ws, a), m, 1, a), got)
      mem.byte.decode.place.pack(a, rem, w, xl, yl, n, m, eaddr, mem.byte.decode.word(Nt.Mem.get(ws, a), a, rem, w, n, m, ha29, hrem, hhas_w, hrg))

def byte.turn(+xr: Cd.Ref, +yr: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +rh: U32, +l: U32, +m: Mm.Buffers,
  +nax: NotAny(xr), +nay: NotAny(yr),
  +hat: F.At(m, 1, O.Right(U32.add(xl, yl), 2n), l),
  +erl: {U32.and(O.Right(l, Mw.Bits(O.Left(U32.add(xl, yl), 3n))), 255) == rl : U32},
  +erh: {Wo.High(Wo.Kind.word(8n), 16) == rh : U32},
  +ws: List<&2, Lo.Low>, +m2: Mm.Buffers, +x1: U32, +x2: U32, +y1: U32, +y2: U32,
  +lw: Lo.Lows(ws, m, m2), vx: IsVal(xr, xl, xh, x1, x2), vy: IsVal(yr, yl, yh, y1, y2)) ->
  GiveTurn(Ma.Op.byte{}, x1, x2, y1, y2, rl, rh, m2):
  +eqx = isval.eq(xr, xl, xh, x1, x2, nax, vx)
  +eqy = isval.eq(yr, yl, yh, y1, y2, nay, vy)
  +ex1 = K.p2.fst({x1 == xl : U32}, {x2 == xh : U32}, eqx)
  +ey1 = K.p2.fst({y1 == yl : U32}, {y2 == yh : U32}, eqy)
  +s1 = same1.low(ws, m, m2, lw)
  +hat2 : F.At(m2, 1, O.Right(U32.add(x1, y1), 2n), l) =
    (%Equal.sym(U32, x1, xl, ex1) : F.At(m2, 1, O.Right(U32.add(_, y1), 2n), l);
     %Equal.sym(U32, y1, yl, ey1) : F.At(m2, 1, O.Right(U32.add(xl, _), 2n), l);
     Equal.trans(Maybe<&2, U32>, Me.Read(m2, 1, O.Right(U32.add(xl, yl), 2n)), Me.Read(m, 1, O.Right(U32.add(xl, yl), 2n)), Some{l},
       same1.read(m, m2, O.Right(U32.add(xl, yl), 2n), s1), hat))
  +erl2 : {U32.and(O.Right(l, Mw.Bits(O.Left(U32.add(x1, y1), 3n))), 255) == rl : U32} =
    (%Equal.sym(U32, x1, xl, ex1) : {U32.and(O.Right(l, Mw.Bits(O.Left(U32.add(_, y1), 3n))), 255) == rl : U32};
     %Equal.sym(U32, y1, yl, ey1) : {U32.and(O.Right(l, Mw.Bits(O.Left(U32.add(xl, _), 3n))), 255) == rl : U32}; erl)
  %erl2 : GiveTurn(Ma.Op.byte{}, x1, x2, y1, y2, _, rh, m2)
  %erh : GiveTurn(Ma.Op.byte{}, x1, x2, y1, y2, U32.and(O.Right(l, Mw.Bits(O.Left(U32.add(x1, y1), 3n))), 255), _, m2)
  give.turn.plain(Ma.Op.byte{}, x1, x2, y1, y2, U32.and(O.Right(l, Mw.Bits(O.Left(U32.add(x1, y1), 3n))), 255), Wo.High(Wo.Kind.word(8n), 16), m2, ({==}, {==}),
    Rs.byte(x1, x2, y1, y2, m2, l, hat2))

def byte.put.run(+xr: Cd.Ref, +yr: Cd.Ref, +d: Nat, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +w: Nt.Wd, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +mgs: List<&2, Maybe<&2, Nat>>, +mxs: Md.Bytes(), +mqs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs_d: Li.Le(List.length(&2, Nt.Wd, vs), d),
  +hd: Li.Le(1n+d, top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +nax: NotAny(xr), +nay: NotAny(yr), +hcomp: Compat(xr, yr), +rbx: RefBound(xr, top), +rby: RefBound(yr, top),
  rmx: RefMatch(xr, n, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank), xl, xh),
  rmy: RefMatch(yr, n, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank), yl, yh),
  hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  hb: Bl.Block(Out.xs(Cd.Give(Ma.Op.byte{}, xr, yr, d, r)), n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, mgs, mxs, mqs),
  dec: Sigma<&2, &2, U32, rl => Sigma<&2, &2, U32, rh => Sigma<&2, &2, U32, l =>
    K.P2(Re.Is(n, w, rl, rh),
      K.P2(F.At(m, 1, O.Right(U32.add(xl, yl), 2n), l),
        K.P2({U32.and(O.Right(l, Mw.Bits(O.Left(U32.add(xl, yl), 3n))), 255) == rl : U32},
             {Wo.High(Wo.Kind.word(8n), 16) == rh : U32})))>>>) ->
  PutRes(n, top, two, s, vs, cs, bank, w, d, top, r, Cd.Give(Ma.Op.byte{}, xr, yr, d, r), 2n, c, m, pc, acc, mgs, mxs, mqs, most):
  (+rl, d1) = dec
  (+rh, d2) = d1
  (+l, d3) = d2
  (rw, d4) = d3
  (hat, d5) = d4
  (erl, erh) = d5
  give.step(Ma.Op.byte{}, xr, yr, d, r, n, top, two, s, vs, cs, bank, w, xl, xh, yl, yh, rl, rh, c, m, pc, kc, acc, mgs, mxs, mqs, most,
    hgs, hvs_d, hd, hsp, hcomp, rbx, rby, rmx, rmy, rw,
    +m_ws => +m2 => +x1 => +x2 => +y1 => +y2 => lw => vx => vy => byte.turn(xr, yr, xl, xh, yl, yh, rl, rh, l, m, nax, nay, hat, erl, erh, m_ws, m2, x1, x2, y1, y2, lw, vx, vy),
    hi, hb, at)

def byte.put.of(+xr: Cd.Ref, +yr: Cd.Ref, +d: Nat, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32,
  +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +oks: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  xw: Nt.Wd, yw: Nt.Wd, +w: Nt.Wd, +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +mgs: List<&2, Maybe<&2, Nat>>, +mxs: Md.Bytes(), +mqs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, gs), 8n),
  +hvs_d: Li.Le(List.length(&2, Nt.Wd, vs), d),
  +hd: Li.Le(1n+d, top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +nax: NotAny(xr), +nay: NotAny(yr), +hcomp: Compat(xr, yr), +rbx: RefBound(xr, top), +rby: RefBound(yr, top),
  rmx: RefMatch(xr, n, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank), xl, xh),
  rmy: RefMatch(yr, n, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank), yl, yh),
  rx: Re.Is(n, xw, xl, xh), ry: Re.Is(n, yw, yl, yh),
  hb_run: {Nt.Exp.byte.run(ws, pg, Some{xw}, Some{yw}) == Some{w} : Maybe<&2, Nt.Wd>},
  +hi: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, m),
  hb: Bl.Block(Out.xs(Cd.Give(Ma.Op.byte{}, xr, yr, d, r)), n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, mgs, mxs, mqs)) ->
  PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Give(Ma.Op.byte{}, xr, yr, d, r), 2n, c, m, pc, acc, mgs, mxs, mqs, most):
  match xw yw rx ry hb_run:
    case Nt.Wd.adr{+b} Nt.Wd.num{+off} Tuple{_, Tuple{+exlo, _}} Tuple{_, Tuple{+eylo, _}} hb0:
      (_, hi1) = hi
      (_, hi2) = hi1
      (his, _) = hi2
      +exl : {xl == U32.shln(U32.from_nat(b), 3n) : U32} =
        Equal.trans(U32, xl, Re.Number(n, Cd.Word32.k{U32.shln(U32.from_nat(b), 3n)}), U32.shln(U32.from_nat(b), 3n), exlo, number.k(n, U32.shln(U32.from_nat(b), 3n)))
      +eyl : {yl == U32.from_nat(off) : U32} =
        Equal.trans(U32, yl, Re.Number(n, Cd.Word32.k{U32.from_nat(off)}), U32.from_nat(off), eylo, number.k(n, U32.from_nat(off)))
      byte.put.run(xr, yr, d, r, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, xl, xh, yl, yh, c, m, pc, kc, acc, mgs, mxs, mqs, most,
        hgs, hvs_d, hd, hsp, nax, nay, hcomp, rbx, rby, rmx, rmy, hi, hb, at,
        mem.byte.decode.place(Nt.Place.of(off, b), b, off, w, xl, yl, n, ws, gs, pg, cap, oks, m, {==}, exl, eyl, hb0, his))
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
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +nax: NotAny(xr), +nay: NotAny(yr), +hcomp: Compat(xr, yr), +rbx: RefBound(xr, top), +rby: RefBound(yr, top),
  rmx: RefMatch(xr, n, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank), xl, xh),
  rmy: RefMatch(yr, n, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank), yl, yh),
  rx: Re.Is(n, xw, xl, xh), ry: Re.Is(n, yw, yl, yh),
  hb_run: {Nt.Exp.byte.run(ws, pg, Some{xw}, Some{yw}) == Some{w} : Maybe<&2, Nt.Wd>},
  hi: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, m),
  hb: Bl.Block(Out.xs(Cd.Give(Ma.Op.byte{}, xr, yr, d, r)), n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, mgs, mxs, mqs)) ->
  PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, Cd.Give(Ma.Op.byte{}, xr, yr, d, r), 2n, c, m, pc, acc, mgs, mxs, mqs, most):
  byte.put.of(xr, yr, d, r, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, xw, yw, w, xl, xh, yl, yh, c, m, pc, kc, acc, mgs, mxs, mqs, most,
    hgs, hvs_d, hd, hsp, nax, nay, hcomp, rbx, rby, rmx, rmy, rx, ry, hb_run, hi, hb, at)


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

# Universal aliases for single-node callers
def OpTurn(+n: Re.Nums) -> Type:
  @+o: Nt.Op -> OpTurn1(o, n)

def TestVal(+n: Re.Nums) -> Type:
  @+o: Nt.Test -> TestVal1(o, n)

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

# Step-count bound for Test.steps (every test emits at most 2 steps => <= 4 model steps)
def count.is.len.go(b: Bool, +x: Cd.Ref, +y: Cd.Ref, +u: U32) ->
  {List.length(&2, Cd.Step, Bool.pick(List<&2, Cd.Step>, b, [Cd.Step.need{Ma.Op.high{}, x, Cd.Const(47, u)}], Cd.Never(x))) == 1n : Nat}:
  match b:
    case True{}: {==}
    case False{}: {==}

def count.is.len1(n: Nat, +x: Cd.Ref) -> {List.length(&2, Cd.Step, Cd.Count.is(n, x)) == 1n : Nat}:
  match n:
    case 0n: {==}
    case 1n++p: count.is.len.go(Nat.is_lt(p, 15n), x, x, U32.or(32, U32.from_nat(1n+p)))

def cell.is.len.go(b: Bool, +k: Re.Bs(), +x: Cd.Ref, +u: U32) ->
  {List.length(&2, Cd.Step, Bool.pick(List<&2, Cd.Step>, b, [Cd.Step.need{Ma.Op.high{}, x, Cd.Ref.const{Cd.Word32.k{4294967215}, Cd.Word32.high{k, u}}}], Cd.Never(x))) == 1n : Nat}:
  match b:
    case True{}: {==}
    case False{}: {==}

def cell.is.len1(n: Nat, +k: Re.Bs(), +x: Cd.Ref) -> {List.length(&2, Cd.Step, Cd.Cell.is(n, k, x)) == 1n : Nat}:
  match n:
    case 0n: {==}
    case 1n++p: cell.is.len.go(Nat.is_lt(p, 15n), k, x, U32.or(32, U32.from_nat(1n+p)))

def special.is.le1(s: Nt.Special, +x: Cd.Ref) -> Li.Le(List.length(&2, Cd.Step, Cd.Special.is(s, x)), 1n):
  match s:
    case Nt.Special.zero{}: {==}
    case Nt.Special.succ{}: {==}
    case Nt.Special.wnil{}: {==}
    case Nt.Special.wcon{}: {==}
    case Nt.Special.u32{}: {==}
    case Nt.Special.none{}: {==}

def list.len.append(-A: Data, xs: List<&2, A>, +ys: List<&2, A>) ->
  {List.length(&2, A, List.append(&2, A, xs, ys)) == Nat.add(List.length(&2, A, xs), List.length(&2, A, ys)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, rest}:
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, A, List.append(&2, A, rest, ys)), Nat.add(List.length(&2, A, rest), List.length(&2, A, ys)),
        list.len.append(A, rest, ys))

def fields.is.le2(s: Nt.Special, +n: Nat, +x: Cd.Ref) -> Li.Le(List.length(&2, Cd.Step, Cd.Fields.is(s, n, x)), 2n):
  match s:
    case Nt.Special.none{}:
      %Equal.sym(Nat, List.length(&2, Cd.Step, Cd.Count.is(n, x)), 1n, count.is.len1(n, x)) : Li.Le(_, 2n)
      {==}
    case Nt.Special.zero{}:
      %Equal.sym(Nat, List.length(&2, Cd.Step, Cd.Count.is(n, x)), 1n, count.is.len1(n, x)) : Li.Le(1n+_, 2n)
      {==}
    case Nt.Special.succ{}:
      %Equal.sym(Nat, List.length(&2, Cd.Step, Cd.Count.is(n, x)), 1n, count.is.len1(n, x)) : Li.Le(1n+_, 2n)
      {==}
    case Nt.Special.wnil{}:
      %Equal.sym(Nat, List.length(&2, Cd.Step, Cd.Count.is(n, x)), 1n, count.is.len1(n, x)) : Li.Le(1n+_, 2n)
      {==}
    case Nt.Special.wcon{}:
      %Equal.sym(Nat, List.length(&2, Cd.Step, Cd.Count.is(n, x)), 1n, count.is.len1(n, x)) : Li.Le(1n+_, 2n)
      {==}
    case Nt.Special.u32{}:
      %Equal.sym(Nat, List.length(&2, Cd.Step, Cd.Count.is(n, x)), 1n, count.is.len1(n, x)) : Li.Le(1n+_, 2n)
      {==}

def pick.list.le1(b: Bool, +xs: List<&2, Cd.Step>, hle: Li.Le(List.length(&2, Cd.Step, xs), 1n)) ->
  Li.Le(List.length(&2, Cd.Step, Bool.pick(List<&2, Cd.Step>, b, xs, Nil{})), 1n):
  match b:
    case True{}: hle
    case False{}: {==}

def exact.is.le2(+s: Nt.Special, +n: Nat, +k: Re.Bs(), +x: Cd.Ref) -> Li.Le(List.length(&2, Cd.Step, Cd.Exact.is(s, n, k, x)), 2n):
  +p = Bool.pick(List<&2, Cd.Step>, Nat.is_eq(Cd.Special.count(s), n), Cd.Special.is(s, x), Nil{})
  +c = Cd.Cell.is(n, k, x)
  %Equal.sym(Nat, List.length(&2, Cd.Step, List.append(&2, Cd.Step, p, c)), Nat.add(List.length(&2, Cd.Step, p), List.length(&2, Cd.Step, c)), list.len.append(Cd.Step, p, c)) : Li.Le(_, 2n)
  %Equal.sym(Nat, List.length(&2, Cd.Step, c), 1n, cell.is.len1(n, k, x)) : Li.Le(Nat.add(List.length(&2, Cd.Step, p), _), 2n)
  +hp = pick.list.le1(Nat.is_eq(Cd.Special.count(s), n), Cd.Special.is(s, x), special.is.le1(s, x))
  Li.le([List.length(&2, Cd.Step, p)], [Li.Two{Li.E.v{0n}, Li.E.k{1n}}], Li.E.a{Li.E.v{0n}, Li.E.k{1n}}, Li.E.k{2n}, (hp, Unit{}), {==})

def rel.steps.le2(r: Nt.Rel, +x: Cd.Ref, +y: Cd.Ref) -> Li.Le(List.length(&2, Cd.Step, Cd.Rel.steps(r, x, y)), 2n):
  match r:
    case Nt.Rel.eq{}: {==}
    case Nt.Rel.lt{}: {==}
    case Nt.Rel.bit{}: {==}

def test.steps.len_le2(o: Nt.Test, +x: Cd.Ref, +y: Cd.Ref) -> Li.Le(List.length(&2, Cd.Step, Cd.Test.steps(o, x, y)), 2n):
  match o:
    case Nt.Test.eq{}: {==}
    case Nt.Test.lt{}: {==}
    case Nt.Test.is_ctor{}: {==}
    case Nt.Test.ctor{+k}:
      +p = Cd.Special.is(Nt.Special.of(k), x)
      +c : List<&2, Cd.Step> = [Cd.Step.need{Ma.Op.kind{}, x, Cd.Label(k)}]
      %Equal.sym(Nat, List.length(&2, Cd.Step, List.append(&2, Cd.Step, p, c)), Nat.add(List.length(&2, Cd.Step, p), 1n), list.len.append(Cd.Step, p, c)) : Li.Le(_, 2n)
      Li.le([List.length(&2, Cd.Step, p)], [Li.Two{Li.E.v{0n}, Li.E.k{1n}}], Li.E.a{Li.E.v{0n}, Li.E.k{1n}}, Li.E.k{2n}, (special.is.le1(Nt.Special.of(k), x), Unit{}), {==})
    case Nt.Test.count{k, n}: fields.is.le2(Nt.Special.of(k), n, x)
    case Nt.Test.exact{+k, n}: exact.is.le2(Nt.Special.of(k), n, k, x)
    case Nt.Test.is_pair{}: {==}
    case Nt.Test.pair{_}: {==}
    case Nt.Test.live{}: {==}
    case Nt.Test.fun{}: {==}
    case Nt.Test.exp{}: {==}
    case Nt.Test.is_lab{}: {==}
    case Nt.Test.lab{_}: {==}
    case Nt.Test.same{}: {==}
    case Nt.Test.rfl{}: {==}
    case Nt.Test.nil{}: {==}
    case Nt.Test.con{}: {==}
    case Nt.Test.none{}: {==}
    case Nt.Test.small{}: {==}
    case Nt.Test.bits{}: {==}
    case Nt.Test.num{_}: {==}
    case Nt.Test.rel{r}: rel.steps.le2(r, x, y)
    case Nt.Test.ptr{}: {==}
    case Nt.Test.data{}: {==}
    case Nt.Test.fwd{}: {==}
    case Nt.Test.arr{}: {==}
    case Nt.Test.unique{}: {==}

def double.le4(n: Nat, h: Li.Le(n, 2n)) -> Li.Le(Nat.double(n), 4n):
  match n h:
    case 0n _: {==}
    case 1n _: {==}
    case 2n _: {==}
    case 3n++p hf: K.ff(Li.Le(Nat.double(3n+p), 4n), hf)

def test.steps.budget(+o: Nt.Test, +x: Cd.Ref, +y: Cd.Ref) -> Li.Le(Nat.double(List.length(&2, Cd.Step, Cd.Test.steps(o, x, y))), 4n):
  double.le4(List.length(&2, Cd.Step, Cd.Test.steps(o, x, y)), test.steps.len_le2(o, x, y))

# Operand compatibility for Exp.ok2
def compat.ok2(ok: Bool, +xr: Cd.Ref, +yr: Cd.Ref, +n: Re.Nums, +m: Mm.Buffers, +fp: Nat,
  +xl: U32, +xh: U32, +yl: U32, +yh: U32,
  +eok: {Cd.Ref.leaves(xr) == ok : Bool},
  +hy: Bool.pick(Data, ok, Unit, {Cd.Ref.leaves(yr) == True{} : Bool}),
  rmx: RefMatch(xr, n, m, fp, xl, xh), rmy: RefMatch(yr, n, m, fp, yl, yh)) -> Compat(xr, yr):
  match ok eok hy:
    case True{} eok0 _:
      compat.leaves.l(xr, yr, n, m, fp, yl, yh, eok0, rmy)
    case False{} _ hy0:
      compat.leaves.r(xr, yr, n, m, fp, xl, xh, hy0, rmx)

# Single-instruction Ma.Op.move{}: copies operand rf into local d in <= 2 steps
def move.put(+rf: Cd.Ref, +d: Nat, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +w: Nt.Wd, +xl: U32, +xh: U32,
  +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +mgs: List<&2, Maybe<&2, Nat>>, +mxs: Md.Bytes(), +mqs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs_d: Li.Le(List.length(&2, Nt.Wd, vs), d),
  +hd: Li.Le(1n+d, top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +nax: NotAny(rf), +rbx: RefBound(rf, top),
  +rmx: RefMatch(rf, n, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank), xl, xh),
  rw: Re.Is(n, w, xl, xh),
  hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  hb: Bl.Block(Out.xs(Cd.Give(Ma.Op.move{}, rf, Cd.Ref.any{}, d, r)), n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, mgs, mxs, mqs)) ->
  PutRes(n, top, two, s, vs, cs, bank, w, d, top, r, Cd.Give(Ma.Op.move{}, rf, Cd.Ref.any{}, d, r), 2n, c, m, pc, acc, mgs, mxs, mqs, most):
  +fp = Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)
  give.step(Ma.Op.move{}, rf, Cd.Ref.any{}, d, r, n, top, two, s, vs, cs, bank, w, xl, xh, 0, 0, xl, xh, c, m, pc, kc, acc, mgs, mxs, mqs, most,
    hgs, hvs_d, hd, hsp, compat.any.r(rf, n, m, fp, xl, xh, rmx), rbx, Unit{}, rmx, Unit{}, rw,
    +ws => +m2 => +x1 => +x2 => +y1 => +y2 => _ => vx => _ =>
      +eqx = isval.eq(rf, xl, xh, x1, x2, nax, vx)
      +ex1 = K.p2.fst({x1 == xl : U32}, {x2 == xh : U32}, eqx)
      +ex2 = K.p2.snd({x1 == xl : U32}, {x2 == xh : U32}, eqx)
      (%ex1 : GiveTurn(Ma.Op.move{}, x1, x2, y1, y2, _, xh, m2);
       %ex2 : GiveTurn(Ma.Op.move{}, x1, x2, y1, y2, x1, _, m2);
       give.turn.plain(Ma.Op.move{}, x1, x2, y1, y2, x1, x2, m2, ({==}, {==}), V.move(x1, x2, y1, y2, m2))),
    hi, hb, at)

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
                        K.P2(Bool.pick(Data, ok, Unit, {Cd.Ref.leaves(rf) == True{} : Bool}),
                          K.P2(Li.Le(t, u),
                            K.P2(Li.Le(u, top),
                              K.P2(Li.Le(Out.top(r), top),
                                K.P2(Bl.Block(Out.xs(r), n, m1, JumpTarget(pc, Cd.Out.count(o), Cd.Out.count(r)), kc1),
                                  Aw.At(Md.Steps(k, c, most), m1, JumpTarget(pc, Cd.Out.count(o), Cd.Out.count(r)),
                                    U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs))))))))))))))))>>>>>

def need.of_put.some(+e: Nt.Exp, +ok: Bool, +t: Nat, +r: Cd.Out, +rf: Cd.Ref,
  +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +ew: Nt.Wd, +budget: Nat, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hvs_t: Li.Le(List.length(&2, Nt.Wd, vs), t),
  +ht_top: Li.Le(t, top),
  +htop_r: Li.Le(Out.top(r), top),
  +ep: {Cd.Exp.place(e, ok) == Some{rf} : Maybe<&2, Cd.Ref>},
  hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  hb: Bl.Block(Out.xs(r), n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs),
  pm: Sigma<&2, &2, U32, lo => Sigma<&2, &2, U32, hi0 =>
    K.P2(Re.Is(n, ew, lo, hi0),
      K.P2(RefMatch(rf, n, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank), lo, hi0),
        K.P2(RefBound(rf, List.length(&2, Nt.Wd, vs)),
          K.P2(NotAny(rf), Bool.pick(Data, ok, Unit, {Cd.Ref.leaves(rf) == True{} : Bool})))))>>) ->
  NeedRes(e, ok, t, r, n, top, two, s, vs, cs, bank, ew, budget, c, m, pc, acc, gs, xs, qs, most):
  (+el, p1) = pm
  (+eh, +p2) = p1
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +rew = K.p2.fst(Re.Is(n, ew, el, eh), K.P2(RefMatch(rf, n, m, fp, el, eh), K.P2(RefBound(rf, List.length(&2, Nt.Wd, vs)), K.P2(NotAny(rf), Bool.pick(Data, ok, Unit, {Cd.Ref.leaves(rf) == True{} : Bool})))), p2)
  +p3 = K.p2.snd(Re.Is(n, ew, el, eh), K.P2(RefMatch(rf, n, m, fp, el, eh), K.P2(RefBound(rf, List.length(&2, Nt.Wd, vs)), K.P2(NotAny(rf), Bool.pick(Data, ok, Unit, {Cd.Ref.leaves(rf) == True{} : Bool})))), p2)
  +rm = K.p2.fst(RefMatch(rf, n, m, fp, el, eh), K.P2(RefBound(rf, List.length(&2, Nt.Wd, vs)), K.P2(NotAny(rf), Bool.pick(Data, ok, Unit, {Cd.Ref.leaves(rf) == True{} : Bool}))), p3)
  +p4 = K.p2.snd(RefMatch(rf, n, m, fp, el, eh), K.P2(RefBound(rf, List.length(&2, Nt.Wd, vs)), K.P2(NotAny(rf), Bool.pick(Data, ok, Unit, {Cd.Ref.leaves(rf) == True{} : Bool}))), p3)
  +rb_vs = K.p2.fst(RefBound(rf, List.length(&2, Nt.Wd, vs)), K.P2(NotAny(rf), Bool.pick(Data, ok, Unit, {Cd.Ref.leaves(rf) == True{} : Bool})), p4)
  +p5 = K.p2.snd(RefBound(rf, List.length(&2, Nt.Wd, vs)), K.P2(NotAny(rf), Bool.pick(Data, ok, Unit, {Cd.Ref.leaves(rf) == True{} : Bool})), p4)
  +na = K.p2.fst(NotAny(rf), Bool.pick(Data, ok, Unit, {Cd.Ref.leaves(rf) == True{} : Bool}), p5)
  +hlv = K.p2.snd(NotAny(rf), Bool.pick(Data, ok, Unit, {Cd.Ref.leaves(rf) == True{} : Bool}), p5)
  +rb_t = ref_bound.mono(rf, List.length(&2, Nt.Wd, vs), t, hvs_t, rb_vs)
  +ej = jump.refl(pc, Cd.Out.count(r))
  +erf : {Cd.Exp.ref(e, ok, t) == rf : Cd.Ref} = (%Equal.sym(Maybe<&2, Cd.Ref>, Cd.Exp.place(e, ok), Some{rf}, ep) : {Maybe.default(&2, Cd.Ref, _, Cd.Ref.local{t}) == rf : Cd.Ref}; {==})
  +eu : {Cd.Exp.next(e, ok, t) == t : Nat} = (%Equal.sym(Maybe<&2, Cd.Ref>, Cd.Exp.place(e, ok), Some{rf}, ep) : {Bool.pick(Nat, Maybe.is_some(&2, Cd.Ref, _), t, 1n+t) == t : Nat}; {==})
  +eo : {Cd.Exp.need(e, ok, t, r) == r : Cd.Out} = (%Equal.sym(Maybe<&2, Cd.Ref>, Cd.Exp.place(e, ok), Some{rf}, ep) : {Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, _), r, Cd.Exp.put(e, t, t, r)) == r : Cd.Out}; {==})
  +erf_s = Equal.sym(Cd.Ref, Cd.Exp.ref(e, ok, t), rf, erf)
  +eu_s = Equal.sym(Nat, Cd.Exp.next(e, ok, t), t, eu)
  +eo_s = Equal.sym(Cd.Out, Cd.Exp.need(e, ok, t, r), r, eo)
  (0n, (m, (kc, (el, (eh,
    (K.le.of_zero(budget), ({==}, (same_mem.refl(sp, top, bank, m), (same_regs.refl(m), (keep.refl(t, m, fp), (hi, (rew,
      ((%erf_s : RefMatch(_, n, m, fp, el, eh); rm),
       ((%erf_s : RefBound(_, Cd.Exp.next(e, ok, t)); %eu_s : RefBound(rf, _); rb_t),
        ((%erf_s : NotAny(_); na),
         ((%erf_s : Bool.pick(Data, ok, Unit, {Cd.Ref.leaves(_) == True{} : Bool}); hlv),
          ((%eu_s : Li.Le(t, _); K.le.refl(t)),
           ((%eu_s : Li.Le(_, top); ht_top),
            (htop_r,
             ((%eo_s : Bl.Block(Out.xs(r), n, m, JumpTarget(pc, Cd.Out.count(_), Cd.Out.count(r)), kc);
               %Equal.sym(U32, JumpTarget(pc, Cd.Out.count(r), Cd.Out.count(r)), pc, ej) : Bl.Block(Out.xs(r), n, m, _, kc); hb),
              (%eo_s : Aw.At(c, m, JumpTarget(pc, Cd.Out.count(_), Cd.Out.count(r)), U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs);
               %Equal.sym(U32, JumpTarget(pc, Cd.Out.count(r), Cd.Out.count(r)), pc, ej) : Aw.At(c, m, _, U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs); at)))))))))))))))))))))

def need.of_put.none.pack(+e: Nt.Exp, +ok: Bool, +t: Nat, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +ew: Nt.Wd, +budget: Nat, +c: Md.Cfg, +k: Nat, +m: Mm.Buffers, +m1: Mm.Buffers, +pc: U32, +kc1: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +hk: L.Le(k, budget), +s3: Bl.Same3(m, m1), +s1: SameMem(List.length(&2, Fr.Saved, cs), top, bank, m, m1), +sr: SameRegs(m, m1),
  +kb: KeepBelow(t, m, m1, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)),
  +ht1: Li.Le(1n+t, top), +htop_r: Li.Le(Out.top(r), top),
  +ep: {Cd.Exp.place(e, ok) == None{} : Maybe<&2, Cd.Ref>},
  hi1: Sp.Inv(n, top, two, s, vs, cs, bank, m1),
  hbr1: Bl.Block(Out.xs(r), n, m1, JumpTarget(pc, Cd.Out.count(Cd.Exp.put(e, t, t, r)), Cd.Out.count(r)), kc1),
  at1: Aw.At(Md.Steps(k, c, most), m1, JumpTarget(pc, Cd.Out.count(Cd.Exp.put(e, t, t, r)), Cd.Out.count(r)), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs),
  hhas: St.Has(n, ew, m1, 0, Nat.add(t, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)))) ->
  NeedRes(e, ok, t, r, n, top, two, s, vs, cs, bank, ew, budget, c, m, pc, acc, gs, xs, qs, most):
  (+el, h1) = hhas
  (+eh, +h2) = h1
  +sp = List.length(&2, Fr.Saved, cs)
  +fp = Fr.Fp(sp, top, bank)
  +rew = K.p2.fst(Re.Is(n, ew, el, eh), W.Holds(m1, 0, St.At(Nat.add(t, fp)), el, eh), h2)
  +hholds = K.p2.snd(Re.Is(n, ew, el, eh), W.Holds(m1, 0, St.At(Nat.add(t, fp)), el, eh), h2)
  +erf : {Cd.Exp.ref(e, ok, t) == Cd.Ref.local{t} : Cd.Ref} = (%Equal.sym(Maybe<&2, Cd.Ref>, Cd.Exp.place(e, ok), None{}, ep) : {Maybe.default(&2, Cd.Ref, _, Cd.Ref.local{t}) == Cd.Ref.local{t} : Cd.Ref}; {==})
  +eu : {Cd.Exp.next(e, ok, t) == 1n+t : Nat} = (%Equal.sym(Maybe<&2, Cd.Ref>, Cd.Exp.place(e, ok), None{}, ep) : {Bool.pick(Nat, Maybe.is_some(&2, Cd.Ref, _), t, 1n+t) == 1n+t : Nat}; {==})
  +eo : {Cd.Exp.need(e, ok, t, r) == Cd.Exp.put(e, t, t, r) : Cd.Out} = (%Equal.sym(Maybe<&2, Cd.Ref>, Cd.Exp.place(e, ok), None{}, ep) : {Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, _), r, Cd.Exp.put(e, t, t, r)) == Cd.Exp.put(e, t, t, r) : Cd.Out}; {==})
  +erf_s = Equal.sym(Cd.Ref, Cd.Exp.ref(e, ok, t), Cd.Ref.local{t}, erf)
  +eu_s = Equal.sym(Nat, Cd.Exp.next(e, ok, t), 1n+t, eu)
  +eo_s = Equal.sym(Cd.Out, Cd.Exp.need(e, ok, t, r), Cd.Exp.put(e, t, t, r), eo)
  (k, (m1, (kc1, (el, (eh,
    (hk, (s3, (s1, (sr, (kb, (hi1, (rew,
      ((%erf_s : RefMatch(_, n, m1, fp, el, eh); hholds),
       ((%erf_s : RefBound(_, Cd.Exp.next(e, ok, t)); %eu_s : RefBound(Cd.Ref.local{t}, _); K.le.refl(1n+t)),
        ((%erf_s : NotAny(_); Unit{}),
         ((%erf_s : Bool.pick(Data, ok, Unit, {Cd.Ref.leaves(_) == True{} : Bool}); pick.leaves.true(ok, Cd.Ref.local{t}, {==})),
          ((%eu_s : Li.Le(t, _); Li.le([t], [], Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Unit{}, {==})),
           ((%eu_s : Li.Le(_, top); ht1),
            (htop_r,
             ((%eo_s : Bl.Block(Out.xs(r), n, m1, JumpTarget(pc, Cd.Out.count(_), Cd.Out.count(r)), kc1); hbr1),
              (%eo_s : Aw.At(Md.Steps(k, c, most), m1, JumpTarget(pc, Cd.Out.count(_), Cd.Out.count(r)), U32.from_nat(fp), U32.from_nat(Fr.Alt(sp, top, bank)), U32.from_nat(sp), two, acc, gs, xs, qs); at1)))))))))))))))))))))

def need.of_put.none(+e: Nt.Exp, +ok: Bool, +t: Nat, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +ew: Nt.Wd, +budget: Nat, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +acc: U32,
  +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +most: U32,
  +htop_p: Li.Le(Out.top(Cd.Exp.put(e, t, t, r)), top),
  +ep: {Cd.Exp.place(e, ok) == None{} : Maybe<&2, Cd.Ref>},
  pr: PutRes(n, top, two, s, vs, cs, bank, ew, t, t, r, Cd.Exp.put(e, t, t, r), budget, c, m, pc, acc, gs, xs, qs, most)) ->
  NeedRes(e, ok, t, r, n, top, two, s, vs, cs, bank, ew, budget, c, m, pc, acc, gs, xs, qs, most):
  (+k, q1) = pr
  (+m1, q2) = q1
  (+kc1, q3) = q2
  (+hk, q4) = q3
  (s3, q5) = q4
  (s1, q6) = q5
  (sr, q7) = q6
  (ko, q8) = q7
  (hi1, q9) = q8
  (hhas, q10) = q9
  (hbr1, at1) = q10
  +fp = Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)
  +ot = out.top.exp(e, t, t, r)
  +ht1 = K.le.trans(1n+t, Out.top(Cd.Exp.put(e, t, t, r)), top, K.p2.fst(Li.Le(1n+t, Out.top(Cd.Exp.put(e, t, t, r))), Li.Le(Out.top(r), Out.top(Cd.Exp.put(e, t, t, r))), ot), htop_p)
  +htop_r = K.le.trans(Out.top(r), Out.top(Cd.Exp.put(e, t, t, r)), top, K.p2.snd(Li.Le(1n+t, Out.top(Cd.Exp.put(e, t, t, r))), Li.Le(Out.top(r), Out.top(Cd.Exp.put(e, t, t, r))), ot), htop_p)
  need.of_put.none.pack(e, ok, t, r, n, top, two, s, vs, cs, bank, ew, budget, c, k, m, m1, pc, kc1, acc, gs, xs, qs, most,
    hk, s3, s1, sr, keep.other.to.below(t, t, m, m1, fp, K.le.refl(t), ko), ht1, htop_r, ep, hi1, hbr1, at1, hhas)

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
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, mgs, mxs, mqs),
  fput: {Cd.Exp.place(e, ok) == None{} : Maybe<&2, Cd.Ref>} ->
    Li.Le(Out.top(Cd.Exp.put(e, t, t, r)), top) ->
    Bl.Block(Out.xs(Cd.Exp.put(e, t, t, r)), n, m, pc, kc) ->
    PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, ew, t, t, r, Cd.Exp.put(e, t, t, r), budget, c, m, pc, acc, mgs, mxs, mqs, most)) ->
  NeedRes(e, ok, t, r, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, ew, budget, c, m, pc, acc, mgs, mxs, mqs, most):
  match mp ep:
    case Some{+rf} ep0:
      +eo : {Cd.Exp.need(e, ok, t, r) == r : Cd.Out} = (%Equal.sym(Maybe<&2, Cd.Ref>, Cd.Exp.place(e, ok), Some{rf}, ep0) : {Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, _), r, Cd.Exp.put(e, t, t, r)) == r : Cd.Out}; {==})
      +htop_r : Li.Le(Out.top(r), top) = (%eo : Li.Le(Out.top(_), top); htop_o)
      +hbr : Bl.Block(Out.xs(r), n, m, pc, kc) = (%eo : Bl.Block(Out.xs(_), n, m, pc, kc); hb)
      need.of_put.some(e, ok, t, r, rf, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, ew, budget, c, m, pc, kc, acc, mgs, mxs, mqs, most,
        hvs_t, ht_top, htop_r, ep0, hi, hbr, at,
        exp.place.match(e, ok, rf, ew, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, m, hgs, hok, ep0, ev, hi))
    case None{} ep0:
      +eo : {Cd.Exp.need(e, ok, t, r) == Cd.Exp.put(e, t, t, r) : Cd.Out} = (%Equal.sym(Maybe<&2, Cd.Ref>, Cd.Exp.place(e, ok), None{}, ep0) : {Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, _), r, Cd.Exp.put(e, t, t, r)) == Cd.Exp.put(e, t, t, r) : Cd.Out}; {==})
      +htop_p : Li.Le(Out.top(Cd.Exp.put(e, t, t, r)), top) = (%eo : Li.Le(Out.top(_), top); htop_o)
      +hbp : Bl.Block(Out.xs(Cd.Exp.put(e, t, t, r)), n, m, pc, kc) = (%eo : Bl.Block(Out.xs(_), n, m, pc, kc); hb)
      need.of_put.none(e, ok, t, r, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, ew, budget, c, m, pc, acc, mgs, mxs, mqs, most,
        htop_p, ep0, fput(ep0)(htop_p)(hbp))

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
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, mgs, mxs, mqs),
  fput: {Cd.Exp.place(e, ok) == None{} : Maybe<&2, Cd.Ref>} ->
    Li.Le(Out.top(Cd.Exp.put(e, t, t, r)), top) ->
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
    KeepBelow(t, m, m1, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)) ->
    Sp.Inv(n, top, two, s, vs, cs, bank, m1) ->
    Re.Is(n, ew, el, eh) ->
    RefMatch(Cd.Exp.ref(e, ok, t), n, m1, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank), el, eh) ->
    RefBound(Cd.Exp.ref(e, ok, t), Cd.Exp.next(e, ok, t)) ->
    NotAny(Cd.Exp.ref(e, ok, t)) ->
    Bool.pick(Data, ok, Unit, {Cd.Ref.leaves(Cd.Exp.ref(e, ok, t)) == True{} : Bool}) ->
    Li.Le(t, Cd.Exp.next(e, ok, t)) ->
    Li.Le(Cd.Exp.next(e, ok, t), top) ->
    Li.Le(Out.top(p), top) ->
    Bl.Block(Out.xs(p), n, m1, JumpTarget(pc, Cd.Out.count(Cd.Exp.need(e, ok, t, p)), Cd.Out.count(p)), kc1) ->
    Aw.At(Md.Steps(k1, c, most), m1, JumpTarget(pc, Cd.Out.count(Cd.Exp.need(e, ok, t, p)), Cd.Out.count(p)),
      U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, gs, xs, qs) ->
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
  +fp = Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)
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

def byte.run.none(xw: Nt.Wd, +ws: List<&2, Nt.Wd>, +pg: Nat) -> {Nt.Exp.byte.run(ws, pg, Some{xw}, None{}) == None{} : Maybe<&2, Nt.Wd>}:
  match xw:
    case Nt.Wd.ptr{_, _, _, _}: {==}
    case Nt.Wd.ctor{_}: {==}
    case Nt.Wd.odd{_}: {==}
    case Nt.Wd.lab{_}: {==}
    case Nt.Wd.rfl{}: {==}
    case Nt.Wd.opq{}: {==}
    case Nt.Wd.nil{}: {==}
    case Nt.Wd.nat{_}: {==}
    case Nt.Wd.word{_, _}: {==}
    case Nt.Wd.u32{_}: {==}
    case Nt.Wd.fun{_}: {==}
    case Nt.Wd.exp{_}: {==}
    case Nt.Wd.none{}: {==}
    case Nt.Wd.hdr{_, _}: {==}
    case Nt.Wd.fwd{_}: {==}
    case Nt.Wd.adr{_}: {==}
    case Nt.Wd.num{_}: {==}
    case Nt.Wd.arr{_, _, _, _}: {==}
    case Nt.Wd.flat{_, _}: {==}
    case Nt.Wd.slot{_, _}: {==}
    case Nt.Wd.raw{_}: {==}

def exp.byte.some(mx: Maybe<&2, Nt.Wd>, my: Maybe<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +pg: Nat, +w: Nt.Wd,
  h: {Nt.Exp.byte.run(ws, pg, mx, my) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  Sigma<&2, &2, Nt.Wd, xw => Sigma<&2, &2, Nt.Wd, yw =>
    K.P2({mx == Some{xw} : Maybe<&2, Nt.Wd>}, K.P2({my == Some{yw} : Maybe<&2, Nt.Wd>}, {Nt.Exp.byte.run(ws, pg, Some{xw}, Some{yw}) == Some{w} : Maybe<&2, Nt.Wd>}))>>:
  match mx my h:
    case Some{+xw} Some{+yw} h0: (xw, (yw, ({==}, ({==}, h0))))
    case Some{+xw} None{} h0:
      K.none.some(Nt.Wd, Sigma<&2, &2, Nt.Wd, xw0 => Sigma<&2, &2, Nt.Wd, yw0 => K.P2({Some{xw} == Some{xw0} : Maybe<&2, Nt.Wd>}, K.P2({None{} == Some{yw0} : Maybe<&2, Nt.Wd>}, {Nt.Exp.byte.run(ws, pg, Some{xw0}, Some{yw0}) == Some{w} : Maybe<&2, Nt.Wd>}))>>, w,
        Equal.trans(Maybe<&2, Nt.Wd>, None{}, Nt.Exp.byte.run(ws, pg, Some{xw}, None{}), Some{w}, Equal.sym(Maybe<&2, Nt.Wd>, Nt.Exp.byte.run(ws, pg, Some{xw}, None{}), None{}, byte.run.none(xw, ws, pg)), h0))
    case None{} _ h0: K.none.some(Nt.Wd, Sigma<&2, &2, Nt.Wd, xw0 => Sigma<&2, &2, Nt.Wd, yw0 => K.P2({None{} == Some{xw0} : Maybe<&2, Nt.Wd>}, K.P2({my == Some{yw0} : Maybe<&2, Nt.Wd>}, {Nt.Exp.byte.run(ws, pg, Some{xw0}, Some{yw0}) == Some{w} : Maybe<&2, Nt.Wd>}))>>, w, h0)

def exp.op.some(+o: Nt.Op, mx: Maybe<&2, Nt.Wd>, my: Maybe<&2, Nt.Wd>, +w: Nt.Wd,
  h: {Nt.Exp.op.run(o, mx, my) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  Sigma<&2, &2, Nt.Wd, xw => Sigma<&2, &2, Nt.Wd, yw =>
    K.P2({mx == Some{xw} : Maybe<&2, Nt.Wd>}, K.P2({my == Some{yw} : Maybe<&2, Nt.Wd>}, {Nt.Op.run(o, xw, yw) == Some{w} : Maybe<&2, Nt.Wd>}))>>:
  match mx my h:
    case Some{+xw} Some{+yw} h0: (xw, (yw, ({==}, ({==}, h0))))
    case Some{+xw} None{} h0: K.none.some(Nt.Wd, Sigma<&2, &2, Nt.Wd, xw0 => Sigma<&2, &2, Nt.Wd, yw0 => K.P2({Some{xw} == Some{xw0} : Maybe<&2, Nt.Wd>}, K.P2({None{} == Some{yw0} : Maybe<&2, Nt.Wd>}, {Nt.Op.run(o, xw0, yw0) == Some{w} : Maybe<&2, Nt.Wd>}))>>, w, h0)
    case None{} _ h0: K.none.some(Nt.Wd, Sigma<&2, &2, Nt.Wd, xw0 => Sigma<&2, &2, Nt.Wd, yw0 => K.P2({None{} == Some{xw0} : Maybe<&2, Nt.Wd>}, K.P2({my == Some{yw0} : Maybe<&2, Nt.Wd>}, {Nt.Op.run(o, xw0, yw0) == Some{w} : Maybe<&2, Nt.Wd>}))>>, w, h0)

def exp.if.some.t(mt: Maybe<&2, Bool>, +ma: Maybe<&2, Nt.Wd>, +mb: Maybe<&2, Nt.Wd>, +w: Nt.Wd,
  h: {Nt.Exp.if.run(mt, ma, mb) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  Sigma<&2, &2, Bool, res => K.P2({mt == Some{res} : Maybe<&2, Bool>}, {Bool.pick(Maybe<&2, Nt.Wd>, res, ma, mb) == Some{w} : Maybe<&2, Nt.Wd>})>:
  match mt h:
    case Some{True{}} h0: (True{}, ({==}, h0))
    case Some{False{}} h0: (False{}, ({==}, h0))
    case None{} h0: K.none.some(Nt.Wd, Sigma<&2, &2, Bool, res => K.P2({None{} == Some{res} : Maybe<&2, Bool>}, {Bool.pick(Maybe<&2, Nt.Wd>, res, ma, mb) == Some{w} : Maybe<&2, Nt.Wd>})>, w, h0)

def exp.if.some.pack(+xw: Nt.Wd, +yw: Nt.Wd, +o: Nt.Test, +ma: Maybe<&2, Nt.Wd>, +mb: Maybe<&2, Nt.Wd>, +w: Nt.Wd,
  st: Sigma<&2, &2, Bool, res => K.P2({Nt.Test.run(o, xw, yw) == Some{res} : Maybe<&2, Bool>}, {Bool.pick(Maybe<&2, Nt.Wd>, res, ma, mb) == Some{w} : Maybe<&2, Nt.Wd>})>) ->
  Sigma<&2, &2, Nt.Wd, xw0 => Sigma<&2, &2, Nt.Wd, yw0 => Sigma<&2, &2, Bool, res =>
    K.P2({Some{xw} == Some{xw0} : Maybe<&2, Nt.Wd>}, K.P2({Some{yw} == Some{yw0} : Maybe<&2, Nt.Wd>}, K.P2({Nt.Test.run(o, xw0, yw0) == Some{res} : Maybe<&2, Bool>}, {Bool.pick(Maybe<&2, Nt.Wd>, res, ma, mb) == Some{w} : Maybe<&2, Nt.Wd>})))>>>:
  (+res, s1) = st
  (xw, (yw, (res, ({==}, ({==}, s1)))))

def exp.if.some(+o: Nt.Test, mx: Maybe<&2, Nt.Wd>, my: Maybe<&2, Nt.Wd>, +ma: Maybe<&2, Nt.Wd>, +mb: Maybe<&2, Nt.Wd>, +w: Nt.Wd,
  h: {Nt.Exp.if.run(Nt.Exp.test.run(o, mx, my), ma, mb) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  Sigma<&2, &2, Nt.Wd, xw => Sigma<&2, &2, Nt.Wd, yw => Sigma<&2, &2, Bool, res =>
    K.P2({mx == Some{xw} : Maybe<&2, Nt.Wd>}, K.P2({my == Some{yw} : Maybe<&2, Nt.Wd>}, K.P2({Nt.Test.run(o, xw, yw) == Some{res} : Maybe<&2, Bool>}, {Bool.pick(Maybe<&2, Nt.Wd>, res, ma, mb) == Some{w} : Maybe<&2, Nt.Wd>})))>>>:
  match mx my h:
    case Some{+xw} Some{+yw} h0:
      +st = exp.if.some.t(Nt.Test.run(o, xw, yw), ma, mb, w, h0)
      exp.if.some.pack(xw, yw, o, ma, mb, w, st)
    case Some{+xw} None{} h0:
      K.none.some(Nt.Wd, Sigma<&2, &2, Nt.Wd, xw0 => Sigma<&2, &2, Nt.Wd, yw0 => Sigma<&2, &2, Bool, res => K.P2({Some{xw} == Some{xw0} : Maybe<&2, Nt.Wd>}, K.P2({None{} == Some{yw0} : Maybe<&2, Nt.Wd>}, K.P2({Nt.Test.run(o, xw0, yw0) == Some{res} : Maybe<&2, Bool>}, {Bool.pick(Maybe<&2, Nt.Wd>, res, ma, mb) == Some{w} : Maybe<&2, Nt.Wd>})))>>>, w, h0)
    case None{} _ h0:
      K.none.some(Nt.Wd, Sigma<&2, &2, Nt.Wd, xw0 => Sigma<&2, &2, Nt.Wd, yw0 => Sigma<&2, &2, Bool, res => K.P2({None{} == Some{xw0} : Maybe<&2, Nt.Wd>}, K.P2({my == Some{yw0} : Maybe<&2, Nt.Wd>}, K.P2({Nt.Test.run(o, xw0, yw0) == Some{res} : Maybe<&2, Bool>}, {Bool.pick(Maybe<&2, Nt.Wd>, res, ma, mb) == Some{w} : Maybe<&2, Nt.Wd>})))>>>, w, h0)

# Helpers for each case of exp.put

def exp.put.place_move(+e: Nt.Exp, +rf: Cd.Ref, +d: Nat, +t: Nat, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +w: Nt.Wd, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +mgs: List<&2, Maybe<&2, Nat>>, +mxs: Md.Bytes(), +mqs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs_d: Li.Le(List.length(&2, Nt.Wd, vs), d),
  +ht_top: Li.Le(t, top),
  +hd: Li.Le(1n+d, top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  hb: Bl.Block(Out.xs(Cd.Give(Ma.Op.move{}, rf, Cd.Ref.any{}, d, r)), n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, mgs, mxs, mqs),
  pm: Sigma<&2, &2, U32, lo => Sigma<&2, &2, U32, hi0 =>
    K.P2(Re.Is(n, w, lo, hi0),
      K.P2(RefMatch(rf, n, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank), lo, hi0),
        K.P2(RefBound(rf, List.length(&2, Nt.Wd, vs)),
          K.P2(NotAny(rf), Unit))))>>) ->
  PutRes(n, top, two, s, vs, cs, bank, w, d, t, r, Cd.Give(Ma.Op.move{}, rf, Cd.Ref.any{}, d, r), 2n, c, m, pc, acc, mgs, mxs, mqs, most):
  (+xl, p1) = pm
  (+xh, +p2) = p1
  +fp = Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)
  +rw = K.p2.fst(Re.Is(n, w, xl, xh), K.P2(RefMatch(rf, n, m, fp, xl, xh), K.P2(RefBound(rf, List.length(&2, Nt.Wd, vs)), K.P2(NotAny(rf), Unit))), p2)
  +p3 = K.p2.snd(Re.Is(n, w, xl, xh), K.P2(RefMatch(rf, n, m, fp, xl, xh), K.P2(RefBound(rf, List.length(&2, Nt.Wd, vs)), K.P2(NotAny(rf), Unit))), p2)
  +rmx = K.p2.fst(RefMatch(rf, n, m, fp, xl, xh), K.P2(RefBound(rf, List.length(&2, Nt.Wd, vs)), K.P2(NotAny(rf), Unit)), p3)
  +p4 = K.p2.snd(RefMatch(rf, n, m, fp, xl, xh), K.P2(RefBound(rf, List.length(&2, Nt.Wd, vs)), K.P2(NotAny(rf), Unit)), p3)
  +rb_vs = K.p2.fst(RefBound(rf, List.length(&2, Nt.Wd, vs)), K.P2(NotAny(rf), Unit), p4)
  +p5 = K.p2.snd(RefBound(rf, List.length(&2, Nt.Wd, vs)), K.P2(NotAny(rf), Unit), p4)
  +nax = K.p2.fst(NotAny(rf), Unit, p5)
  +hvs_top = Li.le([List.length(&2, Nt.Wd, vs), d, top], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.v{0n}, Li.E.v{2n}, (hvs_d, (hd, Unit{})), {==})
  +rbx = ref_bound.mono(rf, List.length(&2, Nt.Wd, vs), top, hvs_top, rb_vs)
  put.narrow(n, top, two, s, vs, cs, bank, w, d, t, top, r, Cd.Give(Ma.Op.move{}, rf, Cd.Ref.any{}, d, r), 2n, c, m, pc, acc, mgs, mxs, mqs, most, ht_top,
    move.put(rf, d, r, n, top, two, s, vs, cs, bank, w, xl, xh, c, m, pc, kc, acc, mgs, mxs, mqs, most, hgs, hvs_d, hd, hsp, nax, rbx, rmx, rw, hi, hb, at))

def load.need.eq(mp: Maybe<&2, Cd.Ref>, +x: Nt.Exp, +i: Nat, +d: Nat, +t: Nat, +r: Cd.Out,
  ep: {Cd.Exp.place(x, False{}) == mp : Maybe<&2, Cd.Ref>}) ->
  {Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, False{})), Cd.Load.put(Cd.Exp.ref(x, False{}, t), i, d, r), Cd.Exp.put(x, t, t, Cd.Load.put(Cd.Ref.local{t}, i, d, r))) ==
   Cd.Exp.need(x, False{}, t, Cd.Load.put(Cd.Exp.ref(x, False{}, t), i, d, r)) : Cd.Out}:
  match mp ep:
    case Some{+rf} ep0:
      %Equal.sym(Maybe<&2, Cd.Ref>, Cd.Exp.place(x, False{}), Some{rf}, ep0) :
        {Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, _), Cd.Load.put(Maybe.default(&2, Cd.Ref, _, Cd.Ref.local{t}), i, d, r), Cd.Exp.put(x, t, t, Cd.Load.put(Cd.Ref.local{t}, i, d, r))) ==
         Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, _), Cd.Load.put(Maybe.default(&2, Cd.Ref, _, Cd.Ref.local{t}), i, d, r), Cd.Exp.put(x, t, t, Cd.Load.put(Maybe.default(&2, Cd.Ref, _, Cd.Ref.local{t}), i, d, r))) : Cd.Out}
      {==}
    case None{} ep0:
      %Equal.sym(Maybe<&2, Cd.Ref>, Cd.Exp.place(x, False{}), None{}, ep0) :
        {Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, _), Cd.Load.put(Maybe.default(&2, Cd.Ref, _, Cd.Ref.local{t}), i, d, r), Cd.Exp.put(x, t, t, Cd.Load.put(Cd.Ref.local{t}, i, d, r))) ==
         Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, _), Cd.Load.put(Maybe.default(&2, Cd.Ref, _, Cd.Ref.local{t}), i, d, r), Cd.Exp.put(x, t, t, Cd.Load.put(Maybe.default(&2, Cd.Ref, _, Cd.Ref.local{t}), i, d, r))) : Cd.Out}
      {==}

def exp.put.load.need(+x: Nt.Exp, +i: Nat, +d: Nat, +t: Nat, +r: Cd.Out,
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
  +htop_n: Li.Le(Out.top(Cd.Exp.need(x, False{}, t, Cd.Load.put(Cd.Exp.ref(x, False{}, t), i, d, r))), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hok: ExpOk(x, n),
  hi: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, m),
  hb: Bl.Block(Out.xs(Cd.Exp.need(x, False{}, t, Cd.Load.put(Cd.Exp.ref(x, False{}, t), i, d, r))), n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, mgs, mxs, mqs),
  frec: @+xw: Nt.Wd -> {Nt.Exp.run(x, vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>} ->
    Li.Le(Out.top(Cd.Exp.put(x, t, t, Cd.Load.put(Cd.Exp.ref(x, False{}, t), i, d, r))), top) ->
    Bl.Block(Out.xs(Cd.Exp.put(x, t, t, Cd.Load.put(Cd.Exp.ref(x, False{}, t), i, d, r))), n, m, pc, kc) ->
    PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, xw, t, t, Cd.Load.put(Cd.Exp.ref(x, False{}, t), i, d, r), Cd.Exp.put(x, t, t, Cd.Load.put(Cd.Exp.ref(x, False{}, t), i, d, r)), Exp.budget(x), c, m, pc, acc, mgs, mxs, mqs, most),
  sx: Sigma<&2, &2, Nt.Wd, xw => K.P2({Nt.Exp.run(x, vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>}, {Nt.Mem.load(ws, pg, xw, i) == Some{w} : Maybe<&2, Nt.Wd>})>) ->
  PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, t, r, Cd.Exp.need(x, False{}, t, Cd.Load.put(Cd.Exp.ref(x, False{}, t), i, d, r)), Nat.add(Exp.budget(x), 2n), c, m, pc, acc, mgs, mxs, mqs, most):
  (+xw, +sx1) = sx
  +evx = K.p2.fst({Nt.Exp.run(x, vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>}, {Nt.Mem.load(ws, pg, xw, i) == Some{w} : Maybe<&2, Nt.Wd>}, sx1)
  +hl = K.p2.snd({Nt.Exp.run(x, vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>}, {Nt.Mem.load(ws, pg, xw, i) == Some{w} : Maybe<&2, Nt.Wd>}, sx1)
  +ld = Cd.Load.put(Cd.Exp.ref(x, False{}, t), i, d, r)
  +nr = need.of_put(x, False{}, t, ld, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, xw, Exp.budget(x), c, m, pc, kc, acc, mgs, mxs, mqs, most,
    hgs, hvs_t, ht_top, htop_n, hok, evx, hi, hb, at, _ => htop_p => hbp => frec(xw)(evx)(htop_p)(hbp))
  need.seq.put(x, False{}, t, t, d, ld, r, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, xw, w, Exp.budget(x), 2n, c, m, pc, acc, mgs, mxs, mqs, most, K.le.refl(t), nr,
    +k1 => +m1 => +kc1 => +xl => +xh => _ => _ => _ => _ => hi1 => rx => rmx => rbx => nax => _ => _ => hutop => _ => hbp1 => at1 =>
      put.narrow(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, t, top, r, ld, 2n, Md.Steps(k1, c, most), m1, JumpTarget(pc, Cd.Out.count(Cd.Exp.need(x, False{}, t, ld)), Cd.Out.count(ld)), acc, mgs, mxs, mqs, most, ht_top,
        load.put(Cd.Exp.ref(x, False{}, t), i, d, r, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, xw, w, xl, xh, Md.Steps(k1, c, most), m1, JumpTarget(pc, Cd.Out.count(Cd.Exp.need(x, False{}, t, ld)), Cd.Out.count(ld)), kc1, acc, mgs, mxs, mqs, most,
          hgs, hvs_d, hd, hsp, nax, ref_bound.mono(Cd.Exp.ref(x, False{}, t), Cd.Exp.next(x, False{}, t), top, hutop, rbx), rmx, rx, hl, hi1, hbp1, at1)))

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
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hok: ExpOk(x, n),
  +ev: {Nt.Exp.load.run(ws, pg, Nt.Exp.run(x, vs, ws, gs, pg), i) == Some{w} : Maybe<&2, Nt.Wd>},
  +ep: {Cd.Exp.place(Nt.Exp.load{x, i}, True{}) == mp : Maybe<&2, Cd.Ref>},
  +hi: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, m),
  hb: Bl.Block(Out.xs(Cd.Exp.put(Nt.Exp.load{x, i}, d, t, r)), n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, mgs, mxs, mqs),
  frec: @+xw: Nt.Wd -> {Nt.Exp.run(x, vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>} ->
    Li.Le(Out.top(Cd.Exp.put(x, t, t, Cd.Load.put(Cd.Exp.ref(x, False{}, t), i, d, r))), top) ->
    Bl.Block(Out.xs(Cd.Exp.put(x, t, t, Cd.Load.put(Cd.Exp.ref(x, False{}, t), i, d, r))), n, m, pc, kc) ->
    PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, xw, t, t, Cd.Load.put(Cd.Exp.ref(x, False{}, t), i, d, r), Cd.Exp.put(x, t, t, Cd.Load.put(Cd.Exp.ref(x, False{}, t), i, d, r)), Exp.budget(x), c, m, pc, acc, mgs, mxs, mqs, most)) ->
  PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, t, r, Cd.Exp.put(Nt.Exp.load{x, i}, d, t, r), Nat.add(Exp.budget(x), 2n), c, m, pc, acc, mgs, mxs, mqs, most):
  match mp ep:
    case Some{+rf} ep0:
      +eo : {Cd.Exp.put(Nt.Exp.load{x, i}, d, t, r) == Cd.Give(Ma.Op.move{}, rf, Cd.Ref.any{}, d, r) : Cd.Out} =
        (%Equal.sym(Maybe<&2, Cd.Ref>, Cd.Exp.place(Nt.Exp.load{x, i}, True{}), Some{rf}, ep0) :
          {Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, _), Cd.Give(Ma.Op.move{}, Maybe.default(&2, Cd.Ref, _, Cd.Ref.local{t}), Cd.Ref.any{}, d, r),
            Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, False{})), Cd.Load.put(Cd.Exp.ref(x, False{}, t), i, d, r), Cd.Exp.put(x, t, t, Cd.Load.put(Cd.Ref.local{t}, i, d, r)))) ==
           Cd.Give(Ma.Op.move{}, rf, Cd.Ref.any{}, d, r) : Cd.Out}; {==})
      +hd = K.le.trans(1n+d, Out.top(Cd.Exp.put(Nt.Exp.load{x, i}, d, t, r)), top,
        K.p2.fst(Li.Le(1n+d, Out.top(Cd.Exp.put(Nt.Exp.load{x, i}, d, t, r))), Li.Le(Out.top(r), Out.top(Cd.Exp.put(Nt.Exp.load{x, i}, d, t, r))), out.top.exp(Nt.Exp.load{x, i}, d, t, r)), htop_o)
      +hb0 : Bl.Block(Out.xs(Cd.Give(Ma.Op.move{}, rf, Cd.Ref.any{}, d, r)), n, m, pc, kc) = (%eo : Bl.Block(Out.xs(_), n, m, pc, kc); hb)
      +res2 = exp.put.place_move(Nt.Exp.load{x, i}, rf, d, t, r, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, c, m, pc, kc, acc, mgs, mxs, mqs, most,
        hgs, hvs_d, ht_top, hd, hsp, hi, hb0, at,
        exp.place.match(Nt.Exp.load{x, i}, True{}, rf, w, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, m, hgs, hok, ep0, ev, hi))
      %Equal.sym(Cd.Out, Cd.Exp.put(Nt.Exp.load{x, i}, d, t, r), Cd.Give(Ma.Op.move{}, rf, Cd.Ref.any{}, d, r), eo) :
        PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, t, r, _, Nat.add(Exp.budget(x), 2n), c, m, pc, acc, mgs, mxs, mqs, most)
      put.weaken(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, t, r, Cd.Give(Ma.Op.move{}, rf, Cd.Ref.any{}, d, r), 2n, Nat.add(Exp.budget(x), 2n), c, m, pc, acc, mgs, mxs, mqs, most,
        Li.le([Exp.budget(x)], [], Li.E.k{2n}, Li.E.a{Li.E.v{0n}, Li.E.k{2n}}, Unit{}, {==}), res2)
    case None{} ep0:
      +ld = Cd.Load.put(Cd.Exp.ref(x, False{}, t), i, d, r)
      +eo : {Cd.Exp.put(Nt.Exp.load{x, i}, d, t, r) == Cd.Exp.need(x, False{}, t, ld) : Cd.Out} =
        Equal.trans(Cd.Out, Cd.Exp.put(Nt.Exp.load{x, i}, d, t, r),
          Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, False{})), ld, Cd.Exp.put(x, t, t, Cd.Load.put(Cd.Ref.local{t}, i, d, r))),
          Cd.Exp.need(x, False{}, t, ld),
          (%Equal.sym(Maybe<&2, Cd.Ref>, Cd.Exp.place(Nt.Exp.load{x, i}, True{}), None{}, ep0) :
            {Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, _), Cd.Give(Ma.Op.move{}, Maybe.default(&2, Cd.Ref, _, Cd.Ref.local{t}), Cd.Ref.any{}, d, r),
              Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, False{})), ld, Cd.Exp.put(x, t, t, Cd.Load.put(Cd.Ref.local{t}, i, d, r)))) ==
             Bool.pick(Cd.Out, Maybe.is_some(&2, Cd.Ref, Cd.Exp.place(x, False{})), ld, Cd.Exp.put(x, t, t, Cd.Load.put(Cd.Ref.local{t}, i, d, r))) : Cd.Out}; {==}),
          load.need.eq(Cd.Exp.place(x, False{}), x, i, d, t, r, {==}))
      +hd = K.le.trans(1n+d, Out.top(Cd.Exp.put(Nt.Exp.load{x, i}, d, t, r)), top,
        K.p2.fst(Li.Le(1n+d, Out.top(Cd.Exp.put(Nt.Exp.load{x, i}, d, t, r))), Li.Le(Out.top(r), Out.top(Cd.Exp.put(Nt.Exp.load{x, i}, d, t, r))), out.top.exp(Nt.Exp.load{x, i}, d, t, r)), htop_o)
      +htop_n : Li.Le(Out.top(Cd.Exp.need(x, False{}, t, ld)), top) = (%eo : Li.Le(Out.top(_), top); htop_o)
      +hbn : Bl.Block(Out.xs(Cd.Exp.need(x, False{}, t, ld)), n, m, pc, kc) = (%eo : Bl.Block(Out.xs(_), n, m, pc, kc); hb)
      %Equal.sym(Cd.Out, Cd.Exp.put(Nt.Exp.load{x, i}, d, t, r), Cd.Exp.need(x, False{}, t, ld), eo) :
        PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, t, r, _, Nat.add(Exp.budget(x), 2n), c, m, pc, acc, mgs, mxs, mqs, most)
      exp.put.load.need(x, i, d, t, r, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, w, c, m, pc, kc, acc, mgs, mxs, mqs, most,
        hgs, hvs_d, hvs_t, ht_top, hd, htop_n, hsp, hok, hi, hbn, at, frec,
        exp.load.some(Nt.Exp.run(x, vs, ws, gs, pg), ws, pg, i, w, ev))

def exp.put.field.of(+k: Re.Bs(), +x: Nt.Exp, +i: Nat, +d: Nat, +t: Nat, +r: Cd.Out,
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
  +htop_o: Li.Le(Out.top(Cd.Exp.need(x, False{}, t, Cd.Field.put(Nt.Special.of(k), i, Cd.Exp.ref(x, False{}, t), d, r))), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hbool: Ln.Bools(Nums.ls(n)),
  +hok: ExpOk(x, n),
  hi: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, m),
  hb: Bl.Block(Out.xs(Cd.Exp.need(x, False{}, t, Cd.Field.put(Nt.Special.of(k), i, Cd.Exp.ref(x, False{}, t), d, r))), n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, mgs, mxs, mqs),
  frec: @+xw: Nt.Wd -> {Nt.Exp.run(x, vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>} ->
    Li.Le(Out.top(Cd.Exp.put(x, t, t, Cd.Field.put(Nt.Special.of(k), i, Cd.Exp.ref(x, False{}, t), d, r))), top) ->
    Bl.Block(Out.xs(Cd.Exp.put(x, t, t, Cd.Field.put(Nt.Special.of(k), i, Cd.Exp.ref(x, False{}, t), d, r))), n, m, pc, kc) ->
    PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, xw, t, t, Cd.Field.put(Nt.Special.of(k), i, Cd.Exp.ref(x, False{}, t), d, r), Cd.Exp.put(x, t, t, Cd.Field.put(Nt.Special.of(k), i, Cd.Exp.ref(x, False{}, t), d, r)), Exp.budget(x), c, m, pc, acc, mgs, mxs, mqs, most),
  sx: Sigma<&2, &2, Nt.Wd, xw => K.P2({Nt.Exp.run(x, vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>}, {Nt.Exp.field.run(ws, pg, k, Some{xw}, i) == Some{w} : Maybe<&2, Nt.Wd>})>) ->
  PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, t, r, Cd.Exp.need(x, False{}, t, Cd.Field.put(Nt.Special.of(k), i, Cd.Exp.ref(x, False{}, t), d, r)), Nat.add(Exp.budget(x), 6n), c, m, pc, acc, mgs, mxs, mqs, most):
  (+xw, +sx1) = sx
  +evx = K.p2.fst({Nt.Exp.run(x, vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>}, {Nt.Exp.field.run(ws, pg, k, Some{xw}, i) == Some{w} : Maybe<&2, Nt.Wd>}, sx1)
  +hf = K.p2.snd({Nt.Exp.run(x, vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>}, {Nt.Exp.field.run(ws, pg, k, Some{xw}, i) == Some{w} : Maybe<&2, Nt.Wd>}, sx1)
  +fld = Cd.Field.put(Nt.Special.of(k), i, Cd.Exp.ref(x, False{}, t), d, r)
  +nr = need.of_put(x, False{}, t, fld, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, xw, Exp.budget(x), c, m, pc, kc, acc, mgs, mxs, mqs, most,
    hgs, hvs_t, ht_top, htop_o, hok, evx, hi, hb, at, _ => htop_p => hbp => frec(xw)(evx)(htop_p)(hbp))
  need.seq.put(x, False{}, t, t, d, fld, r, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, xw, w, Exp.budget(x), 6n, c, m, pc, acc, mgs, mxs, mqs, most, K.le.refl(t), nr,
    +k1 => +m1 => +kc1 => +xl => +xh => _ => _ => _ => _ => hi1 => rx => rmx => rbx => nax => _ => _ => hutop => _ => hbp1 => at1 =>
      put.narrow(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, t, top, r, fld, 6n, Md.Steps(k1, c, most), m1, JumpTarget(pc, Cd.Out.count(Cd.Exp.need(x, False{}, t, fld)), Cd.Out.count(fld)), acc, mgs, mxs, mqs, most, ht_top,
        field.put(k, i, Cd.Exp.ref(x, False{}, t), d, r, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, xw, w, xl, xh, Md.Steps(k1, c, most), m1, JumpTarget(pc, Cd.Out.count(Cd.Exp.need(x, False{}, t, fld)), Cd.Out.count(fld)), kc1, acc, mgs, mxs, mqs, most,
          hgs, hvs_d, hd, hsp, hbool, nax, ref_bound.mono(Cd.Exp.ref(x, False{}, t), Cd.Exp.next(x, False{}, t), top, hutop, rbx), rmx, rx, hf, hi1, hbp1, at1)))

def exp.put.byte.of(+x: Nt.Exp, +y: Nt.Exp, +d: Nat, +t: Nat, +r: Cd.Out,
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
  +htop_o: Li.Le(Out.top(Cd.Exp.put(Nt.Exp.byte{x, y}, d, t, r)), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hokx: ExpOk(x, n), +hoky: ExpOk(y, n),
  hi: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, m),
  hb: Bl.Block(Out.xs(Cd.Exp.put(Nt.Exp.byte{x, y}, d, t, r)), n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, mgs, mxs, mqs),
  fx: @+xw: Nt.Wd -> {Nt.Exp.run(x, vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>} ->
    Li.Le(Out.top(Cd.Exp.put(x, t, t, Cd.Exp.need(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t), Cd.Give(Ma.Op.byte{}, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t)), d, r)))), top) ->
    Bl.Block(Out.xs(Cd.Exp.put(x, t, t, Cd.Exp.need(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t), Cd.Give(Ma.Op.byte{}, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t)), d, r)))), n, m, pc, kc) ->
    PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, xw, t, t, Cd.Exp.need(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t), Cd.Give(Ma.Op.byte{}, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t)), d, r)), Cd.Exp.put(x, t, t, Cd.Exp.need(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t), Cd.Give(Ma.Op.byte{}, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t)), d, r))), Exp.budget(x), c, m, pc, acc, mgs, mxs, mqs, most),
  fy: @+yw: Nt.Wd -> @+k1: Nat -> @+m1: Mm.Buffers -> @+pc1: U32 -> @+kc1: U32 ->
    {Nt.Exp.run(y, vs, ws, gs, pg) == Some{yw} : Maybe<&2, Nt.Wd>} ->
    Li.Le(List.length(&2, Nt.Wd, vs), Cd.Exp.next(x, True{}, t)) ->
    Li.Le(Cd.Exp.next(x, True{}, t), top) ->
    Li.Le(Out.top(Cd.Exp.put(y, Cd.Exp.next(x, True{}, t), Cd.Exp.next(x, True{}, t), Cd.Give(Ma.Op.byte{}, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t)), d, r))), top) ->
    Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, m1) ->
    Bl.Block(Out.xs(Cd.Exp.put(y, Cd.Exp.next(x, True{}, t), Cd.Exp.next(x, True{}, t), Cd.Give(Ma.Op.byte{}, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t)), d, r))), n, m1, pc1, kc1) ->
    Aw.At(Md.Steps(k1, c, most), m1, pc1, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, mgs, mxs, mqs) ->
    PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, yw, Cd.Exp.next(x, True{}, t), Cd.Exp.next(x, True{}, t), Cd.Give(Ma.Op.byte{}, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t)), d, r), Cd.Exp.put(y, Cd.Exp.next(x, True{}, t), Cd.Exp.next(x, True{}, t), Cd.Give(Ma.Op.byte{}, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t)), d, r)), Exp.budget(y), Md.Steps(k1, c, most), m1, pc1, acc, mgs, mxs, mqs, most),
  sxy: Sigma<&2, &2, Nt.Wd, xw => Sigma<&2, &2, Nt.Wd, yw =>
    K.P2({Nt.Exp.run(x, vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>}, K.P2({Nt.Exp.run(y, vs, ws, gs, pg) == Some{yw} : Maybe<&2, Nt.Wd>}, {Nt.Exp.byte.run(ws, pg, Some{xw}, Some{yw}) == Some{w} : Maybe<&2, Nt.Wd>}))>>) ->
  PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, t, r, Cd.Exp.put(Nt.Exp.byte{x, y}, d, t, r), Nat.add(Exp.budget(x), Nat.add(Exp.budget(y), 2n)), c, m, pc, acc, mgs, mxs, mqs, most):
  (+xw, s1) = sxy
  (+yw, +s2) = s1
  +fp = Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)
  +u = Cd.Exp.next(x, True{}, t)
  +ok = Cd.Exp.ok2(x, True{}, t)
  +xr = Cd.Exp.ref(x, True{}, t)
  +yr = Cd.Exp.ref(y, ok, u)
  +o0 = Cd.Give(Ma.Op.byte{}, xr, yr, d, r)
  +p0 = Cd.Exp.need(y, ok, u, o0)
  +evx = K.p2.fst({Nt.Exp.run(x, vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>}, K.P2({Nt.Exp.run(y, vs, ws, gs, pg) == Some{yw} : Maybe<&2, Nt.Wd>}, {Nt.Exp.byte.run(ws, pg, Some{xw}, Some{yw}) == Some{w} : Maybe<&2, Nt.Wd>}), s2)
  +s3 = K.p2.snd({Nt.Exp.run(x, vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>}, K.P2({Nt.Exp.run(y, vs, ws, gs, pg) == Some{yw} : Maybe<&2, Nt.Wd>}, {Nt.Exp.byte.run(ws, pg, Some{xw}, Some{yw}) == Some{w} : Maybe<&2, Nt.Wd>}), s2)
  +evy = K.p2.fst({Nt.Exp.run(y, vs, ws, gs, pg) == Some{yw} : Maybe<&2, Nt.Wd>}, {Nt.Exp.byte.run(ws, pg, Some{xw}, Some{yw}) == Some{w} : Maybe<&2, Nt.Wd>}, s3)
  +hb_run = K.p2.snd({Nt.Exp.run(y, vs, ws, gs, pg) == Some{yw} : Maybe<&2, Nt.Wd>}, {Nt.Exp.byte.run(ws, pg, Some{xw}, Some{yw}) == Some{w} : Maybe<&2, Nt.Wd>}, s3)
  +nrx = need.of_put(x, True{}, t, p0, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, xw, Exp.budget(x), c, m, pc, kc, acc, mgs, mxs, mqs, most,
    hgs, hvs_t, ht_top, htop_o, hokx, evx, hi, hb, at, _ => htop_px => hbpx => fx(xw)(evx)(htop_px)(hbpx))
  need.seq.put(x, True{}, t, t, d, p0, r, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, xw, w, Exp.budget(x), Nat.add(Exp.budget(y), 2n), c, m, pc, acc, mgs, mxs, mqs, most, K.le.refl(t), nrx,
    +k1 => +m1 => +kc1 => +xl => +xh => _ => _ => _ => _ => +hi1 => rx => rmx1 => +rbx_u => nax => _ => +htu => +hutop => htop_p => hbp1 => +at1 =>
      +pc1 = JumpTarget(pc, Cd.Out.count(Cd.Exp.need(x, True{}, t, p0)), Cd.Out.count(p0))
      +hvs_u = K.le.trans(List.length(&2, Nt.Wd, vs), t, u, hvs_t, htu)
      +nry = need.of_put(y, ok, u, o0, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, yw, Exp.budget(y), Md.Steps(k1, c, most), m1, pc1, kc1, acc, mgs, mxs, mqs, most,
        hgs, hvs_u, hutop, htop_p, hoky, evy, hi1, hbp1, at1, _ => htop_py => hbpy => fy(yw)(k1)(m1)(pc1)(kc1)(evy)(hvs_u)(hutop)(htop_py)(hi1)(hbpy)(at1))
      need.seq.put(y, ok, u, t, d, o0, r, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, yw, w, Exp.budget(y), 2n, Md.Steps(k1, c, most), m1, pc1, acc, mgs, mxs, mqs, most, htu, nry,
        +k2 => +m2 => +kc2 => +yl => +yh => _ => s1_2 => sr_2 => kb_u => hi2 => ry => +rmy2 => rby_u2 => nay => hy_lv => _ => hu2top => _ => hbo2 => at2 =>
          +pc2 = JumpTarget(pc1, Cd.Out.count(p0), Cd.Out.count(o0))
          +rmx2 = ref.match.keep_below(xr, n, m1, m2, fp, u, xl, xh, s1_2, sr_2, kb_u, rbx_u, rmx1)
          +hcomp = compat.ok2(ok, xr, yr, n, m2, fp, xl, xh, yl, yh, {==}, hy_lv, rmx2, rmy2)
          +rbx_top = ref_bound.mono(xr, u, top, hutop, rbx_u)
          +rby_top = ref_bound.mono(yr, Cd.Exp.next(y, ok, u), top, hu2top, rby_u2)
          put.narrow(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, t, top, r, o0, 2n, Md.Steps(k2, Md.Steps(k1, c, most), most), m2, pc2, acc, mgs, mxs, mqs, most, ht_top,
            byte.put(xr, yr, d, r, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, xw, yw, w, xl, xh, yl, yh, Md.Steps(k2, Md.Steps(k1, c, most), most), m2, pc2, kc2, acc, mgs, mxs, mqs, most,
              hgs, hvs_d, hd, hsp, nax, nay, hcomp, rbx_top, rby_top, rmx2, rmy2, rx, ry, hb_run, hi2, hbo2, at2))))

def exp.put.op.of(+op: Nt.Op, +x: Nt.Exp, +y: Nt.Exp, +d: Nat, +t: Nat, +r: Cd.Out,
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
  +htop_o: Li.Le(Out.top(Cd.Exp.put(Nt.Exp.op{op, x, y}, d, t, r)), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hbool: Ln.Bools(Nums.ls(n)),
  +hokx: ExpOk(x, n), +hoky: ExpOk(y, n),
  op_turn: OpTurn1(op, n),
  hi: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, m),
  hb: Bl.Block(Out.xs(Cd.Exp.put(Nt.Exp.op{op, x, y}, d, t, r)), n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, mgs, mxs, mqs),
  fx: @+xw: Nt.Wd -> {Nt.Exp.run(x, vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>} ->
    Li.Le(Out.top(Cd.Exp.put(x, t, t, Cd.Exp.need(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t), Cd.Calc.put(Cd.Op.calc(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t))), d, r)))), top) ->
    Bl.Block(Out.xs(Cd.Exp.put(x, t, t, Cd.Exp.need(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t), Cd.Calc.put(Cd.Op.calc(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t))), d, r)))), n, m, pc, kc) ->
    PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, xw, t, t, Cd.Exp.need(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t), Cd.Calc.put(Cd.Op.calc(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t))), d, r)), Cd.Exp.put(x, t, t, Cd.Exp.need(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t), Cd.Calc.put(Cd.Op.calc(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t))), d, r))), Exp.budget(x), c, m, pc, acc, mgs, mxs, mqs, most),
  fy: @+yw: Nt.Wd -> @+k1: Nat -> @+m1: Mm.Buffers -> @+pc1: U32 -> @+kc1: U32 ->
    {Nt.Exp.run(y, vs, ws, gs, pg) == Some{yw} : Maybe<&2, Nt.Wd>} ->
    Li.Le(List.length(&2, Nt.Wd, vs), Cd.Exp.next(x, True{}, t)) ->
    Li.Le(Cd.Exp.next(x, True{}, t), top) ->
    Li.Le(Out.top(Cd.Exp.put(y, Cd.Exp.next(x, True{}, t), Cd.Exp.next(x, True{}, t), Cd.Calc.put(Cd.Op.calc(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t))), d, r))), top) ->
    Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, m1) ->
    Bl.Block(Out.xs(Cd.Exp.put(y, Cd.Exp.next(x, True{}, t), Cd.Exp.next(x, True{}, t), Cd.Calc.put(Cd.Op.calc(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t))), d, r))), n, m1, pc1, kc1) ->
    Aw.At(Md.Steps(k1, c, most), m1, pc1, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, mgs, mxs, mqs) ->
    PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, yw, Cd.Exp.next(x, True{}, t), Cd.Exp.next(x, True{}, t), Cd.Calc.put(Cd.Op.calc(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t))), d, r), Cd.Exp.put(y, Cd.Exp.next(x, True{}, t), Cd.Exp.next(x, True{}, t), Cd.Calc.put(Cd.Op.calc(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t))), d, r)), Exp.budget(y), Md.Steps(k1, c, most), m1, pc1, acc, mgs, mxs, mqs, most),
  sxy: Sigma<&2, &2, Nt.Wd, xw => Sigma<&2, &2, Nt.Wd, yw =>
    K.P2({Nt.Exp.run(x, vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>}, K.P2({Nt.Exp.run(y, vs, ws, gs, pg) == Some{yw} : Maybe<&2, Nt.Wd>}, {Nt.Op.run(op, xw, yw) == Some{w} : Maybe<&2, Nt.Wd>}))>>) ->
  PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, t, r, Cd.Exp.put(Nt.Exp.op{op, x, y}, d, t, r), Nat.add(Exp.budget(x), Nat.add(Exp.budget(y), 4n)), c, m, pc, acc, mgs, mxs, mqs, most):
  (+xw, s1) = sxy
  (+yw, +s2) = s1
  +fp = Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)
  +u = Cd.Exp.next(x, True{}, t)
  +ok = Cd.Exp.ok2(x, True{}, t)
  +xr = Cd.Exp.ref(x, True{}, t)
  +yr = Cd.Exp.ref(y, ok, u)
  +calc = Cd.Op.calc(op, xr, yr)
  +q0 = Cd.Calc.put(calc, d, r)
  +p0 = Cd.Exp.need(y, ok, u, q0)
  +evx = K.p2.fst({Nt.Exp.run(x, vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>}, K.P2({Nt.Exp.run(y, vs, ws, gs, pg) == Some{yw} : Maybe<&2, Nt.Wd>}, {Nt.Op.run(op, xw, yw) == Some{w} : Maybe<&2, Nt.Wd>}), s2)
  +s3 = K.p2.snd({Nt.Exp.run(x, vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>}, K.P2({Nt.Exp.run(y, vs, ws, gs, pg) == Some{yw} : Maybe<&2, Nt.Wd>}, {Nt.Op.run(op, xw, yw) == Some{w} : Maybe<&2, Nt.Wd>}), s2)
  +evy = K.p2.fst({Nt.Exp.run(y, vs, ws, gs, pg) == Some{yw} : Maybe<&2, Nt.Wd>}, {Nt.Op.run(op, xw, yw) == Some{w} : Maybe<&2, Nt.Wd>}, s3)
  +hop = K.p2.snd({Nt.Exp.run(y, vs, ws, gs, pg) == Some{yw} : Maybe<&2, Nt.Wd>}, {Nt.Op.run(op, xw, yw) == Some{w} : Maybe<&2, Nt.Wd>}, s3)
  +nrx = need.of_put(x, True{}, t, p0, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, xw, Exp.budget(x), c, m, pc, kc, acc, mgs, mxs, mqs, most,
    hgs, hvs_t, ht_top, htop_o, hokx, evx, hi, hb, at, _ => htop_px => hbpx => fx(xw)(evx)(htop_px)(hbpx))
  need.seq.put(x, True{}, t, t, d, p0, r, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, xw, w, Exp.budget(x), Nat.add(Exp.budget(y), 4n), c, m, pc, acc, mgs, mxs, mqs, most, K.le.refl(t), nrx,
    +k1 => +m1 => +kc1 => +xl => +xh => _ => _ => _ => _ => +hi1 => rx => rmx1 => +rbx_u => nax => _ => +htu => +hutop => htop_p => hbp1 => +at1 =>
      +pc1 = JumpTarget(pc, Cd.Out.count(Cd.Exp.need(x, True{}, t, p0)), Cd.Out.count(p0))
      +hvs_u = K.le.trans(List.length(&2, Nt.Wd, vs), t, u, hvs_t, htu)
      +nry = need.of_put(y, ok, u, q0, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, yw, Exp.budget(y), Md.Steps(k1, c, most), m1, pc1, kc1, acc, mgs, mxs, mqs, most,
        hgs, hvs_u, hutop, htop_p, hoky, evy, hi1, hbp1, at1, _ => htop_py => hbpy => fy(yw)(k1)(m1)(pc1)(kc1)(evy)(hvs_u)(hutop)(htop_py)(hi1)(hbpy)(at1))
      need.seq.put(y, ok, u, t, d, q0, r, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, yw, w, Exp.budget(y), 4n, Md.Steps(k1, c, most), m1, pc1, acc, mgs, mxs, mqs, most, htu, nry,
        +k2 => +m2 => +kc2 => +yl => +yh => _ => s1_2 => sr_2 => kb_u => hi2 => ry => +rmy2 => rby_u2 => nay => hy_lv => _ => hu2top => _ => hbq2 => at2 =>
          +pc2 = JumpTarget(pc1, Cd.Out.count(p0), Cd.Out.count(q0))
          +rmx2 = ref.match.keep_below(xr, n, m1, m2, fp, u, xl, xh, s1_2, sr_2, kb_u, rbx_u, rmx1)
          +hcomp = compat.ok2(ok, xr, yr, n, m2, fp, xl, xh, yl, yh, {==}, hy_lv, rmx2, rmy2)
          +rbx_top = ref_bound.mono(xr, u, top, hutop, rbx_u)
          +rby_top = ref_bound.mono(yr, Cd.Exp.next(y, ok, u), top, hu2top, rby_u2)
          +pr = calc.put(calc, d, r, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, Md.Steps(k2, Md.Steps(k1, c, most), most), m2, pc2, kc2, acc, mgs, mxs, mqs, most,
            hgs, hvs_d, hd, hsp, op_turn(xr)(yr)(xw)(yw)(w)(xl)(xh)(yl)(yh)(m2)(fp)(top)(hbool)(nax)(nay)(hcomp)(rbx_top)(rby_top)(rmx2)(rmy2)(rx)(ry)(hop), hi2, hbq2, at2)
          put.narrow(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, t, top, r, q0, 4n, Md.Steps(k2, Md.Steps(k1, c, most), most), m2, pc2, acc, mgs, mxs, mqs, most, ht_top,
            put.weaken(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, top, r, q0, Calc.budget(calc), 4n, Md.Steps(k2, Md.Steps(k1, c, most), most), m2, pc2, acc, mgs, mxs, mqs, most, calc.budget.le4(calc), pr))))

def exp.put.if.peel_true(+a: Nt.Exp, +b: Nt.Exp, +d: Nat, +t: Nat, +r: Cd.Out, +pc_h: U32,
  +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +w: Nt.Wd, +c: Md.Cfg, +m: Mm.Buffers, +acc: U32,
  +mgs: List<&2, Maybe<&2, Nat>>, +mxs: Md.Bytes(), +mqs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs_d: Li.Le(List.length(&2, Nt.Wd, vs), d),
  +ht_top: Li.Le(t, top),
  +hd: Li.Le(1n+d, top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  pl: Sigma<&2, &2, U32, kc_h => Bl.Block(Out.xs(Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r)))), n, m, pc_h, kc_h)>,
  fa: @+kc_h: U32 -> Bl.Block(Out.xs(Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r)))), n, m, pc_h, kc_h) ->
    PutRes(n, top, two, s, vs, cs, bank, w, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r)), Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r))), Exp.budget(a), c, m, pc_h, acc, mgs, mxs, mqs, most)) ->
  PutRes(n, top, two, s, vs, cs, bank, w, d, t, r, Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r))), Nat.add(Exp.budget(a), 2n), c, m, pc_h, acc, mgs, mxs, mqs, most):
  (+kc_h, +hb_h) = pl
  +m0 = Cd.Exp.put(b, d, t, r)
  +g0 = Cd.Go(Cd.Out.count(r), m0)
  +h0 = Cd.Exp.put(a, d, t, g0)
  +htop = Li.le([d, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (hd, Unit{}), {==})
  +hvs = Li.le([List.length(&2, Nt.Wd, vs), d, top], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.v{0n}, Li.E.v{2n}, (hvs_d, (hd, Unit{})), {==})
  put.then.jump(n, top, two, s, vs, cs, bank, w, d, t, g0, r, h0, Exp.budget(a), 2n, c, m, pc_h, kc_h, acc, mgs, mxs, mqs, most, hd, ht_top, hb_h,
    peel.trans(h0, g0, r, peel.exp(a, d, t, g0), peel.trans(g0, m0, r, peel.go(Cd.Out.count(r), m0), peel.exp(b, d, t, r))),
    fa(kc_h)(hb_h),
    +ka => +ma => +kca => hia => hbga => ata =>
      %jump.trans(pc_h, Cd.Out.count(h0), Cd.Out.count(g0), Cd.Out.count(r)) : JumpRes(n, top, two, s, vs, cs, bank, _, 2n, Md.Steps(ka, c, most), ma, acc, mgs, mxs, mqs, most)
      go.step(Cd.Out.count(r), m0, n, top, two, s, vs, cs, bank, Md.Steps(ka, c, most), ma, JumpTarget(pc_h, Cd.Out.count(h0), Cd.Out.count(g0)), kca, acc, mgs, mxs, mqs, most, hgs, hvs, htop, hsp, hia, hbga, ata))

def exp.put.if.peel_false(+b: Nt.Exp, +d: Nat, +t: Nat, +r: Cd.Out, +pc_m: U32,
  +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +w: Nt.Wd, +c: Md.Cfg, +m: Mm.Buffers, +acc: U32,
  +mgs: List<&2, Maybe<&2, Nat>>, +mxs: Md.Bytes(), +mqs: Md.Bytes(), +most: U32,
  pl: Sigma<&2, &2, U32, kc_m => Bl.Block(Out.xs(Cd.Exp.put(b, d, t, r)), n, m, pc_m, kc_m)>,
  fb: @+kc_m: U32 -> Bl.Block(Out.xs(Cd.Exp.put(b, d, t, r)), n, m, pc_m, kc_m) ->
    PutRes(n, top, two, s, vs, cs, bank, w, d, t, r, Cd.Exp.put(b, d, t, r), Exp.budget(b), c, m, pc_m, acc, mgs, mxs, mqs, most)) ->
  PutRes(n, top, two, s, vs, cs, bank, w, d, t, r, Cd.Exp.put(b, d, t, r), Exp.budget(b), c, m, pc_m, acc, mgs, mxs, mqs, most):
  (+kc_m, hb_m) = pl
  fb(kc_m)(hb_m)

def exp.put.if.branch(res: Bool, +ss: List<&2, Cd.Step>, +a: Nt.Exp, +b: Nt.Exp, +d: Nat, +t: Nat, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32, +s: Nt.State, +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +w: Nt.Wd, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +mgs: List<&2, Maybe<&2, Nat>>, +mxs: Md.Bytes(), +mqs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, St.State.regs(s)), 8n),
  +hvs_d: Li.Le(List.length(&2, Nt.Wd, vs), d),
  +ht_top: Li.Le(t, top),
  +hd: Li.Le(1n+d, top),
  +htop_q: Li.Le(Out.top(Cd.Steps.put(ss, Cd.Out.count(Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r)))), Cd.Out.count(Cd.Exp.put(b, d, t, r)), Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r))))), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hs_le4: Li.Le(Nat.double(List.length(&2, Cd.Step, ss)), 4n),
  hev: StepsEval(ss, n, m, Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank), top, res),
  hi: Sp.Inv(n, top, two, s, vs, cs, bank, m),
  +hb: Bl.Block(Out.xs(Cd.Steps.put(ss, Cd.Out.count(Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r)))), Cd.Out.count(Cd.Exp.put(b, d, t, r)), Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r))))), n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, mgs, mxs, mqs),
  fa: {res == True{} : Bool} -> @+k1: Nat -> @+m1: Mm.Buffers -> @+kc1: U32 ->
    Li.Le(Out.top(Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r)))), top) ->
    Sp.Inv(n, top, two, s, vs, cs, bank, m1) ->
    Bl.Block(Out.xs(Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r)))), n, m1, JumpTarget(pc, Cd.Out.count(Cd.Steps.put(ss, Cd.Out.count(Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r)))), Cd.Out.count(Cd.Exp.put(b, d, t, r)), Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r))))), Cd.Out.count(Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r))))), kc1) ->
    Aw.At(Md.Steps(k1, c, most), m1, JumpTarget(pc, Cd.Out.count(Cd.Steps.put(ss, Cd.Out.count(Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r)))), Cd.Out.count(Cd.Exp.put(b, d, t, r)), Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r))))), Cd.Out.count(Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r))))), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, mgs, mxs, mqs) ->
    PutRes(n, top, two, s, vs, cs, bank, w, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r)), Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r))), Exp.budget(a), Md.Steps(k1, c, most), m1, JumpTarget(pc, Cd.Out.count(Cd.Steps.put(ss, Cd.Out.count(Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r)))), Cd.Out.count(Cd.Exp.put(b, d, t, r)), Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r))))), Cd.Out.count(Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r))))), acc, mgs, mxs, mqs, most),
  fb: {res == False{} : Bool} -> @+k1: Nat -> @+m1: Mm.Buffers -> @+kc1: U32 ->
    Li.Le(Out.top(Cd.Exp.put(b, d, t, r)), top) ->
    Sp.Inv(n, top, two, s, vs, cs, bank, m1) ->
    Bl.Block(Out.xs(Cd.Exp.put(b, d, t, r)), n, m1, JumpTarget(pc, Cd.Out.count(Cd.Steps.put(ss, Cd.Out.count(Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r)))), Cd.Out.count(Cd.Exp.put(b, d, t, r)), Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r))))), Cd.Out.count(Cd.Exp.put(b, d, t, r))), kc1) ->
    Aw.At(Md.Steps(k1, c, most), m1, JumpTarget(pc, Cd.Out.count(Cd.Steps.put(ss, Cd.Out.count(Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r)))), Cd.Out.count(Cd.Exp.put(b, d, t, r)), Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r))))), Cd.Out.count(Cd.Exp.put(b, d, t, r))), U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, mgs, mxs, mqs) ->
    PutRes(n, top, two, s, vs, cs, bank, w, d, t, r, Cd.Exp.put(b, d, t, r), Exp.budget(b), Md.Steps(k1, c, most), m1, JumpTarget(pc, Cd.Out.count(Cd.Steps.put(ss, Cd.Out.count(Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r)))), Cd.Out.count(Cd.Exp.put(b, d, t, r)), Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r))))), Cd.Out.count(Cd.Exp.put(b, d, t, r))), acc, mgs, mxs, mqs, most)) ->
  PutRes(n, top, two, s, vs, cs, bank, w, d, t, r, Cd.Steps.put(ss, Cd.Out.count(Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r)))), Cd.Out.count(Cd.Exp.put(b, d, t, r)), Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r)))), Nat.add(6n, Nat.max(Exp.budget(a), Exp.budget(b))), c, m, pc, acc, mgs, mxs, mqs, most):
  match res hev fa fb:
    case True{} hev0 fa0 _:
      +m0 = Cd.Exp.put(b, d, t, r)
      +g0 = Cd.Go(Cd.Out.count(r), m0)
      +h0 = Cd.Exp.put(a, d, t, g0)
      +q0 = Cd.Steps.put(ss, Cd.Out.count(h0), Cd.Out.count(m0), h0)
      +htop = Li.le([d, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (hd, Unit{}), {==})
      +hvs = Li.le([List.length(&2, Nt.Wd, vs), d, top], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.v{0n}, Li.E.v{2n}, (hvs_d, (hd, Unit{})), {==})
      +eq_top = out.top.steps(ss, Cd.Out.count(h0), Cd.Out.count(m0), h0)
      +htop_h : Li.Le(Out.top(h0), top) = (%eq_top : Li.Le(_, top); htop_q)
      +j1 = jump.weaken(n, top, two, s, vs, cs, bank, JumpTarget(pc, Cd.Out.count(q0), Cd.Out.count(h0)), Nat.double(List.length(&2, Cd.Step, ss)), 4n, c, m, acc, mgs, mxs, mqs, most, hs_le4,
        steps.put(ss, Cd.Out.count(h0), Cd.Out.count(m0), h0, True{}, n, top, two, s, vs, cs, bank, c, m, pc, kc, acc, mgs, mxs, mqs, most, hgs, hvs, htop, hsp, {==}, hev0, hi, hb, at))
      +pr = jump.then.put(n, top, two, s, vs, cs, bank, w, d, t, h0, r, q0, 4n, Nat.add(Exp.budget(a), 2n), c, m, pc, acc, mgs, mxs, mqs, most, ht_top, j1,
        +k1 => +m1 => s3_1 => _ => _ => _ => hi1 => at1 =>
          +pc1 = JumpTarget(pc, Cd.Out.count(q0), Cd.Out.count(h0))
          +pl = peel.steps(ss, Cd.Out.count(h0), Cd.Out.count(m0), h0)(n)(m1)(pc)(kc)(Bl.block.same3(Out.xs(q0), n, m, m1, pc, kc, s3_1, hb))
          exp.put.if.peel_true(a, b, d, t, r, pc1, n, top, two, s, vs, cs, bank, w, Md.Steps(k1, c, most), m1, acc, mgs, mxs, mqs, most,
            hgs, hvs_d, ht_top, hd, hsp, pl, +kc1 => hbh1 => fa0({==})(k1)(m1)(kc1)(htop_h)(hi1)(hbh1)(at1)))
      +hle_b = Li.le([Exp.budget(a), Nat.max(Exp.budget(a), Exp.budget(b))], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}],
        Li.E.a{Li.E.k{4n}, Li.E.a{Li.E.v{0n}, Li.E.k{2n}}}, Li.E.a{Li.E.k{6n}, Li.E.v{1n}}, (max.ge.l(Exp.budget(a), Exp.budget(b)), Unit{}), {==})
      put.weaken(n, top, two, s, vs, cs, bank, w, d, t, r, q0, Nat.add(4n, Nat.add(Exp.budget(a), 2n)), Nat.add(6n, Nat.max(Exp.budget(a), Exp.budget(b))), c, m, pc, acc, mgs, mxs, mqs, most, hle_b, pr)
    case False{} hev0 _ fb0:
      +m0 = Cd.Exp.put(b, d, t, r)
      +g0 = Cd.Go(Cd.Out.count(r), m0)
      +h0 = Cd.Exp.put(a, d, t, g0)
      +q0 = Cd.Steps.put(ss, Cd.Out.count(h0), Cd.Out.count(m0), h0)
      +htop = Li.le([d, top], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.k{1n}, Li.E.v{1n}, (hd, Unit{}), {==})
      +hvs = Li.le([List.length(&2, Nt.Wd, vs), d, top], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.v{0n}, Li.E.v{2n}, (hvs_d, (hd, Unit{})), {==})
      +eq_top = out.top.steps(ss, Cd.Out.count(h0), Cd.Out.count(m0), h0)
      +htop_h : Li.Le(Out.top(h0), top) = (%eq_top : Li.Le(_, top); htop_q)
      +htop_g = K.le.trans(Out.top(g0), Out.top(h0), top, K.p2.snd(Li.Le(1n+d, Out.top(h0)), Li.Le(Out.top(g0), Out.top(h0)), out.top.exp(a, d, t, g0)), htop_h)
      +htop_m : Li.Le(Out.top(m0), top) = (%out.top.ins(m0, Cd.Instr{Ma.Op.go{}, Cd.Ref.any{}, Cd.Ref.any{}, 0, Cd.Far(Cd.Out.count(r), m0)}) : Li.Le(_, top); htop_g)
      +j1 = jump.weaken(n, top, two, s, vs, cs, bank, JumpTarget(pc, Cd.Out.count(q0), Cd.Out.count(m0)), Nat.double(List.length(&2, Cd.Step, ss)), 4n, c, m, acc, mgs, mxs, mqs, most, hs_le4,
        steps.put(ss, Cd.Out.count(h0), Cd.Out.count(m0), h0, False{}, n, top, two, s, vs, cs, bank, c, m, pc, kc, acc, mgs, mxs, mqs, most, hgs, hvs, htop, hsp, {==}, hev0, hi, hb, at))
      +pr = jump.then.put(n, top, two, s, vs, cs, bank, w, d, t, m0, r, q0, 4n, Exp.budget(b), c, m, pc, acc, mgs, mxs, mqs, most, ht_top, j1,
        +k1 => +m1 => s3_1 => _ => _ => _ => hi1 => at1 =>
          +pc1 = JumpTarget(pc, Cd.Out.count(q0), Cd.Out.count(m0))
          peel_m = peel.trans(q0, h0, m0, peel.steps(ss, Cd.Out.count(h0), Cd.Out.count(m0), h0),
            peel.trans(h0, g0, m0, peel.exp(a, d, t, g0), peel.go(Cd.Out.count(r), m0)))
          +pl = peel_m(n)(m1)(pc)(kc)(Bl.block.same3(Out.xs(q0), n, m, m1, pc, kc, s3_1, hb))
          exp.put.if.peel_false(b, d, t, r, pc1, n, top, two, s, vs, cs, bank, w, Md.Steps(k1, c, most), m1, acc, mgs, mxs, mqs, most,
            pl, +kc1 => hbm1 => fb0({==})(k1)(m1)(kc1)(htop_m)(hi1)(hbm1)(at1)))
      +hle_b = Li.le([Exp.budget(b), Nat.max(Exp.budget(a), Exp.budget(b))], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}],
        Li.E.a{Li.E.k{4n}, Li.E.v{0n}}, Li.E.a{Li.E.k{6n}, Li.E.v{1n}}, (max.ge.r(Exp.budget(a), Exp.budget(b)), Unit{}), {==})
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
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hbool: Ln.Bools(Nums.ls(n)),
  +htok: TestOk(op, n), +hokx: ExpOk(x, n), +hoky: ExpOk(y, n),
  test_val: TestVal1(op, n),
  hi: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, m),
  hb: Bl.Block(Out.xs(Cd.Exp.put(Nt.Exp.if{op, x, y, a, b}, d, t, r)), n, m, pc, kc),
  at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, mgs, mxs, mqs),
  fx: @+xw: Nt.Wd -> {Nt.Exp.run(x, vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>} ->
    Li.Le(Out.top(Cd.Exp.put(x, t, t, Cd.Exp.need(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t), Cd.Steps.put(Cd.Test.steps(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t))), Cd.Out.count(Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r)))), Cd.Out.count(Cd.Exp.put(b, d, t, r)), Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r))))))), top) ->
    Bl.Block(Out.xs(Cd.Exp.put(x, t, t, Cd.Exp.need(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t), Cd.Steps.put(Cd.Test.steps(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t))), Cd.Out.count(Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r)))), Cd.Out.count(Cd.Exp.put(b, d, t, r)), Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r))))))), n, m, pc, kc) ->
    PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, xw, t, t, Cd.Exp.need(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t), Cd.Steps.put(Cd.Test.steps(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t))), Cd.Out.count(Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r)))), Cd.Out.count(Cd.Exp.put(b, d, t, r)), Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r))))), Cd.Exp.put(x, t, t, Cd.Exp.need(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t), Cd.Steps.put(Cd.Test.steps(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t))), Cd.Out.count(Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r)))), Cd.Out.count(Cd.Exp.put(b, d, t, r)), Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r)))))), Exp.budget(x), c, m, pc, acc, mgs, mxs, mqs, most),
  fy: @+yw: Nt.Wd -> @+k1: Nat -> @+m1: Mm.Buffers -> @+pc1: U32 -> @+kc1: U32 ->
    {Nt.Exp.run(y, vs, ws, gs, pg) == Some{yw} : Maybe<&2, Nt.Wd>} ->
    Li.Le(List.length(&2, Nt.Wd, vs), Cd.Exp.next(x, True{}, t)) ->
    Li.Le(Cd.Exp.next(x, True{}, t), top) ->
    Li.Le(Out.top(Cd.Exp.put(y, Cd.Exp.next(x, True{}, t), Cd.Exp.next(x, True{}, t), Cd.Steps.put(Cd.Test.steps(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t))), Cd.Out.count(Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r)))), Cd.Out.count(Cd.Exp.put(b, d, t, r)), Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r)))))), top) ->
    Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, m1) ->
    Bl.Block(Out.xs(Cd.Exp.put(y, Cd.Exp.next(x, True{}, t), Cd.Exp.next(x, True{}, t), Cd.Steps.put(Cd.Test.steps(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t))), Cd.Out.count(Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r)))), Cd.Out.count(Cd.Exp.put(b, d, t, r)), Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r)))))), n, m1, pc1, kc1) ->
    Aw.At(Md.Steps(k1, c, most), m1, pc1, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, mgs, mxs, mqs) ->
    PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, yw, Cd.Exp.next(x, True{}, t), Cd.Exp.next(x, True{}, t), Cd.Steps.put(Cd.Test.steps(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t))), Cd.Out.count(Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r)))), Cd.Out.count(Cd.Exp.put(b, d, t, r)), Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r)))), Cd.Exp.put(y, Cd.Exp.next(x, True{}, t), Cd.Exp.next(x, True{}, t), Cd.Steps.put(Cd.Test.steps(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t))), Cd.Out.count(Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r)))), Cd.Out.count(Cd.Exp.put(b, d, t, r)), Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r))))), Exp.budget(y), Md.Steps(k1, c, most), m1, pc1, acc, mgs, mxs, mqs, most),
  fa: @+ca: Md.Cfg -> @+ma: Mm.Buffers -> @+pca: U32 -> @+kca: U32 ->
    {Nt.Exp.run(a, vs, ws, gs, pg) == Some{w} : Maybe<&2, Nt.Wd>} ->
    Li.Le(Out.top(Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r)))), top) ->
    Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, ma) ->
    Bl.Block(Out.xs(Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r)))), n, ma, pca, kca) ->
    Aw.At(ca, ma, pca, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, mgs, mxs, mqs) ->
    PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r)), Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r))), Exp.budget(a), ca, ma, pca, acc, mgs, mxs, mqs, most),
  fb: @+cb: Md.Cfg -> @+mb: Mm.Buffers -> @+pcb: U32 -> @+kcb: U32 ->
    {Nt.Exp.run(b, vs, ws, gs, pg) == Some{w} : Maybe<&2, Nt.Wd>} ->
    Li.Le(Out.top(Cd.Exp.put(b, d, t, r)), top) ->
    Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, mb) ->
    Bl.Block(Out.xs(Cd.Exp.put(b, d, t, r)), n, mb, pcb, kcb) ->
    Aw.At(cb, mb, pcb, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, mgs, mxs, mqs) ->
    PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, t, r, Cd.Exp.put(b, d, t, r), Exp.budget(b), cb, mb, pcb, acc, mgs, mxs, mqs, most),
  sxy: Sigma<&2, &2, Nt.Wd, xw => Sigma<&2, &2, Nt.Wd, yw => Sigma<&2, &2, Bool, res =>
    K.P2({Nt.Exp.run(x, vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>},
      K.P2({Nt.Exp.run(y, vs, ws, gs, pg) == Some{yw} : Maybe<&2, Nt.Wd>},
        K.P2({Nt.Test.run(op, xw, yw) == Some{res} : Maybe<&2, Bool>},
             {Bool.pick(Maybe<&2, Nt.Wd>, res, Nt.Exp.run(a, vs, ws, gs, pg), Nt.Exp.run(b, vs, ws, gs, pg)) == Some{w} : Maybe<&2, Nt.Wd>})))>>>) ->
  PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, t, r, Cd.Exp.put(Nt.Exp.if{op, x, y, a, b}, d, t, r), Nat.add(Exp.budget(x), Nat.add(Exp.budget(y), Nat.add(6n, Nat.max(Exp.budget(a), Exp.budget(b))))), c, m, pc, acc, mgs, mxs, mqs, most):
  (+xw, s1) = sxy
  (+yw, s2) = s1
  (+res, +s3) = s2
  +fp = Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)
  +u = Cd.Exp.next(x, True{}, t)
  +ok = Cd.Exp.ok2(x, True{}, t)
  +xr = Cd.Exp.ref(x, True{}, t)
  +yr = Cd.Exp.ref(y, ok, u)
  +m0 = Cd.Exp.put(b, d, t, r)
  +h0 = Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), m0))
  +ss = Cd.Test.steps(op, xr, yr)
  +q0 = Cd.Steps.put(ss, Cd.Out.count(h0), Cd.Out.count(m0), h0)
  +p0 = Cd.Exp.need(y, ok, u, q0)
  +evx = K.p2.fst({Nt.Exp.run(x, vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>}, K.P2({Nt.Exp.run(y, vs, ws, gs, pg) == Some{yw} : Maybe<&2, Nt.Wd>}, K.P2({Nt.Test.run(op, xw, yw) == Some{res} : Maybe<&2, Bool>}, {Bool.pick(Maybe<&2, Nt.Wd>, res, Nt.Exp.run(a, vs, ws, gs, pg), Nt.Exp.run(b, vs, ws, gs, pg)) == Some{w} : Maybe<&2, Nt.Wd>})), s3)
  +s4 = K.p2.snd({Nt.Exp.run(x, vs, ws, gs, pg) == Some{xw} : Maybe<&2, Nt.Wd>}, K.P2({Nt.Exp.run(y, vs, ws, gs, pg) == Some{yw} : Maybe<&2, Nt.Wd>}, K.P2({Nt.Test.run(op, xw, yw) == Some{res} : Maybe<&2, Bool>}, {Bool.pick(Maybe<&2, Nt.Wd>, res, Nt.Exp.run(a, vs, ws, gs, pg), Nt.Exp.run(b, vs, ws, gs, pg)) == Some{w} : Maybe<&2, Nt.Wd>})), s3)
  +evy = K.p2.fst({Nt.Exp.run(y, vs, ws, gs, pg) == Some{yw} : Maybe<&2, Nt.Wd>}, K.P2({Nt.Test.run(op, xw, yw) == Some{res} : Maybe<&2, Bool>}, {Bool.pick(Maybe<&2, Nt.Wd>, res, Nt.Exp.run(a, vs, ws, gs, pg), Nt.Exp.run(b, vs, ws, gs, pg)) == Some{w} : Maybe<&2, Nt.Wd>}), s4)
  +s5 = K.p2.snd({Nt.Exp.run(y, vs, ws, gs, pg) == Some{yw} : Maybe<&2, Nt.Wd>}, K.P2({Nt.Test.run(op, xw, yw) == Some{res} : Maybe<&2, Bool>}, {Bool.pick(Maybe<&2, Nt.Wd>, res, Nt.Exp.run(a, vs, ws, gs, pg), Nt.Exp.run(b, vs, ws, gs, pg)) == Some{w} : Maybe<&2, Nt.Wd>}), s4)
  +htest = K.p2.fst({Nt.Test.run(op, xw, yw) == Some{res} : Maybe<&2, Bool>}, {Bool.pick(Maybe<&2, Nt.Wd>, res, Nt.Exp.run(a, vs, ws, gs, pg), Nt.Exp.run(b, vs, ws, gs, pg)) == Some{w} : Maybe<&2, Nt.Wd>}, s5)
  +hbr = K.p2.snd({Nt.Test.run(op, xw, yw) == Some{res} : Maybe<&2, Bool>}, {Bool.pick(Maybe<&2, Nt.Wd>, res, Nt.Exp.run(a, vs, ws, gs, pg), Nt.Exp.run(b, vs, ws, gs, pg)) == Some{w} : Maybe<&2, Nt.Wd>}, s5)
  +nrx = need.of_put(x, True{}, t, p0, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, xw, Exp.budget(x), c, m, pc, kc, acc, mgs, mxs, mqs, most,
    hgs, hvs_t, ht_top, htop_o, hokx, evx, hi, hb, at, _ => htop_px => hbpx => fx(xw)(evx)(htop_px)(hbpx))
  need.seq.put(x, True{}, t, t, d, p0, r, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, xw, w, Exp.budget(x), Nat.add(Exp.budget(y), Nat.add(6n, Nat.max(Exp.budget(a), Exp.budget(b)))), c, m, pc, acc, mgs, mxs, mqs, most, K.le.refl(t), nrx,
    +k1 => +m1 => +kc1 => +xl => +xh => _ => _ => _ => _ => +hi1 => rx => rmx1 => +rbx_u => nax => _ => +htu => +hutop => htop_p => hbp1 => +at1 =>
      +pc1 = JumpTarget(pc, Cd.Out.count(Cd.Exp.need(x, True{}, t, p0)), Cd.Out.count(p0))
      +hvs_u = K.le.trans(List.length(&2, Nt.Wd, vs), t, u, hvs_t, htu)
      +nry = need.of_put(y, ok, u, q0, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, yw, Exp.budget(y), Md.Steps(k1, c, most), m1, pc1, kc1, acc, mgs, mxs, mqs, most,
        hgs, hvs_u, hutop, htop_p, hoky, evy, hi1, hbp1, at1, _ => htop_py => hbpy => fy(yw)(k1)(m1)(pc1)(kc1)(evy)(hvs_u)(hutop)(htop_py)(hi1)(hbpy)(at1))
      need.seq.put(y, ok, u, t, d, q0, r, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, yw, w, Exp.budget(y), Nat.add(6n, Nat.max(Exp.budget(a), Exp.budget(b))), Md.Steps(k1, c, most), m1, pc1, acc, mgs, mxs, mqs, most, htu, nry,
        +k2 => +m2 => +kc2 => +yl => +yh => _ => s1_2 => sr_2 => kb_u => hi2 => ry => +rmy2 => rby_u2 => nay => hy_lv => _ => hu2top => htop_q => hbq2 => at2 =>
          +pc2 = JumpTarget(pc1, Cd.Out.count(p0), Cd.Out.count(q0))
          +rmx2 = ref.match.keep_below(xr, n, m1, m2, fp, u, xl, xh, s1_2, sr_2, kb_u, rbx_u, rmx1)
          +hcomp = compat.ok2(ok, xr, yr, n, m2, fp, xl, xh, yl, yh, {==}, hy_lv, rmx2, rmy2)
          +rbx_top = ref_bound.mono(xr, u, top, hutop, rbx_u)
          +rby_top = ref_bound.mono(yr, Cd.Exp.next(y, ok, u), top, hu2top, rby_u2)
          +hev = test_val(xr)(yr)(xw)(yw)(res)(xl)(xh)(yl)(yh)(m2)(fp)(top)(hbool)(htok)(nax)(nay)(hcomp)(rbx_top)(rby_top)(rmx2)(rmy2)(rx)(ry)(htest)
          exp.put.if.branch(res, ss, a, b, d, t, r, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, Md.Steps(k2, Md.Steps(k1, c, most), most), m2, pc2, kc2, acc, mgs, mxs, mqs, most,
            hgs, hvs_d, ht_top, hd, htop_q, hsp, test.steps.budget(op, xr, yr), hev, hi2, hbq2, at2,
            ert => +k3 => +m3 => +kc3 => htop_h => hi3 => hbh3 => at3 =>
              +eva : {Nt.Exp.run(a, vs, ws, gs, pg) == Some{w} : Maybe<&2, Nt.Wd>} = (%ert : {Bool.pick(Maybe<&2, Nt.Wd>, _, Nt.Exp.run(a, vs, ws, gs, pg), Nt.Exp.run(b, vs, ws, gs, pg)) == Some{w} : Maybe<&2, Nt.Wd>}; hbr)
              fa(Md.Steps(k3, Md.Steps(k2, Md.Steps(k1, c, most), most), most))(m3)(JumpTarget(pc2, Cd.Out.count(q0), Cd.Out.count(h0)))(kc3)(eva)(htop_h)(hi3)(hbh3)(at3),
            erf => +k3 => +m3 => +kc3 => htop_m => hi3 => hbm3 => at3 =>
              +evb : {Nt.Exp.run(b, vs, ws, gs, pg) == Some{w} : Maybe<&2, Nt.Wd>} = (%erf : {Bool.pick(Maybe<&2, Nt.Wd>, _, Nt.Exp.run(a, vs, ws, gs, pg), Nt.Exp.run(b, vs, ws, gs, pg)) == Some{w} : Maybe<&2, Nt.Wd>}; hbr)
              fb(Md.Steps(k3, Md.Steps(k2, Md.Steps(k1, c, most), most), most))(m3)(JumpTarget(pc2, Cd.Out.count(q0), Cd.Out.count(m0)))(kc3)(evb)(htop_m)(hi3)(hbm3)(at3))))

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
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hbool: Ln.Bools(Nums.ls(n)),
  +hok: ExpOk(e, n),
  wits: ExpWits(e, n),
  +ev: {Nt.Exp.run(e, vs, ws, gs, pg) == Some{w} : Maybe<&2, Nt.Wd>},
  +hi: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, m),
  hb: Bl.Block(Out.xs(Cd.Exp.put(e, d, t, r)), n, m, pc, kc),
  +at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, mgs, mxs, mqs)) ->
  PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, t, r, Cd.Exp.put(e, d, t, r), Exp.budget(e), c, m, pc, acc, mgs, mxs, mqs, most):
  match e htop_o hok wits ev hb:
    case Nt.Exp.loc{+i} htop0 hok0 _ ev0 hb0:
      +hd = K.le.trans(1n+d, Out.top(Cd.Exp.put(Nt.Exp.loc{i}, d, t, r)), top,
        K.p2.fst(Li.Le(1n+d, Out.top(Cd.Exp.put(Nt.Exp.loc{i}, d, t, r))), Li.Le(Out.top(r), Out.top(Cd.Exp.put(Nt.Exp.loc{i}, d, t, r))), out.top.exp(Nt.Exp.loc{i}, d, t, r)), htop0)
      exp.put.place_move(Nt.Exp.loc{i}, Cd.Ref.local{i}, d, t, r, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, c, m, pc, kc, acc, mgs, mxs, mqs, most,
        hgs, hvs_d, ht_top, hd, hsp, hi, hb0, at,
        exp.place.match(Nt.Exp.loc{i}, True{}, Cd.Ref.local{i}, w, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, m, hgs, hok0, {==}, ev0, hi))
    case Nt.Exp.imm{+w0} htop0 hok0 _ ev0 hb0:
      +hd = K.le.trans(1n+d, Out.top(Cd.Exp.put(Nt.Exp.imm{w0}, d, t, r)), top,
        K.p2.fst(Li.Le(1n+d, Out.top(Cd.Exp.put(Nt.Exp.imm{w0}, d, t, r))), Li.Le(Out.top(r), Out.top(Cd.Exp.put(Nt.Exp.imm{w0}, d, t, r))), out.top.exp(Nt.Exp.imm{w0}, d, t, r)), htop0)
      exp.put.place_move(Nt.Exp.imm{w0}, Cd.Wd.ref(w0), d, t, r, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, c, m, pc, kc, acc, mgs, mxs, mqs, most,
        hgs, hvs_d, ht_top, hd, hsp, hi, hb0, at,
        exp.place.match(Nt.Exp.imm{w0}, True{}, Cd.Wd.ref(w0), w, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, m, hgs, hok0, {==}, ev0, hi))
    case Nt.Exp.reg{+i} htop0 hok0 _ ev0 hb0:
      +hd = K.le.trans(1n+d, Out.top(Cd.Exp.put(Nt.Exp.reg{i}, d, t, r)), top,
        K.p2.fst(Li.Le(1n+d, Out.top(Cd.Exp.put(Nt.Exp.reg{i}, d, t, r))), Li.Le(Out.top(r), Out.top(Cd.Exp.put(Nt.Exp.reg{i}, d, t, r))), out.top.exp(Nt.Exp.reg{i}, d, t, r)), htop0)
      exp.put.place_move(Nt.Exp.reg{i}, Cd.Ref.reg{U32.add(8, U32.from_nat(i))}, d, t, r, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, c, m, pc, kc, acc, mgs, mxs, mqs, most,
        hgs, hvs_d, ht_top, hd, hsp, hi, hb0, at,
        exp.place.match(Nt.Exp.reg{i}, True{}, Cd.Ref.reg{U32.add(8, U32.from_nat(i))}, w, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, m, hgs, hok0, {==}, ev0, hi))
    case Nt.Exp.load{+x, +i} htop0 hok0 wx ev0 hb0:
      exp.put.load.case(Cd.Exp.place(Nt.Exp.load{x, i}, True{}), x, i, d, t, r, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, w, c, m, pc, kc, acc, mgs, mxs, mqs, most,
        hgs, hvs_d, hvs_t, ht_top, htop0, hsp, hok0, ev0, {==}, hi, hb0, at,
        +xw => evx => htop_p => hbp =>
          exp.put(x, t, t, Cd.Load.put(Cd.Exp.ref(x, False{}, t), i, d, r), n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, xw, c, m, pc, kc, acc, mgs, mxs, mqs, most,
            hgs, hvs_t, hvs_t, ht_top, htop_p, hsp, hbool, hok0, wx, evx, hi, hbp, at))
    case Nt.Exp.field{+k, +x, +i} htop0 hok0 wx ev0 hb0:
      +hd = K.le.trans(1n+d, Out.top(Cd.Exp.put(Nt.Exp.field{k, x, i}, d, t, r)), top,
        K.p2.fst(Li.Le(1n+d, Out.top(Cd.Exp.put(Nt.Exp.field{k, x, i}, d, t, r))), Li.Le(Out.top(r), Out.top(Cd.Exp.put(Nt.Exp.field{k, x, i}, d, t, r))), out.top.exp(Nt.Exp.field{k, x, i}, d, t, r)), htop0)
      exp.put.field.of(k, x, i, d, t, r, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, w, c, m, pc, kc, acc, mgs, mxs, mqs, most,
        hgs, hvs_d, hvs_t, ht_top, hd, htop0, hsp, hbool, hok0, hi, hb0, at,
        +xw => evx => htop_p => hbp =>
          exp.put(x, t, t, Cd.Field.put(Nt.Special.of(k), i, Cd.Exp.ref(x, False{}, t), d, r), n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, xw, c, m, pc, kc, acc, mgs, mxs, mqs, most,
            hgs, hvs_t, hvs_t, ht_top, htop_p, hsp, hbool, hok0, wx, evx, hi, hbp, at),
        exp.field.some(Nt.Exp.run(x, vs, ws, gs, pg), ws, pg, k, i, w, ev0))
    case Nt.Exp.byte{+x, +y} htop0 +hok0 wxy ev0 hb0:
      +hd = K.le.trans(1n+d, Out.top(Cd.Exp.put(Nt.Exp.byte{x, y}, d, t, r)), top,
        K.p2.fst(Li.Le(1n+d, Out.top(Cd.Exp.put(Nt.Exp.byte{x, y}, d, t, r))), Li.Le(Out.top(r), Out.top(Cd.Exp.put(Nt.Exp.byte{x, y}, d, t, r))), out.top.exp(Nt.Exp.byte{x, y}, d, t, r)), htop0)
      +hokx = K.p2.fst(ExpOk(x, n), ExpOk(y, n), hok0)
      +hoky = K.p2.snd(ExpOk(x, n), ExpOk(y, n), hok0)
      wxy(PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, t, r, Cd.Exp.put(Nt.Exp.byte{x, y}, d, t, r), Nat.add(Exp.budget(x), Nat.add(Exp.budget(y), 2n)), c, m, pc, acc, mgs, mxs, mqs, most))(
        wx => wy =>
          exp.put.byte.of(x, y, d, t, r, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, w, c, m, pc, kc, acc, mgs, mxs, mqs, most,
            hgs, hvs_d, hvs_t, ht_top, hd, htop0, hsp, hokx, hoky, hi, hb0, at,
            +xw => evx => htop_px => hbpx =>
              exp.put(x, t, t, Cd.Exp.need(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t), Cd.Give(Ma.Op.byte{}, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t)), d, r)), n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, xw, c, m, pc, kc, acc, mgs, mxs, mqs, most,
                hgs, hvs_t, hvs_t, ht_top, htop_px, hsp, hbool, hokx, wx, evx, hi, hbpx, at),
            +yw => +k1 => +m1 => +pc1 => +kc1 => evy => +hvs_u => hutop => htop_py => hi1 => hbpy => at1 =>
              exp.put(y, Cd.Exp.next(x, True{}, t), Cd.Exp.next(x, True{}, t), Cd.Give(Ma.Op.byte{}, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t)), d, r), n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, yw, Md.Steps(k1, c, most), m1, pc1, kc1, acc, mgs, mxs, mqs, most,
                hgs, hvs_u, hvs_u, hutop, htop_py, hsp, hbool, hoky, wy, evy, hi1, hbpy, at1),
            exp.byte.some(Nt.Exp.run(x, vs, ws, gs, pg), Nt.Exp.run(y, vs, ws, gs, pg), ws, pg, w, ev0)))
    case Nt.Exp.op{+op, +x, +y} htop0 +hok0 wop ev0 hb0:
      +hd = K.le.trans(1n+d, Out.top(Cd.Exp.put(Nt.Exp.op{op, x, y}, d, t, r)), top,
        K.p2.fst(Li.Le(1n+d, Out.top(Cd.Exp.put(Nt.Exp.op{op, x, y}, d, t, r))), Li.Le(Out.top(r), Out.top(Cd.Exp.put(Nt.Exp.op{op, x, y}, d, t, r))), out.top.exp(Nt.Exp.op{op, x, y}, d, t, r)), htop0)
      +hokx = K.p2.fst(ExpOk(x, n), ExpOk(y, n), hok0)
      +hoky = K.p2.snd(ExpOk(x, n), ExpOk(y, n), hok0)
      wop(PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, t, r, Cd.Exp.put(Nt.Exp.op{op, x, y}, d, t, r), Nat.add(Exp.budget(x), Nat.add(Exp.budget(y), 4n)), c, m, pc, acc, mgs, mxs, mqs, most))(
        op_turn => wxy =>
          wxy(PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, t, r, Cd.Exp.put(Nt.Exp.op{op, x, y}, d, t, r), Nat.add(Exp.budget(x), Nat.add(Exp.budget(y), 4n)), c, m, pc, acc, mgs, mxs, mqs, most))(
            wx => wy =>
              exp.put.op.of(op, x, y, d, t, r, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, w, c, m, pc, kc, acc, mgs, mxs, mqs, most,
                hgs, hvs_d, hvs_t, ht_top, hd, htop0, hsp, hbool, hokx, hoky, op_turn, hi, hb0, at,
                +xw => evx => htop_px => hbpx =>
                  exp.put(x, t, t, Cd.Exp.need(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t), Cd.Calc.put(Cd.Op.calc(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t))), d, r)), n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, xw, c, m, pc, kc, acc, mgs, mxs, mqs, most,
                    hgs, hvs_t, hvs_t, ht_top, htop_px, hsp, hbool, hokx, wx, evx, hi, hbpx, at),
                +yw => +k1 => +m1 => +pc1 => +kc1 => evy => +hvs_u => hutop => htop_py => hi1 => hbpy => at1 =>
                  exp.put(y, Cd.Exp.next(x, True{}, t), Cd.Exp.next(x, True{}, t), Cd.Calc.put(Cd.Op.calc(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t))), d, r), n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, yw, Md.Steps(k1, c, most), m1, pc1, kc1, acc, mgs, mxs, mqs, most,
                    hgs, hvs_u, hvs_u, hutop, htop_py, hsp, hbool, hoky, wy, evy, hi1, hbpy, at1),
                exp.op.some(op, Nt.Exp.run(x, vs, ws, gs, pg), Nt.Exp.run(y, vs, ws, gs, pg), w, ev0))))
    case Nt.Exp.if{+op, +x, +y, +a, +b} htop0 +hok0 wif ev0 hb0:
      +hd = K.le.trans(1n+d, Out.top(Cd.Exp.put(Nt.Exp.if{op, x, y, a, b}, d, t, r)), top,
        K.p2.fst(Li.Le(1n+d, Out.top(Cd.Exp.put(Nt.Exp.if{op, x, y, a, b}, d, t, r))), Li.Le(Out.top(r), Out.top(Cd.Exp.put(Nt.Exp.if{op, x, y, a, b}, d, t, r))), out.top.exp(Nt.Exp.if{op, x, y, a, b}, d, t, r)), htop0)
      +htok = K.p2.fst(TestOk(op, n), K.P2(ExpOk(x, n), K.P2(ExpOk(y, n), K.P2(ExpOk(a, n), ExpOk(b, n)))), hok0)
      +hok1 = K.p2.snd(TestOk(op, n), K.P2(ExpOk(x, n), K.P2(ExpOk(y, n), K.P2(ExpOk(a, n), ExpOk(b, n)))), hok0)
      +hokx = K.p2.fst(ExpOk(x, n), K.P2(ExpOk(y, n), K.P2(ExpOk(a, n), ExpOk(b, n))), hok1)
      +hok2 = K.p2.snd(ExpOk(x, n), K.P2(ExpOk(y, n), K.P2(ExpOk(a, n), ExpOk(b, n))), hok1)
      +hoky = K.p2.fst(ExpOk(y, n), K.P2(ExpOk(a, n), ExpOk(b, n)), hok2)
      +hok3 = K.p2.snd(ExpOk(y, n), K.P2(ExpOk(a, n), ExpOk(b, n)), hok2)
      +hoka = K.p2.fst(ExpOk(a, n), ExpOk(b, n), hok3)
      +hokb = K.p2.snd(ExpOk(a, n), ExpOk(b, n), hok3)
      wif(PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, t, r, Cd.Exp.put(Nt.Exp.if{op, x, y, a, b}, d, t, r), Nat.add(Exp.budget(x), Nat.add(Exp.budget(y), Nat.add(6n, Nat.max(Exp.budget(a), Exp.budget(b))))), c, m, pc, acc, mgs, mxs, mqs, most))(
        test_val => w_all =>
          w_all(PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, t, r, Cd.Exp.put(Nt.Exp.if{op, x, y, a, b}, d, t, r), Nat.add(Exp.budget(x), Nat.add(Exp.budget(y), Nat.add(6n, Nat.max(Exp.budget(a), Exp.budget(b))))), c, m, pc, acc, mgs, mxs, mqs, most))(
            wxy => wab =>
              wxy(PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, t, r, Cd.Exp.put(Nt.Exp.if{op, x, y, a, b}, d, t, r), Nat.add(Exp.budget(x), Nat.add(Exp.budget(y), Nat.add(6n, Nat.max(Exp.budget(a), Exp.budget(b))))), c, m, pc, acc, mgs, mxs, mqs, most))(
                wx => wy =>
                  wab(PutRes(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, d, t, r, Cd.Exp.put(Nt.Exp.if{op, x, y, a, b}, d, t, r), Nat.add(Exp.budget(x), Nat.add(Exp.budget(y), Nat.add(6n, Nat.max(Exp.budget(a), Exp.budget(b))))), c, m, pc, acc, mgs, mxs, mqs, most))(
                    wa => wb =>
                      exp.put.if.of(op, x, y, a, b, d, t, r, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, w, c, m, pc, kc, acc, mgs, mxs, mqs, most,
                        hgs, hvs_d, hvs_t, ht_top, hd, htop0, hsp, hbool, htok, hokx, hoky, test_val, hi, hb0, at,
                        +xw => evx => htop_px => hbpx =>
                          exp.put(x, t, t, Cd.Exp.need(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t), Cd.Steps.put(Cd.Test.steps(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t))), Cd.Out.count(Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r)))), Cd.Out.count(Cd.Exp.put(b, d, t, r)), Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r))))), n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, xw, c, m, pc, kc, acc, mgs, mxs, mqs, most,
                            hgs, hvs_t, hvs_t, ht_top, htop_px, hsp, hbool, hokx, wx, evx, hi, hbpx, at),
                        +yw => +k1 => +m1 => +pc1 => +kc1 => evy => +hvs_u => hutop => htop_py => hi1 => hbpy => at1 =>
                          exp.put(y, Cd.Exp.next(x, True{}, t), Cd.Exp.next(x, True{}, t), Cd.Steps.put(Cd.Test.steps(op, Cd.Exp.ref(x, True{}, t), Cd.Exp.ref(y, Cd.Exp.ok2(x, True{}, t), Cd.Exp.next(x, True{}, t))), Cd.Out.count(Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r)))), Cd.Out.count(Cd.Exp.put(b, d, t, r)), Cd.Exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r)))), n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, yw, Md.Steps(k1, c, most), m1, pc1, kc1, acc, mgs, mxs, mqs, most,
                            hgs, hvs_u, hvs_u, hutop, htop_py, hsp, hbool, hoky, wy, evy, hi1, hbpy, at1),
                        +ca => +ma => +pca => +kca => eva => htop_h => hia => hbha => ata =>
                          exp.put(a, d, t, Cd.Go(Cd.Out.count(r), Cd.Exp.put(b, d, t, r)), n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, w, ca, ma, pca, kca, acc, mgs, mxs, mqs, most,
                            hgs, hvs_d, hvs_t, ht_top, htop_h, hsp, hbool, hoka, wa, eva, hia, hbha, ata),
                        +cb => +mb => +pcb => +kcb => evb => htop_m => hib => hbmb => atb =>
                          exp.put(b, d, t, r, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, w, cb, mb, pcb, kcb, acc, mgs, mxs, mqs, most,
                            hgs, hvs_d, hvs_t, ht_top, htop_m, hsp, hbool, hokb, wb, evb, hib, hbmb, atb),
                        exp.if.some(op, Nt.Exp.run(x, vs, ws, gs, pg), Nt.Exp.run(y, vs, ws, gs, pg), Nt.Exp.run(a, vs, ws, gs, pg), Nt.Exp.run(b, vs, ws, gs, pg), w, ev0))))))

# LAW (Goal #5b): Executing Exp.need(e, ok, t, r) leaves e in Exp.ref(e, ok, t) in <= Exp.budget(e)
# model steps, preserving Inv, buffer 3, buffer 1, registers, and all locals < t, and landing at r.
def exp.need(+e: Nt.Exp, +ok: Bool, +t: Nat, +r: Cd.Out,
  +n: Re.Nums, +top: Nat, +two: U32,
  +ws: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pg: Nat, +cap: Nat, +oks: List<&2, Bool>,
  +vs: List<&2, Nt.Wd>, +cs: List<&2, Fr.Saved>, +bank: Bool,
  +w: Nt.Wd, +c: Md.Cfg, +m: Mm.Buffers, +pc: U32, +kc: U32, +acc: U32,
  +mgs: List<&2, Maybe<&2, Nat>>, +mxs: Md.Bytes(), +mqs: Md.Bytes(), +most: U32,
  +hgs: Li.Le(List.length(&2, Nt.Wd, gs), 8n),
  +hvs_t: Li.Le(List.length(&2, Nt.Wd, vs), t),
  +ht_top: Li.Le(t, top),
  +htop_o: Li.Le(Out.top(Cd.Exp.need(e, ok, t, r)), top),
  +hsp: Li.Le(1n+List.length(&2, Fr.Saved, cs), 16n),
  +hbool: Ln.Bools(Nums.ls(n)),
  +hok: ExpOk(e, n),
  wits: ExpWits(e, n),
  +ev: {Nt.Exp.run(e, vs, ws, gs, pg) == Some{w} : Maybe<&2, Nt.Wd>},
  +hi: Sp.Inv(n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, m),
  hb: Bl.Block(Out.xs(Cd.Exp.need(e, ok, t, r)), n, m, pc, kc),
  +at: Aw.At(c, m, pc, U32.from_nat(Fr.Fp(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(Fr.Alt(List.length(&2, Fr.Saved, cs), top, bank)), U32.from_nat(List.length(&2, Fr.Saved, cs)), two, acc, mgs, mxs, mqs)) ->
  NeedRes(e, ok, t, r, n, top, two, Nt.State{ws, gs, pg, cap, oks}, vs, cs, bank, w, Exp.budget(e), c, m, pc, acc, mgs, mxs, mqs, most):
  need.of_put(e, ok, t, r, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, w, Exp.budget(e), c, m, pc, kc, acc, mgs, mxs, mqs, most,
    hgs, hvs_t, ht_top, htop_o, hok, ev, hi, hb, at,
    _ => htop_p => hbp =>
      exp.put(e, t, t, r, n, top, two, ws, gs, pg, cap, oks, vs, cs, bank, w, c, m, pc, kc, acc, mgs, mxs, mqs, most,
        hgs, hvs_t, hvs_t, ht_top, htop_p, hsp, hbool, hok, wits, ev, hi, hbp, at))
