import Base
import ./grow.bend as Gw
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Shared/f32.bend as F32
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/host/quiet.bend as Qu
import ../../Machine/proofs/host/rule.bend as Rl
import ../../../../Book/impl.bend as Bk
import ../../../shared/word.bend as Wo
import ./ops_base.bend as Ob
import ../impl.bend as Lk
import ../../../../Shared/proofs/u32.bend as U
import ./ops_tag.bend as Ot
import ../../Machine/proofs/operand.bend as O
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/impl.bend as Sh
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../Machine/proofs/tests.bend as Ts
import ../../Machine/proofs/turn_memory.bend as Mt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../Machine/proofs/operand_memory.bend as Om
import ../../Machine/proofs/answers.bend as An
import ../../Machine/proofs/pages.bend as Pa
import ../../Machine/proofs/arrays.bend as Aa
import ../../Model/shared/memory.bend as Mm
import ../../Build/group.bend as Bg
import ../../Code/impl.bend as Cd
import ./rel.bend as Re
import ../../Machine/proofs/may_memory.bend as Mz
import ./exp.bend as Ex
import ./jump_marks.bend as Jm
import ./ins_step.bend as Is

# Operations that make no cell and touch no word of the memory
# =============================================================
#
# The code of an expression, a test and a jump has only such ones, but for the one that loads and the one that takes a byte.

def Plain(o: Ma.Op) -> Data:
  Rl.Calm(Ma.Op.number(o))

# the same for a jump to a function
def Plain.any(o: Ma.Op) -> Data:
  Rl.Calm.any(Ma.Op.number(o))

def Calc.ok(c: Cd.Calc) -> Data:
  match c:
    case Cd.Calc{o, _, _}:
      Plain(o)
    case Cd.Calc.two{o, _, _, p, _}:
      K.P2(Plain(o), Plain(p))

def flo(f: F32.Flo) -> Plain(Ma.Op.flo{f}):
  match f:
    case F32.Flo.add{}:
      ({==}, {==})
    case F32.Flo.sub{}:
      ({==}, {==})
    case F32.Flo.mul{}:
      ({==}, {==})
    case F32.Flo.div{}:
      ({==}, {==})
    case F32.Flo.sqrt{}:
      ({==}, {==})
    case F32.Flo.floor{}:
      ({==}, {==})
    case F32.Flo.ceil{}:
      ({==}, {==})
    case F32.Flo.trunc{}:
      ({==}, {==})
    case F32.Flo.convert{}:
      ({==}, {==})

def count(c: Nt.Count) -> Plain(Cd.Counts.op(c)):
  match c:
    case Nt.Count.ones{}:
      ({==}, {==})
    case Nt.Count.zeros{}:
      ({==}, {==})
    case Nt.Count.log{}:
      ({==}, {==})

def prim(p: Nt.Prim, +x: Cd.Ref, +y: Cd.Ref) -> Calc.ok(Cd.Prim.calc(p, x, y)):
  match p:
    case Nt.Prim.nat_add{}:
      ({==}, {==})
    case Nt.Prim.nat_sub{}:
      ({==}, {==})
    case Nt.Prim.nat_mul{}:
      ({==}, {==})
    case Nt.Prim.nat_double{}:
      ({==}, {==})
    case Nt.Prim.nat_pred{}:
      ({==}, {==})
    case Nt.Prim.nat_div{}:
      ({==}, {==})
    case Nt.Prim.nat_mod{}:
      ({==}, {==})
    case Nt.Prim.u32_add{}:
      ({==}, {==})
    case Nt.Prim.u32_sub{}:
      ({==}, {==})
    case Nt.Prim.u32_mul{}:
      ({==}, {==})
    case Nt.Prim.u32_div{}:
      ({==}, {==})
    case Nt.Prim.u32_mod{}:
      ({==}, {==})
    case Nt.Prim.u32_and{}:
      ({==}, {==})
    case Nt.Prim.u32_or{}:
      ({==}, {==})
    case Nt.Prim.u32_xor{}:
      ({==}, {==})
    case Nt.Prim.u32_not{}:
      ({==}, {==})
    case Nt.Prim.u32_inc{}:
      ({==}, {==})
    case Nt.Prim.u32_shl{}:
      ({==}, {==})
    case Nt.Prim.u32_shr{}:
      ({==}, {==})
    case Nt.Prim.u32_shln{}:
      ({==}, {==})
    case Nt.Prim.u32_shrn{}:
      ({==}, {==})
    case Nt.Prim.u32_to_nat{}:
      ({==}, {==})
    case Nt.Prim.u32_count{+c}:
      count(c)
    case Nt.Prim.u32_from_nat{}:
      ({==}, {==})
    case Nt.Prim.u32_fit{+n}:
      (({==}, {==}), ({==}, {==}))
    case Nt.Prim.word_u32{+n}:
      ({==}, {==})
    case Nt.Prim.word_nat{+n}:
      ({==}, {==})
    case Nt.Prim.u32_word{}:
      ({==}, {==})
    case Nt.Prim.word_tail{+n}:
      ({==}, {==})
    case Nt.Prim.f32{+o}:
      flo(o)

def op(p: Nt.Op, +x: Cd.Ref, +y: Cd.Ref) -> Calc.ok(Cd.Op.calc(p, x, y)):
  match p:
    case Nt.Op.q1{}:
      ({==}, {==})
    case Nt.Op.succ{}:
      ({==}, {==})
    case Nt.Op.cons{}:
      ({==}, {==})
    case Nt.Op.snoc{}:
      ({==}, {==})
    case Nt.Op.to_u32{}:
      ({==}, {==})
    case Nt.Op.label{}:
      ({==}, {==})
    case Nt.Op.build{}:
      ({==}, {==})
    case Nt.Op.odd{}:
      ({==}, {==})
    case Nt.Op.data{}:
      ({==}, {==})
    case Nt.Op.prim{+p}:
      prim(p, x, y)
    case Nt.Op.move{}:
      ({==}, {==})
    case Nt.Op.adr{}:
      ({==}, {==})
    case Nt.Op.fwd{}:
      ({==}, {==})
    case Nt.Op.size{}:
      ({==}, {==})
    case Nt.Op.plus{}:
      ({==}, {==})
    case Nt.Op.minus{}:
      ({==}, {==})
    case Nt.Op.at{}:
      ({==}, {==})
    case Nt.Op.span{}:
      ({==}, {==})
    case Nt.Op.add{}:
      ({==}, {==})
    case Nt.Op.sub{}:
      ({==}, {==})
    case Nt.Op.half{}:
      ({==}, {==})
    case Nt.Op.words{}:
      ({==}, {==})
    case Nt.Op.slot{}:
      ({==}, {==})
    case Nt.Op.left{}:
      ({==}, {==})
    case Nt.Op.right{}:
      ({==}, {==})
    case Nt.Op.from{}:
      ({==}, {==})
    case Nt.Op.count{}:
      ({==}, {==})
    case Nt.Op.arr{}:
      ({==}, {==})
    case Nt.Op.num{}:
      ({==}, {==})
    case Nt.Op.mul{}:
      ({==}, {==})
    case Nt.Op.u32_of_num{}:
      ({==}, {==})
    case Nt.Op.share{}:
      ({==}, {==})
    case Nt.Op.keep{}:
      ({==}, {==})
    case Nt.Op.own{}:
      ({==}, {==})
    case Nt.Op.fresh{}:
      ({==}, {==})

def field(s: Nt.Special, i: Nat, +x: Cd.Ref) -> Calc.ok(Cd.Special.field(s, i, x)):
  match s i:
    case Nt.Special.zero{} _:
      ({==}, {==})
    case Nt.Special.succ{} _:
      ({==}, {==})
    case Nt.Special.wnil{} _:
      ({==}, {==})
    case Nt.Special.wcon{} 0n:
      ({==}, {==})
    case Nt.Special.wcon{} 1n+j:
      ({==}, {==})
    case Nt.Special.u32{} _:
      ({==}, {==})
    case Nt.Special.none{} _:
      ({==}, {==})

def test(t: Ex.TestOp) -> Plain(Ex.TestOp.op(t)):
  match t:
    case Ex.TestOp{Ex.BaseTest.eq{}, False{}}:
      ({==}, {==})
    case Ex.TestOp{Ex.BaseTest.eq{}, True{}}:
      ({==}, {==})
    case Ex.TestOp{Ex.BaseTest.lt{}, False{}}:
      ({==}, {==})
    case Ex.TestOp{Ex.BaseTest.lt{}, True{}}:
      ({==}, {==})
    case Ex.TestOp{Ex.BaseTest.kind{}, False{}}:
      ({==}, {==})
    case Ex.TestOp{Ex.BaseTest.kind{}, True{}}:
      ({==}, {==})
    case Ex.TestOp{Ex.BaseTest.high{}, False{}}:
      ({==}, {==})
    case Ex.TestOp{Ex.BaseTest.high{}, True{}}:
      ({==}, {==})
    case Ex.TestOp{Ex.BaseTest.low{}, False{}}:
      ({==}, {==})
    case Ex.TestOp{Ex.BaseTest.low{}, True{}}:
      ({==}, {==})
    case Ex.TestOp{Ex.BaseTest.near{}, False{}}:
      ({==}, {==})
    case Ex.TestOp{Ex.BaseTest.near{}, True{}}:
      ({==}, {==})

def below(neg: Bool) -> Rl.Calm(Ts.Test(1, neg)):
  match neg:
    case True{}:
      ({==}, {==})
    case False{}:
      ({==}, {==})

def dest.one(d: Is.ArgDest) -> Rl.Calm(Is.ArgDest.code1(d)):
  match d:
    case Is.ArgDest.alt{_}:
      ({==}, {==})
    case Is.ArgDest.next{}:
      ({==}, {==})

def dest.two(d: Is.ArgDest) -> Rl.Calm(Is.ArgDest.code2(d)):
  match d:
    case Is.ArgDest.alt{_}:
      ({==}, {==})
    case Is.ArgDest.next{}:
      ({==}, {==})

def jump.mark(z: Bool) -> Plain.any(Bg.Op.mark(Ma.Op.jump{}, z)):
  match z:
    case True{}:
      ({==}, {==})
    case False{}:
      ({==}, {==})

def jump.same(+p: Ma.Op, h: Jm.Same(Ma.Op.jump{}, p)) -> Plain.any(p):
  (+z, e) = h
  %Equal.sym(Ma.Op, p, Bg.Op.mark(Ma.Op.jump{}, z), e) : Plain.any(_)
  jump.mark(z)

def jump(+n: Re.Nums, +f: Cd.Word32) -> Plain.any(Re.Op.here(n, Ma.Op.jump{}, f)):
  jump.same(Re.Op.here(n, Ma.Op.jump{}, f), Jm.either(f, n, Ma.Op.jump{}, {==}))

def jump_one.mark(z: Bool) -> Plain.any(Bg.Op.mark(Ma.Op.jump_one{}, z)):
  match z:
    case True{}:
      ({==}, {==})
    case False{}:
      ({==}, {==})

def jump_one.same(+p: Ma.Op, h: Jm.Same(Ma.Op.jump_one{}, p)) -> Plain.any(p):
  (+z, e) = h
  %Equal.sym(Ma.Op, p, Bg.Op.mark(Ma.Op.jump_one{}, z), e) : Plain.any(_)
  jump_one.mark(z)

def jump_one(+n: Re.Nums, +f: Cd.Word32) -> Plain.any(Re.Op.here(n, Ma.Op.jump_one{}, f)):
  jump_one.same(Re.Op.here(n, Ma.Op.jump_one{}, f), Jm.either(f, n, Ma.Op.jump_one{}, {==}))

def jump_two.mark(z: Bool) -> Plain.any(Bg.Op.mark(Ma.Op.jump_two{}, z)):
  match z:
    case True{}:
      ({==}, {==})
    case False{}:
      ({==}, {==})

def jump_two.same(+p: Ma.Op, h: Jm.Same(Ma.Op.jump_two{}, p)) -> Plain.any(p):
  (+z, e) = h
  %Equal.sym(Ma.Op, p, Bg.Op.mark(Ma.Op.jump_two{}, z), e) : Plain.any(_)
  jump_two.mark(z)

def jump_two(+n: Re.Nums, +f: Cd.Word32) -> Plain.any(Re.Op.here(n, Ma.Op.jump_two{}, f)):
  jump_two.same(Re.Op.here(n, Ma.Op.jump_two{}, f), Jm.either(f, n, Ma.Op.jump_two{}, {==}))

# An operand, at words of the memory that the rule allows
def Arg(-two: U32, o: O.Mode, +zo: Ck.Rule, -a: U32, +e: U32, -pc: U32, -fp: U32, -m: Mm.Buffers, -l: U32, -h: U32) -> Data:
  K.P2(O.Arg(o, two, a, e, pc, fp, m, l, h), Om.Arg.fine(o, zo, e))

def Arg.answer(+two: U32, o: O.Mode, +zo: Ck.Rule, -a: U32, +e: U32, -pc: U32, -fp: U32, -m: Mm.Buffers, -l: U32, -h: U32) -> Data:
  K.P2(An.operand_Arg(two, o, a, e, pc, fp, m, l, h), Om.Arg.fine(o, zo, e))

def Arg.pages(+two: U32, o: O.Mode, +zo: Ck.Rule, -a: U32, +e: U32, -pc: U32, -fp: U32, -m: Mm.Buffers, -l: U32, -h: U32) -> Data:
  K.P2(Pa.operand_Arg(two, o, a, e, pc, fp, m, l, h), Om.Arg.fine(o, zo, e))

def Arg.arrays(+two: U32, o: O.Mode, +zo: Ck.Rule, -a: U32, +e: U32, -pc: U32, -fp: U32, -m: Mm.Buffers, -l: U32, -h: U32) -> Data:
  K.P2(Aa.operand_Arg(two, o, a, e, pc, fp, m, l, h), Om.Arg.fine(o, zo, e))

# what the operation of a turn does, wherever the turn is
def Does(+zo: Ck.Rule, +n: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32) -> Type:
  Sigma<&2, &1, Rl.Is(n), _ => @+two: U32 -> @+pc: U32 -> @+fp: U32 -> @+alt: U32 -> @+sp: U32 -> @+acc: U32 -> @+e: U32 -> @+d: U32 -> @+m: Mm.Buffers -> Rl.Mem(zo, n, two, pc, fp, alt, sp, acc, e, d, x1, x2, y1, y2, m)>

# the operation op, on what the operands x and y give
def Seen(+ru: Rl.Rule, +op: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32) -> Type:
  @+x1: U32 -> @+x2: U32 -> @+y1: U32 -> @+y2: U32 -> Ex.IsVal(x, xl, xh, x1, x2) -> Ex.IsVal(y, yl, yh, y1, y2) -> Does(Rl.Rule.zo(ru), Ma.Op.number(op), x1, x2, y1, y2)

def seen(+ru: Rl.Rule, +op: Ma.Op, +x: Cd.Ref, +y: Cd.Ref, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +o: Plain(op)) -> Seen(ru, op, x, y, xl, xh, yl, yh):
  +x1 => +x2 => +y1 => +y2 => _ => _ =>
    (K.p2.fst(Rl.Is(Ma.Op.number(op)), Mz.Yes(Mz.Chain(Ma.Ops.cases(Ma.Ops.all()), U32.and(Ma.Op.number(op), 127), 0)), o),
     +two => +pc => +fp => +alt => +sp => +acc => +e => +d => +m => Rl.still(Rl.Rule.zo(ru), Ma.Op.number(op), two, pc, fp, alt, sp, acc, e, d, x1, x2, y1, y2, m, K.p2.snd(Rl.Is(Ma.Op.number(op)), Mz.Yes(Mz.Chain(Ma.Ops.cases(Ma.Ops.all()), U32.and(Ma.Op.number(op), 127), 0)), o)))

def fine(+ru: Rl.Rule, +n: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e: U32, +d: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, +i: Mt.Ins(two, Rl.Rule.zo(ru), m, pc, fp, n, e, d, x1, x2, y1, y2), q: Does(Rl.Rule.zo(ru), n, x1, x2, y1, y2)) -> Rl.Fine(ru, two, pc, fp, alt, sp, acc, m):
  (+o, h) = q
  Rl.fine.ins(ru, n, two, pc, fp, alt, sp, acc, e, d, x1, x2, y1, y2, m, i, Rl.free(Rl.Rule.zo(ru), two, m, pc, fp, n, e, d, x1, x2, y1, y2, Mt.ins.got(two, Rl.Rule.zo(ru), m, pc, fp, n, e, d, x1, x2, y1, y2, i), o), Rl.cell.not(n, o), Rl.hops.can(ru, two, pc, fp, alt, sp, acc, m, n, e, d, x1, x2, y1, y2, Mt.ins.got(two, Rl.Rule.zo(ru), m, pc, fp, n, e, d, x1, x2, y1, y2, i), Rl.hop.is(ru, n, sp, o)), h(two)(pc)(fp)(alt)(sp)(acc)(e)(d)(m))

# the test Ma.Op.lt and the one that is not
def less(+ru: Rl.Rule, +neg: Bool, +b: Bool, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e: U32, +d: U32, +i: Mt.Ins(two, Rl.Rule.zo(ru), m, pc, fp, Ts.Test(1, neg), e, d, x1, x2, y1, y2),
  h: Ts.Says(1, neg, two, pc, fp, alt, sp, acc, e, d, x1, x2, y1, y2, m, b), +t: Ts.Is(1)) -> Rl.Turns(ru, two, pc, fp, alt, sp, acc, m, False{}, Ts.Next(neg, b, pc, d), fp, alt, sp, acc, m):
  (Rl.fine.calm(ru, Ts.Test(1, neg), two, pc, fp, alt, sp, acc, e, d, x1, x2, y1, y2, m, i, below(neg)), Ts.turn(1, neg, b, x1, x2, y1, y2, m, two, pc, fp, alt, sp, acc, e, d, Rl.ins.plain(two, Rl.Rule.zo(ru), m, pc, fp, Ts.Test(1, neg), e, d, x1, x2, y1, y2, i), h, t))

# the same for a turn that reads how many pages there are
def less.pages(+ru: Rl.Rule, +neg: Bool, +b: Bool, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e: U32, +d: U32, +i: Mt.Ins.pages(two, Rl.Rule.zo(ru), m, pc, fp, Ts.Test(1, neg), e, d, x1, x2, y1, y2),
  h: Ts.Says(1, neg, two, pc, fp, alt, sp, acc, e, d, x1, x2, y1, y2, m, b), +t: Ts.Is(1)) -> Rl.Turns.pages(ru, two, pc, fp, alt, sp, acc, m, False{}, Ts.Next(neg, b, pc, d), fp, alt, sp, acc, m):
  (Rl.fine.pages(ru, Ts.Test(1, neg), two, pc, fp, alt, sp, acc, e, d, x1, x2, y1, y2, m, i, below(neg)), Pa.tests_turn(1, neg, b, x1, x2, y1, y2, m, two, pc, fp, alt, sp, acc, e, d, Rl.pages.plain(two, Rl.Rule.zo(ru), m, pc, fp, Ts.Test(1, neg), e, d, x1, x2, y1, y2, i), h, t))

def less.arrays(+ru: Rl.Rule, +neg: Bool, +b: Bool, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e: U32, +d: U32, +i: Mt.Ins.arrays(two, Rl.Rule.zo(ru), m, pc, fp, Ts.Test(1, neg), e, d, x1, x2, y1, y2),
  h: Ts.Says(1, neg, two, pc, fp, alt, sp, acc, e, d, x1, x2, y1, y2, m, b), +t: Ts.Is(1)) -> Rl.Turns.arrays(ru, two, pc, fp, alt, sp, acc, m, False{}, Ts.Next(neg, b, pc, d), fp, alt, sp, acc, m):
  (Rl.fine.arrays(ru, Ts.Test(1, neg), two, pc, fp, alt, sp, acc, e, d, x1, x2, y1, y2, m, i, below(neg)), Aa.tests_turn(1, neg, b, x1, x2, y1, y2, m, two, pc, fp, alt, sp, acc, e, d, Rl.arrays.plain(two, Rl.Rule.zo(ru), m, pc, fp, Ts.Test(1, neg), e, d, x1, x2, y1, y2, i), h, t))

# A cell that the rule allows
# ---------------------------

# a frame is made only where the rule says so
def Cell.ok(ru: Rl.Rule, t: Nt.Cell, +h: Nat) -> Bool:
  match t:
    case Nt.Cell.frame{}:
      Rl.Rule.has(ru, Cd.Low8(h))
    case _:
      True{}

# the high half rh is not one of a pointer to a frame
def No.frame(+rh: U32) -> Data:
  {Rl.Kind.is(Me.Bin.eval(Sh.Bin.shr{}, rh, 7)) == False{} : Bool}

def label.if(b: Bool, +x: U32, +k: {U32.is_lt(63, x) == True{} : Bool}, +e: {U32.is_eq(x, Wo.Kind.frame()) == b : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      K.ft({True{} == False{} : Bool}, Equal.sym(Bool, False{}, True{}, (%U.u32.eq(x, Wo.Kind.frame(), e) : {U32.is_lt(63, _) == True{} : Bool}; k)))
    case False{}:
      {==}

def label.no(+x: U32, +k: {U32.is_lt(63, x) == True{} : Bool}) -> {U32.is_eq(x, Wo.Kind.frame()) == False{} : Bool}:
  label.if(U32.is_eq(x, Wo.Kind.frame()), x, k, {==})

def quan(q: Bk.Quan, d: Bool) -> No.frame(Wo.High(Wo.Kind.pair(q), Cd.Ptr.flags(d, True{}, 2n))):
  match q d:
    case Bk.Quan.Q0{} True{}:
      {==}
    case Bk.Quan.Q0{} False{}:
      {==}
    case Bk.Quan.Q1{} True{}:
      {==}
    case Bk.Quan.Q1{} False{}:
      {==}
    case Bk.Quan.Q2{} True{}:
      {==}
    case Bk.Quan.Q2{} False{}:
      {==}

def is.high(d: Bool, +k: U32, +m: Nat, +x: {O.Right(Wo.High(k, Cd.Ptr.flags(d, True{}, m)), 7n) == k : U32}, +e: {U32.is_eq(k, Wo.Kind.frame()) == False{} : Bool}) -> No.frame(Wo.High(k, Cd.Ptr.flags(d, True{}, m))):
  %Equal.sym(U32, O.Right(Wo.High(k, Cd.Ptr.flags(d, True{}, m)), 7n), k, x) : {Rl.Kind.is(Some{_}) == False{} : Bool}
  e

def ctor.at(n: Re.Nums, +k: List<&2, Word(8n)>, +m: Nat, +d: Bool, +x: U32, at: Re.Label.at(n, k, x), +hm: {Nat.is_lt(m, Nu.n16()) == True{} : Bool}) -> No.frame(Re.Number(n, Cd.Word32.high{k, Cd.Ptr.flags(d, True{}, m)})):
  match n at:
    case Re.Nums{+ps, +ls, +ms} Tuple{+e, Tuple{+lo, +hi}}:
      %Equal.sym(U32, Lk.Label.of(k, ls), x, e) : No.frame(Wo.High(_, Cd.Ptr.flags(d, True{}, m)))
      is.high(d, x, m, Ob.high.shr7(x, Cd.Ptr.flags(d, True{}, m), Ot.label.fits25(ps, ls, ms, k, x, (e, (lo, hi))), Ot.ptr.flags.fits7(d, True{}, m, hm)), label.no(x, lo))

def ctor(+n: Re.Nums, +k: List<&2, Word(8n)>, +m: Nat, +d: Bool, lb: Re.Label(n, k), +hm: {Nat.is_lt(m, Nu.n16()) == True{} : Bool}) -> No.frame(Re.Number(n, Cd.Word32.high{k, Cd.Ptr.flags(d, True{}, m)})):
  (+x, at) = lb
  ctor.at(n, k, m, d, x, at, hm)

def con(d: Bool) -> No.frame(Wo.High(Wo.Kind.con(), Cd.Ptr.flags(d, True{}, 2n))):
  match d:
    case True{}:
      {==}
    case False{}:
      {==}

def fun(d: Bool) -> No.frame(Wo.High(Wo.Kind.fun(), Cd.Ptr.flags(d, True{}, 0n))):
  match d:
    case True{}:
      {==}
    case False{}:
      {==}

def exp(d: Bool) -> No.frame(Wo.High(Wo.Kind.exp(), Cd.Ptr.flags(d, True{}, 0n))):
  match d:
    case True{}:
      {==}
    case False{}:
      {==}

def good.no(+ru: Rl.Rule, +rl: U32, +rh: U32, +e: No.frame(rh)) -> {Rl.Good(ru, rl, rh) == True{} : Bool}:
  %Equal.sym(Bool, Rl.Kind.is(Me.Bin.eval(Sh.Bin.shr{}, rh, 7)), False{}, e) : {Bool.or(Bool.not(_), Rl.Rule.has(ru, rl)) == True{} : Bool}
  {==}

def good.word(n: Re.Nums, +ru: Rl.Rule, +h: Nat, +x: U32, +e: No.frame(x)) -> {Rl.Good(ru, Cd.Low8(h), Re.Number(n, Cd.Word32.k{x})) == True{} : Bool}:
  match n:
    case Re.Nums{_, _, _}:
      good.no(ru, Cd.Low8(h), x, e)

# the pointer to the new cell
def high.no(t: Nt.Cell, +n: Re.Nums, +d: Bool, +h: Nat, +ru: Rl.Rule, hd: Re.Held(n, t), hq: {Cell.ok(ru, t, h) == True{} : Bool}) -> {Rl.Good(ru, Cd.Low8(h), Re.Number(n, Cd.Ptr.high(t, d, True{}))) == True{} : Bool}:
  match t hd hq:
    case Nt.Cell.ctor{+k, +m} Tuple{+lb, Tuple{_, +hm}} _:
      good.no(ru, Cd.Low8(h), Re.Number(n, Cd.Word32.high{k, Cd.Ptr.flags(d, True{}, m)}), ctor(n, k, m, d, lb, hm))
    case Nt.Cell.pair{+q} _ _:
      good.word(n, ru, h, Wo.High(Wo.Kind.pair(q), Cd.Ptr.flags(d, True{}, 2n)), quan(q, d))
    case Nt.Cell.con{} _ _:
      good.word(n, ru, h, Wo.High(Wo.Kind.con(), Cd.Ptr.flags(d, True{}, 2n)), con(d))
    case Nt.Cell.fun{} _ _:
      good.word(n, ru, h, Wo.High(Wo.Kind.fun(), Cd.Ptr.flags(d, True{}, 0n)), fun(d))
    case Nt.Cell.exp{} _ _:
      good.word(n, ru, h, Wo.High(Wo.Kind.exp(), Cd.Ptr.flags(d, True{}, 0n)), exp(d))
    case Nt.Cell.frame{} _ g:
      Rl.made.has(Bool.not(Rl.Kind.is(Me.Bin.eval(Sh.Bin.shr{}, Re.Number(n, Cd.Ptr.high(Nt.Cell.frame{}, d, True{})), 7))), Rl.Rule.has(ru, Cd.Low8(h)), g)

# rl and rh are the pointer to the cell
def good(+n: Re.Nums, +t: Nt.Cell, +d: Bool, +h: Nat, +ru: Rl.Rule, +rl: U32, +rh: U32, +hd: Re.Held(n, t), +hq: {Cell.ok(ru, t, h) == True{} : Bool}, +el: {rl == Cd.Low8(h) : U32}, +eh: {rh == Re.Number(n, Cd.Ptr.high(t, d, True{})) : U32}) -> {Rl.Good(ru, rl, rh) == True{} : Bool}:
  %Equal.sym(U32, rl, Cd.Low8(h), el) : {Rl.Good(ru, _, rh) == True{} : Bool}
  %Equal.sym(U32, rh, Re.Number(n, Cd.Ptr.high(t, d, True{})), eh) : {Rl.Good(ru, Cd.Low8(h), _) == True{} : Bool}
  high.no(t, n, d, h, ru, hd, hq)

def held(+n: Re.Nums, +t: Nt.Cell, +d: Bool, +h: Nat, +lo: U32, +hi: U32, r: Re.Whole(n, Nt.Wd.ptr{t, d, h, True{}}, lo, hi)) -> Re.Held(n, t):
  ((_, s), _) = r
  s

# a question for pages names the memory or the flat arrays
def buf.asks(fl: Bool) -> {Bool.or(U32.is_eq(Gw.Gb.buf(fl), 1), U32.is_eq(Gw.Gb.buf(fl), 2)) == True{} : Bool}:
  match fl:
    case True{}:
      {==}
    case False{}:
      {==}
