import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Shared/f32.bend as F32
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/host/quiet.bend as Qu
import ../../Machine/proofs/tests.bend as Ts
import ../../Machine/proofs/step.bend as S
import ../../Model/shared/memory.bend as Mm
import ../../Build/group.bend as Bg
import ../../Code/impl.bend as Cd
import ./rel.bend as Re
import ./exp.bend as Ex
import ./jump_marks.bend as Jm
import ./ins_step.bend as Is

# Operations that make no cell
# ============================
#
# The code of an expression, a test and a jump has only such ones.

def Plain(o: Ma.Op) -> Data:
  Qu.Is(Ma.Op.number(o))

def Calc.ok(c: Cd.Calc) -> Data:
  match c:
    case Cd.Calc{o, _, _}:
      Plain(o)
    case Cd.Calc.two{o, _, _, p, _}:
      K.P2(Plain(o), Plain(p))

def flo(f: F32.Flo) -> Plain(Ma.Op.flo{f}):
  match f:
    case F32.Flo.add{}:
      {==}
    case F32.Flo.sub{}:
      {==}
    case F32.Flo.mul{}:
      {==}
    case F32.Flo.div{}:
      {==}
    case F32.Flo.sqrt{}:
      {==}
    case F32.Flo.floor{}:
      {==}
    case F32.Flo.ceil{}:
      {==}
    case F32.Flo.trunc{}:
      {==}
    case F32.Flo.convert{}:
      {==}

def count(c: Nt.Count) -> Plain(Cd.Counts.op(c)):
  match c:
    case Nt.Count.ones{}:
      {==}
    case Nt.Count.zeros{}:
      {==}
    case Nt.Count.log{}:
      {==}

def prim(p: Nt.Prim, +x: Cd.Ref, +y: Cd.Ref) -> Calc.ok(Cd.Prim.calc(p, x, y)):
  match p:
    case Nt.Prim.nat_add{}:
      {==}
    case Nt.Prim.nat_sub{}:
      {==}
    case Nt.Prim.nat_mul{}:
      {==}
    case Nt.Prim.nat_double{}:
      {==}
    case Nt.Prim.nat_pred{}:
      {==}
    case Nt.Prim.nat_div{}:
      {==}
    case Nt.Prim.nat_mod{}:
      {==}
    case Nt.Prim.u32_add{}:
      {==}
    case Nt.Prim.u32_sub{}:
      {==}
    case Nt.Prim.u32_mul{}:
      {==}
    case Nt.Prim.u32_div{}:
      {==}
    case Nt.Prim.u32_mod{}:
      {==}
    case Nt.Prim.u32_and{}:
      {==}
    case Nt.Prim.u32_or{}:
      {==}
    case Nt.Prim.u32_xor{}:
      {==}
    case Nt.Prim.u32_not{}:
      {==}
    case Nt.Prim.u32_inc{}:
      {==}
    case Nt.Prim.u32_shl{}:
      {==}
    case Nt.Prim.u32_shr{}:
      {==}
    case Nt.Prim.u32_shln{}:
      {==}
    case Nt.Prim.u32_shrn{}:
      {==}
    case Nt.Prim.u32_to_nat{}:
      {==}
    case Nt.Prim.u32_count{+c}:
      count(c)
    case Nt.Prim.u32_from_nat{}:
      {==}
    case Nt.Prim.u32_fit{+n}:
      ({==}, {==})
    case Nt.Prim.word_u32{+n}:
      {==}
    case Nt.Prim.word_nat{+n}:
      {==}
    case Nt.Prim.u32_word{}:
      {==}
    case Nt.Prim.word_tail{+n}:
      {==}
    case Nt.Prim.f32{+o}:
      flo(o)

def op(p: Nt.Op, +x: Cd.Ref, +y: Cd.Ref) -> Calc.ok(Cd.Op.calc(p, x, y)):
  match p:
    case Nt.Op.q1{}:
      {==}
    case Nt.Op.succ{}:
      {==}
    case Nt.Op.cons{}:
      {==}
    case Nt.Op.snoc{}:
      {==}
    case Nt.Op.to_u32{}:
      {==}
    case Nt.Op.label{}:
      {==}
    case Nt.Op.build{}:
      {==}
    case Nt.Op.odd{}:
      {==}
    case Nt.Op.data{}:
      {==}
    case Nt.Op.prim{+p}:
      prim(p, x, y)
    case Nt.Op.move{}:
      {==}
    case Nt.Op.adr{}:
      {==}
    case Nt.Op.fwd{}:
      {==}
    case Nt.Op.size{}:
      {==}
    case Nt.Op.plus{}:
      {==}
    case Nt.Op.minus{}:
      {==}
    case Nt.Op.at{}:
      {==}
    case Nt.Op.span{}:
      {==}
    case Nt.Op.add{}:
      {==}
    case Nt.Op.sub{}:
      {==}
    case Nt.Op.half{}:
      {==}
    case Nt.Op.words{}:
      {==}
    case Nt.Op.slot{}:
      {==}
    case Nt.Op.left{}:
      {==}
    case Nt.Op.right{}:
      {==}
    case Nt.Op.from{}:
      {==}
    case Nt.Op.count{}:
      {==}
    case Nt.Op.arr{}:
      {==}
    case Nt.Op.num{}:
      {==}
    case Nt.Op.mul{}:
      {==}
    case Nt.Op.u32_of_num{}:
      {==}
    case Nt.Op.share{}:
      {==}
    case Nt.Op.keep{}:
      {==}
    case Nt.Op.own{}:
      {==}
    case Nt.Op.fresh{}:
      {==}

def field(s: Nt.Special, i: Nat, +x: Cd.Ref) -> Calc.ok(Cd.Special.field(s, i, x)):
  match s i:
    case Nt.Special.zero{} _:
      {==}
    case Nt.Special.succ{} _:
      {==}
    case Nt.Special.wnil{} _:
      {==}
    case Nt.Special.wcon{} 0n:
      {==}
    case Nt.Special.wcon{} 1n+j:
      {==}
    case Nt.Special.u32{} _:
      {==}
    case Nt.Special.none{} _:
      {==}

def test(t: Ex.TestOp) -> Plain(Ex.TestOp.op(t)):
  match t:
    case Ex.TestOp{Ex.BaseTest.eq{}, False{}}:
      {==}
    case Ex.TestOp{Ex.BaseTest.eq{}, True{}}:
      {==}
    case Ex.TestOp{Ex.BaseTest.lt{}, False{}}:
      {==}
    case Ex.TestOp{Ex.BaseTest.lt{}, True{}}:
      {==}
    case Ex.TestOp{Ex.BaseTest.kind{}, False{}}:
      {==}
    case Ex.TestOp{Ex.BaseTest.kind{}, True{}}:
      {==}
    case Ex.TestOp{Ex.BaseTest.high{}, False{}}:
      {==}
    case Ex.TestOp{Ex.BaseTest.high{}, True{}}:
      {==}
    case Ex.TestOp{Ex.BaseTest.low{}, False{}}:
      {==}
    case Ex.TestOp{Ex.BaseTest.low{}, True{}}:
      {==}
    case Ex.TestOp{Ex.BaseTest.near{}, False{}}:
      {==}
    case Ex.TestOp{Ex.BaseTest.near{}, True{}}:
      {==}

def below(neg: Bool) -> Qu.Is(Ts.Test(1, neg)):
  match neg:
    case True{}:
      {==}
    case False{}:
      {==}

def dest.one(d: Is.ArgDest) -> Qu.Is(Is.ArgDest.code1(d)):
  match d:
    case Is.ArgDest.alt{_}:
      {==}
    case Is.ArgDest.next{}:
      {==}

def dest.two(d: Is.ArgDest) -> Qu.Is(Is.ArgDest.code2(d)):
  match d:
    case Is.ArgDest.alt{_}:
      {==}
    case Is.ArgDest.next{}:
      {==}

def jump.mark(z: Bool) -> Plain(Bg.Op.mark(Ma.Op.jump{}, z)):
  match z:
    case True{}:
      {==}
    case False{}:
      {==}

def jump.same(+p: Ma.Op, h: Jm.Same(Ma.Op.jump{}, p)) -> Plain(p):
  (+z, e) = h
  %Equal.sym(Ma.Op, p, Bg.Op.mark(Ma.Op.jump{}, z), e) : Plain(_)
  jump.mark(z)

def jump(+n: Re.Nums, +f: Cd.Word32) -> Plain(Re.Op.here(n, Ma.Op.jump{}, f)):
  jump.same(Re.Op.here(n, Ma.Op.jump{}, f), Jm.either(f, n, Ma.Op.jump{}, {==}))

def jump_one.mark(z: Bool) -> Plain(Bg.Op.mark(Ma.Op.jump_one{}, z)):
  match z:
    case True{}:
      {==}
    case False{}:
      {==}

def jump_one.same(+p: Ma.Op, h: Jm.Same(Ma.Op.jump_one{}, p)) -> Plain(p):
  (+z, e) = h
  %Equal.sym(Ma.Op, p, Bg.Op.mark(Ma.Op.jump_one{}, z), e) : Plain(_)
  jump_one.mark(z)

def jump_one(+n: Re.Nums, +f: Cd.Word32) -> Plain(Re.Op.here(n, Ma.Op.jump_one{}, f)):
  jump_one.same(Re.Op.here(n, Ma.Op.jump_one{}, f), Jm.either(f, n, Ma.Op.jump_one{}, {==}))

def jump_two.mark(z: Bool) -> Plain(Bg.Op.mark(Ma.Op.jump_two{}, z)):
  match z:
    case True{}:
      {==}
    case False{}:
      {==}

def jump_two.same(+p: Ma.Op, h: Jm.Same(Ma.Op.jump_two{}, p)) -> Plain(p):
  (+z, e) = h
  %Equal.sym(Ma.Op, p, Bg.Op.mark(Ma.Op.jump_two{}, z), e) : Plain(_)
  jump_two.mark(z)

def jump_two(+n: Re.Nums, +f: Cd.Word32) -> Plain(Re.Op.here(n, Ma.Op.jump_two{}, f)):
  jump_two.same(Re.Op.here(n, Ma.Op.jump_two{}, f), Jm.either(f, n, Ma.Op.jump_two{}, {==}))

# the test Ma.Op.lt and the one that is not
def less(+neg: Bool, +b: Bool, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e: U32, +d: U32, +i: S.Ins(m, pc, fp, Ts.Test(1, neg), e, d, x1, x2, y1, y2),
  h: Ts.Says(1, neg, two, pc, fp, alt, sp, acc, e, d, x1, x2, y1, y2, m, b), +t: Ts.Is(1)) -> Qu.Turns(two, pc, fp, alt, sp, acc, m, False{}, Ts.Next(neg, b, pc, d), fp, alt, sp, acc, m):
  (Qu.other(m, pc, fp, Ts.Test(1, neg), e, d, x1, x2, y1, y2, i, below(neg)), Ts.turn(1, neg, b, x1, x2, y1, y2, m, two, pc, fp, alt, sp, acc, e, d, i, h, t))
