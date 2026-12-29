import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/word.bend as W
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/eight.bend as Ei
import ../../../../Shared/proofs/double.bend as Do
import ../../Model/shared/memory.bend as Mm
import ../../../../Program/impl.bend as Pg
import ../../../../Book/impl.bend as Bk
import ../../../../Eval/impl.bend as El
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Names/proof.bend as Nmp
import ../../../../Compiler/Native/impl.bend as Nt
import ../../shared/word.bend as Wo
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/step.bend as S
import ../../Machine/proofs/tests.bend as Mt
import ../../Machine/proofs/floats/group.bend as Gr
import ../../Machine/proofs/floats/numbers.bend as Nu
import ../../Code/impl.bend as Cd
import ../impl.bend as Lk
import ./rel.bend as Re

# Pure soundness of Code.Test.steps against Native.Test.run
# =========================================================
#
# 1. TestVal / StepHolds / StepsResult mirror Machine/proofs/tests.bend on Cd.Step lists.
# 2. test.turn bridges any Ma.Op test (base or Op.no of base) to Machine/proofs/tests.bend's turn.
# 3. test.sound proves StepsResult(n, rx, x1, x2, y1, y2, Cd.Test.steps(o, rx, ry)) == b
#    for every Nt.Test constructor.

# Machine test semantics and bridge to Machine/proofs/tests.bend
# --------------------------------------------------------------

# exact boolean value of a machine test op (matching Machine/proofs/tests.bend)
def TestVal(o: Ma.Op, +x1: U32, +x2: U32, +y1: U32, +y2: U32) -> Bool:
  match o:
    case Ma.Op.eq{}:
      U32.is_eq(x1, y1) && U32.is_eq(x2, y2)
    case Ma.Op.lt{}:
      U32.is_lt(x2, y2) || (U32.is_eq(x2, y2) && U32.is_lt(x1, y1))
    case Ma.Op.kind{}:
      U32.is_lt(U32.sub(O.Right(x2, 7n), y1), y2)
    case Ma.Op.high{}:
      U32.is_eq(U32.and(x2, y1), y2)
    case Ma.Op.low{}:
      U32.is_eq(U32.and(x1, y1), y2)
    case Ma.Op.near{}:
      U32.is_eq(U32.sub(U32.sub(x2, y2), Me.Bit(U32.is_lt(x1, y1))), 0) && U32.is_ne(U32.sub(x1, y1), 4294967295)
    case Ma.Op.no{p}:
      Bool.not(TestVal(p, x1, x2, y1, y2))
    case _:
      False{}

# o is one of the 6 primitive machine tests
def IsBase(o: Ma.Op) -> Bool:
  match o:
    case Ma.Op.eq{}:
      True{}
    case Ma.Op.lt{}:
      True{}
    case Ma.Op.kind{}:
      True{}
    case Ma.Op.high{}:
      True{}
    case Ma.Op.low{}:
      True{}
    case Ma.Op.near{}:
      True{}
    case _:
      False{}

# o is a primitive test or its negation
def IsTest(o: Ma.Op) -> Bool:
  match o:
    case Ma.Op.no{p}:
      IsBase(p)
    case p:
      IsBase(p)

# every step in ss uses valid test ops (Step.hit must be a base test since Steps.put wraps it in Op.no)
def StepsOk(ss: List<&2, Cd.Step>) -> Bool:
  match ss:
    case Nil{}:
      True{}
    case Con{Cd.Step.need{o, _, _}, rest}:
      IsTest(o) && StepsOk(rest)
    case Con{Cd.Step.hit{o, _, _}, rest}:
      IsBase(o) && StepsOk(rest)

# Equality on non-constant Cd.Ref operands, and pure ref evaluator for Cd.Step
def Ref.is_eq(a: Cd.Ref, b: Cd.Ref) -> Bool:
  match a b:
    case Cd.Ref.local{i} Cd.Ref.local{j}:
      Nat.is_eq(i, j)
    case Cd.Ref.cell{j1, i1} Cd.Ref.cell{j2, i2}:
      Nat.is_eq(j1, j2) && Nat.is_eq(i1, i2)
    case Cd.Ref.reg{i} Cd.Ref.reg{j}:
      U32.is_eq(i, j)
    case Cd.Ref.any{} Cd.Ref.any{}:
      True{}
    case _ _:
      False{}

# Evaluate a Cd.Ref in a step: constants use Re.Number(n, _); non-const matching rx gives (x1, x2), else (y1, y2)
def Ref.lo(+n: Re.Nums, +rx: Cd.Ref, +x1: U32, +y1: U32, r: Cd.Ref) -> U32:
  match r:
    case Cd.Ref.const{l, _}:
      Re.Number(n, l)
    case r0:
      Bool.pick(U32, Ref.is_eq(r0, rx), x1, y1)

def Ref.hi(+n: Re.Nums, +rx: Cd.Ref, +x2: U32, +y2: U32, r: Cd.Ref) -> U32:
  match r:
    case Cd.Ref.const{_, h}:
      Re.Number(n, h)
    case r0:
      Bool.pick(U32, Ref.is_eq(r0, rx), x2, y2)

def StepHolds(+n: Re.Nums, +rx: Cd.Ref, +x1: U32, +x2: U32, +y1: U32, +y2: U32, s: Cd.Step) -> Bool:
  match s:
    case Cd.Step.need{o, +x, +y}:
      TestVal(o, Ref.lo(n, rx, x1, y1, x), Ref.hi(n, rx, x2, y2, x), Ref.lo(n, rx, x1, y1, y), Ref.hi(n, rx, x2, y2, y))
    case Cd.Step.hit{o, +x, +y}:
      TestVal(o, Ref.lo(n, rx, x1, y1, x), Ref.hi(n, rx, x2, y2, x), Ref.lo(n, rx, x1, y1, y), Ref.hi(n, rx, x2, y2, y))

def StepsResult(+n: Re.Nums, +rx: Cd.Ref, +x1: U32, +x2: U32, +y1: U32, +y2: U32, ss: List<&2, Cd.Step>) -> Bool:
  match ss:
    case Nil{}:
      True{}
    case Con{Cd.Step.need{o, +x, +y}, rest}:
      TestVal(o, Ref.lo(n, rx, x1, y1, x), Ref.hi(n, rx, x2, y2, x), Ref.lo(n, rx, x1, y1, y), Ref.hi(n, rx, x2, y2, y)) &&
        StepsResult(n, rx, x1, x2, y1, y2, rest)
    case Con{Cd.Step.hit{o, +x, +y}, rest}:
      TestVal(o, Ref.lo(n, rx, x1, y1, x), Ref.hi(n, rx, x2, y2, x), Ref.lo(n, rx, x1, y1, y), Ref.hi(n, rx, x2, y2, y)) ||
        StepsResult(n, rx, x1, x2, y1, y2, rest)

# Witness that rx evaluates to (x1, x2) and ry evaluates to (y1, y2) under Ref.lo / Ref.hi
# (holds by reflexivity for e.g. rx = Ref.local{0n}, ry = Ref.local{1n})
def RefOk(+n: Re.Nums, +rx: Cd.Ref, +ry: Cd.Ref, +x1: U32, +x2: U32, +y1: U32, +y2: U32) -> Data:
  K.P2({Ref.lo(n, rx, x1, y1, rx) == x1 : U32},
    K.P2({Ref.hi(n, rx, x2, y2, rx) == x2 : U32},
      K.P2({Ref.lo(n, rx, x1, y1, ry) == y1 : U32},
           {Ref.hi(n, rx, x2, y2, ry) == y2 : U32})))

def Ref.is_non_const(r: Cd.Ref) -> Bool:
  match r:
    case Cd.Ref.const{_, _}:
      False{}
    case _:
      True{}

def ref.eq.refl(r: Cd.Ref, h: {Ref.is_non_const(r) == True{} : Bool}) -> {Ref.is_eq(r, r) == True{} : Bool}:
  match r h:
    case Cd.Ref.local{+i} _:
      K.eq.refl(i)
    case Cd.Ref.const{_, _} h0:
      K.ff({False{} == True{} : Bool}, h0)
    case Cd.Ref.cell{+j, +i} _:
      K.and.i(Nat.is_eq(j, j), Nat.is_eq(i, i), K.eq.refl(j), K.eq.refl(i))
    case Cd.Ref.reg{+i} _:
      Q.eq.same(i)
    case Cd.Ref.any{} _:
      {==}

def ref.eq.of(a: Cd.Ref, b: Cd.Ref, h: {Ref.is_eq(a, b) == True{} : Bool}) -> {a == b : Cd.Ref}:
  match a b h:
    case Cd.Ref.local{+i} Cd.Ref.local{+j} h0:
      Equal.cong(Nat, Cd.Ref, v => Cd.Ref.local{v}, i, j, K.eq.nat(i, j, h0))
    case Cd.Ref.cell{+j1, +i1} Cd.Ref.cell{+j2, +i2} +h0:
      +ej = K.eq.nat(j1, j2, K.and.l(Nat.is_eq(j1, j2), Nat.is_eq(i1, i2), h0))
      +ei = K.eq.nat(i1, i2, K.and.r(Nat.is_eq(j1, j2), Nat.is_eq(i1, i2), h0))
      %ej : {Cd.Ref.cell{j1, i1} == Cd.Ref.cell{_, i2} : Cd.Ref}
      %ei : {Cd.Ref.cell{j1, i1} == Cd.Ref.cell{j1, _} : Cd.Ref}
      {==}
    case Cd.Ref.reg{+i} Cd.Ref.reg{+j} h0:
      Equal.cong(U32, Cd.Ref, v => Cd.Ref.reg{v}, i, j, Q.eq.of(i, j, h0))
    case Cd.Ref.any{} Cd.Ref.any{} _:
      {==}
    case Cd.Ref.local{i} Cd.Ref.const{l, h1} h0:
      K.ff({Cd.Ref.local{i} == Cd.Ref.const{l, h1} : Cd.Ref}, h0)
    case Cd.Ref.local{i} Cd.Ref.cell{j, k} h0:
      K.ff({Cd.Ref.local{i} == Cd.Ref.cell{j, k} : Cd.Ref}, h0)
    case Cd.Ref.local{i} Cd.Ref.reg{j} h0:
      K.ff({Cd.Ref.local{i} == Cd.Ref.reg{j} : Cd.Ref}, h0)
    case Cd.Ref.local{i} Cd.Ref.any{} h0:
      K.ff({Cd.Ref.local{i} == Cd.Ref.any{} : Cd.Ref}, h0)
    case Cd.Ref.const{l, h1} b0 h0:
      K.ff({Cd.Ref.const{l, h1} == b0 : Cd.Ref}, h0)
    case Cd.Ref.cell{j, k} Cd.Ref.local{i} h0:
      K.ff({Cd.Ref.cell{j, k} == Cd.Ref.local{i} : Cd.Ref}, h0)
    case Cd.Ref.cell{j, k} Cd.Ref.const{l, h1} h0:
      K.ff({Cd.Ref.cell{j, k} == Cd.Ref.const{l, h1} : Cd.Ref}, h0)
    case Cd.Ref.cell{j, k} Cd.Ref.reg{i} h0:
      K.ff({Cd.Ref.cell{j, k} == Cd.Ref.reg{i} : Cd.Ref}, h0)
    case Cd.Ref.cell{j, k} Cd.Ref.any{} h0:
      K.ff({Cd.Ref.cell{j, k} == Cd.Ref.any{} : Cd.Ref}, h0)
    case Cd.Ref.reg{i} Cd.Ref.local{j} h0:
      K.ff({Cd.Ref.reg{i} == Cd.Ref.local{j} : Cd.Ref}, h0)
    case Cd.Ref.reg{i} Cd.Ref.const{l, h1} h0:
      K.ff({Cd.Ref.reg{i} == Cd.Ref.const{l, h1} : Cd.Ref}, h0)
    case Cd.Ref.reg{i} Cd.Ref.cell{j, k} h0:
      K.ff({Cd.Ref.reg{i} == Cd.Ref.cell{j, k} : Cd.Ref}, h0)
    case Cd.Ref.reg{i} Cd.Ref.any{} h0:
      K.ff({Cd.Ref.reg{i} == Cd.Ref.any{} : Cd.Ref}, h0)
    case Cd.Ref.any{} Cd.Ref.local{j} h0:
      K.ff({Cd.Ref.any{} == Cd.Ref.local{j} : Cd.Ref}, h0)
    case Cd.Ref.any{} Cd.Ref.const{l, h1} h0:
      K.ff({Cd.Ref.any{} == Cd.Ref.const{l, h1} : Cd.Ref}, h0)
    case Cd.Ref.any{} Cd.Ref.cell{j, k} h0:
      K.ff({Cd.Ref.any{} == Cd.Ref.cell{j, k} : Cd.Ref}, h0)
    case Cd.Ref.any{} Cd.Ref.reg{j} h0:
      K.ff({Cd.Ref.any{} == Cd.Ref.reg{j} : Cd.Ref}, h0)

# Compact 6-way view of primitive test ops (fast bridge to Machine/proofs/tests.bend)
type BaseOp is Data:
  BaseOp.eq{}
  BaseOp.lt{}
  BaseOp.kind{}
  BaseOp.high{}
  BaseOp.low{}
  BaseOp.near{}

def BaseOp.op(t: BaseOp) -> Ma.Op:
  match t:
    case BaseOp.eq{}:
      Ma.Op.eq{}
    case BaseOp.lt{}:
      Ma.Op.lt{}
    case BaseOp.kind{}:
      Ma.Op.kind{}
    case BaseOp.high{}:
      Ma.Op.high{}
    case BaseOp.low{}:
      Ma.Op.low{}
    case BaseOp.near{}:
      Ma.Op.near{}

def TestOp.op(t: BaseOp, neg: Bool) -> Ma.Op:
  match neg:
    case False{}:
      BaseOp.op(t)
    case True{}:
      Ma.Op.no{BaseOp.op(t)}

def BaseView(+o: Ma.Op) -> Data:
  Sigma<&2, &2, BaseOp, t => {BaseOp.op(t) == o : Ma.Op}>

def TestView(+o: Ma.Op) -> Data:
  Sigma<&2, &2, BaseOp, t => Sigma<&2, &2, Bool, neg => {TestOp.op(t, neg) == o : Ma.Op}>>

def base.view(o: Ma.Op, ok: {IsBase(o) == True{} : Bool}) -> BaseView(o):
  match o:
    case Ma.Op.eq{}:
      (BaseOp.eq{}, {==})
    case Ma.Op.lt{}:
      (BaseOp.lt{}, {==})
    case Ma.Op.kind{}:
      (BaseOp.kind{}, {==})
    case Ma.Op.high{}:
      (BaseOp.high{}, {==})
    case Ma.Op.low{}:
      (BaseOp.low{}, {==})
    case Ma.Op.near{}:
      (BaseOp.near{}, {==})
    case Ma.Op.no{p}:
      K.ff(BaseView(Ma.Op.no{p}), ok)
    case Ma.Op.flo{f}:
      K.ff(BaseView(Ma.Op.flo{f}), ok)
    case Ma.Op.move{}:
      K.ff(BaseView(Ma.Op.move{}), ok)
    case Ma.Op.add{}:
      K.ff(BaseView(Ma.Op.add{}), ok)
    case Ma.Op.sub{}:
      K.ff(BaseView(Ma.Op.sub{}), ok)
    case Ma.Op.mul{}:
      K.ff(BaseView(Ma.Op.mul{}), ok)
    case Ma.Op.div{}:
      K.ff(BaseView(Ma.Op.div{}), ok)
    case Ma.Op.mod{}:
      K.ff(BaseView(Ma.Op.mod{}), ok)
    case Ma.Op.and{}:
      K.ff(BaseView(Ma.Op.and{}), ok)
    case Ma.Op.or{}:
      K.ff(BaseView(Ma.Op.or{}), ok)
    case Ma.Op.xor{}:
      K.ff(BaseView(Ma.Op.xor{}), ok)
    case Ma.Op.shl{}:
      K.ff(BaseView(Ma.Op.shl{}), ok)
    case Ma.Op.shr{}:
      K.ff(BaseView(Ma.Op.shr{}), ok)
    case Ma.Op.ones{}:
      K.ff(BaseView(Ma.Op.ones{}), ok)
    case Ma.Op.zeros{}:
      K.ff(BaseView(Ma.Op.zeros{}), ok)
    case Ma.Op.log{}:
      K.ff(BaseView(Ma.Op.log{}), ok)
    case Ma.Op.nat_add{}:
      K.ff(BaseView(Ma.Op.nat_add{}), ok)
    case Ma.Op.nat_mul{}:
      K.ff(BaseView(Ma.Op.nat_mul{}), ok)
    case Ma.Op.nat_sub{}:
      K.ff(BaseView(Ma.Op.nat_sub{}), ok)
    case Ma.Op.tag{}:
      K.ff(BaseView(Ma.Op.tag{}), ok)
    case Ma.Op.half{}:
      K.ff(BaseView(Ma.Op.half{}), ok)
    case Ma.Op.with_low{}:
      K.ff(BaseView(Ma.Op.with_low{}), ok)
    case Ma.Op.slot{}:
      K.ff(BaseView(Ma.Op.slot{}), ok)
    case Ma.Op.plus{}:
      K.ff(BaseView(Ma.Op.plus{}), ok)
    case Ma.Op.minus{}:
      K.ff(BaseView(Ma.Op.minus{}), ok)
    case Ma.Op.span{}:
      K.ff(BaseView(Ma.Op.span{}), ok)
    case Ma.Op.at{}:
      K.ff(BaseView(Ma.Op.at{}), ok)
    case Ma.Op.words{}:
      K.ff(BaseView(Ma.Op.words{}), ok)
    case Ma.Op.keep{}:
      K.ff(BaseView(Ma.Op.keep{}), ok)
    case Ma.Op.own{}:
      K.ff(BaseView(Ma.Op.own{}), ok)
    case Ma.Op.cons{}:
      K.ff(BaseView(Ma.Op.cons{}), ok)
    case Ma.Op.snoc{}:
      K.ff(BaseView(Ma.Op.snoc{}), ok)
    case Ma.Op.bool{}:
      K.ff(BaseView(Ma.Op.bool{}), ok)
    case Ma.Op.label{}:
      K.ff(BaseView(Ma.Op.label{}), ok)
    case Ma.Op.build{}:
      K.ff(BaseView(Ma.Op.build{}), ok)
    case Ma.Op.odd{}:
      K.ff(BaseView(Ma.Op.odd{}), ok)
    case Ma.Op.size{}:
      K.ff(BaseView(Ma.Op.size{}), ok)
    case Ma.Op.load{}:
      K.ff(BaseView(Ma.Op.load{}), ok)
    case Ma.Op.byte{}:
      K.ff(BaseView(Ma.Op.byte{}), ok)
    case Ma.Op.flat_get{}:
      K.ff(BaseView(Ma.Op.flat_get{}), ok)
    case Ma.Op.left{}:
      K.ff(BaseView(Ma.Op.left{}), ok)
    case Ma.Op.right{}:
      K.ff(BaseView(Ma.Op.right{}), ok)
    case Ma.Op.from{}:
      K.ff(BaseView(Ma.Op.from{}), ok)
    case Ma.Op.count{}:
      K.ff(BaseView(Ma.Op.count{}), ok)
    case Ma.Op.arr{}:
      K.ff(BaseView(Ma.Op.arr{}), ok)
    case Ma.Op.new{}:
      K.ff(BaseView(Ma.Op.new{}), ok)
    case Ma.Op.move_two{}:
      K.ff(BaseView(Ma.Op.move_two{}), ok)
    case Ma.Op.arg{}:
      K.ff(BaseView(Ma.Op.arg{}), ok)
    case Ma.Op.arg_two{}:
      K.ff(BaseView(Ma.Op.arg_two{}), ok)
    case Ma.Op.call_arg{}:
      K.ff(BaseView(Ma.Op.call_arg{}), ok)
    case Ma.Op.call_arg_two{}:
      K.ff(BaseView(Ma.Op.call_arg_two{}), ok)
    case Ma.Op.store{}:
      K.ff(BaseView(Ma.Op.store{}), ok)
    case Ma.Op.put{}:
      K.ff(BaseView(Ma.Op.put{}), ok)
    case Ma.Op.flat_set{}:
      K.ff(BaseView(Ma.Op.flat_set{}), ok)
    case Ma.Op.set{}:
      K.ff(BaseView(Ma.Op.set{}), ok)
    case Ma.Op.cell{}:
      K.ff(BaseView(Ma.Op.cell{}), ok)
    case Ma.Op.cell_two{}:
      K.ff(BaseView(Ma.Op.cell_two{}), ok)
    case Ma.Op.go{}:
      K.ff(BaseView(Ma.Op.go{}), ok)
    case Ma.Op.jump{}:
      K.ff(BaseView(Ma.Op.jump{}), ok)
    case Ma.Op.jump_one{}:
      K.ff(BaseView(Ma.Op.jump_one{}), ok)
    case Ma.Op.jump_two{}:
      K.ff(BaseView(Ma.Op.jump_two{}), ok)
    case Ma.Op.goto{}:
      K.ff(BaseView(Ma.Op.goto{}), ok)
    case Ma.Op.goto_one{}:
      K.ff(BaseView(Ma.Op.goto_one{}), ok)
    case Ma.Op.call{}:
      K.ff(BaseView(Ma.Op.call{}), ok)
    case Ma.Op.call_one{}:
      K.ff(BaseView(Ma.Op.call_one{}), ok)
    case Ma.Op.return{}:
      K.ff(BaseView(Ma.Op.return{}), ok)
    case Ma.Op.host{}:
      K.ff(BaseView(Ma.Op.host{}), ok)

def test.view.no(+p: Ma.Op, v: BaseView(p)) -> TestView(Ma.Op.no{p}):
  (+t, e) = v
  (t, (True{}, Equal.cong(Ma.Op, Ma.Op, q => Ma.Op.no{q}, BaseOp.op(t), p, e)))

def test.view.yes(+p: Ma.Op, v: BaseView(p)) -> TestView(p):
  (+t, e) = v
  (t, (False{}, e))

def test.view(o: Ma.Op, ok: {IsTest(o) == True{} : Bool}) -> TestView(o):
  match o:
    case Ma.Op.no{+p}:
      test.view.no(p, base.view(p, ok))
    case Ma.Op.eq{}:
      (BaseOp.eq{}, (False{}, {==}))
    case Ma.Op.lt{}:
      (BaseOp.lt{}, (False{}, {==}))
    case Ma.Op.kind{}:
      (BaseOp.kind{}, (False{}, {==}))
    case Ma.Op.high{}:
      (BaseOp.high{}, (False{}, {==}))
    case Ma.Op.low{}:
      (BaseOp.low{}, (False{}, {==}))
    case Ma.Op.near{}:
      (BaseOp.near{}, (False{}, {==}))
    case Ma.Op.flo{f}:
      K.ff(TestView(Ma.Op.flo{f}), ok)
    case Ma.Op.move{}:
      K.ff(TestView(Ma.Op.move{}), ok)
    case Ma.Op.add{}:
      K.ff(TestView(Ma.Op.add{}), ok)
    case Ma.Op.sub{}:
      K.ff(TestView(Ma.Op.sub{}), ok)
    case Ma.Op.mul{}:
      K.ff(TestView(Ma.Op.mul{}), ok)
    case Ma.Op.div{}:
      K.ff(TestView(Ma.Op.div{}), ok)
    case Ma.Op.mod{}:
      K.ff(TestView(Ma.Op.mod{}), ok)
    case Ma.Op.and{}:
      K.ff(TestView(Ma.Op.and{}), ok)
    case Ma.Op.or{}:
      K.ff(TestView(Ma.Op.or{}), ok)
    case Ma.Op.xor{}:
      K.ff(TestView(Ma.Op.xor{}), ok)
    case Ma.Op.shl{}:
      K.ff(TestView(Ma.Op.shl{}), ok)
    case Ma.Op.shr{}:
      K.ff(TestView(Ma.Op.shr{}), ok)
    case Ma.Op.ones{}:
      K.ff(TestView(Ma.Op.ones{}), ok)
    case Ma.Op.zeros{}:
      K.ff(TestView(Ma.Op.zeros{}), ok)
    case Ma.Op.log{}:
      K.ff(TestView(Ma.Op.log{}), ok)
    case Ma.Op.nat_add{}:
      K.ff(TestView(Ma.Op.nat_add{}), ok)
    case Ma.Op.nat_mul{}:
      K.ff(TestView(Ma.Op.nat_mul{}), ok)
    case Ma.Op.nat_sub{}:
      K.ff(TestView(Ma.Op.nat_sub{}), ok)
    case Ma.Op.tag{}:
      K.ff(TestView(Ma.Op.tag{}), ok)
    case Ma.Op.half{}:
      K.ff(TestView(Ma.Op.half{}), ok)
    case Ma.Op.with_low{}:
      K.ff(TestView(Ma.Op.with_low{}), ok)
    case Ma.Op.slot{}:
      K.ff(TestView(Ma.Op.slot{}), ok)
    case Ma.Op.plus{}:
      K.ff(TestView(Ma.Op.plus{}), ok)
    case Ma.Op.minus{}:
      K.ff(TestView(Ma.Op.minus{}), ok)
    case Ma.Op.span{}:
      K.ff(TestView(Ma.Op.span{}), ok)
    case Ma.Op.at{}:
      K.ff(TestView(Ma.Op.at{}), ok)
    case Ma.Op.words{}:
      K.ff(TestView(Ma.Op.words{}), ok)
    case Ma.Op.keep{}:
      K.ff(TestView(Ma.Op.keep{}), ok)
    case Ma.Op.own{}:
      K.ff(TestView(Ma.Op.own{}), ok)
    case Ma.Op.cons{}:
      K.ff(TestView(Ma.Op.cons{}), ok)
    case Ma.Op.snoc{}:
      K.ff(TestView(Ma.Op.snoc{}), ok)
    case Ma.Op.bool{}:
      K.ff(TestView(Ma.Op.bool{}), ok)
    case Ma.Op.label{}:
      K.ff(TestView(Ma.Op.label{}), ok)
    case Ma.Op.build{}:
      K.ff(TestView(Ma.Op.build{}), ok)
    case Ma.Op.odd{}:
      K.ff(TestView(Ma.Op.odd{}), ok)
    case Ma.Op.size{}:
      K.ff(TestView(Ma.Op.size{}), ok)
    case Ma.Op.load{}:
      K.ff(TestView(Ma.Op.load{}), ok)
    case Ma.Op.byte{}:
      K.ff(TestView(Ma.Op.byte{}), ok)
    case Ma.Op.flat_get{}:
      K.ff(TestView(Ma.Op.flat_get{}), ok)
    case Ma.Op.left{}:
      K.ff(TestView(Ma.Op.left{}), ok)
    case Ma.Op.right{}:
      K.ff(TestView(Ma.Op.right{}), ok)
    case Ma.Op.from{}:
      K.ff(TestView(Ma.Op.from{}), ok)
    case Ma.Op.count{}:
      K.ff(TestView(Ma.Op.count{}), ok)
    case Ma.Op.arr{}:
      K.ff(TestView(Ma.Op.arr{}), ok)
    case Ma.Op.new{}:
      K.ff(TestView(Ma.Op.new{}), ok)
    case Ma.Op.move_two{}:
      K.ff(TestView(Ma.Op.move_two{}), ok)
    case Ma.Op.arg{}:
      K.ff(TestView(Ma.Op.arg{}), ok)
    case Ma.Op.arg_two{}:
      K.ff(TestView(Ma.Op.arg_two{}), ok)
    case Ma.Op.call_arg{}:
      K.ff(TestView(Ma.Op.call_arg{}), ok)
    case Ma.Op.call_arg_two{}:
      K.ff(TestView(Ma.Op.call_arg_two{}), ok)
    case Ma.Op.store{}:
      K.ff(TestView(Ma.Op.store{}), ok)
    case Ma.Op.put{}:
      K.ff(TestView(Ma.Op.put{}), ok)
    case Ma.Op.flat_set{}:
      K.ff(TestView(Ma.Op.flat_set{}), ok)
    case Ma.Op.set{}:
      K.ff(TestView(Ma.Op.set{}), ok)
    case Ma.Op.cell{}:
      K.ff(TestView(Ma.Op.cell{}), ok)
    case Ma.Op.cell_two{}:
      K.ff(TestView(Ma.Op.cell_two{}), ok)
    case Ma.Op.go{}:
      K.ff(TestView(Ma.Op.go{}), ok)
    case Ma.Op.jump{}:
      K.ff(TestView(Ma.Op.jump{}), ok)
    case Ma.Op.jump_one{}:
      K.ff(TestView(Ma.Op.jump_one{}), ok)
    case Ma.Op.jump_two{}:
      K.ff(TestView(Ma.Op.jump_two{}), ok)
    case Ma.Op.goto{}:
      K.ff(TestView(Ma.Op.goto{}), ok)
    case Ma.Op.goto_one{}:
      K.ff(TestView(Ma.Op.goto_one{}), ok)
    case Ma.Op.call{}:
      K.ff(TestView(Ma.Op.call{}), ok)
    case Ma.Op.call_one{}:
      K.ff(TestView(Ma.Op.call_one{}), ok)
    case Ma.Op.return{}:
      K.ff(TestView(Ma.Op.return{}), ok)
    case Ma.Op.host{}:
      K.ff(TestView(Ma.Op.host{}), ok)

def base_op.turn(t: BaseOp, neg: Bool, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers,
  +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e: U32, +d: U32,
  i: S.Ins(m, pc, fp, Ma.Op.number(TestOp.op(t, neg)), e, d, x1, x2, y1, y2)) ->
  S.Turns(two, pc, fp, alt, sp, acc, m, False{}, Bool.pick(U32, TestVal(TestOp.op(t, neg), x1, x2, y1, y2), U32.add(pc, 4), U32.add(pc, d)), fp, alt, sp, acc, m):
  match t neg:
    case BaseOp.eq{} False{}:
      Mt.turn(0, False{}, U32.is_eq(x1, y1) && U32.is_eq(x2, y2), x1, x2, y1, y2, m, two, pc, fp, alt, sp, acc, e, d, i,
        Mt.eq(x1, x2, y1, y2, m, False{}, two, pc, fp, alt, sp, acc, e, d), ({==}, ({==}, ({==}, {==}))))
    case BaseOp.eq{} True{}:
      Mt.turn(0, True{}, U32.is_eq(x1, y1) && U32.is_eq(x2, y2), x1, x2, y1, y2, m, two, pc, fp, alt, sp, acc, e, d, i,
        Mt.eq(x1, x2, y1, y2, m, True{}, two, pc, fp, alt, sp, acc, e, d), ({==}, ({==}, ({==}, {==}))))
    case BaseOp.lt{} False{}:
      Mt.turn(1, False{}, U32.is_lt(x2, y2) || (U32.is_eq(x2, y2) && U32.is_lt(x1, y1)), x1, x2, y1, y2, m, two, pc, fp, alt, sp, acc, e, d, i,
        Mt.lt(x1, x2, y1, y2, m, False{}, two, pc, fp, alt, sp, acc, e, d), ({==}, ({==}, ({==}, {==}))))
    case BaseOp.lt{} True{}:
      Mt.turn(1, True{}, U32.is_lt(x2, y2) || (U32.is_eq(x2, y2) && U32.is_lt(x1, y1)), x1, x2, y1, y2, m, two, pc, fp, alt, sp, acc, e, d, i,
        Mt.lt(x1, x2, y1, y2, m, True{}, two, pc, fp, alt, sp, acc, e, d), ({==}, ({==}, ({==}, {==}))))
    case BaseOp.kind{} False{}:
      Mt.turn(2, False{}, U32.is_lt(U32.sub(O.Right(x2, 7n), y1), y2), x1, x2, y1, y2, m, two, pc, fp, alt, sp, acc, e, d, i,
        Mt.kind(x1, x2, y1, y2, m, False{}, two, pc, fp, alt, sp, acc, e, d), ({==}, ({==}, ({==}, {==}))))
    case BaseOp.kind{} True{}:
      Mt.turn(2, True{}, U32.is_lt(U32.sub(O.Right(x2, 7n), y1), y2), x1, x2, y1, y2, m, two, pc, fp, alt, sp, acc, e, d, i,
        Mt.kind(x1, x2, y1, y2, m, True{}, two, pc, fp, alt, sp, acc, e, d), ({==}, ({==}, ({==}, {==}))))
    case BaseOp.high{} False{}:
      Mt.turn(3, False{}, U32.is_eq(U32.and(x2, y1), y2), x1, x2, y1, y2, m, two, pc, fp, alt, sp, acc, e, d, i,
        Mt.high(x1, x2, y1, y2, m, False{}, two, pc, fp, alt, sp, acc, e, d), ({==}, ({==}, ({==}, {==}))))
    case BaseOp.high{} True{}:
      Mt.turn(3, True{}, U32.is_eq(U32.and(x2, y1), y2), x1, x2, y1, y2, m, two, pc, fp, alt, sp, acc, e, d, i,
        Mt.high(x1, x2, y1, y2, m, True{}, two, pc, fp, alt, sp, acc, e, d), ({==}, ({==}, ({==}, {==}))))
    case BaseOp.low{} False{}:
      Mt.turn(4, False{}, U32.is_eq(U32.and(x1, y1), y2), x1, x2, y1, y2, m, two, pc, fp, alt, sp, acc, e, d, i,
        Mt.low(x1, x2, y1, y2, m, False{}, two, pc, fp, alt, sp, acc, e, d), ({==}, ({==}, ({==}, {==}))))
    case BaseOp.low{} True{}:
      Mt.turn(4, True{}, U32.is_eq(U32.and(x1, y1), y2), x1, x2, y1, y2, m, two, pc, fp, alt, sp, acc, e, d, i,
        Mt.low(x1, x2, y1, y2, m, True{}, two, pc, fp, alt, sp, acc, e, d), ({==}, ({==}, ({==}, {==}))))
    case BaseOp.near{} False{}:
      Mt.turn(5, False{}, U32.is_eq(U32.sub(U32.sub(x2, y2), Me.Bit(U32.is_lt(x1, y1))), 0) && U32.is_ne(U32.sub(x1, y1), 4294967295), x1, x2, y1, y2, m, two, pc, fp, alt, sp, acc, e, d, i,
        Mt.near(x1, x2, y1, y2, m, False{}, two, pc, fp, alt, sp, acc, e, d), ({==}, ({==}, ({==}, {==}))))
    case BaseOp.near{} True{}:
      Mt.turn(5, True{}, U32.is_eq(U32.sub(U32.sub(x2, y2), Me.Bit(U32.is_lt(x1, y1))), 0) && U32.is_ne(U32.sub(x1, y1), 4294967295), x1, x2, y1, y2, m, two, pc, fp, alt, sp, acc, e, d, i,
        Mt.near(x1, x2, y1, y2, m, True{}, two, pc, fp, alt, sp, acc, e, d), ({==}, ({==}, ({==}, {==}))))

def test.turn.of(+o: Ma.Op, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers,
  +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e: U32, +d: U32,
  v: TestView(o),
  i: S.Ins(m, pc, fp, Ma.Op.number(o), e, d, x1, x2, y1, y2)) ->
  S.Turns(two, pc, fp, alt, sp, acc, m, False{}, Bool.pick(U32, TestVal(o, x1, x2, y1, y2), U32.add(pc, 4), U32.add(pc, d)), fp, alt, sp, acc, m):
  (+t, v1) = v
  (+neg, +eq) = v1
  %eq : S.Turns(two, pc, fp, alt, sp, acc, m, False{}, Bool.pick(U32, TestVal(_, x1, x2, y1, y2), U32.add(pc, 4), U32.add(pc, d)), fp, alt, sp, acc, m)
  base_op.turn(t, neg, x1, x2, y1, y2, m, two, pc, fp, alt, sp, acc, e, d,
    (%Equal.sym(Ma.Op, TestOp.op(t, neg), o, eq) : S.Ins(m, pc, fp, Ma.Op.number(_), e, d, x1, x2, y1, y2); i))

# LAW: uniform machine-turn bridge for any valid Ma.Op test (base or Op.no of base)
def test.turn(+o: Ma.Op, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers,
  +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e: U32, +d: U32,
  ok: {IsTest(o) == True{} : Bool},
  i: S.Ins(m, pc, fp, Ma.Op.number(o), e, d, x1, x2, y1, y2)) ->
  S.Turns(two, pc, fp, alt, sp, acc, m, False{}, Bool.pick(U32, TestVal(o, x1, x2, y1, y2), U32.add(pc, 4), U32.add(pc, d)), fp, alt, sp, acc, m):
  test.turn.of(o, x1, x2, y1, y2, m, two, pc, fp, alt, sp, acc, e, d, test.view(o, ok), i)

def steps.ok.join(xs: List<&2, Cd.Step>, +ys: List<&2, Cd.Step>,
  +hx: {StepsOk(xs) == True{} : Bool}, hy: {StepsOk(ys) == True{} : Bool}) -> {StepsOk(Cd.Steps.join(xs, ys)) == True{} : Bool}:
  match xs:
    case Nil{}:
      hy
    case Con{Cd.Step.need{+o, _, _}, +rest}:
      K.and.i(IsTest(o), StepsOk(Cd.Steps.join(rest, ys)), K.and.l(IsTest(o), StepsOk(rest), hx), steps.ok.join(rest, ys, K.and.r(IsTest(o), StepsOk(rest), hx), hy))
    case Con{Cd.Step.hit{+o, _, _}, +rest}:
      K.and.i(IsBase(o), StepsOk(Cd.Steps.join(rest, ys)), K.and.l(IsBase(o), StepsOk(rest), hx), steps.ok.join(rest, ys, K.and.r(IsBase(o), StepsOk(rest), hx), hy))

def special.is.ok(s: Nt.Special, +x: Cd.Ref) -> {StepsOk(Cd.Special.is(s, x)) == True{} : Bool}:
  match s:
    case Nt.Special.zero{}:
      {==}
    case Nt.Special.succ{}:
      {==}
    case Nt.Special.wnil{}:
      {==}
    case Nt.Special.wcon{}:
      {==}
    case Nt.Special.u32{}:
      {==}
    case Nt.Special.none{}:
      {==}

def pick.steps.ok(b: Bool, +xs: List<&2, Cd.Step>, +ys: List<&2, Cd.Step>,
  hx: {StepsOk(xs) == True{} : Bool}, hy: {StepsOk(ys) == True{} : Bool}) -> {StepsOk(Bool.pick(List<&2, Cd.Step>, b, xs, ys)) == True{} : Bool}:
  match b:
    case True{}:
      hx
    case False{}:
      hy

def count.is.ok(n: Nat, +x: Cd.Ref) -> {StepsOk(Cd.Count.is(n, x)) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      pick.steps.ok(Nat.is_lt(p, 15n), [Cd.Step.need{Ma.Op.high{}, x, Cd.Const(47, U32.or(32, U32.from_nat(1n+p)))}], Cd.Never(x), {==}, {==})

def fields.is.step.ok(b: Bool, +x: Cd.Ref, +rest: List<&2, Cd.Step>, hr: {StepsOk(rest) == True{} : Bool}) ->
  {StepsOk(Con{Bool.pick(Cd.Step, b, Cd.Step.hit{Ma.Op.kind{}, x, Cd.Packed()}, Cd.Step.need{Ma.Op.no{Ma.Op.kind{}}, x, Cd.Packed()}), rest}) == True{} : Bool}:
  match b:
    case True{}:
      hr
    case False{}:
      hr

def fields.is.ok(s: Nt.Special, +n: Nat, +x: Cd.Ref) -> {StepsOk(Cd.Fields.is(s, n, x)) == True{} : Bool}:
  match s:
    case Nt.Special.none{}:
      count.is.ok(n, x)
    case Nt.Special.zero{}:
      fields.is.step.ok(Nat.is_eq(0n, n), x, Cd.Count.is(n, x), count.is.ok(n, x))
    case Nt.Special.succ{}:
      fields.is.step.ok(Nat.is_eq(1n, n), x, Cd.Count.is(n, x), count.is.ok(n, x))
    case Nt.Special.wnil{}:
      fields.is.step.ok(Nat.is_eq(0n, n), x, Cd.Count.is(n, x), count.is.ok(n, x))
    case Nt.Special.wcon{}:
      fields.is.step.ok(Nat.is_eq(2n, n), x, Cd.Count.is(n, x), count.is.ok(n, x))
    case Nt.Special.u32{}:
      fields.is.step.ok(Nat.is_eq(1n, n), x, Cd.Count.is(n, x), count.is.ok(n, x))

def cell.is.ok(n: Nat, +k: Re.Bs(), +x: Cd.Ref) -> {StepsOk(Cd.Cell.is(n, k, x)) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      pick.steps.ok(Nat.is_lt(p, 15n), [Cd.Step.need{Ma.Op.high{}, x, Cd.Ref.const{Cd.Word32.k{4294967215}, Cd.Word32.high{k, U32.or(32, U32.from_nat(1n+p))}}}], Cd.Never(x), {==}, {==})

# LAW: every step emitted by Cd.Test.steps uses valid machine test ops
def test.steps.ok(o: Nt.Test, +rx: Cd.Ref, +ry: Cd.Ref) -> {StepsOk(Cd.Test.steps(o, rx, ry)) == True{} : Bool}:
  match o:
    case Nt.Test.eq{}:
      {==}
    case Nt.Test.lt{}:
      {==}
    case Nt.Test.is_ctor{}:
      {==}
    case Nt.Test.ctor{+k}:
      steps.ok.join(Cd.Special.is(Nt.Special.of(k), rx), [Cd.Step.need{Ma.Op.kind{}, rx, Cd.Label(k)}], special.is.ok(Nt.Special.of(k), rx), {==})
    case Nt.Test.count{+k, +n}:
      fields.is.ok(Nt.Special.of(k), n, rx)
    case Nt.Test.exact{+k, +n}:
      steps.ok.join(Bool.pick(List<&2, Cd.Step>, Nat.is_eq(Cd.Special.count(Nt.Special.of(k)), n), Cd.Special.is(Nt.Special.of(k), rx), Nil{}), Cd.Cell.is(n, k, rx),
        pick.steps.ok(Nat.is_eq(Cd.Special.count(Nt.Special.of(k)), n), Cd.Special.is(Nt.Special.of(k), rx), Nil{}, special.is.ok(Nt.Special.of(k), rx), {==}),
        cell.is.ok(n, k, rx))
    case Nt.Test.is_pair{}:
      {==}
    case Nt.Test.pair{_}:
      {==}
    case Nt.Test.live{}:
      {==}
    case Nt.Test.fun{}:
      {==}
    case Nt.Test.exp{}:
      {==}
    case Nt.Test.is_lab{}:
      {==}
    case Nt.Test.lab{_}:
      {==}
    case Nt.Test.same{}:
      {==}
    case Nt.Test.rfl{}:
      {==}
    case Nt.Test.nil{}:
      {==}
    case Nt.Test.con{}:
      {==}
    case Nt.Test.none{}:
      {==}
    case Nt.Test.small{}:
      {==}
    case Nt.Test.bits{}:
      {==}
    case Nt.Test.num{_}:
      {==}
    case Nt.Test.rel{r}:
      match r:
        case Nt.Rel.eq{}:
          {==}
        case Nt.Rel.lt{}:
          {==}
        case Nt.Rel.bit{}:
          {==}
    case Nt.Test.ptr{}:
      {==}
    case Nt.Test.data{}:
      {==}
    case Nt.Test.fwd{}:
      {==}
    case Nt.Test.arr{}:
      {==}
    case Nt.Test.unique{}:
      {==}

# Program-level label hypotheses
# ------------------------------

# label numbering is injective on registered labels
def LabelsInj(n: Re.Nums) -> Type:
  match n:
    case Re.Nums{_, ls}:
      @+j: Re.Bs() -> @+k: Re.Bs() -> @+x: U32 ->
        {Nm.Trie.get(U32, j, ls) == Some{x} : Maybe<&2, U32>} ->
        {Nm.Trie.get(U32, k, ls) == Some{x} : Maybe<&2, U32>} ->
        {j == k : Re.Bs()}

# False -> 64 and True -> 65 in the label trie
def BoolsOk(n: Re.Nums) -> Data:
  match n:
    case Re.Nums{_, ls}:
      K.P2({Nm.Trie.get(U32, Nt.Name.bool(False{}), ls) == Some{64} : Maybe<&2, U32>},
           {Nm.Trie.get(U32, Nt.Name.bool(True{}), ls) == Some{65} : Maybe<&2, U32>})

# labels mentioned in o are registered in n, and Num.word widths are <= 32
def TestOk(+n: Re.Nums, o: Nt.Test) -> Data:
  match o:
    case Nt.Test.ctor{k}:
      Re.Label(n, k)
    case Nt.Test.exact{k, _}:
      Re.Label(n, k)
    case Nt.Test.lab{k}:
      Re.Label(n, k)
    case Nt.Test.num{Nt.Num.word{m}}:
      {Nat.is_le(m, 32n) == True{} : Bool}
    case _:
      Unit

# Decomposition of Wo.High(kind, flags): 7 low flag bits + 25 high kind bits
# --------------------------------------------------------------------------

def Cat7(wf: Word(7n), wk: Word(25n)) -> Word(32n):
  W.cat(7n, 25n, wf, wk)

def Pad7(wf: Word(7n)) -> Word(32n):
  W.cat(7n, 25n, wf, Word.zero(25n))

def Pad25(wk: Word(25n)) -> Word(32n):
  W.cat(25n, 7n, wk, Word.zero(7n))

def Pad24(wk: Word(24n)) -> Word(32n):
  W.cat(24n, 8n, wk, Word.zero(8n))

def shl7.pad25(wk: Word(25n)) -> {U32.shln(U32{Pad25(wk)}, 7n) == U32{Cat7(Word.zero(7n), wk)} : U32}:
  match wk:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def shr7.cat7(wf: Word(7n), wk: Word(25n)) -> {O.Right(U32{Cat7(wf, wk)}, 7n) == U32{Pad25(wk)} : U32}:
  match wf wk:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}
      WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def high.cat7(+wk: Word(25n), +wf: Word(7n)) -> {Wo.High(U32{Pad25(wk)}, U32{Pad7(wf)}) == U32{Cat7(wf, wk)} : U32}:
  %Equal.sym(U32, U32.shln(U32{Pad25(wk)}, 7n), U32{Cat7(Word.zero(7n), wk)}, shl7.pad25(wk)) :
    {U32.or(_, U32{Pad7(wf)}) == U32{Cat7(wf, wk)} : U32}
  Equal.cong(Word(32n), U32, v => U32{v},
    Word.or(32n, Cat7(Word.zero(7n), wk), Pad7(wf)), Cat7(wf, wk),
    (%Equal.sym(Word(32n), Word.or(32n, Cat7(Word.zero(7n), wk), Cat7(wf, Word.zero(25n))),
       Cat7(Word.or(7n, Word.zero(7n), wf), Word.or(25n, wk, Word.zero(25n))),
       W.or.cat(7n, 25n, Word.zero(7n), wf, wk, Word.zero(25n))) : {_ == Cat7(wf, wk) : Word(32n)};
     %Equal.sym(Word(7n), Word.or(7n, Word.zero(7n), wf), wf, W.zero.or(7n, wf)) : {Cat7(_, Word.or(25n, wk, Word.zero(25n))) == Cat7(wf, wk) : Word(32n)};
     %Equal.sym(Word(25n), Word.or(25n, wk, Word.zero(25n)), wk, W.or.zero(25n, wk)) : {Cat7(wf, _) == Cat7(wf, wk) : Word(32n)};
     {==}))

def u32.pad7(+x: U32, +h: {N.fits(7n, U32.to_nat(x)) == True{} : Bool}) ->
  {x == U32{Pad7(N.from(7n, U32.to_nat(x)))} : U32}:
  %U321.back(x) : {_ == U32{Pad7(N.from(7n, U32.to_nat(x)))} : U32}
  %Equal.sym(U32, U32.from_nat(U32.to_nat(x)), U32{N.from(32n, U32.to_nat(x))}, N.u32.from(U32.to_nat(x))) : {_ == U32{Pad7(N.from(7n, U32.to_nat(x)))} : U32}
  Equal.cong(Word(32n), U32, v => U32{v}, N.from(32n, U32.to_nat(x)), Pad7(N.from(7n, U32.to_nat(x))),
    Equal.trans(Word(32n), N.from(32n, U32.to_nat(x)), Sd.Word.pad(7n, 25n, N.from(7n, U32.to_nat(x))), Pad7(N.from(7n, U32.to_nat(x))),
      Equal.sym(Word(32n), Sd.Word.pad(7n, 25n, N.from(7n, U32.to_nat(x))), N.from(32n, U32.to_nat(x)), N.pad(U32.to_nat(x), 7n, 25n, h)),
      W.pad.cat(7n, 25n, N.from(7n, U32.to_nat(x)))))

def u32.pad25(+x: U32, +h: {N.fits(25n, U32.to_nat(x)) == True{} : Bool}) ->
  {x == U32{Pad25(N.from(25n, U32.to_nat(x)))} : U32}:
  %U321.back(x) : {_ == U32{Pad25(N.from(25n, U32.to_nat(x)))} : U32}
  %Equal.sym(U32, U32.from_nat(U32.to_nat(x)), U32{N.from(32n, U32.to_nat(x))}, N.u32.from(U32.to_nat(x))) : {_ == U32{Pad25(N.from(25n, U32.to_nat(x)))} : U32}
  Equal.cong(Word(32n), U32, v => U32{v}, N.from(32n, U32.to_nat(x)), Pad25(N.from(25n, U32.to_nat(x))),
    Equal.trans(Word(32n), N.from(32n, U32.to_nat(x)), Sd.Word.pad(25n, 7n, N.from(25n, U32.to_nat(x))), Pad25(N.from(25n, U32.to_nat(x))),
      Equal.sym(Word(32n), Sd.Word.pad(25n, 7n, N.from(25n, U32.to_nat(x))), N.from(32n, U32.to_nat(x)), N.pad(U32.to_nat(x), 25n, 7n, h)),
      W.pad.cat(25n, 7n, N.from(25n, U32.to_nat(x)))))

def high.eq.cat(+k: U32, +f: U32, +hk: {N.fits(25n, U32.to_nat(k)) == True{} : Bool}, +hf: {N.fits(7n, U32.to_nat(f)) == True{} : Bool}) ->
  {Wo.High(k, f) == U32{Cat7(N.from(7n, U32.to_nat(f)), N.from(25n, U32.to_nat(k)))} : U32}:
  %Equal.sym(U32, k, U32{Pad25(N.from(25n, U32.to_nat(k)))}, u32.pad25(k, hk)) : {Wo.High(_, f) == U32{Cat7(N.from(7n, U32.to_nat(f)), N.from(25n, U32.to_nat(k)))} : U32}
  %Equal.sym(U32, f, U32{Pad7(N.from(7n, U32.to_nat(f)))}, u32.pad7(f, hf)) : {Wo.High(U32{Pad25(N.from(25n, U32.to_nat(k)))}, _) == U32{Cat7(N.from(7n, U32.to_nat(f)), N.from(25n, U32.to_nat(k)))} : U32}
  high.cat7(N.from(25n, U32.to_nat(k)), N.from(7n, U32.to_nat(f)))

def high.kind(+k: U32, +f: U32, +hk: {N.fits(25n, U32.to_nat(k)) == True{} : Bool}, +hf: {N.fits(7n, U32.to_nat(f)) == True{} : Bool}) ->
  {O.Right(Wo.High(k, f), 7n) == k : U32}:
  %Equal.sym(U32, Wo.High(k, f), U32{Cat7(N.from(7n, U32.to_nat(f)), N.from(25n, U32.to_nat(k)))}, high.eq.cat(k, f, hk, hf)) : {O.Right(_, 7n) == k : U32}
  Equal.trans(U32, O.Right(U32{Cat7(N.from(7n, U32.to_nat(f)), N.from(25n, U32.to_nat(k)))}, 7n), U32{Pad25(N.from(25n, U32.to_nat(k)))}, k,
    shr7.cat7(N.from(7n, U32.to_nat(f)), N.from(25n, U32.to_nat(k))),
    Equal.sym(U32, k, U32{Pad25(N.from(25n, U32.to_nat(k)))}, u32.pad25(k, hk)))

def and.cat7.eq(+wf1: Word(7n), +wk1: Word(25n), +wf2: Word(7n), +wk2: Word(25n)) ->
  {U32.and(U32{Cat7(wf1, wk1)}, U32{Cat7(wf2, wk2)}) == U32{Cat7(Word.and(7n, wf1, wf2), Word.and(25n, wk1, wk2))} : U32}:
  Equal.cong(Word(32n), U32, v => U32{v},
    Word.and(32n, Cat7(wf1, wk1), Cat7(wf2, wk2)),
    Cat7(Word.and(7n, wf1, wf2), Word.and(25n, wk1, wk2)),
    W.and.cat(7n, 25n, wf1, wf2, wk1, wk2))

def and.pad7(+wf1: Word(7n), +wf2: Word(7n)) ->
  {U32.and(U32{Pad7(wf1)}, U32{Pad7(wf2)}) == U32{Pad7(Word.and(7n, wf1, wf2))} : U32}:
  Equal.cong(Word(32n), U32, v => U32{v},
    Word.and(32n, Pad7(wf1), Pad7(wf2)), Pad7(Word.and(7n, wf1, wf2)),
    (%Equal.sym(Word(32n), Word.and(32n, Pad7(wf1), Pad7(wf2)), Cat7(Word.and(7n, wf1, wf2), Word.and(25n, Word.zero(25n), Word.zero(25n))),
       W.and.cat(7n, 25n, wf1, wf2, Word.zero(25n), Word.zero(25n))) : {_ == Pad7(Word.and(7n, wf1, wf2)) : Word(32n)};
     {==}))

def and.pad25(+wk1: Word(25n), +wk2: Word(25n)) ->
  {U32.and(U32{Pad25(wk1)}, U32{Pad25(wk2)}) == U32{Pad25(Word.and(25n, wk1, wk2))} : U32}:
  Equal.cong(Word(32n), U32, v => U32{v},
    Word.and(32n, Pad25(wk1), Pad25(wk2)), Pad25(Word.and(25n, wk1, wk2)),
    (%Equal.sym(Word(32n), Word.and(32n, Pad25(wk1), Pad25(wk2)), W.cat(25n, 7n, Word.and(25n, wk1, wk2), Word.and(7n, Word.zero(7n), Word.zero(7n))),
       W.and.cat(25n, 7n, wk1, wk2, Word.zero(7n), Word.zero(7n))) : {_ == Pad25(Word.and(25n, wk1, wk2)) : Word(32n)};
     {==}))

def high.and.flags(+k: U32, +f: U32, +m: U32,
  +hk: {N.fits(25n, U32.to_nat(k)) == True{} : Bool},
  +hf: {N.fits(7n, U32.to_nat(f)) == True{} : Bool},
  +hm: {N.fits(7n, U32.to_nat(m)) == True{} : Bool}) ->
  {U32.and(Wo.High(k, f), m) == U32.and(f, m) : U32}:
  +wk = N.from(25n, U32.to_nat(k))
  +wf = N.from(7n, U32.to_nat(f))
  +wm = N.from(7n, U32.to_nat(m))
  %Equal.sym(U32, Wo.High(k, f), U32{Cat7(wf, wk)}, high.eq.cat(k, f, hk, hf)) : {U32.and(_, m) == U32.and(f, m) : U32}
  %Equal.sym(U32, f, U32{Pad7(wf)}, u32.pad7(f, hf)) : {U32.and(U32{Cat7(wf, wk)}, m) == U32.and(_, m) : U32}
  %Equal.sym(U32, m, U32{Pad7(wm)}, u32.pad7(m, hm)) : {U32.and(U32{Cat7(wf, wk)}, _) == U32.and(U32{Pad7(wf)}, _) : U32}
  %Equal.sym(U32, U32.and(U32{Cat7(wf, wk)}, U32{Pad7(wm)}), U32{Cat7(Word.and(7n, wf, wm), Word.and(25n, wk, Word.zero(25n)))}, and.cat7.eq(wf, wk, wm, Word.zero(25n))) :
    {_ == U32.and(U32{Pad7(wf)}, U32{Pad7(wm)}) : U32}
  %Equal.sym(U32, U32.and(U32{Pad7(wf)}, U32{Pad7(wm)}), U32{Pad7(Word.and(7n, wf, wm))}, and.pad7(wf, wm)) :
    {U32{Cat7(Word.and(7n, wf, wm), Word.and(25n, wk, Word.zero(25n)))} == _ : U32}
  Equal.cong(Word(25n), U32, v => U32{Cat7(Word.and(7n, wf, wm), v)}, Word.and(25n, wk, Word.zero(25n)), Word.zero(25n), W.and.zero(25n, wk))

def high.and.mask(+k: U32, +f: U32, +mk: U32, +mf: U32,
  +hk: {N.fits(25n, U32.to_nat(k)) == True{} : Bool},
  +hf: {N.fits(7n, U32.to_nat(f)) == True{} : Bool},
  +hmk: {N.fits(25n, U32.to_nat(mk)) == True{} : Bool},
  +hmf: {N.fits(7n, U32.to_nat(mf)) == True{} : Bool}) ->
  {U32.and(Wo.High(k, f), Wo.High(mk, mf)) == Wo.High(U32.and(k, mk), U32.and(f, mf)) : U32}:
  +wk = N.from(25n, U32.to_nat(k))
  +wf = N.from(7n, U32.to_nat(f))
  +wmk = N.from(25n, U32.to_nat(mk))
  +wmf = N.from(7n, U32.to_nat(mf))
  %Equal.sym(U32, Wo.High(k, f), U32{Cat7(wf, wk)}, high.eq.cat(k, f, hk, hf)) : {U32.and(_, Wo.High(mk, mf)) == Wo.High(U32.and(k, mk), U32.and(f, mf)) : U32}
  %Equal.sym(U32, Wo.High(mk, mf), U32{Cat7(wmf, wmk)}, high.eq.cat(mk, mf, hmk, hmf)) : {U32.and(U32{Cat7(wf, wk)}, _) == Wo.High(U32.and(k, mk), U32.and(f, mf)) : U32}
  %Equal.sym(U32, k, U32{Pad25(wk)}, u32.pad25(k, hk)) : {U32.and(U32{Cat7(wf, wk)}, U32{Cat7(wmf, wmk)}) == Wo.High(U32.and(_, mk), U32.and(f, mf)) : U32}
  %Equal.sym(U32, mk, U32{Pad25(wmk)}, u32.pad25(mk, hmk)) : {U32.and(U32{Cat7(wf, wk)}, U32{Cat7(wmf, wmk)}) == Wo.High(U32.and(U32{Pad25(wk)}, _), U32.and(f, mf)) : U32}
  %Equal.sym(U32, f, U32{Pad7(wf)}, u32.pad7(f, hf)) : {U32.and(U32{Cat7(wf, wk)}, U32{Cat7(wmf, wmk)}) == Wo.High(U32.and(U32{Pad25(wk)}, U32{Pad25(wmk)}), U32.and(_, mf)) : U32}
  %Equal.sym(U32, mf, U32{Pad7(wmf)}, u32.pad7(mf, hmf)) : {U32.and(U32{Cat7(wf, wk)}, U32{Cat7(wmf, wmk)}) == Wo.High(U32.and(U32{Pad25(wk)}, U32{Pad25(wmk)}), U32.and(U32{Pad7(wf)}, _)) : U32}
  %Equal.sym(U32, U32.and(U32{Pad25(wk)}, U32{Pad25(wmk)}), U32{Pad25(Word.and(25n, wk, wmk))}, and.pad25(wk, wmk)) :
    {U32.and(U32{Cat7(wf, wk)}, U32{Cat7(wmf, wmk)}) == Wo.High(_, U32.and(U32{Pad7(wf)}, U32{Pad7(wmf)})) : U32}
  %Equal.sym(U32, U32.and(U32{Pad7(wf)}, U32{Pad7(wmf)}), U32{Pad7(Word.and(7n, wf, wmf))}, and.pad7(wf, wmf)) :
    {U32.and(U32{Cat7(wf, wk)}, U32{Cat7(wmf, wmk)}) == Wo.High(U32{Pad25(Word.and(25n, wk, wmk))}, _) : U32}
  Equal.trans(U32, U32.and(U32{Cat7(wf, wk)}, U32{Cat7(wmf, wmk)}), U32{Cat7(Word.and(7n, wf, wmf), Word.and(25n, wk, wmk))},
    Wo.High(U32{Pad25(Word.and(25n, wk, wmk))}, U32{Pad7(Word.and(7n, wf, wmf))}),
    and.cat7.eq(wf, wk, wmf, wmk),
    Equal.sym(U32, Wo.High(U32{Pad25(Word.and(25n, wk, wmk))}, U32{Pad7(Word.and(7n, wf, wmf))}),
      U32{Cat7(Word.and(7n, wf, wmf), Word.and(25n, wk, wmk))},
      high.cat7(Word.and(25n, wk, wmk), Word.and(7n, wf, wmf))))

def eq.pad25(+wk1: Word(25n), +wk2: Word(25n)) ->
  {U32.is_eq(U32{Pad25(wk1)}, U32{Pad25(wk2)}) == Cmp.is_eq(Word.cmp(25n, wk1, wk2)) : Bool}:
  Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), Word.cmp(32n, Pad25(wk1), Pad25(wk2)), Word.cmp(25n, wk1, wk2),
    W.cmp.cat(25n, 7n, wk1, wk2, Word.zero(7n), Word.zero(7n)))

def eq.pad7(+wf1: Word(7n), +wf2: Word(7n)) ->
  {U32.is_eq(U32{Pad7(wf1)}, U32{Pad7(wf2)}) == Cmp.is_eq(Word.cmp(7n, wf1, wf2)) : Bool}:
  Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), Word.cmp(32n, Pad7(wf1), Pad7(wf2)), Word.cmp(7n, wf1, wf2),
    W.cmp.cat(7n, 25n, wf1, wf2, Word.zero(25n), Word.zero(25n)))

def high.eq(+k1: U32, +f1: U32, +k2: U32, +f2: U32,
  +hk1: {N.fits(25n, U32.to_nat(k1)) == True{} : Bool},
  +hf1: {N.fits(7n, U32.to_nat(f1)) == True{} : Bool},
  +hk2: {N.fits(25n, U32.to_nat(k2)) == True{} : Bool},
  +hf2: {N.fits(7n, U32.to_nat(f2)) == True{} : Bool}) ->
  {U32.is_eq(Wo.High(k1, f1), Wo.High(k2, f2)) == (U32.is_eq(k1, k2) && U32.is_eq(f1, f2)) : Bool}:
  +wk1 = N.from(25n, U32.to_nat(k1))
  +wf1 = N.from(7n, U32.to_nat(f1))
  +wk2 = N.from(25n, U32.to_nat(k2))
  +wf2 = N.from(7n, U32.to_nat(f2))
  %Equal.sym(U32, Wo.High(k1, f1), U32{Cat7(wf1, wk1)}, high.eq.cat(k1, f1, hk1, hf1)) : {U32.is_eq(_, Wo.High(k2, f2)) == (U32.is_eq(k1, k2) && U32.is_eq(f1, f2)) : Bool}
  %Equal.sym(U32, Wo.High(k2, f2), U32{Cat7(wf2, wk2)}, high.eq.cat(k2, f2, hk2, hf2)) : {U32.is_eq(U32{Cat7(wf1, wk1)}, _) == (U32.is_eq(k1, k2) && U32.is_eq(f1, f2)) : Bool}
  %Equal.sym(U32, k1, U32{Pad25(wk1)}, u32.pad25(k1, hk1)) : {U32.is_eq(U32{Cat7(wf1, wk1)}, U32{Cat7(wf2, wk2)}) == (U32.is_eq(_, k2) && U32.is_eq(f1, f2)) : Bool}
  %Equal.sym(U32, k2, U32{Pad25(wk2)}, u32.pad25(k2, hk2)) : {U32.is_eq(U32{Cat7(wf1, wk1)}, U32{Cat7(wf2, wk2)}) == (U32.is_eq(U32{Pad25(wk1)}, _) && U32.is_eq(f1, f2)) : Bool}
  %Equal.sym(U32, f1, U32{Pad7(wf1)}, u32.pad7(f1, hf1)) : {U32.is_eq(U32{Cat7(wf1, wk1)}, U32{Cat7(wf2, wk2)}) == (U32.is_eq(U32{Pad25(wk1)}, U32{Pad25(wk2)}) && U32.is_eq(_, f2)) : Bool}
  %Equal.sym(U32, f2, U32{Pad7(wf2)}, u32.pad7(f2, hf2)) : {U32.is_eq(U32{Cat7(wf1, wk1)}, U32{Cat7(wf2, wk2)}) == (U32.is_eq(U32{Pad25(wk1)}, U32{Pad25(wk2)}) && U32.is_eq(U32{Pad7(wf1)}, _)) : Bool}
  %Equal.sym(Bool, U32.is_eq(U32{Pad25(wk1)}, U32{Pad25(wk2)}), Cmp.is_eq(Word.cmp(25n, wk1, wk2)), eq.pad25(wk1, wk2)) :
    {U32.is_eq(U32{Cat7(wf1, wk1)}, U32{Cat7(wf2, wk2)}) == (_ && U32.is_eq(U32{Pad7(wf1)}, U32{Pad7(wf2)})) : Bool}
  %Equal.sym(Bool, U32.is_eq(U32{Pad7(wf1)}, U32{Pad7(wf2)}), Cmp.is_eq(Word.cmp(7n, wf1, wf2)), eq.pad7(wf1, wf2)) :
    {U32.is_eq(U32{Cat7(wf1, wk1)}, U32{Cat7(wf2, wk2)}) == (Cmp.is_eq(Word.cmp(25n, wk1, wk2)) && _) : Bool}
  Equal.trans(Bool, Cmp.is_eq(Word.cmp(32n, Cat7(wf1, wk1), Cat7(wf2, wk2))), Cmp.is_eq(W.seq(Word.cmp(25n, wk1, wk2), Word.cmp(7n, wf1, wf2))),
    Cmp.is_eq(Word.cmp(25n, wk1, wk2)) && Cmp.is_eq(Word.cmp(7n, wf1, wf2)),
    Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), Word.cmp(32n, Cat7(wf1, wk1), Cat7(wf2, wk2)), W.seq(Word.cmp(25n, wk1, wk2), Word.cmp(7n, wf1, wf2)),
      W.cmp.cat(7n, 25n, wf1, wf2, wk1, wk2)),
    H.seq.eq(Word.cmp(25n, wk1, wk2), Word.cmp(7n, wf1, wf2)))

# 24-bit and 25-bit bounds without unary Nat unfolding
# ----------------------------------------------------

def lt.one.fin(b: Bool, c: Cmp, +w: Word(7n), hge: {Cmp.is_ge(c) == True{} : Bool}, h: {Cmp.is_lt(Word.cmp.fin(b, True{}, c)) == True{} : Bool}) ->
  K.P2({b == False{} : Bool}, {c == EQ{} : Cmp}):
  match b c hge h:
    case _ LT{} hge0 _:
      K.ff(K.P2({b == False{} : Bool}, {LT{} == EQ{} : Cmp}), hge0)
    case _ GT{} _ h0:
      K.ff(K.P2({b == False{} : Bool}, {GT{} == EQ{} : Cmp}), h0)
    case False{} EQ{} _ _:
      ({==}, {==})
    case True{} EQ{} _ h0:
      K.ff(K.P2({True{} == False{} : Bool}, {EQ{} == EQ{} : Cmp}), h0)

def lt.one8.of(+b: Bool, +t: Word(7n), p: K.P2({b == False{} : Bool}, {Word.cmp(7n, t, Word.zero(7n)) == EQ{} : Cmp})) -> {WCon{b, t} == Word.zero(8n) : Word(8n)}:
  (eb, ec) = p
  W.con2.eq(7n, b, False{}, t, Word.zero(7n), eb, W.eq.word(7n, t, Word.zero(7n), ec))

def lt.one8(w: Word(8n), h: {Cmp.is_lt(Word.cmp(8n, w, WCon{True{}, Word.zero(7n)})) == True{} : Bool}) -> {w == Word.zero(8n) : Word(8n)}:
  match w h:
    case WCon{+b, +t} h0:
      lt.one8.of(b, t, lt.one.fin(b, Word.cmp(7n, t, Word.zero(7n)), t, U321.ge.zero(7n, t), h0))

def seq.lt.hi(c: Cmp, d: Cmp, hd: {Cmp.is_ge(d) == True{} : Bool}, h: {Cmp.is_lt(W.seq(c, d)) == True{} : Bool}) -> {Cmp.is_lt(c) == True{} : Bool}:
  match c d hd h:
    case LT{} _ _ _:
      {==}
    case GT{} _ _ h0:
      K.ff({False{} == True{} : Bool}, h0)
    case EQ{} LT{} hd0 _:
      K.ff({False{} == True{} : Bool}, hd0)
    case EQ{} EQ{} _ h0:
      K.ff({False{} == True{} : Bool}, h0)
    case EQ{} GT{} _ h0:
      K.ff({False{} == True{} : Bool}, h0)

def lt24.pad(x: U32, h: {U32.is_lt(x, 16777216) == True{} : Bool}) -> {x == U32{Pad24(Sd.Word.low(24n, 8n, H.bits(x)))} : U32}:
  match x:
    case U32{+w}:
      +lo = Sd.Word.low(24n, 8n, w)
      +hi = Sd.Word.high(24n, 8n, w)
      +ew = W.cat.eta(24n, 8n, w)
      +h1 : {Cmp.is_lt(Word.cmp(32n, W.cat(24n, 8n, lo, hi), W.cat(24n, 8n, Word.zero(24n), WCon{True{}, Word.zero(7n)}))) == True{} : Bool} =
        (%Equal.sym(Word(32n), W.cat(24n, 8n, lo, hi), w, ew) : {Cmp.is_lt(Word.cmp(32n, _, W.cat(24n, 8n, Word.zero(24n), WCon{True{}, Word.zero(7n)}))) == True{} : Bool}; h)
      +h2 : {Cmp.is_lt(W.seq(Word.cmp(8n, hi, WCon{True{}, Word.zero(7n)}), Word.cmp(24n, lo, Word.zero(24n)))) == True{} : Bool} =
        (%W.cmp.cat(24n, 8n, lo, Word.zero(24n), hi, WCon{True{}, Word.zero(7n)}) : {Cmp.is_lt(_) == True{} : Bool}; h1)
      +ehi = lt.one8(hi, seq.lt.hi(Word.cmp(8n, hi, WCon{True{}, Word.zero(7n)}), Word.cmp(24n, lo, Word.zero(24n)), U321.ge.zero(24n, lo), h2))
      Equal.cong(Word(32n), U32, v => U32{v}, w, Pad24(lo),
        Equal.trans(Word(32n), w, W.cat(24n, 8n, lo, hi), W.cat(24n, 8n, lo, Word.zero(8n)),
          Equal.sym(Word(32n), W.cat(24n, 8n, lo, hi), w, ew),
          Equal.cong(Word(8n), Word(32n), v => W.cat(24n, 8n, lo, v), hi, Word.zero(8n), ehi)))

def pad24.fits(+w: Word(24n)) -> {N.fits(24n, U32.to_nat(U32{Pad24(w)})) == True{} : Bool}:
  %W.pad.cat(24n, 8n, w) : {N.fits(24n, N.to(32n, _)) == True{} : Bool}
  %Equal.sym(Nat, N.to(32n, Sd.Word.pad(24n, 8n, w)), N.to(24n, w), N.to.pad(24n, 8n, w)) : {N.fits(24n, _) == True{} : Bool}
  Do.fits.to(24n, w)

def lt24.fits(+x: U32, h: {U32.is_lt(x, 16777216) == True{} : Bool}) -> {N.fits(24n, U32.to_nat(x)) == True{} : Bool}:
  %Equal.sym(U32, x, U32{Pad24(Sd.Word.low(24n, 8n, H.bits(x)))}, lt24.pad(x, h)) : {N.fits(24n, U32.to_nat(_)) == True{} : Bool}
  pad24.fits(Sd.Word.low(24n, 8n, H.bits(x)))

def fits24.fits25(+x: U32, h: {N.fits(24n, U32.to_nat(x)) == True{} : Bool}) -> {N.fits(25n, U32.to_nat(x)) == True{} : Bool}:
  N.fits.more(24n, 1n, U32.to_nat(x), h)

def lt24.fits25(+x: U32, h: {U32.is_lt(x, 16777216) == True{} : Bool}) -> {N.fits(25n, U32.to_nat(x)) == True{} : Bool}:
  fits24.fits25(x, lt24.fits(x, h))

def lt24.and.bit24(+x: U32, h: {U32.is_lt(x, 16777216) == True{} : Bool}) -> {U32.and(x, 16777216) == 0 : U32}:
  +lo = Sd.Word.low(24n, 8n, H.bits(x))
  %Equal.sym(U32, x, U32{Pad24(lo)}, lt24.pad(x, h)) : {U32.and(_, 16777216) == 0 : U32}
  Equal.cong(Word(32n), U32, v => U32{v},
    Word.and(32n, W.cat(24n, 8n, lo, Word.zero(8n)), W.cat(24n, 8n, Word.zero(24n), WCon{True{}, Word.zero(7n)})),
    Word.zero(32n),
    (%Equal.sym(Word(32n), Word.and(32n, W.cat(24n, 8n, lo, Word.zero(8n)), W.cat(24n, 8n, Word.zero(24n), WCon{True{}, Word.zero(7n)})),
       W.cat(24n, 8n, Word.and(24n, lo, Word.zero(24n)), Word.and(8n, Word.zero(8n), WCon{True{}, Word.zero(7n)})),
       W.and.cat(24n, 8n, lo, Word.zero(24n), Word.zero(8n), WCon{True{}, Word.zero(7n)})) : {_ == Word.zero(32n) : Word(32n)};
     %Equal.sym(Word(24n), Word.and(24n, lo, Word.zero(24n)), Word.zero(24n), W.and.zero(24n, lo)) : {W.cat(24n, 8n, _, Word.zero(8n)) == Word.zero(32n) : Word(32n)};
     {==}))

def arr.kind.cat(+c: U32, h: {U32.is_lt(c, 16777216) == True{} : Bool}) ->
  {U32.or(16777216, c) == U32{W.cat(24n, 8n, Sd.Word.low(24n, 8n, H.bits(c)), WCon{True{}, Word.zero(7n)})} : U32}:
  +lo = Sd.Word.low(24n, 8n, H.bits(c))
  %Equal.sym(U32, c, U32{Pad24(lo)}, lt24.pad(c, h)) : {U32.or(16777216, _) == U32{W.cat(24n, 8n, lo, WCon{True{}, Word.zero(7n)})} : U32}
  Equal.cong(Word(32n), U32, v => U32{v},
    Word.or(32n, W.cat(24n, 8n, Word.zero(24n), WCon{True{}, Word.zero(7n)}), W.cat(24n, 8n, lo, Word.zero(8n))),
    W.cat(24n, 8n, lo, WCon{True{}, Word.zero(7n)}),
    (%Equal.sym(Word(32n), Word.or(32n, W.cat(24n, 8n, Word.zero(24n), WCon{True{}, Word.zero(7n)}), W.cat(24n, 8n, lo, Word.zero(8n))),
       W.cat(24n, 8n, Word.or(24n, Word.zero(24n), lo), Word.or(8n, WCon{True{}, Word.zero(7n)}, Word.zero(8n))),
       W.or.cat(24n, 8n, Word.zero(24n), lo, WCon{True{}, Word.zero(7n)}, Word.zero(8n))) : {_ == W.cat(24n, 8n, lo, WCon{True{}, Word.zero(7n)}) : Word(32n)};
     %Equal.sym(Word(24n), Word.or(24n, Word.zero(24n), lo), lo, W.zero.or(24n, lo)) : {W.cat(24n, 8n, _, WCon{True{}, Word.zero(7n)}) == W.cat(24n, 8n, lo, WCon{True{}, Word.zero(7n)}) : Word(32n)};
     {==}))

def cat24.to.pad25(lo: Word(24n)) ->
  {W.cat(24n, 8n, lo, WCon{True{}, Word.zero(7n)}) == Pad25(W.cat(24n, 1n, lo, WCon{True{}, WNil{}})) : Word(32n)}:
  match lo:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def pad25.fits(+w: Word(25n)) -> {N.fits(25n, U32.to_nat(U32{Pad25(w)})) == True{} : Bool}:
  %W.pad.cat(25n, 7n, w) : {N.fits(25n, N.to(32n, _)) == True{} : Bool}
  %Equal.sym(Nat, N.to(32n, Sd.Word.pad(25n, 7n, w)), N.to(25n, w), N.to.pad(25n, 7n, w)) : {N.fits(25n, _) == True{} : Bool}
  Do.fits.to(25n, w)

def pad25.fits.eq(+x: U32, +w: Word(25n), e: {x == U32{Pad25(w)} : U32}) -> {N.fits(25n, U32.to_nat(x)) == True{} : Bool}:
  %Equal.sym(U32, x, U32{Pad25(w)}, e) : {N.fits(25n, U32.to_nat(_)) == True{} : Bool}
  pad25.fits(w)

def fits25.max() -> {N.fits(25n, U32.to_nat(33554431)) == True{} : Bool}:
  pad25.fits.eq(33554431, W.ones(25n), {==})

def fits25.max_even() -> {N.fits(25n, U32.to_nat(33554430)) == True{} : Bool}:
  pad25.fits.eq(33554430, WCon{False{}, W.ones(24n)}, {==})

def fits25.bit24() -> {N.fits(25n, U32.to_nat(16777216)) == True{} : Bool}:
  pad25.fits.eq(16777216, W.cat(24n, 1n, Word.zero(24n), WCon{True{}, WNil{}}), {==})

def arr.kind.fits25(+c: U32, h: {U32.is_lt(c, 16777216) == True{} : Bool}) -> {N.fits(25n, U32.to_nat(U32.or(16777216, c))) == True{} : Bool}:
  +lo = Sd.Word.low(24n, 8n, H.bits(c))
  %Equal.sym(U32, U32.or(16777216, c), U32{W.cat(24n, 8n, lo, WCon{True{}, Word.zero(7n)})}, arr.kind.cat(c, h)) : {N.fits(25n, U32.to_nat(_)) == True{} : Bool}
  %Equal.sym(Word(32n), W.cat(24n, 8n, lo, WCon{True{}, Word.zero(7n)}), Pad25(W.cat(24n, 1n, lo, WCon{True{}, WNil{}})), cat24.to.pad25(lo)) : {N.fits(25n, U32.to_nat(U32{_})) == True{} : Bool}
  pad25.fits(W.cat(24n, 1n, lo, WCon{True{}, WNil{}}))

def arr.kind.ge24(+c: U32, h: {U32.is_lt(c, 16777216) == True{} : Bool}) -> {U32.is_le(16777216, U32.or(16777216, c)) == True{} : Bool}:
  +lo = Sd.Word.low(24n, 8n, H.bits(c))
  %Equal.sym(U32, U32.or(16777216, c), U32{W.cat(24n, 8n, lo, WCon{True{}, Word.zero(7n)})}, arr.kind.cat(c, h)) : {U32.is_le(16777216, _) == True{} : Bool}
  %Equal.sym(Cmp, Word.cmp(32n, W.cat(24n, 8n, Word.zero(24n), WCon{True{}, Word.zero(7n)}), W.cat(24n, 8n, lo, WCon{True{}, Word.zero(7n)})),
    W.seq(Word.cmp(8n, WCon{True{}, Word.zero(7n)}, WCon{True{}, Word.zero(7n)}), Word.cmp(24n, Word.zero(24n), lo)),
    W.cmp.cat(24n, 8n, Word.zero(24n), lo, WCon{True{}, Word.zero(7n)}, WCon{True{}, Word.zero(7n)})) : {Cmp.is_le(_) == True{} : Bool}
  %Equal.sym(Cmp, Word.cmp(24n, Word.zero(24n), lo), Nat.cmp(0n, N.to(24n, lo)),
    Equal.trans(Cmp, Word.cmp(24n, Word.zero(24n), lo), Nat.cmp(N.to(24n, Word.zero(24n)), N.to(24n, lo)), Nat.cmp(0n, N.to(24n, lo)),
      Q.cmp.to(24n, Word.zero(24n), lo), Equal.cong(Nat, Cmp, v => Nat.cmp(v, N.to(24n, lo)), N.to(24n, Word.zero(24n)), 0n, N.to.zero(24n)))) : {Cmp.is_le(_) == True{} : Bool}
  K.le.of_zero(N.to(24n, lo))

def arr.kind.lt25(+c: U32, h: {U32.is_lt(c, 16777216) == True{} : Bool}) -> {U32.is_lt(U32.or(16777216, c), 33554432) == True{} : Bool}:
  +lo = Sd.Word.low(24n, 8n, H.bits(c))
  %Equal.sym(U32, U32.or(16777216, c), U32{W.cat(24n, 8n, lo, WCon{True{}, Word.zero(7n)})}, arr.kind.cat(c, h)) : {U32.is_lt(_, 33554432) == True{} : Bool}
  %Equal.sym(Cmp, Word.cmp(32n, W.cat(24n, 8n, lo, WCon{True{}, Word.zero(7n)}), W.cat(24n, 8n, Word.zero(24n), WCon{False{}, WCon{True{}, Word.zero(6n)}})),
    W.seq(Word.cmp(8n, WCon{True{}, Word.zero(7n)}, WCon{False{}, WCon{True{}, Word.zero(6n)}}), Word.cmp(24n, lo, Word.zero(24n))),
    W.cmp.cat(24n, 8n, lo, Word.zero(24n), WCon{True{}, Word.zero(7n)}, WCon{False{}, WCon{True{}, Word.zero(6n)}})) : {Cmp.is_lt(_) == True{} : Bool}
  {==}

def arr.kind.and.bit24(+c: U32, h: {U32.is_lt(c, 16777216) == True{} : Bool}) -> {U32.and(U32.or(16777216, c), 16777216) == 16777216 : U32}:
  +lo = Sd.Word.low(24n, 8n, H.bits(c))
  %Equal.sym(U32, U32.or(16777216, c), U32{W.cat(24n, 8n, lo, WCon{True{}, Word.zero(7n)})}, arr.kind.cat(c, h)) : {U32.and(_, 16777216) == 16777216 : U32}
  Equal.cong(Word(32n), U32, v => U32{v},
    Word.and(32n, W.cat(24n, 8n, lo, WCon{True{}, Word.zero(7n)}), W.cat(24n, 8n, Word.zero(24n), WCon{True{}, Word.zero(7n)})),
    W.cat(24n, 8n, Word.zero(24n), WCon{True{}, Word.zero(7n)}),
    (%Equal.sym(Word(32n), Word.and(32n, W.cat(24n, 8n, lo, WCon{True{}, Word.zero(7n)}), W.cat(24n, 8n, Word.zero(24n), WCon{True{}, Word.zero(7n)})),
       W.cat(24n, 8n, Word.and(24n, lo, Word.zero(24n)), Word.and(8n, WCon{True{}, Word.zero(7n)}, WCon{True{}, Word.zero(7n)})),
       W.and.cat(24n, 8n, lo, Word.zero(24n), WCon{True{}, Word.zero(7n)}, WCon{True{}, Word.zero(7n)})) : {_ == W.cat(24n, 8n, Word.zero(24n), WCon{True{}, Word.zero(7n)}) : Word(32n)};
     %Equal.sym(Word(24n), Word.and(24n, lo, Word.zero(24n)), Word.zero(24n), W.and.zero(24n, lo)) : {W.cat(24n, 8n, _, WCon{True{}, Word.zero(7n)}) == W.cat(24n, 8n, Word.zero(24n), WCon{True{}, Word.zero(7n)}) : Word(32n)};
     {==}))

# Header kind: U32.or(15, U32.shln(U32.from_nat(m), 6n)) when N.fits(18n, m)
# -------------------------------------------------------------------------

def shl6.pad18(w: Word(18n)) ->
  {U32.shln(U32{W.cat(18n, 14n, w, Word.zero(14n))}, 6n) == U32{W.cat(6n, 26n, Word.zero(6n), W.cat(18n, 8n, w, Word.zero(8n)))} : U32}:
  match w:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}:
      {==}

def cat6.to.pad24(a: Word(6n), b: Word(18n)) ->
  {W.cat(6n, 26n, a, W.cat(18n, 8n, b, Word.zero(8n))) == Pad24(W.cat(6n, 18n, a, b)) : Word(32n)}:
  match a:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}:
      match b:
        case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}:
          {==}

def hdr.kind.cat(+m: Nat, +hm: {N.fits(18n, m) == True{} : Bool}) ->
  {U32.or(15, U32.shln(U32.from_nat(m), 6n)) == U32{W.cat(6n, 26n, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}, W.cat(18n, 8n, N.from(18n, m), Word.zero(8n)))} : U32}:
  +w = N.from(18n, m)
  +ef : {U32.from_nat(m) == U32{W.cat(18n, 14n, w, Word.zero(14n))} : U32} =
    Equal.trans(U32, U32.from_nat(m), U32{N.from(32n, m)}, U32{W.cat(18n, 14n, w, Word.zero(14n))}, N.u32.from(m),
      Equal.cong(Word(32n), U32, v => U32{v}, N.from(32n, m), W.cat(18n, 14n, w, Word.zero(14n)),
        Equal.trans(Word(32n), N.from(32n, m), Sd.Word.pad(18n, 14n, w), W.cat(18n, 14n, w, Word.zero(14n)),
          Equal.sym(Word(32n), Sd.Word.pad(18n, 14n, w), N.from(32n, m), N.pad(m, 18n, 14n, hm)),
          W.pad.cat(18n, 14n, w))))
  %Equal.sym(U32, U32.from_nat(m), U32{W.cat(18n, 14n, w, Word.zero(14n))}, ef) :
    {U32.or(15, U32.shln(_, 6n)) == U32{W.cat(6n, 26n, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}, W.cat(18n, 8n, w, Word.zero(8n)))} : U32}
  %Equal.sym(U32, U32.shln(U32{W.cat(18n, 14n, w, Word.zero(14n))}, 6n), U32{W.cat(6n, 26n, Word.zero(6n), W.cat(18n, 8n, w, Word.zero(8n)))}, shl6.pad18(w)) :
    {U32.or(15, _) == U32{W.cat(6n, 26n, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}, W.cat(18n, 8n, w, Word.zero(8n)))} : U32}
  Equal.cong(Word(32n), U32, v => U32{v},
    Word.or(32n, W.cat(6n, 26n, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}, Word.zero(26n)),
      W.cat(6n, 26n, Word.zero(6n), W.cat(18n, 8n, w, Word.zero(8n)))),
    W.cat(6n, 26n, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}, W.cat(18n, 8n, w, Word.zero(8n))),
    (%Equal.sym(Word(32n), Word.or(32n, W.cat(6n, 26n, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}, Word.zero(26n)),
         W.cat(6n, 26n, Word.zero(6n), W.cat(18n, 8n, w, Word.zero(8n)))),
       W.cat(6n, 26n, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}, Word.or(26n, Word.zero(26n), W.cat(18n, 8n, w, Word.zero(8n)))),
       W.or.cat(6n, 26n, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}, Word.zero(6n), Word.zero(26n), W.cat(18n, 8n, w, Word.zero(8n)))) :
       {_ == W.cat(6n, 26n, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}, W.cat(18n, 8n, w, Word.zero(8n))) : Word(32n)};
     %Equal.sym(Word(26n), Word.or(26n, Word.zero(26n), W.cat(18n, 8n, w, Word.zero(8n))), W.cat(18n, 8n, w, Word.zero(8n)), W.zero.or(26n, W.cat(18n, 8n, w, Word.zero(8n)))) :
       {W.cat(6n, 26n, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}, _) == W.cat(6n, 26n, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}, W.cat(18n, 8n, w, Word.zero(8n))) : Word(32n)};
     {==}))

def hdr.kind.lt24(+m: Nat, +hm: {N.fits(18n, m) == True{} : Bool}) -> {U32.is_lt(U32.or(15, U32.shln(U32.from_nat(m), 6n)), 16777216) == True{} : Bool}:
  +a : Word(6n) = WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}
  +w = N.from(18n, m)
  %Equal.sym(U32, U32.or(15, U32.shln(U32.from_nat(m), 6n)), U32{W.cat(6n, 26n, a, W.cat(18n, 8n, w, Word.zero(8n)))}, hdr.kind.cat(m, hm)) : {U32.is_lt(_, 16777216) == True{} : Bool}
  %Equal.sym(Word(32n), W.cat(6n, 26n, a, W.cat(18n, 8n, w, Word.zero(8n))), Pad24(W.cat(6n, 18n, a, w)), cat6.to.pad24(a, w)) : {U32.is_lt(U32{_}, 16777216) == True{} : Bool}
  %Equal.sym(Cmp, Word.cmp(32n, W.cat(24n, 8n, W.cat(6n, 18n, a, w), Word.zero(8n)), W.cat(24n, 8n, Word.zero(24n), WCon{True{}, Word.zero(7n)})),
    W.seq(Word.cmp(8n, Word.zero(8n), WCon{True{}, Word.zero(7n)}), Word.cmp(24n, W.cat(6n, 18n, a, w), Word.zero(24n))),
    W.cmp.cat(24n, 8n, W.cat(6n, 18n, a, w), Word.zero(24n), Word.zero(8n), WCon{True{}, Word.zero(7n)})) : {Cmp.is_lt(_) == True{} : Bool}
  {==}

def hdr.kind.ne13(+m: Nat, +hm: {N.fits(18n, m) == True{} : Bool}) -> {U32.is_eq(U32.or(15, U32.shln(U32.from_nat(m), 6n)), 13) == False{} : Bool}:
  +a : Word(6n) = WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}
  +b : Word(6n) = WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}
  +w = N.from(18n, m)
  %Equal.sym(U32, U32.or(15, U32.shln(U32.from_nat(m), 6n)), U32{W.cat(6n, 26n, a, W.cat(18n, 8n, w, Word.zero(8n)))}, hdr.kind.cat(m, hm)) : {U32.is_eq(_, 13) == False{} : Bool}
  %Equal.sym(Cmp, Word.cmp(32n, W.cat(6n, 26n, a, W.cat(18n, 8n, w, Word.zero(8n))), W.cat(6n, 26n, b, Word.zero(26n))),
    W.seq(Word.cmp(26n, W.cat(18n, 8n, w, Word.zero(8n)), Word.zero(26n)), Word.cmp(6n, a, b)),
    W.cmp.cat(6n, 26n, a, b, W.cat(18n, 8n, w, Word.zero(8n)), Word.zero(26n))) : {Cmp.is_eq(_) == False{} : Bool}
  Equal.trans(Bool, Cmp.is_eq(W.seq(Word.cmp(26n, W.cat(18n, 8n, w, Word.zero(8n)), Word.zero(26n)), GT{})),
    Cmp.is_eq(Word.cmp(26n, W.cat(18n, 8n, w, Word.zero(8n)), Word.zero(26n))) && False{}, False{},
    H.seq.eq(Word.cmp(26n, W.cat(18n, 8n, w, Word.zero(8n)), Word.zero(26n)), GT{}),
    K.and.f(Cmp.is_eq(Word.cmp(26n, W.cat(18n, 8n, w, Word.zero(8n)), Word.zero(26n)))))

# U32 order helpers
# -----------------

def nat.lt.u32(+a: U32, +b: U32, h: {Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) == True{} : Bool}) -> {U32.is_lt(a, b) == True{} : Bool}:
  %Equal.sym(U32, a, Gr.U(U32.to_nat(a)), Nu.of(a)) : {U32.is_lt(_, b) == True{} : Bool}
  %Equal.sym(U32, b, Gr.U(U32.to_nat(b)), Nu.of(b)) : {U32.is_lt(Gr.U(U32.to_nat(a)), _) == True{} : Bool}
  Equal.trans(Bool, U32.is_lt(Gr.U(U32.to_nat(a)), Gr.U(U32.to_nat(b))), Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), True{},
    Nu.lt(U32.to_nat(a), U32.to_nat(b), Nu.to.fits(a), Nu.to.fits(b)), h)

def nat.le.u32(+a: U32, +b: U32, h: {Nat.is_le(U32.to_nat(a), U32.to_nat(b)) == True{} : Bool}) -> {U32.is_le(a, b) == True{} : Bool}:
  %Equal.sym(U32, a, Gr.U(U32.to_nat(a)), Nu.of(a)) : {U32.is_le(_, b) == True{} : Bool}
  %Equal.sym(U32, b, Gr.U(U32.to_nat(b)), Nu.of(b)) : {U32.is_le(Gr.U(U32.to_nat(a)), _) == True{} : Bool}
  Equal.trans(Bool, Cmp.is_le(U32.cmp(Gr.U(U32.to_nat(a)), Gr.U(U32.to_nat(b)))), Cmp.is_le(Nat.cmp(U32.to_nat(a), U32.to_nat(b))), True{},
    Equal.cong(Cmp, Bool, c => Cmp.is_le(c), U32.cmp(Gr.U(U32.to_nat(a)), Gr.U(U32.to_nat(b))), Nat.cmp(U32.to_nat(a), U32.to_nat(b)),
      Nu.cmp(U32.to_nat(a), U32.to_nat(b), Nu.to.fits(a), Nu.to.fits(b))), h)

def u32.le.trans(+a: U32, +b: U32, +c: U32, h1: {U32.is_le(a, b) == True{} : Bool}, h2: {U32.is_le(b, c) == True{} : Bool}) -> {U32.is_le(a, c) == True{} : Bool}:
  nat.le.u32(a, c, K.le.trans(U32.to_nat(a), U32.to_nat(b), U32.to_nat(c), Q.le.nat(a, b, h1), Q.le.nat(b, c, h2)))

def u32.lt.le(+a: U32, +b: U32, h: {U32.is_lt(a, b) == True{} : Bool}) -> {U32.is_le(a, b) == True{} : Bool}:
  nat.le.u32(a, b, K.lt.weak(U32.to_nat(a), U32.to_nat(b), Q.lt.nat(a, b, h)))

# Range and comparison helpers (Ma.Op.kind and Ma.Op.near)
# --------------------------------------------------------

def lt.one.fin0(n: Nat) -> {Cmp.is_lt(Word.cmp.fin(False{}, True{}, Nat.cmp(n, 0n))) == Cmp.is_eq(Word.cmp.fin(False{}, False{}, Nat.cmp(n, 0n))) : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def lt.one.fin1(n: Nat) -> {Cmp.is_lt(Word.cmp.fin(True{}, True{}, Nat.cmp(n, 0n))) == Cmp.is_eq(Word.cmp.fin(True{}, False{}, Nat.cmp(n, 0n))) : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def u32.lt.one.eq(x: U32) -> {U32.is_lt(x, 1) == U32.is_eq(x, 0) : Bool}:
  match x:
    case U32{WCon{False{}, +t}}:
      %Equal.sym(Cmp, Word.cmp(31n, t, Word.zero(31n)), Nat.cmp(N.to(31n, t), N.to(31n, Word.zero(31n))), Q.cmp.to(31n, t, Word.zero(31n))) :
        {Cmp.is_lt(Word.cmp.fin(False{}, True{}, _)) == Cmp.is_eq(Word.cmp.fin(False{}, False{}, _)) : Bool}
      %Equal.sym(Nat, N.to(31n, Word.zero(31n)), 0n, N.to.zero(31n)) :
        {Cmp.is_lt(Word.cmp.fin(False{}, True{}, Nat.cmp(N.to(31n, t), _))) == Cmp.is_eq(Word.cmp.fin(False{}, False{}, Nat.cmp(N.to(31n, t), _))) : Bool}
      lt.one.fin0(N.to(31n, t))
    case U32{WCon{True{}, +t}}:
      %Equal.sym(Cmp, Word.cmp(31n, t, Word.zero(31n)), Nat.cmp(N.to(31n, t), N.to(31n, Word.zero(31n))), Q.cmp.to(31n, t, Word.zero(31n))) :
        {Cmp.is_lt(Word.cmp.fin(True{}, True{}, _)) == Cmp.is_eq(Word.cmp.fin(True{}, False{}, _)) : Bool}
      %Equal.sym(Nat, N.to(31n, Word.zero(31n)), 0n, N.to.zero(31n)) :
        {Cmp.is_lt(Word.cmp.fin(True{}, True{}, Nat.cmp(N.to(31n, t), _))) == Cmp.is_eq(Word.cmp.fin(True{}, False{}, Nat.cmp(N.to(31n, t), _))) : Bool}
      lt.one.fin1(N.to(31n, t))

def sub.eq.zero.if(b: Bool, +k: U32, +a: U32, e: {U32.is_eq(k, a) == b : Bool}) -> {U32.is_eq(U32.sub(k, a), 0) == b : Bool}:
  match b e:
    case True{} e0:
      +eka = Q.eq.of(k, a, e0)
      %Equal.sym(U32, k, a, eka) : {U32.is_eq(U32.sub(_, a), 0) == True{} : Bool}
      +ea = U321.back(a)
      %ea : {U32.is_eq(U32.sub(_, _), 0) == True{} : Bool}
      %Equal.sym(U32, U32.from_nat(U32.to_nat(a)), U32{N.from(32n, U32.to_nat(a))}, N.u32.from(U32.to_nat(a))) :
        {U32.is_eq(U32.sub(_, _), 0) == True{} : Bool}
      %Equal.sym(Word(32n), Word.sub(32n, N.from(32n, U32.to_nat(a)), N.from(32n, U32.to_nat(a))), N.from(32n, 0n), N.sub(0n, U32.to_nat(a), 32n)) :
        {U32.is_eq(U32{_}, 0) == True{} : Bool}
      {==}
    case False{} e0:
      Q.sub.ne(k, a, e0)

def sub.eq.zero(+k: U32, +a: U32) -> {U32.is_eq(U32.sub(k, a), 0) == U32.is_eq(k, a) : Bool}:
  sub.eq.zero.if(U32.is_eq(k, a), k, a, {==})

def sub.lt.one(+k: U32, +a: U32) -> {U32.is_lt(U32.sub(k, a), 1) == U32.is_eq(k, a) : Bool}:
  Equal.trans(Bool, U32.is_lt(U32.sub(k, a), 1), U32.is_eq(U32.sub(k, a), 0), U32.is_eq(k, a),
    u32.lt.one.eq(U32.sub(k, a)), sub.eq.zero(k, a))

def nat.sub.le.self(+a: Nat, +k: Nat, hle: {Nat.is_le(a, k) == True{} : Bool}) -> {Nat.is_le(Nat.sub(k, a), k) == True{} : Bool}:
  %K.le.sub(a, k, hle) : {Nat.is_le(Nat.sub(k, a), _) == True{} : Bool}
  %K.add.comm(Nat.sub(k, a), a) : {Nat.is_le(Nat.sub(k, a), _) == True{} : Bool}
  K.le.add(Nat.sub(k, a), a)

def u32.sub.to_nat(+k: U32, +a: U32, +h: {U32.is_le(a, k) == True{} : Bool}) ->
  {U32.to_nat(U32.sub(k, a)) == Nat.sub(U32.to_nat(k), U32.to_nat(a)) : Nat}:
  +hle = Q.le.nat(a, k, h)
  +ek = Equal.trans(U32, k, U32.from_nat(U32.to_nat(k)), U32{N.from(32n, U32.to_nat(k))}, Equal.sym(U32, U32.from_nat(U32.to_nat(k)), k, U321.back(k)), N.u32.from(U32.to_nat(k)))
  +ea = Equal.trans(U32, a, U32.from_nat(U32.to_nat(a)), U32{N.from(32n, U32.to_nat(a))}, Equal.sym(U32, U32.from_nat(U32.to_nat(a)), a, U321.back(a)), N.u32.from(U32.to_nat(a)))
  %Equal.sym(U32, k, U32{N.from(32n, U32.to_nat(k))}, ek) : {U32.to_nat(U32.sub(_, a)) == Nat.sub(U32.to_nat(k), U32.to_nat(a)) : Nat}
  %Equal.sym(U32, a, U32{N.from(32n, U32.to_nat(a))}, ea) : {U32.to_nat(U32.sub(U32{N.from(32n, U32.to_nat(k))}, _)) == Nat.sub(U32.to_nat(k), U32.to_nat(a)) : Nat}
  %Equal.sym(Word(32n), Word.sub(32n, N.from(32n, U32.to_nat(k)), N.from(32n, U32.to_nat(a))), N.from(32n, Nat.sub(U32.to_nat(k), U32.to_nat(a))), N.sub.le(U32.to_nat(k), U32.to_nat(a), 32n, hle)) :
    {U32.to_nat(U32{_}) == Nat.sub(U32.to_nat(k), U32.to_nat(a)) : Nat}
  N.fits.eq(32n, Nat.sub(U32.to_nat(k), U32.to_nat(a)), N.fits.le(32n, Nat.sub(U32.to_nat(k), U32.to_nat(a)), U32.to_nat(k), nat.sub.le.self(U32.to_nat(a), U32.to_nat(k), hle), Do.fits.u32(k)))

def nat.sub.lt(a: Nat, k: Nat, d: Nat, h1: {Nat.is_le(a, k) == True{} : Bool}, h2: {Nat.is_lt(k, d) == True{} : Bool}) ->
  {Nat.is_lt(Nat.sub(k, a), Nat.sub(d, a)) == True{} : Bool}:
  match a k d h1 h2:
    case 0n +k0 +d0 _ h20:
      %Equal.sym(Nat, Nat.sub(k0, 0n), k0, K.sub.zero(k0)) : {Nat.is_lt(_, Nat.sub(d0, 0n)) == True{} : Bool}
      %Equal.sym(Nat, Nat.sub(d0, 0n), d0, K.sub.zero(d0)) : {Nat.is_lt(k0, _) == True{} : Bool}
      h20
    case 1n+p 0n d0 h10 _:
      K.ff({Nat.is_lt(0n, Nat.sub(d0, 1n+p)) == True{} : Bool}, h10)
    case 1n+p 1n+q 0n _ h20:
      K.ff({Nat.is_lt(Nat.sub(q, p), 0n) == True{} : Bool}, h20)
    case 1n+p 1n+q 1n+r h10 h20:
      nat.sub.lt(p, q, r, h10, h20)

def nat.sub.le(a: Nat, d: Nat, k: Nat, h1: {Nat.is_le(a, d) == True{} : Bool}, h2: {Nat.is_le(d, k) == True{} : Bool}) ->
  {Nat.is_le(Nat.sub(d, a), Nat.sub(k, a)) == True{} : Bool}:
  match a d k h1 h2:
    case 0n +d0 +k0 _ h20:
      %Equal.sym(Nat, Nat.sub(d0, 0n), d0, K.sub.zero(d0)) : {Nat.is_le(_, Nat.sub(k0, 0n)) == True{} : Bool}
      %Equal.sym(Nat, Nat.sub(k0, 0n), k0, K.sub.zero(k0)) : {Nat.is_le(d0, _) == True{} : Bool}
      h20
    case 1n+p 0n k0 h10 _:
      K.ff({Nat.is_le(0n, Nat.sub(k0, 1n+p)) == True{} : Bool}, h10)
    case 1n+p 1n+q 0n _ h20:
      K.ff({Nat.is_le(Nat.sub(q, p), 0n) == True{} : Bool}, h20)
    case 1n+p 1n+q 1n+r h10 h20:
      nat.sub.le(p, q, r, h10, h20)

def range.in(+k: U32, +a: U32, +b: U32, +d: U32,
  +had: {U32.is_le(a, d) == True{} : Bool},
  +edb: {U32.sub(d, a) == b : U32},
  +hak: {U32.is_le(a, k) == True{} : Bool},
  +hkd: {U32.is_lt(k, d) == True{} : Bool}) ->
  {U32.is_lt(U32.sub(k, a), b) == True{} : Bool}:
  %edb : {U32.is_lt(U32.sub(k, a), _) == True{} : Bool}
  nat.lt.u32(U32.sub(k, a), U32.sub(d, a),
    (%Equal.sym(Nat, U32.to_nat(U32.sub(k, a)), Nat.sub(U32.to_nat(k), U32.to_nat(a)), u32.sub.to_nat(k, a, hak)) :
       {Nat.is_lt(_, U32.to_nat(U32.sub(d, a))) == True{} : Bool};
     %Equal.sym(Nat, U32.to_nat(U32.sub(d, a)), Nat.sub(U32.to_nat(d), U32.to_nat(a)), u32.sub.to_nat(d, a, had)) :
       {Nat.is_lt(Nat.sub(U32.to_nat(k), U32.to_nat(a)), _) == True{} : Bool};
     nat.sub.lt(U32.to_nat(a), U32.to_nat(k), U32.to_nat(d), Q.le.nat(a, k, hak), Q.lt.nat(k, d, hkd))))

def range.hi(+k: U32, +a: U32, +b: U32, +d: U32,
  +had: {U32.is_le(a, d) == True{} : Bool},
  +edb: {U32.sub(d, a) == b : U32},
  +hdk: {U32.is_le(d, k) == True{} : Bool}) ->
  {U32.is_lt(U32.sub(k, a), b) == False{} : Bool}:
  %edb : {U32.is_lt(U32.sub(k, a), _) == False{} : Bool}
  +hak = u32.le.trans(a, d, k, had, hdk)
  Q.le.not(U32.sub(d, a), U32.sub(k, a),
    nat.le.u32(U32.sub(d, a), U32.sub(k, a),
      (%Equal.sym(Nat, U32.to_nat(U32.sub(d, a)), Nat.sub(U32.to_nat(d), U32.to_nat(a)), u32.sub.to_nat(d, a, had)) :
         {Nat.is_le(_, U32.to_nat(U32.sub(k, a))) == True{} : Bool};
       %Equal.sym(Nat, U32.to_nat(U32.sub(k, a)), Nat.sub(U32.to_nat(k), U32.to_nat(a)), u32.sub.to_nat(k, a, hak)) :
         {Nat.is_le(Nat.sub(U32.to_nat(d), U32.to_nat(a)), _) == True{} : Bool};
       nat.sub.le(U32.to_nat(a), U32.to_nat(d), U32.to_nat(k), Q.le.nat(a, d, had), Q.le.nat(d, k, hdk)))))

def full.le(b: Bool) -> {Cmp.is_le(Bool.pick(Cmp, b, EQ{}, LT{})) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def u32.le.max(+x: U32) -> {U32.is_le(x, 4294967295) == True{} : Bool}:
  match x:
    case U32{+w}:
      %Equal.sym(Cmp, Word.cmp(32n, w, W.ones(32n)), Bool.pick(Cmp, N.full(32n, w), EQ{}, LT{}), Q.lt.ones(32n, w)) : {Cmp.is_le(_) == True{} : Bool}
      full.le(N.full(32n, w))

def nat.sub.anti(x: Nat, y: Nat, m: Nat, h1: {Nat.is_le(x, y) == True{} : Bool}, h2: {Nat.is_le(y, m) == True{} : Bool}) ->
  {Nat.is_le(Nat.sub(m, y), Nat.sub(m, x)) == True{} : Bool}:
  match x y m h1 h2:
    case 0n 0n +m0 _ _:
      K.le.refl(Nat.sub(m0, 0n))
    case 0n 1n+q 0n _ h20:
      K.ff({Nat.is_le(0n, 0n) == True{} : Bool}, h20)
    case 0n 1n++q 1n++r _ h20:
      %Equal.sym(Nat, Nat.sub(1n+r, 0n), 1n+r, K.sub.zero(1n+r)) : {Nat.is_le(Nat.sub(r, q), _) == True{} : Bool}
      K.le.succ(Nat.sub(r, q), r,
        (%K.sub.zero(r) : {Nat.is_le(Nat.sub(r, q), _) == True{} : Bool};
         nat.sub.anti(0n, q, r, K.le.of_zero(q), h20)))
    case 1n+p 0n m0 h10 _:
      K.ff({Nat.is_le(Nat.sub(m0, 0n), Nat.sub(m0, 1n+p)) == True{} : Bool}, h10)
    case 1n+p 1n+q 0n _ h20:
      K.ff({Nat.is_le(0n, 0n) == True{} : Bool}, h20)
    case 1n+p 1n+q 1n+r h10 h20:
      nat.sub.anti(p, q, r, h10, h20)

def u32.sub.zero.a(+a: U32) -> {U32.sub(0, a) == U32.sub(4294967295, U32.sub(a, 1)) : U32}:
  Gr.eq([], [a],
    Gr.G.s{Gr.G.k{0}, Gr.G.v{0n}},
    Gr.G.s{Gr.G.k{4294967295}, Gr.G.s{Gr.G.v{0n}, Gr.G.k{1}}}, {==})

def u32.sub.wrap.eq(+k: U32, +a: U32) -> {U32.sub(k, a) == U32.sub(4294967295, U32.sub(U32.sub(a, 1), k)) : U32}:
  Gr.eq([], [k, a],
    Gr.G.s{Gr.G.v{0n}, Gr.G.v{1n}},
    Gr.G.s{Gr.G.k{4294967295}, Gr.G.s{Gr.G.s{Gr.G.v{1n}, Gr.G.k{1}}, Gr.G.v{0n}}}, {==})

def nat.lt.le.pred(k: Nat, a: Nat, ha: {Nat.is_le(1n, a) == True{} : Bool}, hk: {Nat.is_lt(k, a) == True{} : Bool}) ->
  {Nat.is_le(k, Nat.sub(a, 1n)) == True{} : Bool}:
  match a ha hk:
    case 0n ha0 _:
      K.ff({Nat.is_le(k, 0n) == True{} : Bool}, ha0)
    case 1n++p _ hk0:
      %Equal.sym(Nat, Nat.sub(p, 0n), p, K.sub.zero(p)) : {Nat.is_le(k, _) == True{} : Bool}
      K.lt.le(k, 1n+p, hk0)

def range.lo(+k: U32, +a: U32, +b: U32,
  +ha: {U32.is_le(1, a) == True{} : Bool},
  +hb: {U32.is_le(b, U32.sub(0, a)) == True{} : Bool},
  +hka: {U32.is_lt(k, a) == True{} : Bool}) ->
  {U32.is_lt(U32.sub(k, a), b) == False{} : Bool}:
  +ea1 = u32.sub.to_nat(a, 1, ha)
  +hka1_n : {Nat.is_le(U32.to_nat(k), U32.to_nat(U32.sub(a, 1))) == True{} : Bool} =
    (%Equal.sym(Nat, U32.to_nat(U32.sub(a, 1)), Nat.sub(U32.to_nat(a), 1n), ea1) : {Nat.is_le(U32.to_nat(k), _) == True{} : Bool};
     nat.lt.le.pred(U32.to_nat(k), U32.to_nat(a), Q.le.nat(1, a, ha), Q.lt.nat(k, a, hka)))
  +hka1 = nat.le.u32(k, U32.sub(a, 1), hka1_n)
  +ed_n : {Nat.is_le(U32.to_nat(U32.sub(U32.sub(a, 1), k)), U32.to_nat(U32.sub(a, 1))) == True{} : Bool} =
    (%Equal.sym(Nat, U32.to_nat(U32.sub(U32.sub(a, 1), k)), Nat.sub(U32.to_nat(U32.sub(a, 1)), U32.to_nat(k)), u32.sub.to_nat(U32.sub(a, 1), k, hka1)) :
      {Nat.is_le(_, U32.to_nat(U32.sub(a, 1))) == True{} : Bool};
     nat.sub.le.self(U32.to_nat(k), U32.to_nat(U32.sub(a, 1)), hka1_n))
  +h0a_le : {U32.is_le(U32.sub(0, a), U32.sub(k, a)) == True{} : Bool} =
    (%Equal.sym(U32, U32.sub(0, a), U32.sub(4294967295, U32.sub(a, 1)), u32.sub.zero.a(a)) : {U32.is_le(_, U32.sub(k, a)) == True{} : Bool};
     %Equal.sym(U32, U32.sub(k, a), U32.sub(4294967295, U32.sub(U32.sub(a, 1), k)), u32.sub.wrap.eq(k, a)) :
       {U32.is_le(U32.sub(4294967295, U32.sub(a, 1)), _) == True{} : Bool};
     nat.le.u32(U32.sub(4294967295, U32.sub(a, 1)), U32.sub(4294967295, U32.sub(U32.sub(a, 1), k)),
       (%Equal.sym(Nat, U32.to_nat(U32.sub(4294967295, U32.sub(a, 1))), Nat.sub(U32.to_nat(4294967295), U32.to_nat(U32.sub(a, 1))), u32.sub.to_nat(4294967295, U32.sub(a, 1), u32.le.max(U32.sub(a, 1)))) :
          {Nat.is_le(_, U32.to_nat(U32.sub(4294967295, U32.sub(U32.sub(a, 1), k)))) == True{} : Bool};
        %Equal.sym(Nat, U32.to_nat(U32.sub(4294967295, U32.sub(U32.sub(a, 1), k))), Nat.sub(U32.to_nat(4294967295), U32.to_nat(U32.sub(U32.sub(a, 1), k))), u32.sub.to_nat(4294967295, U32.sub(U32.sub(a, 1), k), u32.le.max(U32.sub(U32.sub(a, 1), k)))) :
          {Nat.is_le(Nat.sub(U32.to_nat(4294967295), U32.to_nat(U32.sub(a, 1))), _) == True{} : Bool};
        nat.sub.anti(U32.to_nat(U32.sub(U32.sub(a, 1), k)), U32.to_nat(U32.sub(a, 1)), U32.to_nat(4294967295), ed_n, Q.le.nat(U32.sub(a, 1), 4294967295, u32.le.max(U32.sub(a, 1)))))))
  Q.le.not(b, U32.sub(k, a), u32.le.trans(b, U32.sub(0, a), U32.sub(k, a), hb, h0a_le))

# Ma.Op.near simplification for y1 = 0 and y1 = 1
# -----------------------------------------------

def full.ne.lt(b: Bool) -> {Bool.not(Cmp.is_eq(Bool.pick(Cmp, b, EQ{}, LT{}))) == Cmp.is_lt(Bool.pick(Cmp, b, EQ{}, LT{})) : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def u32.ne.max.lt(x: U32) -> {U32.is_ne(x, 4294967295) == U32.is_lt(x, 4294967295) : Bool}:
  match x:
    case U32{+w}:
      %Equal.sym(Cmp, Word.cmp(32n, w, W.ones(32n)), Bool.pick(Cmp, N.full(32n, w), EQ{}, LT{}), Q.lt.ones(32n, w)) :
        {Bool.not(Cmp.is_eq(_)) == Cmp.is_lt(_) : Bool}
      full.ne.lt(N.full(32n, w))

def u32.lt.zero(+x: U32) -> {U32.is_lt(x, 0) == False{} : Bool}:
  Q.le.not(0, x, nat.le.u32(0, x, K.le.of_zero(U32.to_nat(x))))

def near.zero(+x1: U32, +x2: U32, +c: U32) ->
  {TestVal(Ma.Op.near{}, x1, x2, 0, c) == (U32.is_eq(x2, c) && U32.is_lt(x1, 4294967295)) : Bool}:
  %Equal.sym(Bool, U32.is_lt(x1, 0), False{}, u32.lt.zero(x1)) :
    {(U32.is_eq(U32.sub(U32.sub(x2, c), Me.Bit(_)), 0) && U32.is_ne(U32.sub(x1, 0), 4294967295)) == (U32.is_eq(x2, c) && U32.is_lt(x1, 4294967295)) : Bool}
  %Equal.sym(U32, U32.sub(U32.sub(x2, c), 0), U32.sub(x2, c), H.u32.sub.zero(U32.sub(x2, c))) :
    {(U32.is_eq(_, 0) && U32.is_ne(U32.sub(x1, 0), 4294967295)) == (U32.is_eq(x2, c) && U32.is_lt(x1, 4294967295)) : Bool}
  %Equal.sym(U32, U32.sub(x1, 0), x1, H.u32.sub.zero(x1)) :
    {(U32.is_eq(U32.sub(x2, c), 0) && U32.is_ne(_, 4294967295)) == (U32.is_eq(x2, c) && U32.is_lt(x1, 4294967295)) : Bool}
  %Equal.sym(Bool, U32.is_eq(U32.sub(x2, c), 0), U32.is_eq(x2, c), sub.eq.zero(x2, c)) :
    {(_ && U32.is_ne(x1, 4294967295)) == (U32.is_eq(x2, c) && U32.is_lt(x1, 4294967295)) : Bool}
  %Equal.sym(Bool, U32.is_ne(x1, 4294967295), U32.is_lt(x1, 4294967295), u32.ne.max.lt(x1)) :
    {(U32.is_eq(x2, c) && _) == (U32.is_eq(x2, c) && U32.is_lt(x1, 4294967295)) : Bool}
  {==}

def sub1.eq.max(+x1: U32, h: {U32.is_eq(U32.sub(x1, 1), 4294967295) == True{} : Bool}) -> {x1 == 0 : U32}:
  +e1 = Q.eq.of(U32.sub(x1, 1), 4294967295, h)
  Equal.trans(U32, x1, U32.add(U32.sub(x1, 1), 1), 0,
    Gr.eq([], [x1], Gr.G.v{0n}, Gr.G.a{Gr.G.s{Gr.G.v{0n}, Gr.G.k{1}}, Gr.G.k{1}}, {==}),
    Equal.cong(U32, U32, v => U32.add(v, 1), U32.sub(x1, 1), 4294967295, e1))

def sub1.ne.max.if(b: Bool, +x1: U32, h: {U32.is_eq(x1, 0) == False{} : Bool}, e: {U32.is_eq(U32.sub(x1, 1), 4294967295) == b : Bool}) -> {Bool.not(b) == True{} : Bool}:
  match b e:
    case False{} _:
      {==}
    case True{} e0:
      +ex = sub1.eq.max(x1, e0)
      K.ft({False{} == True{} : Bool}, (%ex : {U32.is_eq(_, 0) == False{} : Bool}; h))

def sub1.ne.max(+x1: U32, h: {U32.is_eq(x1, 0) == False{} : Bool}) -> {U32.is_ne(U32.sub(x1, 1), 4294967295) == True{} : Bool}:
  sub1.ne.max.if(U32.is_eq(U32.sub(x1, 1), 4294967295), x1, h, {==})

def near.one.if(b: Bool, +x1: U32, +x2: U32, +c: U32, +e: {U32.is_eq(x1, 0) == b : Bool}) ->
  {TestVal(Ma.Op.near{}, x1, x2, 1, c) == (U32.is_eq(x2, c) && Bool.not(b)) : Bool}:
  match b e:
    case True{} e0:
      +ex = Q.eq.of(x1, 0, e0)
      %Equal.sym(U32, x1, 0, ex) :
        {(U32.is_eq(U32.sub(U32.sub(x2, c), Me.Bit(U32.is_lt(_, 1))), 0) && U32.is_ne(U32.sub(_, 1), 4294967295)) == (U32.is_eq(x2, c) && Bool.not(True{})) : Bool}
      Equal.trans(Bool, U32.is_eq(U32.sub(U32.sub(x2, c), 1), 0) && False{}, False{}, U32.is_eq(x2, c) && False{},
        K.and.f(U32.is_eq(U32.sub(U32.sub(x2, c), 1), 0)),
        Equal.sym(Bool, U32.is_eq(x2, c) && False{}, False{}, K.and.f(U32.is_eq(x2, c))))
    case False{} +e0:
      +hlt = Equal.trans(Bool, U32.is_lt(x1, 1), U32.is_eq(x1, 0), False{}, u32.lt.one.eq(x1), e0)
      %Equal.sym(Bool, U32.is_lt(x1, 1), False{}, hlt) :
        {(U32.is_eq(U32.sub(U32.sub(x2, c), Me.Bit(_)), 0) && U32.is_ne(U32.sub(x1, 1), 4294967295)) == (U32.is_eq(x2, c) && True{}) : Bool}
      %Equal.sym(U32, U32.sub(U32.sub(x2, c), 0), U32.sub(x2, c), H.u32.sub.zero(U32.sub(x2, c))) :
        {(U32.is_eq(_, 0) && U32.is_ne(U32.sub(x1, 1), 4294967295)) == (U32.is_eq(x2, c) && True{}) : Bool}
      %Equal.sym(Bool, U32.is_eq(U32.sub(x2, c), 0), U32.is_eq(x2, c), sub.eq.zero(x2, c)) :
        {(_ && U32.is_ne(U32.sub(x1, 1), 4294967295)) == (U32.is_eq(x2, c) && True{}) : Bool}
      %Equal.sym(Bool, U32.is_ne(U32.sub(x1, 1), 4294967295), True{}, sub1.ne.max(x1, e0)) :
        {(U32.is_eq(x2, c) && _) == (U32.is_eq(x2, c) && True{}) : Bool}
      {==}

def near.one(+x1: U32, +x2: U32, +c: U32) ->
  {TestVal(Ma.Op.near{}, x1, x2, 1, c) == (U32.is_eq(x2, c) && U32.is_ne(x1, 0)) : Bool}:
  near.one.if(U32.is_eq(x1, 0), x1, x2, c, {==})

# Bit-0 mask for Test.bits: U32.and(k, 33554430) == 64 <-> k == 64 || k == 65
# --------------------------------------------------------------------------

def fin.eq.same(c: Cmp) -> {Cmp.is_eq(Word.cmp.fin(False{}, False{}, c)) == Cmp.is_eq(Word.cmp.fin(True{}, True{}, c)) : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def fin.eq.ft(c: Cmp) -> {Cmp.is_eq(Word.cmp.fin(False{}, True{}, c)) == False{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def fin.eq.tf(c: Cmp) -> {Cmp.is_eq(Word.cmp.fin(True{}, False{}, c)) == False{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def bool.bit.mask(+w: Word(24n)) ->
  {U32.is_eq(U32.and(U32{Pad25(WCon{False{}, w})}, 33554430), 64) == U32.is_eq(U32{Pad25(WCon{False{}, w})}, 64) : Bool}:
  +m : Word(25n) = WCon{False{}, W.ones(24n)}
  %Equal.sym(U32, U32.and(U32{Pad25(WCon{False{}, w})}, U32{Pad25(m)}), U32{Pad25(Word.and(25n, WCon{False{}, w}, m))}, and.pad25(WCon{False{}, w}, m)) :
    {U32.is_eq(_, 64) == U32.is_eq(U32{Pad25(WCon{False{}, w})}, 64) : Bool}
  %Equal.sym(Word(24n), Word.and(24n, w, W.ones(24n)), w, W.and.ones(24n, w)) :
    {U32.is_eq(U32{Pad25(WCon{False{}, _})}, 64) == U32.is_eq(U32{Pad25(WCon{False{}, w})}, 64) : Bool}
  {==}

def bool.bit.mask1(+w: Word(24n)) ->
  {U32.is_eq(U32.and(U32{Pad25(WCon{True{}, w})}, 33554430), 64) == U32.is_eq(U32{Pad25(WCon{True{}, w})}, 65) : Bool}:
  +m : Word(25n) = WCon{False{}, W.ones(24n)}
  +k64 : Word(24n) = WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, Word.zero(18n)}}}}}}
  %Equal.sym(U32, U32.and(U32{Pad25(WCon{True{}, w})}, U32{Pad25(m)}), U32{Pad25(Word.and(25n, WCon{True{}, w}, m))}, and.pad25(WCon{True{}, w}, m)) :
    {U32.is_eq(_, 64) == U32.is_eq(U32{Pad25(WCon{True{}, w})}, 65) : Bool}
  %Equal.sym(Word(24n), Word.and(24n, w, W.ones(24n)), w, W.and.ones(24n, w)) :
    {U32.is_eq(U32{Pad25(WCon{False{}, _})}, 64) == U32.is_eq(U32{Pad25(WCon{True{}, w})}, 65) : Bool}
  %Equal.sym(Bool, U32.is_eq(U32{Pad25(WCon{False{}, w})}, U32{Pad25(WCon{False{}, k64})}), Cmp.is_eq(Word.cmp(25n, WCon{False{}, w}, WCon{False{}, k64})),
    eq.pad25(WCon{False{}, w}, WCon{False{}, k64})) :
    {_ == U32.is_eq(U32{Pad25(WCon{True{}, w})}, 65) : Bool}
  %Equal.sym(Bool, U32.is_eq(U32{Pad25(WCon{True{}, w})}, U32{Pad25(WCon{True{}, k64})}), Cmp.is_eq(Word.cmp(25n, WCon{True{}, w}, WCon{True{}, k64})),
    eq.pad25(WCon{True{}, w}, WCon{True{}, k64})) :
    {Cmp.is_eq(Word.cmp(25n, WCon{False{}, w}, WCon{False{}, k64})) == _ : Bool}
  fin.eq.same(Word.cmp(24n, w, k64))

def bool.bit.ne0(+w: Word(24n)) -> {U32.is_eq(U32{Pad25(WCon{False{}, w})}, 65) == False{} : Bool}:
  +k64 : Word(24n) = WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, Word.zero(18n)}}}}}}
  %Equal.sym(Bool, U32.is_eq(U32{Pad25(WCon{False{}, w})}, U32{Pad25(WCon{True{}, k64})}), Cmp.is_eq(Word.cmp(25n, WCon{False{}, w}, WCon{True{}, k64})),
    eq.pad25(WCon{False{}, w}, WCon{True{}, k64})) : {_ == False{} : Bool}
  fin.eq.ft(Word.cmp(24n, w, k64))

def bool.bit.ne1(+w: Word(24n)) -> {U32.is_eq(U32{Pad25(WCon{True{}, w})}, 64) == False{} : Bool}:
  +k64 : Word(24n) = WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, Word.zero(18n)}}}}}}
  %Equal.sym(Bool, U32.is_eq(U32{Pad25(WCon{True{}, w})}, U32{Pad25(WCon{False{}, k64})}), Cmp.is_eq(Word.cmp(25n, WCon{True{}, w}, WCon{False{}, k64})),
    eq.pad25(WCon{True{}, w}, WCon{False{}, k64})) : {_ == False{} : Bool}
  fin.eq.tf(Word.cmp(24n, w, k64))

def kind.bool.mask.of(wk: Word(25n)) ->
  {U32.is_eq(U32.and(U32{Pad25(wk)}, 33554430), 64) == (U32.is_eq(U32{Pad25(wk)}, 64) || U32.is_eq(U32{Pad25(wk)}, 65)) : Bool}:
  match wk:
    case WCon{False{}, +t}:
      %Equal.sym(Bool, U32.is_eq(U32{Pad25(WCon{False{}, t})}, 65), False{}, bool.bit.ne0(t)) :
        {U32.is_eq(U32.and(U32{Pad25(WCon{False{}, t})}, 33554430), 64) == (U32.is_eq(U32{Pad25(WCon{False{}, t})}, 64) || _) : Bool}
      Equal.trans(Bool, U32.is_eq(U32.and(U32{Pad25(WCon{False{}, t})}, 33554430), 64), U32.is_eq(U32{Pad25(WCon{False{}, t})}, 64),
        U32.is_eq(U32{Pad25(WCon{False{}, t})}, 64) || False{},
        bool.bit.mask(t), Equal.sym(Bool, U32.is_eq(U32{Pad25(WCon{False{}, t})}, 64) || False{}, U32.is_eq(U32{Pad25(WCon{False{}, t})}, 64), K.or.f(U32.is_eq(U32{Pad25(WCon{False{}, t})}, 64))))
    case WCon{True{}, +t}:
      %Equal.sym(Bool, U32.is_eq(U32{Pad25(WCon{True{}, t})}, 64), False{}, bool.bit.ne1(t)) :
        {U32.is_eq(U32.and(U32{Pad25(WCon{True{}, t})}, 33554430), 64) == (_ || U32.is_eq(U32{Pad25(WCon{True{}, t})}, 65)) : Bool}
      bool.bit.mask1(t)

def kind.bool.mask(+k: U32, +hk: {N.fits(25n, U32.to_nat(k)) == True{} : Bool}) ->
  {U32.is_eq(U32.and(k, 33554430), 64) == (U32.is_eq(k, 64) || U32.is_eq(k, 65)) : Bool}:
  +wk = N.from(25n, U32.to_nat(k))
  %Equal.sym(U32, k, U32{Pad25(wk)}, u32.pad25(k, hk)) : {U32.is_eq(U32.and(_, 33554430), 64) == (U32.is_eq(_, 64) || U32.is_eq(_, 65)) : Bool}
  kind.bool.mask.of(wk)

# Label equality under LabelsInj
# ------------------------------

def label.eq.ne(c: Bool, +ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +j: Re.Bs(), +k: Re.Bs(), +xj: U32, +xk: U32,
  hinj: LabelsInj(Re.Nums{ps, ls}),
  gj: {Nm.Trie.get(U32, j, ls) == Some{xj} : Maybe<&2, U32>},
  gk: {Nm.Trie.get(U32, k, ls) == Some{xk} : Maybe<&2, U32>},
  eb: {Sd.Name.is_eq(j, k) == False{} : Bool},
  ec: {U32.is_eq(xj, xk) == c : Bool}) -> {c == False{} : Bool}:
  match c ec:
    case False{} _:
      {==}
    case True{} ec0:
      +ex = Q.eq.of(xj, xk, ec0)
      +ejk = hinj(j)(k)(xk)((%ex : {Nm.Trie.get(U32, j, ls) == Some{_} : Maybe<&2, U32>}; gj))(gk)
      K.ft({True{} == False{} : Bool},
        Equal.trans(Bool, True{}, Sd.Name.is_eq(k, k), False{},
          Equal.sym(Bool, Sd.Name.is_eq(k, k), True{}, Nmp.name.refl(k)),
          (%ejk : {Sd.Name.is_eq(_, k) == False{} : Bool}; eb)))

def label.eq.if(b: Bool, +ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +j: Re.Bs(), +k: Re.Bs(), +xj: U32, +xk: U32,
  hinj: LabelsInj(Re.Nums{ps, ls}),
  gj: {Nm.Trie.get(U32, j, ls) == Some{xj} : Maybe<&2, U32>},
  gk: {Nm.Trie.get(U32, k, ls) == Some{xk} : Maybe<&2, U32>},
  eb: {Sd.Name.is_eq(j, k) == b : Bool}) -> {U32.is_eq(xj, xk) == b : Bool}:
  match b eb:
    case True{} eb0:
      +ejk = Nmp.name.eq(j, k, eb0)
      +ex = K.some.inj(U32, xj, xk, Equal.trans(Maybe<&2, U32>, Some{xj}, Nm.Trie.get(U32, k, ls), Some{xk},
        Equal.sym(Maybe<&2, U32>, Nm.Trie.get(U32, k, ls), Some{xj}, (%ejk : {Nm.Trie.get(U32, _, ls) == Some{xj} : Maybe<&2, U32>}; gj)), gk))
      %Equal.sym(U32, xj, xk, ex) : {U32.is_eq(_, xk) == True{} : Bool}
      Q.eq.same(xk)
    case False{} eb0:
      label.eq.ne(U32.is_eq(xj, xk), ps, ls, j, k, xj, xk, hinj, gj, gk, eb0, {==})

def label.eq(n: Re.Nums, +j: Re.Bs(), +k: Re.Bs(), +xj: U32, +xk: U32,
  hinj: LabelsInj(n), hj: Re.Label.at(n, j, xj), hk: Re.Label.at(n, k, xk)) ->
  {U32.is_eq(xj, xk) == Sd.Name.is_eq(j, k) : Bool}:
  match n hinj hj hk:
    case Re.Nums{+ps, +ls} hinj0 Tuple{+gj, _} Tuple{+gk, _}:
      label.eq.if(Sd.Name.is_eq(j, k), ps, ls, j, k, xj, xk, hinj0, gj, gk, {==})

# Specification of Nt.Special.of
# ------------------------------

def SpecialIs(s: Nt.Special, +k: Re.Bs()) -> Data:
  match s:
    case Nt.Special.zero{}:
      {k == Nt.Name.zero() : Re.Bs()}
    case Nt.Special.succ{}:
      {k == Nt.Name.succ() : Re.Bs()}
    case Nt.Special.wnil{}:
      {k == Pg.Program.name.wnil() : Re.Bs()}
    case Nt.Special.wcon{}:
      {k == Pg.Program.name.wcon() : Re.Bs()}
    case Nt.Special.u32{}:
      {k == Nt.Name.u32() : Re.Bs()}
    case Nt.Special.none{}:
      K.P2({Sd.Name.is_eq(k, Nt.Name.zero()) == False{} : Bool},
        K.P2({Sd.Name.is_eq(k, Nt.Name.succ()) == False{} : Bool},
          K.P2({Sd.Name.is_eq(k, Pg.Program.name.wnil()) == False{} : Bool},
            K.P2({Sd.Name.is_eq(k, Pg.Program.name.wcon()) == False{} : Bool},
              {Sd.Name.is_eq(k, Nt.Name.u32()) == False{} : Bool}))))

def may.false.ne(+k: Re.Bs(), +t: Re.Bs(), hm: {Nt.Special.may(k) == False{} : Bool}, ht: {Nt.Special.may(t) == True{} : Bool}) ->
  {Sd.Name.is_eq(k, t) == False{} : Bool}:
  Nmp.name.ne(k, t, ek => K.ff(Empty, Equal.trans(Bool, False{}, Nt.Special.may(t), True{},
    (%ek : {False{} == Nt.Special.may(_) : Bool}; Equal.sym(Bool, Nt.Special.may(k), False{}, hm)), ht)))

def same.false(+k: Re.Bs(), +t: Re.Bs(), e: {Nm.Name.same(k, t) == False{} : Bool}) -> {Sd.Name.is_eq(k, t) == False{} : Bool}:
  Equal.trans(Bool, Sd.Name.is_eq(k, t), Nm.Name.same(k, t), False{},
    Equal.sym(Bool, Nm.Name.same(k, t), Sd.Name.is_eq(k, t), Nmp.same.is(k, t)), e)

def special.pick4(b4: Bool, +k: Re.Bs(),
  f0: {Sd.Name.is_eq(k, Nt.Name.zero()) == False{} : Bool},
  f1: {Sd.Name.is_eq(k, Nt.Name.succ()) == False{} : Bool},
  f2: {Sd.Name.is_eq(k, Pg.Program.name.wnil()) == False{} : Bool},
  f3: {Sd.Name.is_eq(k, Pg.Program.name.wcon()) == False{} : Bool},
  e4: {Nm.Name.same(k, Nt.Name.u32()) == b4 : Bool}) ->
  SpecialIs(Nt.Special.if(b4, Nt.Special.u32{}, u => Nt.Special.none{}), k):
  match b4 e4:
    case True{} e40:
      Nmp.same.eq(k, Nt.Name.u32(), e40)
    case False{} e40:
      (f0, (f1, (f2, (f3, same.false(k, Nt.Name.u32(), e40)))))

def special.pick3(b3: Bool, +k: Re.Bs(),
  f0: {Sd.Name.is_eq(k, Nt.Name.zero()) == False{} : Bool},
  f1: {Sd.Name.is_eq(k, Nt.Name.succ()) == False{} : Bool},
  f2: {Sd.Name.is_eq(k, Pg.Program.name.wnil()) == False{} : Bool},
  e3: {Nm.Name.same(k, Pg.Program.name.wcon()) == b3 : Bool}) ->
  SpecialIs(Nt.Special.if(b3, Nt.Special.wcon{}, u => Nt.Special.if(Nm.Name.same(k, Nt.Name.u32()), Nt.Special.u32{}, u2 => Nt.Special.none{})), k):
  match b3 e3:
    case True{} e30:
      Nmp.same.eq(k, Pg.Program.name.wcon(), e30)
    case False{} e30:
      special.pick4(Nm.Name.same(k, Nt.Name.u32()), k, f0, f1, f2, same.false(k, Pg.Program.name.wcon(), e30), {==})

def special.pick2(b2: Bool, +k: Re.Bs(),
  f0: {Sd.Name.is_eq(k, Nt.Name.zero()) == False{} : Bool},
  f1: {Sd.Name.is_eq(k, Nt.Name.succ()) == False{} : Bool},
  e2: {Nm.Name.same(k, Pg.Program.name.wnil()) == b2 : Bool}) ->
  SpecialIs(Nt.Special.if(b2, Nt.Special.wnil{}, u => Nt.Special.if(Nm.Name.same(k, Pg.Program.name.wcon()), Nt.Special.wcon{}, u2 => Nt.Special.if(Nm.Name.same(k, Nt.Name.u32()), Nt.Special.u32{}, u3 => Nt.Special.none{}))), k):
  match b2 e2:
    case True{} e20:
      Nmp.same.eq(k, Pg.Program.name.wnil(), e20)
    case False{} e20:
      special.pick3(Nm.Name.same(k, Pg.Program.name.wcon()), k, f0, f1, same.false(k, Pg.Program.name.wnil(), e20), {==})

def special.pick1(b1: Bool, +k: Re.Bs(),
  f0: {Sd.Name.is_eq(k, Nt.Name.zero()) == False{} : Bool},
  e1: {Nm.Name.same(k, Nt.Name.succ()) == b1 : Bool}) ->
  SpecialIs(Nt.Special.if(b1, Nt.Special.succ{}, u => Nt.Special.if(Nm.Name.same(k, Pg.Program.name.wnil()), Nt.Special.wnil{}, u2 => Nt.Special.if(Nm.Name.same(k, Pg.Program.name.wcon()), Nt.Special.wcon{}, u3 => Nt.Special.if(Nm.Name.same(k, Nt.Name.u32()), Nt.Special.u32{}, u4 => Nt.Special.none{})))), k):
  match b1 e1:
    case True{} e10:
      Nmp.same.eq(k, Nt.Name.succ(), e10)
    case False{} e10:
      special.pick2(Nm.Name.same(k, Pg.Program.name.wnil()), k, f0, same.false(k, Nt.Name.succ(), e10), {==})

def special.pick0(b0: Bool, +k: Re.Bs(), e0: {Nm.Name.same(k, Nt.Name.zero()) == b0 : Bool}) ->
  SpecialIs(Nt.Special.if(b0, Nt.Special.zero{}, u => Nt.Special.if(Nm.Name.same(k, Nt.Name.succ()), Nt.Special.succ{}, u2 => Nt.Special.if(Nm.Name.same(k, Pg.Program.name.wnil()), Nt.Special.wnil{}, u3 => Nt.Special.if(Nm.Name.same(k, Pg.Program.name.wcon()), Nt.Special.wcon{}, u4 => Nt.Special.if(Nm.Name.same(k, Nt.Name.u32()), Nt.Special.u32{}, u5 => Nt.Special.none{}))))), k):
  match b0 e0:
    case True{} e00:
      Nmp.same.eq(k, Nt.Name.zero(), e00)
    case False{} e00:
      special.pick1(Nm.Name.same(k, Nt.Name.succ()), k, same.false(k, Nt.Name.zero(), e00), {==})

def special.pick.is(may: Bool, +k: Re.Bs(), +hm: {Nt.Special.may(k) == may : Bool}) -> SpecialIs(Nt.Special.pick(may, k), k):
  match may hm:
    case False{} +hm0:
      (may.false.ne(k, Nt.Name.zero(), hm0, {==}),
       (may.false.ne(k, Nt.Name.succ(), hm0, {==}),
        (may.false.ne(k, Pg.Program.name.wnil(), hm0, {==}),
         (may.false.ne(k, Pg.Program.name.wcon(), hm0, {==}),
          may.false.ne(k, Nt.Name.u32(), hm0, {==})))))
    case True{} _:
      special.pick0(Nm.Name.same(k, Nt.Name.zero()), k, {==})

def special.of.is(+k: Re.Bs()) -> SpecialIs(Nt.Special.of(k), k):
  special.pick.is(Nt.Special.may(k), k, {==})

# RefOk rewrite helpers
# ---------------------

def ref.ok.lx(+n: Re.Nums, +rx: Cd.Ref, +ry: Cd.Ref, +x1: U32, +x2: U32, +y1: U32, +y2: U32, h: RefOk(n, rx, ry, x1, x2, y1, y2)) ->
  {Ref.lo(n, rx, x1, y1, rx) == x1 : U32}:
  (a, _) = h
  a

def ref.ok.hx(+n: Re.Nums, +rx: Cd.Ref, +ry: Cd.Ref, +x1: U32, +x2: U32, +y1: U32, +y2: U32, h: RefOk(n, rx, ry, x1, x2, y1, y2)) ->
  {Ref.hi(n, rx, x2, y2, rx) == x2 : U32}:
  (_, h1) = h
  (b, _) = h1
  b

def ref.ok.ly(+n: Re.Nums, +rx: Cd.Ref, +ry: Cd.Ref, +x1: U32, +x2: U32, +y1: U32, +y2: U32, h: RefOk(n, rx, ry, x1, x2, y1, y2)) ->
  {Ref.lo(n, rx, x1, y1, ry) == y1 : U32}:
  (_, h1) = h
  (_, h2) = h1
  (c, _) = h2
  c

def ref.ok.hy(+n: Re.Nums, +rx: Cd.Ref, +ry: Cd.Ref, +x1: U32, +x2: U32, +y1: U32, +y2: U32, h: RefOk(n, rx, ry, x1, x2, y1, y2)) ->
  {Ref.hi(n, rx, x2, y2, ry) == y2 : U32}:
  (_, h1) = h
  (_, h2) = h1
  (_, d) = h2
  d

def val.xy(+o: Ma.Op, +n: Re.Nums, +rx: Cd.Ref, +ry: Cd.Ref, +x1: U32, +x2: U32, +y1: U32, +y2: U32,
  +hr: RefOk(n, rx, ry, x1, x2, y1, y2)) ->
  {TestVal(o, Ref.lo(n, rx, x1, y1, rx), Ref.hi(n, rx, x2, y2, rx), Ref.lo(n, rx, x1, y1, ry), Ref.hi(n, rx, x2, y2, ry)) == TestVal(o, x1, x2, y1, y2) : Bool}:
  %Equal.sym(U32, Ref.lo(n, rx, x1, y1, rx), x1, ref.ok.lx(n, rx, ry, x1, x2, y1, y2, hr)) : {TestVal(o, _, Ref.hi(n, rx, x2, y2, rx), Ref.lo(n, rx, x1, y1, ry), Ref.hi(n, rx, x2, y2, ry)) == TestVal(o, x1, x2, y1, y2) : Bool}
  %Equal.sym(U32, Ref.hi(n, rx, x2, y2, rx), x2, ref.ok.hx(n, rx, ry, x1, x2, y1, y2, hr)) : {TestVal(o, x1, _, Ref.lo(n, rx, x1, y1, ry), Ref.hi(n, rx, x2, y2, ry)) == TestVal(o, x1, x2, y1, y2) : Bool}
  %Equal.sym(U32, Ref.lo(n, rx, x1, y1, ry), y1, ref.ok.ly(n, rx, ry, x1, x2, y1, y2, hr)) : {TestVal(o, x1, x2, _, Ref.hi(n, rx, x2, y2, ry)) == TestVal(o, x1, x2, y1, y2) : Bool}
  %Equal.sym(U32, Ref.hi(n, rx, x2, y2, ry), y2, ref.ok.hy(n, rx, ry, x1, x2, y1, y2, hr)) : {TestVal(o, x1, x2, y1, _) == TestVal(o, x1, x2, y1, y2) : Bool}
  {==}

def val.xk(+o: Ma.Op, +n: Re.Nums, +rx: Cd.Ref, +ry: Cd.Ref, +x1: U32, +x2: U32, +y1: U32, +y2: U32,
  +l: Cd.Word32, +h: Cd.Word32, +hr: RefOk(n, rx, ry, x1, x2, y1, y2)) ->
  {TestVal(o, Ref.lo(n, rx, x1, y1, rx), Ref.hi(n, rx, x2, y2, rx), Ref.lo(n, rx, x1, y1, Cd.Ref.const{l, h}), Ref.hi(n, rx, x2, y2, Cd.Ref.const{l, h})) == TestVal(o, x1, x2, Re.Number(n, l), Re.Number(n, h)) : Bool}:
  %Equal.sym(U32, Ref.lo(n, rx, x1, y1, rx), x1, ref.ok.lx(n, rx, ry, x1, x2, y1, y2, hr)) : {TestVal(o, _, Ref.hi(n, rx, x2, y2, rx), Re.Number(n, l), Re.Number(n, h)) == TestVal(o, x1, x2, Re.Number(n, l), Re.Number(n, h)) : Bool}
  %Equal.sym(U32, Ref.hi(n, rx, x2, y2, rx), x2, ref.ok.hx(n, rx, ry, x1, x2, y1, y2, hr)) : {TestVal(o, x1, _, Re.Number(n, l), Re.Number(n, h)) == TestVal(o, x1, x2, Re.Number(n, l), Re.Number(n, h)) : Bool}
  {==}

def val.yk(+o: Ma.Op, +n: Re.Nums, +rx: Cd.Ref, +ry: Cd.Ref, +x1: U32, +x2: U32, +y1: U32, +y2: U32,
  +l: Cd.Word32, +h: Cd.Word32, +hr: RefOk(n, rx, ry, x1, x2, y1, y2)) ->
  {TestVal(o, Ref.lo(n, rx, x1, y1, ry), Ref.hi(n, rx, x2, y2, ry), Ref.lo(n, rx, x1, y1, Cd.Ref.const{l, h}), Ref.hi(n, rx, x2, y2, Cd.Ref.const{l, h})) == TestVal(o, y1, y2, Re.Number(n, l), Re.Number(n, h)) : Bool}:
  %Equal.sym(U32, Ref.lo(n, rx, x1, y1, ry), y1, ref.ok.ly(n, rx, ry, x1, x2, y1, y2, hr)) : {TestVal(o, _, Ref.hi(n, rx, x2, y2, ry), Re.Number(n, l), Re.Number(n, h)) == TestVal(o, y1, y2, Re.Number(n, l), Re.Number(n, h)) : Bool}
  %Equal.sym(U32, Ref.hi(n, rx, x2, y2, ry), y2, ref.ok.hy(n, rx, ry, x1, x2, y1, y2, hr)) : {TestVal(o, y1, _, Re.Number(n, l), Re.Number(n, h)) == TestVal(o, y1, y2, Re.Number(n, l), Re.Number(n, h)) : Bool}
  {==}

def step1.xy(+o: Ma.Op, +n: Re.Nums, +rx: Cd.Ref, +ry: Cd.Ref, +x1: U32, +x2: U32, +y1: U32, +y2: U32,
  +hr: RefOk(n, rx, ry, x1, x2, y1, y2)) ->
  {StepsResult(n, rx, x1, x2, y1, y2, [Cd.Step.need{o, rx, ry}]) == TestVal(o, x1, x2, y1, y2) : Bool}:
  Equal.trans(Bool,
    TestVal(o, Ref.lo(n, rx, x1, y1, rx), Ref.hi(n, rx, x2, y2, rx), Ref.lo(n, rx, x1, y1, ry), Ref.hi(n, rx, x2, y2, ry)) && True{},
    TestVal(o, Ref.lo(n, rx, x1, y1, rx), Ref.hi(n, rx, x2, y2, rx), Ref.lo(n, rx, x1, y1, ry), Ref.hi(n, rx, x2, y2, ry)),
    TestVal(o, x1, x2, y1, y2),
    K.and.t(TestVal(o, Ref.lo(n, rx, x1, y1, rx), Ref.hi(n, rx, x2, y2, rx), Ref.lo(n, rx, x1, y1, ry), Ref.hi(n, rx, x2, y2, ry))),
    val.xy(o, n, rx, ry, x1, x2, y1, y2, hr))

def step1.xk(+o: Ma.Op, +n: Re.Nums, +rx: Cd.Ref, +ry: Cd.Ref, +x1: U32, +x2: U32, +y1: U32, +y2: U32,
  +l: Cd.Word32, +h: Cd.Word32, +hr: RefOk(n, rx, ry, x1, x2, y1, y2)) ->
  {StepsResult(n, rx, x1, x2, y1, y2, [Cd.Step.need{o, rx, Cd.Ref.const{l, h}}]) == TestVal(o, x1, x2, Re.Number(n, l), Re.Number(n, h)) : Bool}:
  Equal.trans(Bool,
    TestVal(o, Ref.lo(n, rx, x1, y1, rx), Ref.hi(n, rx, x2, y2, rx), Re.Number(n, l), Re.Number(n, h)) && True{},
    TestVal(o, Ref.lo(n, rx, x1, y1, rx), Ref.hi(n, rx, x2, y2, rx), Re.Number(n, l), Re.Number(n, h)),
    TestVal(o, x1, x2, Re.Number(n, l), Re.Number(n, h)),
    K.and.t(TestVal(o, Ref.lo(n, rx, x1, y1, rx), Ref.hi(n, rx, x2, y2, rx), Re.Number(n, l), Re.Number(n, h))),
    val.xk(o, n, rx, ry, x1, x2, y1, y2, l, h, hr))

# Re.Number evaluation for registered labels
# ------------------------------------------

def num.label(n: Re.Nums, +k: Re.Bs(), +xk: U32, hl: Re.Label.at(n, k, xk)) ->
  {Re.Number(n, Cd.Word32.label{k}) == xk : U32}:
  match n hl:
    case Re.Nums{_, +ls} Tuple{eg, _}:
      Equal.cong(Maybe<&2, U32>, U32, m => Lk.Found(m), Nm.Trie.get(U32, k, ls), Some{xk}, eg)

def num.k(n: Re.Nums, +v: U32) -> {Re.Number(n, Cd.Word32.k{v}) == v : U32}:
  match n:
    case Re.Nums{_, _}:
      {==}

def num.high(n: Re.Nums, +k: Re.Bs(), +xk: U32, +fl: U32, hl: Re.Label.at(n, k, xk)) ->
  {Re.Number(n, Cd.Word32.high{k, fl}) == Wo.High(xk, fl) : U32}:
  match n hl:
    case Re.Nums{_, +ls} Tuple{eg, _}:
      Equal.cong(Maybe<&2, U32>, U32, m => U32.or(U32.shln(Lk.Found(m), 7n), fl), Nm.Trie.get(U32, k, ls), Some{xk}, eg)

def val.xkk(+o: Ma.Op, +n: Re.Nums, +rx: Cd.Ref, +ry: Cd.Ref, +x1: U32, +x2: U32, +y1: U32, +y2: U32,
  +k1: U32, +k2: U32, +hr: RefOk(n, rx, ry, x1, x2, y1, y2)) ->
  {TestVal(o, Ref.lo(n, rx, x1, y1, rx), Ref.hi(n, rx, x2, y2, rx), Re.Number(n, Cd.Word32.k{k1}), Re.Number(n, Cd.Word32.k{k2})) == TestVal(o, x1, x2, k1, k2) : Bool}:
  %Equal.sym(U32, Re.Number(n, Cd.Word32.k{k1}), k1, num.k(n, k1)) : {TestVal(o, Ref.lo(n, rx, x1, y1, rx), Ref.hi(n, rx, x2, y2, rx), _, Re.Number(n, Cd.Word32.k{k2})) == TestVal(o, x1, x2, k1, k2) : Bool}
  %Equal.sym(U32, Re.Number(n, Cd.Word32.k{k2}), k2, num.k(n, k2)) : {TestVal(o, Ref.lo(n, rx, x1, y1, rx), Ref.hi(n, rx, x2, y2, rx), k1, _) == TestVal(o, x1, x2, k1, k2) : Bool}
  %Equal.sym(U32, Ref.lo(n, rx, x1, y1, rx), x1, ref.ok.lx(n, rx, ry, x1, x2, y1, y2, hr)) : {TestVal(o, _, Ref.hi(n, rx, x2, y2, rx), k1, k2) == TestVal(o, x1, x2, k1, k2) : Bool}
  %Equal.sym(U32, Ref.hi(n, rx, x2, y2, rx), x2, ref.ok.hx(n, rx, ry, x1, x2, y1, y2, hr)) : {TestVal(o, x1, _, k1, k2) == TestVal(o, x1, x2, k1, k2) : Bool}
  {==}

def val.ykk(+o: Ma.Op, +n: Re.Nums, +rx: Cd.Ref, +ry: Cd.Ref, +x1: U32, +x2: U32, +y1: U32, +y2: U32,
  +k1: U32, +k2: U32, +hr: RefOk(n, rx, ry, x1, x2, y1, y2)) ->
  {TestVal(o, Ref.lo(n, rx, x1, y1, ry), Ref.hi(n, rx, x2, y2, ry), Re.Number(n, Cd.Word32.k{k1}), Re.Number(n, Cd.Word32.k{k2})) == TestVal(o, y1, y2, k1, k2) : Bool}:
  %Equal.sym(U32, Re.Number(n, Cd.Word32.k{k1}), k1, num.k(n, k1)) : {TestVal(o, Ref.lo(n, rx, x1, y1, ry), Ref.hi(n, rx, x2, y2, ry), _, Re.Number(n, Cd.Word32.k{k2})) == TestVal(o, y1, y2, k1, k2) : Bool}
  %Equal.sym(U32, Re.Number(n, Cd.Word32.k{k2}), k2, num.k(n, k2)) : {TestVal(o, Ref.lo(n, rx, x1, y1, ry), Ref.hi(n, rx, x2, y2, ry), k1, _) == TestVal(o, y1, y2, k1, k2) : Bool}
  %Equal.sym(U32, Ref.lo(n, rx, x1, y1, ry), y1, ref.ok.ly(n, rx, ry, x1, x2, y1, y2, hr)) : {TestVal(o, _, Ref.hi(n, rx, x2, y2, ry), k1, k2) == TestVal(o, y1, y2, k1, k2) : Bool}
  %Equal.sym(U32, Ref.hi(n, rx, x2, y2, ry), y2, ref.ok.hy(n, rx, ry, x1, x2, y1, y2, hr)) : {TestVal(o, y1, _, k1, k2) == TestVal(o, y1, y2, k1, k2) : Bool}
  {==}

def step1.xkk(+o: Ma.Op, +n: Re.Nums, +rx: Cd.Ref, +ry: Cd.Ref, +x1: U32, +x2: U32, +y1: U32, +y2: U32,
  +k1: U32, +k2: U32, +hr: RefOk(n, rx, ry, x1, x2, y1, y2)) ->
  {StepsResult(n, rx, x1, x2, y1, y2, [Cd.Step.need{o, rx, Cd.Ref.const{Cd.Word32.k{k1}, Cd.Word32.k{k2}}}]) == TestVal(o, x1, x2, k1, k2) : Bool}:
  Equal.trans(Bool,
    TestVal(o, Ref.lo(n, rx, x1, y1, rx), Ref.hi(n, rx, x2, y2, rx), Re.Number(n, Cd.Word32.k{k1}), Re.Number(n, Cd.Word32.k{k2})) && True{},
    TestVal(o, Ref.lo(n, rx, x1, y1, rx), Ref.hi(n, rx, x2, y2, rx), Re.Number(n, Cd.Word32.k{k1}), Re.Number(n, Cd.Word32.k{k2})),
    TestVal(o, x1, x2, k1, k2),
    K.and.t(TestVal(o, Ref.lo(n, rx, x1, y1, rx), Ref.hi(n, rx, x2, y2, rx), Re.Number(n, Cd.Word32.k{k1}), Re.Number(n, Cd.Word32.k{k2}))),
    val.xkk(o, n, rx, ry, x1, x2, y1, y2, k1, k2, hr))

def step1.xkw(+o: Ma.Op, +n: Re.Nums, +rx: Cd.Ref, +ry: Cd.Ref, +x1: U32, +x2: U32, +y1: U32, +y2: U32,
  +k1: U32, +w2: Cd.Word32, +hr: RefOk(n, rx, ry, x1, x2, y1, y2)) ->
  {StepsResult(n, rx, x1, x2, y1, y2, [Cd.Step.need{o, rx, Cd.Ref.const{Cd.Word32.k{k1}, w2}}]) == TestVal(o, x1, x2, k1, Re.Number(n, w2)) : Bool}:
  %num.k(n, k1) :
    {StepsResult(n, rx, x1, x2, y1, y2, [Cd.Step.need{o, rx, Cd.Ref.const{Cd.Word32.k{k1}, w2}}]) == TestVal(o, x1, x2, _, Re.Number(n, w2)) : Bool}
  step1.xk(o, n, rx, ry, x1, x2, y1, y2, Cd.Word32.k{k1}, w2, hr)

def step1.xwk(+o: Ma.Op, +n: Re.Nums, +rx: Cd.Ref, +ry: Cd.Ref, +x1: U32, +x2: U32, +y1: U32, +y2: U32,
  +w1: Cd.Word32, +k2: U32, +hr: RefOk(n, rx, ry, x1, x2, y1, y2)) ->
  {StepsResult(n, rx, x1, x2, y1, y2, [Cd.Step.need{o, rx, Cd.Ref.const{w1, Cd.Word32.k{k2}}}]) == TestVal(o, x1, x2, Re.Number(n, w1), k2) : Bool}:
  %num.k(n, k2) :
    {StepsResult(n, rx, x1, x2, y1, y2, [Cd.Step.need{o, rx, Cd.Ref.const{w1, Cd.Word32.k{k2}}}]) == TestVal(o, x1, x2, Re.Number(n, w1), _) : Bool}
  step1.xk(o, n, rx, ry, x1, x2, y1, y2, w1, Cd.Word32.k{k2}, hr)

# Nat.fits bridge and small Nat / Ptr.flags / Kind.word arithmetic
# ----------------------------------------------------------------

def nat.fits.eq(+m: Nat) -> {Nt.Nat.fits(m) == N.fits(32n, m) : Bool}:
  %Equal.sym(U32, U32.from_nat(m), U32{N.from(32n, m)}, N.u32.from(m)) : {Nat.is_eq(U32.to_nat(_), m) == N.fits(32n, m) : Bool}
  {==}

def bool.and.comm(a: Bool, b: Bool) -> {(a && b) == (b && a) : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def bool.not.not(a: Bool) -> {Bool.not(Bool.not(a)) == a : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def nat.lt16.fits(m: Nat, h: {Nat.is_lt(m, 16n) == True{} : Bool}) -> {N.fits(4n, m) == True{} : Bool}:
  match m h:
    case 0n _:
      {==}
    case 1n _:
      {==}
    case 2n _:
      {==}
    case 3n _:
      {==}
    case 4n _:
      {==}
    case 5n _:
      {==}
    case 6n _:
      {==}
    case 7n _:
      {==}
    case 8n _:
      {==}
    case 9n _:
      {==}
    case 10n _:
      {==}
    case 11n _:
      {==}
    case 12n _:
      {==}
    case 13n _:
      {==}
    case 14n _:
      {==}
    case 15n _:
      {==}
    case 16n h0:
      K.ff({N.fits(4n, 16n) == True{} : Bool}, h0)
    case 17n+p h0:
      K.ff({N.fits(4n, 17n+p) == True{} : Bool}, h0)

def Pad4(w: Word(4n)) -> Word(32n):
  W.cat(4n, 28n, w, Word.zero(28n))

def u32.pad4(+m: Nat, +hm: {N.fits(4n, m) == True{} : Bool}) -> {U32.from_nat(m) == U32{Pad4(N.from(4n, m))} : U32}:
  Equal.trans(U32, U32.from_nat(m), U32{N.from(32n, m)}, U32{Pad4(N.from(4n, m))}, N.u32.from(m),
    Equal.cong(Word(32n), U32, v => U32{v}, N.from(32n, m), Pad4(N.from(4n, m)),
      Equal.trans(Word(32n), N.from(32n, m), Sd.Word.pad(4n, 28n, N.from(4n, m)), Pad4(N.from(4n, m)),
        Equal.sym(Word(32n), Sd.Word.pad(4n, 28n, N.from(4n, m)), N.from(32n, m), N.pad(m, 4n, 28n, hm)),
        W.pad.cat(4n, 28n, N.from(4n, m)))))

def Flags7(w: Word(4n), d: Bool, u: Bool) -> Word(7n):
  W.cat(4n, 3n, w, WCon{d, WCon{True{}, WCon{u, WNil{}}}})

def cat4.to.pad7(w: Word(4n), d: Bool, u: Bool) ->
  {W.cat(4n, 28n, w, WCon{d, WCon{True{}, WCon{u, Word.zero(25n)}}}) == Pad7(Flags7(w, d, u)) : Word(32n)}:
  match w:
    case WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}:
      {==}

def ptr.flags.cat(d: Bool, u: Bool, w: Word(4n)) ->
  {U32.or(32, U32.or(Bool.pick(U32, d, 16, 0), U32.or(Bool.pick(U32, u, 64, 0), U32{Pad4(w)}))) == U32{Pad7(Flags7(w, d, u))} : U32}:
  match d u w:
    case False{} False{} WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}:
      {==}
    case False{} True{} WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}:
      {==}
    case True{} False{} WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}:
      {==}
    case True{} True{} WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}:
      {==}

def ptr.flags.eq(+d: Bool, +u: Bool, +m: Nat, +hm: {Nat.is_lt(m, 16n) == True{} : Bool}) ->
  {Cd.Ptr.flags(d, u, m) == U32{Pad7(Flags7(N.from(4n, m), d, u))} : U32}:
  +h4 = nat.lt16.fits(m, hm)
  %Equal.sym(U32, U32.from_nat(m), U32{Pad4(N.from(4n, m))}, u32.pad4(m, h4)) :
    {U32.or(32, U32.or(Bool.pick(U32, d, 16, 0), U32.or(Bool.pick(U32, u, 64, 0), _))) == U32{Pad7(Flags7(N.from(4n, m), d, u))} : U32}
  ptr.flags.cat(d, u, N.from(4n, m))

def pad7.fits(+w: Word(7n)) -> {N.fits(7n, U32.to_nat(U32{Pad7(w)})) == True{} : Bool}:
  %W.pad.cat(7n, 25n, w) : {N.fits(7n, N.to(32n, _)) == True{} : Bool}
  %Equal.sym(Nat, N.to(32n, Sd.Word.pad(7n, 25n, w)), N.to(7n, w), N.to.pad(7n, 25n, w)) : {N.fits(7n, _) == True{} : Bool}
  Do.fits.to(7n, w)

def ptr.flags.fits(+d: Bool, +u: Bool, +m: Nat, +hm: {Nat.is_lt(m, 16n) == True{} : Bool}) ->
  {N.fits(7n, U32.to_nat(Cd.Ptr.flags(d, u, m))) == True{} : Bool}:
  %Equal.sym(U32, Cd.Ptr.flags(d, u, m), U32{Pad7(Flags7(N.from(4n, m), d, u))}, ptr.flags.eq(d, u, m, hm)) : {N.fits(7n, U32.to_nat(_)) == True{} : Bool}
  pad7.fits(Flags7(N.from(4n, m), d, u))

def flags7.and.cat(+w: Word(4n), +d: Bool, +u: Bool, +m4: Word(4n), +m3: Word(3n)) ->
  {U32.and(U32{Pad7(Flags7(w, d, u))}, U32{Pad7(W.cat(4n, 3n, m4, m3))}) == U32{Pad7(W.cat(4n, 3n, Word.and(4n, w, m4), Word.and(3n, WCon{d, WCon{True{}, WCon{u, WNil{}}}}, m3)))} : U32}:
  Equal.trans(U32,
    U32.and(U32{Pad7(Flags7(w, d, u))}, U32{Pad7(W.cat(4n, 3n, m4, m3))}),
    U32{Pad7(Word.and(7n, Flags7(w, d, u), W.cat(4n, 3n, m4, m3)))},
    U32{Pad7(W.cat(4n, 3n, Word.and(4n, w, m4), Word.and(3n, WCon{d, WCon{True{}, WCon{u, WNil{}}}}, m3)))},
    and.pad7(Flags7(w, d, u), W.cat(4n, 3n, m4, m3)),
    Equal.cong(Word(7n), U32, v => U32{Pad7(v)},
      Word.and(7n, Flags7(w, d, u), W.cat(4n, 3n, m4, m3)),
      W.cat(4n, 3n, Word.and(4n, w, m4), Word.and(3n, WCon{d, WCon{True{}, WCon{u, WNil{}}}}, m3)),
      W.and.cat(4n, 3n, w, m4, WCon{d, WCon{True{}, WCon{u, WNil{}}}}, m3)))

def w3.and.bit1(d: Bool, u: Bool) ->
  {Word.and(3n, WCon{d, WCon{True{}, WCon{u, WNil{}}}}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}) == WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}} : Word(3n)}:
  match d u:
    case False{} False{}:
      {==}
    case False{} True{}:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      {==}

def w3.and.bit0(d: Bool, u: Bool) ->
  {Word.and(3n, WCon{d, WCon{True{}, WCon{u, WNil{}}}}, WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}) == WCon{d, WCon{False{}, WCon{False{}, WNil{}}}} : Word(3n)}:
  match d u:
    case False{} False{}:
      {==}
    case False{} True{}:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      {==}

def w3.and.bit2(d: Bool, u: Bool) ->
  {Word.and(3n, WCon{d, WCon{True{}, WCon{u, WNil{}}}}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}) == WCon{False{}, WCon{False{}, WCon{u, WNil{}}}} : Word(3n)}:
  match d u:
    case False{} False{}:
      {==}
    case False{} True{}:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      {==}

def w3.eq16(d: Bool) ->
  {U32.is_eq(U32{Pad7(W.cat(4n, 3n, Word.zero(4n), WCon{d, WCon{False{}, WCon{False{}, WNil{}}}}))}, 16) == d : Bool}:
  match d:
    case False{}:
      {==}
    case True{}:
      {==}

def w3.eq64(u: Bool) ->
  {U32.is_eq(U32{Pad7(W.cat(4n, 3n, Word.zero(4n), WCon{False{}, WCon{False{}, WCon{u, WNil{}}}}))}, 64) == u : Bool}:
  match u:
    case False{}:
      {==}
    case True{}:
      {==}

def flags7.and32(+d: Bool, +u: Bool, +w: Word(4n)) -> {U32.and(U32{Pad7(Flags7(w, d, u))}, 32) == 32 : U32}:
  +m3 : Word(3n) = WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}
  %Equal.sym(U32, U32.and(U32{Pad7(Flags7(w, d, u))}, U32{Pad7(W.cat(4n, 3n, Word.zero(4n), m3))}),
    U32{Pad7(W.cat(4n, 3n, Word.and(4n, w, Word.zero(4n)), Word.and(3n, WCon{d, WCon{True{}, WCon{u, WNil{}}}}, m3)))},
    flags7.and.cat(w, d, u, Word.zero(4n), m3)) : {_ == 32 : U32}
  %Equal.sym(Word(4n), Word.and(4n, w, Word.zero(4n)), Word.zero(4n), W.and.zero(4n, w)) :
    {U32{Pad7(W.cat(4n, 3n, _, Word.and(3n, WCon{d, WCon{True{}, WCon{u, WNil{}}}}, m3)))} == 32 : U32}
  %Equal.sym(Word(3n), Word.and(3n, WCon{d, WCon{True{}, WCon{u, WNil{}}}}, m3), m3, w3.and.bit1(d, u)) :
    {U32{Pad7(W.cat(4n, 3n, Word.zero(4n), _))} == 32 : U32}
  {==}

def flags7.and16(+d: Bool, +u: Bool, +w: Word(4n)) -> {U32.is_eq(U32.and(U32{Pad7(Flags7(w, d, u))}, 16), 16) == d : Bool}:
  +m3 : Word(3n) = WCon{True{}, WCon{False{}, WCon{False{}, WNil{}}}}
  %Equal.sym(U32, U32.and(U32{Pad7(Flags7(w, d, u))}, U32{Pad7(W.cat(4n, 3n, Word.zero(4n), m3))}),
    U32{Pad7(W.cat(4n, 3n, Word.and(4n, w, Word.zero(4n)), Word.and(3n, WCon{d, WCon{True{}, WCon{u, WNil{}}}}, m3)))},
    flags7.and.cat(w, d, u, Word.zero(4n), m3)) : {U32.is_eq(_, 16) == d : Bool}
  %Equal.sym(Word(4n), Word.and(4n, w, Word.zero(4n)), Word.zero(4n), W.and.zero(4n, w)) :
    {U32.is_eq(U32{Pad7(W.cat(4n, 3n, _, Word.and(3n, WCon{d, WCon{True{}, WCon{u, WNil{}}}}, m3)))}, 16) == d : Bool}
  %Equal.sym(Word(3n), Word.and(3n, WCon{d, WCon{True{}, WCon{u, WNil{}}}}, m3), WCon{d, WCon{False{}, WCon{False{}, WNil{}}}}, w3.and.bit0(d, u)) :
    {U32.is_eq(U32{Pad7(W.cat(4n, 3n, Word.zero(4n), _))}, 16) == d : Bool}
  w3.eq16(d)

def flags7.and64(+d: Bool, +u: Bool, +w: Word(4n)) -> {U32.is_eq(U32.and(U32{Pad7(Flags7(w, d, u))}, 64), 64) == u : Bool}:
  +m3 : Word(3n) = WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}
  %Equal.sym(U32, U32.and(U32{Pad7(Flags7(w, d, u))}, U32{Pad7(W.cat(4n, 3n, Word.zero(4n), m3))}),
    U32{Pad7(W.cat(4n, 3n, Word.and(4n, w, Word.zero(4n)), Word.and(3n, WCon{d, WCon{True{}, WCon{u, WNil{}}}}, m3)))},
    flags7.and.cat(w, d, u, Word.zero(4n), m3)) : {U32.is_eq(_, 64) == u : Bool}
  %Equal.sym(Word(4n), Word.and(4n, w, Word.zero(4n)), Word.zero(4n), W.and.zero(4n, w)) :
    {U32.is_eq(U32{Pad7(W.cat(4n, 3n, _, Word.and(3n, WCon{d, WCon{True{}, WCon{u, WNil{}}}}, m3)))}, 64) == u : Bool}
  %Equal.sym(Word(3n), Word.and(3n, WCon{d, WCon{True{}, WCon{u, WNil{}}}}, m3), WCon{False{}, WCon{False{}, WCon{u, WNil{}}}}, w3.and.bit2(d, u)) :
    {U32.is_eq(U32{Pad7(W.cat(4n, 3n, Word.zero(4n), _))}, 64) == u : Bool}
  w3.eq64(u)

def flags7.and47(+d: Bool, +u: Bool, +w: Word(4n)) ->
  {U32.and(U32{Pad7(Flags7(w, d, u))}, 47) == U32{Pad7(Flags7(w, False{}, False{}))} : U32}:
  +m3 : Word(3n) = WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}
  %Equal.sym(U32, U32.and(U32{Pad7(Flags7(w, d, u))}, U32{Pad7(W.cat(4n, 3n, W.ones(4n), m3))}),
    U32{Pad7(W.cat(4n, 3n, Word.and(4n, w, W.ones(4n)), Word.and(3n, WCon{d, WCon{True{}, WCon{u, WNil{}}}}, m3)))},
    flags7.and.cat(w, d, u, W.ones(4n), m3)) : {_ == U32{Pad7(Flags7(w, False{}, False{}))} : U32}
  %Equal.sym(Word(4n), Word.and(4n, w, W.ones(4n)), w, W.and.ones(4n, w)) :
    {U32{Pad7(W.cat(4n, 3n, _, Word.and(3n, WCon{d, WCon{True{}, WCon{u, WNil{}}}}, m3)))} == U32{Pad7(Flags7(w, False{}, False{}))} : U32}
  %Equal.sym(Word(3n), Word.and(3n, WCon{d, WCon{True{}, WCon{u, WNil{}}}}, m3), m3, w3.and.bit1(d, u)) :
    {U32{Pad7(W.cat(4n, 3n, w, _))} == U32{Pad7(Flags7(w, False{}, False{}))} : U32}
  {==}

def flags7.ne16(d: Bool, u: Bool, w: Word(4n)) -> {U32.is_eq(U32{Pad7(Flags7(w, d, u))}, 16) == False{} : Bool}:
  match d u w:
    case False{} False{} WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}:
      {==}
    case False{} True{} WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}:
      {==}
    case True{} False{} WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}:
      {==}
    case True{} True{} WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}:
      {==}

def flags7.and63.ne16(d: Bool, u: Bool, w: Word(4n)) -> {U32.is_eq(U32.and(U32{Pad7(Flags7(w, d, u))}, 63), 16) == False{} : Bool}:
  match d u w:
    case False{} False{} WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}:
      {==}
    case False{} True{} WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}:
      {==}
    case True{} False{} WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}:
      {==}
    case True{} True{} WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}:
      {==}

def or32.pad4(w: Word(4n)) -> {U32.or(32, U32{Pad4(w)}) == U32{Pad7(Flags7(w, False{}, False{}))} : U32}:
  match w:
    case WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}:
      {==}

def or32.eq(+m: Nat, +p: Nat, +hm: {Nat.is_lt(m, 16n) == True{} : Bool}, +hp: {Nat.is_lt(p, 16n) == True{} : Bool}) ->
  {U32.is_eq(U32.or(32, U32.from_nat(m)), U32.or(32, U32.from_nat(p))) == Nat.is_eq(m, p) : Bool}:
  +hm4 = nat.lt16.fits(m, hm)
  +hp4 = nat.lt16.fits(p, hp)
  +wm = N.from(4n, m)
  +wp = N.from(4n, p)
  %Equal.sym(U32, U32.from_nat(m), U32{Pad4(wm)}, u32.pad4(m, hm4)) : {U32.is_eq(U32.or(32, _), U32.or(32, U32.from_nat(p))) == Nat.is_eq(m, p) : Bool}
  %Equal.sym(U32, U32.from_nat(p), U32{Pad4(wp)}, u32.pad4(p, hp4)) : {U32.is_eq(U32.or(32, U32{Pad4(wm)}), U32.or(32, _)) == Nat.is_eq(m, p) : Bool}
  %Equal.sym(U32, U32.or(32, U32{Pad4(wm)}), U32{Pad7(Flags7(wm, False{}, False{}))}, or32.pad4(wm)) :
    {U32.is_eq(_, U32.or(32, U32{Pad4(wp)})) == Nat.is_eq(m, p) : Bool}
  %Equal.sym(U32, U32.or(32, U32{Pad4(wp)}), U32{Pad7(Flags7(wp, False{}, False{}))}, or32.pad4(wp)) :
    {U32.is_eq(U32{Pad7(Flags7(wm, False{}, False{}))}, _) == Nat.is_eq(m, p) : Bool}
  %Equal.sym(Bool, U32.is_eq(U32{Pad7(Flags7(wm, False{}, False{}))}, U32{Pad7(Flags7(wp, False{}, False{}))}),
    Cmp.is_eq(Word.cmp(7n, Flags7(wm, False{}, False{}), Flags7(wp, False{}, False{}))),
    eq.pad7(Flags7(wm, False{}, False{}), Flags7(wp, False{}, False{}))) : {_ == Nat.is_eq(m, p) : Bool}
  %Equal.sym(Cmp, Word.cmp(7n, Flags7(wm, False{}, False{}), Flags7(wp, False{}, False{})),
    W.seq(Word.cmp(3n, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}), Word.cmp(4n, wm, wp)),
    W.cmp.cat(4n, 3n, wm, wp, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}})) :
    {Cmp.is_eq(_) == Nat.is_eq(m, p) : Bool}
  Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), Word.cmp(4n, wm, wp), Nat.cmp(m, p), Q.cmp(4n, m, p, hm4, hp4))

def or32.ne0(+p: Nat, +hp: {Nat.is_lt(p, 16n) == True{} : Bool}) -> {U32.is_eq(0, U32.or(32, U32.from_nat(p))) == False{} : Bool}:
  +hp4 = nat.lt16.fits(p, hp)
  +wp = N.from(4n, p)
  %Equal.sym(U32, U32.from_nat(p), U32{Pad4(wp)}, u32.pad4(p, hp4)) : {U32.is_eq(0, U32.or(32, _)) == False{} : Bool}
  %Equal.sym(U32, U32.or(32, U32{Pad4(wp)}), U32{Pad7(Flags7(wp, False{}, False{}))}, or32.pad4(wp)) : {U32.is_eq(0, _) == False{} : Bool}
  %Equal.sym(Bool, U32.is_eq(U32{Pad7(Word.zero(7n))}, U32{Pad7(Flags7(wp, False{}, False{}))}),
    Cmp.is_eq(Word.cmp(7n, Word.zero(7n), Flags7(wp, False{}, False{}))),
    eq.pad7(Word.zero(7n), Flags7(wp, False{}, False{}))) : {_ == False{} : Bool}
  %Equal.sym(Cmp, Word.cmp(7n, W.cat(4n, 3n, Word.zero(4n), Word.zero(3n)), Flags7(wp, False{}, False{})),
    W.seq(Word.cmp(3n, Word.zero(3n), WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}), Word.cmp(4n, Word.zero(4n), wp)),
    W.cmp.cat(4n, 3n, Word.zero(4n), wp, Word.zero(3n), WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}})) :
    {Cmp.is_eq(_) == False{} : Bool}
  {==}

def ptr.flags.and32(+d: Bool, +u: Bool, +m: Nat, +hm: {Nat.is_lt(m, 16n) == True{} : Bool}) ->
  {U32.and(Cd.Ptr.flags(d, u, m), 32) == 32 : U32}:
  %Equal.sym(U32, Cd.Ptr.flags(d, u, m), U32{Pad7(Flags7(N.from(4n, m), d, u))}, ptr.flags.eq(d, u, m, hm)) : {U32.and(_, 32) == 32 : U32}
  flags7.and32(d, u, N.from(4n, m))

def ptr.flags.and16(+d: Bool, +u: Bool, +m: Nat, +hm: {Nat.is_lt(m, 16n) == True{} : Bool}) ->
  {U32.is_eq(U32.and(Cd.Ptr.flags(d, u, m), 16), 16) == d : Bool}:
  %Equal.sym(U32, Cd.Ptr.flags(d, u, m), U32{Pad7(Flags7(N.from(4n, m), d, u))}, ptr.flags.eq(d, u, m, hm)) : {U32.is_eq(U32.and(_, 16), 16) == d : Bool}
  flags7.and16(d, u, N.from(4n, m))

def ptr.flags.and64(+d: Bool, +u: Bool, +m: Nat, +hm: {Nat.is_lt(m, 16n) == True{} : Bool}) ->
  {U32.is_eq(U32.and(Cd.Ptr.flags(d, u, m), 64), 64) == u : Bool}:
  %Equal.sym(U32, Cd.Ptr.flags(d, u, m), U32{Pad7(Flags7(N.from(4n, m), d, u))}, ptr.flags.eq(d, u, m, hm)) : {U32.is_eq(U32.and(_, 64), 64) == u : Bool}
  flags7.and64(d, u, N.from(4n, m))

def ptr.flags.and47(+d: Bool, +u: Bool, +m: Nat, +hm: {Nat.is_lt(m, 16n) == True{} : Bool}) ->
  {U32.and(Cd.Ptr.flags(d, u, m), 47) == U32.or(32, U32.from_nat(m)) : U32}:
  +h4 = nat.lt16.fits(m, hm)
  %Equal.sym(U32, Cd.Ptr.flags(d, u, m), U32{Pad7(Flags7(N.from(4n, m), d, u))}, ptr.flags.eq(d, u, m, hm)) :
    {U32.and(_, 47) == U32.or(32, U32.from_nat(m)) : U32}
  %Equal.sym(U32, U32.from_nat(m), U32{Pad4(N.from(4n, m))}, u32.pad4(m, h4)) :
    {U32.and(U32{Pad7(Flags7(N.from(4n, m), d, u))}, 47) == U32.or(32, _) : U32}
  %Equal.sym(U32, U32.or(32, U32{Pad4(N.from(4n, m))}), U32{Pad7(Flags7(N.from(4n, m), False{}, False{}))}, or32.pad4(N.from(4n, m))) :
    {U32.and(U32{Pad7(Flags7(N.from(4n, m), d, u))}, 47) == _ : U32}
  flags7.and47(d, u, N.from(4n, m))

def ptr.flags.ne16(+d: Bool, +u: Bool, +m: Nat, +hm: {Nat.is_lt(m, 16n) == True{} : Bool}) ->
  {U32.is_eq(Cd.Ptr.flags(d, u, m), 16) == False{} : Bool}:
  %Equal.sym(U32, Cd.Ptr.flags(d, u, m), U32{Pad7(Flags7(N.from(4n, m), d, u))}, ptr.flags.eq(d, u, m, hm)) : {U32.is_eq(_, 16) == False{} : Bool}
  flags7.ne16(d, u, N.from(4n, m))

def ptr.flags.and63.ne16(+d: Bool, +u: Bool, +m: Nat, +hm: {Nat.is_lt(m, 16n) == True{} : Bool}) ->
  {U32.is_eq(U32.and(Cd.Ptr.flags(d, u, m), 63), 16) == False{} : Bool}:
  %Equal.sym(U32, Cd.Ptr.flags(d, u, m), U32{Pad7(Flags7(N.from(4n, m), d, u))}, ptr.flags.eq(d, u, m, hm)) : {U32.is_eq(U32.and(_, 63), 16) == False{} : Bool}
  flags7.and63.ne16(d, u, N.from(4n, m))

# Wo.Kind.word(m) for m <= 32
# ---------------------------

def word.kind.nat(+m: Nat) -> {Wo.Kind.word(m) == U32.from_nat(Nat.add(18n, m)) : U32}:
  %Equal.sym(U32, U32.from_nat(m), U32{N.from(32n, m)}, N.u32.from(m)) : {U32.add(18, _) == U32.from_nat(Nat.add(18n, m)) : U32}
  %Equal.sym(U32, U32.from_nat(Nat.add(18n, m)), U32{N.from(32n, Nat.add(18n, m))}, N.u32.from(Nat.add(18n, m))) : {U32.add(18, U32{N.from(32n, m)}) == _ : U32}
  Equal.cong(Word(32n), U32, v => U32{v}, Word.add(32n, N.from(32n, 18n), N.from(32n, m)), N.from(32n, Nat.add(18n, m)), N.add(18n, m, 32n))

def word.kind.fits6(+m: Nat, hm: {Nat.is_le(m, 32n) == True{} : Bool}) -> {N.fits(6n, Nat.add(18n, m)) == True{} : Bool}:
  N.fits.le(6n, Nat.add(18n, m), 50n, K.le.mono(18n, m, 32n, hm), {==})

def word.kind.to_nat(+m: Nat, hm: {Nat.is_le(m, 32n) == True{} : Bool}) -> {U32.to_nat(Wo.Kind.word(m)) == Nat.add(18n, m) : Nat}:
  %Equal.sym(U32, Wo.Kind.word(m), U32.from_nat(Nat.add(18n, m)), word.kind.nat(m)) : {U32.to_nat(_) == Nat.add(18n, m) : Nat}
  U321.to.from(Nat.add(18n, m), N.fits.more(6n, 26n, Nat.add(18n, m), word.kind.fits6(m, hm)))

def word.kind.fits25(+m: Nat, +hm: {Nat.is_le(m, 32n) == True{} : Bool}) -> {N.fits(25n, U32.to_nat(Wo.Kind.word(m))) == True{} : Bool}:
  %Equal.sym(Nat, U32.to_nat(Wo.Kind.word(m)), Nat.add(18n, m), word.kind.to_nat(m, hm)) : {N.fits(25n, _) == True{} : Bool}
  N.fits.more(6n, 19n, Nat.add(18n, m), word.kind.fits6(m, hm))

def word.kind.ge18(+m: Nat, hm: {Nat.is_le(m, 32n) == True{} : Bool}) -> {U32.is_le(18, Wo.Kind.word(m)) == True{} : Bool}:
  nat.le.u32(18, Wo.Kind.word(m),
    (%Equal.sym(Nat, U32.to_nat(Wo.Kind.word(m)), Nat.add(18n, m), word.kind.to_nat(m, hm)) : {Nat.is_le(18n, _) == True{} : Bool};
     K.le.add(18n, m)))

def word.kind.le50(+m: Nat, +hm: {Nat.is_le(m, 32n) == True{} : Bool}) -> {U32.is_le(Wo.Kind.word(m), 50) == True{} : Bool}:
  nat.le.u32(Wo.Kind.word(m), 50,
    (%Equal.sym(Nat, U32.to_nat(Wo.Kind.word(m)), Nat.add(18n, m), word.kind.to_nat(m, hm)) : {Nat.is_le(_, 50n) == True{} : Bool};
     K.le.mono(18n, m, 32n, hm)))

def word.kind.lt64(+m: Nat, hm: {Nat.is_le(m, 32n) == True{} : Bool}) -> {U32.is_lt(Wo.Kind.word(m), 64) == True{} : Bool}:
  Q.le.lt.trans(Wo.Kind.word(m), 50, 64, word.kind.le50(m, hm), {==})

def word.kind.lt24(+m: Nat, hm: {Nat.is_le(m, 32n) == True{} : Bool}) -> {U32.is_lt(Wo.Kind.word(m), 16777216) == True{} : Bool}:
  Q.le.lt.trans(Wo.Kind.word(m), 50, 16777216, word.kind.le50(m, hm), {==})

def word.kind.ge19(+p: Nat, hp: {Nat.is_le(1n+p, 32n) == True{} : Bool}) -> {U32.is_le(19, Wo.Kind.word(1n+p)) == True{} : Bool}:
  nat.le.u32(19, Wo.Kind.word(1n+p),
    (%Equal.sym(Nat, U32.to_nat(Wo.Kind.word(1n+p)), Nat.add(18n, 1n+p), word.kind.to_nat(1n+p, hp)) : {Nat.is_le(19n, _) == True{} : Bool};
     %Equal.sym(Nat, Nat.add(18n, 1n+p), 19n+p, K.add.succ(18n, p)) : {Nat.is_le(19n, _) == True{} : Bool};
     K.le.add(19n, p)))

def word.kind.sub18(+m: Nat) -> {U32.sub(Wo.Kind.word(m), 18) == U32.from_nat(m) : U32}:
  Gr.eq([], [U32.from_nat(m)], Gr.G.s{Gr.G.a{Gr.G.k{18}, Gr.G.v{0n}}, Gr.G.k{18}}, Gr.G.v{0n}, {==})

def word.kind.eq(+m: Nat, +k: Nat, hm: {Nat.is_le(m, 32n) == True{} : Bool}, hk: {Nat.is_le(k, 32n) == True{} : Bool}) ->
  {U32.is_eq(Wo.Kind.word(m), Wo.Kind.word(k)) == Nat.is_eq(m, k) : Bool}:
  +em = word.kind.nat(m)
  +ek = word.kind.nat(k)
  %Equal.sym(U32, Wo.Kind.word(m), U32.from_nat(Nat.add(18n, m)), em) : {U32.is_eq(_, Wo.Kind.word(k)) == Nat.is_eq(m, k) : Bool}
  %Equal.sym(U32, Wo.Kind.word(k), U32.from_nat(Nat.add(18n, k)), ek) : {U32.is_eq(U32.from_nat(Nat.add(18n, m)), _) == Nat.is_eq(m, k) : Bool}
  %Equal.sym(U32, U32.from_nat(Nat.add(18n, m)), U32{N.from(32n, Nat.add(18n, m))}, N.u32.from(Nat.add(18n, m))) :
    {U32.is_eq(_, U32.from_nat(Nat.add(18n, k))) == Nat.is_eq(m, k) : Bool}
  %Equal.sym(U32, U32.from_nat(Nat.add(18n, k)), U32{N.from(32n, Nat.add(18n, k))}, N.u32.from(Nat.add(18n, k))) :
    {U32.is_eq(U32{N.from(32n, Nat.add(18n, m))}, _) == Nat.is_eq(m, k) : Bool}
  Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), Word.cmp(32n, N.from(32n, Nat.add(18n, m)), N.from(32n, Nat.add(18n, k))), Nat.cmp(m, k),
    Q.cmp(32n, Nat.add(18n, m), Nat.add(18n, k),
      N.fits.more(6n, 26n, Nat.add(18n, m), word.kind.fits6(m, hm)),
      N.fits.more(6n, 26n, Nat.add(18n, k), word.kind.fits6(k, hk))))

# Low8 / shln(_, 3n) != 4294967295
# --------------------------------

def shl.ne.max(u: U32) -> {U32.is_eq(U32.shl(u), 4294967295) == False{} : Bool}:
  match u:
    case U32{WCon{+b, +t}}:
      fin.eq.ft(Word.cmp(31n, Word.shl.put(31n, b, t), W.ones(31n)))

def low8.ne.max(+a: Nat) -> {U32.is_eq(Cd.Low8(a), 4294967295) == False{} : Bool}:
  shl.ne.max(U32.shl(U32.shl(U32.from_nat(a))))

# HiShape: uniform extractor for hi = Wo.High(k, f)
# -------------------------------------------------

def HiShape(+hi: U32, +k: U32, +f: U32) -> Data:
  K.P2({hi == Wo.High(k, f) : U32},
    K.P2({N.fits(25n, U32.to_nat(k)) == True{} : Bool},
         {N.fits(7n, U32.to_nat(f)) == True{} : Bool}))

def shape.kind(+hi: U32, +k: U32, +f: U32, hs: HiShape(hi, k, f)) -> {O.Right(hi, 7n) == k : U32}:
  (ehi, h1) = hs
  (hk, hf) = h1
  %Equal.sym(U32, hi, Wo.High(k, f), ehi) : {O.Right(_, 7n) == k : U32}
  high.kind(k, f, hk, hf)

def shape.and.flags(+hi: U32, +k: U32, +f: U32, +m: U32, hs: HiShape(hi, k, f), +hm: {N.fits(7n, U32.to_nat(m)) == True{} : Bool}) ->
  {U32.and(hi, m) == U32.and(f, m) : U32}:
  (ehi, h1) = hs
  (hk, hf) = h1
  %Equal.sym(U32, hi, Wo.High(k, f), ehi) : {U32.and(_, m) == U32.and(f, m) : U32}
  high.and.flags(k, f, m, hk, hf, hm)

def shape.and.mask(+hi: U32, +k: U32, +f: U32, +mk: U32, +mf: U32, hs: HiShape(hi, k, f),
  +hmk: {N.fits(25n, U32.to_nat(mk)) == True{} : Bool}, +hmf: {N.fits(7n, U32.to_nat(mf)) == True{} : Bool}) ->
  {U32.and(hi, Wo.High(mk, mf)) == Wo.High(U32.and(k, mk), U32.and(f, mf)) : U32}:
  (ehi, h1) = hs
  (hk, hf) = h1
  %Equal.sym(U32, hi, Wo.High(k, f), ehi) : {U32.and(_, Wo.High(mk, mf)) == Wo.High(U32.and(k, mk), U32.and(f, mf)) : U32}
  high.and.mask(k, f, mk, mf, hk, hf, hmk, hmf)

def shape.eq(+hi: U32, +k: U32, +f: U32, +k2: U32, +f2: U32, hs: HiShape(hi, k, f),
  +hk2: {N.fits(25n, U32.to_nat(k2)) == True{} : Bool}, +hf2: {N.fits(7n, U32.to_nat(f2)) == True{} : Bool}) ->
  {U32.is_eq(hi, Wo.High(k2, f2)) == (U32.is_eq(k, k2) && U32.is_eq(f, f2)) : Bool}:
  (ehi, h1) = hs
  (hk, hf) = h1
  %Equal.sym(U32, hi, Wo.High(k, f), ehi) : {U32.is_eq(_, Wo.High(k2, f2)) == (U32.is_eq(k, k2) && U32.is_eq(f, f2)) : Bool}
  high.eq(k, f, k2, f2, hk, hf, hk2, hf2)

def shape.eq.ne_kind(+hi: U32, +k: U32, +f: U32, +k2: U32, +f2: U32, hs: HiShape(hi, k, f),
  +hk2: {N.fits(25n, U32.to_nat(k2)) == True{} : Bool}, +hf2: {N.fits(7n, U32.to_nat(f2)) == True{} : Bool},
  hne: {U32.is_eq(k, k2) == False{} : Bool}) -> {U32.is_eq(hi, Wo.High(k2, f2)) == False{} : Bool}:
  Equal.trans(Bool, U32.is_eq(hi, Wo.High(k2, f2)), U32.is_eq(k, k2) && U32.is_eq(f, f2), False{},
    shape.eq(hi, k, f, k2, f2, hs, hk2, hf2),
    (%Equal.sym(Bool, U32.is_eq(k, k2), False{}, hne) : {_ && U32.is_eq(f, f2) == False{} : Bool}; {==}))

# Unpackers for Re.Whole fields
def fit.ok(+ok: Bool, +w: Nt.Wd, h: {Nt.Op.fit(ok, w) == Some{w} : Maybe<&2, Nt.Wd>}) -> {ok == True{} : Bool}:
  match ok h:
    case True{} _:
      {==}
    case False{} h0:
      K.none.some(Nt.Wd, {False{} == True{} : Bool}, w, h0)

def kind.pair.fits(q: Bk.Quan) -> {N.fits(25n, U32.to_nat(Wo.Kind.pair(q))) == True{} : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

def kind.pair.lt24(q: Bk.Quan) -> {U32.is_lt(Wo.Kind.pair(q), 16777216) == True{} : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

def kind.pair.lt16(q: Bk.Quan) -> {U32.is_lt(Wo.Kind.pair(q), 16) == True{} : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

def kind.pair.ge6(q: Bk.Quan) -> {U32.is_le(6, Wo.Kind.pair(q)) == True{} : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

def kind.pair.lt9(q: Bk.Quan) -> {U32.is_lt(Wo.Kind.pair(q), 9) == True{} : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{}:
      {==}

def kind.pair.eq(p: Bk.Quan, q: Bk.Quan) -> {U32.is_eq(Wo.Kind.pair(p), Wo.Kind.pair(q)) == Nt.Quan.is_eq(p, q) : Bool}:
  match p q:
    case Bk.Quan.Q0{} Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q0{} Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q0{} Bk.Quan.Q2{}:
      {==}
    case Bk.Quan.Q1{} Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q1{} Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q1{} Bk.Quan.Q2{}:
      {==}
    case Bk.Quan.Q2{} Bk.Quan.Q0{}:
      {==}
    case Bk.Quan.Q2{} Bk.Quan.Q1{}:
      {==}
    case Bk.Quan.Q2{} Bk.Quan.Q2{}:
      {==}

def arr.flags.fits(u: Bool) -> {N.fits(7n, U32.to_nat(Bool.pick(U32, u, 80, 16))) == True{} : Bool}:
  match u:
    case True{}:
      {==}
    case False{}:
      {==}

def flat.code.lt24(+s: Nat, +k: Nat, +h: {Nt.Flat.fits(s, k) == True{} : Bool}) ->
  {U32.is_lt(U32.from_nat(Nt.Flat.code(s, k)), 16777216) == True{} : Bool}:
  +h1 = K.and.l(Nat.is_le(k, Nt.Flat.depth()) && Nt.Flat.is_at(k, s) && U32.is_lt(U32.from_nat(Nt.Flat.code(s, k)), 16777216), Nt.Nat.fits(Nt.Flat.code(s, k)), h)
  K.and.r(Nat.is_le(k, Nt.Flat.depth()) && Nt.Flat.is_at(k, s), U32.is_lt(U32.from_nat(Nt.Flat.code(s, k)), 16777216), h1)

# Direct single-level extractors for Re.Whole (no nested Tuple patterns, no 26-way type families)
# -----------------------------------------------------------------------------------------------

def label.at.gt63(n: Re.Nums, +k: Re.Bs(), +x: U32, h: Re.Label.at(n, k, x)) -> {U32.is_lt(63, x) == True{} : Bool}:
  match n h:
    case Re.Nums{_, _} h0:
      (_, b) = h0
      (h63, _) = b
      h63

def label.at.lt24(n: Re.Nums, +k: Re.Bs(), +x: U32, h: Re.Label.at(n, k, x)) -> {U32.is_lt(x, 16777216) == True{} : Bool}:
  match n h:
    case Re.Nums{_, _} h0:
      (_, b) = h0
      (_, h24) = b
      h24

def whole.fit(+n: Re.Nums, +w: Nt.Wd, +lo: U32, +hi: U32, hw: Re.Whole(n, w, lo, hi)) ->
  {Nt.Wd.fit(w) == Some{w} : Maybe<&2, Nt.Wd>}:
  (ok, _) = hw
  (hf, _) = ok
  hf

def whole.sound(+n: Re.Nums, +w: Nt.Wd, +lo: U32, +hi: U32, hw: Re.Whole(n, w, lo, hi)) -> Re.Sound(n, w):
  (ok, _) = hw
  (_, hs) = ok
  hs

def whole.lo(+n: Re.Nums, +w: Nt.Wd, +lo: U32, +hi: U32, hw: Re.Whole(n, w, lo, hi)) ->
  {lo == Re.Lo(n, Cd.Wd.ref(w)) : U32}:
  (_, p) = hw
  (elo, _) = p
  elo

def whole.hi(+n: Re.Nums, +w: Nt.Wd, +lo: U32, +hi: U32, hw: Re.Whole(n, w, lo, hi)) ->
  {hi == Re.Hi(n, Cd.Wd.ref(w)) : U32}:
  (_, p) = hw
  (_, ehi) = p
  ehi

def whole.lo.eq(+n: Re.Nums, +w: Nt.Wd, +lo: U32, +hi: U32, +v: U32,
  hw: Re.Whole(n, w, lo, hi), ev: {Re.Lo(n, Cd.Wd.ref(w)) == Re.Number(n, Cd.Word32.k{v}) : U32}) -> {lo == v : U32}:
  Equal.trans(U32, lo, Re.Number(n, Cd.Word32.k{v}), v,
    Equal.trans(U32, lo, Re.Lo(n, Cd.Wd.ref(w)), Re.Number(n, Cd.Word32.k{v}), whole.lo(n, w, lo, hi, hw), ev),
    num.k(n, v))

def whole.hi.eq(+n: Re.Nums, +w: Nt.Wd, +lo: U32, +hi: U32, +v: U32,
  hw: Re.Whole(n, w, lo, hi), ev: {Re.Hi(n, Cd.Wd.ref(w)) == Re.Number(n, Cd.Word32.k{v}) : U32}) -> {hi == v : U32}:
  Equal.trans(U32, hi, Re.Number(n, Cd.Word32.k{v}), v,
    Equal.trans(U32, hi, Re.Hi(n, Cd.Wd.ref(w)), Re.Number(n, Cd.Word32.k{v}), whole.hi(n, w, lo, hi, hw), ev),
    num.k(n, v))

def whole.const.shape(+n: Re.Nums, +w: Nt.Wd, +lo: U32, +hi: U32, +k: U32, +f: U32,
  hw: Re.Whole(n, w, lo, hi),
  ev: {Re.Hi(n, Cd.Wd.ref(w)) == Re.Number(n, Cd.Word32.k{Wo.High(k, f)}) : U32},
  hk: {N.fits(25n, U32.to_nat(k)) == True{} : Bool},
  hf: {N.fits(7n, U32.to_nat(f)) == True{} : Bool}) -> HiShape(hi, k, f):
  (whole.hi.eq(n, w, lo, hi, Wo.High(k, f), hw, ev), (hk, hf))

def whole.const.kind(+n: Re.Nums, +w: Nt.Wd, +lo: U32, +hi: U32, +k: U32, +f: U32,
  hw: Re.Whole(n, w, lo, hi),
  ev: {Re.Hi(n, Cd.Wd.ref(w)) == Re.Number(n, Cd.Word32.k{Wo.High(k, f)}) : U32},
  hk: {N.fits(25n, U32.to_nat(k)) == True{} : Bool},
  hf: {N.fits(7n, U32.to_nat(f)) == True{} : Bool}) -> {O.Right(hi, 7n) == k : U32}:
  shape.kind(hi, k, f, whole.const.shape(n, w, lo, hi, k, f, hw, ev, hk, hf))

def whole.ptr.ctor.label.of(+n: Re.Nums, +k: Re.Bs(), +m: Nat, +d: Bool, +u: Bool, +hi: U32,
  hl0: Re.Label(n, k), +h16: {Nat.is_lt(m, 16n) == True{} : Bool},
  +ehi: {hi == Re.Number(n, Cd.Word32.high{k, Cd.Ptr.flags(d, u, m)}) : U32}) ->
  Re.Label.at(n, k, O.Right(hi, 7n)):
  (+xk, +hl) = hl0
  +ehi2 = Equal.trans(U32, hi, Re.Number(n, Cd.Word32.high{k, Cd.Ptr.flags(d, u, m)}), Wo.High(xk, Cd.Ptr.flags(d, u, m)),
    ehi, num.high(n, k, xk, Cd.Ptr.flags(d, u, m), hl))
  +hs : HiShape(hi, xk, Cd.Ptr.flags(d, u, m)) = (ehi2, (lt24.fits25(xk, label.at.lt24(n, k, xk, hl)), ptr.flags.fits(d, u, m, h16)))
  %Equal.sym(U32, O.Right(hi, 7n), xk, shape.kind(hi, xk, Cd.Ptr.flags(d, u, m), hs)) : Re.Label.at(n, k, _)
  hl

def whole.ptr.ctor.shape.of(+n: Re.Nums, +k: Re.Bs(), +m: Nat, +d: Bool, +u: Bool, +hi: U32,
  hl0: Re.Label(n, k), +h16: {Nat.is_lt(m, 16n) == True{} : Bool},
  +ehi: {hi == Re.Number(n, Cd.Word32.high{k, Cd.Ptr.flags(d, u, m)}) : U32}) ->
  HiShape(hi, O.Right(hi, 7n), Cd.Ptr.flags(d, u, m)):
  (+xk, +hl) = hl0
  +ehi2 = Equal.trans(U32, hi, Re.Number(n, Cd.Word32.high{k, Cd.Ptr.flags(d, u, m)}), Wo.High(xk, Cd.Ptr.flags(d, u, m)),
    ehi, num.high(n, k, xk, Cd.Ptr.flags(d, u, m), hl))
  +hs : HiShape(hi, xk, Cd.Ptr.flags(d, u, m)) = (ehi2, (lt24.fits25(xk, label.at.lt24(n, k, xk, hl)), ptr.flags.fits(d, u, m, h16)))
  %Equal.sym(U32, O.Right(hi, 7n), xk, shape.kind(hi, xk, Cd.Ptr.flags(d, u, m), hs)) : HiShape(hi, _, Cd.Ptr.flags(d, u, m))
  hs

def whole.ptr.ctor.label(+n: Re.Nums, +k: Re.Bs(), +m: Nat, +d: Bool, +a: Nat, +u: Bool, +lo: U32, +hi: U32,
  hw: Re.Whole(n, Nt.Wd.ptr{Nt.Cell.ctor{k, m}, d, a, u}, lo, hi)) -> Re.Label.at(n, k, O.Right(hi, 7n)):
  (ok, p) = hw
  (_, hs) = ok
  (hl0, hm) = hs
  (_, h16) = hm
  (_, ehi) = p
  whole.ptr.ctor.label.of(n, k, m, d, u, hi, hl0, h16, ehi)

def whole.ptr.ctor.shape(+n: Re.Nums, +k: Re.Bs(), +m: Nat, +d: Bool, +a: Nat, +u: Bool, +lo: U32, +hi: U32,
  hw: Re.Whole(n, Nt.Wd.ptr{Nt.Cell.ctor{k, m}, d, a, u}, lo, hi)) -> HiShape(hi, O.Right(hi, 7n), Cd.Ptr.flags(d, u, m)):
  (ok, p) = hw
  (_, hs) = ok
  (hl0, hm) = hs
  (_, h16) = hm
  (_, ehi) = p
  whole.ptr.ctor.shape.of(n, k, m, d, u, hi, hl0, h16, ehi)

def whole.ptr.ctor.gt0(+n: Re.Nums, +k: Re.Bs(), +m: Nat, +d: Bool, +a: Nat, +u: Bool, +lo: U32, +hi: U32,
  hw: Re.Whole(n, Nt.Wd.ptr{Nt.Cell.ctor{k, m}, d, a, u}, lo, hi)) -> {Nat.is_lt(0n, m) == True{} : Bool}:
  (ok, _) = hw
  (_, hs) = ok
  (_, hm) = hs
  (h0, _) = hm
  h0

def whole.ptr.ctor.lt16(+n: Re.Nums, +k: Re.Bs(), +m: Nat, +d: Bool, +a: Nat, +u: Bool, +lo: U32, +hi: U32,
  hw: Re.Whole(n, Nt.Wd.ptr{Nt.Cell.ctor{k, m}, d, a, u}, lo, hi)) -> {Nat.is_lt(m, 16n) == True{} : Bool}:
  (ok, _) = hw
  (_, hs) = ok
  (_, hm) = hs
  (_, h16) = hm
  h16

def whole.ctor.label.of(+n: Re.Nums, +k: Re.Bs(), +fl: U32, +hi: U32,
  hl0: Re.Label(n, k), +hfl: {N.fits(7n, U32.to_nat(fl)) == True{} : Bool},
  +ehi: {hi == Re.Number(n, Cd.Word32.high{k, fl}) : U32}) ->
  Re.Label.at(n, k, O.Right(hi, 7n)):
  (+xk, +hl) = hl0
  +ehi2 = Equal.trans(U32, hi, Re.Number(n, Cd.Word32.high{k, fl}), Wo.High(xk, fl), ehi, num.high(n, k, xk, fl, hl))
  +hs : HiShape(hi, xk, fl) = (ehi2, (lt24.fits25(xk, label.at.lt24(n, k, xk, hl)), hfl))
  %Equal.sym(U32, O.Right(hi, 7n), xk, shape.kind(hi, xk, fl, hs)) : Re.Label.at(n, k, _)
  hl

def whole.ctor.shape.of(+n: Re.Nums, +k: Re.Bs(), +fl: U32, +hi: U32,
  hl0: Re.Label(n, k), +hfl: {N.fits(7n, U32.to_nat(fl)) == True{} : Bool},
  +ehi: {hi == Re.Number(n, Cd.Word32.high{k, fl}) : U32}) ->
  HiShape(hi, O.Right(hi, 7n), fl):
  (+xk, +hl) = hl0
  +ehi2 = Equal.trans(U32, hi, Re.Number(n, Cd.Word32.high{k, fl}), Wo.High(xk, fl), ehi, num.high(n, k, xk, fl, hl))
  +hs : HiShape(hi, xk, fl) = (ehi2, (lt24.fits25(xk, label.at.lt24(n, k, xk, hl)), hfl))
  %Equal.sym(U32, O.Right(hi, 7n), xk, shape.kind(hi, xk, fl, hs)) : HiShape(hi, _, fl)
  hs

def whole.ctor.label(+n: Re.Nums, +k: Re.Bs(), +lo: U32, +hi: U32, hw: Re.Whole(n, Nt.Wd.ctor{k}, lo, hi)) ->
  Re.Label.at(n, k, O.Right(hi, 7n)):
  (ok, p) = hw
  (_, hl0) = ok
  (_, ehi) = p
  whole.ctor.label.of(n, k, 16, hi, hl0, {==}, ehi)

def whole.ctor.shape(+n: Re.Nums, +k: Re.Bs(), +lo: U32, +hi: U32, hw: Re.Whole(n, Nt.Wd.ctor{k}, lo, hi)) ->
  HiShape(hi, O.Right(hi, 7n), 16):
  (ok, p) = hw
  (_, hl0) = ok
  (_, ehi) = p
  whole.ctor.shape.of(n, k, 16, hi, hl0, {==}, ehi)

def whole.ctor.lo(+n: Re.Nums, +k: Re.Bs(), +lo: U32, +hi: U32, hw: Re.Whole(n, Nt.Wd.ctor{k}, lo, hi)) -> {lo == 0 : U32}:
  whole.lo.eq(n, Nt.Wd.ctor{k}, lo, hi, 0, hw, {==})

def whole.odd.label(+n: Re.Nums, +k: Re.Bs(), +lo: U32, +hi: U32, hw: Re.Whole(n, Nt.Wd.odd{k}, lo, hi)) ->
  Re.Label.at(n, k, O.Right(hi, 7n)):
  (ok, p) = hw
  (_, hl0) = ok
  (_, ehi) = p
  whole.ctor.label.of(n, k, 0, hi, hl0, {==}, ehi)

def whole.odd.shape(+n: Re.Nums, +k: Re.Bs(), +lo: U32, +hi: U32, hw: Re.Whole(n, Nt.Wd.odd{k}, lo, hi)) ->
  HiShape(hi, O.Right(hi, 7n), 0):
  (ok, p) = hw
  (_, hl0) = ok
  (_, ehi) = p
  whole.ctor.shape.of(n, k, 0, hi, hl0, {==}, ehi)

def whole.lab.label.of(+n: Re.Nums, +k: Re.Bs(), +lo: U32, hl0: Re.Label(n, k), +elo: {lo == Re.Number(n, Cd.Word32.label{k}) : U32}) ->
  Re.Label.at(n, k, lo):
  (+xk, +hl) = hl0
  +elo2 = Equal.trans(U32, lo, Re.Number(n, Cd.Word32.label{k}), xk, elo, num.label(n, k, xk, hl))
  %Equal.sym(U32, lo, xk, elo2) : Re.Label.at(n, k, _)
  hl

def whole.lab.label(+n: Re.Nums, +k: Re.Bs(), +lo: U32, +hi: U32, hw: Re.Whole(n, Nt.Wd.lab{k}, lo, hi)) ->
  Re.Label.at(n, k, lo):
  (ok, p) = hw
  (_, hl0) = ok
  (elo, _) = p
  whole.lab.label.of(n, k, lo, hl0, elo)

def whole.lab.shape(+n: Re.Nums, +k: Re.Bs(), +lo: U32, +hi: U32, hw: Re.Whole(n, Nt.Wd.lab{k}, lo, hi)) ->
  HiShape(hi, 5, 16):
  whole.const.shape(n, Nt.Wd.lab{k}, lo, hi, 5, 16, hw, {==}, {==}, {==})

def whole.nat.shape(+n: Re.Nums, +m: Nat, +lo: U32, +hi: U32, hw: Re.Whole(n, Nt.Wd.nat{m}, lo, hi)) ->
  HiShape(hi, 16, 16):
  whole.const.shape(n, Nt.Wd.nat{m}, lo, hi, 16, 16, hw, {==}, {==}, {==})

def whole.word.le(+n: Re.Nums, +m: Nat, +w0: Word(m), +lo: U32, +hi: U32, hw: Re.Whole(n, Nt.Wd.word{m, w0}, lo, hi)) ->
  {Nat.is_le(m, 32n) == True{} : Bool}:
  fit.ok(Nat.is_le(m, 32n), Nt.Wd.word{m, w0}, whole.fit(n, Nt.Wd.word{m, w0}, lo, hi, hw))

def whole.word.shape(+n: Re.Nums, +m: Nat, +w0: Word(m), +lo: U32, +hi: U32, +hw: Re.Whole(n, Nt.Wd.word{m, w0}, lo, hi)) ->
  HiShape(hi, Wo.Kind.word(m), 16):
  +hm = whole.word.le(n, m, w0, lo, hi, hw)
  whole.const.shape(n, Nt.Wd.word{m, w0}, lo, hi, Wo.Kind.word(m), 16, hw, {==}, word.kind.fits25(m, hm), {==})

def whole.word.kind(+n: Re.Nums, +m: Nat, +w0: Word(m), +lo: U32, +hi: U32, +hw: Re.Whole(n, Nt.Wd.word{m, w0}, lo, hi)) ->
  {O.Right(hi, 7n) == Wo.Kind.word(m) : U32}:
  shape.kind(hi, Wo.Kind.word(m), 16, whole.word.shape(n, m, w0, lo, hi, hw))

def whole.arr.lt24(+n: Re.Nums, +a: Nat, +s: Nat, +k0: Nat, +u: Bool, +lo: U32, +hi: U32, hw: Re.Whole(n, Nt.Wd.arr{a, s, k0, u}, lo, hi)) ->
  {U32.is_lt(U32.from_nat(Nt.Flat.code(s, k0)), 16777216) == True{} : Bool}:
  +hfit = fit.ok(Nt.Nat.fits8(a) && Nt.Flat.fits(s, k0), Nt.Wd.arr{a, s, k0, u}, whole.fit(n, Nt.Wd.arr{a, s, k0, u}, lo, hi, hw))
  flat.code.lt24(s, k0, K.and.r(Nt.Nat.fits8(a), Nt.Flat.fits(s, k0), hfit))

def whole.arr.shape(+n: Re.Nums, +a: Nat, +s: Nat, +k0: Nat, +u: Bool, +lo: U32, +hi: U32, +hw: Re.Whole(n, Nt.Wd.arr{a, s, k0, u}, lo, hi)) ->
  HiShape(hi, U32.or(16777216, U32.from_nat(Nt.Flat.code(s, k0))), Bool.pick(U32, u, 80, 16)):
  +hc = whole.arr.lt24(n, a, s, k0, u, lo, hi, hw)
  whole.const.shape(n, Nt.Wd.arr{a, s, k0, u}, lo, hi, U32.or(16777216, U32.from_nat(Nt.Flat.code(s, k0))), Bool.pick(U32, u, 80, 16), hw, {==},
    arr.kind.fits25(U32.from_nat(Nt.Flat.code(s, k0)), hc), arr.flags.fits(u))

def whole.arr.kind(+n: Re.Nums, +a: Nat, +s: Nat, +k0: Nat, +u: Bool, +lo: U32, +hi: U32, +hw: Re.Whole(n, Nt.Wd.arr{a, s, k0, u}, lo, hi)) ->
  {O.Right(hi, 7n) == U32.or(16777216, U32.from_nat(Nt.Flat.code(s, k0))) : U32}:
  shape.kind(hi, U32.or(16777216, U32.from_nat(Nt.Flat.code(s, k0))), Bool.pick(U32, u, 80, 16), whole.arr.shape(n, a, s, k0, u, lo, hi, hw))

def whole.hdr.fits(+n: Re.Nums, +m: Nat, +f: Nt.Fn, +lo: U32, +hi: U32, hw: Re.Whole(n, Nt.Wd.hdr{m, f}, lo, hi)) ->
  {N.fits(18n, m) == True{} : Bool}:
  (ok, _) = hw
  (_, hs) = ok
  (hm, _) = hs
  hm

def whole.hdr.shape(+n: Re.Nums, +m: Nat, +f: Nt.Fn, +lo: U32, +hi: U32, +hw: Re.Whole(n, Nt.Wd.hdr{m, f}, lo, hi)) ->
  HiShape(hi, U32.or(15, U32.shln(U32.from_nat(m), 6n)), 0):
  +hm = whole.hdr.fits(n, m, f, lo, hi, hw)
  whole.const.shape(n, Nt.Wd.hdr{m, f}, lo, hi, U32.or(15, U32.shln(U32.from_nat(m), 6n)), 0, hw, {==},
    lt24.fits25(U32.or(15, U32.shln(U32.from_nat(m), 6n)), hdr.kind.lt24(m, hm)), {==})

def whole.hdr.kind(+n: Re.Nums, +m: Nat, +f: Nt.Fn, +lo: U32, +hi: U32, +hw: Re.Whole(n, Nt.Wd.hdr{m, f}, lo, hi)) ->
  {O.Right(hi, 7n) == U32.or(15, U32.shln(U32.from_nat(m), 6n)) : U32}:
  shape.kind(hi, U32.or(15, U32.shln(U32.from_nat(m), 6n)), 0, whole.hdr.shape(n, m, f, lo, hi, hw))

def whole.ptr.pair.shape(+n: Re.Nums, +q: Bk.Quan, +d: Bool, +a: Nat, +u: Bool, +lo: U32, +hi: U32, hw: Re.Whole(n, Nt.Wd.ptr{Nt.Cell.pair{q}, d, a, u}, lo, hi)) ->
  HiShape(hi, Wo.Kind.pair(q), Cd.Ptr.flags(d, u, 2n)):
  whole.const.shape(n, Nt.Wd.ptr{Nt.Cell.pair{q}, d, a, u}, lo, hi, Wo.Kind.pair(q), Cd.Ptr.flags(d, u, 2n), hw, {==}, kind.pair.fits(q), ptr.flags.fits(d, u, 2n, {==}))

def whole.ptr.con.shape(+n: Re.Nums, +d: Bool, +a: Nat, +u: Bool, +lo: U32, +hi: U32, hw: Re.Whole(n, Nt.Wd.ptr{Nt.Cell.con{}, d, a, u}, lo, hi)) ->
  HiShape(hi, 9, Cd.Ptr.flags(d, u, 2n)):
  whole.const.shape(n, Nt.Wd.ptr{Nt.Cell.con{}, d, a, u}, lo, hi, 9, Cd.Ptr.flags(d, u, 2n), hw, {==}, {==}, ptr.flags.fits(d, u, 2n, {==}))

def whole.ptr.fun.shape(+n: Re.Nums, +d: Bool, +a: Nat, +u: Bool, +lo: U32, +hi: U32, hw: Re.Whole(n, Nt.Wd.ptr{Nt.Cell.fun{}, d, a, u}, lo, hi)) ->
  HiShape(hi, 10, Cd.Ptr.flags(d, u, 0n)):
  whole.const.shape(n, Nt.Wd.ptr{Nt.Cell.fun{}, d, a, u}, lo, hi, 10, Cd.Ptr.flags(d, u, 0n), hw, {==}, {==}, ptr.flags.fits(d, u, 0n, {==}))

def whole.ptr.exp.shape(+n: Re.Nums, +d: Bool, +a: Nat, +u: Bool, +lo: U32, +hi: U32, hw: Re.Whole(n, Nt.Wd.ptr{Nt.Cell.exp{}, d, a, u}, lo, hi)) ->
  HiShape(hi, 11, Cd.Ptr.flags(d, u, 0n)):
  whole.const.shape(n, Nt.Wd.ptr{Nt.Cell.exp{}, d, a, u}, lo, hi, 11, Cd.Ptr.flags(d, u, 0n), hw, {==}, {==}, ptr.flags.fits(d, u, 0n, {==}))

def whole.ptr.frame.shape(+n: Re.Nums, +d: Bool, +a: Nat, +u: Bool, +lo: U32, +hi: U32, hw: Re.Whole(n, Nt.Wd.ptr{Nt.Cell.frame{}, d, a, u}, lo, hi)) ->
  HiShape(hi, 12, Cd.Ptr.flags(d, u, 0n)):
  whole.const.shape(n, Nt.Wd.ptr{Nt.Cell.frame{}, d, a, u}, lo, hi, 12, Cd.Ptr.flags(d, u, 0n), hw, {==}, {==}, ptr.flags.fits(d, u, 0n, {==}))

def whole.rfl.shape(+n: Re.Nums, +lo: U32, +hi: U32, hw: Re.Whole(n, Nt.Wd.rfl{}, lo, hi)) -> HiShape(hi, 2, 16):
  whole.const.shape(n, Nt.Wd.rfl{}, lo, hi, 2, 16, hw, {==}, {==}, {==})

def whole.opq.shape(+n: Re.Nums, +lo: U32, +hi: U32, hw: Re.Whole(n, Nt.Wd.opq{}, lo, hi)) -> HiShape(hi, 3, 0):
  whole.const.shape(n, Nt.Wd.opq{}, lo, hi, 3, 0, hw, {==}, {==}, {==})

def whole.nil.shape(+n: Re.Nums, +lo: U32, +hi: U32, hw: Re.Whole(n, Nt.Wd.nil{}, lo, hi)) -> HiShape(hi, 4, 0):
  whole.const.shape(n, Nt.Wd.nil{}, lo, hi, 4, 0, hw, {==}, {==}, {==})

def whole.u32.shape(+n: Re.Nums, +w0: Word(32n), +lo: U32, +hi: U32, hw: Re.Whole(n, Nt.Wd.u32{w0}, lo, hi)) -> HiShape(hi, 17, 16):
  whole.const.shape(n, Nt.Wd.u32{w0}, lo, hi, 17, 16, hw, {==}, {==}, {==})

def whole.fun.shape(+n: Re.Nums, +f: Nt.Fn, +lo: U32, +hi: U32, hw: Re.Whole(n, Nt.Wd.fun{f}, lo, hi)) -> HiShape(hi, 10, 0):
  whole.const.shape(n, Nt.Wd.fun{f}, lo, hi, 10, 0, hw, {==}, {==}, {==})

def whole.exp.shape(+n: Re.Nums, +f: Nt.Fn, +lo: U32, +hi: U32, hw: Re.Whole(n, Nt.Wd.exp{f}, lo, hi)) -> HiShape(hi, 11, 0):
  whole.const.shape(n, Nt.Wd.exp{f}, lo, hi, 11, 0, hw, {==}, {==}, {==})

def whole.none.shape(+n: Re.Nums, +lo: U32, +hi: U32, hw: Re.Whole(n, Nt.Wd.none{}, lo, hi)) -> HiShape(hi, 33554431, 127):
  whole.const.shape(n, Nt.Wd.none{}, lo, hi, 33554431, 127, hw, {==}, fits25.max(), {==})

def whole.fwd.shape(+n: Re.Nums, +a: Nat, +lo: U32, +hi: U32, hw: Re.Whole(n, Nt.Wd.fwd{a}, lo, hi)) -> HiShape(hi, 13, 0):
  whole.const.shape(n, Nt.Wd.fwd{a}, lo, hi, 13, 0, hw, {==}, {==}, {==})

# Soundness for Test.eq and Test.lt (Sort.other)
# ----------------------------------------------

def adr.eq(+a: Nat, +b: Nat, +fa: {N.fits(32n, a) == True{} : Bool}, +fb: {N.fits(32n, b) == True{} : Bool}) ->
  {(U32.is_eq(U32.shln(U32.from_nat(a), 3n), U32.shln(U32.from_nat(b), 3n)) && U32.is_eq(U32.shrn(U32.from_nat(a), 29n), U32.shrn(U32.from_nat(b), 29n))) == Nat.is_eq(a, b) : Bool}:
  +e1 = bool.and.comm(U32.is_eq(U32.shln(U32.from_nat(a), 3n), U32.shln(U32.from_nat(b), 3n)), U32.is_eq(U32.shrn(U32.from_nat(a), 29n), U32.shrn(U32.from_nat(b), 29n)))
  +e2 = Ei.eq(U32.shrn(U32.from_nat(a), 29n), U32.shln(U32.from_nat(a), 3n), Q.times2(3n, a),
    U32.shrn(U32.from_nat(b), 29n), U32.shln(U32.from_nat(b), 3n), Q.times2(3n, b), Ei.eight(a, fa), Ei.eight(b, fb))
  +e3 = Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), Nat.cmp(Q.times2(3n, a), Q.times2(3n, b)), Nat.cmp(a, b),
    Equal.trans(Cmp, Nat.cmp(Nat.double(Nat.double(Nat.double(a))), Nat.double(Nat.double(Nat.double(b)))),
      Nat.cmp(Nat.double(Nat.double(a)), Nat.double(Nat.double(b))), Nat.cmp(a, b),
      Q.cmp.even(Nat.double(Nat.double(a)), Nat.double(Nat.double(b))),
      Equal.trans(Cmp, Nat.cmp(Nat.double(Nat.double(a)), Nat.double(Nat.double(b))), Nat.cmp(Nat.double(a), Nat.double(b)), Nat.cmp(a, b),
        Q.cmp.even(Nat.double(a), Nat.double(b)), Q.cmp.even(a, b))))
  Equal.trans(Bool, U32.is_eq(U32.shln(U32.from_nat(a), 3n), U32.shln(U32.from_nat(b), 3n)) && U32.is_eq(U32.shrn(U32.from_nat(a), 29n), U32.shrn(U32.from_nat(b), 29n)),
    Nat.is_eq(Q.times2(3n, a), Q.times2(3n, b)), Nat.is_eq(a, b),
    Equal.trans(Bool, U32.is_eq(U32.shln(U32.from_nat(a), 3n), U32.shln(U32.from_nat(b), 3n)) && U32.is_eq(U32.shrn(U32.from_nat(a), 29n), U32.shrn(U32.from_nat(b), 29n)),
      U32.is_eq(U32.shrn(U32.from_nat(a), 29n), U32.shrn(U32.from_nat(b), 29n)) && U32.is_eq(U32.shln(U32.from_nat(a), 3n), U32.shln(U32.from_nat(b), 3n)),
      Nat.is_eq(Q.times2(3n, a), Q.times2(3n, b)), e1, e2), e3)

def adr.lt(+a: Nat, +b: Nat, +fa: {N.fits(32n, a) == True{} : Bool}, +fb: {N.fits(32n, b) == True{} : Bool}) ->
  {U321.Lt(U32.shrn(U32.from_nat(a), 29n), U32.shln(U32.from_nat(a), 3n), U32.shrn(U32.from_nat(b), 29n), U32.shln(U32.from_nat(b), 3n)) == Nat.is_lt(a, b) : Bool}:
  +e1 = Ei.lt(U32.shrn(U32.from_nat(a), 29n), U32.shln(U32.from_nat(a), 3n), Q.times2(3n, a),
    U32.shrn(U32.from_nat(b), 29n), U32.shln(U32.from_nat(b), 3n), Q.times2(3n, b), Ei.eight(a, fa), Ei.eight(b, fb))
  +e2 = Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), Nat.cmp(Q.times2(3n, a), Q.times2(3n, b)), Nat.cmp(a, b),
    Equal.trans(Cmp, Nat.cmp(Nat.double(Nat.double(Nat.double(a))), Nat.double(Nat.double(Nat.double(b)))),
      Nat.cmp(Nat.double(Nat.double(a)), Nat.double(Nat.double(b))), Nat.cmp(a, b),
      Q.cmp.even(Nat.double(Nat.double(a)), Nat.double(Nat.double(b))),
      Equal.trans(Cmp, Nat.cmp(Nat.double(Nat.double(a)), Nat.double(Nat.double(b))), Nat.cmp(Nat.double(a), Nat.double(b)), Nat.cmp(a, b),
        Q.cmp.even(Nat.double(a), Nat.double(b)), Q.cmp.even(a, b))))
  Equal.trans(Bool, U321.Lt(U32.shrn(U32.from_nat(a), 29n), U32.shln(U32.from_nat(a), 3n), U32.shrn(U32.from_nat(b), 29n), U32.shln(U32.from_nat(b), 3n)),
    Nat.is_lt(Q.times2(3n, a), Q.times2(3n, b)), Nat.is_lt(a, b), e1, e2)

def num.eq(+a: Nat, +b: Nat, +fa: {N.fits(32n, a) == True{} : Bool}, +fb: {N.fits(32n, b) == True{} : Bool}) ->
  {U32.is_eq(U32.from_nat(a), U32.from_nat(b)) == Nat.is_eq(a, b) : Bool}:
  %Equal.sym(U32, U32.from_nat(a), U32{N.from(32n, a)}, N.u32.from(a)) : {U32.is_eq(_, U32.from_nat(b)) == Nat.is_eq(a, b) : Bool}
  %Equal.sym(U32, U32.from_nat(b), U32{N.from(32n, b)}, N.u32.from(b)) : {U32.is_eq(U32{N.from(32n, a)}, _) == Nat.is_eq(a, b) : Bool}
  Nu.eq(a, b, fa, fb)

def num.lt(+a: Nat, +b: Nat, +fa: {N.fits(32n, a) == True{} : Bool}, +fb: {N.fits(32n, b) == True{} : Bool}) ->
  {U32.is_lt(U32.from_nat(a), U32.from_nat(b)) == Nat.is_lt(a, b) : Bool}:
  %Equal.sym(U32, U32.from_nat(a), U32{N.from(32n, a)}, N.u32.from(a)) : {U32.is_lt(_, U32.from_nat(b)) == Nat.is_lt(a, b) : Bool}
  %Equal.sym(U32, U32.from_nat(b), U32{N.from(32n, b)}, N.u32.from(b)) : {U32.is_lt(U32{N.from(32n, a)}, _) == Nat.is_lt(a, b) : Bool}
  Nu.lt(a, b, fa, fb)

def sound.eq.adr(+n: Re.Nums, +a: Nat, y: Nt.Wd, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +b: Bool,
  +hx0: Re.Whole(n, Nt.Wd.adr{a}, x1, x2), hy: Re.Is(n, y, y1, y2),
  hrun: {Nt.Test.run(Nt.Test.eq{}, Nt.Wd.adr{a}, y) == Some{b} : Maybe<&2, Bool>}) ->
  {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}:
  match y hy hrun:
    case Nt.Wd.adr{+c} +hy0 hr:
      +eb = K.some.inj(Bool, Nat.is_eq(a, c), b, hr)
      +fa = Equal.trans(Bool, N.fits(32n, a), Nt.Nat.fits(a), True{}, Equal.sym(Bool, Nt.Nat.fits(a), N.fits(32n, a), nat.fits.eq(a)), fit.ok(Nt.Nat.fits(a), Nt.Wd.adr{a}, whole.fit(n, Nt.Wd.adr{a}, x1, x2, hx0)))
      +fc = Equal.trans(Bool, N.fits(32n, c), Nt.Nat.fits(c), True{}, Equal.sym(Bool, Nt.Nat.fits(c), N.fits(32n, c), nat.fits.eq(c)), fit.ok(Nt.Nat.fits(c), Nt.Wd.adr{c}, whole.fit(n, Nt.Wd.adr{c}, y1, y2, hy0)))
      %Equal.sym(U32, x1, U32.shln(U32.from_nat(a), 3n), whole.lo.eq(n, Nt.Wd.adr{a}, x1, x2, U32.shln(U32.from_nat(a), 3n), hx0, {==})) : {(U32.is_eq(_, y1) && U32.is_eq(x2, y2)) == b : Bool}
      %Equal.sym(U32, x2, U32.shrn(U32.from_nat(a), 29n), whole.hi.eq(n, Nt.Wd.adr{a}, x1, x2, U32.shrn(U32.from_nat(a), 29n), hx0, {==})) : {(U32.is_eq(U32.shln(U32.from_nat(a), 3n), y1) && U32.is_eq(_, y2)) == b : Bool}
      %Equal.sym(U32, y1, U32.shln(U32.from_nat(c), 3n), whole.lo.eq(n, Nt.Wd.adr{c}, y1, y2, U32.shln(U32.from_nat(c), 3n), hy0, {==})) : {(U32.is_eq(U32.shln(U32.from_nat(a), 3n), _) && U32.is_eq(U32.shrn(U32.from_nat(a), 29n), y2)) == b : Bool}
      %Equal.sym(U32, y2, U32.shrn(U32.from_nat(c), 29n), whole.hi.eq(n, Nt.Wd.adr{c}, y1, y2, U32.shrn(U32.from_nat(c), 29n), hy0, {==})) : {(U32.is_eq(U32.shln(U32.from_nat(a), 3n), U32.shln(U32.from_nat(c), 3n)) && U32.is_eq(U32.shrn(U32.from_nat(a), 29n), _)) == b : Bool}
      Equal.trans(Bool, U32.is_eq(U32.shln(U32.from_nat(a), 3n), U32.shln(U32.from_nat(c), 3n)) && U32.is_eq(U32.shrn(U32.from_nat(a), 29n), U32.shrn(U32.from_nat(c), 29n)), Nat.is_eq(a, c), b, adr.eq(a, c, fa, fc), eb)
    case Nt.Wd.ptr{_, _, _, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.ctor{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.odd{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.lab{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.rfl{} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.opq{} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.nil{} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.nat{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.word{_, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.u32{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.fun{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.exp{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.arr{_, _, _, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.none{} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.hdr{_, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.fwd{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.num{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.slot{_, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.raw{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.flat{_, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)

def sound.eq.num(+n: Re.Nums, +a: Nat, y: Nt.Wd, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +b: Bool,
  +hx0: Re.Whole(n, Nt.Wd.num{a}, x1, x2), hy: Re.Is(n, y, y1, y2),
  hrun: {Nt.Test.run(Nt.Test.eq{}, Nt.Wd.num{a}, y) == Some{b} : Maybe<&2, Bool>}) ->
  {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}:
  match y hy hrun:
    case Nt.Wd.num{+c} +hy0 hr:
      +eb = K.some.inj(Bool, Nat.is_eq(a, c), b, hr)
      +fa = Equal.trans(Bool, N.fits(32n, a), Nt.Nat.fits(a), True{}, Equal.sym(Bool, Nt.Nat.fits(a), N.fits(32n, a), nat.fits.eq(a)), fit.ok(Nt.Nat.fits(a), Nt.Wd.num{a}, whole.fit(n, Nt.Wd.num{a}, x1, x2, hx0)))
      +fc = Equal.trans(Bool, N.fits(32n, c), Nt.Nat.fits(c), True{}, Equal.sym(Bool, Nt.Nat.fits(c), N.fits(32n, c), nat.fits.eq(c)), fit.ok(Nt.Nat.fits(c), Nt.Wd.num{c}, whole.fit(n, Nt.Wd.num{c}, y1, y2, hy0)))
      %Equal.sym(U32, x1, U32.from_nat(a), whole.lo.eq(n, Nt.Wd.num{a}, x1, x2, U32.from_nat(a), hx0, {==})) : {(U32.is_eq(_, y1) && U32.is_eq(x2, y2)) == b : Bool}
      %Equal.sym(U32, x2, 0, whole.hi.eq(n, Nt.Wd.num{a}, x1, x2, 0, hx0, {==})) : {(U32.is_eq(U32.from_nat(a), y1) && U32.is_eq(_, y2)) == b : Bool}
      %Equal.sym(U32, y1, U32.from_nat(c), whole.lo.eq(n, Nt.Wd.num{c}, y1, y2, U32.from_nat(c), hy0, {==})) : {(U32.is_eq(U32.from_nat(a), _) && U32.is_eq(0, y2)) == b : Bool}
      %Equal.sym(U32, y2, 0, whole.hi.eq(n, Nt.Wd.num{c}, y1, y2, 0, hy0, {==})) : {(U32.is_eq(U32.from_nat(a), U32.from_nat(c)) && U32.is_eq(0, _)) == b : Bool}
      Equal.trans(Bool, U32.is_eq(U32.from_nat(a), U32.from_nat(c)) && True{}, Nat.is_eq(a, c), b,
        Equal.trans(Bool, U32.is_eq(U32.from_nat(a), U32.from_nat(c)) && True{}, U32.is_eq(U32.from_nat(a), U32.from_nat(c)), Nat.is_eq(a, c),
          K.and.t(U32.is_eq(U32.from_nat(a), U32.from_nat(c))), num.eq(a, c, fa, fc)), eb)
    case Nt.Wd.ptr{_, _, _, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.ctor{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.odd{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.lab{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.rfl{} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.opq{} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.nil{} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.nat{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.word{_, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.u32{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.fun{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.exp{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.arr{_, _, _, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.none{} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.hdr{_, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.fwd{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.adr{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.slot{_, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.raw{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.flat{_, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)

def sound.eq(+n: Re.Nums, x: Nt.Wd, +y: Nt.Wd, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +b: Bool,
  hx: Re.Is(n, x, x1, x2), hy: Re.Is(n, y, y1, y2), hrun: {Nt.Test.run(Nt.Test.eq{}, x, y) == Some{b} : Maybe<&2, Bool>}) ->
  {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}:
  match x hx hrun:
    case Nt.Wd.adr{+a} hx0 hr:
      sound.eq.adr(n, a, y, x1, x2, y1, y2, b, hx0, hy, hr)
    case Nt.Wd.num{+a} hx0 hr:
      sound.eq.num(n, a, y, x1, x2, y1, y2, b, hx0, hy, hr)
    case Nt.Wd.ptr{_, _, _, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.ctor{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.odd{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.lab{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.rfl{} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.opq{} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.nil{} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.nat{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.word{_, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.u32{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.fun{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.exp{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.arr{_, _, _, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.none{} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.hdr{_, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.fwd{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.slot{_, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.raw{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.flat{_, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)

def sound.lt.adr(+n: Re.Nums, +a: Nat, y: Nt.Wd, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +b: Bool,
  +hx0: Re.Whole(n, Nt.Wd.adr{a}, x1, x2), hy: Re.Is(n, y, y1, y2),
  hrun: {Nt.Test.run(Nt.Test.lt{}, Nt.Wd.adr{a}, y) == Some{b} : Maybe<&2, Bool>}) ->
  {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}:
  match y hy hrun:
    case Nt.Wd.adr{+c} +hy0 hr:
      +eb = K.some.inj(Bool, Nat.is_lt(a, c), b, hr)
      +fa = Equal.trans(Bool, N.fits(32n, a), Nt.Nat.fits(a), True{}, Equal.sym(Bool, Nt.Nat.fits(a), N.fits(32n, a), nat.fits.eq(a)), fit.ok(Nt.Nat.fits(a), Nt.Wd.adr{a}, whole.fit(n, Nt.Wd.adr{a}, x1, x2, hx0)))
      +fc = Equal.trans(Bool, N.fits(32n, c), Nt.Nat.fits(c), True{}, Equal.sym(Bool, Nt.Nat.fits(c), N.fits(32n, c), nat.fits.eq(c)), fit.ok(Nt.Nat.fits(c), Nt.Wd.adr{c}, whole.fit(n, Nt.Wd.adr{c}, y1, y2, hy0)))
      %Equal.sym(U32, x1, U32.shln(U32.from_nat(a), 3n), whole.lo.eq(n, Nt.Wd.adr{a}, x1, x2, U32.shln(U32.from_nat(a), 3n), hx0, {==})) : {(U32.is_lt(x2, y2) || (U32.is_eq(x2, y2) && U32.is_lt(_, y1))) == b : Bool}
      %Equal.sym(U32, x2, U32.shrn(U32.from_nat(a), 29n), whole.hi.eq(n, Nt.Wd.adr{a}, x1, x2, U32.shrn(U32.from_nat(a), 29n), hx0, {==})) : {(U32.is_lt(_, y2) || (U32.is_eq(_, y2) && U32.is_lt(U32.shln(U32.from_nat(a), 3n), y1))) == b : Bool}
      %Equal.sym(U32, y1, U32.shln(U32.from_nat(c), 3n), whole.lo.eq(n, Nt.Wd.adr{c}, y1, y2, U32.shln(U32.from_nat(c), 3n), hy0, {==})) : {(U32.is_lt(U32.shrn(U32.from_nat(a), 29n), y2) || (U32.is_eq(U32.shrn(U32.from_nat(a), 29n), y2) && U32.is_lt(U32.shln(U32.from_nat(a), 3n), _))) == b : Bool}
      %Equal.sym(U32, y2, U32.shrn(U32.from_nat(c), 29n), whole.hi.eq(n, Nt.Wd.adr{c}, y1, y2, U32.shrn(U32.from_nat(c), 29n), hy0, {==})) : {(U32.is_lt(U32.shrn(U32.from_nat(a), 29n), _) || (U32.is_eq(U32.shrn(U32.from_nat(a), 29n), _) && U32.is_lt(U32.shln(U32.from_nat(a), 3n), U32.shln(U32.from_nat(c), 3n)))) == b : Bool}
      Equal.trans(Bool, U321.Lt(U32.shrn(U32.from_nat(a), 29n), U32.shln(U32.from_nat(a), 3n), U32.shrn(U32.from_nat(c), 29n), U32.shln(U32.from_nat(c), 3n)), Nat.is_lt(a, c), b, adr.lt(a, c, fa, fc), eb)
    case Nt.Wd.ptr{_, _, _, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.ctor{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.odd{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.lab{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.rfl{} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.opq{} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.nil{} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.nat{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.word{_, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.u32{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.fun{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.exp{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.arr{_, _, _, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.none{} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.hdr{_, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.fwd{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.num{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.slot{_, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.raw{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.flat{_, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)

def sound.lt.num(+n: Re.Nums, +a: Nat, y: Nt.Wd, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +b: Bool,
  +hx0: Re.Whole(n, Nt.Wd.num{a}, x1, x2), hy: Re.Is(n, y, y1, y2),
  hrun: {Nt.Test.run(Nt.Test.lt{}, Nt.Wd.num{a}, y) == Some{b} : Maybe<&2, Bool>}) ->
  {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}:
  match y hy hrun:
    case Nt.Wd.num{+c} +hy0 hr:
      +eb = K.some.inj(Bool, Nat.is_lt(a, c), b, hr)
      +fa = Equal.trans(Bool, N.fits(32n, a), Nt.Nat.fits(a), True{}, Equal.sym(Bool, Nt.Nat.fits(a), N.fits(32n, a), nat.fits.eq(a)), fit.ok(Nt.Nat.fits(a), Nt.Wd.num{a}, whole.fit(n, Nt.Wd.num{a}, x1, x2, hx0)))
      +fc = Equal.trans(Bool, N.fits(32n, c), Nt.Nat.fits(c), True{}, Equal.sym(Bool, Nt.Nat.fits(c), N.fits(32n, c), nat.fits.eq(c)), fit.ok(Nt.Nat.fits(c), Nt.Wd.num{c}, whole.fit(n, Nt.Wd.num{c}, y1, y2, hy0)))
      %Equal.sym(U32, x1, U32.from_nat(a), whole.lo.eq(n, Nt.Wd.num{a}, x1, x2, U32.from_nat(a), hx0, {==})) : {(U32.is_lt(x2, y2) || (U32.is_eq(x2, y2) && U32.is_lt(_, y1))) == b : Bool}
      %Equal.sym(U32, x2, 0, whole.hi.eq(n, Nt.Wd.num{a}, x1, x2, 0, hx0, {==})) : {(U32.is_lt(_, y2) || (U32.is_eq(_, y2) && U32.is_lt(U32.from_nat(a), y1))) == b : Bool}
      %Equal.sym(U32, y1, U32.from_nat(c), whole.lo.eq(n, Nt.Wd.num{c}, y1, y2, U32.from_nat(c), hy0, {==})) : {(U32.is_lt(0, y2) || (U32.is_eq(0, y2) && U32.is_lt(U32.from_nat(a), _))) == b : Bool}
      %Equal.sym(U32, y2, 0, whole.hi.eq(n, Nt.Wd.num{c}, y1, y2, 0, hy0, {==})) : {(U32.is_lt(0, _) || (U32.is_eq(0, _) && U32.is_lt(U32.from_nat(a), U32.from_nat(c)))) == b : Bool}
      Equal.trans(Bool, U32.is_lt(U32.from_nat(a), U32.from_nat(c)), Nat.is_lt(a, c), b, num.lt(a, c, fa, fc), eb)
    case Nt.Wd.ptr{_, _, _, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.ctor{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.odd{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.lab{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.rfl{} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.opq{} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.nil{} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.nat{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.word{_, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.u32{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.fun{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.exp{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.arr{_, _, _, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.none{} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.hdr{_, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.fwd{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.adr{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.slot{_, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.raw{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.flat{_, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)

def sound.lt(+n: Re.Nums, x: Nt.Wd, +y: Nt.Wd, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +b: Bool,
  hx: Re.Is(n, x, x1, x2), hy: Re.Is(n, y, y1, y2), hrun: {Nt.Test.run(Nt.Test.lt{}, x, y) == Some{b} : Maybe<&2, Bool>}) ->
  {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}:
  match x hx hrun:
    case Nt.Wd.adr{+a} hx0 hr:
      sound.lt.adr(n, a, y, x1, x2, y1, y2, b, hx0, hy, hr)
    case Nt.Wd.num{+a} hx0 hr:
      sound.lt.num(n, a, y, x1, x2, y1, y2, b, hx0, hy, hr)
    case Nt.Wd.ptr{_, _, _, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.ctor{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.odd{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.lab{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.rfl{} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.opq{} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.nil{} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.nat{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.word{_, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.u32{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.fun{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.exp{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.arr{_, _, _, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.none{} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.hdr{_, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.fwd{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.slot{_, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.raw{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.flat{_, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)

# Soundness for single-kind range tests: is_ctor, is_pair, pair, live, fun, exp, is_lab, con, num, fwd
# ----------------------------------------------------------------------------------------------------

def kind.eq.lt(+k: U32, +c: U32, h: {U32.is_lt(k, c) == True{} : Bool}) -> {U32.is_lt(U32.sub(k, c), 1) == False{} : Bool}:
  Equal.trans(Bool, U32.is_lt(U32.sub(k, c), 1), U32.is_eq(k, c), False{}, sub.lt.one(k, c), Q.lt.ne(k, c, h))

def kind.eq.gt(+k: U32, +c: U32, h: {U32.is_lt(c, k) == True{} : Bool}) -> {U32.is_lt(U32.sub(k, c), 1) == False{} : Bool}:
  Equal.trans(Bool, U32.is_lt(U32.sub(k, c), 1), U32.is_eq(k, c), False{}, sub.lt.one(k, c), Q.eq.sym(c, k, False{}, Q.lt.ne(c, k, h)))

# Helper: any label xk (63 < xk < 2^24) is in [16, 2^25) and >= 51
def label.ge16(+xk: U32, h63: {U32.is_lt(63, xk) == True{} : Bool}) -> {U32.is_le(16, xk) == True{} : Bool}:
  u32.lt.le(16, xk, Q.lt.trans(16, 63, xk, {==}, h63))

def label.ge64(+xk: U32, h63: {U32.is_lt(63, xk) == True{} : Bool}) -> {U32.is_le(64, xk) == True{} : Bool}:
  nat.le.u32(64, xk, K.lt.le(63n, U32.to_nat(xk), Q.lt.nat(63, xk, h63)))

def label.lt25(+xk: U32, h24: {U32.is_lt(xk, 16777216) == True{} : Bool}) -> {U32.is_lt(xk, 33554432) == True{} : Bool}:
  Q.lt.trans(xk, 16777216, 33554432, h24, {==})

# Test.is_ctor: kind in [16, 2^25)
def sound.is_ctor(+n: Re.Nums, x: Nt.Wd, +y: Nt.Wd, +x1: U32, +x2: U32, +b: Bool,
  hx: Re.Is(n, x, x1, x2), hrun: {Nt.Test.run(Nt.Test.is_ctor{}, x, y) == Some{b} : Maybe<&2, Bool>}) ->
  {TestVal(Ma.Op.kind{}, x1, x2, 16, 33554416) == b : Bool}:
  match x hx hrun:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +m}, +d, +a, +u} hx0 hr:
      +hl = whole.ptr.ctor.label(n, k, m, d, a, u, x1, x2, hx0)
      +h63 = label.at.gt63(n, k, O.Right(x2, 7n), hl)
      +h24 = label.at.lt24(n, k, O.Right(x2, 7n), hl)
      Equal.trans(Bool, U32.is_lt(U32.sub(O.Right(x2, 7n), 16), 33554416), True{}, b,
        range.in(O.Right(x2, 7n), 16, 33554416, 33554432, {==}, {==}, label.ge16(O.Right(x2, 7n), h63), label.lt25(O.Right(x2, 7n), h24)), K.some.inj(Bool, True{}, b, hr))
    case Nt.Wd.ptr{Nt.Cell.pair{+q}, +d, +a, +u} hx0 hr:
      +hs = whole.ptr.pair.shape(n, q, d, a, u, x1, x2, hx0)
      %Equal.sym(U32, O.Right(x2, 7n), Wo.Kind.pair(q), shape.kind(x2, Wo.Kind.pair(q), Cd.Ptr.flags(d, u, 2n), hs)) : {U32.is_lt(U32.sub(_, 16), 33554416) == b : Bool}
      Equal.trans(Bool, U32.is_lt(U32.sub(Wo.Kind.pair(q), 16), 33554416), False{}, b,
        range.lo(Wo.Kind.pair(q), 16, 33554416, {==}, {==}, kind.pair.lt16(q)), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +u} hx0 hr:
      +hs = whole.ptr.con.shape(n, d, a, u, x1, x2, hx0)
      %Equal.sym(U32, O.Right(x2, 7n), 9, shape.kind(x2, 9, Cd.Ptr.flags(d, u, 2n), hs)) : {U32.is_lt(U32.sub(_, 16), 33554416) == b : Bool}
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +u} hx0 hr:
      +hs = whole.ptr.fun.shape(n, d, a, u, x1, x2, hx0)
      %Equal.sym(U32, O.Right(x2, 7n), 10, shape.kind(x2, 10, Cd.Ptr.flags(d, u, 0n), hs)) : {U32.is_lt(U32.sub(_, 16), 33554416) == b : Bool}
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +u} hx0 hr:
      +hs = whole.ptr.exp.shape(n, d, a, u, x1, x2, hx0)
      %Equal.sym(U32, O.Right(x2, 7n), 11, shape.kind(x2, 11, Cd.Ptr.flags(d, u, 0n), hs)) : {U32.is_lt(U32.sub(_, 16), 33554416) == b : Bool}
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +u} hx0 hr:
      +hs = whole.ptr.frame.shape(n, d, a, u, x1, x2, hx0)
      %Equal.sym(U32, O.Right(x2, 7n), 12, shape.kind(x2, 12, Cd.Ptr.flags(d, u, 0n), hs)) : {U32.is_lt(U32.sub(_, 16), 33554416) == b : Bool}
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.ctor{+k} hx0 hr:
      +hl = whole.ctor.label(n, k, x1, x2, hx0)
      +h63 = label.at.gt63(n, k, O.Right(x2, 7n), hl)
      +h24 = label.at.lt24(n, k, O.Right(x2, 7n), hl)
      Equal.trans(Bool, U32.is_lt(U32.sub(O.Right(x2, 7n), 16), 33554416), True{}, b,
        range.in(O.Right(x2, 7n), 16, 33554416, 33554432, {==}, {==}, label.ge16(O.Right(x2, 7n), h63), label.lt25(O.Right(x2, 7n), h24)), K.some.inj(Bool, True{}, b, hr))
    case Nt.Wd.odd{+k} hx0 hr:
      +hl = whole.odd.label(n, k, x1, x2, hx0)
      +h63 = label.at.gt63(n, k, O.Right(x2, 7n), hl)
      +h24 = label.at.lt24(n, k, O.Right(x2, 7n), hl)
      Equal.trans(Bool, U32.is_lt(U32.sub(O.Right(x2, 7n), 16), 33554416), True{}, b,
        range.in(O.Right(x2, 7n), 16, 33554416, 33554432, {==}, {==}, label.ge16(O.Right(x2, 7n), h63), label.lt25(O.Right(x2, 7n), h24)), K.some.inj(Bool, True{}, b, hr))
    case Nt.Wd.lab{+k} hx0 hr:
      +hs = whole.lab.shape(n, k, x1, x2, hx0)
      %Equal.sym(U32, O.Right(x2, 7n), 5, shape.kind(x2, 5, 16, hs)) : {U32.is_lt(U32.sub(_, 16), 33554416) == b : Bool}
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.rfl{} hx0 hr:
      +hs = whole.rfl.shape(n, x1, x2, hx0)
      %Equal.sym(U32, O.Right(x2, 7n), 2, shape.kind(x2, 2, 16, hs)) : {U32.is_lt(U32.sub(_, 16), 33554416) == b : Bool}
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.opq{} hx0 hr:
      +hs = whole.opq.shape(n, x1, x2, hx0)
      %Equal.sym(U32, O.Right(x2, 7n), 3, shape.kind(x2, 3, 0, hs)) : {U32.is_lt(U32.sub(_, 16), 33554416) == b : Bool}
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.nil{} hx0 hr:
      +hs = whole.nil.shape(n, x1, x2, hx0)
      %Equal.sym(U32, O.Right(x2, 7n), 4, shape.kind(x2, 4, 0, hs)) : {U32.is_lt(U32.sub(_, 16), 33554416) == b : Bool}
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.nat{0n} hx0 hr:
      +hs = whole.nat.shape(n, 0n, x1, x2, hx0)
      %Equal.sym(U32, O.Right(x2, 7n), 16, shape.kind(x2, 16, 16, hs)) : {U32.is_lt(U32.sub(_, 16), 33554416) == b : Bool}
      K.some.inj(Bool, True{}, b, hr)
    case Nt.Wd.nat{1n++m} hx0 hr:
      +hs = whole.nat.shape(n, 1n+m, x1, x2, hx0)
      %Equal.sym(U32, O.Right(x2, 7n), 16, shape.kind(x2, 16, 16, hs)) : {U32.is_lt(U32.sub(_, 16), 33554416) == b : Bool}
      K.some.inj(Bool, True{}, b, hr)
    case Nt.Wd.word{0n, +w0} +hx0 hr:
      +hm = whole.word.le(n, 0n, w0, x1, x2, hx0)
      %Equal.sym(U32, O.Right(x2, 7n), Wo.Kind.word(0n), whole.word.kind(n, 0n, w0, x1, x2, hx0)) : {U32.is_lt(U32.sub(_, 16), 33554416) == b : Bool}
      Equal.trans(Bool, U32.is_lt(U32.sub(Wo.Kind.word(0n), 16), 33554416), True{}, b,
        range.in(Wo.Kind.word(0n), 16, 33554416, 33554432, {==}, {==}, u32.le.trans(16, 18, Wo.Kind.word(0n), {==}, word.kind.ge18(0n, hm)), Q.lt.trans(Wo.Kind.word(0n), 16777216, 33554432, word.kind.lt24(0n, hm), {==})),
        K.some.inj(Bool, True{}, b, hr))
    case Nt.Wd.word{1n++p, +w0} +hx0 hr:
      +hm = whole.word.le(n, 1n+p, w0, x1, x2, hx0)
      %Equal.sym(U32, O.Right(x2, 7n), Wo.Kind.word(1n+p), whole.word.kind(n, 1n+p, w0, x1, x2, hx0)) : {U32.is_lt(U32.sub(_, 16), 33554416) == b : Bool}
      Equal.trans(Bool, U32.is_lt(U32.sub(Wo.Kind.word(1n+p), 16), 33554416), True{}, b,
        range.in(Wo.Kind.word(1n+p), 16, 33554416, 33554432, {==}, {==}, u32.le.trans(16, 18, Wo.Kind.word(1n+p), {==}, word.kind.ge18(1n+p, hm)), Q.lt.trans(Wo.Kind.word(1n+p), 16777216, 33554432, word.kind.lt24(1n+p, hm), {==})),
        K.some.inj(Bool, True{}, b, hr))
    case Nt.Wd.u32{+w0} hx0 hr:
      +hs = whole.u32.shape(n, w0, x1, x2, hx0)
      %Equal.sym(U32, O.Right(x2, 7n), 17, shape.kind(x2, 17, 16, hs)) : {U32.is_lt(U32.sub(_, 16), 33554416) == b : Bool}
      K.some.inj(Bool, True{}, b, hr)
    case Nt.Wd.fun{+f} hx0 hr:
      +hs = whole.fun.shape(n, f, x1, x2, hx0)
      %Equal.sym(U32, O.Right(x2, 7n), 10, shape.kind(x2, 10, 0, hs)) : {U32.is_lt(U32.sub(_, 16), 33554416) == b : Bool}
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.exp{+f} hx0 hr:
      +hs = whole.exp.shape(n, f, x1, x2, hx0)
      %Equal.sym(U32, O.Right(x2, 7n), 11, shape.kind(x2, 11, 0, hs)) : {U32.is_lt(U32.sub(_, 16), 33554416) == b : Bool}
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.arr{+a, +s, +k, +u} +hx0 hr:
      +hc = whole.arr.lt24(n, a, s, k, u, x1, x2, hx0)
      +ak = U32.or(16777216, U32.from_nat(Nt.Flat.code(s, k)))
      %Equal.sym(U32, O.Right(x2, 7n), ak, whole.arr.kind(n, a, s, k, u, x1, x2, hx0)) : {U32.is_lt(U32.sub(_, 16), 33554416) == b : Bool}
      Equal.trans(Bool, U32.is_lt(U32.sub(ak, 16), 33554416), True{}, b,
        range.in(ak, 16, 33554416, 33554432, {==}, {==}, u32.le.trans(16, 16777216, ak, {==}, arr.kind.ge24(U32.from_nat(Nt.Flat.code(s, k)), hc)), arr.kind.lt25(U32.from_nat(Nt.Flat.code(s, k)), hc)),
        K.some.inj(Bool, True{}, b, hr))
    case Nt.Wd.none{} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.kind{}, x1, x2, 16, 33554416) == b : Bool}, b, hr)
    case Nt.Wd.hdr{_, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.kind{}, x1, x2, 16, 33554416) == b : Bool}, b, hr)
    case Nt.Wd.fwd{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.kind{}, x1, x2, 16, 33554416) == b : Bool}, b, hr)
    case Nt.Wd.adr{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.kind{}, x1, x2, 16, 33554416) == b : Bool}, b, hr)
    case Nt.Wd.num{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.kind{}, x1, x2, 16, 33554416) == b : Bool}, b, hr)
    case Nt.Wd.slot{_, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.kind{}, x1, x2, 16, 33554416) == b : Bool}, b, hr)
    case Nt.Wd.raw{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.kind{}, x1, x2, 16, 33554416) == b : Bool}, b, hr)
    case Nt.Wd.flat{_, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.kind{}, x1, x2, 16, 33554416) == b : Bool}, b, hr)

# Universal kind-range predicate on Sort.value + Sort.none words:
# Handles is_pair (6, 3, 9), live (7, 2, 9), pair(q) (c, 1, c+1), fun (10, 1, 11), exp (11, 1, 12),
# is_lab (5, 1, 6), con (9, 1, 10), num(nat/u32/word), and bits-y (18, 32, 50)!
# Given any (a, c, d) with 1 <= a <= d <= 51, d - a == c, c <= 0 - a, and a small check on constants:
# every word with kind >= 64 (ctor/odd/ptr-ctor/arr/none) automatically gives False via range.hi!
def kind.ge51.range(+k: U32, +a: U32, +c: U32, +d: U32,
  +had: {U32.is_le(a, d) == True{} : Bool},
  +edc: {U32.sub(d, a) == c : U32},
  +hd51: {U32.is_le(d, 51) == True{} : Bool},
  +hk64: {U32.is_le(64, k) == True{} : Bool}) -> {U32.is_lt(U32.sub(k, a), c) == False{} : Bool}:
  range.hi(k, a, c, d, had, edc, u32.le.trans(d, 51, k, hd51, u32.le.trans(51, 64, k, {==}, hk64)))

def Below18(w: Nt.Wd, +a: U32, +c: U32, +hi: U32) -> Bool:
  match w:
    case Nt.Wd.ptr{Nt.Cell.pair{q}, _, _, _}:
      U32.is_lt(U32.sub(Wo.Kind.pair(q), a), c)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _, _}:
      U32.is_lt(U32.sub(9, a), c)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _, _}:
      U32.is_lt(U32.sub(10, a), c)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _, _}:
      U32.is_lt(U32.sub(11, a), c)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _, _}:
      U32.is_lt(U32.sub(12, a), c)
    case Nt.Wd.lab{_}:
      U32.is_lt(U32.sub(5, a), c)
    case Nt.Wd.rfl{}:
      U32.is_lt(U32.sub(2, a), c)
    case Nt.Wd.opq{}:
      U32.is_lt(U32.sub(3, a), c)
    case Nt.Wd.nil{}:
      U32.is_lt(U32.sub(4, a), c)
    case Nt.Wd.nat{_}:
      U32.is_lt(U32.sub(16, a), c)
    case Nt.Wd.u32{_}:
      U32.is_lt(U32.sub(17, a), c)
    case Nt.Wd.fun{_}:
      U32.is_lt(U32.sub(10, a), c)
    case Nt.Wd.exp{_}:
      U32.is_lt(U32.sub(11, a), c)
    case Nt.Wd.fwd{_}:
      U32.is_lt(U32.sub(13, a), c)
    case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _, _}:
      False{}
    case Nt.Wd.ctor{_}:
      False{}
    case Nt.Wd.odd{_}:
      False{}
    case Nt.Wd.word{_, _}:
      False{}
    case Nt.Wd.arr{_, _, _, _}:
      False{}
    case Nt.Wd.none{}:
      False{}
    case _:
      U32.is_lt(U32.sub(O.Right(hi, 7n), a), c)

def range.below18(+n: Re.Nums, w: Nt.Wd, +lo: U32, +hi: U32, +a: U32, +c: U32, +d: U32,
  +had: {U32.is_le(a, d) == True{} : Bool},
  +edc: {U32.sub(d, a) == c : U32},
  +hd18: {U32.is_le(d, 18) == True{} : Bool},
  hw: Re.Whole(n, w, lo, hi)) ->
  {U32.is_lt(U32.sub(O.Right(hi, 7n), a), c) == Below18(w, a, c, hi) : Bool}:
  match w hw:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +m}, +d0, +a0, +u} hw0:
      +h63 = label.at.gt63(n, k, O.Right(hi, 7n), whole.ptr.ctor.label(n, k, m, d0, a0, u, lo, hi, hw0))
      kind.ge51.range(O.Right(hi, 7n), a, c, d, had, edc, u32.le.trans(d, 18, 51, hd18, {==}), label.ge64(O.Right(hi, 7n), h63))
    case Nt.Wd.ptr{Nt.Cell.pair{+q}, +d0, +a0, +u} hw0:
      %Equal.sym(U32, O.Right(hi, 7n), Wo.Kind.pair(q), shape.kind(hi, Wo.Kind.pair(q), Cd.Ptr.flags(d0, u, 2n), whole.ptr.pair.shape(n, q, d0, a0, u, lo, hi, hw0))) :
        {U32.is_lt(U32.sub(_, a), c) == U32.is_lt(U32.sub(Wo.Kind.pair(q), a), c) : Bool}
      {==}
    case Nt.Wd.ptr{Nt.Cell.con{}, +d0, +a0, +u} hw0:
      %Equal.sym(U32, O.Right(hi, 7n), 9, shape.kind(hi, 9, Cd.Ptr.flags(d0, u, 2n), whole.ptr.con.shape(n, d0, a0, u, lo, hi, hw0))) :
        {U32.is_lt(U32.sub(_, a), c) == U32.is_lt(U32.sub(9, a), c) : Bool}
      {==}
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d0, +a0, +u} hw0:
      %Equal.sym(U32, O.Right(hi, 7n), 10, shape.kind(hi, 10, Cd.Ptr.flags(d0, u, 0n), whole.ptr.fun.shape(n, d0, a0, u, lo, hi, hw0))) :
        {U32.is_lt(U32.sub(_, a), c) == U32.is_lt(U32.sub(10, a), c) : Bool}
      {==}
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d0, +a0, +u} hw0:
      %Equal.sym(U32, O.Right(hi, 7n), 11, shape.kind(hi, 11, Cd.Ptr.flags(d0, u, 0n), whole.ptr.exp.shape(n, d0, a0, u, lo, hi, hw0))) :
        {U32.is_lt(U32.sub(_, a), c) == U32.is_lt(U32.sub(11, a), c) : Bool}
      {==}
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d0, +a0, +u} hw0:
      %Equal.sym(U32, O.Right(hi, 7n), 12, shape.kind(hi, 12, Cd.Ptr.flags(d0, u, 0n), whole.ptr.frame.shape(n, d0, a0, u, lo, hi, hw0))) :
        {U32.is_lt(U32.sub(_, a), c) == U32.is_lt(U32.sub(12, a), c) : Bool}
      {==}
    case Nt.Wd.ctor{+k} hw0:
      +h63 = label.at.gt63(n, k, O.Right(hi, 7n), whole.ctor.label(n, k, lo, hi, hw0))
      kind.ge51.range(O.Right(hi, 7n), a, c, d, had, edc, u32.le.trans(d, 18, 51, hd18, {==}), label.ge64(O.Right(hi, 7n), h63))
    case Nt.Wd.odd{+k} hw0:
      +h63 = label.at.gt63(n, k, O.Right(hi, 7n), whole.odd.label(n, k, lo, hi, hw0))
      kind.ge51.range(O.Right(hi, 7n), a, c, d, had, edc, u32.le.trans(d, 18, 51, hd18, {==}), label.ge64(O.Right(hi, 7n), h63))
    case Nt.Wd.lab{+k} hw0:
      %Equal.sym(U32, O.Right(hi, 7n), 5, shape.kind(hi, 5, 16, whole.lab.shape(n, k, lo, hi, hw0))) : {U32.is_lt(U32.sub(_, a), c) == U32.is_lt(U32.sub(5, a), c) : Bool}
      {==}
    case Nt.Wd.rfl{} hw0:
      %Equal.sym(U32, O.Right(hi, 7n), 2, shape.kind(hi, 2, 16, whole.rfl.shape(n, lo, hi, hw0))) : {U32.is_lt(U32.sub(_, a), c) == U32.is_lt(U32.sub(2, a), c) : Bool}
      {==}
    case Nt.Wd.opq{} hw0:
      %Equal.sym(U32, O.Right(hi, 7n), 3, shape.kind(hi, 3, 0, whole.opq.shape(n, lo, hi, hw0))) : {U32.is_lt(U32.sub(_, a), c) == U32.is_lt(U32.sub(3, a), c) : Bool}
      {==}
    case Nt.Wd.nil{} hw0:
      %Equal.sym(U32, O.Right(hi, 7n), 4, shape.kind(hi, 4, 0, whole.nil.shape(n, lo, hi, hw0))) : {U32.is_lt(U32.sub(_, a), c) == U32.is_lt(U32.sub(4, a), c) : Bool}
      {==}
    case Nt.Wd.nat{+m} hw0:
      %Equal.sym(U32, O.Right(hi, 7n), 16, shape.kind(hi, 16, 16, whole.nat.shape(n, m, lo, hi, hw0))) : {U32.is_lt(U32.sub(_, a), c) == U32.is_lt(U32.sub(16, a), c) : Bool}
      {==}
    case Nt.Wd.word{+m, +w0} +hw0:
      +hm = whole.word.le(n, m, w0, lo, hi, hw0)
      %Equal.sym(U32, O.Right(hi, 7n), Wo.Kind.word(m), whole.word.kind(n, m, w0, lo, hi, hw0)) : {U32.is_lt(U32.sub(_, a), c) == False{} : Bool}
      range.hi(Wo.Kind.word(m), a, c, d, had, edc, u32.le.trans(d, 18, Wo.Kind.word(m), hd18, word.kind.ge18(m, hm)))
    case Nt.Wd.u32{+w0} hw0:
      %Equal.sym(U32, O.Right(hi, 7n), 17, shape.kind(hi, 17, 16, whole.u32.shape(n, w0, lo, hi, hw0))) : {U32.is_lt(U32.sub(_, a), c) == U32.is_lt(U32.sub(17, a), c) : Bool}
      {==}
    case Nt.Wd.fun{+f} hw0:
      %Equal.sym(U32, O.Right(hi, 7n), 10, shape.kind(hi, 10, 0, whole.fun.shape(n, f, lo, hi, hw0))) : {U32.is_lt(U32.sub(_, a), c) == U32.is_lt(U32.sub(10, a), c) : Bool}
      {==}
    case Nt.Wd.exp{+f} hw0:
      %Equal.sym(U32, O.Right(hi, 7n), 11, shape.kind(hi, 11, 0, whole.exp.shape(n, f, lo, hi, hw0))) : {U32.is_lt(U32.sub(_, a), c) == U32.is_lt(U32.sub(11, a), c) : Bool}
      {==}
    case Nt.Wd.arr{+a0, +s, +k0, +u} +hw0:
      +hc = whole.arr.lt24(n, a0, s, k0, u, lo, hi, hw0)
      +ak = U32.or(16777216, U32.from_nat(Nt.Flat.code(s, k0)))
      %Equal.sym(U32, O.Right(hi, 7n), ak, whole.arr.kind(n, a0, s, k0, u, lo, hi, hw0)) : {U32.is_lt(U32.sub(_, a), c) == False{} : Bool}
      kind.ge51.range(ak, a, c, d, had, edc, u32.le.trans(d, 18, 51, hd18, {==}), u32.le.trans(64, 16777216, ak, {==}, arr.kind.ge24(U32.from_nat(Nt.Flat.code(s, k0)), hc)))
    case Nt.Wd.none{} hw0:
      %Equal.sym(U32, O.Right(hi, 7n), 33554431, shape.kind(hi, 33554431, 127, whole.none.shape(n, lo, hi, hw0))) : {U32.is_lt(U32.sub(_, a), c) == False{} : Bool}
      kind.ge51.range(33554431, a, c, d, had, edc, u32.le.trans(d, 18, 51, hd18, {==}), {==})
    case Nt.Wd.fwd{+a0} hw0:
      %Equal.sym(U32, O.Right(hi, 7n), 13, shape.kind(hi, 13, 0, whole.fwd.shape(n, a0, lo, hi, hw0))) : {U32.is_lt(U32.sub(_, a), c) == U32.is_lt(U32.sub(13, a), c) : Bool}
      {==}
    case Nt.Wd.hdr{_, _} _:
      {==}
    case Nt.Wd.adr{_} _:
      {==}
    case Nt.Wd.num{_} _:
      {==}
    case Nt.Wd.slot{_, _} _:
      {==}
    case Nt.Wd.raw{_} _:
      {==}
    case Nt.Wd.flat{_, _} _:
      {==}

# Generic helper: convert Re.Is(n, w, lo, hi) -> Re.Whole(n, w, lo, hi) for non-raw words (when Test.run == Some{b})
# Notice for all below18 tests, matching w gives Re.Whole directly!

def below18.is_pair(w: Nt.Wd, +y: Nt.Wd, +hi: U32, +b: Bool, hrun: {Nt.Test.run(Nt.Test.is_pair{}, w, y) == Some{b} : Maybe<&2, Bool>}) ->
  {Below18(w, 6, 3, hi) == b : Bool}:
  match w hrun:
    case Nt.Wd.ptr{Nt.Cell.pair{q}, _, _, _} hr:
      match q hr:
        case Bk.Quan.Q0{} hr0:
          K.some.inj(Bool, True{}, b, hr0)
        case Bk.Quan.Q1{} hr0:
          K.some.inj(Bool, True{}, b, hr0)
        case Bk.Quan.Q2{} hr0:
          K.some.inj(Bool, True{}, b, hr0)
    case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _, _} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _, _} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _, _} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _, _} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _, _} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.ctor{_} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.odd{_} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.lab{_} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.rfl{} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.opq{} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.nil{} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.nat{_} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.word{_, _} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.u32{_} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.fun{_} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.exp{_} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.arr{_, _, _, _} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.none{} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.hdr{_, _} hr:
      K.none.some(Bool, {Below18(Nt.Wd.hdr{0n, Nt.Fn.rt{0n}}, 6, 3, hi) == b : Bool}, b, hr)
    case Nt.Wd.fwd{_} hr:
      K.none.some(Bool, {Below18(Nt.Wd.fwd{0n}, 6, 3, hi) == b : Bool}, b, hr)
    case Nt.Wd.adr{_} hr:
      K.none.some(Bool, {Below18(Nt.Wd.adr{0n}, 6, 3, hi) == b : Bool}, b, hr)
    case Nt.Wd.num{_} hr:
      K.none.some(Bool, {Below18(Nt.Wd.num{0n}, 6, 3, hi) == b : Bool}, b, hr)
    case Nt.Wd.slot{_, _} hr:
      K.none.some(Bool, {Below18(Nt.Wd.slot{0n, 0n}, 6, 3, hi) == b : Bool}, b, hr)
    case Nt.Wd.raw{_} hr:
      K.none.some(Bool, {Below18(Nt.Wd.raw{Nil{}}, 6, 3, hi) == b : Bool}, b, hr)
    case Nt.Wd.flat{_, _} hr:
      K.none.some(Bool, {Below18(Nt.Wd.flat{Nil{}, 0n}, 6, 3, hi) == b : Bool}, b, hr)

def test.raw.false(o: Nt.Test) -> {Nt.Test.is_ok(o, Nt.Sort.raw{}) == False{} : Bool}:
  match o:
    case Nt.Test.eq{}:
      {==}
    case Nt.Test.lt{}:
      {==}
    case Nt.Test.is_ctor{}:
      {==}
    case Nt.Test.ctor{_}:
      {==}
    case Nt.Test.count{_, _}:
      {==}
    case Nt.Test.exact{_, _}:
      {==}
    case Nt.Test.is_pair{}:
      {==}
    case Nt.Test.pair{_}:
      {==}
    case Nt.Test.live{}:
      {==}
    case Nt.Test.fun{}:
      {==}
    case Nt.Test.exp{}:
      {==}
    case Nt.Test.is_lab{}:
      {==}
    case Nt.Test.lab{_}:
      {==}
    case Nt.Test.same{}:
      {==}
    case Nt.Test.rfl{}:
      {==}
    case Nt.Test.nil{}:
      {==}
    case Nt.Test.con{}:
      {==}
    case Nt.Test.none{}:
      {==}
    case Nt.Test.small{}:
      {==}
    case Nt.Test.bits{}:
      {==}
    case Nt.Test.num{_}:
      {==}
    case Nt.Test.rel{_}:
      {==}
    case Nt.Test.ptr{}:
      {==}
    case Nt.Test.data{}:
      {==}
    case Nt.Test.fwd{}:
      {==}
    case Nt.Test.arr{}:
      {==}
    case Nt.Test.unique{}:
      {==}

def is.to.whole(+n: Re.Nums, w: Nt.Wd, +lo: U32, +hi: U32, +o: Nt.Test, +y: Nt.Wd, +b: Bool,
  hw: Re.Is(n, w, lo, hi), hr: {Nt.Test.run(o, w, y) == Some{b} : Maybe<&2, Bool>}) -> Re.Whole(n, w, lo, hi):
  match w hw hr:
    case Nt.Wd.raw{bs} _ hr0:
      +hr1 : {None{} == Some{b} : Maybe<&2, Bool>} =
        (%test.raw.false(o) : {Nt.Test.run.if(_, Nt.Test.calc(o, Nt.Wd.raw{bs}, y)) == Some{b} : Maybe<&2, Bool>}; hr0)
      K.none.some(Bool, Re.Whole(n, Nt.Wd.raw{bs}, lo, hi), b, hr1)
    case Nt.Wd.flat{ws, p} _ hr0:
      +hr1 : {None{} == Some{b} : Maybe<&2, Bool>} =
        (%test.raw.false(o) : {Nt.Test.run.if(_, Nt.Test.calc(o, Nt.Wd.flat{ws, p}, y)) == Some{b} : Maybe<&2, Bool>}; hr0)
      K.none.some(Bool, Re.Whole(n, Nt.Wd.flat{ws, p}, lo, hi), b, hr1)
    case Nt.Wd.ptr{_, _, _, _} hw0 _:
      hw0
    case Nt.Wd.ctor{_} hw0 _:
      hw0
    case Nt.Wd.odd{_} hw0 _:
      hw0
    case Nt.Wd.lab{_} hw0 _:
      hw0
    case Nt.Wd.rfl{} hw0 _:
      hw0
    case Nt.Wd.opq{} hw0 _:
      hw0
    case Nt.Wd.nil{} hw0 _:
      hw0
    case Nt.Wd.nat{_} hw0 _:
      hw0
    case Nt.Wd.word{_, _} hw0 _:
      hw0
    case Nt.Wd.u32{_} hw0 _:
      hw0
    case Nt.Wd.fun{_} hw0 _:
      hw0
    case Nt.Wd.exp{_} hw0 _:
      hw0
    case Nt.Wd.arr{_, _, _, _} hw0 _:
      hw0
    case Nt.Wd.none{} hw0 _:
      hw0
    case Nt.Wd.hdr{_, _} hw0 _:
      hw0
    case Nt.Wd.fwd{_} hw0 _:
      hw0
    case Nt.Wd.adr{_} hw0 _:
      hw0
    case Nt.Wd.num{_} hw0 _:
      hw0
    case Nt.Wd.slot{_, _} hw0 _:
      hw0

def sound.is_pair(+n: Re.Nums, +x: Nt.Wd, +y: Nt.Wd, +x1: U32, +x2: U32, +b: Bool,
  hx: Re.Is(n, x, x1, x2), +hrun: {Nt.Test.run(Nt.Test.is_pair{}, x, y) == Some{b} : Maybe<&2, Bool>}) ->
  {TestVal(Ma.Op.kind{}, x1, x2, 6, 3) == b : Bool}:
  Equal.trans(Bool, U32.is_lt(U32.sub(O.Right(x2, 7n), 6), 3), Below18(x, 6, 3, x2), b,
    range.below18(n, x, x1, x2, 6, 3, 9, {==}, {==}, {==}, is.to.whole(n, x, x1, x2, Nt.Test.is_pair{}, y, b, hx, hrun)),
    below18.is_pair(x, y, x2, b, hrun))

def pair.below18.go(q: Bk.Quan, w: Nt.Wd, +y: Nt.Wd, +hi: U32, +b: Bool, hrun: {Nt.Test.run(Nt.Test.pair{q}, w, y) == Some{b} : Maybe<&2, Bool>}) ->
  {Below18(w, Wo.Kind.pair(q), 1, hi) == b : Bool}:
  match q w hrun:
    case Bk.Quan.Q0{} Nt.Wd.ptr{Nt.Cell.pair{p}, _, _, _} hr:
      match p hr:
        case Bk.Quan.Q0{} hr0:
          K.some.inj(Bool, True{}, b, hr0)
        case Bk.Quan.Q1{} hr0:
          K.some.inj(Bool, False{}, b, hr0)
        case Bk.Quan.Q2{} hr0:
          K.some.inj(Bool, False{}, b, hr0)
    case Bk.Quan.Q1{} Nt.Wd.ptr{Nt.Cell.pair{p}, _, _, _} hr:
      match p hr:
        case Bk.Quan.Q0{} hr0:
          K.some.inj(Bool, False{}, b, hr0)
        case Bk.Quan.Q1{} hr0:
          K.some.inj(Bool, True{}, b, hr0)
        case Bk.Quan.Q2{} hr0:
          K.some.inj(Bool, False{}, b, hr0)
    case Bk.Quan.Q2{} Nt.Wd.ptr{Nt.Cell.pair{p}, _, _, _} hr:
      match p hr:
        case Bk.Quan.Q0{} hr0:
          K.some.inj(Bool, False{}, b, hr0)
        case Bk.Quan.Q1{} hr0:
          K.some.inj(Bool, False{}, b, hr0)
        case Bk.Quan.Q2{} hr0:
          K.some.inj(Bool, True{}, b, hr0)
    case Bk.Quan.Q0{} Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _, _} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Bk.Quan.Q1{} Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _, _} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Bk.Quan.Q2{} Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _, _} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Bk.Quan.Q0{} Nt.Wd.ptr{Nt.Cell.con{}, _, _, _} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Bk.Quan.Q1{} Nt.Wd.ptr{Nt.Cell.con{}, _, _, _} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Bk.Quan.Q2{} Nt.Wd.ptr{Nt.Cell.con{}, _, _, _} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Bk.Quan.Q0{} Nt.Wd.ptr{Nt.Cell.fun{}, _, _, _} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Bk.Quan.Q1{} Nt.Wd.ptr{Nt.Cell.fun{}, _, _, _} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Bk.Quan.Q2{} Nt.Wd.ptr{Nt.Cell.fun{}, _, _, _} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Bk.Quan.Q0{} Nt.Wd.ptr{Nt.Cell.exp{}, _, _, _} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Bk.Quan.Q1{} Nt.Wd.ptr{Nt.Cell.exp{}, _, _, _} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Bk.Quan.Q2{} Nt.Wd.ptr{Nt.Cell.exp{}, _, _, _} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Bk.Quan.Q0{} Nt.Wd.ptr{Nt.Cell.frame{}, _, _, _} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Bk.Quan.Q1{} Nt.Wd.ptr{Nt.Cell.frame{}, _, _, _} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Bk.Quan.Q2{} Nt.Wd.ptr{Nt.Cell.frame{}, _, _, _} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Bk.Quan.Q0{} Nt.Wd.ctor{_} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Bk.Quan.Q1{} Nt.Wd.ctor{_} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Bk.Quan.Q2{} Nt.Wd.ctor{_} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Bk.Quan.Q0{} Nt.Wd.odd{_} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Bk.Quan.Q1{} Nt.Wd.odd{_} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Bk.Quan.Q2{} Nt.Wd.odd{_} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Bk.Quan.Q0{} Nt.Wd.lab{_} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Bk.Quan.Q1{} Nt.Wd.lab{_} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Bk.Quan.Q2{} Nt.Wd.lab{_} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Bk.Quan.Q0{} Nt.Wd.rfl{} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Bk.Quan.Q1{} Nt.Wd.rfl{} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Bk.Quan.Q2{} Nt.Wd.rfl{} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Bk.Quan.Q0{} Nt.Wd.opq{} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Bk.Quan.Q1{} Nt.Wd.opq{} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Bk.Quan.Q2{} Nt.Wd.opq{} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Bk.Quan.Q0{} Nt.Wd.nil{} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Bk.Quan.Q1{} Nt.Wd.nil{} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Bk.Quan.Q2{} Nt.Wd.nil{} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Bk.Quan.Q0{} Nt.Wd.nat{_} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Bk.Quan.Q1{} Nt.Wd.nat{_} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Bk.Quan.Q2{} Nt.Wd.nat{_} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Bk.Quan.Q0{} Nt.Wd.word{_, _} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Bk.Quan.Q1{} Nt.Wd.word{_, _} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Bk.Quan.Q2{} Nt.Wd.word{_, _} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Bk.Quan.Q0{} Nt.Wd.u32{_} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Bk.Quan.Q1{} Nt.Wd.u32{_} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Bk.Quan.Q2{} Nt.Wd.u32{_} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Bk.Quan.Q0{} Nt.Wd.fun{_} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Bk.Quan.Q1{} Nt.Wd.fun{_} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Bk.Quan.Q2{} Nt.Wd.fun{_} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Bk.Quan.Q0{} Nt.Wd.exp{_} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Bk.Quan.Q1{} Nt.Wd.exp{_} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Bk.Quan.Q2{} Nt.Wd.exp{_} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Bk.Quan.Q0{} Nt.Wd.arr{_, _, _, _} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Bk.Quan.Q1{} Nt.Wd.arr{_, _, _, _} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Bk.Quan.Q2{} Nt.Wd.arr{_, _, _, _} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Bk.Quan.Q0{} Nt.Wd.none{} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Bk.Quan.Q1{} Nt.Wd.none{} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Bk.Quan.Q2{} Nt.Wd.none{} hr:
      K.some.inj(Bool, False{}, b, hr)
    case q0 Nt.Wd.hdr{m, f} hr:
      K.none.some(Bool, {Below18(Nt.Wd.hdr{m, f}, Wo.Kind.pair(q0), 1, hi) == b : Bool}, b, hr)
    case q0 Nt.Wd.fwd{a} hr:
      K.none.some(Bool, {Below18(Nt.Wd.fwd{a}, Wo.Kind.pair(q0), 1, hi) == b : Bool}, b, hr)
    case q0 Nt.Wd.adr{a} hr:
      K.none.some(Bool, {Below18(Nt.Wd.adr{a}, Wo.Kind.pair(q0), 1, hi) == b : Bool}, b, hr)
    case q0 Nt.Wd.num{m} hr:
      K.none.some(Bool, {Below18(Nt.Wd.num{m}, Wo.Kind.pair(q0), 1, hi) == b : Bool}, b, hr)
    case q0 Nt.Wd.slot{a, m} hr:
      K.none.some(Bool, {Below18(Nt.Wd.slot{a, m}, Wo.Kind.pair(q0), 1, hi) == b : Bool}, b, hr)
    case q0 Nt.Wd.raw{bs} hr:
      K.none.some(Bool, {Below18(Nt.Wd.raw{bs}, Wo.Kind.pair(q0), 1, hi) == b : Bool}, b, hr)
    case q0 Nt.Wd.flat{ws, p} hr:
      K.none.some(Bool, {Below18(Nt.Wd.flat{ws, p}, Wo.Kind.pair(q0), 1, hi) == b : Bool}, b, hr)

def sound.pair(+n: Re.Nums, q: Bk.Quan, +x: Nt.Wd, +y: Nt.Wd, +x1: U32, +x2: U32, +b: Bool,
  hx: Re.Is(n, x, x1, x2), +hrun: {Nt.Test.run(Nt.Test.pair{q}, x, y) == Some{b} : Maybe<&2, Bool>}) ->
  {TestVal(Ma.Op.kind{}, x1, x2, Wo.Kind.pair(q), 1) == b : Bool}:
  match q hrun:
    case Bk.Quan.Q0{} +hr0:
      Equal.trans(Bool, U32.is_lt(U32.sub(O.Right(x2, 7n), 6), 1), Below18(x, 6, 1, x2), b,
        range.below18(n, x, x1, x2, 6, 1, 7, {==}, {==}, {==}, is.to.whole(n, x, x1, x2, Nt.Test.pair{Bk.Quan.Q0{}}, y, b, hx, hr0)),
        pair.below18.go(Bk.Quan.Q0{}, x, y, x2, b, hr0))
    case Bk.Quan.Q1{} +hr0:
      Equal.trans(Bool, U32.is_lt(U32.sub(O.Right(x2, 7n), 7), 1), Below18(x, 7, 1, x2), b,
        range.below18(n, x, x1, x2, 7, 1, 8, {==}, {==}, {==}, is.to.whole(n, x, x1, x2, Nt.Test.pair{Bk.Quan.Q1{}}, y, b, hx, hr0)),
        pair.below18.go(Bk.Quan.Q1{}, x, y, x2, b, hr0))
    case Bk.Quan.Q2{} +hr0:
      Equal.trans(Bool, U32.is_lt(U32.sub(O.Right(x2, 7n), 8), 1), Below18(x, 8, 1, x2), b,
        range.below18(n, x, x1, x2, 8, 1, 9, {==}, {==}, {==}, is.to.whole(n, x, x1, x2, Nt.Test.pair{Bk.Quan.Q2{}}, y, b, hx, hr0)),
        pair.below18.go(Bk.Quan.Q2{}, x, y, x2, b, hr0))

def below18.live(w: Nt.Wd, +y: Nt.Wd, +hi: U32, +b: Bool, hrun: {Nt.Test.run(Nt.Test.live{}, w, y) == Some{b} : Maybe<&2, Bool>}) ->
  {Below18(w, 7, 2, hi) == b : Bool}:
  match w hrun:
    case Nt.Wd.ptr{Nt.Cell.pair{q}, _, _, _} hr:
      match q hr:
        case Bk.Quan.Q0{} hr0:
          K.some.inj(Bool, False{}, b, hr0)
        case Bk.Quan.Q1{} hr0:
          K.some.inj(Bool, True{}, b, hr0)
        case Bk.Quan.Q2{} hr0:
          K.some.inj(Bool, True{}, b, hr0)
    case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _, _} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _, _} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _, _} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _, _} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _, _} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.ctor{_} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.odd{_} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.lab{_} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.rfl{} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.opq{} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.nil{} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.nat{_} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.word{_, _} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.u32{_} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.fun{_} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.exp{_} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.arr{_, _, _, _} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.none{} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.hdr{m, f} hr:
      K.none.some(Bool, {Below18(Nt.Wd.hdr{m, f}, 7, 2, hi) == b : Bool}, b, hr)
    case Nt.Wd.fwd{a} hr:
      K.none.some(Bool, {Below18(Nt.Wd.fwd{a}, 7, 2, hi) == b : Bool}, b, hr)
    case Nt.Wd.adr{a} hr:
      K.none.some(Bool, {Below18(Nt.Wd.adr{a}, 7, 2, hi) == b : Bool}, b, hr)
    case Nt.Wd.num{m} hr:
      K.none.some(Bool, {Below18(Nt.Wd.num{m}, 7, 2, hi) == b : Bool}, b, hr)
    case Nt.Wd.slot{a, m} hr:
      K.none.some(Bool, {Below18(Nt.Wd.slot{a, m}, 7, 2, hi) == b : Bool}, b, hr)
    case Nt.Wd.raw{bs} hr:
      K.none.some(Bool, {Below18(Nt.Wd.raw{bs}, 7, 2, hi) == b : Bool}, b, hr)
    case Nt.Wd.flat{ws, p} hr:
      K.none.some(Bool, {Below18(Nt.Wd.flat{ws, p}, 7, 2, hi) == b : Bool}, b, hr)

def sound.live(+n: Re.Nums, +x: Nt.Wd, +y: Nt.Wd, +x1: U32, +x2: U32, +b: Bool,
  hx: Re.Is(n, x, x1, x2), +hrun: {Nt.Test.run(Nt.Test.live{}, x, y) == Some{b} : Maybe<&2, Bool>}) ->
  {TestVal(Ma.Op.kind{}, x1, x2, 7, 2) == b : Bool}:
  Equal.trans(Bool, U32.is_lt(U32.sub(O.Right(x2, 7n), 7), 2), Below18(x, 7, 2, x2), b,
    range.below18(n, x, x1, x2, 7, 2, 9, {==}, {==}, {==}, is.to.whole(n, x, x1, x2, Nt.Test.live{}, y, b, hx, hrun)),
    below18.live(x, y, x2, b, hrun))

# Single-kind checks for Sort.value words (fun=10, exp=11, is_lab=5, con=9, num(nat)=16, num(u32)=17)

def below18.fun(w: Nt.Wd, +y: Nt.Wd, +hi: U32, +b: Bool, hrun: {Nt.Test.run(Nt.Test.fun{}, w, y) == Some{b} : Maybe<&2, Bool>}) ->
  {Below18(w, 10, 1, hi) == b : Bool}:
  match w hrun:
    case Nt.Wd.ptr{Nt.Cell.pair{q}, _, _, _} hr:
      match q hr:
        case Bk.Quan.Q0{} hr0:
          K.some.inj(Bool, False{}, b, hr0)
        case Bk.Quan.Q1{} hr0:
          K.some.inj(Bool, False{}, b, hr0)
        case Bk.Quan.Q2{} hr0:
          K.some.inj(Bool, False{}, b, hr0)
    case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _, _} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _, _} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _, _} hr:
      K.some.inj(Bool, True{}, b, hr)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _, _} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _, _} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.ctor{_} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.odd{_} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.lab{_} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.rfl{} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.opq{} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.nil{} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.nat{_} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.word{_, _} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.u32{_} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.fun{_} hr:
      K.some.inj(Bool, True{}, b, hr)
    case Nt.Wd.exp{_} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.arr{_, _, _, _} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.none{} hr:
      K.none.some(Bool, {False{} == b : Bool}, b, hr)
    case Nt.Wd.hdr{m, f} hr:
      K.none.some(Bool, {Below18(Nt.Wd.hdr{m, f}, 10, 1, hi) == b : Bool}, b, hr)
    case Nt.Wd.fwd{a} hr:
      K.none.some(Bool, {Below18(Nt.Wd.fwd{a}, 10, 1, hi) == b : Bool}, b, hr)
    case Nt.Wd.adr{a} hr:
      K.none.some(Bool, {Below18(Nt.Wd.adr{a}, 10, 1, hi) == b : Bool}, b, hr)
    case Nt.Wd.num{m} hr:
      K.none.some(Bool, {Below18(Nt.Wd.num{m}, 10, 1, hi) == b : Bool}, b, hr)
    case Nt.Wd.slot{a, m} hr:
      K.none.some(Bool, {Below18(Nt.Wd.slot{a, m}, 10, 1, hi) == b : Bool}, b, hr)
    case Nt.Wd.raw{bs} hr:
      K.none.some(Bool, {Below18(Nt.Wd.raw{bs}, 10, 1, hi) == b : Bool}, b, hr)
    case Nt.Wd.flat{ws, p} hr:
      K.none.some(Bool, {Below18(Nt.Wd.flat{ws, p}, 10, 1, hi) == b : Bool}, b, hr)

def sound.fun(+n: Re.Nums, +x: Nt.Wd, +y: Nt.Wd, +x1: U32, +x2: U32, +b: Bool,
  hx: Re.Is(n, x, x1, x2), +hrun: {Nt.Test.run(Nt.Test.fun{}, x, y) == Some{b} : Maybe<&2, Bool>}) ->
  {TestVal(Ma.Op.kind{}, x1, x2, 10, 1) == b : Bool}:
  Equal.trans(Bool, U32.is_lt(U32.sub(O.Right(x2, 7n), 10), 1), Below18(x, 10, 1, x2), b,
    range.below18(n, x, x1, x2, 10, 1, 11, {==}, {==}, {==}, is.to.whole(n, x, x1, x2, Nt.Test.fun{}, y, b, hx, hrun)),
    below18.fun(x, y, x2, b, hrun))

def below18.exp(w: Nt.Wd, +y: Nt.Wd, +hi: U32, +b: Bool, hrun: {Nt.Test.run(Nt.Test.exp{}, w, y) == Some{b} : Maybe<&2, Bool>}) ->
  {Below18(w, 11, 1, hi) == b : Bool}:
  match w hrun:
    case Nt.Wd.ptr{Nt.Cell.pair{q}, _, _, _} hr:
      match q hr:
        case Bk.Quan.Q0{} hr0:
          K.some.inj(Bool, False{}, b, hr0)
        case Bk.Quan.Q1{} hr0:
          K.some.inj(Bool, False{}, b, hr0)
        case Bk.Quan.Q2{} hr0:
          K.some.inj(Bool, False{}, b, hr0)
    case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _, _} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _, _} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _, _} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _, _} hr:
      K.some.inj(Bool, True{}, b, hr)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _, _} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.ctor{_} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.odd{_} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.lab{_} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.rfl{} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.opq{} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.nil{} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.nat{_} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.word{_, _} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.u32{_} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.fun{_} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.exp{_} hr:
      K.some.inj(Bool, True{}, b, hr)
    case Nt.Wd.arr{_, _, _, _} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.none{} hr:
      K.none.some(Bool, {False{} == b : Bool}, b, hr)
    case Nt.Wd.hdr{m, f} hr:
      K.none.some(Bool, {Below18(Nt.Wd.hdr{m, f}, 11, 1, hi) == b : Bool}, b, hr)
    case Nt.Wd.fwd{a} hr:
      K.none.some(Bool, {Below18(Nt.Wd.fwd{a}, 11, 1, hi) == b : Bool}, b, hr)
    case Nt.Wd.adr{a} hr:
      K.none.some(Bool, {Below18(Nt.Wd.adr{a}, 11, 1, hi) == b : Bool}, b, hr)
    case Nt.Wd.num{m} hr:
      K.none.some(Bool, {Below18(Nt.Wd.num{m}, 11, 1, hi) == b : Bool}, b, hr)
    case Nt.Wd.slot{a, m} hr:
      K.none.some(Bool, {Below18(Nt.Wd.slot{a, m}, 11, 1, hi) == b : Bool}, b, hr)
    case Nt.Wd.raw{bs} hr:
      K.none.some(Bool, {Below18(Nt.Wd.raw{bs}, 11, 1, hi) == b : Bool}, b, hr)
    case Nt.Wd.flat{ws, p} hr:
      K.none.some(Bool, {Below18(Nt.Wd.flat{ws, p}, 11, 1, hi) == b : Bool}, b, hr)

def sound.exp(+n: Re.Nums, +x: Nt.Wd, +y: Nt.Wd, +x1: U32, +x2: U32, +b: Bool,
  hx: Re.Is(n, x, x1, x2), +hrun: {Nt.Test.run(Nt.Test.exp{}, x, y) == Some{b} : Maybe<&2, Bool>}) ->
  {TestVal(Ma.Op.kind{}, x1, x2, 11, 1) == b : Bool}:
  Equal.trans(Bool, U32.is_lt(U32.sub(O.Right(x2, 7n), 11), 1), Below18(x, 11, 1, x2), b,
    range.below18(n, x, x1, x2, 11, 1, 12, {==}, {==}, {==}, is.to.whole(n, x, x1, x2, Nt.Test.exp{}, y, b, hx, hrun)),
    below18.exp(x, y, x2, b, hrun))

def below18.is_lab(w: Nt.Wd, +y: Nt.Wd, +hi: U32, +b: Bool, hrun: {Nt.Test.run(Nt.Test.is_lab{}, w, y) == Some{b} : Maybe<&2, Bool>}) ->
  {Below18(w, 5, 1, hi) == b : Bool}:
  match w hrun:
    case Nt.Wd.ptr{Nt.Cell.pair{q}, _, _, _} hr:
      match q hr:
        case Bk.Quan.Q0{} hr0:
          K.some.inj(Bool, False{}, b, hr0)
        case Bk.Quan.Q1{} hr0:
          K.some.inj(Bool, False{}, b, hr0)
        case Bk.Quan.Q2{} hr0:
          K.some.inj(Bool, False{}, b, hr0)
    case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _, _} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _, _} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _, _} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _, _} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _, _} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.ctor{_} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.odd{_} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.lab{_} hr:
      K.some.inj(Bool, True{}, b, hr)
    case Nt.Wd.rfl{} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.opq{} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.nil{} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.nat{_} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.word{_, _} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.u32{_} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.fun{_} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.exp{_} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.arr{_, _, _, _} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.none{} hr:
      K.none.some(Bool, {False{} == b : Bool}, b, hr)
    case Nt.Wd.hdr{m, f} hr:
      K.none.some(Bool, {Below18(Nt.Wd.hdr{m, f}, 5, 1, hi) == b : Bool}, b, hr)
    case Nt.Wd.fwd{a} hr:
      K.none.some(Bool, {Below18(Nt.Wd.fwd{a}, 5, 1, hi) == b : Bool}, b, hr)
    case Nt.Wd.adr{a} hr:
      K.none.some(Bool, {Below18(Nt.Wd.adr{a}, 5, 1, hi) == b : Bool}, b, hr)
    case Nt.Wd.num{m} hr:
      K.none.some(Bool, {Below18(Nt.Wd.num{m}, 5, 1, hi) == b : Bool}, b, hr)
    case Nt.Wd.slot{a, m} hr:
      K.none.some(Bool, {Below18(Nt.Wd.slot{a, m}, 5, 1, hi) == b : Bool}, b, hr)
    case Nt.Wd.raw{bs} hr:
      K.none.some(Bool, {Below18(Nt.Wd.raw{bs}, 5, 1, hi) == b : Bool}, b, hr)
    case Nt.Wd.flat{ws, p} hr:
      K.none.some(Bool, {Below18(Nt.Wd.flat{ws, p}, 5, 1, hi) == b : Bool}, b, hr)

def sound.is_lab(+n: Re.Nums, +x: Nt.Wd, +y: Nt.Wd, +x1: U32, +x2: U32, +b: Bool,
  hx: Re.Is(n, x, x1, x2), +hrun: {Nt.Test.run(Nt.Test.is_lab{}, x, y) == Some{b} : Maybe<&2, Bool>}) ->
  {TestVal(Ma.Op.kind{}, x1, x2, 5, 1) == b : Bool}:
  Equal.trans(Bool, U32.is_lt(U32.sub(O.Right(x2, 7n), 5), 1), Below18(x, 5, 1, x2), b,
    range.below18(n, x, x1, x2, 5, 1, 6, {==}, {==}, {==}, is.to.whole(n, x, x1, x2, Nt.Test.is_lab{}, y, b, hx, hrun)),
    below18.is_lab(x, y, x2, b, hrun))

def below18.con(w: Nt.Wd, +y: Nt.Wd, +hi: U32, +b: Bool, hrun: {Nt.Test.run(Nt.Test.con{}, w, y) == Some{b} : Maybe<&2, Bool>}) ->
  {Below18(w, 9, 1, hi) == b : Bool}:
  match w hrun:
    case Nt.Wd.ptr{Nt.Cell.pair{q}, _, _, _} hr:
      match q hr:
        case Bk.Quan.Q0{} hr0:
          K.some.inj(Bool, False{}, b, hr0)
        case Bk.Quan.Q1{} hr0:
          K.some.inj(Bool, False{}, b, hr0)
        case Bk.Quan.Q2{} hr0:
          K.some.inj(Bool, False{}, b, hr0)
    case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _, _} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _, _} hr:
      K.some.inj(Bool, True{}, b, hr)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _, _} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _, _} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _, _} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.ctor{_} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.odd{_} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.lab{_} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.rfl{} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.opq{} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.nil{} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.nat{_} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.word{_, _} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.u32{_} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.fun{_} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.exp{_} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.arr{_, _, _, _} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.none{} hr:
      K.none.some(Bool, {False{} == b : Bool}, b, hr)
    case Nt.Wd.hdr{m, f} hr:
      K.none.some(Bool, {Below18(Nt.Wd.hdr{m, f}, 9, 1, hi) == b : Bool}, b, hr)
    case Nt.Wd.fwd{a} hr:
      K.none.some(Bool, {Below18(Nt.Wd.fwd{a}, 9, 1, hi) == b : Bool}, b, hr)
    case Nt.Wd.adr{a} hr:
      K.none.some(Bool, {Below18(Nt.Wd.adr{a}, 9, 1, hi) == b : Bool}, b, hr)
    case Nt.Wd.num{m} hr:
      K.none.some(Bool, {Below18(Nt.Wd.num{m}, 9, 1, hi) == b : Bool}, b, hr)
    case Nt.Wd.slot{a, m} hr:
      K.none.some(Bool, {Below18(Nt.Wd.slot{a, m}, 9, 1, hi) == b : Bool}, b, hr)
    case Nt.Wd.raw{bs} hr:
      K.none.some(Bool, {Below18(Nt.Wd.raw{bs}, 9, 1, hi) == b : Bool}, b, hr)
    case Nt.Wd.flat{ws, p} hr:
      K.none.some(Bool, {Below18(Nt.Wd.flat{ws, p}, 9, 1, hi) == b : Bool}, b, hr)

def sound.con(+n: Re.Nums, +x: Nt.Wd, +y: Nt.Wd, +x1: U32, +x2: U32, +b: Bool,
  hx: Re.Is(n, x, x1, x2), +hrun: {Nt.Test.run(Nt.Test.con{}, x, y) == Some{b} : Maybe<&2, Bool>}) ->
  {TestVal(Ma.Op.kind{}, x1, x2, 9, 1) == b : Bool}:
  Equal.trans(Bool, U32.is_lt(U32.sub(O.Right(x2, 7n), 9), 1), Below18(x, 9, 1, x2), b,
    range.below18(n, x, x1, x2, 9, 1, 10, {==}, {==}, {==}, is.to.whole(n, x, x1, x2, Nt.Test.con{}, y, b, hx, hrun)),
    below18.con(x, y, x2, b, hrun))

def below18.num.nat(w: Nt.Wd, +y: Nt.Wd, +hi: U32, +b: Bool, hrun: {Nt.Test.run(Nt.Test.num{Nt.Num.nat{}}, w, y) == Some{b} : Maybe<&2, Bool>}) ->
  {Below18(w, 16, 1, hi) == b : Bool}:
  match w hrun:
    case Nt.Wd.ptr{Nt.Cell.pair{q}, _, _, _} hr:
      match q hr:
        case Bk.Quan.Q0{} hr0:
          K.some.inj(Bool, False{}, b, hr0)
        case Bk.Quan.Q1{} hr0:
          K.some.inj(Bool, False{}, b, hr0)
        case Bk.Quan.Q2{} hr0:
          K.some.inj(Bool, False{}, b, hr0)
    case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _, _} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _, _} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _, _} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _, _} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _, _} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.ctor{_} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.odd{_} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.lab{_} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.rfl{} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.opq{} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.nil{} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.nat{_} hr:
      K.some.inj(Bool, True{}, b, hr)
    case Nt.Wd.word{_, _} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.u32{_} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.fun{_} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.exp{_} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.arr{_, _, _, _} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.none{} hr:
      K.none.some(Bool, {False{} == b : Bool}, b, hr)
    case Nt.Wd.hdr{m, f} hr:
      K.none.some(Bool, {Below18(Nt.Wd.hdr{m, f}, 16, 1, hi) == b : Bool}, b, hr)
    case Nt.Wd.fwd{a} hr:
      K.none.some(Bool, {Below18(Nt.Wd.fwd{a}, 16, 1, hi) == b : Bool}, b, hr)
    case Nt.Wd.adr{a} hr:
      K.none.some(Bool, {Below18(Nt.Wd.adr{a}, 16, 1, hi) == b : Bool}, b, hr)
    case Nt.Wd.num{m} hr:
      K.none.some(Bool, {Below18(Nt.Wd.num{m}, 16, 1, hi) == b : Bool}, b, hr)
    case Nt.Wd.slot{a, m} hr:
      K.none.some(Bool, {Below18(Nt.Wd.slot{a, m}, 16, 1, hi) == b : Bool}, b, hr)
    case Nt.Wd.raw{bs} hr:
      K.none.some(Bool, {Below18(Nt.Wd.raw{bs}, 16, 1, hi) == b : Bool}, b, hr)
    case Nt.Wd.flat{ws, p} hr:
      K.none.some(Bool, {Below18(Nt.Wd.flat{ws, p}, 16, 1, hi) == b : Bool}, b, hr)

def below18.num.u32(w: Nt.Wd, +y: Nt.Wd, +hi: U32, +b: Bool, hrun: {Nt.Test.run(Nt.Test.num{Nt.Num.u32{}}, w, y) == Some{b} : Maybe<&2, Bool>}) ->
  {Below18(w, 17, 1, hi) == b : Bool}:
  match w hrun:
    case Nt.Wd.ptr{Nt.Cell.pair{q}, _, _, _} hr:
      match q hr:
        case Bk.Quan.Q0{} hr0:
          K.some.inj(Bool, False{}, b, hr0)
        case Bk.Quan.Q1{} hr0:
          K.some.inj(Bool, False{}, b, hr0)
        case Bk.Quan.Q2{} hr0:
          K.some.inj(Bool, False{}, b, hr0)
    case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _, _} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _, _} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _, _} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _, _} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _, _} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.ctor{_} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.odd{_} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.lab{_} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.rfl{} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.opq{} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.nil{} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.nat{_} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.word{_, _} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.u32{_} hr:
      K.some.inj(Bool, True{}, b, hr)
    case Nt.Wd.fun{_} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.exp{_} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.arr{_, _, _, _} hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.none{} hr:
      K.none.some(Bool, {False{} == b : Bool}, b, hr)
    case Nt.Wd.hdr{m, f} hr:
      K.none.some(Bool, {Below18(Nt.Wd.hdr{m, f}, 17, 1, hi) == b : Bool}, b, hr)
    case Nt.Wd.fwd{a} hr:
      K.none.some(Bool, {Below18(Nt.Wd.fwd{a}, 17, 1, hi) == b : Bool}, b, hr)
    case Nt.Wd.adr{a} hr:
      K.none.some(Bool, {Below18(Nt.Wd.adr{a}, 17, 1, hi) == b : Bool}, b, hr)
    case Nt.Wd.num{m} hr:
      K.none.some(Bool, {Below18(Nt.Wd.num{m}, 17, 1, hi) == b : Bool}, b, hr)
    case Nt.Wd.slot{a, m} hr:
      K.none.some(Bool, {Below18(Nt.Wd.slot{a, m}, 17, 1, hi) == b : Bool}, b, hr)
    case Nt.Wd.raw{bs} hr:
      K.none.some(Bool, {Below18(Nt.Wd.raw{bs}, 17, 1, hi) == b : Bool}, b, hr)
    case Nt.Wd.flat{ws, p} hr:
      K.none.some(Bool, {Below18(Nt.Wd.flat{ws, p}, 17, 1, hi) == b : Bool}, b, hr)

def sound.num.word(+n: Re.Nums, +m: Nat, x: Nt.Wd, +y: Nt.Wd, +x1: U32, +x2: U32, +b: Bool,
  +hm: {Nat.is_le(m, 32n) == True{} : Bool},
  hx: Re.Is(n, x, x1, x2), hrun: {Nt.Test.run(Nt.Test.num{Nt.Num.word{m}}, x, y) == Some{b} : Maybe<&2, Bool>}) ->
  {TestVal(Ma.Op.kind{}, x1, x2, Wo.Kind.word(m), 1) == b : Bool}:
  match x hx hrun:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +j}, +d, +a, +u} hx0 hr:
      +h63 = label.at.gt63(n, k, O.Right(x2, 7n), whole.ptr.ctor.label(n, k, j, d, a, u, x1, x2, hx0))
      Equal.trans(Bool, U32.is_lt(U32.sub(O.Right(x2, 7n), Wo.Kind.word(m)), 1), False{}, b,
        kind.eq.gt(O.Right(x2, 7n), Wo.Kind.word(m), Q.lt.trans(Wo.Kind.word(m), 63, O.Right(x2, 7n), Q.le.lt.trans(Wo.Kind.word(m), 50, 63, word.kind.le50(m, hm), {==}), h63)),
        K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.ptr{Nt.Cell.pair{+q}, +d, +a, +u} hx0 hr:
      %Equal.sym(U32, O.Right(x2, 7n), Wo.Kind.pair(q), shape.kind(x2, Wo.Kind.pair(q), Cd.Ptr.flags(d, u, 2n), whole.ptr.pair.shape(n, q, d, a, u, x1, x2, hx0))) :
        {U32.is_lt(U32.sub(_, Wo.Kind.word(m)), 1) == b : Bool}
      Equal.trans(Bool, U32.is_lt(U32.sub(Wo.Kind.pair(q), Wo.Kind.word(m)), 1), False{}, b,
        kind.eq.lt(Wo.Kind.pair(q), Wo.Kind.word(m), Q.lt.le.trans(Wo.Kind.pair(q), 18, Wo.Kind.word(m), Q.lt.trans(Wo.Kind.pair(q), 16, 18, kind.pair.lt16(q), {==}), word.kind.ge18(m, hm))),
        K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +u} hx0 hr:
      %Equal.sym(U32, O.Right(x2, 7n), 9, shape.kind(x2, 9, Cd.Ptr.flags(d, u, 2n), whole.ptr.con.shape(n, d, a, u, x1, x2, hx0))) : {U32.is_lt(U32.sub(_, Wo.Kind.word(m)), 1) == b : Bool}
      Equal.trans(Bool, U32.is_lt(U32.sub(9, Wo.Kind.word(m)), 1), False{}, b, kind.eq.lt(9, Wo.Kind.word(m), Q.lt.le.trans(9, 18, Wo.Kind.word(m), {==}, word.kind.ge18(m, hm))), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +u} hx0 hr:
      %Equal.sym(U32, O.Right(x2, 7n), 10, shape.kind(x2, 10, Cd.Ptr.flags(d, u, 0n), whole.ptr.fun.shape(n, d, a, u, x1, x2, hx0))) : {U32.is_lt(U32.sub(_, Wo.Kind.word(m)), 1) == b : Bool}
      Equal.trans(Bool, U32.is_lt(U32.sub(10, Wo.Kind.word(m)), 1), False{}, b, kind.eq.lt(10, Wo.Kind.word(m), Q.lt.le.trans(10, 18, Wo.Kind.word(m), {==}, word.kind.ge18(m, hm))), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +u} hx0 hr:
      %Equal.sym(U32, O.Right(x2, 7n), 11, shape.kind(x2, 11, Cd.Ptr.flags(d, u, 0n), whole.ptr.exp.shape(n, d, a, u, x1, x2, hx0))) : {U32.is_lt(U32.sub(_, Wo.Kind.word(m)), 1) == b : Bool}
      Equal.trans(Bool, U32.is_lt(U32.sub(11, Wo.Kind.word(m)), 1), False{}, b, kind.eq.lt(11, Wo.Kind.word(m), Q.lt.le.trans(11, 18, Wo.Kind.word(m), {==}, word.kind.ge18(m, hm))), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +u} hx0 hr:
      %Equal.sym(U32, O.Right(x2, 7n), 12, shape.kind(x2, 12, Cd.Ptr.flags(d, u, 0n), whole.ptr.frame.shape(n, d, a, u, x1, x2, hx0))) : {U32.is_lt(U32.sub(_, Wo.Kind.word(m)), 1) == b : Bool}
      Equal.trans(Bool, U32.is_lt(U32.sub(12, Wo.Kind.word(m)), 1), False{}, b, kind.eq.lt(12, Wo.Kind.word(m), Q.lt.le.trans(12, 18, Wo.Kind.word(m), {==}, word.kind.ge18(m, hm))), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.ctor{+k} hx0 hr:
      +h63 = label.at.gt63(n, k, O.Right(x2, 7n), whole.ctor.label(n, k, x1, x2, hx0))
      Equal.trans(Bool, U32.is_lt(U32.sub(O.Right(x2, 7n), Wo.Kind.word(m)), 1), False{}, b,
        kind.eq.gt(O.Right(x2, 7n), Wo.Kind.word(m), Q.lt.trans(Wo.Kind.word(m), 63, O.Right(x2, 7n), Q.le.lt.trans(Wo.Kind.word(m), 50, 63, word.kind.le50(m, hm), {==}), h63)),
        K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.odd{+k} hx0 hr:
      +h63 = label.at.gt63(n, k, O.Right(x2, 7n), whole.odd.label(n, k, x1, x2, hx0))
      Equal.trans(Bool, U32.is_lt(U32.sub(O.Right(x2, 7n), Wo.Kind.word(m)), 1), False{}, b,
        kind.eq.gt(O.Right(x2, 7n), Wo.Kind.word(m), Q.lt.trans(Wo.Kind.word(m), 63, O.Right(x2, 7n), Q.le.lt.trans(Wo.Kind.word(m), 50, 63, word.kind.le50(m, hm), {==}), h63)),
        K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.lab{+k} hx0 hr:
      %Equal.sym(U32, O.Right(x2, 7n), 5, shape.kind(x2, 5, 16, whole.lab.shape(n, k, x1, x2, hx0))) : {U32.is_lt(U32.sub(_, Wo.Kind.word(m)), 1) == b : Bool}
      Equal.trans(Bool, U32.is_lt(U32.sub(5, Wo.Kind.word(m)), 1), False{}, b, kind.eq.lt(5, Wo.Kind.word(m), Q.lt.le.trans(5, 18, Wo.Kind.word(m), {==}, word.kind.ge18(m, hm))), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.rfl{} hx0 hr:
      %Equal.sym(U32, O.Right(x2, 7n), 2, shape.kind(x2, 2, 16, whole.rfl.shape(n, x1, x2, hx0))) : {U32.is_lt(U32.sub(_, Wo.Kind.word(m)), 1) == b : Bool}
      Equal.trans(Bool, U32.is_lt(U32.sub(2, Wo.Kind.word(m)), 1), False{}, b, kind.eq.lt(2, Wo.Kind.word(m), Q.lt.le.trans(2, 18, Wo.Kind.word(m), {==}, word.kind.ge18(m, hm))), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.opq{} hx0 hr:
      %Equal.sym(U32, O.Right(x2, 7n), 3, shape.kind(x2, 3, 0, whole.opq.shape(n, x1, x2, hx0))) : {U32.is_lt(U32.sub(_, Wo.Kind.word(m)), 1) == b : Bool}
      Equal.trans(Bool, U32.is_lt(U32.sub(3, Wo.Kind.word(m)), 1), False{}, b, kind.eq.lt(3, Wo.Kind.word(m), Q.lt.le.trans(3, 18, Wo.Kind.word(m), {==}, word.kind.ge18(m, hm))), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.nil{} hx0 hr:
      %Equal.sym(U32, O.Right(x2, 7n), 4, shape.kind(x2, 4, 0, whole.nil.shape(n, x1, x2, hx0))) : {U32.is_lt(U32.sub(_, Wo.Kind.word(m)), 1) == b : Bool}
      Equal.trans(Bool, U32.is_lt(U32.sub(4, Wo.Kind.word(m)), 1), False{}, b, kind.eq.lt(4, Wo.Kind.word(m), Q.lt.le.trans(4, 18, Wo.Kind.word(m), {==}, word.kind.ge18(m, hm))), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.nat{+j} hx0 hr:
      %Equal.sym(U32, O.Right(x2, 7n), 16, shape.kind(x2, 16, 16, whole.nat.shape(n, j, x1, x2, hx0))) : {U32.is_lt(U32.sub(_, Wo.Kind.word(m)), 1) == b : Bool}
      Equal.trans(Bool, U32.is_lt(U32.sub(16, Wo.Kind.word(m)), 1), False{}, b, kind.eq.lt(16, Wo.Kind.word(m), Q.lt.le.trans(16, 18, Wo.Kind.word(m), {==}, word.kind.ge18(m, hm))), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.word{+j, +w0} +hx0 hr:
      +hj = whole.word.le(n, j, w0, x1, x2, hx0)
      %Equal.sym(U32, O.Right(x2, 7n), Wo.Kind.word(j), whole.word.kind(n, j, w0, x1, x2, hx0)) : {U32.is_lt(U32.sub(_, Wo.Kind.word(m)), 1) == b : Bool}
      Equal.trans(Bool, U32.is_lt(U32.sub(Wo.Kind.word(j), Wo.Kind.word(m)), 1), Nat.is_eq(j, m), b,
        Equal.trans(Bool, U32.is_lt(U32.sub(Wo.Kind.word(j), Wo.Kind.word(m)), 1), U32.is_eq(Wo.Kind.word(j), Wo.Kind.word(m)), Nat.is_eq(j, m),
          sub.lt.one(Wo.Kind.word(j), Wo.Kind.word(m)), word.kind.eq(j, m, hj, hm)),
        K.some.inj(Bool, Nat.is_eq(j, m), b, hr))
    case Nt.Wd.u32{+w0} hx0 hr:
      %Equal.sym(U32, O.Right(x2, 7n), 17, shape.kind(x2, 17, 16, whole.u32.shape(n, w0, x1, x2, hx0))) : {U32.is_lt(U32.sub(_, Wo.Kind.word(m)), 1) == b : Bool}
      Equal.trans(Bool, U32.is_lt(U32.sub(17, Wo.Kind.word(m)), 1), False{}, b, kind.eq.lt(17, Wo.Kind.word(m), Q.lt.le.trans(17, 18, Wo.Kind.word(m), {==}, word.kind.ge18(m, hm))), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.fun{+f} hx0 hr:
      %Equal.sym(U32, O.Right(x2, 7n), 10, shape.kind(x2, 10, 0, whole.fun.shape(n, f, x1, x2, hx0))) : {U32.is_lt(U32.sub(_, Wo.Kind.word(m)), 1) == b : Bool}
      Equal.trans(Bool, U32.is_lt(U32.sub(10, Wo.Kind.word(m)), 1), False{}, b, kind.eq.lt(10, Wo.Kind.word(m), Q.lt.le.trans(10, 18, Wo.Kind.word(m), {==}, word.kind.ge18(m, hm))), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.exp{+f} hx0 hr:
      %Equal.sym(U32, O.Right(x2, 7n), 11, shape.kind(x2, 11, 0, whole.exp.shape(n, f, x1, x2, hx0))) : {U32.is_lt(U32.sub(_, Wo.Kind.word(m)), 1) == b : Bool}
      Equal.trans(Bool, U32.is_lt(U32.sub(11, Wo.Kind.word(m)), 1), False{}, b, kind.eq.lt(11, Wo.Kind.word(m), Q.lt.le.trans(11, 18, Wo.Kind.word(m), {==}, word.kind.ge18(m, hm))), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.arr{+a, +s, +k0, +u} +hx0 hr:
      +hc = whole.arr.lt24(n, a, s, k0, u, x1, x2, hx0)
      +ak = U32.or(16777216, U32.from_nat(Nt.Flat.code(s, k0)))
      %Equal.sym(U32, O.Right(x2, 7n), ak, whole.arr.kind(n, a, s, k0, u, x1, x2, hx0)) : {U32.is_lt(U32.sub(_, Wo.Kind.word(m)), 1) == b : Bool}
      Equal.trans(Bool, U32.is_lt(U32.sub(ak, Wo.Kind.word(m)), 1), False{}, b,
        kind.eq.gt(ak, Wo.Kind.word(m), Q.lt.le.trans(Wo.Kind.word(m), 16777216, ak, Q.le.lt.trans(Wo.Kind.word(m), 50, 16777216, word.kind.le50(m, hm), {==}), arr.kind.ge24(U32.from_nat(Nt.Flat.code(s, k0)), hc))),
        K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.none{} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.kind{}, x1, x2, Wo.Kind.word(m), 1) == b : Bool}, b, hr)
    case Nt.Wd.hdr{_, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.kind{}, x1, x2, Wo.Kind.word(m), 1) == b : Bool}, b, hr)
    case Nt.Wd.fwd{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.kind{}, x1, x2, Wo.Kind.word(m), 1) == b : Bool}, b, hr)
    case Nt.Wd.adr{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.kind{}, x1, x2, Wo.Kind.word(m), 1) == b : Bool}, b, hr)
    case Nt.Wd.num{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.kind{}, x1, x2, Wo.Kind.word(m), 1) == b : Bool}, b, hr)
    case Nt.Wd.slot{_, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.kind{}, x1, x2, Wo.Kind.word(m), 1) == b : Bool}, b, hr)
    case Nt.Wd.raw{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.kind{}, x1, x2, Wo.Kind.word(m), 1) == b : Bool}, b, hr)
    case Nt.Wd.flat{_, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.kind{}, x1, x2, Wo.Kind.word(m), 1) == b : Bool}, b, hr)

def sound.num(+n: Re.Nums, t: Nt.Num, +x: Nt.Wd, +y: Nt.Wd, +x1: U32, +x2: U32, +b: Bool,
  ht: TestOk(n, Nt.Test.num{t}), hx: Re.Is(n, x, x1, x2), +hrun: {Nt.Test.run(Nt.Test.num{t}, x, y) == Some{b} : Maybe<&2, Bool>}) ->
  {TestVal(Ma.Op.kind{}, x1, x2, Wo.Num.kind(t), 1) == b : Bool}:
  match t ht hrun:
    case Nt.Num.nat{} _ +hr0:
      Equal.trans(Bool, U32.is_lt(U32.sub(O.Right(x2, 7n), 16), 1), Below18(x, 16, 1, x2), b,
        range.below18(n, x, x1, x2, 16, 1, 17, {==}, {==}, {==}, is.to.whole(n, x, x1, x2, Nt.Test.num{Nt.Num.nat{}}, y, b, hx, hr0)),
        below18.num.nat(x, y, x2, b, hr0))
    case Nt.Num.u32{} _ +hr0:
      Equal.trans(Bool, U32.is_lt(U32.sub(O.Right(x2, 7n), 17), 1), Below18(x, 17, 1, x2), b,
        range.below18(n, x, x1, x2, 17, 1, 18, {==}, {==}, {==}, is.to.whole(n, x, x1, x2, Nt.Test.num{Nt.Num.u32{}}, y, b, hx, hr0)),
        below18.num.u32(x, y, x2, b, hr0))
    case Nt.Num.word{+m} hm hr0:
      sound.num.word(n, m, x, y, x1, x2, b, hm, hx, hr0)

def below18.fwd(+n: Re.Nums, w: Nt.Wd, +y: Nt.Wd, +lo: U32, +hi: U32, +b: Bool,
  hw: Re.Whole(n, w, lo, hi), hrun: {Nt.Test.run(Nt.Test.fwd{}, w, y) == Some{b} : Maybe<&2, Bool>}) ->
  {Below18(w, 13, 1, hi) == b : Bool}:
  match w hw hrun:
    case Nt.Wd.ptr{Nt.Cell.pair{q}, _, _, _} _ hr:
      match q hr:
        case Bk.Quan.Q0{} hr0:
          K.some.inj(Bool, False{}, b, hr0)
        case Bk.Quan.Q1{} hr0:
          K.some.inj(Bool, False{}, b, hr0)
        case Bk.Quan.Q2{} hr0:
          K.some.inj(Bool, False{}, b, hr0)
    case Nt.Wd.ptr{Nt.Cell.ctor{_, _}, _, _, _} _ hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _, _} _ hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _, _} _ hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _, _} _ hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _, _} _ hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.ctor{_} _ hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.odd{_} _ hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.lab{_} _ hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.rfl{} _ hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.opq{} _ hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.nil{} _ hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.nat{_} _ hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.word{_, _} _ hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.u32{_} _ hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.fun{_} _ hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.exp{_} _ hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.arr{_, _, _, _} _ hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.fwd{_} _ hr:
      K.some.inj(Bool, True{}, b, hr)
    case Nt.Wd.hdr{+m, +f} +hw0 hr:
      +hm = whole.hdr.fits(n, m, f, lo, hi, hw0)
      +hk = U32.or(15, U32.shln(U32.from_nat(m), 6n))
      %Equal.sym(U32, O.Right(hi, 7n), hk, whole.hdr.kind(n, m, f, lo, hi, hw0)) : {U32.is_lt(U32.sub(_, 13), 1) == b : Bool}
      Equal.trans(Bool, U32.is_lt(U32.sub(hk, 13), 1), False{}, b,
        Equal.trans(Bool, U32.is_lt(U32.sub(hk, 13), 1), U32.is_eq(hk, 13), False{}, sub.lt.one(hk, 13), hdr.kind.ne13(m, hm)),
        K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.none{} _ hr:
      K.none.some(Bool, {False{} == b : Bool}, b, hr)
    case Nt.Wd.adr{a} _ hr:
      K.none.some(Bool, {Below18(Nt.Wd.adr{a}, 13, 1, hi) == b : Bool}, b, hr)
    case Nt.Wd.num{m} _ hr:
      K.none.some(Bool, {Below18(Nt.Wd.num{m}, 13, 1, hi) == b : Bool}, b, hr)
    case Nt.Wd.slot{a, m} _ hr:
      K.none.some(Bool, {Below18(Nt.Wd.slot{a, m}, 13, 1, hi) == b : Bool}, b, hr)
    case Nt.Wd.raw{bs} _ hr:
      K.none.some(Bool, {Below18(Nt.Wd.raw{bs}, 13, 1, hi) == b : Bool}, b, hr)
    case Nt.Wd.flat{ws, p} _ hr:
      K.none.some(Bool, {Below18(Nt.Wd.flat{ws, p}, 13, 1, hi) == b : Bool}, b, hr)

def sound.fwd(+n: Re.Nums, +x: Nt.Wd, +y: Nt.Wd, +x1: U32, +x2: U32, +b: Bool,
  hx: Re.Is(n, x, x1, x2), +hrun: {Nt.Test.run(Nt.Test.fwd{}, x, y) == Some{b} : Maybe<&2, Bool>}) ->
  {TestVal(Ma.Op.kind{}, x1, x2, 13, 1) == b : Bool}:
  +hw = is.to.whole(n, x, x1, x2, Nt.Test.fwd{}, y, b, hx, hrun)
  Equal.trans(Bool, U32.is_lt(U32.sub(O.Right(x2, 7n), 13), 1), Below18(x, 13, 1, x2), b,
    range.below18(n, x, x1, x2, 13, 1, 14, {==}, {==}, {==}, hw),
    below18.fwd(n, x, y, x1, x2, b, hw, hrun))

# Soundness for high-flag bit tests: ptr (32), data (16), unique (64), arr (2^31)
# -------------------------------------------------------------------------------

def HighFlags(w: Nt.Wd, +m: U32, +hi: U32) -> U32:
  match w:
    case Nt.Wd.ptr{Nt.Cell.ctor{_, j}, d, _, u}:
      U32.and(Cd.Ptr.flags(d, u, j), m)
    case Nt.Wd.ptr{Nt.Cell.pair{_}, d, _, u}:
      U32.and(Cd.Ptr.flags(d, u, 2n), m)
    case Nt.Wd.ptr{Nt.Cell.con{}, d, _, u}:
      U32.and(Cd.Ptr.flags(d, u, 2n), m)
    case Nt.Wd.ptr{Nt.Cell.fun{}, d, _, u}:
      U32.and(Cd.Ptr.flags(d, u, 0n), m)
    case Nt.Wd.ptr{Nt.Cell.exp{}, d, _, u}:
      U32.and(Cd.Ptr.flags(d, u, 0n), m)
    case Nt.Wd.ptr{Nt.Cell.frame{}, d, _, u}:
      U32.and(Cd.Ptr.flags(d, u, 0n), m)
    case Nt.Wd.ctor{_}:
      U32.and(16, m)
    case Nt.Wd.odd{_}:
      U32.and(0, m)
    case Nt.Wd.lab{_}:
      U32.and(16, m)
    case Nt.Wd.rfl{}:
      U32.and(16, m)
    case Nt.Wd.opq{}:
      U32.and(0, m)
    case Nt.Wd.nil{}:
      U32.and(0, m)
    case Nt.Wd.nat{_}:
      U32.and(16, m)
    case Nt.Wd.word{_, _}:
      U32.and(16, m)
    case Nt.Wd.u32{_}:
      U32.and(16, m)
    case Nt.Wd.fun{_}:
      U32.and(0, m)
    case Nt.Wd.exp{_}:
      U32.and(0, m)
    case Nt.Wd.arr{_, _, _, u}:
      U32.and(Bool.pick(U32, u, 80, 16), m)
    case Nt.Wd.hdr{_, _}:
      U32.and(0, m)
    case Nt.Wd.fwd{_}:
      U32.and(0, m)
    case _:
      U32.and(hi, m)

def wd.high.flags(+n: Re.Nums, w: Nt.Wd, +lo: U32, +hi: U32, +m: U32,
  +hm: {N.fits(7n, U32.to_nat(m)) == True{} : Bool}, hw: Re.Whole(n, w, lo, hi)) ->
  {U32.and(hi, m) == HighFlags(w, m, hi) : U32}:
  match w hw:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +j}, +d, +a, +u} hw0:
      shape.and.flags(hi, O.Right(hi, 7n), Cd.Ptr.flags(d, u, j), m, whole.ptr.ctor.shape(n, k, j, d, a, u, lo, hi, hw0), hm)
    case Nt.Wd.ptr{Nt.Cell.pair{+q}, +d, +a, +u} hw0:
      shape.and.flags(hi, Wo.Kind.pair(q), Cd.Ptr.flags(d, u, 2n), m, whole.ptr.pair.shape(n, q, d, a, u, lo, hi, hw0), hm)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +u} hw0:
      shape.and.flags(hi, 9, Cd.Ptr.flags(d, u, 2n), m, whole.ptr.con.shape(n, d, a, u, lo, hi, hw0), hm)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +u} hw0:
      shape.and.flags(hi, 10, Cd.Ptr.flags(d, u, 0n), m, whole.ptr.fun.shape(n, d, a, u, lo, hi, hw0), hm)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +u} hw0:
      shape.and.flags(hi, 11, Cd.Ptr.flags(d, u, 0n), m, whole.ptr.exp.shape(n, d, a, u, lo, hi, hw0), hm)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +u} hw0:
      shape.and.flags(hi, 12, Cd.Ptr.flags(d, u, 0n), m, whole.ptr.frame.shape(n, d, a, u, lo, hi, hw0), hm)
    case Nt.Wd.ctor{+k} hw0:
      shape.and.flags(hi, O.Right(hi, 7n), 16, m, whole.ctor.shape(n, k, lo, hi, hw0), hm)
    case Nt.Wd.odd{+k} hw0:
      shape.and.flags(hi, O.Right(hi, 7n), 0, m, whole.odd.shape(n, k, lo, hi, hw0), hm)
    case Nt.Wd.lab{+k} hw0:
      shape.and.flags(hi, 5, 16, m, whole.lab.shape(n, k, lo, hi, hw0), hm)
    case Nt.Wd.rfl{} hw0:
      shape.and.flags(hi, 2, 16, m, whole.rfl.shape(n, lo, hi, hw0), hm)
    case Nt.Wd.opq{} hw0:
      shape.and.flags(hi, 3, 0, m, whole.opq.shape(n, lo, hi, hw0), hm)
    case Nt.Wd.nil{} hw0:
      shape.and.flags(hi, 4, 0, m, whole.nil.shape(n, lo, hi, hw0), hm)
    case Nt.Wd.nat{+j} hw0:
      shape.and.flags(hi, 16, 16, m, whole.nat.shape(n, j, lo, hi, hw0), hm)
    case Nt.Wd.word{+j, +w0} hw0:
      shape.and.flags(hi, Wo.Kind.word(j), 16, m, whole.word.shape(n, j, w0, lo, hi, hw0), hm)
    case Nt.Wd.u32{+w0} hw0:
      shape.and.flags(hi, 17, 16, m, whole.u32.shape(n, w0, lo, hi, hw0), hm)
    case Nt.Wd.fun{+f} hw0:
      shape.and.flags(hi, 10, 0, m, whole.fun.shape(n, f, lo, hi, hw0), hm)
    case Nt.Wd.exp{+f} hw0:
      shape.and.flags(hi, 11, 0, m, whole.exp.shape(n, f, lo, hi, hw0), hm)
    case Nt.Wd.arr{+a, +s, +k0, +u} hw0:
      shape.and.flags(hi, U32.or(16777216, U32.from_nat(Nt.Flat.code(s, k0))), Bool.pick(U32, u, 80, 16), m, whole.arr.shape(n, a, s, k0, u, lo, hi, hw0), hm)
    case Nt.Wd.hdr{+j, +f} hw0:
      shape.and.flags(hi, U32.or(15, U32.shln(U32.from_nat(j), 6n)), 0, m, whole.hdr.shape(n, j, f, lo, hi, hw0), hm)
    case Nt.Wd.fwd{+a} hw0:
      shape.and.flags(hi, 13, 0, m, whole.fwd.shape(n, a, lo, hi, hw0), hm)
    case Nt.Wd.none{} _:
      {==}
    case Nt.Wd.adr{_} _:
      {==}
    case Nt.Wd.num{_} _:
      {==}
    case Nt.Wd.slot{_, _} _:
      {==}
    case Nt.Wd.raw{_} _:
      {==}
    case Nt.Wd.flat{_, _} _:
      {==}

def sound.ptr.of(+n: Re.Nums, w: Nt.Wd, +y: Nt.Wd, +lo: U32, +hi: U32, +b: Bool,
  hw: Re.Whole(n, w, lo, hi), hrun: {Nt.Test.run(Nt.Test.ptr{}, w, y) == Some{b} : Maybe<&2, Bool>}) ->
  {U32.is_eq(HighFlags(w, 32, hi), 32) == b : Bool}:
  match w hw hrun:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +j}, +d, +a, +u} hw0 hr:
      +h16 = whole.ptr.ctor.lt16(n, k, j, d, a, u, lo, hi, hw0)
      %Equal.sym(U32, U32.and(Cd.Ptr.flags(d, u, j), 32), 32, ptr.flags.and32(d, u, j, h16)) : {U32.is_eq(_, 32) == b : Bool}
      K.some.inj(Bool, True{}, b, hr)
    case Nt.Wd.ptr{Nt.Cell.pair{_}, +d, _, +u} _ hr:
      %Equal.sym(U32, U32.and(Cd.Ptr.flags(d, u, 2n), 32), 32, ptr.flags.and32(d, u, 2n, {==})) : {U32.is_eq(_, 32) == b : Bool}
      K.some.inj(Bool, True{}, b, hr)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, _, +u} _ hr:
      %Equal.sym(U32, U32.and(Cd.Ptr.flags(d, u, 2n), 32), 32, ptr.flags.and32(d, u, 2n, {==})) : {U32.is_eq(_, 32) == b : Bool}
      K.some.inj(Bool, True{}, b, hr)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, _, +u} _ hr:
      %Equal.sym(U32, U32.and(Cd.Ptr.flags(d, u, 0n), 32), 32, ptr.flags.and32(d, u, 0n, {==})) : {U32.is_eq(_, 32) == b : Bool}
      K.some.inj(Bool, True{}, b, hr)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, _, +u} _ hr:
      %Equal.sym(U32, U32.and(Cd.Ptr.flags(d, u, 0n), 32), 32, ptr.flags.and32(d, u, 0n, {==})) : {U32.is_eq(_, 32) == b : Bool}
      K.some.inj(Bool, True{}, b, hr)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, _, +u} _ hr:
      %Equal.sym(U32, U32.and(Cd.Ptr.flags(d, u, 0n), 32), 32, ptr.flags.and32(d, u, 0n, {==})) : {U32.is_eq(_, 32) == b : Bool}
      K.some.inj(Bool, True{}, b, hr)
    case Nt.Wd.ctor{_} _ hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.odd{_} _ hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.lab{_} _ hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.rfl{} _ hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.opq{} _ hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.nil{} _ hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.nat{_} _ hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.word{_, _} _ hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.u32{_} _ hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.fun{_} _ hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.exp{_} _ hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.arr{_, _, _, u} _ hr:
      match u hr:
        case True{} hr0:
          K.some.inj(Bool, False{}, b, hr0)
        case False{} hr0:
          K.some.inj(Bool, False{}, b, hr0)
    case Nt.Wd.hdr{_, _} _ hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.fwd{_} _ hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.none{} _ hr:
      K.none.some(Bool, {U32.is_eq(U32.and(hi, 32), 32) == b : Bool}, b, hr)
    case Nt.Wd.adr{_} _ hr:
      K.none.some(Bool, {U32.is_eq(U32.and(hi, 32), 32) == b : Bool}, b, hr)
    case Nt.Wd.num{_} _ hr:
      K.none.some(Bool, {U32.is_eq(U32.and(hi, 32), 32) == b : Bool}, b, hr)
    case Nt.Wd.slot{_, _} _ hr:
      K.none.some(Bool, {U32.is_eq(U32.and(hi, 32), 32) == b : Bool}, b, hr)
    case Nt.Wd.raw{_} _ hr:
      K.none.some(Bool, {U32.is_eq(U32.and(hi, 32), 32) == b : Bool}, b, hr)
    case Nt.Wd.flat{_, _} _ hr:
      K.none.some(Bool, {U32.is_eq(U32.and(hi, 32), 32) == b : Bool}, b, hr)

def sound.ptr(+n: Re.Nums, +x: Nt.Wd, +y: Nt.Wd, +x1: U32, +x2: U32, +b: Bool,
  hx: Re.Is(n, x, x1, x2), +hrun: {Nt.Test.run(Nt.Test.ptr{}, x, y) == Some{b} : Maybe<&2, Bool>}) ->
  {TestVal(Ma.Op.high{}, x1, x2, 32, 32) == b : Bool}:
  +hw = is.to.whole(n, x, x1, x2, Nt.Test.ptr{}, y, b, hx, hrun)
  %Equal.sym(U32, U32.and(x2, 32), HighFlags(x, 32, x2), wd.high.flags(n, x, x1, x2, 32, {==}, hw)) : {U32.is_eq(_, 32) == b : Bool}
  sound.ptr.of(n, x, y, x1, x2, b, hw, hrun)

def sound.data.of(+n: Re.Nums, w: Nt.Wd, +y: Nt.Wd, +lo: U32, +hi: U32, +b: Bool,
  hw: Re.Whole(n, w, lo, hi), hrun: {Nt.Test.run(Nt.Test.data{}, w, y) == Some{b} : Maybe<&2, Bool>}) ->
  {U32.is_eq(HighFlags(w, 16, hi), 16) == b : Bool}:
  match w hw hrun:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +j}, +d, +a, +u} hw0 hr:
      +h16 = whole.ptr.ctor.lt16(n, k, j, d, a, u, lo, hi, hw0)
      Equal.trans(Bool, U32.is_eq(U32.and(Cd.Ptr.flags(d, u, j), 16), 16), d, b, ptr.flags.and16(d, u, j, h16), K.some.inj(Bool, d, b, hr))
    case Nt.Wd.ptr{Nt.Cell.pair{_}, +d, _, +u} _ hr:
      Equal.trans(Bool, U32.is_eq(U32.and(Cd.Ptr.flags(d, u, 2n), 16), 16), d, b, ptr.flags.and16(d, u, 2n, {==}), K.some.inj(Bool, d, b, hr))
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, _, +u} _ hr:
      Equal.trans(Bool, U32.is_eq(U32.and(Cd.Ptr.flags(d, u, 2n), 16), 16), d, b, ptr.flags.and16(d, u, 2n, {==}), K.some.inj(Bool, d, b, hr))
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, _, +u} _ hr:
      Equal.trans(Bool, U32.is_eq(U32.and(Cd.Ptr.flags(d, u, 0n), 16), 16), d, b, ptr.flags.and16(d, u, 0n, {==}), K.some.inj(Bool, d, b, hr))
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, _, +u} _ hr:
      Equal.trans(Bool, U32.is_eq(U32.and(Cd.Ptr.flags(d, u, 0n), 16), 16), d, b, ptr.flags.and16(d, u, 0n, {==}), K.some.inj(Bool, d, b, hr))
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, _, +u} _ hr:
      Equal.trans(Bool, U32.is_eq(U32.and(Cd.Ptr.flags(d, u, 0n), 16), 16), d, b, ptr.flags.and16(d, u, 0n, {==}), K.some.inj(Bool, d, b, hr))
    case Nt.Wd.ctor{_} _ hr:
      K.some.inj(Bool, True{}, b, hr)
    case Nt.Wd.odd{_} _ hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.lab{_} _ hr:
      K.some.inj(Bool, True{}, b, hr)
    case Nt.Wd.rfl{} _ hr:
      K.some.inj(Bool, True{}, b, hr)
    case Nt.Wd.opq{} _ hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.nil{} _ hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.nat{_} _ hr:
      K.some.inj(Bool, True{}, b, hr)
    case Nt.Wd.word{_, _} _ hr:
      K.some.inj(Bool, True{}, b, hr)
    case Nt.Wd.u32{_} _ hr:
      K.some.inj(Bool, True{}, b, hr)
    case Nt.Wd.fun{_} _ hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.exp{_} _ hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.arr{_, _, _, u} _ hr:
      match u hr:
        case True{} hr0:
          K.some.inj(Bool, True{}, b, hr0)
        case False{} hr0:
          K.some.inj(Bool, True{}, b, hr0)
    case Nt.Wd.hdr{_, _} _ hr:
      K.none.some(Bool, {False{} == b : Bool}, b, hr)
    case Nt.Wd.fwd{_} _ hr:
      K.none.some(Bool, {False{} == b : Bool}, b, hr)
    case Nt.Wd.none{} _ hr:
      K.none.some(Bool, {U32.is_eq(U32.and(hi, 16), 16) == b : Bool}, b, hr)
    case Nt.Wd.adr{_} _ hr:
      K.none.some(Bool, {U32.is_eq(U32.and(hi, 16), 16) == b : Bool}, b, hr)
    case Nt.Wd.num{_} _ hr:
      K.none.some(Bool, {U32.is_eq(U32.and(hi, 16), 16) == b : Bool}, b, hr)
    case Nt.Wd.slot{_, _} _ hr:
      K.none.some(Bool, {U32.is_eq(U32.and(hi, 16), 16) == b : Bool}, b, hr)
    case Nt.Wd.raw{_} _ hr:
      K.none.some(Bool, {U32.is_eq(U32.and(hi, 16), 16) == b : Bool}, b, hr)
    case Nt.Wd.flat{_, _} _ hr:
      K.none.some(Bool, {U32.is_eq(U32.and(hi, 16), 16) == b : Bool}, b, hr)

def sound.data(+n: Re.Nums, +x: Nt.Wd, +y: Nt.Wd, +x1: U32, +x2: U32, +b: Bool,
  hx: Re.Is(n, x, x1, x2), +hrun: {Nt.Test.run(Nt.Test.data{}, x, y) == Some{b} : Maybe<&2, Bool>}) ->
  {TestVal(Ma.Op.high{}, x1, x2, 16, 16) == b : Bool}:
  +hw = is.to.whole(n, x, x1, x2, Nt.Test.data{}, y, b, hx, hrun)
  %Equal.sym(U32, U32.and(x2, 16), HighFlags(x, 16, x2), wd.high.flags(n, x, x1, x2, 16, {==}, hw)) : {U32.is_eq(_, 16) == b : Bool}
  sound.data.of(n, x, y, x1, x2, b, hw, hrun)

def sound.unique.of(+n: Re.Nums, w: Nt.Wd, +y: Nt.Wd, +lo: U32, +hi: U32, +b: Bool,
  hw: Re.Whole(n, w, lo, hi), hrun: {Nt.Test.run(Nt.Test.unique{}, w, y) == Some{b} : Maybe<&2, Bool>}) ->
  {U32.is_eq(HighFlags(w, 64, hi), 64) == b : Bool}:
  match w hw hrun:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +j}, +d, +a, +u} hw0 hr:
      +h16 = whole.ptr.ctor.lt16(n, k, j, d, a, u, lo, hi, hw0)
      Equal.trans(Bool, U32.is_eq(U32.and(Cd.Ptr.flags(d, u, j), 64), 64), u, b, ptr.flags.and64(d, u, j, h16), K.some.inj(Bool, u, b, hr))
    case Nt.Wd.ptr{Nt.Cell.pair{_}, +d, _, +u} _ hr:
      Equal.trans(Bool, U32.is_eq(U32.and(Cd.Ptr.flags(d, u, 2n), 64), 64), u, b, ptr.flags.and64(d, u, 2n, {==}), K.some.inj(Bool, u, b, hr))
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, _, +u} _ hr:
      Equal.trans(Bool, U32.is_eq(U32.and(Cd.Ptr.flags(d, u, 2n), 64), 64), u, b, ptr.flags.and64(d, u, 2n, {==}), K.some.inj(Bool, u, b, hr))
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, _, +u} _ hr:
      Equal.trans(Bool, U32.is_eq(U32.and(Cd.Ptr.flags(d, u, 0n), 64), 64), u, b, ptr.flags.and64(d, u, 0n, {==}), K.some.inj(Bool, u, b, hr))
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, _, +u} _ hr:
      Equal.trans(Bool, U32.is_eq(U32.and(Cd.Ptr.flags(d, u, 0n), 64), 64), u, b, ptr.flags.and64(d, u, 0n, {==}), K.some.inj(Bool, u, b, hr))
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, _, +u} _ hr:
      Equal.trans(Bool, U32.is_eq(U32.and(Cd.Ptr.flags(d, u, 0n), 64), 64), u, b, ptr.flags.and64(d, u, 0n, {==}), K.some.inj(Bool, u, b, hr))
    case Nt.Wd.ctor{_} _ hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.odd{_} _ hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.lab{_} _ hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.rfl{} _ hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.opq{} _ hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.nil{} _ hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.nat{_} _ hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.word{_, _} _ hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.u32{_} _ hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.fun{_} _ hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.exp{_} _ hr:
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.arr{_, _, _, u} _ hr:
      match u hr:
        case True{} hr0:
          K.some.inj(Bool, True{}, b, hr0)
        case False{} hr0:
          K.some.inj(Bool, False{}, b, hr0)
    case Nt.Wd.hdr{_, _} _ hr:
      K.none.some(Bool, {False{} == b : Bool}, b, hr)
    case Nt.Wd.fwd{_} _ hr:
      K.none.some(Bool, {False{} == b : Bool}, b, hr)
    case Nt.Wd.none{} _ hr:
      K.none.some(Bool, {U32.is_eq(U32.and(hi, 64), 64) == b : Bool}, b, hr)
    case Nt.Wd.adr{_} _ hr:
      K.none.some(Bool, {U32.is_eq(U32.and(hi, 64), 64) == b : Bool}, b, hr)
    case Nt.Wd.num{_} _ hr:
      K.none.some(Bool, {U32.is_eq(U32.and(hi, 64), 64) == b : Bool}, b, hr)
    case Nt.Wd.slot{_, _} _ hr:
      K.none.some(Bool, {U32.is_eq(U32.and(hi, 64), 64) == b : Bool}, b, hr)
    case Nt.Wd.raw{_} _ hr:
      K.none.some(Bool, {U32.is_eq(U32.and(hi, 64), 64) == b : Bool}, b, hr)
    case Nt.Wd.flat{_, _} _ hr:
      K.none.some(Bool, {U32.is_eq(U32.and(hi, 64), 64) == b : Bool}, b, hr)

def sound.unique(+n: Re.Nums, +x: Nt.Wd, +y: Nt.Wd, +x1: U32, +x2: U32, +b: Bool,
  hx: Re.Is(n, x, x1, x2), +hrun: {Nt.Test.run(Nt.Test.unique{}, x, y) == Some{b} : Maybe<&2, Bool>}) ->
  {TestVal(Ma.Op.high{}, x1, x2, 64, 64) == b : Bool}:
  +hw = is.to.whole(n, x, x1, x2, Nt.Test.unique{}, y, b, hx, hrun)
  %Equal.sym(U32, U32.and(x2, 64), HighFlags(x, 64, x2), wd.high.flags(n, x, x1, x2, 64, {==}, hw)) : {U32.is_eq(_, 64) == b : Bool}
  sound.unique.of(n, x, y, x1, x2, b, hw, hrun)

def shape.arr.false(+hi: U32, +k: U32, +f: U32, hs: HiShape(hi, k, f), h24: {U32.is_lt(k, 16777216) == True{} : Bool}) ->
  {U32.is_eq(U32.and(hi, 2147483648), 2147483648) == False{} : Bool}:
  %Equal.sym(U32, U32.and(hi, Wo.High(16777216, 0)), Wo.High(U32.and(k, 16777216), U32.and(f, 0)), shape.and.mask(hi, k, f, 16777216, 0, hs, fits25.bit24(), {==})) :
    {U32.is_eq(_, 2147483648) == False{} : Bool}
  %Equal.sym(U32, U32.and(k, 16777216), 0, lt24.and.bit24(k, h24)) : {U32.is_eq(Wo.High(_, U32.and(f, 0)), 2147483648) == False{} : Bool}
  %Equal.sym(U32, U32.and(f, 0), 0, H.u32.and.zero(f)) : {U32.is_eq(Wo.High(0, _), 2147483648) == False{} : Bool}
  {==}

def sound.arr(+n: Re.Nums, x: Nt.Wd, +y: Nt.Wd, +x1: U32, +x2: U32, +b: Bool,
  hx: Re.Is(n, x, x1, x2), hrun: {Nt.Test.run(Nt.Test.arr{}, x, y) == Some{b} : Maybe<&2, Bool>}) ->
  {TestVal(Ma.Op.high{}, x1, x2, 2147483648, 2147483648) == b : Bool}:
  match x hx hrun:
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +j}, +d, +a, +u} +hx0 hr:
      +h24 = label.at.lt24(n, k, O.Right(x2, 7n), whole.ptr.ctor.label(n, k, j, d, a, u, x1, x2, hx0))
      Equal.trans(Bool, U32.is_eq(U32.and(x2, 2147483648), 2147483648), False{}, b, shape.arr.false(x2, O.Right(x2, 7n), Cd.Ptr.flags(d, u, j), whole.ptr.ctor.shape(n, k, j, d, a, u, x1, x2, hx0), h24), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.ptr{Nt.Cell.pair{+q}, +d, +a, +u} hx0 hr:
      Equal.trans(Bool, U32.is_eq(U32.and(x2, 2147483648), 2147483648), False{}, b,
        shape.arr.false(x2, Wo.Kind.pair(q), Cd.Ptr.flags(d, u, 2n), whole.ptr.pair.shape(n, q, d, a, u, x1, x2, hx0), kind.pair.lt24(q)),
        K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +u} hx0 hr:
      Equal.trans(Bool, U32.is_eq(U32.and(x2, 2147483648), 2147483648), False{}, b,
        shape.arr.false(x2, 9, Cd.Ptr.flags(d, u, 2n), whole.ptr.con.shape(n, d, a, u, x1, x2, hx0), {==}), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +u} hx0 hr:
      Equal.trans(Bool, U32.is_eq(U32.and(x2, 2147483648), 2147483648), False{}, b,
        shape.arr.false(x2, 10, Cd.Ptr.flags(d, u, 0n), whole.ptr.fun.shape(n, d, a, u, x1, x2, hx0), {==}), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +u} hx0 hr:
      Equal.trans(Bool, U32.is_eq(U32.and(x2, 2147483648), 2147483648), False{}, b,
        shape.arr.false(x2, 11, Cd.Ptr.flags(d, u, 0n), whole.ptr.exp.shape(n, d, a, u, x1, x2, hx0), {==}), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +u} hx0 hr:
      Equal.trans(Bool, U32.is_eq(U32.and(x2, 2147483648), 2147483648), False{}, b,
        shape.arr.false(x2, 12, Cd.Ptr.flags(d, u, 0n), whole.ptr.frame.shape(n, d, a, u, x1, x2, hx0), {==}), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.ctor{+k} +hx0 hr:
      +h24 = label.at.lt24(n, k, O.Right(x2, 7n), whole.ctor.label(n, k, x1, x2, hx0))
      Equal.trans(Bool, U32.is_eq(U32.and(x2, 2147483648), 2147483648), False{}, b, shape.arr.false(x2, O.Right(x2, 7n), 16, whole.ctor.shape(n, k, x1, x2, hx0), h24), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.odd{+k} +hx0 hr:
      +h24 = label.at.lt24(n, k, O.Right(x2, 7n), whole.odd.label(n, k, x1, x2, hx0))
      Equal.trans(Bool, U32.is_eq(U32.and(x2, 2147483648), 2147483648), False{}, b, shape.arr.false(x2, O.Right(x2, 7n), 0, whole.odd.shape(n, k, x1, x2, hx0), h24), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.lab{+k} hx0 hr:
      Equal.trans(Bool, U32.is_eq(U32.and(x2, 2147483648), 2147483648), False{}, b, shape.arr.false(x2, 5, 16, whole.lab.shape(n, k, x1, x2, hx0), {==}), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.rfl{} hx0 hr:
      Equal.trans(Bool, U32.is_eq(U32.and(x2, 2147483648), 2147483648), False{}, b,
        shape.arr.false(x2, 2, 16, whole.rfl.shape(n, x1, x2, hx0), {==}), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.opq{} hx0 hr:
      Equal.trans(Bool, U32.is_eq(U32.and(x2, 2147483648), 2147483648), False{}, b,
        shape.arr.false(x2, 3, 0, whole.opq.shape(n, x1, x2, hx0), {==}), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.nil{} hx0 hr:
      Equal.trans(Bool, U32.is_eq(U32.and(x2, 2147483648), 2147483648), False{}, b,
        shape.arr.false(x2, 4, 0, whole.nil.shape(n, x1, x2, hx0), {==}), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.nat{+j} hx0 hr:
      Equal.trans(Bool, U32.is_eq(U32.and(x2, 2147483648), 2147483648), False{}, b, shape.arr.false(x2, 16, 16, whole.nat.shape(n, j, x1, x2, hx0), {==}), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.word{+j, +w0} +hx0 hr:
      +hj = whole.word.le(n, j, w0, x1, x2, hx0)
      Equal.trans(Bool, U32.is_eq(U32.and(x2, 2147483648), 2147483648), False{}, b, shape.arr.false(x2, Wo.Kind.word(j), 16, whole.word.shape(n, j, w0, x1, x2, hx0), word.kind.lt24(j, hj)), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.u32{+w0} hx0 hr:
      Equal.trans(Bool, U32.is_eq(U32.and(x2, 2147483648), 2147483648), False{}, b,
        shape.arr.false(x2, 17, 16, whole.u32.shape(n, w0, x1, x2, hx0), {==}), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.fun{+f} hx0 hr:
      Equal.trans(Bool, U32.is_eq(U32.and(x2, 2147483648), 2147483648), False{}, b,
        shape.arr.false(x2, 10, 0, whole.fun.shape(n, f, x1, x2, hx0), {==}), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.exp{+f} hx0 hr:
      Equal.trans(Bool, U32.is_eq(U32.and(x2, 2147483648), 2147483648), False{}, b,
        shape.arr.false(x2, 11, 0, whole.exp.shape(n, f, x1, x2, hx0), {==}), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.arr{+a, +s, +k0, +u} +hx0 hr:
      +hc = whole.arr.lt24(n, a, s, k0, u, x1, x2, hx0)
      +ak = U32.or(16777216, U32.from_nat(Nt.Flat.code(s, k0)))
      +af = Bool.pick(U32, u, 80, 16)
      %Equal.sym(U32, U32.and(x2, Wo.High(16777216, 0)), Wo.High(U32.and(ak, 16777216), U32.and(af, 0)), shape.and.mask(x2, ak, af, 16777216, 0, whole.arr.shape(n, a, s, k0, u, x1, x2, hx0), fits25.bit24(), {==})) :
        {U32.is_eq(_, 2147483648) == b : Bool}
      %Equal.sym(U32, U32.and(ak, 16777216), 16777216, arr.kind.and.bit24(U32.from_nat(Nt.Flat.code(s, k0)), hc)) : {U32.is_eq(Wo.High(_, U32.and(af, 0)), 2147483648) == b : Bool}
      %Equal.sym(U32, U32.and(af, 0), 0, H.u32.and.zero(af)) : {U32.is_eq(Wo.High(16777216, _), 2147483648) == b : Bool}
      K.some.inj(Bool, True{}, b, hr)
    case Nt.Wd.hdr{+j, +f} +hx0 hr:
      +hj = whole.hdr.fits(n, j, f, x1, x2, hx0)
      Equal.trans(Bool, U32.is_eq(U32.and(x2, 2147483648), 2147483648), False{}, b,
        shape.arr.false(x2, U32.or(15, U32.shln(U32.from_nat(j), 6n)), 0, whole.hdr.shape(n, j, f, x1, x2, hx0), hdr.kind.lt24(j, hj)), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.fwd{+a} hx0 hr:
      Equal.trans(Bool, U32.is_eq(U32.and(x2, 2147483648), 2147483648), False{}, b,
        shape.arr.false(x2, 13, 0, whole.fwd.shape(n, a, x1, x2, hx0), {==}), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.none{} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.high{}, x1, x2, 2147483648, 2147483648) == b : Bool}, b, hr)
    case Nt.Wd.adr{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.high{}, x1, x2, 2147483648, 2147483648) == b : Bool}, b, hr)
    case Nt.Wd.num{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.high{}, x1, x2, 2147483648, 2147483648) == b : Bool}, b, hr)
    case Nt.Wd.slot{_, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.high{}, x1, x2, 2147483648, 2147483648) == b : Bool}, b, hr)
    case Nt.Wd.raw{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.high{}, x1, x2, 2147483648, 2147483648) == b : Bool}, b, hr)
    case Nt.Wd.flat{_, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.high{}, x1, x2, 2147483648, 2147483648) == b : Bool}, b, hr)

# Soundness for exact-word tests: lab, same, rfl, nil, none, small
# ----------------------------------------------------------------

# Helper: hi != Wo.High(k2, f2) whenever O.Right(hi, 7n) != k2 (for 25-bit k2 and 7-bit f2)
def hi.ne.of.kind.if(c: Bool, +hi: U32, +k2: U32, +f2: U32,
  +hk2: {N.fits(25n, U32.to_nat(k2)) == True{} : Bool},
  +hf2: {N.fits(7n, U32.to_nat(f2)) == True{} : Bool},
  hne: {U32.is_eq(O.Right(hi, 7n), k2) == False{} : Bool},
  ec: {U32.is_eq(hi, Wo.High(k2, f2)) == c : Bool}) -> {c == False{} : Bool}:
  match c ec:
    case False{} _:
      {==}
    case True{} ec0:
      +ehi = Q.eq.of(hi, Wo.High(k2, f2), ec0)
      +ek = Equal.trans(U32, O.Right(hi, 7n), O.Right(Wo.High(k2, f2), 7n), k2,
        Equal.cong(U32, U32, v => O.Right(v, 7n), hi, Wo.High(k2, f2), ehi), high.kind(k2, f2, hk2, hf2))
      K.ft({True{} == False{} : Bool},
        Equal.trans(Bool, True{}, U32.is_eq(k2, k2), False{},
          Equal.sym(Bool, U32.is_eq(k2, k2), True{}, Q.eq.same(k2)),
          (%ek : {U32.is_eq(_, k2) == False{} : Bool}; hne)))

def hi.ne.of.kind(+hi: U32, +k2: U32, +f2: U32,
  +hk2: {N.fits(25n, U32.to_nat(k2)) == True{} : Bool},
  +hf2: {N.fits(7n, U32.to_nat(f2)) == True{} : Bool},
  hne: {U32.is_eq(O.Right(hi, 7n), k2) == False{} : Bool}) -> {U32.is_eq(hi, Wo.High(k2, f2)) == False{} : Bool}:
  hi.ne.of.kind.if(U32.is_eq(hi, Wo.High(k2, f2)), hi, k2, f2, hk2, hf2, hne, {==})

# Notice how hi.ne.of.kind + range.below18 proves hi != Wo.High(k2, f2) in 2 lines for any k2 < 18!
def below18.hi.ne(+n: Re.Nums, +w: Nt.Wd, +lo: U32, +hi: U32, +k2: U32, +f2: U32, +d: U32,
  +hk2: {N.fits(25n, U32.to_nat(k2)) == True{} : Bool},
  +hf2: {N.fits(7n, U32.to_nat(f2)) == True{} : Bool},
  +had: {U32.is_le(k2, d) == True{} : Bool},
  +edc: {U32.sub(d, k2) == 1 : U32},
  +hd18: {U32.is_le(d, 18) == True{} : Bool},
  hw: Re.Whole(n, w, lo, hi), hb: {Below18(w, k2, 1, hi) == False{} : Bool}) ->
  {U32.is_eq(hi, Wo.High(k2, f2)) == False{} : Bool}:
  hi.ne.of.kind(hi, k2, f2, hk2, hf2,
    Equal.trans(Bool, U32.is_eq(O.Right(hi, 7n), k2), U32.is_lt(U32.sub(O.Right(hi, 7n), k2), 1), False{},
      Equal.sym(Bool, U32.is_lt(U32.sub(O.Right(hi, 7n), k2), 1), U32.is_eq(O.Right(hi, 7n), k2), sub.lt.one(O.Right(hi, 7n), k2)),
      Equal.trans(Bool, U32.is_lt(U32.sub(O.Right(hi, 7n), k2), 1), Below18(w, k2, 1, hi), False{},
        range.below18(n, w, lo, hi, k2, 1, d, had, edc, hd18, hw), hb)))

def eq.hi.false(+x1: U32, +x2: U32, +y1: U32, +y2: U32, h: {U32.is_eq(x2, y2) == False{} : Bool}) ->
  {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == False{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(x2, y2), False{}, h) : {(U32.is_eq(x1, y1) && _) == False{} : Bool}
  K.and.f(U32.is_eq(x1, y1))

def eq.lo.false(+x1: U32, +x2: U32, +y1: U32, +y2: U32, h: {U32.is_eq(x1, y1) == False{} : Bool}) ->
  {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == False{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(x1, y1), False{}, h) : {(_ && U32.is_eq(x2, y2)) == False{} : Bool}
  {==}

def below18.pair.f(q: Bk.Quan, +a: U32, +h0: {U32.is_lt(U32.sub(6, a), 1) == False{} : Bool},
  +h1: {U32.is_lt(U32.sub(7, a), 1) == False{} : Bool}, +h2: {U32.is_lt(U32.sub(8, a), 1) == False{} : Bool}) ->
  {U32.is_lt(U32.sub(Wo.Kind.pair(q), a), 1) == False{} : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      h0
    case Bk.Quan.Q1{}:
      h1
    case Bk.Quan.Q2{}:
      h2

def sound.lab.of(+n: Re.Nums, +k: Re.Bs(), +xk: U32, x: Nt.Wd, +y: Nt.Wd, +x1: U32, +x2: U32, +b: Bool,
  hinj: LabelsInj(n), +hkl: Re.Label.at(n, k, xk), hx: Re.Is(n, x, x1, x2),
  hrun: {Nt.Test.run(Nt.Test.lab{k}, x, y) == Some{b} : Maybe<&2, Bool>}) ->
  {TestVal(Ma.Op.eq{}, x1, x2, xk, Wo.High(5, 16)) == b : Bool}:
  match x hx hrun:
    case Nt.Wd.lab{+j} +hx0 hr:
      +hjl = whole.lab.label(n, j, x1, x2, hx0)
      %Equal.sym(U32, x2, Wo.High(5, 16), whole.hi.eq(n, Nt.Wd.lab{j}, x1, x2, Wo.High(5, 16), hx0, {==})) : {(U32.is_eq(x1, xk) && U32.is_eq(_, Wo.High(5, 16))) == b : Bool}
      Equal.trans(Bool, U32.is_eq(x1, xk) && True{}, Sd.Name.is_eq(j, k), b,
        Equal.trans(Bool, U32.is_eq(x1, xk) && True{}, U32.is_eq(x1, xk), Sd.Name.is_eq(j, k),
          K.and.t(U32.is_eq(x1, xk)), label.eq(n, j, k, x1, xk, hinj, hjl, hkl)),
        K.some.inj(Bool, Sd.Name.is_eq(j, k), b, hr))
    case Nt.Wd.ptr{Nt.Cell.pair{+q}, +d, +a, +u} hx0 hr:
      Equal.trans(Bool, TestVal(Ma.Op.eq{}, x1, x2, xk, Wo.High(5, 16)), False{}, b,
        eq.hi.false(x1, x2, xk, Wo.High(5, 16), below18.hi.ne(n, Nt.Wd.ptr{Nt.Cell.pair{q}, d, a, u}, x1, x2, 5, 16, 6, {==}, {==}, {==}, {==}, {==}, hx0, below18.pair.f(q, 5, {==}, {==}, {==}))),
        K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.ptr{Nt.Cell.ctor{+j, +m}, +d, +a, +u} hx0 hr:
      Equal.trans(Bool, TestVal(Ma.Op.eq{}, x1, x2, xk, Wo.High(5, 16)), False{}, b,
        eq.hi.false(x1, x2, xk, Wo.High(5, 16), below18.hi.ne(n, Nt.Wd.ptr{Nt.Cell.ctor{j, m}, d, a, u}, x1, x2, 5, 16, 6, {==}, {==}, {==}, {==}, {==}, hx0, {==})), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +u} hx0 hr:
      Equal.trans(Bool, TestVal(Ma.Op.eq{}, x1, x2, xk, Wo.High(5, 16)), False{}, b,
        eq.hi.false(x1, x2, xk, Wo.High(5, 16), below18.hi.ne(n, Nt.Wd.ptr{Nt.Cell.con{}, d, a, u}, x1, x2, 5, 16, 6, {==}, {==}, {==}, {==}, {==}, hx0, {==})), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +u} hx0 hr:
      Equal.trans(Bool, TestVal(Ma.Op.eq{}, x1, x2, xk, Wo.High(5, 16)), False{}, b,
        eq.hi.false(x1, x2, xk, Wo.High(5, 16), below18.hi.ne(n, Nt.Wd.ptr{Nt.Cell.fun{}, d, a, u}, x1, x2, 5, 16, 6, {==}, {==}, {==}, {==}, {==}, hx0, {==})), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +u} hx0 hr:
      Equal.trans(Bool, TestVal(Ma.Op.eq{}, x1, x2, xk, Wo.High(5, 16)), False{}, b,
        eq.hi.false(x1, x2, xk, Wo.High(5, 16), below18.hi.ne(n, Nt.Wd.ptr{Nt.Cell.exp{}, d, a, u}, x1, x2, 5, 16, 6, {==}, {==}, {==}, {==}, {==}, hx0, {==})), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +u} hx0 hr:
      Equal.trans(Bool, TestVal(Ma.Op.eq{}, x1, x2, xk, Wo.High(5, 16)), False{}, b,
        eq.hi.false(x1, x2, xk, Wo.High(5, 16), below18.hi.ne(n, Nt.Wd.ptr{Nt.Cell.frame{}, d, a, u}, x1, x2, 5, 16, 6, {==}, {==}, {==}, {==}, {==}, hx0, {==})), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.ctor{+j} hx0 hr:
      Equal.trans(Bool, TestVal(Ma.Op.eq{}, x1, x2, xk, Wo.High(5, 16)), False{}, b,
        eq.hi.false(x1, x2, xk, Wo.High(5, 16), below18.hi.ne(n, Nt.Wd.ctor{j}, x1, x2, 5, 16, 6, {==}, {==}, {==}, {==}, {==}, hx0, {==})), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.odd{+j} hx0 hr:
      Equal.trans(Bool, TestVal(Ma.Op.eq{}, x1, x2, xk, Wo.High(5, 16)), False{}, b,
        eq.hi.false(x1, x2, xk, Wo.High(5, 16), below18.hi.ne(n, Nt.Wd.odd{j}, x1, x2, 5, 16, 6, {==}, {==}, {==}, {==}, {==}, hx0, {==})), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.rfl{} hx0 hr:
      Equal.trans(Bool, TestVal(Ma.Op.eq{}, x1, x2, xk, Wo.High(5, 16)), False{}, b,
        eq.hi.false(x1, x2, xk, Wo.High(5, 16), below18.hi.ne(n, Nt.Wd.rfl{}, x1, x2, 5, 16, 6, {==}, {==}, {==}, {==}, {==}, hx0, {==})), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.opq{} hx0 hr:
      Equal.trans(Bool, TestVal(Ma.Op.eq{}, x1, x2, xk, Wo.High(5, 16)), False{}, b,
        eq.hi.false(x1, x2, xk, Wo.High(5, 16), below18.hi.ne(n, Nt.Wd.opq{}, x1, x2, 5, 16, 6, {==}, {==}, {==}, {==}, {==}, hx0, {==})), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.nil{} hx0 hr:
      Equal.trans(Bool, TestVal(Ma.Op.eq{}, x1, x2, xk, Wo.High(5, 16)), False{}, b,
        eq.hi.false(x1, x2, xk, Wo.High(5, 16), below18.hi.ne(n, Nt.Wd.nil{}, x1, x2, 5, 16, 6, {==}, {==}, {==}, {==}, {==}, hx0, {==})), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.nat{+j} hx0 hr:
      Equal.trans(Bool, TestVal(Ma.Op.eq{}, x1, x2, xk, Wo.High(5, 16)), False{}, b,
        eq.hi.false(x1, x2, xk, Wo.High(5, 16), below18.hi.ne(n, Nt.Wd.nat{j}, x1, x2, 5, 16, 6, {==}, {==}, {==}, {==}, {==}, hx0, {==})), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.word{+j, +w0} hx0 hr:
      Equal.trans(Bool, TestVal(Ma.Op.eq{}, x1, x2, xk, Wo.High(5, 16)), False{}, b,
        eq.hi.false(x1, x2, xk, Wo.High(5, 16), below18.hi.ne(n, Nt.Wd.word{j, w0}, x1, x2, 5, 16, 6, {==}, {==}, {==}, {==}, {==}, hx0, {==})), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.u32{+w0} hx0 hr:
      Equal.trans(Bool, TestVal(Ma.Op.eq{}, x1, x2, xk, Wo.High(5, 16)), False{}, b,
        eq.hi.false(x1, x2, xk, Wo.High(5, 16), below18.hi.ne(n, Nt.Wd.u32{w0}, x1, x2, 5, 16, 6, {==}, {==}, {==}, {==}, {==}, hx0, {==})), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.fun{+f} hx0 hr:
      Equal.trans(Bool, TestVal(Ma.Op.eq{}, x1, x2, xk, Wo.High(5, 16)), False{}, b,
        eq.hi.false(x1, x2, xk, Wo.High(5, 16), below18.hi.ne(n, Nt.Wd.fun{f}, x1, x2, 5, 16, 6, {==}, {==}, {==}, {==}, {==}, hx0, {==})), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.exp{+f} hx0 hr:
      Equal.trans(Bool, TestVal(Ma.Op.eq{}, x1, x2, xk, Wo.High(5, 16)), False{}, b,
        eq.hi.false(x1, x2, xk, Wo.High(5, 16), below18.hi.ne(n, Nt.Wd.exp{f}, x1, x2, 5, 16, 6, {==}, {==}, {==}, {==}, {==}, hx0, {==})), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.arr{+a, +s, +k0, +u} hx0 hr:
      Equal.trans(Bool, TestVal(Ma.Op.eq{}, x1, x2, xk, Wo.High(5, 16)), False{}, b,
        eq.hi.false(x1, x2, xk, Wo.High(5, 16), below18.hi.ne(n, Nt.Wd.arr{a, s, k0, u}, x1, x2, 5, 16, 6, {==}, {==}, {==}, {==}, {==}, hx0, {==})), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.none{} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, xk, Wo.High(5, 16)) == b : Bool}, b, hr)
    case Nt.Wd.hdr{_, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, xk, Wo.High(5, 16)) == b : Bool}, b, hr)
    case Nt.Wd.fwd{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, xk, Wo.High(5, 16)) == b : Bool}, b, hr)
    case Nt.Wd.adr{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, xk, Wo.High(5, 16)) == b : Bool}, b, hr)
    case Nt.Wd.num{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, xk, Wo.High(5, 16)) == b : Bool}, b, hr)
    case Nt.Wd.slot{_, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, xk, Wo.High(5, 16)) == b : Bool}, b, hr)
    case Nt.Wd.raw{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, xk, Wo.High(5, 16)) == b : Bool}, b, hr)
    case Nt.Wd.flat{_, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, xk, Wo.High(5, 16)) == b : Bool}, b, hr)

def sound.lab(+n: Re.Nums, +k: Re.Bs(), +x: Nt.Wd, +y: Nt.Wd, +x1: U32, +x2: U32, +b: Bool,
  hinj: LabelsInj(n), +hlk: Re.Label(n, k), hx: Re.Is(n, x, x1, x2),
  hrun: {Nt.Test.run(Nt.Test.lab{k}, x, y) == Some{b} : Maybe<&2, Bool>}) ->
  {TestVal(Ma.Op.eq{}, x1, x2, Re.Number(n, Cd.Word32.label{k}), Wo.High(5, 16)) == b : Bool}:
  (+xk, +hkl) = hlk
  %Equal.sym(U32, Re.Number(n, Cd.Word32.label{k}), xk, num.label(n, k, xk, hkl)) : {TestVal(Ma.Op.eq{}, x1, x2, _, Wo.High(5, 16)) == b : Bool}
  sound.lab.of(n, k, xk, x, y, x1, x2, b, hinj, hkl, hx, hrun)

def sound.same.lab(+n: Re.Nums, +j: Re.Bs(), y: Nt.Wd, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +b: Bool,
  hinj: LabelsInj(n), +hx0: Re.Whole(n, Nt.Wd.lab{j}, x1, x2), hy: Re.Is(n, y, y1, y2),
  hrun: {Nt.Test.run(Nt.Test.same{}, Nt.Wd.lab{j}, y) == Some{b} : Maybe<&2, Bool>}) ->
  {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}:
  match y hy hrun:
    case Nt.Wd.lab{+k} +hy0 hr:
      +hjl = whole.lab.label(n, j, x1, x2, hx0)
      +hkl = whole.lab.label(n, k, y1, y2, hy0)
      %Equal.sym(U32, x2, Wo.High(5, 16), whole.hi.eq(n, Nt.Wd.lab{j}, x1, x2, Wo.High(5, 16), hx0, {==})) : {(U32.is_eq(x1, y1) && U32.is_eq(_, y2)) == b : Bool}
      %Equal.sym(U32, y2, Wo.High(5, 16), whole.hi.eq(n, Nt.Wd.lab{k}, y1, y2, Wo.High(5, 16), hy0, {==})) : {(U32.is_eq(x1, y1) && U32.is_eq(Wo.High(5, 16), _)) == b : Bool}
      Equal.trans(Bool, U32.is_eq(x1, y1) && True{}, Sd.Name.is_eq(j, k), b,
        Equal.trans(Bool, U32.is_eq(x1, y1) && True{}, U32.is_eq(x1, y1), Sd.Name.is_eq(j, k),
          K.and.t(U32.is_eq(x1, y1)), label.eq(n, j, k, x1, y1, hinj, hjl, hkl)),
        K.some.inj(Bool, Sd.Name.is_eq(j, k), b, hr))
    case Nt.Wd.ptr{_, _, _, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.ctor{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.odd{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.rfl{} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.opq{} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.nil{} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.nat{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.word{_, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.u32{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.fun{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.exp{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.arr{_, _, _, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.none{} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.hdr{_, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.fwd{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.adr{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.num{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.slot{_, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.raw{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.flat{_, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)

def sound.same(+n: Re.Nums, x: Nt.Wd, +y: Nt.Wd, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +b: Bool,
  hinj: LabelsInj(n), hx: Re.Is(n, x, x1, x2), hy: Re.Is(n, y, y1, y2),
  hrun: {Nt.Test.run(Nt.Test.same{}, x, y) == Some{b} : Maybe<&2, Bool>}) ->
  {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}:
  match x hx hrun:
    case Nt.Wd.lab{+j} hx0 hr:
      sound.same.lab(n, j, y, x1, x2, y1, y2, b, hinj, hx0, hy, hr)
    case Nt.Wd.ptr{_, _, _, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.ctor{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.odd{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.rfl{} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.opq{} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.nil{} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.nat{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.word{_, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.u32{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.fun{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.exp{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.arr{_, _, _, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.none{} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.hdr{_, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.fwd{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.adr{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.num{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.slot{_, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.raw{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.flat{_, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)

def sound.rfl(+n: Re.Nums, x: Nt.Wd, +y: Nt.Wd, +x1: U32, +x2: U32, +b: Bool,
  hx: Re.Is(n, x, x1, x2), hrun: {Nt.Test.run(Nt.Test.rfl{}, x, y) == Some{b} : Maybe<&2, Bool>}) ->
  {TestVal(Ma.Op.eq{}, x1, x2, 0, Wo.High(2, 16)) == b : Bool}:
  match x hx hrun:
    case Nt.Wd.rfl{} +hx0 hr:
      %Equal.sym(U32, x1, 0, whole.lo.eq(n, Nt.Wd.rfl{}, x1, x2, 0, hx0, {==})) : {(U32.is_eq(_, 0) && U32.is_eq(x2, Wo.High(2, 16))) == b : Bool}
      %Equal.sym(U32, x2, Wo.High(2, 16), whole.hi.eq(n, Nt.Wd.rfl{}, x1, x2, Wo.High(2, 16), hx0, {==})) : {(True{} && U32.is_eq(_, Wo.High(2, 16))) == b : Bool}
      K.some.inj(Bool, True{}, b, hr)
    case Nt.Wd.ptr{Nt.Cell.pair{+q}, +d, +a, +u} hx0 hr:
      Equal.trans(Bool, TestVal(Ma.Op.eq{}, x1, x2, 0, Wo.High(2, 16)), False{}, b,
        eq.hi.false(x1, x2, 0, Wo.High(2, 16), below18.hi.ne(n, Nt.Wd.ptr{Nt.Cell.pair{q}, d, a, u}, x1, x2, 2, 16, 3, {==}, {==}, {==}, {==}, {==}, hx0, below18.pair.f(q, 2, {==}, {==}, {==}))),
        K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.ptr{Nt.Cell.ctor{+j, +m}, +d, +a, +u} hx0 hr:
      Equal.trans(Bool, TestVal(Ma.Op.eq{}, x1, x2, 0, Wo.High(2, 16)), False{}, b,
        eq.hi.false(x1, x2, 0, Wo.High(2, 16), below18.hi.ne(n, Nt.Wd.ptr{Nt.Cell.ctor{j, m}, d, a, u}, x1, x2, 2, 16, 3, {==}, {==}, {==}, {==}, {==}, hx0, {==})), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +u} hx0 hr:
      Equal.trans(Bool, TestVal(Ma.Op.eq{}, x1, x2, 0, Wo.High(2, 16)), False{}, b,
        eq.hi.false(x1, x2, 0, Wo.High(2, 16), below18.hi.ne(n, Nt.Wd.ptr{Nt.Cell.con{}, d, a, u}, x1, x2, 2, 16, 3, {==}, {==}, {==}, {==}, {==}, hx0, {==})), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +u} hx0 hr:
      Equal.trans(Bool, TestVal(Ma.Op.eq{}, x1, x2, 0, Wo.High(2, 16)), False{}, b,
        eq.hi.false(x1, x2, 0, Wo.High(2, 16), below18.hi.ne(n, Nt.Wd.ptr{Nt.Cell.fun{}, d, a, u}, x1, x2, 2, 16, 3, {==}, {==}, {==}, {==}, {==}, hx0, {==})), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +u} hx0 hr:
      Equal.trans(Bool, TestVal(Ma.Op.eq{}, x1, x2, 0, Wo.High(2, 16)), False{}, b,
        eq.hi.false(x1, x2, 0, Wo.High(2, 16), below18.hi.ne(n, Nt.Wd.ptr{Nt.Cell.exp{}, d, a, u}, x1, x2, 2, 16, 3, {==}, {==}, {==}, {==}, {==}, hx0, {==})), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +u} hx0 hr:
      Equal.trans(Bool, TestVal(Ma.Op.eq{}, x1, x2, 0, Wo.High(2, 16)), False{}, b,
        eq.hi.false(x1, x2, 0, Wo.High(2, 16), below18.hi.ne(n, Nt.Wd.ptr{Nt.Cell.frame{}, d, a, u}, x1, x2, 2, 16, 3, {==}, {==}, {==}, {==}, {==}, hx0, {==})), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.ctor{+j} hx0 hr:
      Equal.trans(Bool, TestVal(Ma.Op.eq{}, x1, x2, 0, Wo.High(2, 16)), False{}, b,
        eq.hi.false(x1, x2, 0, Wo.High(2, 16), below18.hi.ne(n, Nt.Wd.ctor{j}, x1, x2, 2, 16, 3, {==}, {==}, {==}, {==}, {==}, hx0, {==})), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.odd{+j} hx0 hr:
      Equal.trans(Bool, TestVal(Ma.Op.eq{}, x1, x2, 0, Wo.High(2, 16)), False{}, b,
        eq.hi.false(x1, x2, 0, Wo.High(2, 16), below18.hi.ne(n, Nt.Wd.odd{j}, x1, x2, 2, 16, 3, {==}, {==}, {==}, {==}, {==}, hx0, {==})), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.lab{+j} hx0 hr:
      Equal.trans(Bool, TestVal(Ma.Op.eq{}, x1, x2, 0, Wo.High(2, 16)), False{}, b,
        eq.hi.false(x1, x2, 0, Wo.High(2, 16), below18.hi.ne(n, Nt.Wd.lab{j}, x1, x2, 2, 16, 3, {==}, {==}, {==}, {==}, {==}, hx0, {==})), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.opq{} hx0 hr:
      Equal.trans(Bool, TestVal(Ma.Op.eq{}, x1, x2, 0, Wo.High(2, 16)), False{}, b,
        eq.hi.false(x1, x2, 0, Wo.High(2, 16), below18.hi.ne(n, Nt.Wd.opq{}, x1, x2, 2, 16, 3, {==}, {==}, {==}, {==}, {==}, hx0, {==})), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.nil{} hx0 hr:
      Equal.trans(Bool, TestVal(Ma.Op.eq{}, x1, x2, 0, Wo.High(2, 16)), False{}, b,
        eq.hi.false(x1, x2, 0, Wo.High(2, 16), below18.hi.ne(n, Nt.Wd.nil{}, x1, x2, 2, 16, 3, {==}, {==}, {==}, {==}, {==}, hx0, {==})), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.nat{+j} hx0 hr:
      Equal.trans(Bool, TestVal(Ma.Op.eq{}, x1, x2, 0, Wo.High(2, 16)), False{}, b,
        eq.hi.false(x1, x2, 0, Wo.High(2, 16), below18.hi.ne(n, Nt.Wd.nat{j}, x1, x2, 2, 16, 3, {==}, {==}, {==}, {==}, {==}, hx0, {==})), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.word{+j, +w0} hx0 hr:
      Equal.trans(Bool, TestVal(Ma.Op.eq{}, x1, x2, 0, Wo.High(2, 16)), False{}, b,
        eq.hi.false(x1, x2, 0, Wo.High(2, 16), below18.hi.ne(n, Nt.Wd.word{j, w0}, x1, x2, 2, 16, 3, {==}, {==}, {==}, {==}, {==}, hx0, {==})), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.u32{+w0} hx0 hr:
      Equal.trans(Bool, TestVal(Ma.Op.eq{}, x1, x2, 0, Wo.High(2, 16)), False{}, b,
        eq.hi.false(x1, x2, 0, Wo.High(2, 16), below18.hi.ne(n, Nt.Wd.u32{w0}, x1, x2, 2, 16, 3, {==}, {==}, {==}, {==}, {==}, hx0, {==})), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.fun{+f} hx0 hr:
      Equal.trans(Bool, TestVal(Ma.Op.eq{}, x1, x2, 0, Wo.High(2, 16)), False{}, b,
        eq.hi.false(x1, x2, 0, Wo.High(2, 16), below18.hi.ne(n, Nt.Wd.fun{f}, x1, x2, 2, 16, 3, {==}, {==}, {==}, {==}, {==}, hx0, {==})), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.exp{+f} hx0 hr:
      Equal.trans(Bool, TestVal(Ma.Op.eq{}, x1, x2, 0, Wo.High(2, 16)), False{}, b,
        eq.hi.false(x1, x2, 0, Wo.High(2, 16), below18.hi.ne(n, Nt.Wd.exp{f}, x1, x2, 2, 16, 3, {==}, {==}, {==}, {==}, {==}, hx0, {==})), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.arr{+a, +s, +k0, +u} hx0 hr:
      Equal.trans(Bool, TestVal(Ma.Op.eq{}, x1, x2, 0, Wo.High(2, 16)), False{}, b,
        eq.hi.false(x1, x2, 0, Wo.High(2, 16), below18.hi.ne(n, Nt.Wd.arr{a, s, k0, u}, x1, x2, 2, 16, 3, {==}, {==}, {==}, {==}, {==}, hx0, {==})), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.none{} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, 0, Wo.High(2, 16)) == b : Bool}, b, hr)
    case Nt.Wd.hdr{_, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, 0, Wo.High(2, 16)) == b : Bool}, b, hr)
    case Nt.Wd.fwd{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, 0, Wo.High(2, 16)) == b : Bool}, b, hr)
    case Nt.Wd.adr{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, 0, Wo.High(2, 16)) == b : Bool}, b, hr)
    case Nt.Wd.num{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, 0, Wo.High(2, 16)) == b : Bool}, b, hr)
    case Nt.Wd.slot{_, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, 0, Wo.High(2, 16)) == b : Bool}, b, hr)
    case Nt.Wd.raw{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, 0, Wo.High(2, 16)) == b : Bool}, b, hr)
    case Nt.Wd.flat{_, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, 0, Wo.High(2, 16)) == b : Bool}, b, hr)

def sound.nil(+n: Re.Nums, x: Nt.Wd, +y: Nt.Wd, +x1: U32, +x2: U32, +b: Bool,
  hx: Re.Is(n, x, x1, x2), hrun: {Nt.Test.run(Nt.Test.nil{}, x, y) == Some{b} : Maybe<&2, Bool>}) ->
  {TestVal(Ma.Op.eq{}, x1, x2, 0, Wo.High(4, 0)) == b : Bool}:
  match x hx hrun:
    case Nt.Wd.nil{} +hx0 hr:
      %Equal.sym(U32, x1, 0, whole.lo.eq(n, Nt.Wd.nil{}, x1, x2, 0, hx0, {==})) : {(U32.is_eq(_, 0) && U32.is_eq(x2, Wo.High(4, 0))) == b : Bool}
      %Equal.sym(U32, x2, Wo.High(4, 0), whole.hi.eq(n, Nt.Wd.nil{}, x1, x2, Wo.High(4, 0), hx0, {==})) : {(True{} && U32.is_eq(_, Wo.High(4, 0))) == b : Bool}
      K.some.inj(Bool, True{}, b, hr)
    case Nt.Wd.ptr{Nt.Cell.pair{+q}, +d, +a, +u} hx0 hr:
      Equal.trans(Bool, TestVal(Ma.Op.eq{}, x1, x2, 0, Wo.High(4, 0)), False{}, b,
        eq.hi.false(x1, x2, 0, Wo.High(4, 0), below18.hi.ne(n, Nt.Wd.ptr{Nt.Cell.pair{q}, d, a, u}, x1, x2, 4, 0, 5, {==}, {==}, {==}, {==}, {==}, hx0, below18.pair.f(q, 4, {==}, {==}, {==}))),
        K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.ptr{Nt.Cell.ctor{+j, +m}, +d, +a, +u} hx0 hr:
      Equal.trans(Bool, TestVal(Ma.Op.eq{}, x1, x2, 0, Wo.High(4, 0)), False{}, b,
        eq.hi.false(x1, x2, 0, Wo.High(4, 0), below18.hi.ne(n, Nt.Wd.ptr{Nt.Cell.ctor{j, m}, d, a, u}, x1, x2, 4, 0, 5, {==}, {==}, {==}, {==}, {==}, hx0, {==})), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +u} hx0 hr:
      Equal.trans(Bool, TestVal(Ma.Op.eq{}, x1, x2, 0, Wo.High(4, 0)), False{}, b,
        eq.hi.false(x1, x2, 0, Wo.High(4, 0), below18.hi.ne(n, Nt.Wd.ptr{Nt.Cell.con{}, d, a, u}, x1, x2, 4, 0, 5, {==}, {==}, {==}, {==}, {==}, hx0, {==})), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +u} hx0 hr:
      Equal.trans(Bool, TestVal(Ma.Op.eq{}, x1, x2, 0, Wo.High(4, 0)), False{}, b,
        eq.hi.false(x1, x2, 0, Wo.High(4, 0), below18.hi.ne(n, Nt.Wd.ptr{Nt.Cell.fun{}, d, a, u}, x1, x2, 4, 0, 5, {==}, {==}, {==}, {==}, {==}, hx0, {==})), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +u} hx0 hr:
      Equal.trans(Bool, TestVal(Ma.Op.eq{}, x1, x2, 0, Wo.High(4, 0)), False{}, b,
        eq.hi.false(x1, x2, 0, Wo.High(4, 0), below18.hi.ne(n, Nt.Wd.ptr{Nt.Cell.exp{}, d, a, u}, x1, x2, 4, 0, 5, {==}, {==}, {==}, {==}, {==}, hx0, {==})), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +u} hx0 hr:
      Equal.trans(Bool, TestVal(Ma.Op.eq{}, x1, x2, 0, Wo.High(4, 0)), False{}, b,
        eq.hi.false(x1, x2, 0, Wo.High(4, 0), below18.hi.ne(n, Nt.Wd.ptr{Nt.Cell.frame{}, d, a, u}, x1, x2, 4, 0, 5, {==}, {==}, {==}, {==}, {==}, hx0, {==})), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.ctor{+j} hx0 hr:
      Equal.trans(Bool, TestVal(Ma.Op.eq{}, x1, x2, 0, Wo.High(4, 0)), False{}, b,
        eq.hi.false(x1, x2, 0, Wo.High(4, 0), below18.hi.ne(n, Nt.Wd.ctor{j}, x1, x2, 4, 0, 5, {==}, {==}, {==}, {==}, {==}, hx0, {==})), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.odd{+j} hx0 hr:
      Equal.trans(Bool, TestVal(Ma.Op.eq{}, x1, x2, 0, Wo.High(4, 0)), False{}, b,
        eq.hi.false(x1, x2, 0, Wo.High(4, 0), below18.hi.ne(n, Nt.Wd.odd{j}, x1, x2, 4, 0, 5, {==}, {==}, {==}, {==}, {==}, hx0, {==})), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.lab{+j} hx0 hr:
      Equal.trans(Bool, TestVal(Ma.Op.eq{}, x1, x2, 0, Wo.High(4, 0)), False{}, b,
        eq.hi.false(x1, x2, 0, Wo.High(4, 0), below18.hi.ne(n, Nt.Wd.lab{j}, x1, x2, 4, 0, 5, {==}, {==}, {==}, {==}, {==}, hx0, {==})), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.rfl{} hx0 hr:
      Equal.trans(Bool, TestVal(Ma.Op.eq{}, x1, x2, 0, Wo.High(4, 0)), False{}, b,
        eq.hi.false(x1, x2, 0, Wo.High(4, 0), below18.hi.ne(n, Nt.Wd.rfl{}, x1, x2, 4, 0, 5, {==}, {==}, {==}, {==}, {==}, hx0, {==})), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.opq{} hx0 hr:
      Equal.trans(Bool, TestVal(Ma.Op.eq{}, x1, x2, 0, Wo.High(4, 0)), False{}, b,
        eq.hi.false(x1, x2, 0, Wo.High(4, 0), below18.hi.ne(n, Nt.Wd.opq{}, x1, x2, 4, 0, 5, {==}, {==}, {==}, {==}, {==}, hx0, {==})), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.nat{+j} hx0 hr:
      Equal.trans(Bool, TestVal(Ma.Op.eq{}, x1, x2, 0, Wo.High(4, 0)), False{}, b,
        eq.hi.false(x1, x2, 0, Wo.High(4, 0), below18.hi.ne(n, Nt.Wd.nat{j}, x1, x2, 4, 0, 5, {==}, {==}, {==}, {==}, {==}, hx0, {==})), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.word{+j, +w0} hx0 hr:
      Equal.trans(Bool, TestVal(Ma.Op.eq{}, x1, x2, 0, Wo.High(4, 0)), False{}, b,
        eq.hi.false(x1, x2, 0, Wo.High(4, 0), below18.hi.ne(n, Nt.Wd.word{j, w0}, x1, x2, 4, 0, 5, {==}, {==}, {==}, {==}, {==}, hx0, {==})), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.u32{+w0} hx0 hr:
      Equal.trans(Bool, TestVal(Ma.Op.eq{}, x1, x2, 0, Wo.High(4, 0)), False{}, b,
        eq.hi.false(x1, x2, 0, Wo.High(4, 0), below18.hi.ne(n, Nt.Wd.u32{w0}, x1, x2, 4, 0, 5, {==}, {==}, {==}, {==}, {==}, hx0, {==})), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.fun{+f} hx0 hr:
      Equal.trans(Bool, TestVal(Ma.Op.eq{}, x1, x2, 0, Wo.High(4, 0)), False{}, b,
        eq.hi.false(x1, x2, 0, Wo.High(4, 0), below18.hi.ne(n, Nt.Wd.fun{f}, x1, x2, 4, 0, 5, {==}, {==}, {==}, {==}, {==}, hx0, {==})), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.exp{+f} hx0 hr:
      Equal.trans(Bool, TestVal(Ma.Op.eq{}, x1, x2, 0, Wo.High(4, 0)), False{}, b,
        eq.hi.false(x1, x2, 0, Wo.High(4, 0), below18.hi.ne(n, Nt.Wd.exp{f}, x1, x2, 4, 0, 5, {==}, {==}, {==}, {==}, {==}, hx0, {==})), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.arr{+a, +s, +k0, +u} hx0 hr:
      Equal.trans(Bool, TestVal(Ma.Op.eq{}, x1, x2, 0, Wo.High(4, 0)), False{}, b,
        eq.hi.false(x1, x2, 0, Wo.High(4, 0), below18.hi.ne(n, Nt.Wd.arr{a, s, k0, u}, x1, x2, 4, 0, 5, {==}, {==}, {==}, {==}, {==}, hx0, {==})), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.none{} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, 0, Wo.High(4, 0)) == b : Bool}, b, hr)
    case Nt.Wd.hdr{_, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, 0, Wo.High(4, 0)) == b : Bool}, b, hr)
    case Nt.Wd.fwd{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, 0, Wo.High(4, 0)) == b : Bool}, b, hr)
    case Nt.Wd.adr{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, 0, Wo.High(4, 0)) == b : Bool}, b, hr)
    case Nt.Wd.num{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, 0, Wo.High(4, 0)) == b : Bool}, b, hr)
    case Nt.Wd.slot{_, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, 0, Wo.High(4, 0)) == b : Bool}, b, hr)
    case Nt.Wd.raw{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, 0, Wo.High(4, 0)) == b : Bool}, b, hr)
    case Nt.Wd.flat{_, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, 0, Wo.High(4, 0)) == b : Bool}, b, hr)

def shape.ne.none(+x1: U32, +x2: U32, +k: U32, +f: U32, hs: HiShape(x2, k, f), h24: {U32.is_lt(k, 16777216) == True{} : Bool}) ->
  {TestVal(Ma.Op.eq{}, x1, x2, 4294967295, 4294967295) == False{} : Bool}:
  eq.hi.false(x1, x2, 4294967295, 4294967295,
    shape.eq.ne_kind(x2, k, f, 33554431, 127, hs, fits25.max(), {==}, Q.lt.ne(k, 33554431, Q.lt.trans(k, 16777216, 33554431, h24, {==}))))

def sound.none(+n: Re.Nums, x: Nt.Wd, +y: Nt.Wd, +x1: U32, +x2: U32, +b: Bool,
  hx: Re.Is(n, x, x1, x2), hrun: {Nt.Test.run(Nt.Test.none{}, x, y) == Some{b} : Maybe<&2, Bool>}) ->
  {TestVal(Ma.Op.eq{}, x1, x2, 4294967295, 4294967295) == b : Bool}:
  match x hx hrun:
    case Nt.Wd.none{} +hx0 hr:
      %Equal.sym(U32, x1, 4294967295, whole.lo.eq(n, Nt.Wd.none{}, x1, x2, 4294967295, hx0, {==})) : {(U32.is_eq(_, 4294967295) && U32.is_eq(x2, 4294967295)) == b : Bool}
      %Equal.sym(U32, x2, 4294967295, whole.hi.eq(n, Nt.Wd.none{}, x1, x2, 4294967295, hx0, {==})) : {(True{} && U32.is_eq(_, 4294967295)) == b : Bool}
      K.some.inj(Bool, True{}, b, hr)
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +j}, +d, +a, +u} +hx0 hr:
      +h24 = label.at.lt24(n, k, O.Right(x2, 7n), whole.ptr.ctor.label(n, k, j, d, a, u, x1, x2, hx0))
      Equal.trans(Bool, TestVal(Ma.Op.eq{}, x1, x2, 4294967295, 4294967295), False{}, b, shape.ne.none(x1, x2, O.Right(x2, 7n), Cd.Ptr.flags(d, u, j), whole.ptr.ctor.shape(n, k, j, d, a, u, x1, x2, hx0), h24), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.ptr{Nt.Cell.pair{+q}, +d, +a, +u} hx0 hr:
      Equal.trans(Bool, TestVal(Ma.Op.eq{}, x1, x2, 4294967295, 4294967295), False{}, b,
        shape.ne.none(x1, x2, Wo.Kind.pair(q), Cd.Ptr.flags(d, u, 2n), whole.ptr.pair.shape(n, q, d, a, u, x1, x2, hx0), kind.pair.lt24(q)),
        K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +u} hx0 hr:
      Equal.trans(Bool, TestVal(Ma.Op.eq{}, x1, x2, 4294967295, 4294967295), False{}, b,
        shape.ne.none(x1, x2, 9, Cd.Ptr.flags(d, u, 2n), whole.ptr.con.shape(n, d, a, u, x1, x2, hx0), {==}), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +u} hx0 hr:
      Equal.trans(Bool, TestVal(Ma.Op.eq{}, x1, x2, 4294967295, 4294967295), False{}, b,
        shape.ne.none(x1, x2, 10, Cd.Ptr.flags(d, u, 0n), whole.ptr.fun.shape(n, d, a, u, x1, x2, hx0), {==}), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +u} hx0 hr:
      Equal.trans(Bool, TestVal(Ma.Op.eq{}, x1, x2, 4294967295, 4294967295), False{}, b,
        shape.ne.none(x1, x2, 11, Cd.Ptr.flags(d, u, 0n), whole.ptr.exp.shape(n, d, a, u, x1, x2, hx0), {==}), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +u} hx0 hr:
      Equal.trans(Bool, TestVal(Ma.Op.eq{}, x1, x2, 4294967295, 4294967295), False{}, b,
        shape.ne.none(x1, x2, 12, Cd.Ptr.flags(d, u, 0n), whole.ptr.frame.shape(n, d, a, u, x1, x2, hx0), {==}), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.ctor{+k} +hx0 hr:
      +h24 = label.at.lt24(n, k, O.Right(x2, 7n), whole.ctor.label(n, k, x1, x2, hx0))
      Equal.trans(Bool, TestVal(Ma.Op.eq{}, x1, x2, 4294967295, 4294967295), False{}, b, shape.ne.none(x1, x2, O.Right(x2, 7n), 16, whole.ctor.shape(n, k, x1, x2, hx0), h24), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.odd{+k} +hx0 hr:
      +h24 = label.at.lt24(n, k, O.Right(x2, 7n), whole.odd.label(n, k, x1, x2, hx0))
      Equal.trans(Bool, TestVal(Ma.Op.eq{}, x1, x2, 4294967295, 4294967295), False{}, b, shape.ne.none(x1, x2, O.Right(x2, 7n), 0, whole.odd.shape(n, k, x1, x2, hx0), h24), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.lab{+k} hx0 hr:
      Equal.trans(Bool, TestVal(Ma.Op.eq{}, x1, x2, 4294967295, 4294967295), False{}, b, shape.ne.none(x1, x2, 5, 16, whole.lab.shape(n, k, x1, x2, hx0), {==}), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.rfl{} hx0 hr:
      Equal.trans(Bool, TestVal(Ma.Op.eq{}, x1, x2, 4294967295, 4294967295), False{}, b,
        shape.ne.none(x1, x2, 2, 16, whole.rfl.shape(n, x1, x2, hx0), {==}), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.opq{} hx0 hr:
      Equal.trans(Bool, TestVal(Ma.Op.eq{}, x1, x2, 4294967295, 4294967295), False{}, b,
        shape.ne.none(x1, x2, 3, 0, whole.opq.shape(n, x1, x2, hx0), {==}), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.nil{} hx0 hr:
      Equal.trans(Bool, TestVal(Ma.Op.eq{}, x1, x2, 4294967295, 4294967295), False{}, b,
        shape.ne.none(x1, x2, 4, 0, whole.nil.shape(n, x1, x2, hx0), {==}), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.nat{+j} hx0 hr:
      Equal.trans(Bool, TestVal(Ma.Op.eq{}, x1, x2, 4294967295, 4294967295), False{}, b, shape.ne.none(x1, x2, 16, 16, whole.nat.shape(n, j, x1, x2, hx0), {==}), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.word{+j, +w0} +hx0 hr:
      +hj = whole.word.le(n, j, w0, x1, x2, hx0)
      Equal.trans(Bool, TestVal(Ma.Op.eq{}, x1, x2, 4294967295, 4294967295), False{}, b, shape.ne.none(x1, x2, Wo.Kind.word(j), 16, whole.word.shape(n, j, w0, x1, x2, hx0), word.kind.lt24(j, hj)), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.u32{+w0} hx0 hr:
      Equal.trans(Bool, TestVal(Ma.Op.eq{}, x1, x2, 4294967295, 4294967295), False{}, b,
        shape.ne.none(x1, x2, 17, 16, whole.u32.shape(n, w0, x1, x2, hx0), {==}), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.fun{+f} hx0 hr:
      Equal.trans(Bool, TestVal(Ma.Op.eq{}, x1, x2, 4294967295, 4294967295), False{}, b,
        shape.ne.none(x1, x2, 10, 0, whole.fun.shape(n, f, x1, x2, hx0), {==}), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.exp{+f} hx0 hr:
      Equal.trans(Bool, TestVal(Ma.Op.eq{}, x1, x2, 4294967295, 4294967295), False{}, b,
        shape.ne.none(x1, x2, 11, 0, whole.exp.shape(n, f, x1, x2, hx0), {==}), K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.arr{+a, +s, +k0, +u} hx0 hr:
      Equal.trans(Bool, TestVal(Ma.Op.eq{}, x1, x2, 4294967295, 4294967295), False{}, b,
        eq.lo.false(x1, x2, 4294967295, 4294967295, (%Equal.sym(U32, x1, Cd.Low8(a), whole.lo.eq(n, Nt.Wd.arr{a, s, k0, u}, x1, x2, Cd.Low8(a), hx0, {==})) : {U32.is_eq(_, 4294967295) == False{} : Bool}; low8.ne.max(a))),
        K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.adr{+a} hx0 hr:
      Equal.trans(Bool, TestVal(Ma.Op.eq{}, x1, x2, 4294967295, 4294967295), False{}, b,
        eq.lo.false(x1, x2, 4294967295, 4294967295, (%Equal.sym(U32, x1, Cd.Low8(a), whole.lo.eq(n, Nt.Wd.adr{a}, x1, x2, Cd.Low8(a), hx0, {==})) : {U32.is_eq(_, 4294967295) == False{} : Bool}; low8.ne.max(a))),
        K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.num{+m} hx0 hr:
      Equal.trans(Bool, TestVal(Ma.Op.eq{}, x1, x2, 4294967295, 4294967295), False{}, b,
        eq.hi.false(x1, x2, 4294967295, 4294967295, (%Equal.sym(U32, x2, 0, whole.hi.eq(n, Nt.Wd.num{m}, x1, x2, 0, hx0, {==})) : {U32.is_eq(_, 4294967295) == False{} : Bool}; {==})),
        K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.slot{+a, +m} hx0 hr:
      Equal.trans(Bool, TestVal(Ma.Op.eq{}, x1, x2, 4294967295, 4294967295), False{}, b,
        eq.lo.false(x1, x2, 4294967295, 4294967295, (%Equal.sym(U32, x1, Cd.Low8(a), whole.lo.eq(n, Nt.Wd.slot{a, m}, x1, x2, Cd.Low8(a), hx0, {==})) : {U32.is_eq(_, 4294967295) == False{} : Bool}; low8.ne.max(a))),
        K.some.inj(Bool, False{}, b, hr))
    case Nt.Wd.hdr{_, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, 4294967295, 4294967295) == b : Bool}, b, hr)
    case Nt.Wd.fwd{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, 4294967295, 4294967295) == b : Bool}, b, hr)
    case Nt.Wd.raw{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, 4294967295, 4294967295) == b : Bool}, b, hr)
    case Nt.Wd.flat{_, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, 4294967295, 4294967295) == b : Bool}, b, hr)

def sound.small.of(+n: Re.Nums, x: Nt.Wd, +y: Nt.Wd, +x1: U32, +x2: U32, +b: Bool,
  hx: Re.Is(n, x, x1, x2), hrun: {Nt.Test.run(Nt.Test.small{}, x, y) == Some{b} : Maybe<&2, Bool>}) ->
  {(U32.is_eq(x2, Wo.High(16, 16)) && U32.is_lt(x1, 4294967295)) == b : Bool}:
  match x hx hrun:
    case Nt.Wd.nat{+m} +hx0 hr:
      +hfit = fit.ok(Nt.Nat.fits(m), Nt.Wd.nat{m}, whole.fit(n, Nt.Wd.nat{m}, x1, x2, hx0))
      +h32 = Equal.trans(Bool, N.fits(32n, m), Nt.Nat.fits(m), True{}, Equal.sym(Bool, Nt.Nat.fits(m), N.fits(32n, m), nat.fits.eq(m)), hfit)
      +eb = K.some.inj(Bool, Bool.not(Nt.Nat.is_top(m)), b, hr)
      %Equal.sym(U32, x1, U32.from_nat(m), whole.lo.eq(n, Nt.Wd.nat{m}, x1, x2, U32.from_nat(m), hx0, {==})) : {(U32.is_eq(x2, Wo.High(16, 16)) && U32.is_lt(_, 4294967295)) == b : Bool}
      %Equal.sym(U32, x2, Wo.High(16, 16), whole.hi.eq(n, Nt.Wd.nat{m}, x1, x2, Wo.High(16, 16), hx0, {==})) : {(U32.is_eq(_, Wo.High(16, 16)) && U32.is_lt(U32.from_nat(m), 4294967295)) == b : Bool}
      Equal.trans(Bool, U32.is_lt(U32.from_nat(m), 4294967295), Bool.not(Nt.Nat.is_top(m)), b,
        Equal.trans(Bool, U32.is_lt(U32.from_nat(m), 4294967295), N.fits(32n, 1n+m), Bool.not(Nt.Nat.is_top(m)),
          Q.below.top(m, h32),
          Equal.trans(Bool, N.fits(32n, 1n+m), Nt.Nat.fits(1n+m), Bool.not(Nt.Nat.fits(m) && Bool.not(Nt.Nat.fits(1n+m))),
            Equal.sym(Bool, Nt.Nat.fits(1n+m), N.fits(32n, 1n+m), nat.fits.eq(1n+m)),
            (%Equal.sym(Bool, Nt.Nat.fits(m), True{}, hfit) : {Nt.Nat.fits(1n+m) == Bool.not(_ && Bool.not(Nt.Nat.fits(1n+m))) : Bool};
             Equal.sym(Bool, Bool.not(Bool.not(Nt.Nat.fits(1n+m))), Nt.Nat.fits(1n+m), bool.not.not(Nt.Nat.fits(1n+m)))))), eb)
    case Nt.Wd.ptr{Nt.Cell.pair{+q}, +d, +a, +u} hx0 hr:
      %Equal.sym(Bool, U32.is_eq(x2, Wo.High(16, 16)), False{}, below18.hi.ne(n, Nt.Wd.ptr{Nt.Cell.pair{q}, d, a, u}, x1, x2, 16, 16, 17, {==}, {==}, {==}, {==}, {==}, hx0, below18.pair.f(q, 16, {==}, {==}, {==}))) :
        {(_ && U32.is_lt(x1, 4294967295)) == b : Bool}
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.ptr{Nt.Cell.ctor{+j, +m}, +d, +a, +u} hx0 hr:
      %Equal.sym(Bool, U32.is_eq(x2, Wo.High(16, 16)), False{}, below18.hi.ne(n, Nt.Wd.ptr{Nt.Cell.ctor{j, m}, d, a, u}, x1, x2, 16, 16, 17, {==}, {==}, {==}, {==}, {==}, hx0, {==})) :
        {(_ && U32.is_lt(x1, 4294967295)) == b : Bool}
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +u} hx0 hr:
      %Equal.sym(Bool, U32.is_eq(x2, Wo.High(16, 16)), False{}, below18.hi.ne(n, Nt.Wd.ptr{Nt.Cell.con{}, d, a, u}, x1, x2, 16, 16, 17, {==}, {==}, {==}, {==}, {==}, hx0, {==})) :
        {(_ && U32.is_lt(x1, 4294967295)) == b : Bool}
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +u} hx0 hr:
      %Equal.sym(Bool, U32.is_eq(x2, Wo.High(16, 16)), False{}, below18.hi.ne(n, Nt.Wd.ptr{Nt.Cell.fun{}, d, a, u}, x1, x2, 16, 16, 17, {==}, {==}, {==}, {==}, {==}, hx0, {==})) :
        {(_ && U32.is_lt(x1, 4294967295)) == b : Bool}
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +u} hx0 hr:
      %Equal.sym(Bool, U32.is_eq(x2, Wo.High(16, 16)), False{}, below18.hi.ne(n, Nt.Wd.ptr{Nt.Cell.exp{}, d, a, u}, x1, x2, 16, 16, 17, {==}, {==}, {==}, {==}, {==}, hx0, {==})) :
        {(_ && U32.is_lt(x1, 4294967295)) == b : Bool}
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +u} hx0 hr:
      %Equal.sym(Bool, U32.is_eq(x2, Wo.High(16, 16)), False{}, below18.hi.ne(n, Nt.Wd.ptr{Nt.Cell.frame{}, d, a, u}, x1, x2, 16, 16, 17, {==}, {==}, {==}, {==}, {==}, hx0, {==})) :
        {(_ && U32.is_lt(x1, 4294967295)) == b : Bool}
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.ctor{+j} hx0 hr:
      %Equal.sym(Bool, U32.is_eq(x2, Wo.High(16, 16)), False{}, below18.hi.ne(n, Nt.Wd.ctor{j}, x1, x2, 16, 16, 17, {==}, {==}, {==}, {==}, {==}, hx0, {==})) :
        {(_ && U32.is_lt(x1, 4294967295)) == b : Bool}
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.odd{+j} hx0 hr:
      %Equal.sym(Bool, U32.is_eq(x2, Wo.High(16, 16)), False{}, below18.hi.ne(n, Nt.Wd.odd{j}, x1, x2, 16, 16, 17, {==}, {==}, {==}, {==}, {==}, hx0, {==})) :
        {(_ && U32.is_lt(x1, 4294967295)) == b : Bool}
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.lab{+j} hx0 hr:
      %Equal.sym(Bool, U32.is_eq(x2, Wo.High(16, 16)), False{}, below18.hi.ne(n, Nt.Wd.lab{j}, x1, x2, 16, 16, 17, {==}, {==}, {==}, {==}, {==}, hx0, {==})) :
        {(_ && U32.is_lt(x1, 4294967295)) == b : Bool}
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.rfl{} hx0 hr:
      %Equal.sym(Bool, U32.is_eq(x2, Wo.High(16, 16)), False{}, below18.hi.ne(n, Nt.Wd.rfl{}, x1, x2, 16, 16, 17, {==}, {==}, {==}, {==}, {==}, hx0, {==})) :
        {(_ && U32.is_lt(x1, 4294967295)) == b : Bool}
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.opq{} hx0 hr:
      %Equal.sym(Bool, U32.is_eq(x2, Wo.High(16, 16)), False{}, below18.hi.ne(n, Nt.Wd.opq{}, x1, x2, 16, 16, 17, {==}, {==}, {==}, {==}, {==}, hx0, {==})) :
        {(_ && U32.is_lt(x1, 4294967295)) == b : Bool}
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.nil{} hx0 hr:
      %Equal.sym(Bool, U32.is_eq(x2, Wo.High(16, 16)), False{}, below18.hi.ne(n, Nt.Wd.nil{}, x1, x2, 16, 16, 17, {==}, {==}, {==}, {==}, {==}, hx0, {==})) :
        {(_ && U32.is_lt(x1, 4294967295)) == b : Bool}
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.word{+j, +w0} hx0 hr:
      %Equal.sym(Bool, U32.is_eq(x2, Wo.High(16, 16)), False{}, below18.hi.ne(n, Nt.Wd.word{j, w0}, x1, x2, 16, 16, 17, {==}, {==}, {==}, {==}, {==}, hx0, {==})) :
        {(_ && U32.is_lt(x1, 4294967295)) == b : Bool}
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.u32{+w0} hx0 hr:
      %Equal.sym(Bool, U32.is_eq(x2, Wo.High(16, 16)), False{}, below18.hi.ne(n, Nt.Wd.u32{w0}, x1, x2, 16, 16, 17, {==}, {==}, {==}, {==}, {==}, hx0, {==})) :
        {(_ && U32.is_lt(x1, 4294967295)) == b : Bool}
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.fun{+f} hx0 hr:
      %Equal.sym(Bool, U32.is_eq(x2, Wo.High(16, 16)), False{}, below18.hi.ne(n, Nt.Wd.fun{f}, x1, x2, 16, 16, 17, {==}, {==}, {==}, {==}, {==}, hx0, {==})) :
        {(_ && U32.is_lt(x1, 4294967295)) == b : Bool}
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.exp{+f} hx0 hr:
      %Equal.sym(Bool, U32.is_eq(x2, Wo.High(16, 16)), False{}, below18.hi.ne(n, Nt.Wd.exp{f}, x1, x2, 16, 16, 17, {==}, {==}, {==}, {==}, {==}, hx0, {==})) :
        {(_ && U32.is_lt(x1, 4294967295)) == b : Bool}
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.arr{+a, +s, +k0, +u} hx0 hr:
      %Equal.sym(Bool, U32.is_eq(x2, Wo.High(16, 16)), False{}, below18.hi.ne(n, Nt.Wd.arr{a, s, k0, u}, x1, x2, 16, 16, 17, {==}, {==}, {==}, {==}, {==}, hx0, {==})) :
        {(_ && U32.is_lt(x1, 4294967295)) == b : Bool}
      K.some.inj(Bool, False{}, b, hr)
    case Nt.Wd.none{} _ hr:
      K.none.some(Bool, {(U32.is_eq(x2, Wo.High(16, 16)) && U32.is_lt(x1, 4294967295)) == b : Bool}, b, hr)
    case Nt.Wd.hdr{_, _} _ hr:
      K.none.some(Bool, {(U32.is_eq(x2, Wo.High(16, 16)) && U32.is_lt(x1, 4294967295)) == b : Bool}, b, hr)
    case Nt.Wd.fwd{_} _ hr:
      K.none.some(Bool, {(U32.is_eq(x2, Wo.High(16, 16)) && U32.is_lt(x1, 4294967295)) == b : Bool}, b, hr)
    case Nt.Wd.adr{_} _ hr:
      K.none.some(Bool, {(U32.is_eq(x2, Wo.High(16, 16)) && U32.is_lt(x1, 4294967295)) == b : Bool}, b, hr)
    case Nt.Wd.num{_} _ hr:
      K.none.some(Bool, {(U32.is_eq(x2, Wo.High(16, 16)) && U32.is_lt(x1, 4294967295)) == b : Bool}, b, hr)
    case Nt.Wd.slot{_, _} _ hr:
      K.none.some(Bool, {(U32.is_eq(x2, Wo.High(16, 16)) && U32.is_lt(x1, 4294967295)) == b : Bool}, b, hr)
    case Nt.Wd.raw{_} _ hr:
      K.none.some(Bool, {(U32.is_eq(x2, Wo.High(16, 16)) && U32.is_lt(x1, 4294967295)) == b : Bool}, b, hr)
    case Nt.Wd.flat{_, _} _ hr:
      K.none.some(Bool, {(U32.is_eq(x2, Wo.High(16, 16)) && U32.is_lt(x1, 4294967295)) == b : Bool}, b, hr)

def sound.small(+n: Re.Nums, +x: Nt.Wd, +y: Nt.Wd, +x1: U32, +x2: U32, +b: Bool,
  hx: Re.Is(n, x, x1, x2), hrun: {Nt.Test.run(Nt.Test.small{}, x, y) == Some{b} : Maybe<&2, Bool>}) ->
  {TestVal(Ma.Op.near{}, x1, x2, 0, Wo.High(16, 16)) == b : Bool}:
  Equal.trans(Bool, TestVal(Ma.Op.near{}, x1, x2, 0, Wo.High(16, 16)), U32.is_eq(x2, Wo.High(16, 16)) && U32.is_lt(x1, 4294967295), b,
    near.zero(x1, x2, Wo.High(16, 16)), sound.small.of(n, x, y, x1, x2, b, hx, hrun))

# Soundness for Test.bits
# -----------------------

def shape.bits.eq(+hi: U32, +k: U32, +f: U32, +hs: HiShape(hi, k, f)) ->
  {U32.is_eq(U32.and(hi, 4294967167), Wo.Word.false()) == ((U32.is_eq(k, 64) || U32.is_eq(k, 65)) && U32.is_eq(f, 16)) : Bool}:
  (_, h1) = hs
  (+hk, +hf) = h1
  %Equal.sym(U32, U32.and(hi, Wo.High(33554430, 127)), Wo.High(U32.and(k, 33554430), U32.and(f, 127)), shape.and.mask(hi, k, f, 33554430, 127, hs, fits25.max_even(), {==})) :
    {U32.is_eq(_, Wo.High(64, 16)) == ((U32.is_eq(k, 64) || U32.is_eq(k, 65)) && U32.is_eq(f, 16)) : Bool}
  +wf = N.from(7n, U32.to_nat(f))
  +ef127 : {U32.and(f, 127) == f : U32} =
    (%Equal.sym(U32, f, U32{Pad7(wf)}, u32.pad7(f, hf)) : {U32.and(_, 127) == _ : U32};
     Equal.trans(U32, U32.and(U32{Pad7(wf)}, U32{Pad7(W.ones(7n))}), U32{Pad7(Word.and(7n, wf, W.ones(7n)))}, U32{Pad7(wf)},
       and.pad7(wf, W.ones(7n)), Equal.cong(Word(7n), U32, v => U32{Pad7(v)}, Word.and(7n, wf, W.ones(7n)), wf, W.and.ones(7n, wf))))
  +wk = N.from(25n, U32.to_nat(k))
  +hk_and : {N.fits(25n, U32.to_nat(U32.and(k, 33554430))) == True{} : Bool} =
    (%Equal.sym(U32, k, U32{Pad25(wk)}, u32.pad25(k, hk)) : {N.fits(25n, U32.to_nat(U32.and(_, 33554430))) == True{} : Bool};
     %Equal.sym(U32, U32.and(U32{Pad25(wk)}, U32{Pad25(WCon{False{}, W.ones(24n)})}), U32{Pad25(Word.and(25n, wk, WCon{False{}, W.ones(24n)}))},
       and.pad25(wk, WCon{False{}, W.ones(24n)})) : {N.fits(25n, U32.to_nat(_)) == True{} : Bool};
     pad25.fits(Word.and(25n, wk, WCon{False{}, W.ones(24n)})))
  %Equal.sym(U32, U32.and(f, 127), f, ef127) :
    {U32.is_eq(Wo.High(U32.and(k, 33554430), _), Wo.High(64, 16)) == ((U32.is_eq(k, 64) || U32.is_eq(k, 65)) && U32.is_eq(f, 16)) : Bool}
  Equal.trans(Bool, U32.is_eq(Wo.High(U32.and(k, 33554430), f), Wo.High(64, 16)),
    U32.is_eq(U32.and(k, 33554430), 64) && U32.is_eq(f, 16),
    (U32.is_eq(k, 64) || U32.is_eq(k, 65)) && U32.is_eq(f, 16),
    high.eq(U32.and(k, 33554430), f, 64, 16, hk_and, hf, {==}, {==}),
    Equal.cong(Bool, Bool, c => c && U32.is_eq(f, 16), U32.is_eq(U32.and(k, 33554430), 64), U32.is_eq(k, 64) || U32.is_eq(k, 65), kind.bool.mask(k, hk)))

def shape.bits.false.f(+hi: U32, +k: U32, +f: U32, hs: HiShape(hi, k, f), hf: {U32.is_eq(f, 16) == False{} : Bool}) ->
  {U32.is_eq(U32.and(hi, 4294967167), Wo.Word.false()) == False{} : Bool}:
  Equal.trans(Bool, U32.is_eq(U32.and(hi, 4294967167), Wo.Word.false()), (U32.is_eq(k, 64) || U32.is_eq(k, 65)) && U32.is_eq(f, 16), False{},
    shape.bits.eq(hi, k, f, hs),
    (%Equal.sym(Bool, U32.is_eq(f, 16), False{}, hf) : {((U32.is_eq(k, 64) || U32.is_eq(k, 65)) && _) == False{} : Bool};
     K.and.f(U32.is_eq(k, 64) || U32.is_eq(k, 65))))

def shape.bits.false.k(+hi: U32, +k: U32, +f: U32, hs: HiShape(hi, k, f),
  h64: {U32.is_eq(k, 64) == False{} : Bool}, h65: {U32.is_eq(k, 65) == False{} : Bool}) ->
  {U32.is_eq(U32.and(hi, 4294967167), Wo.Word.false()) == False{} : Bool}:
  Equal.trans(Bool, U32.is_eq(U32.and(hi, 4294967167), Wo.Word.false()), (U32.is_eq(k, 64) || U32.is_eq(k, 65)) && U32.is_eq(f, 16), False{},
    shape.bits.eq(hi, k, f, hs),
    (%Equal.sym(Bool, U32.is_eq(k, 64), False{}, h64) : {((_ || U32.is_eq(k, 65)) && U32.is_eq(f, 16)) == False{} : Bool};
     %Equal.sym(Bool, U32.is_eq(k, 65), False{}, h65) : {(_ && U32.is_eq(f, 16)) == False{} : Bool};
     {==}))

def ctor.unbit.ne(+ls: Nm.Trie<U32>, +k: Re.Bs(), +t: Re.Bs(), +xk: U32, +xt: U32,
  gk: {Nm.Trie.get(U32, k, ls) == Some{xk} : Maybe<&2, U32>},
  gt: {Nm.Trie.get(U32, t, ls) == Some{xt} : Maybe<&2, U32>},
  hne: {U32.is_eq(xk, xt) == False{} : Bool}) -> {Sd.Name.is_eq(k, t) == False{} : Bool}:
  Nmp.name.ne(k, t, ek => K.ft(Empty,
    Equal.trans(Bool, True{}, U32.is_eq(xt, xt), False{},
      Equal.sym(Bool, U32.is_eq(xt, xt), True{}, Q.eq.same(xt)),
      (%K.some.inj(U32, xk, xt, Equal.trans(Maybe<&2, U32>, Some{xk}, Nm.Trie.get(U32, t, ls), Some{xt},
          Equal.sym(Maybe<&2, U32>, Nm.Trie.get(U32, t, ls), Some{xk}, (%ek : {Nm.Trie.get(U32, _, ls) == Some{xk} : Maybe<&2, U32>}; gk)), gt)) :
        {U32.is_eq(_, xt) == False{} : Bool}; hne))))

def ctor.bits.step2(c2: Bool, +ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +k: Re.Bs(), +xk: U32,
  hinj: LabelsInj(Re.Nums{ps, ls}),
  +gk: {Nm.Trie.get(U32, k, ls) == Some{xk} : Maybe<&2, U32>},
  +gf: {Nm.Trie.get(U32, Nt.Name.bool(False{}), ls) == Some{64} : Maybe<&2, U32>},
  +gt: {Nm.Trie.get(U32, Nt.Name.bool(True{}), ls) == Some{65} : Maybe<&2, U32>},
  e1: {U32.is_eq(xk, 64) == False{} : Bool}, e2: {U32.is_eq(xk, 65) == c2 : Bool}) ->
  {c2 == Maybe.is_some(&2, Bool, Pg.Program.unbit(k)) : Bool}:
  match c2 e2:
    case True{} e20:
      +ex = Q.eq.of(xk, 65, e20)
      +ek = hinj(k)(Nt.Name.bool(True{}))(65)((%ex : {Nm.Trie.get(U32, k, ls) == Some{_} : Maybe<&2, U32>}; gk))(gt)
      %Equal.sym(Re.Bs(), k, Nt.Name.bool(True{}), ek) : {True{} == Maybe.is_some(&2, Bool, Pg.Program.unbit(_)) : Bool}
      {==}
    case False{} e20:
      +nf = ctor.unbit.ne(ls, k, Nt.Name.bool(False{}), xk, 64, gk, gf, e1)
      +nt = ctor.unbit.ne(ls, k, Nt.Name.bool(True{}), xk, 65, gk, gt, e20)
      %Equal.sym(Bool, Sd.Name.is_eq(k, Pg.Program.name.true()), False{}, nt) :
        {False{} == Maybe.is_some(&2, Bool, Pg.Program.unbit.if(_, Sd.Name.is_eq(k, Pg.Program.name.false()))) : Bool}
      %Equal.sym(Bool, Sd.Name.is_eq(k, Pg.Program.name.false()), False{}, nf) :
        {False{} == Maybe.is_some(&2, Bool, Pg.Program.unbit.if(False{}, _)) : Bool}
      {==}

def ctor.bits.step1(c1: Bool, +ps: Nm.Trie<U32>, +ls: Nm.Trie<U32>, +k: Re.Bs(), +xk: U32,
  hinj: LabelsInj(Re.Nums{ps, ls}),
  +gk: {Nm.Trie.get(U32, k, ls) == Some{xk} : Maybe<&2, U32>},
  +gf: {Nm.Trie.get(U32, Nt.Name.bool(False{}), ls) == Some{64} : Maybe<&2, U32>},
  +gt: {Nm.Trie.get(U32, Nt.Name.bool(True{}), ls) == Some{65} : Maybe<&2, U32>},
  e1: {U32.is_eq(xk, 64) == c1 : Bool}) ->
  {(c1 || U32.is_eq(xk, 65)) == Maybe.is_some(&2, Bool, Pg.Program.unbit(k)) : Bool}:
  match c1 e1:
    case True{} e10:
      +ex = Q.eq.of(xk, 64, e10)
      +ek = hinj(k)(Nt.Name.bool(False{}))(64)((%ex : {Nm.Trie.get(U32, k, ls) == Some{_} : Maybe<&2, U32>}; gk))(gf)
      %Equal.sym(Re.Bs(), k, Nt.Name.bool(False{}), ek) : {True{} == Maybe.is_some(&2, Bool, Pg.Program.unbit(_)) : Bool}
      {==}
    case False{} e10:
      ctor.bits.step2(U32.is_eq(xk, 65), ps, ls, k, xk, hinj, gk, gf, gt, e10, {==})

def ctor.bits.eq(n: Re.Nums, +k: Re.Bs(), +xk: U32, hinj: LabelsInj(n), hbool: BoolsOk(n), hk: Re.Label.at(n, k, xk)) ->
  {(U32.is_eq(xk, 64) || U32.is_eq(xk, 65)) == Maybe.is_some(&2, Bool, Pg.Program.unbit(k)) : Bool}:
  match n hinj hbool hk:
    case Re.Nums{+ps, +ls} hinj0 Tuple{+gf, +gt} Tuple{+gk, _}:
      ctor.bits.step1(U32.is_eq(xk, 64), ps, ls, k, xk, hinj0, gk, gf, gt, {==})

def bits.step1(+n: Re.Nums, x: Nt.Wd, +x1: U32, +x2: U32,
  hinj: LabelsInj(n), +hbool: BoolsOk(n), hx: Re.Whole(n, x, x1, x2), hsx: {Nt.Wd.sort(x) == Nt.Sort.value{} : Nt.Sort}) ->
  {TestVal(Ma.Op.high{}, x1, x2, 4294967167, Wo.Word.false()) == Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) : Bool}:
  match x hx hsx:
    case Nt.Wd.ctor{+k} +hx0 _:
      +xk = O.Right(x2, 7n)
      +hkl = whole.ctor.label(n, k, x1, x2, hx0)
      +hs = whole.ctor.shape(n, k, x1, x2, hx0)
      Equal.trans(Bool, U32.is_eq(U32.and(x2, 4294967167), Wo.Word.false()), (U32.is_eq(xk, 64) || U32.is_eq(xk, 65)) && True{}, Maybe.is_some(&2, Bool, Pg.Program.unbit(k)),
        shape.bits.eq(x2, xk, 16, hs),
        Equal.trans(Bool, (U32.is_eq(xk, 64) || U32.is_eq(xk, 65)) && True{}, U32.is_eq(xk, 64) || U32.is_eq(xk, 65), Maybe.is_some(&2, Bool, Pg.Program.unbit(k)),
          K.and.t(U32.is_eq(xk, 64) || U32.is_eq(xk, 65)), ctor.bits.eq(n, k, xk, hinj, hbool, hkl)))
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +j}, +d, +a, +u} +hx0 _:
      +h16 = whole.ptr.ctor.lt16(n, k, j, d, a, u, x1, x2, hx0)
      shape.bits.false.f(x2, O.Right(x2, 7n), Cd.Ptr.flags(d, u, j), whole.ptr.ctor.shape(n, k, j, d, a, u, x1, x2, hx0), ptr.flags.ne16(d, u, j, h16))
    case Nt.Wd.ptr{Nt.Cell.pair{+q}, +d, +a, +u} hx0 _:
      shape.bits.false.f(x2, Wo.Kind.pair(q), Cd.Ptr.flags(d, u, 2n), whole.ptr.pair.shape(n, q, d, a, u, x1, x2, hx0), ptr.flags.ne16(d, u, 2n, {==}))
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +u} hx0 _:
      shape.bits.false.f(x2, 9, Cd.Ptr.flags(d, u, 2n), whole.ptr.con.shape(n, d, a, u, x1, x2, hx0), ptr.flags.ne16(d, u, 2n, {==}))
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +u} hx0 _:
      shape.bits.false.f(x2, 10, Cd.Ptr.flags(d, u, 0n), whole.ptr.fun.shape(n, d, a, u, x1, x2, hx0), ptr.flags.ne16(d, u, 0n, {==}))
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +u} hx0 _:
      shape.bits.false.f(x2, 11, Cd.Ptr.flags(d, u, 0n), whole.ptr.exp.shape(n, d, a, u, x1, x2, hx0), ptr.flags.ne16(d, u, 0n, {==}))
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +u} hx0 _:
      shape.bits.false.f(x2, 12, Cd.Ptr.flags(d, u, 0n), whole.ptr.frame.shape(n, d, a, u, x1, x2, hx0), ptr.flags.ne16(d, u, 0n, {==}))
    case Nt.Wd.odd{+k} hx0 _:
      shape.bits.false.f(x2, O.Right(x2, 7n), 0, whole.odd.shape(n, k, x1, x2, hx0), {==})
    case Nt.Wd.lab{+k} hx0 _:
      shape.bits.false.k(x2, 5, 16, whole.lab.shape(n, k, x1, x2, hx0), {==}, {==})
    case Nt.Wd.rfl{} hx0 _:
      shape.bits.false.k(x2, 2, 16, whole.rfl.shape(n, x1, x2, hx0), {==}, {==})
    case Nt.Wd.opq{} hx0 _:
      shape.bits.false.f(x2, 3, 0, whole.opq.shape(n, x1, x2, hx0), {==})
    case Nt.Wd.nil{} hx0 _:
      shape.bits.false.f(x2, 4, 0, whole.nil.shape(n, x1, x2, hx0), {==})
    case Nt.Wd.nat{+j} hx0 _:
      shape.bits.false.k(x2, 16, 16, whole.nat.shape(n, j, x1, x2, hx0), {==}, {==})
    case Nt.Wd.word{+j, +w0} +hx0 _:
      +hj = whole.word.le(n, j, w0, x1, x2, hx0)
      +h64 = Q.lt.ne(Wo.Kind.word(j), 64, word.kind.lt64(j, hj))
      +h65 = Q.lt.ne(Wo.Kind.word(j), 65, Q.lt.trans(Wo.Kind.word(j), 64, 65, word.kind.lt64(j, hj), {==}))
      shape.bits.false.k(x2, Wo.Kind.word(j), 16, whole.word.shape(n, j, w0, x1, x2, hx0), h64, h65)
    case Nt.Wd.u32{+w0} hx0 _:
      shape.bits.false.k(x2, 17, 16, whole.u32.shape(n, w0, x1, x2, hx0), {==}, {==})
    case Nt.Wd.fun{+f} hx0 _:
      shape.bits.false.f(x2, 10, 0, whole.fun.shape(n, f, x1, x2, hx0), {==})
    case Nt.Wd.exp{+f} hx0 _:
      shape.bits.false.f(x2, 11, 0, whole.exp.shape(n, f, x1, x2, hx0), {==})
    case Nt.Wd.arr{+a, +s, +k0, +u} +hx0 _:
      +hc = whole.arr.lt24(n, a, s, k0, u, x1, x2, hx0)
      +ak = U32.or(16777216, U32.from_nat(Nt.Flat.code(s, k0)))
      +hge = arr.kind.ge24(U32.from_nat(Nt.Flat.code(s, k0)), hc)
      shape.bits.false.k(x2, ak, Bool.pick(U32, u, 80, 16), whole.arr.shape(n, a, s, k0, u, x1, x2, hx0),
        Q.eq.sym(64, ak, False{}, Q.lt.ne(64, ak, Q.lt.le.trans(64, 16777216, ak, {==}, hge))),
        Q.eq.sym(65, ak, False{}, Q.lt.ne(65, ak, Q.lt.le.trans(65, 16777216, ak, {==}, hge))))
    case Nt.Wd.none{} _ hs0:
      K.ff({TestVal(Ma.Op.high{}, x1, x2, 4294967167, Wo.Word.false()) == False{} : Bool}, Equal.cong(Nt.Sort, Bool, s => Nt.Sort.is_value(s), Nt.Sort.none{}, Nt.Sort.value{}, hs0))
    case Nt.Wd.hdr{_, _} _ hs0:
      K.ff({TestVal(Ma.Op.high{}, x1, x2, 4294967167, Wo.Word.false()) == False{} : Bool}, Equal.cong(Nt.Sort, Bool, s => Nt.Sort.is_value(s), Nt.Sort.head{}, Nt.Sort.value{}, hs0))
    case Nt.Wd.fwd{_} _ hs0:
      K.ff({TestVal(Ma.Op.high{}, x1, x2, 4294967167, Wo.Word.false()) == False{} : Bool}, Equal.cong(Nt.Sort, Bool, s => Nt.Sort.is_value(s), Nt.Sort.head{}, Nt.Sort.value{}, hs0))
    case Nt.Wd.adr{_} _ hs0:
      K.ff({TestVal(Ma.Op.high{}, x1, x2, 4294967167, Wo.Word.false()) == False{} : Bool}, Equal.cong(Nt.Sort, Bool, s => Nt.Sort.is_value(s), Nt.Sort.other{}, Nt.Sort.value{}, hs0))
    case Nt.Wd.num{_} _ hs0:
      K.ff({TestVal(Ma.Op.high{}, x1, x2, 4294967167, Wo.Word.false()) == False{} : Bool}, Equal.cong(Nt.Sort, Bool, s => Nt.Sort.is_value(s), Nt.Sort.other{}, Nt.Sort.value{}, hs0))
    case Nt.Wd.slot{_, _} _ hs0:
      K.ff({TestVal(Ma.Op.high{}, x1, x2, 4294967167, Wo.Word.false()) == False{} : Bool}, Equal.cong(Nt.Sort, Bool, s => Nt.Sort.is_value(s), Nt.Sort.other{}, Nt.Sort.value{}, hs0))
    case Nt.Wd.raw{_} _ hs0:
      K.ff({TestVal(Ma.Op.high{}, x1, x2, 4294967167, Wo.Word.false()) == False{} : Bool}, Equal.cong(Nt.Sort, Bool, s => Nt.Sort.is_value(s), Nt.Sort.raw{}, Nt.Sort.value{}, hs0))
    case Nt.Wd.flat{_, _} _ hs0:
      K.ff({TestVal(Ma.Op.high{}, x1, x2, 4294967167, Wo.Word.false()) == False{} : Bool}, Equal.cong(Nt.Sort, Bool, s => Nt.Sort.is_value(s), Nt.Sort.raw{}, Nt.Sort.value{}, hs0))

def BitsY(y: Nt.Wd) -> Bool:
  match y:
    case Nt.Wd.word{m, _}:
      Nat.is_lt(m, 32n)
    case _:
      False{}

def bits.step2.word(+m: Nat, +hm: {Nat.is_le(m, 32n) == True{} : Bool}) ->
  {U32.is_lt(U32.sub(Wo.Kind.word(m), 18), 32) == Nat.is_lt(m, 32n) : Bool}:
  %Equal.sym(U32, U32.sub(Wo.Kind.word(m), 18), U32.from_nat(m), word.kind.sub18(m)) : {U32.is_lt(_, 32) == Nat.is_lt(m, 32n) : Bool}
  num.lt(m, 32n, N.fits.le(32n, m, 32n, hm, {==}), {==})

def bits.step2(+n: Re.Nums, y: Nt.Wd, +y1: U32, +y2: U32, hy: Re.Whole(n, y, y1, y2), hsy: {Nt.Wd.sort(y) == Nt.Sort.value{} : Nt.Sort}) ->
  {TestVal(Ma.Op.kind{}, y1, y2, 18, 32) == BitsY(y) : Bool}:
  match y hy hsy:
    case Nt.Wd.word{+m, +w0} +hy0 _:
      +hm = whole.word.le(n, m, w0, y1, y2, hy0)
      %Equal.sym(U32, O.Right(y2, 7n), Wo.Kind.word(m), whole.word.kind(n, m, w0, y1, y2, hy0)) : {U32.is_lt(U32.sub(_, 18), 32) == Nat.is_lt(m, 32n) : Bool}
      bits.step2.word(m, hm)
    case Nt.Wd.ptr{Nt.Cell.ctor{+k, +m}, +d, +a, +u} hy0 _:
      +h63 = label.at.gt63(n, k, O.Right(y2, 7n), whole.ptr.ctor.label(n, k, m, d, a, u, y1, y2, hy0))
      kind.ge51.range(O.Right(y2, 7n), 18, 32, 50, {==}, {==}, {==}, label.ge64(O.Right(y2, 7n), h63))
    case Nt.Wd.ptr{Nt.Cell.pair{+q}, +d, +a, +u} hy0 _:
      %Equal.sym(U32, O.Right(y2, 7n), Wo.Kind.pair(q), shape.kind(y2, Wo.Kind.pair(q), Cd.Ptr.flags(d, u, 2n), whole.ptr.pair.shape(n, q, d, a, u, y1, y2, hy0))) : {U32.is_lt(U32.sub(_, 18), 32) == False{} : Bool}
      range.lo(Wo.Kind.pair(q), 18, 32, {==}, {==}, Q.lt.trans(Wo.Kind.pair(q), 16, 18, kind.pair.lt16(q), {==}))
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +u} hy0 _:
      %Equal.sym(U32, O.Right(y2, 7n), 9, shape.kind(y2, 9, Cd.Ptr.flags(d, u, 2n), whole.ptr.con.shape(n, d, a, u, y1, y2, hy0))) : {U32.is_lt(U32.sub(_, 18), 32) == False{} : Bool}
      {==}
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +u} hy0 _:
      %Equal.sym(U32, O.Right(y2, 7n), 10, shape.kind(y2, 10, Cd.Ptr.flags(d, u, 0n), whole.ptr.fun.shape(n, d, a, u, y1, y2, hy0))) : {U32.is_lt(U32.sub(_, 18), 32) == False{} : Bool}
      {==}
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +u} hy0 _:
      %Equal.sym(U32, O.Right(y2, 7n), 11, shape.kind(y2, 11, Cd.Ptr.flags(d, u, 0n), whole.ptr.exp.shape(n, d, a, u, y1, y2, hy0))) : {U32.is_lt(U32.sub(_, 18), 32) == False{} : Bool}
      {==}
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +u} hy0 _:
      %Equal.sym(U32, O.Right(y2, 7n), 12, shape.kind(y2, 12, Cd.Ptr.flags(d, u, 0n), whole.ptr.frame.shape(n, d, a, u, y1, y2, hy0))) : {U32.is_lt(U32.sub(_, 18), 32) == False{} : Bool}
      {==}
    case Nt.Wd.ctor{+k} hy0 _:
      +h63 = label.at.gt63(n, k, O.Right(y2, 7n), whole.ctor.label(n, k, y1, y2, hy0))
      kind.ge51.range(O.Right(y2, 7n), 18, 32, 50, {==}, {==}, {==}, label.ge64(O.Right(y2, 7n), h63))
    case Nt.Wd.odd{+k} hy0 _:
      +h63 = label.at.gt63(n, k, O.Right(y2, 7n), whole.odd.label(n, k, y1, y2, hy0))
      kind.ge51.range(O.Right(y2, 7n), 18, 32, 50, {==}, {==}, {==}, label.ge64(O.Right(y2, 7n), h63))
    case Nt.Wd.lab{+k} hy0 _:
      %Equal.sym(U32, O.Right(y2, 7n), 5, shape.kind(y2, 5, 16, whole.lab.shape(n, k, y1, y2, hy0))) : {U32.is_lt(U32.sub(_, 18), 32) == False{} : Bool}
      {==}
    case Nt.Wd.rfl{} hy0 _:
      %Equal.sym(U32, O.Right(y2, 7n), 2, shape.kind(y2, 2, 16, whole.rfl.shape(n, y1, y2, hy0))) : {U32.is_lt(U32.sub(_, 18), 32) == False{} : Bool}
      {==}
    case Nt.Wd.opq{} hy0 _:
      %Equal.sym(U32, O.Right(y2, 7n), 3, shape.kind(y2, 3, 0, whole.opq.shape(n, y1, y2, hy0))) : {U32.is_lt(U32.sub(_, 18), 32) == False{} : Bool}
      {==}
    case Nt.Wd.nil{} hy0 _:
      %Equal.sym(U32, O.Right(y2, 7n), 4, shape.kind(y2, 4, 0, whole.nil.shape(n, y1, y2, hy0))) : {U32.is_lt(U32.sub(_, 18), 32) == False{} : Bool}
      {==}
    case Nt.Wd.nat{+j} hy0 _:
      %Equal.sym(U32, O.Right(y2, 7n), 16, shape.kind(y2, 16, 16, whole.nat.shape(n, j, y1, y2, hy0))) : {U32.is_lt(U32.sub(_, 18), 32) == False{} : Bool}
      {==}
    case Nt.Wd.u32{+w0} hy0 _:
      %Equal.sym(U32, O.Right(y2, 7n), 17, shape.kind(y2, 17, 16, whole.u32.shape(n, w0, y1, y2, hy0))) : {U32.is_lt(U32.sub(_, 18), 32) == False{} : Bool}
      {==}
    case Nt.Wd.fun{+f} hy0 _:
      %Equal.sym(U32, O.Right(y2, 7n), 10, shape.kind(y2, 10, 0, whole.fun.shape(n, f, y1, y2, hy0))) : {U32.is_lt(U32.sub(_, 18), 32) == False{} : Bool}
      {==}
    case Nt.Wd.exp{+f} hy0 _:
      %Equal.sym(U32, O.Right(y2, 7n), 11, shape.kind(y2, 11, 0, whole.exp.shape(n, f, y1, y2, hy0))) : {U32.is_lt(U32.sub(_, 18), 32) == False{} : Bool}
      {==}
    case Nt.Wd.arr{+a, +s, +k0, +u} +hy0 _:
      +hc = whole.arr.lt24(n, a, s, k0, u, y1, y2, hy0)
      +ak = U32.or(16777216, U32.from_nat(Nt.Flat.code(s, k0)))
      %Equal.sym(U32, O.Right(y2, 7n), ak, whole.arr.kind(n, a, s, k0, u, y1, y2, hy0)) : {U32.is_lt(U32.sub(_, 18), 32) == False{} : Bool}
      kind.ge51.range(ak, 18, 32, 50, {==}, {==}, {==}, u32.le.trans(64, 16777216, ak, {==}, arr.kind.ge24(U32.from_nat(Nt.Flat.code(s, k0)), hc)))
    case Nt.Wd.none{} _ hs0:
      K.ff({TestVal(Ma.Op.kind{}, y1, y2, 18, 32) == False{} : Bool}, Equal.cong(Nt.Sort, Bool, s => Nt.Sort.is_value(s), Nt.Sort.none{}, Nt.Sort.value{}, hs0))
    case Nt.Wd.hdr{_, _} _ hs0:
      K.ff({TestVal(Ma.Op.kind{}, y1, y2, 18, 32) == False{} : Bool}, Equal.cong(Nt.Sort, Bool, s => Nt.Sort.is_value(s), Nt.Sort.head{}, Nt.Sort.value{}, hs0))
    case Nt.Wd.fwd{_} _ hs0:
      K.ff({TestVal(Ma.Op.kind{}, y1, y2, 18, 32) == False{} : Bool}, Equal.cong(Nt.Sort, Bool, s => Nt.Sort.is_value(s), Nt.Sort.head{}, Nt.Sort.value{}, hs0))
    case Nt.Wd.adr{_} _ hs0:
      K.ff({TestVal(Ma.Op.kind{}, y1, y2, 18, 32) == False{} : Bool}, Equal.cong(Nt.Sort, Bool, s => Nt.Sort.is_value(s), Nt.Sort.other{}, Nt.Sort.value{}, hs0))
    case Nt.Wd.num{_} _ hs0:
      K.ff({TestVal(Ma.Op.kind{}, y1, y2, 18, 32) == False{} : Bool}, Equal.cong(Nt.Sort, Bool, s => Nt.Sort.is_value(s), Nt.Sort.other{}, Nt.Sort.value{}, hs0))
    case Nt.Wd.slot{_, _} _ hs0:
      K.ff({TestVal(Ma.Op.kind{}, y1, y2, 18, 32) == False{} : Bool}, Equal.cong(Nt.Sort, Bool, s => Nt.Sort.is_value(s), Nt.Sort.other{}, Nt.Sort.value{}, hs0))
    case Nt.Wd.raw{_} _ hs0:
      K.ff({TestVal(Ma.Op.kind{}, y1, y2, 18, 32) == False{} : Bool}, Equal.cong(Nt.Sort, Bool, s => Nt.Sort.is_value(s), Nt.Sort.raw{}, Nt.Sort.value{}, hs0))
    case Nt.Wd.flat{_, _} _ hs0:
      K.ff({TestVal(Ma.Op.kind{}, y1, y2, 18, 32) == False{} : Bool}, Equal.cong(Nt.Sort, Bool, s => Nt.Sort.is_value(s), Nt.Sort.raw{}, Nt.Sort.value{}, hs0))

def bits.sort.x(s: Nt.Sort, +r: Maybe<&2, Bool>, +b: Bool,
  h: {Nt.Test.run.if(Nt.Test.is_ok(Nt.Test.bits{}, s), r) == Some{b} : Maybe<&2, Bool>}) ->
  {s == Nt.Sort.value{} : Nt.Sort}:
  match s h:
    case Nt.Sort.value{} _:
      {==}
    case Nt.Sort.none{} h0:
      K.none.some(Bool, {Nt.Sort.none{} == Nt.Sort.value{} : Nt.Sort}, b, h0)
    case Nt.Sort.head{} h0:
      K.none.some(Bool, {Nt.Sort.head{} == Nt.Sort.value{} : Nt.Sort}, b, h0)
    case Nt.Sort.other{} h0:
      K.none.some(Bool, {Nt.Sort.other{} == Nt.Sort.value{} : Nt.Sort}, b, h0)
    case Nt.Sort.raw{} h0:
      K.none.some(Bool, {Nt.Sort.raw{} == Nt.Sort.value{} : Nt.Sort}, b, h0)

def bits.sort.y.of(s: Nt.Sort, +b: Bool, h: {Nt.Sort.bits(s) == Some{b} : Maybe<&2, Bool>}) ->
  K.P2({s == Nt.Sort.value{} : Nt.Sort}, {False{} == b : Bool}):
  match s h:
    case Nt.Sort.value{} h0:
      ({==}, K.some.inj(Bool, False{}, b, h0))
    case Nt.Sort.none{} h0:
      K.none.some(Bool, K.P2({Nt.Sort.none{} == Nt.Sort.value{} : Nt.Sort}, {False{} == b : Bool}), b, h0)
    case Nt.Sort.head{} h0:
      K.none.some(Bool, K.P2({Nt.Sort.head{} == Nt.Sort.value{} : Nt.Sort}, {False{} == b : Bool}), b, h0)
    case Nt.Sort.other{} h0:
      K.none.some(Bool, K.P2({Nt.Sort.other{} == Nt.Sort.value{} : Nt.Sort}, {False{} == b : Bool}), b, h0)
    case Nt.Sort.raw{} h0:
      K.none.some(Bool, K.P2({Nt.Sort.raw{} == Nt.Sort.value{} : Nt.Sort}, {False{} == b : Bool}), b, h0)

def bits.run.y(+x: Nt.Wd, y: Nt.Wd, +b: Bool, h: {Nt.Test.calc(Nt.Test.bits{}, x, y) == Some{b} : Maybe<&2, Bool>}) ->
  K.P2({Nt.Wd.sort(y) == Nt.Sort.value{} : Nt.Sort}, {(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) && BitsY(y)) == b : Bool}):
  match y h:
    case Nt.Wd.word{+m, _} h0:
      ({==}, K.some.inj(Bool, Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) && Nat.is_lt(m, 32n), b, h0))
    case Nt.Wd.ptr{_, _, _, _} h0:
      +eb = K.some.inj(Bool, False{}, b, h0)
      ({==}, Equal.trans(Bool, Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) && False{}, False{}, b, K.and.f(Maybe.is_some(&2, Bool, Nt.Wd.bit(x))), eb))
    case Nt.Wd.ctor{_} h0:
      +eb = K.some.inj(Bool, False{}, b, h0)
      ({==}, Equal.trans(Bool, Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) && False{}, False{}, b, K.and.f(Maybe.is_some(&2, Bool, Nt.Wd.bit(x))), eb))
    case Nt.Wd.odd{_} h0:
      +eb = K.some.inj(Bool, False{}, b, h0)
      ({==}, Equal.trans(Bool, Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) && False{}, False{}, b, K.and.f(Maybe.is_some(&2, Bool, Nt.Wd.bit(x))), eb))
    case Nt.Wd.lab{_} h0:
      +eb = K.some.inj(Bool, False{}, b, h0)
      ({==}, Equal.trans(Bool, Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) && False{}, False{}, b, K.and.f(Maybe.is_some(&2, Bool, Nt.Wd.bit(x))), eb))
    case Nt.Wd.rfl{} h0:
      +eb = K.some.inj(Bool, False{}, b, h0)
      ({==}, Equal.trans(Bool, Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) && False{}, False{}, b, K.and.f(Maybe.is_some(&2, Bool, Nt.Wd.bit(x))), eb))
    case Nt.Wd.opq{} h0:
      +eb = K.some.inj(Bool, False{}, b, h0)
      ({==}, Equal.trans(Bool, Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) && False{}, False{}, b, K.and.f(Maybe.is_some(&2, Bool, Nt.Wd.bit(x))), eb))
    case Nt.Wd.nil{} h0:
      +eb = K.some.inj(Bool, False{}, b, h0)
      ({==}, Equal.trans(Bool, Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) && False{}, False{}, b, K.and.f(Maybe.is_some(&2, Bool, Nt.Wd.bit(x))), eb))
    case Nt.Wd.nat{_} h0:
      +eb = K.some.inj(Bool, False{}, b, h0)
      ({==}, Equal.trans(Bool, Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) && False{}, False{}, b, K.and.f(Maybe.is_some(&2, Bool, Nt.Wd.bit(x))), eb))
    case Nt.Wd.u32{_} h0:
      +eb = K.some.inj(Bool, False{}, b, h0)
      ({==}, Equal.trans(Bool, Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) && False{}, False{}, b, K.and.f(Maybe.is_some(&2, Bool, Nt.Wd.bit(x))), eb))
    case Nt.Wd.fun{_} h0:
      +eb = K.some.inj(Bool, False{}, b, h0)
      ({==}, Equal.trans(Bool, Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) && False{}, False{}, b, K.and.f(Maybe.is_some(&2, Bool, Nt.Wd.bit(x))), eb))
    case Nt.Wd.exp{_} h0:
      +eb = K.some.inj(Bool, False{}, b, h0)
      ({==}, Equal.trans(Bool, Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) && False{}, False{}, b, K.and.f(Maybe.is_some(&2, Bool, Nt.Wd.bit(x))), eb))
    case Nt.Wd.arr{_, _, _, _} h0:
      +eb = K.some.inj(Bool, False{}, b, h0)
      ({==}, Equal.trans(Bool, Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) && False{}, False{}, b, K.and.f(Maybe.is_some(&2, Bool, Nt.Wd.bit(x))), eb))
    case Nt.Wd.none{} h0:
      +p = bits.sort.y.of(Nt.Sort.none{}, b, h0)
      (K.p2.fst({Nt.Sort.none{} == Nt.Sort.value{} : Nt.Sort}, {False{} == b : Bool}, p),
       Equal.trans(Bool, Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) && False{}, False{}, b, K.and.f(Maybe.is_some(&2, Bool, Nt.Wd.bit(x))), K.p2.snd({Nt.Sort.none{} == Nt.Sort.value{} : Nt.Sort}, {False{} == b : Bool}, p)))
    case Nt.Wd.hdr{_, _} h0:
      +p = bits.sort.y.of(Nt.Sort.head{}, b, h0)
      (K.p2.fst({Nt.Sort.head{} == Nt.Sort.value{} : Nt.Sort}, {False{} == b : Bool}, p),
       Equal.trans(Bool, Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) && False{}, False{}, b, K.and.f(Maybe.is_some(&2, Bool, Nt.Wd.bit(x))), K.p2.snd({Nt.Sort.head{} == Nt.Sort.value{} : Nt.Sort}, {False{} == b : Bool}, p)))
    case Nt.Wd.fwd{_} h0:
      +p = bits.sort.y.of(Nt.Sort.head{}, b, h0)
      (K.p2.fst({Nt.Sort.head{} == Nt.Sort.value{} : Nt.Sort}, {False{} == b : Bool}, p),
       Equal.trans(Bool, Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) && False{}, False{}, b, K.and.f(Maybe.is_some(&2, Bool, Nt.Wd.bit(x))), K.p2.snd({Nt.Sort.head{} == Nt.Sort.value{} : Nt.Sort}, {False{} == b : Bool}, p)))
    case Nt.Wd.adr{_} h0:
      +p = bits.sort.y.of(Nt.Sort.other{}, b, h0)
      (K.p2.fst({Nt.Sort.other{} == Nt.Sort.value{} : Nt.Sort}, {False{} == b : Bool}, p),
       Equal.trans(Bool, Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) && False{}, False{}, b, K.and.f(Maybe.is_some(&2, Bool, Nt.Wd.bit(x))), K.p2.snd({Nt.Sort.other{} == Nt.Sort.value{} : Nt.Sort}, {False{} == b : Bool}, p)))
    case Nt.Wd.num{_} h0:
      +p = bits.sort.y.of(Nt.Sort.other{}, b, h0)
      (K.p2.fst({Nt.Sort.other{} == Nt.Sort.value{} : Nt.Sort}, {False{} == b : Bool}, p),
       Equal.trans(Bool, Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) && False{}, False{}, b, K.and.f(Maybe.is_some(&2, Bool, Nt.Wd.bit(x))), K.p2.snd({Nt.Sort.other{} == Nt.Sort.value{} : Nt.Sort}, {False{} == b : Bool}, p)))
    case Nt.Wd.slot{_, _} h0:
      +p = bits.sort.y.of(Nt.Sort.other{}, b, h0)
      (K.p2.fst({Nt.Sort.other{} == Nt.Sort.value{} : Nt.Sort}, {False{} == b : Bool}, p),
       Equal.trans(Bool, Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) && False{}, False{}, b, K.and.f(Maybe.is_some(&2, Bool, Nt.Wd.bit(x))), K.p2.snd({Nt.Sort.other{} == Nt.Sort.value{} : Nt.Sort}, {False{} == b : Bool}, p)))
    case Nt.Wd.raw{_} h0:
      +p = bits.sort.y.of(Nt.Sort.raw{}, b, h0)
      (K.p2.fst({Nt.Sort.raw{} == Nt.Sort.value{} : Nt.Sort}, {False{} == b : Bool}, p),
       Equal.trans(Bool, Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) && False{}, False{}, b, K.and.f(Maybe.is_some(&2, Bool, Nt.Wd.bit(x))), K.p2.snd({Nt.Sort.raw{} == Nt.Sort.value{} : Nt.Sort}, {False{} == b : Bool}, p)))
    case Nt.Wd.flat{_, _} h0:
      +p = bits.sort.y.of(Nt.Sort.raw{}, b, h0)
      (K.p2.fst({Nt.Sort.raw{} == Nt.Sort.value{} : Nt.Sort}, {False{} == b : Bool}, p),
       Equal.trans(Bool, Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) && False{}, False{}, b, K.and.f(Maybe.is_some(&2, Bool, Nt.Wd.bit(x))), K.p2.snd({Nt.Sort.raw{} == Nt.Sort.value{} : Nt.Sort}, {False{} == b : Bool}, p)))

def value.to.whole(+n: Re.Nums, w: Nt.Wd, +lo: U32, +hi: U32,
  hw: Re.Is(n, w, lo, hi), hs: {Nt.Wd.sort(w) == Nt.Sort.value{} : Nt.Sort}) -> Re.Whole(n, w, lo, hi):
  match w hw hs:
    case Nt.Wd.raw{bs} _ hs0:
      K.ff(Re.Whole(n, Nt.Wd.raw{bs}, lo, hi), Equal.cong(Nt.Sort, Bool, s => Nt.Sort.is_value(s), Nt.Sort.raw{}, Nt.Sort.value{}, hs0))
    case Nt.Wd.flat{ws, p} _ hs0:
      K.ff(Re.Whole(n, Nt.Wd.flat{ws, p}, lo, hi), Equal.cong(Nt.Sort, Bool, s => Nt.Sort.is_value(s), Nt.Sort.raw{}, Nt.Sort.value{}, hs0))
    case Nt.Wd.ptr{_, _, _, _} hw0 _:
      hw0
    case Nt.Wd.ctor{_} hw0 _:
      hw0
    case Nt.Wd.odd{_} hw0 _:
      hw0
    case Nt.Wd.lab{_} hw0 _:
      hw0
    case Nt.Wd.rfl{} hw0 _:
      hw0
    case Nt.Wd.opq{} hw0 _:
      hw0
    case Nt.Wd.nil{} hw0 _:
      hw0
    case Nt.Wd.nat{_} hw0 _:
      hw0
    case Nt.Wd.word{_, _} hw0 _:
      hw0
    case Nt.Wd.u32{_} hw0 _:
      hw0
    case Nt.Wd.fun{_} hw0 _:
      hw0
    case Nt.Wd.exp{_} hw0 _:
      hw0
    case Nt.Wd.arr{_, _, _, _} hw0 _:
      hw0
    case Nt.Wd.none{} hw0 _:
      hw0
    case Nt.Wd.hdr{_, _} hw0 _:
      hw0
    case Nt.Wd.fwd{_} hw0 _:
      hw0
    case Nt.Wd.adr{_} hw0 _:
      hw0
    case Nt.Wd.num{_} hw0 _:
      hw0
    case Nt.Wd.slot{_, _} hw0 _:
      hw0

def sound.bits(+n: Re.Nums, +x: Nt.Wd, +y: Nt.Wd, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +b: Bool,
  hinj: LabelsInj(n), +hbool: BoolsOk(n),
  hx: Re.Is(n, x, x1, x2), hy: Re.Is(n, y, y1, y2),
  +hrun: {Nt.Test.run(Nt.Test.bits{}, x, y) == Some{b} : Maybe<&2, Bool>}) ->
  {(TestVal(Ma.Op.high{}, x1, x2, 4294967167, Wo.Word.false()) && TestVal(Ma.Op.kind{}, y1, y2, 18, 32)) == b : Bool}:
  +hsx = bits.sort.x(Nt.Wd.sort(x), Nt.Test.calc(Nt.Test.bits{}, x, y), b, hrun)
  +hcalc : {Nt.Test.calc(Nt.Test.bits{}, x, y) == Some{b} : Maybe<&2, Bool>} =
    (%hsx : {Nt.Test.run.if(Nt.Test.is_ok(Nt.Test.bits{}, _), Nt.Test.calc(Nt.Test.bits{}, x, y)) == Some{b} : Maybe<&2, Bool>}; hrun)
  +py = bits.run.y(x, y, b, hcalc)
  +hsy = K.p2.fst({Nt.Wd.sort(y) == Nt.Sort.value{} : Nt.Sort}, {(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) && BitsY(y)) == b : Bool}, py)
  +eb = K.p2.snd({Nt.Wd.sort(y) == Nt.Sort.value{} : Nt.Sort}, {(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) && BitsY(y)) == b : Bool}, py)
  +e1 = bits.step1(n, x, x1, x2, hinj, hbool, value.to.whole(n, x, x1, x2, hx, hsx), hsx)
  +e2 = bits.step2(n, y, y1, y2, value.to.whole(n, y, y1, y2, hy, hsy), hsy)
  %Equal.sym(Bool, TestVal(Ma.Op.high{}, x1, x2, 4294967167, Wo.Word.false()), Maybe.is_some(&2, Bool, Nt.Wd.bit(x)), e1) :
    {(_ && TestVal(Ma.Op.kind{}, y1, y2, 18, 32)) == b : Bool}
  %Equal.sym(Bool, TestVal(Ma.Op.kind{}, y1, y2, 18, 32), BitsY(y), e2) :
    {(Maybe.is_some(&2, Bool, Nt.Wd.bit(x)) && _) == b : Bool}
  eb

# Soundness for Test.rel (eq, lt, bit)
# ------------------------------------

def bool.to_u32.eq1(c: Bool) -> {U32.is_eq(Bool.to_u32(c), 1) == c : Bool}:
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

def u32.lt.refl(a: U32) -> {U32.is_lt(a, a) == False{} : Bool}:
  match a:
    case U32{+w}:
      %Equal.sym(Cmp, Word.cmp(32n, w, w), EQ{}, W.cmp.same(32n, w)) : {Cmp.is_lt(_) == False{} : Bool}
      {==}

def word.resize.cmp(+m1: Nat, +m2: Nat, +w1: Word(m1), +w2: Word(m2),
  hm1: {Nat.is_le(m1, 32n) == True{} : Bool}, hm2: {Nat.is_le(m2, 32n) == True{} : Bool}) ->
  {Word.cmp(32n, Sd.Word.resize(m1, 32n, w1), Sd.Word.resize(m2, 32n, w2)) == Nat.cmp(N.to(m1, w1), N.to(m2, w2)) : Cmp}:
  Equal.trans(Cmp,
    Word.cmp(32n, Sd.Word.resize(m1, 32n, w1), Sd.Word.resize(m2, 32n, w2)),
    Nat.cmp(N.to(32n, Sd.Word.resize(m1, 32n, w1)), N.to(32n, Sd.Word.resize(m2, 32n, w2))),
    Nat.cmp(N.to(m1, w1), N.to(m2, w2)),
    Q.cmp.to(32n, Sd.Word.resize(m1, 32n, w1), Sd.Word.resize(m2, 32n, w2)),
    (%Equal.sym(Nat, N.to(32n, Sd.Word.resize(m1, 32n, w1)), N.to(m1, w1), Q.resize(m1, 32n, w1, hm1)) :
       {Nat.cmp(_, N.to(32n, Sd.Word.resize(m2, 32n, w2))) == Nat.cmp(N.to(m1, w1), N.to(m2, w2)) : Cmp};
     Equal.cong(Nat, Cmp, v => Nat.cmp(N.to(m1, w1), v), N.to(32n, Sd.Word.resize(m2, 32n, w2)), N.to(m2, w2), Q.resize(m2, 32n, w2, hm2))))

def rel.word.same(same: Bool, +r: Nt.Rel, +a: Nat, +c: Nat, +b: Bool,
  h: {Nt.Rel.word(same, r, a, c) == Some{b} : Maybe<&2, Bool>}) ->
  K.P2({same == True{} : Bool}, {Nt.Rel.nat(r, a, c) == Some{b} : Maybe<&2, Bool>}):
  match same h:
    case True{} h0:
      ({==}, h0)
    case False{} h0:
      K.none.some(Bool, K.P2({False{} == True{} : Bool}, {Nt.Rel.nat(r, a, c) == Some{b} : Maybe<&2, Bool>}), b, h0)

def sound.rel.bit(+n: Re.Nums, x: Nt.Wd, +y: Nt.Wd, +x1: U32, +x2: U32, +b: Bool,
  hx: Re.Is(n, x, x1, x2), hrun: {Nt.Test.run(Nt.Test.rel{Nt.Rel.bit{}}, x, y) == Some{b} : Maybe<&2, Bool>}) ->
  {TestVal(Ma.Op.low{}, x1, x2, 1, 1) == b : Bool}:
  match x hx hrun:
    case Nt.Wd.word{1n++p, WCon{+c, +t}} hx0 hr:
      +eb = K.some.inj(Bool, c, b, hr)
      +w = Sd.Word.resize(p, 31n, t)
      %Equal.sym(U32, x1, U32{WCon{c, w}}, whole.lo.eq(n, Nt.Wd.word{1n+p, WCon{c, t}}, x1, x2, U32{WCon{c, w}}, hx0, {==})) : {U32.is_eq(U32.and(_, 1), 1) == b : Bool}
      %Equal.sym(U32, U32.and(U32{WCon{c, w}}, 1), Bool.to_u32(c), U321.and.one(U32{WCon{c, w}})) : {U32.is_eq(_, 1) == b : Bool}
      Equal.trans(Bool, U32.is_eq(Bool.to_u32(c), 1), c, b, bool.to_u32.eq1(c), eb)
    case Nt.Wd.word{0n, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.low{}, x1, x2, 1, 1) == b : Bool}, b, hr)
    case Nt.Wd.nat{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.low{}, x1, x2, 1, 1) == b : Bool}, b, hr)
    case Nt.Wd.u32{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.low{}, x1, x2, 1, 1) == b : Bool}, b, hr)
    case Nt.Wd.ptr{_, _, _, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.low{}, x1, x2, 1, 1) == b : Bool}, b, hr)
    case Nt.Wd.ctor{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.low{}, x1, x2, 1, 1) == b : Bool}, b, hr)
    case Nt.Wd.odd{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.low{}, x1, x2, 1, 1) == b : Bool}, b, hr)
    case Nt.Wd.lab{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.low{}, x1, x2, 1, 1) == b : Bool}, b, hr)
    case Nt.Wd.rfl{} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.low{}, x1, x2, 1, 1) == b : Bool}, b, hr)
    case Nt.Wd.opq{} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.low{}, x1, x2, 1, 1) == b : Bool}, b, hr)
    case Nt.Wd.nil{} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.low{}, x1, x2, 1, 1) == b : Bool}, b, hr)
    case Nt.Wd.fun{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.low{}, x1, x2, 1, 1) == b : Bool}, b, hr)
    case Nt.Wd.exp{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.low{}, x1, x2, 1, 1) == b : Bool}, b, hr)
    case Nt.Wd.arr{_, _, _, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.low{}, x1, x2, 1, 1) == b : Bool}, b, hr)
    case Nt.Wd.none{} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.low{}, x1, x2, 1, 1) == b : Bool}, b, hr)
    case Nt.Wd.hdr{_, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.low{}, x1, x2, 1, 1) == b : Bool}, b, hr)
    case Nt.Wd.fwd{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.low{}, x1, x2, 1, 1) == b : Bool}, b, hr)
    case Nt.Wd.adr{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.low{}, x1, x2, 1, 1) == b : Bool}, b, hr)
    case Nt.Wd.num{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.low{}, x1, x2, 1, 1) == b : Bool}, b, hr)
    case Nt.Wd.slot{_, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.low{}, x1, x2, 1, 1) == b : Bool}, b, hr)
    case Nt.Wd.raw{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.low{}, x1, x2, 1, 1) == b : Bool}, b, hr)
    case Nt.Wd.flat{_, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.low{}, x1, x2, 1, 1) == b : Bool}, b, hr)

def rel.eq.nat(+n: Re.Nums, +a: Nat, y: Nt.Wd, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +b: Bool,
  +hx0: Re.Whole(n, Nt.Wd.nat{a}, x1, x2), hy: Re.Is(n, y, y1, y2),
  hrun: {Nt.Test.run(Nt.Test.rel{Nt.Rel.eq{}}, Nt.Wd.nat{a}, y) == Some{b} : Maybe<&2, Bool>}) ->
  {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}:
  match y hy hrun:
    case Nt.Wd.nat{+c} +hy0 hr:
      +eb = K.some.inj(Bool, Nat.is_eq(a, c), b, hr)
      +fa = Equal.trans(Bool, N.fits(32n, a), Nt.Nat.fits(a), True{}, Equal.sym(Bool, Nt.Nat.fits(a), N.fits(32n, a), nat.fits.eq(a)), fit.ok(Nt.Nat.fits(a), Nt.Wd.nat{a}, whole.fit(n, Nt.Wd.nat{a}, x1, x2, hx0)))
      +fc = Equal.trans(Bool, N.fits(32n, c), Nt.Nat.fits(c), True{}, Equal.sym(Bool, Nt.Nat.fits(c), N.fits(32n, c), nat.fits.eq(c)), fit.ok(Nt.Nat.fits(c), Nt.Wd.nat{c}, whole.fit(n, Nt.Wd.nat{c}, y1, y2, hy0)))
      %Equal.sym(U32, x1, U32.from_nat(a), whole.lo.eq(n, Nt.Wd.nat{a}, x1, x2, U32.from_nat(a), hx0, {==})) : {(U32.is_eq(_, y1) && U32.is_eq(x2, y2)) == b : Bool}
      %Equal.sym(U32, x2, Wo.High(16, 16), whole.hi.eq(n, Nt.Wd.nat{a}, x1, x2, Wo.High(16, 16), hx0, {==})) : {(U32.is_eq(U32.from_nat(a), y1) && U32.is_eq(_, y2)) == b : Bool}
      %Equal.sym(U32, y1, U32.from_nat(c), whole.lo.eq(n, Nt.Wd.nat{c}, y1, y2, U32.from_nat(c), hy0, {==})) : {(U32.is_eq(U32.from_nat(a), _) && U32.is_eq(Wo.High(16, 16), y2)) == b : Bool}
      %Equal.sym(U32, y2, Wo.High(16, 16), whole.hi.eq(n, Nt.Wd.nat{c}, y1, y2, Wo.High(16, 16), hy0, {==})) : {(U32.is_eq(U32.from_nat(a), U32.from_nat(c)) && U32.is_eq(Wo.High(16, 16), _)) == b : Bool}
      Equal.trans(Bool, U32.is_eq(U32.from_nat(a), U32.from_nat(c)) && True{}, Nat.is_eq(a, c), b,
        Equal.trans(Bool, U32.is_eq(U32.from_nat(a), U32.from_nat(c)) && True{}, U32.is_eq(U32.from_nat(a), U32.from_nat(c)), Nat.is_eq(a, c),
          K.and.t(U32.is_eq(U32.from_nat(a), U32.from_nat(c))), num.eq(a, c, fa, fc)), eb)
    case Nt.Wd.ptr{_, _, _, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.ctor{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.odd{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.lab{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.rfl{} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.opq{} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.nil{} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.word{_, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.u32{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.fun{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.exp{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.arr{_, _, _, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.none{} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.hdr{_, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.fwd{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.adr{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.num{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.slot{_, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.raw{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.flat{_, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)

def rel.eq.u32(+n: Re.Nums, +w1: Word(32n), y: Nt.Wd, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +b: Bool,
  +hx0: Re.Whole(n, Nt.Wd.u32{w1}, x1, x2), hy: Re.Is(n, y, y1, y2),
  hrun: {Nt.Test.run(Nt.Test.rel{Nt.Rel.eq{}}, Nt.Wd.u32{w1}, y) == Some{b} : Maybe<&2, Bool>}) ->
  {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}:
  match y hy hrun:
    case Nt.Wd.u32{+w2} +hy0 hr:
      +eb = K.some.inj(Bool, U32.is_eq(U32{w1}, U32{w2}), b, hr)
      %Equal.sym(U32, x1, U32{w1}, whole.lo.eq(n, Nt.Wd.u32{w1}, x1, x2, U32{w1}, hx0, {==})) : {(U32.is_eq(_, y1) && U32.is_eq(x2, y2)) == b : Bool}
      %Equal.sym(U32, x2, Wo.High(17, 16), whole.hi.eq(n, Nt.Wd.u32{w1}, x1, x2, Wo.High(17, 16), hx0, {==})) : {(U32.is_eq(U32{w1}, y1) && U32.is_eq(_, y2)) == b : Bool}
      %Equal.sym(U32, y1, U32{w2}, whole.lo.eq(n, Nt.Wd.u32{w2}, y1, y2, U32{w2}, hy0, {==})) : {(U32.is_eq(U32{w1}, _) && U32.is_eq(Wo.High(17, 16), y2)) == b : Bool}
      %Equal.sym(U32, y2, Wo.High(17, 16), whole.hi.eq(n, Nt.Wd.u32{w2}, y1, y2, Wo.High(17, 16), hy0, {==})) : {(U32.is_eq(U32{w1}, U32{w2}) && U32.is_eq(Wo.High(17, 16), _)) == b : Bool}
      Equal.trans(Bool, U32.is_eq(U32{w1}, U32{w2}) && True{}, U32.is_eq(U32{w1}, U32{w2}), b, K.and.t(U32.is_eq(U32{w1}, U32{w2})), eb)
    case Nt.Wd.ptr{_, _, _, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.ctor{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.odd{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.lab{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.rfl{} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.opq{} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.nil{} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.nat{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.word{_, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.fun{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.exp{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.arr{_, _, _, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.none{} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.hdr{_, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.fwd{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.adr{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.num{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.slot{_, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.raw{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.flat{_, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)

def rel.eq.word(+n: Re.Nums, +m1: Nat, +w1: Word(m1), y: Nt.Wd, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +b: Bool,
  +hx0: Re.Whole(n, Nt.Wd.word{m1, w1}, x1, x2), hy: Re.Is(n, y, y1, y2),
  hrun: {Nt.Test.run(Nt.Test.rel{Nt.Rel.eq{}}, Nt.Wd.word{m1, w1}, y) == Some{b} : Maybe<&2, Bool>}) ->
  {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}:
  match y hy hrun:
    case Nt.Wd.word{+m2, +w2} +hy0 hr:
      +pr = rel.word.same(Nat.is_eq(m1, m2), Nt.Rel.eq{}, N.to(m1, w1), N.to(m2, w2), b, hr)
      +es = K.p2.fst({Nat.is_eq(m1, m2) == True{} : Bool}, {Nt.Rel.nat(Nt.Rel.eq{}, N.to(m1, w1), N.to(m2, w2)) == Some{b} : Maybe<&2, Bool>}, pr)
      +hn = K.p2.snd({Nat.is_eq(m1, m2) == True{} : Bool}, {Nt.Rel.nat(Nt.Rel.eq{}, N.to(m1, w1), N.to(m2, w2)) == Some{b} : Maybe<&2, Bool>}, pr)
      +em = K.eq.nat(m1, m2, es)
      +eb = K.some.inj(Bool, Nat.is_eq(N.to(m1, w1), N.to(m2, w2)), b, hn)
      +hm1 = whole.word.le(n, m1, w1, x1, x2, hx0)
      +hm2 = whole.word.le(n, m2, w2, y1, y2, hy0)
      +ehi : {U32.is_eq(x2, y2) == True{} : Bool} =
        (%Equal.sym(U32, x2, Wo.High(Wo.Kind.word(m1), 16), whole.hi.eq(n, Nt.Wd.word{m1, w1}, x1, x2, Wo.High(Wo.Kind.word(m1), 16), hx0, {==})) : {U32.is_eq(_, y2) == True{} : Bool};
         %Equal.sym(U32, y2, Wo.High(Wo.Kind.word(m2), 16), whole.hi.eq(n, Nt.Wd.word{m2, w2}, y1, y2, Wo.High(Wo.Kind.word(m2), 16), hy0, {==})) : {U32.is_eq(Wo.High(Wo.Kind.word(m1), 16), _) == True{} : Bool};
         %em : {U32.is_eq(Wo.High(Wo.Kind.word(m1), 16), Wo.High(Wo.Kind.word(_), 16)) == True{} : Bool};
         Q.eq.same(Wo.High(Wo.Kind.word(m1), 16)))
      +elo : {U32.is_eq(x1, y1) == Nat.is_eq(N.to(m1, w1), N.to(m2, w2)) : Bool} =
        (%Equal.sym(U32, x1, U32{Sd.Word.resize(m1, 32n, w1)}, whole.lo.eq(n, Nt.Wd.word{m1, w1}, x1, x2, U32{Sd.Word.resize(m1, 32n, w1)}, hx0, {==})) : {U32.is_eq(_, y1) == Nat.is_eq(N.to(m1, w1), N.to(m2, w2)) : Bool};
         %Equal.sym(U32, y1, U32{Sd.Word.resize(m2, 32n, w2)}, whole.lo.eq(n, Nt.Wd.word{m2, w2}, y1, y2, U32{Sd.Word.resize(m2, 32n, w2)}, hy0, {==})) : {U32.is_eq(U32{Sd.Word.resize(m1, 32n, w1)}, _) == Nat.is_eq(N.to(m1, w1), N.to(m2, w2)) : Bool};
         Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), Word.cmp(32n, Sd.Word.resize(m1, 32n, w1), Sd.Word.resize(m2, 32n, w2)), Nat.cmp(N.to(m1, w1), N.to(m2, w2)),
           word.resize.cmp(m1, m2, w1, w2, hm1, hm2)))
      %Equal.sym(Bool, U32.is_eq(x2, y2), True{}, ehi) : {(U32.is_eq(x1, y1) && _) == b : Bool}
      Equal.trans(Bool, U32.is_eq(x1, y1) && True{}, Nat.is_eq(N.to(m1, w1), N.to(m2, w2)), b,
        Equal.trans(Bool, U32.is_eq(x1, y1) && True{}, U32.is_eq(x1, y1), Nat.is_eq(N.to(m1, w1), N.to(m2, w2)), K.and.t(U32.is_eq(x1, y1)), elo), eb)
    case Nt.Wd.ptr{_, _, _, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.ctor{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.odd{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.lab{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.rfl{} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.opq{} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.nil{} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.nat{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.u32{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.fun{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.exp{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.arr{_, _, _, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.none{} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.hdr{_, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.fwd{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.adr{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.num{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.slot{_, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.raw{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.flat{_, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)

def sound.rel.eq(+n: Re.Nums, x: Nt.Wd, +y: Nt.Wd, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +b: Bool,
  hx: Re.Is(n, x, x1, x2), hy: Re.Is(n, y, y1, y2), hrun: {Nt.Test.run(Nt.Test.rel{Nt.Rel.eq{}}, x, y) == Some{b} : Maybe<&2, Bool>}) ->
  {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}:
  match x hx hrun:
    case Nt.Wd.nat{+a} hx0 hr:
      rel.eq.nat(n, a, y, x1, x2, y1, y2, b, hx0, hy, hr)
    case Nt.Wd.u32{+w1} hx0 hr:
      rel.eq.u32(n, w1, y, x1, x2, y1, y2, b, hx0, hy, hr)
    case Nt.Wd.word{+m1, +w1} hx0 hr:
      rel.eq.word(n, m1, w1, y, x1, x2, y1, y2, b, hx0, hy, hr)
    case Nt.Wd.ptr{_, _, _, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.ctor{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.odd{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.lab{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.rfl{} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.opq{} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.nil{} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.fun{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.exp{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.arr{_, _, _, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.none{} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.hdr{_, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.fwd{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.adr{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.num{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.slot{_, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.raw{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.flat{_, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.eq{}, x1, x2, y1, y2) == b : Bool}, b, hr)

def rel.lt.nat(+n: Re.Nums, +a: Nat, y: Nt.Wd, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +b: Bool,
  +hx0: Re.Whole(n, Nt.Wd.nat{a}, x1, x2), hy: Re.Is(n, y, y1, y2),
  hrun: {Nt.Test.run(Nt.Test.rel{Nt.Rel.lt{}}, Nt.Wd.nat{a}, y) == Some{b} : Maybe<&2, Bool>}) ->
  {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}:
  match y hy hrun:
    case Nt.Wd.nat{+c} +hy0 hr:
      +eb = K.some.inj(Bool, Nat.is_lt(a, c), b, hr)
      +fa = Equal.trans(Bool, N.fits(32n, a), Nt.Nat.fits(a), True{}, Equal.sym(Bool, Nt.Nat.fits(a), N.fits(32n, a), nat.fits.eq(a)), fit.ok(Nt.Nat.fits(a), Nt.Wd.nat{a}, whole.fit(n, Nt.Wd.nat{a}, x1, x2, hx0)))
      +fc = Equal.trans(Bool, N.fits(32n, c), Nt.Nat.fits(c), True{}, Equal.sym(Bool, Nt.Nat.fits(c), N.fits(32n, c), nat.fits.eq(c)), fit.ok(Nt.Nat.fits(c), Nt.Wd.nat{c}, whole.fit(n, Nt.Wd.nat{c}, y1, y2, hy0)))
      %Equal.sym(U32, x1, U32.from_nat(a), whole.lo.eq(n, Nt.Wd.nat{a}, x1, x2, U32.from_nat(a), hx0, {==})) : {(U32.is_lt(x2, y2) || (U32.is_eq(x2, y2) && U32.is_lt(_, y1))) == b : Bool}
      %Equal.sym(U32, x2, Wo.High(16, 16), whole.hi.eq(n, Nt.Wd.nat{a}, x1, x2, Wo.High(16, 16), hx0, {==})) : {(U32.is_lt(_, y2) || (U32.is_eq(_, y2) && U32.is_lt(U32.from_nat(a), y1))) == b : Bool}
      %Equal.sym(U32, y1, U32.from_nat(c), whole.lo.eq(n, Nt.Wd.nat{c}, y1, y2, U32.from_nat(c), hy0, {==})) : {(U32.is_lt(Wo.High(16, 16), y2) || (U32.is_eq(Wo.High(16, 16), y2) && U32.is_lt(U32.from_nat(a), _))) == b : Bool}
      %Equal.sym(U32, y2, Wo.High(16, 16), whole.hi.eq(n, Nt.Wd.nat{c}, y1, y2, Wo.High(16, 16), hy0, {==})) : {(U32.is_lt(Wo.High(16, 16), _) || (U32.is_eq(Wo.High(16, 16), _) && U32.is_lt(U32.from_nat(a), U32.from_nat(c)))) == b : Bool}
      Equal.trans(Bool, U32.is_lt(U32.from_nat(a), U32.from_nat(c)), Nat.is_lt(a, c), b, num.lt(a, c, fa, fc), eb)
    case Nt.Wd.ptr{_, _, _, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.ctor{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.odd{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.lab{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.rfl{} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.opq{} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.nil{} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.word{_, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.u32{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.fun{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.exp{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.arr{_, _, _, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.none{} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.hdr{_, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.fwd{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.adr{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.num{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.slot{_, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.raw{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.flat{_, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)

def rel.lt.u32(+n: Re.Nums, +w1: Word(32n), y: Nt.Wd, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +b: Bool,
  +hx0: Re.Whole(n, Nt.Wd.u32{w1}, x1, x2), hy: Re.Is(n, y, y1, y2),
  hrun: {Nt.Test.run(Nt.Test.rel{Nt.Rel.lt{}}, Nt.Wd.u32{w1}, y) == Some{b} : Maybe<&2, Bool>}) ->
  {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}:
  match y hy hrun:
    case Nt.Wd.u32{+w2} +hy0 hr:
      +eb = K.some.inj(Bool, U32.is_lt(U32{w1}, U32{w2}), b, hr)
      %Equal.sym(U32, x1, U32{w1}, whole.lo.eq(n, Nt.Wd.u32{w1}, x1, x2, U32{w1}, hx0, {==})) : {(U32.is_lt(x2, y2) || (U32.is_eq(x2, y2) && U32.is_lt(_, y1))) == b : Bool}
      %Equal.sym(U32, x2, Wo.High(17, 16), whole.hi.eq(n, Nt.Wd.u32{w1}, x1, x2, Wo.High(17, 16), hx0, {==})) : {(U32.is_lt(_, y2) || (U32.is_eq(_, y2) && U32.is_lt(U32{w1}, y1))) == b : Bool}
      %Equal.sym(U32, y1, U32{w2}, whole.lo.eq(n, Nt.Wd.u32{w2}, y1, y2, U32{w2}, hy0, {==})) : {(U32.is_lt(Wo.High(17, 16), y2) || (U32.is_eq(Wo.High(17, 16), y2) && U32.is_lt(U32{w1}, _))) == b : Bool}
      %Equal.sym(U32, y2, Wo.High(17, 16), whole.hi.eq(n, Nt.Wd.u32{w2}, y1, y2, Wo.High(17, 16), hy0, {==})) : {(U32.is_lt(Wo.High(17, 16), _) || (U32.is_eq(Wo.High(17, 16), _) && U32.is_lt(U32{w1}, U32{w2}))) == b : Bool}
      eb
    case Nt.Wd.ptr{_, _, _, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.ctor{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.odd{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.lab{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.rfl{} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.opq{} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.nil{} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.nat{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.word{_, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.fun{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.exp{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.arr{_, _, _, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.none{} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.hdr{_, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.fwd{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.adr{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.num{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.slot{_, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.raw{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.flat{_, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)

def rel.lt.word(+n: Re.Nums, +m1: Nat, +w1: Word(m1), y: Nt.Wd, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +b: Bool,
  +hx0: Re.Whole(n, Nt.Wd.word{m1, w1}, x1, x2), hy: Re.Is(n, y, y1, y2),
  hrun: {Nt.Test.run(Nt.Test.rel{Nt.Rel.lt{}}, Nt.Wd.word{m1, w1}, y) == Some{b} : Maybe<&2, Bool>}) ->
  {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}:
  match y hy hrun:
    case Nt.Wd.word{+m2, +w2} +hy0 hr:
      +pr = rel.word.same(Nat.is_eq(m1, m2), Nt.Rel.lt{}, N.to(m1, w1), N.to(m2, w2), b, hr)
      +es = K.p2.fst({Nat.is_eq(m1, m2) == True{} : Bool}, {Nt.Rel.nat(Nt.Rel.lt{}, N.to(m1, w1), N.to(m2, w2)) == Some{b} : Maybe<&2, Bool>}, pr)
      +hn = K.p2.snd({Nat.is_eq(m1, m2) == True{} : Bool}, {Nt.Rel.nat(Nt.Rel.lt{}, N.to(m1, w1), N.to(m2, w2)) == Some{b} : Maybe<&2, Bool>}, pr)
      +em = K.eq.nat(m1, m2, es)
      +eb = K.some.inj(Bool, Nat.is_lt(N.to(m1, w1), N.to(m2, w2)), b, hn)
      +hm1 = whole.word.le(n, m1, w1, x1, x2, hx0)
      +hm2 = whole.word.le(n, m2, w2, y1, y2, hy0)
      +ehi_eq : {U32.is_eq(x2, y2) == True{} : Bool} =
        (%Equal.sym(U32, x2, Wo.High(Wo.Kind.word(m1), 16), whole.hi.eq(n, Nt.Wd.word{m1, w1}, x1, x2, Wo.High(Wo.Kind.word(m1), 16), hx0, {==})) : {U32.is_eq(_, y2) == True{} : Bool};
         %Equal.sym(U32, y2, Wo.High(Wo.Kind.word(m2), 16), whole.hi.eq(n, Nt.Wd.word{m2, w2}, y1, y2, Wo.High(Wo.Kind.word(m2), 16), hy0, {==})) : {U32.is_eq(Wo.High(Wo.Kind.word(m1), 16), _) == True{} : Bool};
         %em : {U32.is_eq(Wo.High(Wo.Kind.word(m1), 16), Wo.High(Wo.Kind.word(_), 16)) == True{} : Bool};
         Q.eq.same(Wo.High(Wo.Kind.word(m1), 16)))
      +ehi_lt : {U32.is_lt(x2, y2) == False{} : Bool} =
        (%Equal.sym(U32, x2, Wo.High(Wo.Kind.word(m1), 16), whole.hi.eq(n, Nt.Wd.word{m1, w1}, x1, x2, Wo.High(Wo.Kind.word(m1), 16), hx0, {==})) : {U32.is_lt(_, y2) == False{} : Bool};
         %Equal.sym(U32, y2, Wo.High(Wo.Kind.word(m2), 16), whole.hi.eq(n, Nt.Wd.word{m2, w2}, y1, y2, Wo.High(Wo.Kind.word(m2), 16), hy0, {==})) : {U32.is_lt(Wo.High(Wo.Kind.word(m1), 16), _) == False{} : Bool};
         %em : {U32.is_lt(Wo.High(Wo.Kind.word(m1), 16), Wo.High(Wo.Kind.word(_), 16)) == False{} : Bool};
         u32.lt.refl(Wo.High(Wo.Kind.word(m1), 16)))
      +elo : {U32.is_lt(x1, y1) == Nat.is_lt(N.to(m1, w1), N.to(m2, w2)) : Bool} =
        (%Equal.sym(U32, x1, U32{Sd.Word.resize(m1, 32n, w1)}, whole.lo.eq(n, Nt.Wd.word{m1, w1}, x1, x2, U32{Sd.Word.resize(m1, 32n, w1)}, hx0, {==})) : {U32.is_lt(_, y1) == Nat.is_lt(N.to(m1, w1), N.to(m2, w2)) : Bool};
         %Equal.sym(U32, y1, U32{Sd.Word.resize(m2, 32n, w2)}, whole.lo.eq(n, Nt.Wd.word{m2, w2}, y1, y2, U32{Sd.Word.resize(m2, 32n, w2)}, hy0, {==})) : {U32.is_lt(U32{Sd.Word.resize(m1, 32n, w1)}, _) == Nat.is_lt(N.to(m1, w1), N.to(m2, w2)) : Bool};
         Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), Word.cmp(32n, Sd.Word.resize(m1, 32n, w1), Sd.Word.resize(m2, 32n, w2)), Nat.cmp(N.to(m1, w1), N.to(m2, w2)),
           word.resize.cmp(m1, m2, w1, w2, hm1, hm2)))
      %Equal.sym(Bool, U32.is_lt(x2, y2), False{}, ehi_lt) : {(_ || (U32.is_eq(x2, y2) && U32.is_lt(x1, y1))) == b : Bool}
      %Equal.sym(Bool, U32.is_eq(x2, y2), True{}, ehi_eq) : {(_ && U32.is_lt(x1, y1)) == b : Bool}
      Equal.trans(Bool, U32.is_lt(x1, y1), Nat.is_lt(N.to(m1, w1), N.to(m2, w2)), b, elo, eb)
    case Nt.Wd.ptr{_, _, _, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.ctor{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.odd{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.lab{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.rfl{} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.opq{} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.nil{} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.nat{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.u32{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.fun{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.exp{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.arr{_, _, _, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.none{} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.hdr{_, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.fwd{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.adr{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.num{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.slot{_, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.raw{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.flat{_, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)

def sound.rel.lt(+n: Re.Nums, x: Nt.Wd, +y: Nt.Wd, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +b: Bool,
  hx: Re.Is(n, x, x1, x2), hy: Re.Is(n, y, y1, y2), hrun: {Nt.Test.run(Nt.Test.rel{Nt.Rel.lt{}}, x, y) == Some{b} : Maybe<&2, Bool>}) ->
  {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}:
  match x hx hrun:
    case Nt.Wd.nat{+a} hx0 hr:
      rel.lt.nat(n, a, y, x1, x2, y1, y2, b, hx0, hy, hr)
    case Nt.Wd.u32{+w1} hx0 hr:
      rel.lt.u32(n, w1, y, x1, x2, y1, y2, b, hx0, hy, hr)
    case Nt.Wd.word{+m1, +w1} hx0 hr:
      rel.lt.word(n, m1, w1, y, x1, x2, y1, y2, b, hx0, hy, hr)
    case Nt.Wd.ptr{_, _, _, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.ctor{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.odd{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.lab{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.rfl{} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.opq{} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.nil{} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.fun{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.exp{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.arr{_, _, _, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.none{} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.hdr{_, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.fwd{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.adr{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.num{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.slot{_, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.raw{_} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)
    case Nt.Wd.flat{_, _} _ hr:
      K.none.some(Bool, {TestVal(Ma.Op.lt{}, x1, x2, y1, y2) == b : Bool}, b, hr)

# Special constructor predicates and Test.ctor
# --------------------------------------------

def SpecialVal(s: Nt.Special, +x1: U32, +x2: U32) -> Bool:
  match s:
    case Nt.Special.zero{}:
      TestVal(Ma.Op.eq{}, x1, x2, 0, Wo.High(16, 16))
    case Nt.Special.succ{}:
      TestVal(Ma.Op.near{}, x1, x2, 1, Wo.High(16, 16))
    case Nt.Special.wnil{}:
      TestVal(Ma.Op.kind{}, x1, x2, 18, 1)
    case Nt.Special.wcon{}:
      TestVal(Ma.Op.kind{}, x1, x2, 19, 32)
    case Nt.Special.u32{}:
      TestVal(Ma.Op.kind{}, x1, x2, 17, 1)
    case Nt.Special.none{}:
      False{}

def steps.special(s: Nt.Special, +n: Re.Nums, +rx: Cd.Ref, +ry: Cd.Ref, +x1: U32, +x2: U32, +y1: U32, +y2: U32,
  +rest: List<&2, Cd.Step>, +hr: RefOk(n, rx, ry, x1, x2, y1, y2)) ->
  {StepsResult(n, rx, x1, x2, y1, y2, Cd.Steps.join(Cd.Special.is(s, rx), rest)) == (SpecialVal(s, x1, x2) || StepsResult(n, rx, x1, x2, y1, y2, rest)) : Bool}:
  match s:
    case Nt.Special.zero{}:
      Equal.cong(Bool, Bool, c => c || StepsResult(n, rx, x1, x2, y1, y2, rest),
        TestVal(Ma.Op.eq{}, Ref.lo(n, rx, x1, y1, rx), Ref.hi(n, rx, x2, y2, rx), Re.Number(n, Cd.Word32.k{0}), Re.Number(n, Cd.Word32.k{Wo.High(16, 16)})),
        TestVal(Ma.Op.eq{}, x1, x2, 0, Wo.High(16, 16)),
        val.xkk(Ma.Op.eq{}, n, rx, ry, x1, x2, y1, y2, 0, Wo.High(16, 16), hr))
    case Nt.Special.succ{}:
      Equal.cong(Bool, Bool, c => c || StepsResult(n, rx, x1, x2, y1, y2, rest),
        TestVal(Ma.Op.near{}, Ref.lo(n, rx, x1, y1, rx), Ref.hi(n, rx, x2, y2, rx), Re.Number(n, Cd.Word32.k{1}), Re.Number(n, Cd.Word32.k{Wo.High(16, 16)})),
        TestVal(Ma.Op.near{}, x1, x2, 1, Wo.High(16, 16)),
        val.xkk(Ma.Op.near{}, n, rx, ry, x1, x2, y1, y2, 1, Wo.High(16, 16), hr))
    case Nt.Special.wnil{}:
      Equal.cong(Bool, Bool, c => c || StepsResult(n, rx, x1, x2, y1, y2, rest),
        TestVal(Ma.Op.kind{}, Ref.lo(n, rx, x1, y1, rx), Ref.hi(n, rx, x2, y2, rx), Re.Number(n, Cd.Word32.k{18}), Re.Number(n, Cd.Word32.k{1})),
        TestVal(Ma.Op.kind{}, x1, x2, 18, 1),
        val.xkk(Ma.Op.kind{}, n, rx, ry, x1, x2, y1, y2, 18, 1, hr))
    case Nt.Special.wcon{}:
      Equal.cong(Bool, Bool, c => c || StepsResult(n, rx, x1, x2, y1, y2, rest),
        TestVal(Ma.Op.kind{}, Ref.lo(n, rx, x1, y1, rx), Ref.hi(n, rx, x2, y2, rx), Re.Number(n, Cd.Word32.k{19}), Re.Number(n, Cd.Word32.k{32})),
        TestVal(Ma.Op.kind{}, x1, x2, 19, 32),
        val.xkk(Ma.Op.kind{}, n, rx, ry, x1, x2, y1, y2, 19, 32, hr))
    case Nt.Special.u32{}:
      Equal.cong(Bool, Bool, c => c || StepsResult(n, rx, x1, x2, y1, y2, rest),
        TestVal(Ma.Op.kind{}, Ref.lo(n, rx, x1, y1, rx), Ref.hi(n, rx, x2, y2, rx), Re.Number(n, Cd.Word32.k{17}), Re.Number(n, Cd.Word32.k{1})),
        TestVal(Ma.Op.kind{}, x1, x2, 17, 1),
        val.xkk(Ma.Op.kind{}, n, rx, ry, x1, x2, y1, y2, 17, 1, hr))
    case Nt.Special.none{}:
      {==}

def SpecialMatch(w: Nt.Wd, +k: Re.Bs()) -> Bool:
  match w:
    case Nt.Wd.nat{0n}:
      Sd.Name.is_eq(Nt.Name.zero(), k)
    case Nt.Wd.nat{1n+_}:
      Sd.Name.is_eq(Nt.Name.succ(), k)
    case Nt.Wd.word{0n, _}:
      Sd.Name.is_eq(Pg.Program.name.wnil(), k)
    case Nt.Wd.word{1n+_, _}:
      Sd.Name.is_eq(Pg.Program.name.wcon(), k)
    case Nt.Wd.u32{_}:
      Sd.Name.is_eq(Nt.Name.u32(), k)
    case _:
      False{}

def name.eq.sym(+a: Re.Bs(), +b: Re.Bs(), e: {Sd.Name.is_eq(b, a) == False{} : Bool}) -> {Sd.Name.is_eq(a, b) == False{} : Bool}:
  Nmp.name.ne(a, b, eq => K.ft(Empty,
    Equal.trans(Bool, True{}, Sd.Name.is_eq(b, b), False{},
      Equal.sym(Bool, Sd.Name.is_eq(b, b), True{}, Nmp.name.refl(b)),
      (%eq : {Sd.Name.is_eq(b, _) == False{} : Bool}; e))))

def special.nat.zero(s: Nt.Special, +k: Re.Bs(), hs: SpecialIs(s, k), +x1: U32, +x2: U32,
  +ex1: {x1 == 0 : U32}, +ex2: {x2 == Wo.High(16, 16) : U32}) ->
  {SpecialVal(s, x1, x2) == Sd.Name.is_eq(Nt.Name.zero(), k) : Bool}:
  match s hs:
    case Nt.Special.zero{} ek:
      %Equal.sym(U32, x1, 0, ex1) : {TestVal(Ma.Op.eq{}, _, x2, 0, Wo.High(16, 16)) == Sd.Name.is_eq(Nt.Name.zero(), k) : Bool}
      %Equal.sym(U32, x2, Wo.High(16, 16), ex2) : {TestVal(Ma.Op.eq{}, 0, _, 0, Wo.High(16, 16)) == Sd.Name.is_eq(Nt.Name.zero(), k) : Bool}
      %Equal.sym(Re.Bs(), k, Nt.Name.zero(), ek) : {True{} == Sd.Name.is_eq(Nt.Name.zero(), _) : Bool}
      {==}
    case Nt.Special.succ{} ek:
      %Equal.sym(U32, x1, 0, ex1) : {TestVal(Ma.Op.near{}, _, x2, 1, Wo.High(16, 16)) == Sd.Name.is_eq(Nt.Name.zero(), k) : Bool}
      %Equal.sym(U32, x2, Wo.High(16, 16), ex2) : {TestVal(Ma.Op.near{}, 0, _, 1, Wo.High(16, 16)) == Sd.Name.is_eq(Nt.Name.zero(), k) : Bool}
      %Equal.sym(Re.Bs(), k, Nt.Name.succ(), ek) : {TestVal(Ma.Op.near{}, 0, Wo.High(16, 16), 1, Wo.High(16, 16)) == Sd.Name.is_eq(Nt.Name.zero(), _) : Bool}
      {==}
    case Nt.Special.wnil{} ek:
      %Equal.sym(U32, x2, Wo.High(16, 16), ex2) : {TestVal(Ma.Op.kind{}, x1, _, 18, 1) == Sd.Name.is_eq(Nt.Name.zero(), k) : Bool}
      %Equal.sym(Re.Bs(), k, Pg.Program.name.wnil(), ek) : {False{} == Sd.Name.is_eq(Nt.Name.zero(), _) : Bool}
      {==}
    case Nt.Special.wcon{} ek:
      %Equal.sym(U32, x2, Wo.High(16, 16), ex2) : {TestVal(Ma.Op.kind{}, x1, _, 19, 32) == Sd.Name.is_eq(Nt.Name.zero(), k) : Bool}
      %Equal.sym(Re.Bs(), k, Pg.Program.name.wcon(), ek) : {False{} == Sd.Name.is_eq(Nt.Name.zero(), _) : Bool}
      {==}
    case Nt.Special.u32{} ek:
      %Equal.sym(U32, x2, Wo.High(16, 16), ex2) : {TestVal(Ma.Op.kind{}, x1, _, 17, 1) == Sd.Name.is_eq(Nt.Name.zero(), k) : Bool}
      %Equal.sym(Re.Bs(), k, Nt.Name.u32(), ek) : {False{} == Sd.Name.is_eq(Nt.Name.zero(), _) : Bool}
      {==}
    case Nt.Special.none{} h0:
      (f0, _) = h0
      Equal.sym(Bool, Sd.Name.is_eq(Nt.Name.zero(), k), False{}, name.eq.sym(Nt.Name.zero(), k, f0))

def special.nat.succ(s: Nt.Special, +k: Re.Bs(), hs: SpecialIs(s, k), +m: Nat, +hm: {N.fits(32n, 1n+m) == True{} : Bool},
  +x1: U32, +x2: U32, +ex1: {x1 == U32.from_nat(1n+m) : U32}, +ex2: {x2 == Wo.High(16, 16) : U32}) ->
  {SpecialVal(s, x1, x2) == Sd.Name.is_eq(Nt.Name.succ(), k) : Bool}:
  match s hs:
    case Nt.Special.zero{} ek:
      %Equal.sym(U32, x1, U32.from_nat(1n+m), ex1) : {TestVal(Ma.Op.eq{}, _, x2, 0, Wo.High(16, 16)) == Sd.Name.is_eq(Nt.Name.succ(), k) : Bool}
      %Equal.sym(U32, x2, Wo.High(16, 16), ex2) : {TestVal(Ma.Op.eq{}, U32.from_nat(1n+m), _, 0, Wo.High(16, 16)) == Sd.Name.is_eq(Nt.Name.succ(), k) : Bool}
      %Equal.sym(Re.Bs(), k, Nt.Name.zero(), ek) : {(U32.is_eq(U32.from_nat(1n+m), 0) && True{}) == Sd.Name.is_eq(Nt.Name.succ(), _) : Bool}
      %Equal.sym(Bool, U32.is_eq(U32.from_nat(1n+m), 0), False{}, U321.succ.zero(m, hm)) : {(_ && True{}) == False{} : Bool}
      {==}
    case Nt.Special.succ{} ek:
      %Equal.sym(U32, x1, U32.from_nat(1n+m), ex1) : {TestVal(Ma.Op.near{}, _, x2, 1, Wo.High(16, 16)) == Sd.Name.is_eq(Nt.Name.succ(), k) : Bool}
      %Equal.sym(U32, x2, Wo.High(16, 16), ex2) : {TestVal(Ma.Op.near{}, U32.from_nat(1n+m), _, 1, Wo.High(16, 16)) == Sd.Name.is_eq(Nt.Name.succ(), k) : Bool}
      %Equal.sym(Re.Bs(), k, Nt.Name.succ(), ek) : {TestVal(Ma.Op.near{}, U32.from_nat(1n+m), Wo.High(16, 16), 1, Wo.High(16, 16)) == Sd.Name.is_eq(Nt.Name.succ(), _) : Bool}
      Equal.trans(Bool, TestVal(Ma.Op.near{}, U32.from_nat(1n+m), Wo.High(16, 16), 1, Wo.High(16, 16)),
        True{} && U32.is_ne(U32.from_nat(1n+m), 0), True{},
        near.one(U32.from_nat(1n+m), Wo.High(16, 16), Wo.High(16, 16)),
        (%Equal.sym(Bool, U32.is_eq(U32.from_nat(1n+m), 0), False{}, U321.succ.zero(m, hm)) : {Bool.not(_) == True{} : Bool}; {==}))
    case Nt.Special.wnil{} ek:
      %Equal.sym(U32, x2, Wo.High(16, 16), ex2) : {TestVal(Ma.Op.kind{}, x1, _, 18, 1) == Sd.Name.is_eq(Nt.Name.succ(), k) : Bool}
      %Equal.sym(Re.Bs(), k, Pg.Program.name.wnil(), ek) : {False{} == Sd.Name.is_eq(Nt.Name.succ(), _) : Bool}
      {==}
    case Nt.Special.wcon{} ek:
      %Equal.sym(U32, x2, Wo.High(16, 16), ex2) : {TestVal(Ma.Op.kind{}, x1, _, 19, 32) == Sd.Name.is_eq(Nt.Name.succ(), k) : Bool}
      %Equal.sym(Re.Bs(), k, Pg.Program.name.wcon(), ek) : {False{} == Sd.Name.is_eq(Nt.Name.succ(), _) : Bool}
      {==}
    case Nt.Special.u32{} ek:
      %Equal.sym(U32, x2, Wo.High(16, 16), ex2) : {TestVal(Ma.Op.kind{}, x1, _, 17, 1) == Sd.Name.is_eq(Nt.Name.succ(), k) : Bool}
      %Equal.sym(Re.Bs(), k, Nt.Name.u32(), ek) : {False{} == Sd.Name.is_eq(Nt.Name.succ(), _) : Bool}
      {==}
    case Nt.Special.none{} h0:
      (_, h1) = h0
      (f1, _) = h1
      Equal.sym(Bool, Sd.Name.is_eq(Nt.Name.succ(), k), False{}, name.eq.sym(Nt.Name.succ(), k, f1))

def special.word.wnil(s: Nt.Special, +k: Re.Bs(), hs: SpecialIs(s, k), +x1: U32, +x2: U32, +ex2: {x2 == Wo.High(18, 16) : U32}) ->
  {SpecialVal(s, x1, x2) == Sd.Name.is_eq(Pg.Program.name.wnil(), k) : Bool}:
  match s hs:
    case Nt.Special.zero{} ek:
      %Equal.sym(U32, x2, Wo.High(18, 16), ex2) : {TestVal(Ma.Op.eq{}, x1, _, 0, Wo.High(16, 16)) == Sd.Name.is_eq(Pg.Program.name.wnil(), k) : Bool}
      %Equal.sym(Re.Bs(), k, Nt.Name.zero(), ek) : {(U32.is_eq(x1, 0) && False{}) == Sd.Name.is_eq(Pg.Program.name.wnil(), _) : Bool}
      K.and.f(U32.is_eq(x1, 0))
    case Nt.Special.succ{} ek:
      %Equal.sym(U32, x2, Wo.High(18, 16), ex2) : {TestVal(Ma.Op.near{}, x1, _, 1, Wo.High(16, 16)) == Sd.Name.is_eq(Pg.Program.name.wnil(), k) : Bool}
      %Equal.sym(Re.Bs(), k, Nt.Name.succ(), ek) : {TestVal(Ma.Op.near{}, x1, Wo.High(18, 16), 1, Wo.High(16, 16)) == Sd.Name.is_eq(Pg.Program.name.wnil(), _) : Bool}
      near.one(x1, Wo.High(18, 16), Wo.High(16, 16))
    case Nt.Special.wnil{} ek:
      %Equal.sym(U32, x2, Wo.High(18, 16), ex2) : {TestVal(Ma.Op.kind{}, x1, _, 18, 1) == Sd.Name.is_eq(Pg.Program.name.wnil(), k) : Bool}
      %Equal.sym(Re.Bs(), k, Pg.Program.name.wnil(), ek) : {True{} == Sd.Name.is_eq(Pg.Program.name.wnil(), _) : Bool}
      {==}
    case Nt.Special.wcon{} ek:
      %Equal.sym(U32, x2, Wo.High(18, 16), ex2) : {TestVal(Ma.Op.kind{}, x1, _, 19, 32) == Sd.Name.is_eq(Pg.Program.name.wnil(), k) : Bool}
      %Equal.sym(Re.Bs(), k, Pg.Program.name.wcon(), ek) : {False{} == Sd.Name.is_eq(Pg.Program.name.wnil(), _) : Bool}
      {==}
    case Nt.Special.u32{} ek:
      %Equal.sym(U32, x2, Wo.High(18, 16), ex2) : {TestVal(Ma.Op.kind{}, x1, _, 17, 1) == Sd.Name.is_eq(Pg.Program.name.wnil(), k) : Bool}
      %Equal.sym(Re.Bs(), k, Nt.Name.u32(), ek) : {False{} == Sd.Name.is_eq(Pg.Program.name.wnil(), _) : Bool}
      {==}
    case Nt.Special.none{} h0:
      (_, h1) = h0
      (_, h2) = h1
      (f2, _) = h2
      Equal.sym(Bool, Sd.Name.is_eq(Pg.Program.name.wnil(), k), False{}, name.eq.sym(Pg.Program.name.wnil(), k, f2))

def special.word.wcon(s: Nt.Special, +k: Re.Bs(), hs: SpecialIs(s, k), +p: Nat, +hp: {Nat.is_le(1n+p, 32n) == True{} : Bool},
  +x1: U32, +x2: U32, +hsh: HiShape(x2, Wo.Kind.word(1n+p), 16)) ->
  {SpecialVal(s, x1, x2) == Sd.Name.is_eq(Pg.Program.name.wcon(), k) : Bool}:
  match s hs:
    case Nt.Special.zero{} ek:
      +wk = Wo.Kind.word(1n+p)
      +h16_ne = Q.eq.sym(16, wk, False{}, Q.lt.ne(16, wk, Q.lt.le.trans(16, 19, wk, {==}, word.kind.ge19(p, hp))))
      %Equal.sym(Re.Bs(), k, Nt.Name.zero(), ek) : {TestVal(Ma.Op.eq{}, x1, x2, 0, Wo.High(16, 16)) == Sd.Name.is_eq(Pg.Program.name.wcon(), _) : Bool}
      eq.hi.false(x1, x2, 0, Wo.High(16, 16), shape.eq.ne_kind(x2, wk, 16, 16, 16, hsh, {==}, {==}, h16_ne))
    case Nt.Special.succ{} ek:
      +wk = Wo.Kind.word(1n+p)
      +h16_ne = Q.eq.sym(16, wk, False{}, Q.lt.ne(16, wk, Q.lt.le.trans(16, 19, wk, {==}, word.kind.ge19(p, hp))))
      %Equal.sym(Re.Bs(), k, Nt.Name.succ(), ek) : {TestVal(Ma.Op.near{}, x1, x2, 1, Wo.High(16, 16)) == Sd.Name.is_eq(Pg.Program.name.wcon(), _) : Bool}
      Equal.trans(Bool, TestVal(Ma.Op.near{}, x1, x2, 1, Wo.High(16, 16)), U32.is_eq(x2, Wo.High(16, 16)) && U32.is_ne(x1, 0), False{},
        near.one(x1, x2, Wo.High(16, 16)),
        (%Equal.sym(Bool, U32.is_eq(x2, Wo.High(16, 16)), False{}, shape.eq.ne_kind(x2, wk, 16, 16, 16, hsh, {==}, {==}, h16_ne)) :
          {(_ && U32.is_ne(x1, 0)) == False{} : Bool}; {==}))
    case Nt.Special.wnil{} ek:
      +wk = Wo.Kind.word(1n+p)
      %Equal.sym(Re.Bs(), k, Pg.Program.name.wnil(), ek) : {TestVal(Ma.Op.kind{}, x1, x2, 18, 1) == Sd.Name.is_eq(Pg.Program.name.wcon(), _) : Bool}
      %Equal.sym(U32, O.Right(x2, 7n), wk, shape.kind(x2, wk, 16, hsh)) : {U32.is_lt(U32.sub(_, 18), 1) == False{} : Bool}
      range.hi(wk, 18, 1, 19, {==}, {==}, word.kind.ge19(p, hp))
    case Nt.Special.wcon{} ek:
      +wk = Wo.Kind.word(1n+p)
      %Equal.sym(Re.Bs(), k, Pg.Program.name.wcon(), ek) : {TestVal(Ma.Op.kind{}, x1, x2, 19, 32) == Sd.Name.is_eq(Pg.Program.name.wcon(), _) : Bool}
      %Equal.sym(U32, O.Right(x2, 7n), wk, shape.kind(x2, wk, 16, hsh)) : {U32.is_lt(U32.sub(_, 19), 32) == True{} : Bool}
      range.in(wk, 19, 32, 51, {==}, {==}, word.kind.ge19(p, hp), Q.le.lt.trans(wk, 50, 51, word.kind.le50(1n+p, hp), {==}))
    case Nt.Special.u32{} ek:
      +wk = Wo.Kind.word(1n+p)
      %Equal.sym(Re.Bs(), k, Nt.Name.u32(), ek) : {TestVal(Ma.Op.kind{}, x1, x2, 17, 1) == Sd.Name.is_eq(Pg.Program.name.wcon(), _) : Bool}
      %Equal.sym(U32, O.Right(x2, 7n), wk, shape.kind(x2, wk, 16, hsh)) : {U32.is_lt(U32.sub(_, 17), 1) == False{} : Bool}
      range.hi(wk, 17, 1, 18, {==}, {==}, u32.le.trans(18, 19, wk, {==}, word.kind.ge19(p, hp)))
    case Nt.Special.none{} h0:
      (_, h1) = h0
      (_, h2) = h1
      (_, h3) = h2
      (f3, _) = h3
      Equal.sym(Bool, Sd.Name.is_eq(Pg.Program.name.wcon(), k), False{}, name.eq.sym(Pg.Program.name.wcon(), k, f3))

def special.u32(s: Nt.Special, +k: Re.Bs(), hs: SpecialIs(s, k), +x1: U32, +x2: U32, +ex2: {x2 == Wo.High(17, 16) : U32}) ->
  {SpecialVal(s, x1, x2) == Sd.Name.is_eq(Nt.Name.u32(), k) : Bool}:
  match s hs:
    case Nt.Special.zero{} ek:
      %Equal.sym(U32, x2, Wo.High(17, 16), ex2) : {TestVal(Ma.Op.eq{}, x1, _, 0, Wo.High(16, 16)) == Sd.Name.is_eq(Nt.Name.u32(), k) : Bool}
      %Equal.sym(Re.Bs(), k, Nt.Name.zero(), ek) : {(U32.is_eq(x1, 0) && False{}) == Sd.Name.is_eq(Nt.Name.u32(), _) : Bool}
      K.and.f(U32.is_eq(x1, 0))
    case Nt.Special.succ{} ek:
      %Equal.sym(U32, x2, Wo.High(17, 16), ex2) : {TestVal(Ma.Op.near{}, x1, _, 1, Wo.High(16, 16)) == Sd.Name.is_eq(Nt.Name.u32(), k) : Bool}
      %Equal.sym(Re.Bs(), k, Nt.Name.succ(), ek) : {TestVal(Ma.Op.near{}, x1, Wo.High(17, 16), 1, Wo.High(16, 16)) == Sd.Name.is_eq(Nt.Name.u32(), _) : Bool}
      near.one(x1, Wo.High(17, 16), Wo.High(16, 16))
    case Nt.Special.wnil{} ek:
      %Equal.sym(U32, x2, Wo.High(17, 16), ex2) : {TestVal(Ma.Op.kind{}, x1, _, 18, 1) == Sd.Name.is_eq(Nt.Name.u32(), k) : Bool}
      %Equal.sym(Re.Bs(), k, Pg.Program.name.wnil(), ek) : {False{} == Sd.Name.is_eq(Nt.Name.u32(), _) : Bool}
      {==}
    case Nt.Special.wcon{} ek:
      %Equal.sym(U32, x2, Wo.High(17, 16), ex2) : {TestVal(Ma.Op.kind{}, x1, _, 19, 32) == Sd.Name.is_eq(Nt.Name.u32(), k) : Bool}
      %Equal.sym(Re.Bs(), k, Pg.Program.name.wcon(), ek) : {False{} == Sd.Name.is_eq(Nt.Name.u32(), _) : Bool}
      {==}
    case Nt.Special.u32{} ek:
      %Equal.sym(U32, x2, Wo.High(17, 16), ex2) : {TestVal(Ma.Op.kind{}, x1, _, 17, 1) == Sd.Name.is_eq(Nt.Name.u32(), k) : Bool}
      %Equal.sym(Re.Bs(), k, Nt.Name.u32(), ek) : {True{} == Sd.Name.is_eq(Nt.Name.u32(), _) : Bool}
      {==}
    case Nt.Special.none{} h0:
      (_, h1) = h0
      (_, h2) = h1
      (_, h3) = h2
      (_, f4) = h3
      Equal.sym(Bool, Sd.Name.is_eq(Nt.Name.u32(), k), False{}, name.eq.sym(Nt.Name.u32(), k, f4))

def special.false.lt16(s: Nt.Special, +x1: U32, +x2: U32, +ck: U32, +cf: U32,
  +hsh: HiShape(x2, ck, cf), +hlt: {U32.is_lt(ck, 16) == True{} : Bool}) ->
  {SpecialVal(s, x1, x2) == False{} : Bool}:
  match s:
    case Nt.Special.zero{}:
      eq.hi.false(x1, x2, 0, Wo.High(16, 16), shape.eq.ne_kind(x2, ck, cf, 16, 16, hsh, {==}, {==}, Q.lt.ne(ck, 16, hlt)))
    case Nt.Special.succ{}:
      Equal.trans(Bool, TestVal(Ma.Op.near{}, x1, x2, 1, Wo.High(16, 16)), U32.is_eq(x2, Wo.High(16, 16)) && U32.is_ne(x1, 0), False{},
        near.one(x1, x2, Wo.High(16, 16)),
        (%Equal.sym(Bool, U32.is_eq(x2, Wo.High(16, 16)), False{}, shape.eq.ne_kind(x2, ck, cf, 16, 16, hsh, {==}, {==}, Q.lt.ne(ck, 16, hlt))) :
          {(_ && U32.is_ne(x1, 0)) == False{} : Bool}; {==}))
    case Nt.Special.wnil{}:
      %Equal.sym(U32, O.Right(x2, 7n), ck, shape.kind(x2, ck, cf, hsh)) : {U32.is_lt(U32.sub(_, 18), 1) == False{} : Bool}
      range.lo(ck, 18, 1, {==}, {==}, Q.lt.trans(ck, 16, 18, hlt, {==}))
    case Nt.Special.wcon{}:
      %Equal.sym(U32, O.Right(x2, 7n), ck, shape.kind(x2, ck, cf, hsh)) : {U32.is_lt(U32.sub(_, 19), 32) == False{} : Bool}
      range.lo(ck, 19, 32, {==}, {==}, Q.lt.trans(ck, 16, 19, hlt, {==}))
    case Nt.Special.u32{}:
      %Equal.sym(U32, O.Right(x2, 7n), ck, shape.kind(x2, ck, cf, hsh)) : {U32.is_lt(U32.sub(_, 17), 1) == False{} : Bool}
      range.lo(ck, 17, 1, {==}, {==}, Q.lt.trans(ck, 16, 17, hlt, {==}))
    case Nt.Special.none{}:
      {==}

def special.false.ge64(s: Nt.Special, +x1: U32, +x2: U32, +ck: U32, +cf: U32,
  +hsh: HiShape(x2, ck, cf), +hge: {U32.is_le(64, ck) == True{} : Bool}) ->
  {SpecialVal(s, x1, x2) == False{} : Bool}:
  match s:
    case Nt.Special.zero{}:
      +h16_ne = Q.eq.sym(16, ck, False{}, Q.lt.ne(16, ck, Q.lt.le.trans(16, 64, ck, {==}, hge)))
      eq.hi.false(x1, x2, 0, Wo.High(16, 16), shape.eq.ne_kind(x2, ck, cf, 16, 16, hsh, {==}, {==}, h16_ne))
    case Nt.Special.succ{}:
      +h16_ne = Q.eq.sym(16, ck, False{}, Q.lt.ne(16, ck, Q.lt.le.trans(16, 64, ck, {==}, hge)))
      Equal.trans(Bool, TestVal(Ma.Op.near{}, x1, x2, 1, Wo.High(16, 16)), U32.is_eq(x2, Wo.High(16, 16)) && U32.is_ne(x1, 0), False{},
        near.one(x1, x2, Wo.High(16, 16)),
        (%Equal.sym(Bool, U32.is_eq(x2, Wo.High(16, 16)), False{}, shape.eq.ne_kind(x2, ck, cf, 16, 16, hsh, {==}, {==}, h16_ne)) :
          {(_ && U32.is_ne(x1, 0)) == False{} : Bool}; {==}))
    case Nt.Special.wnil{}:
      %Equal.sym(U32, O.Right(x2, 7n), ck, shape.kind(x2, ck, cf, hsh)) : {U32.is_lt(U32.sub(_, 18), 1) == False{} : Bool}
      kind.ge51.range(ck, 18, 1, 19, {==}, {==}, {==}, hge)
    case Nt.Special.wcon{}:
      %Equal.sym(U32, O.Right(x2, 7n), ck, shape.kind(x2, ck, cf, hsh)) : {U32.is_lt(U32.sub(_, 19), 32) == False{} : Bool}
      kind.ge51.range(ck, 19, 32, 51, {==}, {==}, {==}, hge)
    case Nt.Special.u32{}:
      %Equal.sym(U32, O.Right(x2, 7n), ck, shape.kind(x2, ck, cf, hsh)) : {U32.is_lt(U32.sub(_, 17), 1) == False{} : Bool}
      kind.ge51.range(ck, 17, 1, 18, {==}, {==}, {==}, hge)
    case Nt.Special.none{}:
      {==}

def special.val.sound(+s: Nt.Special, +k: Re.Bs(), hs: SpecialIs(s, k), +n: Re.Nums, x: Nt.Wd, +x1: U32, +x2: U32,
  hx: Re.Whole(n, x, x1, x2), hok: {Nt.Test.is_ok(Nt.Test.ctor{k}, Nt.Wd.sort(x)) == True{} : Bool}) ->
  {SpecialVal(s, x1, x2) == SpecialMatch(x, k) : Bool}:
  match x hx hok:
    case Nt.Wd.nat{0n} +hx0 _:
      special.nat.zero(s, k, hs, x1, x2, whole.lo.eq(n, Nt.Wd.nat{0n}, x1, x2, 0, hx0, {==}), whole.hi.eq(n, Nt.Wd.nat{0n}, x1, x2, Wo.High(16, 16), hx0, {==}))
    case Nt.Wd.nat{1n++m} +hx0 _:
      +hm = Equal.trans(Bool, N.fits(32n, 1n+m), Nt.Nat.fits(1n+m), True{},
        Equal.sym(Bool, Nt.Nat.fits(1n+m), N.fits(32n, 1n+m), nat.fits.eq(1n+m)),
        fit.ok(Nt.Nat.fits(1n+m), Nt.Wd.nat{1n+m}, whole.fit(n, Nt.Wd.nat{1n+m}, x1, x2, hx0)))
      special.nat.succ(s, k, hs, m, hm, x1, x2, whole.lo.eq(n, Nt.Wd.nat{1n+m}, x1, x2, U32.from_nat(1n+m), hx0, {==}), whole.hi.eq(n, Nt.Wd.nat{1n+m}, x1, x2, Wo.High(16, 16), hx0, {==}))
    case Nt.Wd.word{0n, +w0} hx0 _:
      special.word.wnil(s, k, hs, x1, x2, whole.hi.eq(n, Nt.Wd.word{0n, w0}, x1, x2, Wo.High(18, 16), hx0, {==}))
    case Nt.Wd.word{1n++p, +w0} +hx0 _:
      special.word.wcon(s, k, hs, p, whole.word.le(n, 1n+p, w0, x1, x2, hx0), x1, x2, whole.word.shape(n, 1n+p, w0, x1, x2, hx0))
    case Nt.Wd.u32{+w0} hx0 _:
      special.u32(s, k, hs, x1, x2, whole.hi.eq(n, Nt.Wd.u32{w0}, x1, x2, Wo.High(17, 16), hx0, {==}))
    case Nt.Wd.ptr{Nt.Cell.ctor{+j, +m}, +d, +a, +u} +hx0 _:
      +h63 = label.at.gt63(n, j, O.Right(x2, 7n), whole.ptr.ctor.label(n, j, m, d, a, u, x1, x2, hx0))
      special.false.ge64(s, x1, x2, O.Right(x2, 7n), Cd.Ptr.flags(d, u, m), whole.ptr.ctor.shape(n, j, m, d, a, u, x1, x2, hx0), label.ge64(O.Right(x2, 7n), h63))
    case Nt.Wd.ptr{Nt.Cell.pair{+q}, +d, +a, +u} hx0 _:
      special.false.lt16(s, x1, x2, Wo.Kind.pair(q), Cd.Ptr.flags(d, u, 2n), whole.ptr.pair.shape(n, q, d, a, u, x1, x2, hx0), kind.pair.lt16(q))
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +u} hx0 _:
      special.false.lt16(s, x1, x2, 9, Cd.Ptr.flags(d, u, 2n), whole.ptr.con.shape(n, d, a, u, x1, x2, hx0), {==})
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +u} hx0 _:
      special.false.lt16(s, x1, x2, 10, Cd.Ptr.flags(d, u, 0n), whole.ptr.fun.shape(n, d, a, u, x1, x2, hx0), {==})
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +u} hx0 _:
      special.false.lt16(s, x1, x2, 11, Cd.Ptr.flags(d, u, 0n), whole.ptr.exp.shape(n, d, a, u, x1, x2, hx0), {==})
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +u} hx0 _:
      special.false.lt16(s, x1, x2, 12, Cd.Ptr.flags(d, u, 0n), whole.ptr.frame.shape(n, d, a, u, x1, x2, hx0), {==})
    case Nt.Wd.ctor{+j} +hx0 _:
      +h63 = label.at.gt63(n, j, O.Right(x2, 7n), whole.ctor.label(n, j, x1, x2, hx0))
      special.false.ge64(s, x1, x2, O.Right(x2, 7n), 16, whole.ctor.shape(n, j, x1, x2, hx0), label.ge64(O.Right(x2, 7n), h63))
    case Nt.Wd.odd{+j} +hx0 _:
      +h63 = label.at.gt63(n, j, O.Right(x2, 7n), whole.odd.label(n, j, x1, x2, hx0))
      special.false.ge64(s, x1, x2, O.Right(x2, 7n), 0, whole.odd.shape(n, j, x1, x2, hx0), label.ge64(O.Right(x2, 7n), h63))
    case Nt.Wd.lab{+j} hx0 _:
      special.false.lt16(s, x1, x2, 5, 16, whole.lab.shape(n, j, x1, x2, hx0), {==})
    case Nt.Wd.rfl{} hx0 _:
      special.false.lt16(s, x1, x2, 2, 16, whole.rfl.shape(n, x1, x2, hx0), {==})
    case Nt.Wd.opq{} hx0 _:
      special.false.lt16(s, x1, x2, 3, 0, whole.opq.shape(n, x1, x2, hx0), {==})
    case Nt.Wd.nil{} hx0 _:
      special.false.lt16(s, x1, x2, 4, 0, whole.nil.shape(n, x1, x2, hx0), {==})
    case Nt.Wd.fun{+f} hx0 _:
      special.false.lt16(s, x1, x2, 10, 0, whole.fun.shape(n, f, x1, x2, hx0), {==})
    case Nt.Wd.exp{+f} hx0 _:
      special.false.lt16(s, x1, x2, 11, 0, whole.exp.shape(n, f, x1, x2, hx0), {==})
    case Nt.Wd.arr{+a, +s0, +k0, +u} +hx0 _:
      +hc = whole.arr.lt24(n, a, s0, k0, u, x1, x2, hx0)
      +ak = U32.or(16777216, U32.from_nat(Nt.Flat.code(s0, k0)))
      special.false.ge64(s, x1, x2, ak, Bool.pick(U32, u, 80, 16), whole.arr.shape(n, a, s0, k0, u, x1, x2, hx0), u32.le.trans(64, 16777216, ak, {==}, arr.kind.ge24(U32.from_nat(Nt.Flat.code(s0, k0)), hc)))
    case Nt.Wd.none{} hx0 _:
      special.false.ge64(s, x1, x2, 33554431, 127, whole.none.shape(n, x1, x2, hx0), {==})
    case Nt.Wd.hdr{_, _} _ hok0:
      K.ff({SpecialVal(s, x1, x2) == False{} : Bool}, hok0)
    case Nt.Wd.fwd{_} _ hok0:
      K.ff({SpecialVal(s, x1, x2) == False{} : Bool}, hok0)
    case Nt.Wd.adr{_} _ hok0:
      K.ff({SpecialVal(s, x1, x2) == False{} : Bool}, hok0)
    case Nt.Wd.num{_} _ hok0:
      K.ff({SpecialVal(s, x1, x2) == False{} : Bool}, hok0)
    case Nt.Wd.slot{_, _} _ hok0:
      K.ff({SpecialVal(s, x1, x2) == False{} : Bool}, hok0)
    case Nt.Wd.raw{_} _ hok0:
      K.ff({SpecialVal(s, x1, x2) == False{} : Bool}, hok0)
    case Nt.Wd.flat{_, _} _ hok0:
      K.ff({SpecialVal(s, x1, x2) == False{} : Bool}, hok0)

def ctor.kind.sound(+n: Re.Nums, +k: Re.Bs(), +xk: U32, x: Nt.Wd, +x1: U32, +x2: U32,
  hinj: LabelsInj(n), +hlk: Re.Label.at(n, k, xk), hx: Re.Whole(n, x, x1, x2),
  hok: {Nt.Test.is_ok(Nt.Test.ctor{k}, Nt.Wd.sort(x)) == True{} : Bool}) ->
  {(SpecialMatch(x, k) || TestVal(Ma.Op.kind{}, x1, x2, xk, 1)) == Nt.Label.is(Nt.Wd.label(x), k) : Bool}:
  match x hx hok:
    case Nt.Wd.ptr{Nt.Cell.ctor{+j, +m}, +d, +a, +u} hx0 _:
      +hlj = whole.ptr.ctor.label(n, j, m, d, a, u, x1, x2, hx0)
      Equal.trans(Bool, U32.is_lt(U32.sub(O.Right(x2, 7n), xk), 1), U32.is_eq(O.Right(x2, 7n), xk), Sd.Name.is_eq(j, k),
        sub.lt.one(O.Right(x2, 7n), xk), label.eq(n, j, k, O.Right(x2, 7n), xk, hinj, hlj, hlk))
    case Nt.Wd.ctor{+j} hx0 _:
      +hlj = whole.ctor.label(n, j, x1, x2, hx0)
      Equal.trans(Bool, U32.is_lt(U32.sub(O.Right(x2, 7n), xk), 1), U32.is_eq(O.Right(x2, 7n), xk), Sd.Name.is_eq(j, k),
        sub.lt.one(O.Right(x2, 7n), xk), label.eq(n, j, k, O.Right(x2, 7n), xk, hinj, hlj, hlk))
    case Nt.Wd.odd{+j} hx0 _:
      +hlj = whole.odd.label(n, j, x1, x2, hx0)
      Equal.trans(Bool, U32.is_lt(U32.sub(O.Right(x2, 7n), xk), 1), U32.is_eq(O.Right(x2, 7n), xk), Sd.Name.is_eq(j, k),
        sub.lt.one(O.Right(x2, 7n), xk), label.eq(n, j, k, O.Right(x2, 7n), xk, hinj, hlj, hlk))
    case Nt.Wd.nat{0n} hx0 _:
      +h63k = label.at.gt63(n, k, xk, hlk)
      %Equal.sym(U32, O.Right(x2, 7n), 16, shape.kind(x2, 16, 16, whole.nat.shape(n, 0n, x1, x2, hx0))) : {(Sd.Name.is_eq(Nt.Name.zero(), k) || U32.is_lt(U32.sub(_, xk), 1)) == Sd.Name.is_eq(Nt.Name.zero(), k) : Bool}
      %Equal.sym(Bool, U32.is_lt(U32.sub(16, xk), 1), False{}, kind.eq.lt(16, xk, Q.lt.trans(16, 63, xk, {==}, h63k))) :
        {(Sd.Name.is_eq(Nt.Name.zero(), k) || _) == Sd.Name.is_eq(Nt.Name.zero(), k) : Bool}
      K.or.f(Sd.Name.is_eq(Nt.Name.zero(), k))
    case Nt.Wd.nat{1n++m} hx0 _:
      +h63k = label.at.gt63(n, k, xk, hlk)
      %Equal.sym(U32, O.Right(x2, 7n), 16, shape.kind(x2, 16, 16, whole.nat.shape(n, 1n+m, x1, x2, hx0))) : {(Sd.Name.is_eq(Nt.Name.succ(), k) || U32.is_lt(U32.sub(_, xk), 1)) == Sd.Name.is_eq(Nt.Name.succ(), k) : Bool}
      %Equal.sym(Bool, U32.is_lt(U32.sub(16, xk), 1), False{}, kind.eq.lt(16, xk, Q.lt.trans(16, 63, xk, {==}, h63k))) :
        {(Sd.Name.is_eq(Nt.Name.succ(), k) || _) == Sd.Name.is_eq(Nt.Name.succ(), k) : Bool}
      K.or.f(Sd.Name.is_eq(Nt.Name.succ(), k))
    case Nt.Wd.word{0n, +w0} hx0 _:
      +h63k = label.at.gt63(n, k, xk, hlk)
      %Equal.sym(U32, O.Right(x2, 7n), 18, whole.word.kind(n, 0n, w0, x1, x2, hx0)) : {(Sd.Name.is_eq(Pg.Program.name.wnil(), k) || U32.is_lt(U32.sub(_, xk), 1)) == Sd.Name.is_eq(Pg.Program.name.wnil(), k) : Bool}
      %Equal.sym(Bool, U32.is_lt(U32.sub(18, xk), 1), False{}, kind.eq.lt(18, xk, Q.lt.trans(18, 63, xk, {==}, h63k))) :
        {(Sd.Name.is_eq(Pg.Program.name.wnil(), k) || _) == Sd.Name.is_eq(Pg.Program.name.wnil(), k) : Bool}
      K.or.f(Sd.Name.is_eq(Pg.Program.name.wnil(), k))
    case Nt.Wd.word{1n++p, +w0} +hx0 _:
      +h63k = label.at.gt63(n, k, xk, hlk)
      +hp = whole.word.le(n, 1n+p, w0, x1, x2, hx0)
      +wk = Wo.Kind.word(1n+p)
      %Equal.sym(U32, O.Right(x2, 7n), wk, whole.word.kind(n, 1n+p, w0, x1, x2, hx0)) : {(Sd.Name.is_eq(Pg.Program.name.wcon(), k) || U32.is_lt(U32.sub(_, xk), 1)) == Sd.Name.is_eq(Pg.Program.name.wcon(), k) : Bool}
      %Equal.sym(Bool, U32.is_lt(U32.sub(wk, xk), 1), False{}, kind.eq.lt(wk, xk, Q.lt.le.trans(wk, 64, xk, word.kind.lt64(1n+p, hp), label.ge64(xk, h63k)))) :
        {(Sd.Name.is_eq(Pg.Program.name.wcon(), k) || _) == Sd.Name.is_eq(Pg.Program.name.wcon(), k) : Bool}
      K.or.f(Sd.Name.is_eq(Pg.Program.name.wcon(), k))
    case Nt.Wd.u32{+w0} hx0 _:
      +h63k = label.at.gt63(n, k, xk, hlk)
      %Equal.sym(U32, O.Right(x2, 7n), 17, shape.kind(x2, 17, 16, whole.u32.shape(n, w0, x1, x2, hx0))) : {(Sd.Name.is_eq(Nt.Name.u32(), k) || U32.is_lt(U32.sub(_, xk), 1)) == Sd.Name.is_eq(Nt.Name.u32(), k) : Bool}
      %Equal.sym(Bool, U32.is_lt(U32.sub(17, xk), 1), False{}, kind.eq.lt(17, xk, Q.lt.trans(17, 63, xk, {==}, h63k))) :
        {(Sd.Name.is_eq(Nt.Name.u32(), k) || _) == Sd.Name.is_eq(Nt.Name.u32(), k) : Bool}
      K.or.f(Sd.Name.is_eq(Nt.Name.u32(), k))
    case Nt.Wd.ptr{Nt.Cell.pair{+q}, +d, +a, +u} hx0 _:
      +h63k = label.at.gt63(n, k, xk, hlk)
      %Equal.sym(U32, O.Right(x2, 7n), Wo.Kind.pair(q), shape.kind(x2, Wo.Kind.pair(q), Cd.Ptr.flags(d, u, 2n), whole.ptr.pair.shape(n, q, d, a, u, x1, x2, hx0))) : {U32.is_lt(U32.sub(_, xk), 1) == False{} : Bool}
      kind.eq.lt(Wo.Kind.pair(q), xk, Q.lt.trans(Wo.Kind.pair(q), 16, xk, kind.pair.lt16(q), Q.lt.trans(16, 63, xk, {==}, h63k)))
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +u} hx0 _:
      +h63k = label.at.gt63(n, k, xk, hlk)
      %Equal.sym(U32, O.Right(x2, 7n), 9, shape.kind(x2, 9, Cd.Ptr.flags(d, u, 2n), whole.ptr.con.shape(n, d, a, u, x1, x2, hx0))) : {U32.is_lt(U32.sub(_, xk), 1) == False{} : Bool}
      kind.eq.lt(9, xk, Q.lt.trans(9, 63, xk, {==}, h63k))
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +u} hx0 _:
      +h63k = label.at.gt63(n, k, xk, hlk)
      %Equal.sym(U32, O.Right(x2, 7n), 10, shape.kind(x2, 10, Cd.Ptr.flags(d, u, 0n), whole.ptr.fun.shape(n, d, a, u, x1, x2, hx0))) : {U32.is_lt(U32.sub(_, xk), 1) == False{} : Bool}
      kind.eq.lt(10, xk, Q.lt.trans(10, 63, xk, {==}, h63k))
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +u} hx0 _:
      +h63k = label.at.gt63(n, k, xk, hlk)
      %Equal.sym(U32, O.Right(x2, 7n), 11, shape.kind(x2, 11, Cd.Ptr.flags(d, u, 0n), whole.ptr.exp.shape(n, d, a, u, x1, x2, hx0))) : {U32.is_lt(U32.sub(_, xk), 1) == False{} : Bool}
      kind.eq.lt(11, xk, Q.lt.trans(11, 63, xk, {==}, h63k))
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +u} hx0 _:
      +h63k = label.at.gt63(n, k, xk, hlk)
      %Equal.sym(U32, O.Right(x2, 7n), 12, shape.kind(x2, 12, Cd.Ptr.flags(d, u, 0n), whole.ptr.frame.shape(n, d, a, u, x1, x2, hx0))) : {U32.is_lt(U32.sub(_, xk), 1) == False{} : Bool}
      kind.eq.lt(12, xk, Q.lt.trans(12, 63, xk, {==}, h63k))
    case Nt.Wd.lab{+j} hx0 _:
      +h63k = label.at.gt63(n, k, xk, hlk)
      %Equal.sym(U32, O.Right(x2, 7n), 5, shape.kind(x2, 5, 16, whole.lab.shape(n, j, x1, x2, hx0))) : {U32.is_lt(U32.sub(_, xk), 1) == False{} : Bool}
      kind.eq.lt(5, xk, Q.lt.trans(5, 63, xk, {==}, h63k))
    case Nt.Wd.rfl{} hx0 _:
      +h63k = label.at.gt63(n, k, xk, hlk)
      %Equal.sym(U32, O.Right(x2, 7n), 2, shape.kind(x2, 2, 16, whole.rfl.shape(n, x1, x2, hx0))) : {U32.is_lt(U32.sub(_, xk), 1) == False{} : Bool}
      kind.eq.lt(2, xk, Q.lt.trans(2, 63, xk, {==}, h63k))
    case Nt.Wd.opq{} hx0 _:
      +h63k = label.at.gt63(n, k, xk, hlk)
      %Equal.sym(U32, O.Right(x2, 7n), 3, shape.kind(x2, 3, 0, whole.opq.shape(n, x1, x2, hx0))) : {U32.is_lt(U32.sub(_, xk), 1) == False{} : Bool}
      kind.eq.lt(3, xk, Q.lt.trans(3, 63, xk, {==}, h63k))
    case Nt.Wd.nil{} hx0 _:
      +h63k = label.at.gt63(n, k, xk, hlk)
      %Equal.sym(U32, O.Right(x2, 7n), 4, shape.kind(x2, 4, 0, whole.nil.shape(n, x1, x2, hx0))) : {U32.is_lt(U32.sub(_, xk), 1) == False{} : Bool}
      kind.eq.lt(4, xk, Q.lt.trans(4, 63, xk, {==}, h63k))
    case Nt.Wd.fun{+f} hx0 _:
      +h63k = label.at.gt63(n, k, xk, hlk)
      %Equal.sym(U32, O.Right(x2, 7n), 10, shape.kind(x2, 10, 0, whole.fun.shape(n, f, x1, x2, hx0))) : {U32.is_lt(U32.sub(_, xk), 1) == False{} : Bool}
      kind.eq.lt(10, xk, Q.lt.trans(10, 63, xk, {==}, h63k))
    case Nt.Wd.exp{+f} hx0 _:
      +h63k = label.at.gt63(n, k, xk, hlk)
      %Equal.sym(U32, O.Right(x2, 7n), 11, shape.kind(x2, 11, 0, whole.exp.shape(n, f, x1, x2, hx0))) : {U32.is_lt(U32.sub(_, xk), 1) == False{} : Bool}
      kind.eq.lt(11, xk, Q.lt.trans(11, 63, xk, {==}, h63k))
    case Nt.Wd.arr{+a, +s0, +k0, +u} +hx0 _:
      +h24k = label.at.lt24(n, k, xk, hlk)
      +hc = whole.arr.lt24(n, a, s0, k0, u, x1, x2, hx0)
      +ak = U32.or(16777216, U32.from_nat(Nt.Flat.code(s0, k0)))
      %Equal.sym(U32, O.Right(x2, 7n), ak, whole.arr.kind(n, a, s0, k0, u, x1, x2, hx0)) : {U32.is_lt(U32.sub(_, xk), 1) == False{} : Bool}
      kind.eq.gt(ak, xk, Q.lt.le.trans(xk, 16777216, ak, h24k, arr.kind.ge24(U32.from_nat(Nt.Flat.code(s0, k0)), hc)))
    case Nt.Wd.none{} hx0 _:
      +h24k = label.at.lt24(n, k, xk, hlk)
      %Equal.sym(U32, O.Right(x2, 7n), 33554431, shape.kind(x2, 33554431, 127, whole.none.shape(n, x1, x2, hx0))) : {U32.is_lt(U32.sub(_, xk), 1) == False{} : Bool}
      kind.eq.gt(33554431, xk, Q.lt.trans(xk, 16777216, 33554431, h24k, {==}))
    case Nt.Wd.hdr{_, _} _ hok0:
      K.ff({TestVal(Ma.Op.kind{}, x1, x2, xk, 1) == False{} : Bool}, hok0)
    case Nt.Wd.fwd{_} _ hok0:
      K.ff({TestVal(Ma.Op.kind{}, x1, x2, xk, 1) == False{} : Bool}, hok0)
    case Nt.Wd.adr{_} _ hok0:
      K.ff({TestVal(Ma.Op.kind{}, x1, x2, xk, 1) == False{} : Bool}, hok0)
    case Nt.Wd.num{_} _ hok0:
      K.ff({TestVal(Ma.Op.kind{}, x1, x2, xk, 1) == False{} : Bool}, hok0)
    case Nt.Wd.slot{_, _} _ hok0:
      K.ff({TestVal(Ma.Op.kind{}, x1, x2, xk, 1) == False{} : Bool}, hok0)
    case Nt.Wd.raw{_} _ hok0:
      K.ff({TestVal(Ma.Op.kind{}, x1, x2, xk, 1) == False{} : Bool}, hok0)
    case Nt.Wd.flat{_, _} _ hok0:
      K.ff({TestVal(Ma.Op.kind{}, x1, x2, xk, 1) == False{} : Bool}, hok0)

def test.ok.of(ok: Bool, +r: Maybe<&2, Bool>, +b: Bool, h: {Nt.Test.run.if(ok, r) == Some{b} : Maybe<&2, Bool>}) ->
  K.P2({ok == True{} : Bool}, {r == Some{b} : Maybe<&2, Bool>}):
  match ok h:
    case True{} h0:
      ({==}, h0)
    case False{} h0:
      K.none.some(Bool, K.P2({False{} == True{} : Bool}, {r == Some{b} : Maybe<&2, Bool>}), b, h0)

def sound.ctor(+k: Re.Bs(), +n: Re.Nums, +rx: Cd.Ref, +ry: Cd.Ref, +x: Nt.Wd, +y: Nt.Wd,
  +x1: U32, +x2: U32, +y1: U32, +y2: U32, +b: Bool,
  hinj: LabelsInj(n), +hl: Re.Label(n, k), +hr: RefOk(n, rx, ry, x1, x2, y1, y2),
  hx: Re.Is(n, x, x1, x2), +hrun: {Nt.Test.run(Nt.Test.ctor{k}, x, y) == Some{b} : Maybe<&2, Bool>}) ->
  {StepsResult(n, rx, x1, x2, y1, y2, Cd.Test.steps(Nt.Test.ctor{k}, rx, ry)) == b : Bool}:
  (+xk, +hlk) = hl
  +pt = test.ok.of(Nt.Test.is_ok(Nt.Test.ctor{k}, Nt.Wd.sort(x)), Nt.Test.calc(Nt.Test.ctor{k}, x, y), b, hrun)
  +hok = K.p2.fst({Nt.Test.is_ok(Nt.Test.ctor{k}, Nt.Wd.sort(x)) == True{} : Bool}, {Nt.Test.calc(Nt.Test.ctor{k}, x, y) == Some{b} : Maybe<&2, Bool>}, pt)
  +hcalc = K.p2.snd({Nt.Test.is_ok(Nt.Test.ctor{k}, Nt.Wd.sort(x)) == True{} : Bool}, {Nt.Test.calc(Nt.Test.ctor{k}, x, y) == Some{b} : Maybe<&2, Bool>}, pt)
  +eb = K.some.inj(Bool, Nt.Label.is(Nt.Wd.label(x), k), b, hcalc)
  +hw = is.to.whole(n, x, x1, x2, Nt.Test.ctor{k}, y, b, hx, hrun)
  +es = steps.special(Nt.Special.of(k), n, rx, ry, x1, x2, y1, y2, [Cd.Step.need{Ma.Op.kind{}, rx, Cd.Label(k)}], hr)
  +ek_step : {StepsResult(n, rx, x1, x2, y1, y2, [Cd.Step.need{Ma.Op.kind{}, rx, Cd.Label(k)}]) == TestVal(Ma.Op.kind{}, x1, x2, xk, 1) : Bool} =
    Equal.trans(Bool,
      StepsResult(n, rx, x1, x2, y1, y2, [Cd.Step.need{Ma.Op.kind{}, rx, Cd.Label(k)}]),
      TestVal(Ma.Op.kind{}, x1, x2, Re.Number(n, Cd.Word32.label{k}), 1),
      TestVal(Ma.Op.kind{}, x1, x2, xk, 1),
      step1.xwk(Ma.Op.kind{}, n, rx, ry, x1, x2, y1, y2, Cd.Word32.label{k}, 1, hr),
      Equal.cong(U32, Bool, v => TestVal(Ma.Op.kind{}, x1, x2, v, 1), Re.Number(n, Cd.Word32.label{k}), xk, num.label(n, k, xk, hlk)))
  +esp = special.val.sound(Nt.Special.of(k), k, special.of.is(k), n, x, x1, x2, hw, hok)
  +ec = ctor.kind.sound(n, k, xk, x, x1, x2, hinj, hlk, hw, hok)
  %Equal.sym(Bool, StepsResult(n, rx, x1, x2, y1, y2, Cd.Test.steps(Nt.Test.ctor{k}, rx, ry)),
    SpecialVal(Nt.Special.of(k), x1, x2) || StepsResult(n, rx, x1, x2, y1, y2, [Cd.Step.need{Ma.Op.kind{}, rx, Cd.Label(k)}]), es) : {_ == b : Bool}
  %Equal.sym(Bool, StepsResult(n, rx, x1, x2, y1, y2, [Cd.Step.need{Ma.Op.kind{}, rx, Cd.Label(k)}]), TestVal(Ma.Op.kind{}, x1, x2, xk, 1), ek_step) :
    {(SpecialVal(Nt.Special.of(k), x1, x2) || _) == b : Bool}
  %Equal.sym(Bool, SpecialVal(Nt.Special.of(k), x1, x2), SpecialMatch(x, k), esp) : {(_ || TestVal(Ma.Op.kind{}, x1, x2, xk, 1)) == b : Bool}
  Equal.trans(Bool, SpecialMatch(x, k) || TestVal(Ma.Op.kind{}, x1, x2, xk, 1), Nt.Label.is(Nt.Wd.label(x), k), b, ec, eb)

# Helpers for Count.is and Cell.is (Test.count and Test.exact)
# ------------------------------------------------------------

def never.false(+x1: U32, +x2: U32) -> {TestVal(Ma.Op.lt{}, x1, x2, 0, 0) == False{} : Bool}:
  %Equal.sym(Bool, U32.is_lt(x2, 0), False{}, u32.lt.zero(x2)) : {(_ || (U32.is_eq(x2, 0) && U32.is_lt(x1, 0))) == False{} : Bool}
  %Equal.sym(Bool, U32.is_lt(x1, 0), False{}, u32.lt.zero(x1)) : {(U32.is_eq(x2, 0) && _) == False{} : Bool}
  K.and.f(U32.is_eq(x2, 0))

def nat.nlt.le(a: Nat, b: Nat, h: {Nat.is_lt(a, b) == False{} : Bool}) -> {Nat.is_le(b, a) == True{} : Bool}:
  match a b h:
    case 0n 0n _:
      {==}
    case 0n 1n+_ h0:
      K.ft({False{} == True{} : Bool}, h0)
    case 1n+_ 0n _:
      {==}
    case 1n+p 1n+q h0:
      nat.nlt.le(p, q, h0)

def nat.ge16.ne(+p: Nat, +c: Nat, hp: {Nat.is_lt(p, 15n) == False{} : Bool}, hc: {Nat.is_lt(c, 16n) == True{} : Bool}) ->
  {Nat.is_eq(1n+p, c) == False{} : Bool}:
  +hle : {Nat.is_le(16n, 1n+p) == True{} : Bool} = nat.nlt.le(p, 15n, hp)
  Equal.trans(Bool, Nat.is_eq(1n+p, c), Nat.is_eq(c, 1n+p), False{},
    Q.neq.sym(1n+p, c), K.lt.ne(c, 1n+p, K.lt.le.lt(c, 16n, 1n+p, hc, hle)))

def or32.fits7(+p: Nat, +hp: {Nat.is_lt(p, 16n) == True{} : Bool}) ->
  {N.fits(7n, U32.to_nat(U32.or(32, U32.from_nat(p)))) == True{} : Bool}:
  +hp4 = nat.lt16.fits(p, hp)
  +wp = N.from(4n, p)
  %Equal.sym(U32, U32.from_nat(p), U32{Pad4(wp)}, u32.pad4(p, hp4)) : {N.fits(7n, U32.to_nat(U32.or(32, _))) == True{} : Bool}
  %Equal.sym(U32, U32.or(32, U32{Pad4(wp)}), U32{Pad7(Flags7(wp, False{}, False{}))}, or32.pad4(wp)) : {N.fits(7n, U32.to_nat(_)) == True{} : Bool}
  pad7.fits(Flags7(wp, False{}, False{}))

def and.mask25(+k: U32, +hk: {N.fits(25n, U32.to_nat(k)) == True{} : Bool}) -> {U32.and(k, 33554431) == k : U32}:
  +wk = N.from(25n, U32.to_nat(k))
  %Equal.sym(U32, k, U32{Pad25(wk)}, u32.pad25(k, hk)) : {U32.and(_, 33554431) == _ : U32}
  Equal.trans(U32, U32.and(U32{Pad25(wk)}, U32{Pad25(W.ones(25n))}), U32{Pad25(Word.and(25n, wk, W.ones(25n)))}, U32{Pad25(wk)},
    and.pad25(wk, W.ones(25n)), Equal.cong(Word(25n), U32, v => U32{Pad25(v)}, Word.and(25n, wk, W.ones(25n)), wk, W.and.ones(25n, wk)))

def and.mask47.fits(+f: U32, +hf: {N.fits(7n, U32.to_nat(f)) == True{} : Bool}) ->
  {N.fits(7n, U32.to_nat(U32.and(f, 47))) == True{} : Bool}:
  +wf = N.from(7n, U32.to_nat(f))
  +m47 : Word(7n) = WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WNil{}}}}}}}}
  %Equal.sym(U32, f, U32{Pad7(wf)}, u32.pad7(f, hf)) : {N.fits(7n, U32.to_nat(U32.and(_, 47))) == True{} : Bool}
  %Equal.sym(U32, U32.and(U32{Pad7(wf)}, U32{Pad7(m47)}), U32{Pad7(Word.and(7n, wf, m47))}, and.pad7(wf, m47)) : {N.fits(7n, U32.to_nat(_)) == True{} : Bool}
  pad7.fits(Word.and(7n, wf, m47))

# Soundness for Test.count
# ------------------------

def CountVal(m: Nat, +x1: U32, +x2: U32) -> Bool:
  match m:
    case 0n:
      TestVal(Ma.Op.high{}, x1, x2, 63, 16)
    case 1n++p:
      Bool.pick(Bool, Nat.is_lt(p, 15n), TestVal(Ma.Op.high{}, x1, x2, 47, U32.or(32, U32.from_nat(1n+p))), TestVal(Ma.Op.lt{}, x1, x2, 0, 0))

def steps.count.succ(lt: Bool, +p: Nat, +n: Re.Nums, +rx: Cd.Ref, +ry: Cd.Ref, +x1: U32, +x2: U32, +y1: U32, +y2: U32,
  +hr: RefOk(n, rx, ry, x1, x2, y1, y2)) ->
  {StepsResult(n, rx, x1, x2, y1, y2, Bool.pick(List<&2, Cd.Step>, lt, [Cd.Step.need{Ma.Op.high{}, rx, Cd.Const(47, U32.or(32, U32.from_nat(1n+p)))}], Cd.Never(rx))) ==
   Bool.pick(Bool, lt, TestVal(Ma.Op.high{}, x1, x2, 47, U32.or(32, U32.from_nat(1n+p))), TestVal(Ma.Op.lt{}, x1, x2, 0, 0)) : Bool}:
  match lt:
    case True{}:
      step1.xkk(Ma.Op.high{}, n, rx, ry, x1, x2, y1, y2, 47, U32.or(32, U32.from_nat(1n+p)), hr)
    case False{}:
      step1.xkk(Ma.Op.lt{}, n, rx, ry, x1, x2, y1, y2, 0, 0, hr)

def steps.count(m: Nat, +n: Re.Nums, +rx: Cd.Ref, +ry: Cd.Ref, +x1: U32, +x2: U32, +y1: U32, +y2: U32,
  +hr: RefOk(n, rx, ry, x1, x2, y1, y2)) ->
  {StepsResult(n, rx, x1, x2, y1, y2, Cd.Count.is(m, rx)) == CountVal(m, x1, x2) : Bool}:
  match m:
    case 0n:
      step1.xkk(Ma.Op.high{}, n, rx, ry, x1, x2, y1, y2, 63, 16, hr)
    case 1n++p:
      steps.count.succ(Nat.is_lt(p, 15n), p, n, rx, ry, x1, x2, y1, y2, hr)

def FieldsVal(s: Nt.Special, +m: Nat, +x1: U32, +x2: U32) -> Bool:
  match s:
    case Nt.Special.none{}:
      CountVal(m, x1, x2)
    case +s0:
      Bool.pick(Bool, Nat.is_eq(Cd.Special.count(s0), m),
        TestVal(Ma.Op.kind{}, x1, x2, 0, 64) || CountVal(m, x1, x2),
        Bool.not(TestVal(Ma.Op.kind{}, x1, x2, 0, 64)) && CountVal(m, x1, x2))

def steps.fields.special(eq: Bool, +m: Nat, +n: Re.Nums, +rx: Cd.Ref, +ry: Cd.Ref, +x1: U32, +x2: U32, +y1: U32, +y2: U32,
  +hr: RefOk(n, rx, ry, x1, x2, y1, y2)) ->
  {StepsResult(n, rx, x1, x2, y1, y2,
    Con{Bool.pick(Cd.Step, eq, Cd.Step.hit{Ma.Op.kind{}, rx, Cd.Packed()}, Cd.Step.need{Ma.Op.no{Ma.Op.kind{}}, rx, Cd.Packed()}), Cd.Count.is(m, rx)}) ==
   Bool.pick(Bool, eq, TestVal(Ma.Op.kind{}, x1, x2, 0, 64) || CountVal(m, x1, x2), Bool.not(TestVal(Ma.Op.kind{}, x1, x2, 0, 64)) && CountVal(m, x1, x2)) : Bool}:
  match eq:
    case True{}:
      +ev = val.xkk(Ma.Op.kind{}, n, rx, ry, x1, x2, y1, y2, 0, 64, hr)
      +ec = steps.count(m, n, rx, ry, x1, x2, y1, y2, hr)
      %Equal.sym(Bool, TestVal(Ma.Op.kind{}, Ref.lo(n, rx, x1, y1, rx), Ref.hi(n, rx, x2, y2, rx), Re.Number(n, Cd.Word32.k{0}), Re.Number(n, Cd.Word32.k{64})), TestVal(Ma.Op.kind{}, x1, x2, 0, 64), ev) :
        {(_ || StepsResult(n, rx, x1, x2, y1, y2, Cd.Count.is(m, rx))) == (TestVal(Ma.Op.kind{}, x1, x2, 0, 64) || CountVal(m, x1, x2)) : Bool}
      Equal.cong(Bool, Bool, c => TestVal(Ma.Op.kind{}, x1, x2, 0, 64) || c, StepsResult(n, rx, x1, x2, y1, y2, Cd.Count.is(m, rx)), CountVal(m, x1, x2), ec)
    case False{}:
      +ev = val.xkk(Ma.Op.kind{}, n, rx, ry, x1, x2, y1, y2, 0, 64, hr)
      +ec = steps.count(m, n, rx, ry, x1, x2, y1, y2, hr)
      %Equal.sym(Bool, TestVal(Ma.Op.kind{}, Ref.lo(n, rx, x1, y1, rx), Ref.hi(n, rx, x2, y2, rx), Re.Number(n, Cd.Word32.k{0}), Re.Number(n, Cd.Word32.k{64})), TestVal(Ma.Op.kind{}, x1, x2, 0, 64), ev) :
        {(Bool.not(_) && StepsResult(n, rx, x1, x2, y1, y2, Cd.Count.is(m, rx))) == (Bool.not(TestVal(Ma.Op.kind{}, x1, x2, 0, 64)) && CountVal(m, x1, x2)) : Bool}
      Equal.cong(Bool, Bool, c => Bool.not(TestVal(Ma.Op.kind{}, x1, x2, 0, 64)) && c, StepsResult(n, rx, x1, x2, y1, y2, Cd.Count.is(m, rx)), CountVal(m, x1, x2), ec)

def steps.fields(s: Nt.Special, +m: Nat, +n: Re.Nums, +rx: Cd.Ref, +ry: Cd.Ref, +x1: U32, +x2: U32, +y1: U32, +y2: U32,
  +hr: RefOk(n, rx, ry, x1, x2, y1, y2)) ->
  {StepsResult(n, rx, x1, x2, y1, y2, Cd.Fields.is(s, m, rx)) == FieldsVal(s, m, x1, x2) : Bool}:
  match s:
    case Nt.Special.none{}:
      steps.count(m, n, rx, ry, x1, x2, y1, y2, hr)
    case Nt.Special.zero{}:
      steps.fields.special(Nat.is_eq(0n, m), m, n, rx, ry, x1, x2, y1, y2, hr)
    case Nt.Special.succ{}:
      steps.fields.special(Nat.is_eq(1n, m), m, n, rx, ry, x1, x2, y1, y2, hr)
    case Nt.Special.wnil{}:
      steps.fields.special(Nat.is_eq(0n, m), m, n, rx, ry, x1, x2, y1, y2, hr)
    case Nt.Special.wcon{}:
      steps.fields.special(Nat.is_eq(2n, m), m, n, rx, ry, x1, x2, y1, y2, hr)
    case Nt.Special.u32{}:
      steps.fields.special(Nat.is_eq(1n, m), m, n, rx, ry, x1, x2, y1, y2, hr)

def fields.ge64.pick(eq: Bool, +c: Bool) ->
  {Bool.pick(Bool, eq, False{} || c, True{} && c) == c : Bool}:
  match eq:
    case True{}:
      {==}
    case False{}:
      {==}

def packed.ge64(+x1: U32, +x2: U32, +hk: {U32.is_le(64, O.Right(x2, 7n)) == True{} : Bool}) ->
  {TestVal(Ma.Op.kind{}, x1, x2, 0, 64) == False{} : Bool}:
  %Equal.sym(U32, U32.sub(O.Right(x2, 7n), 0), O.Right(x2, 7n), H.u32.sub.zero(O.Right(x2, 7n))) : {U32.is_lt(_, 64) == False{} : Bool}
  Q.le.not(64, O.Right(x2, 7n), hk)

def fields.ge64(s: Nt.Special, +m: Nat, +x1: U32, +x2: U32, +hk: {U32.is_le(64, O.Right(x2, 7n)) == True{} : Bool}) ->
  {FieldsVal(s, m, x1, x2) == CountVal(m, x1, x2) : Bool}:
  match s:
    case Nt.Special.none{}:
      {==}
    case Nt.Special.zero{}:
      %Equal.sym(Bool, TestVal(Ma.Op.kind{}, x1, x2, 0, 64), False{}, packed.ge64(x1, x2, hk)) :
        {Bool.pick(Bool, Nat.is_eq(0n, m), _ || CountVal(m, x1, x2), Bool.not(_) && CountVal(m, x1, x2)) == CountVal(m, x1, x2) : Bool}
      fields.ge64.pick(Nat.is_eq(0n, m), CountVal(m, x1, x2))
    case Nt.Special.succ{}:
      %Equal.sym(Bool, TestVal(Ma.Op.kind{}, x1, x2, 0, 64), False{}, packed.ge64(x1, x2, hk)) :
        {Bool.pick(Bool, Nat.is_eq(1n, m), _ || CountVal(m, x1, x2), Bool.not(_) && CountVal(m, x1, x2)) == CountVal(m, x1, x2) : Bool}
      fields.ge64.pick(Nat.is_eq(1n, m), CountVal(m, x1, x2))
    case Nt.Special.wnil{}:
      %Equal.sym(Bool, TestVal(Ma.Op.kind{}, x1, x2, 0, 64), False{}, packed.ge64(x1, x2, hk)) :
        {Bool.pick(Bool, Nat.is_eq(0n, m), _ || CountVal(m, x1, x2), Bool.not(_) && CountVal(m, x1, x2)) == CountVal(m, x1, x2) : Bool}
      fields.ge64.pick(Nat.is_eq(0n, m), CountVal(m, x1, x2))
    case Nt.Special.wcon{}:
      %Equal.sym(Bool, TestVal(Ma.Op.kind{}, x1, x2, 0, 64), False{}, packed.ge64(x1, x2, hk)) :
        {Bool.pick(Bool, Nat.is_eq(2n, m), _ || CountVal(m, x1, x2), Bool.not(_) && CountVal(m, x1, x2)) == CountVal(m, x1, x2) : Bool}
      fields.ge64.pick(Nat.is_eq(2n, m), CountVal(m, x1, x2))
    case Nt.Special.u32{}:
      %Equal.sym(Bool, TestVal(Ma.Op.kind{}, x1, x2, 0, 64), False{}, packed.ge64(x1, x2, hk)) :
        {Bool.pick(Bool, Nat.is_eq(1n, m), _ || CountVal(m, x1, x2), Bool.not(_) && CountVal(m, x1, x2)) == CountVal(m, x1, x2) : Bool}
      fields.ge64.pick(Nat.is_eq(1n, m), CountVal(m, x1, x2))

def fields.lt64.pick(eq: Bool, +c: Bool) ->
  {Bool.pick(Bool, eq, True{} || c, False{} && c) == eq : Bool}:
  match eq:
    case True{}:
      {==}
    case False{}:
      {==}

def packed.lt64(+x1: U32, +x2: U32, +hk: {U32.is_lt(O.Right(x2, 7n), 64) == True{} : Bool}) ->
  {TestVal(Ma.Op.kind{}, x1, x2, 0, 64) == True{} : Bool}:
  %Equal.sym(U32, U32.sub(O.Right(x2, 7n), 0), O.Right(x2, 7n), H.u32.sub.zero(O.Right(x2, 7n))) : {U32.is_lt(_, 64) == True{} : Bool}
  hk

def count.ptr.succ(lt: Bool, +p: Nat, +c: Nat, +d: Bool, +u: Bool, +xj: U32, +x1: U32, +x2: U32,
  +hc16: {Nat.is_lt(c, 16n) == True{} : Bool},
  +hs: HiShape(x2, xj, Cd.Ptr.flags(d, u, c)),
  +elt: {Nat.is_lt(p, 15n) == lt : Bool}) ->
  {Bool.pick(Bool, lt, TestVal(Ma.Op.high{}, x1, x2, 47, U32.or(32, U32.from_nat(1n+p))), TestVal(Ma.Op.lt{}, x1, x2, 0, 0)) == Nat.is_eq(1n+p, c) : Bool}:
  match lt elt:
    case True{} elt0:
      %Equal.sym(U32, U32.and(x2, 47), U32.and(Cd.Ptr.flags(d, u, c), 47), shape.and.flags(x2, xj, Cd.Ptr.flags(d, u, c), 47, hs, {==})) :
        {U32.is_eq(_, U32.or(32, U32.from_nat(1n+p))) == Nat.is_eq(1n+p, c) : Bool}
      %Equal.sym(U32, U32.and(Cd.Ptr.flags(d, u, c), 47), U32.or(32, U32.from_nat(c)), ptr.flags.and47(d, u, c, hc16)) :
        {U32.is_eq(_, U32.or(32, U32.from_nat(1n+p))) == Nat.is_eq(1n+p, c) : Bool}
      Equal.trans(Bool, U32.is_eq(U32.or(32, U32.from_nat(c)), U32.or(32, U32.from_nat(1n+p))), Nat.is_eq(c, 1n+p), Nat.is_eq(1n+p, c),
        or32.eq(c, 1n+p, hc16, elt0), Q.neq.sym(c, 1n+p))
    case False{} elt0:
      Equal.trans(Bool, TestVal(Ma.Op.lt{}, x1, x2, 0, 0), False{}, Nat.is_eq(1n+p, c),
        never.false(x1, x2), Equal.sym(Bool, Nat.is_eq(1n+p, c), False{}, nat.ge16.ne(p, c, elt0, hc16)))

def count.ptr(m: Nat, +c: Nat, +d: Bool, +u: Bool, +xj: U32, +x1: U32, +x2: U32,
  +hc0: {Nat.is_lt(0n, c) == True{} : Bool}, +hc16: {Nat.is_lt(c, 16n) == True{} : Bool},
  +hs: HiShape(x2, xj, Cd.Ptr.flags(d, u, c))) ->
  {CountVal(m, x1, x2) == Nat.is_eq(m, c) : Bool}:
  match m:
    case 0n:
      %Equal.sym(U32, U32.and(x2, 63), U32.and(Cd.Ptr.flags(d, u, c), 63), shape.and.flags(x2, xj, Cd.Ptr.flags(d, u, c), 63, hs, {==})) :
        {U32.is_eq(_, 16) == Nat.is_eq(0n, c) : Bool}
      Equal.trans(Bool, U32.is_eq(U32.and(Cd.Ptr.flags(d, u, c), 63), 16), False{}, Nat.is_eq(0n, c),
        ptr.flags.and63.ne16(d, u, c, hc16), Equal.sym(Bool, Nat.is_eq(0n, c), False{}, K.lt.ne(0n, c, hc0)))
    case 1n++p:
      count.ptr.succ(Nat.is_lt(p, 15n), p, c, d, u, xj, x1, x2, hc16, hs, {==})

def count.ctor.succ(lt: Bool, +p: Nat, +xj: U32, +x1: U32, +x2: U32,
  +hs: HiShape(x2, xj, 16), +elt: {Nat.is_lt(p, 15n) == lt : Bool}) ->
  {Bool.pick(Bool, lt, TestVal(Ma.Op.high{}, x1, x2, 47, U32.or(32, U32.from_nat(1n+p))), TestVal(Ma.Op.lt{}, x1, x2, 0, 0)) == False{} : Bool}:
  match lt elt:
    case True{} elt0:
      %Equal.sym(U32, U32.and(x2, 47), 0, shape.and.flags(x2, xj, 16, 47, hs, {==})) :
        {U32.is_eq(_, U32.or(32, U32.from_nat(1n+p))) == False{} : Bool}
      or32.ne0(1n+p, elt0)
    case False{} _:
      never.false(x1, x2)

def count.ctor(m: Nat, +xj: U32, +x1: U32, +x2: U32, +hs: HiShape(x2, xj, 16)) ->
  {CountVal(m, x1, x2) == Nat.is_eq(m, 0n) : Bool}:
  match m:
    case 0n:
      %Equal.sym(U32, U32.and(x2, 63), 16, shape.and.flags(x2, xj, 16, 63, hs, {==})) : {U32.is_eq(_, 16) == True{} : Bool}
      {==}
    case 1n++p:
      count.ctor.succ(Nat.is_lt(p, 15n), p, xj, x1, x2, hs, {==})

def count.odd.succ(lt: Bool, +p: Nat, +xj: U32, +x1: U32, +x2: U32,
  +hs: HiShape(x2, xj, 0), +elt: {Nat.is_lt(p, 15n) == lt : Bool}) ->
  {Bool.pick(Bool, lt, TestVal(Ma.Op.high{}, x1, x2, 47, U32.or(32, U32.from_nat(1n+p))), TestVal(Ma.Op.lt{}, x1, x2, 0, 0)) == False{} : Bool}:
  match lt elt:
    case True{} elt0:
      %Equal.sym(U32, U32.and(x2, 47), 0, shape.and.flags(x2, xj, 0, 47, hs, {==})) :
        {U32.is_eq(_, U32.or(32, U32.from_nat(1n+p))) == False{} : Bool}
      or32.ne0(1n+p, elt0)
    case False{} _:
      never.false(x1, x2)

def count.odd(m: Nat, +xj: U32, +x1: U32, +x2: U32, +hs: HiShape(x2, xj, 0)) ->
  {CountVal(m, x1, x2) == False{} : Bool}:
  match m:
    case 0n:
      %Equal.sym(U32, U32.and(x2, 63), 0, shape.and.flags(x2, xj, 0, 63, hs, {==})) : {U32.is_eq(_, 16) == False{} : Bool}
      {==}
    case 1n++p:
      count.odd.succ(Nat.is_lt(p, 15n), p, xj, x1, x2, hs, {==})

def count.if.of(ok: Bool, +m: Nat, +c: Nat, +b: Bool, h: {Nt.Test.count.if(ok, m, c) == Some{b} : Maybe<&2, Bool>}) ->
  K.P2({ok == True{} : Bool}, {Nat.is_eq(m, c) == b : Bool}):
  match ok h:
    case True{} h0:
      ({==}, K.some.inj(Bool, Nat.is_eq(m, c), b, h0))
    case False{} h0:
      K.none.some(Bool, K.P2({False{} == True{} : Bool}, {Nat.is_eq(m, c) == b : Bool}), b, h0)

def count.special.eq(+c: Nat, +m: Nat, +x1: U32, +x2: U32, +b: Bool,
  +hk: {U32.is_lt(O.Right(x2, 7n), 64) == True{} : Bool}, +eb: {Nat.is_eq(m, c) == b : Bool}) ->
  {Bool.pick(Bool, Nat.is_eq(c, m), TestVal(Ma.Op.kind{}, x1, x2, 0, 64) || CountVal(m, x1, x2), Bool.not(TestVal(Ma.Op.kind{}, x1, x2, 0, 64)) && CountVal(m, x1, x2)) == b : Bool}:
  %Equal.sym(Bool, TestVal(Ma.Op.kind{}, x1, x2, 0, 64), True{}, packed.lt64(x1, x2, hk)) :
    {Bool.pick(Bool, Nat.is_eq(c, m), _ || CountVal(m, x1, x2), Bool.not(_) && CountVal(m, x1, x2)) == b : Bool}
  Equal.trans(Bool, Bool.pick(Bool, Nat.is_eq(c, m), True{} || CountVal(m, x1, x2), False{} && CountVal(m, x1, x2)), Nat.is_eq(c, m), b,
    fields.lt64.pick(Nat.is_eq(c, m), CountVal(m, x1, x2)),
    Equal.trans(Bool, Nat.is_eq(c, m), Nat.is_eq(m, c), b, Q.neq.sym(c, m), eb))

def sound.count.of(+k: Re.Bs(), +m: Nat, +n: Re.Nums, x: Nt.Wd, +y: Nt.Wd, +x1: U32, +x2: U32, +b: Bool,
  hx: Re.Is(n, x, x1, x2), hrun: {Nt.Test.run(Nt.Test.count{k, m}, x, y) == Some{b} : Maybe<&2, Bool>}) ->
  {FieldsVal(Nt.Special.of(k), m, x1, x2) == b : Bool}:
  match x hx hrun:
    case Nt.Wd.odd{+j} +hx0 hr:
      +h63 = label.at.gt63(n, j, O.Right(x2, 7n), whole.odd.label(n, j, x1, x2, hx0))
      +hs = whole.odd.shape(n, j, x1, x2, hx0)
      Equal.trans(Bool, FieldsVal(Nt.Special.of(k), m, x1, x2), CountVal(m, x1, x2), b,
        fields.ge64(Nt.Special.of(k), m, x1, x2, label.ge64(O.Right(x2, 7n), h63)),
        Equal.trans(Bool, CountVal(m, x1, x2), False{}, b, count.odd(m, O.Right(x2, 7n), x1, x2, hs), K.some.inj(Bool, False{}, b, hr)))
    case Nt.Wd.ptr{Nt.Cell.ctor{+j, +c}, +d, +a, +u} +hx0 hr:
      +h63 = label.at.gt63(n, j, O.Right(x2, 7n), whole.ptr.ctor.label(n, j, c, d, a, u, x1, x2, hx0))
      +hc0 = whole.ptr.ctor.gt0(n, j, c, d, a, u, x1, x2, hx0)
      +hc16 = whole.ptr.ctor.lt16(n, j, c, d, a, u, x1, x2, hx0)
      +hs = whole.ptr.ctor.shape(n, j, c, d, a, u, x1, x2, hx0)
      +eb = K.p2.snd({Sd.Name.is_eq(j, k) == True{} : Bool}, {Nat.is_eq(m, c) == b : Bool}, count.if.of(Sd.Name.is_eq(j, k), m, c, b, hr))
      Equal.trans(Bool, FieldsVal(Nt.Special.of(k), m, x1, x2), CountVal(m, x1, x2), b,
        fields.ge64(Nt.Special.of(k), m, x1, x2, label.ge64(O.Right(x2, 7n), h63)),
        Equal.trans(Bool, CountVal(m, x1, x2), Nat.is_eq(m, c), b, count.ptr(m, c, d, u, O.Right(x2, 7n), x1, x2, hc0, hc16, hs), eb))
    case Nt.Wd.ctor{+j} +hx0 hr:
      +h63 = label.at.gt63(n, j, O.Right(x2, 7n), whole.ctor.label(n, j, x1, x2, hx0))
      +hs = whole.ctor.shape(n, j, x1, x2, hx0)
      +eb = K.p2.snd({Sd.Name.is_eq(j, k) == True{} : Bool}, {Nat.is_eq(m, 0n) == b : Bool}, count.if.of(Sd.Name.is_eq(j, k), m, 0n, b, hr))
      Equal.trans(Bool, FieldsVal(Nt.Special.of(k), m, x1, x2), CountVal(m, x1, x2), b,
        fields.ge64(Nt.Special.of(k), m, x1, x2, label.ge64(O.Right(x2, 7n), h63)),
        Equal.trans(Bool, CountVal(m, x1, x2), Nat.is_eq(m, 0n), b, count.ctor(m, O.Right(x2, 7n), x1, x2, hs), eb))
    case Nt.Wd.nat{0n} hx0 hr:
      +pc = count.if.of(Sd.Name.is_eq(Nt.Name.zero(), k), m, 0n, b, hr)
      +eok = K.p2.fst({Sd.Name.is_eq(Nt.Name.zero(), k) == True{} : Bool}, {Nat.is_eq(m, 0n) == b : Bool}, pc)
      +eb = K.p2.snd({Sd.Name.is_eq(Nt.Name.zero(), k) == True{} : Bool}, {Nat.is_eq(m, 0n) == b : Bool}, pc)
      +ek = Nmp.name.eq(Nt.Name.zero(), k, eok)
      +hk : {U32.is_lt(O.Right(x2, 7n), 64) == True{} : Bool} =
        (%Equal.sym(U32, O.Right(x2, 7n), 16, shape.kind(x2, 16, 16, whole.nat.shape(n, 0n, x1, x2, hx0))) : {U32.is_lt(_, 64) == True{} : Bool}; {==})
      %ek : {FieldsVal(Nt.Special.of(_), m, x1, x2) == b : Bool}
      count.special.eq(0n, m, x1, x2, b, hk, eb)
    case Nt.Wd.nat{1n++q} hx0 hr:
      +pc = count.if.of(Sd.Name.is_eq(Nt.Name.succ(), k), m, 1n, b, hr)
      +eok = K.p2.fst({Sd.Name.is_eq(Nt.Name.succ(), k) == True{} : Bool}, {Nat.is_eq(m, 1n) == b : Bool}, pc)
      +eb = K.p2.snd({Sd.Name.is_eq(Nt.Name.succ(), k) == True{} : Bool}, {Nat.is_eq(m, 1n) == b : Bool}, pc)
      +ek = Nmp.name.eq(Nt.Name.succ(), k, eok)
      +hk : {U32.is_lt(O.Right(x2, 7n), 64) == True{} : Bool} =
        (%Equal.sym(U32, O.Right(x2, 7n), 16, shape.kind(x2, 16, 16, whole.nat.shape(n, 1n+q, x1, x2, hx0))) : {U32.is_lt(_, 64) == True{} : Bool}; {==})
      %ek : {FieldsVal(Nt.Special.of(_), m, x1, x2) == b : Bool}
      count.special.eq(1n, m, x1, x2, b, hk, eb)
    case Nt.Wd.word{0n, +w0} hx0 hr:
      +pc = count.if.of(Sd.Name.is_eq(Pg.Program.name.wnil(), k), m, 0n, b, hr)
      +eok = K.p2.fst({Sd.Name.is_eq(Pg.Program.name.wnil(), k) == True{} : Bool}, {Nat.is_eq(m, 0n) == b : Bool}, pc)
      +eb = K.p2.snd({Sd.Name.is_eq(Pg.Program.name.wnil(), k) == True{} : Bool}, {Nat.is_eq(m, 0n) == b : Bool}, pc)
      +ek = Nmp.name.eq(Pg.Program.name.wnil(), k, eok)
      +hk : {U32.is_lt(O.Right(x2, 7n), 64) == True{} : Bool} =
        (%Equal.sym(U32, O.Right(x2, 7n), 18, whole.word.kind(n, 0n, w0, x1, x2, hx0)) : {U32.is_lt(_, 64) == True{} : Bool}; {==})
      %ek : {FieldsVal(Nt.Special.of(_), m, x1, x2) == b : Bool}
      count.special.eq(0n, m, x1, x2, b, hk, eb)
    case Nt.Wd.word{1n++q, +w0} +hx0 hr:
      +pc = count.if.of(Sd.Name.is_eq(Pg.Program.name.wcon(), k), m, 2n, b, hr)
      +eok = K.p2.fst({Sd.Name.is_eq(Pg.Program.name.wcon(), k) == True{} : Bool}, {Nat.is_eq(m, 2n) == b : Bool}, pc)
      +eb = K.p2.snd({Sd.Name.is_eq(Pg.Program.name.wcon(), k) == True{} : Bool}, {Nat.is_eq(m, 2n) == b : Bool}, pc)
      +ek = Nmp.name.eq(Pg.Program.name.wcon(), k, eok)
      +hq = whole.word.le(n, 1n+q, w0, x1, x2, hx0)
      +hk : {U32.is_lt(O.Right(x2, 7n), 64) == True{} : Bool} =
        (%Equal.sym(U32, O.Right(x2, 7n), Wo.Kind.word(1n+q), whole.word.kind(n, 1n+q, w0, x1, x2, hx0)) : {U32.is_lt(_, 64) == True{} : Bool}; word.kind.lt64(1n+q, hq))
      %ek : {FieldsVal(Nt.Special.of(_), m, x1, x2) == b : Bool}
      count.special.eq(2n, m, x1, x2, b, hk, eb)
    case Nt.Wd.u32{+w0} hx0 hr:
      +pc = count.if.of(Sd.Name.is_eq(Nt.Name.u32(), k), m, 1n, b, hr)
      +eok = K.p2.fst({Sd.Name.is_eq(Nt.Name.u32(), k) == True{} : Bool}, {Nat.is_eq(m, 1n) == b : Bool}, pc)
      +eb = K.p2.snd({Sd.Name.is_eq(Nt.Name.u32(), k) == True{} : Bool}, {Nat.is_eq(m, 1n) == b : Bool}, pc)
      +ek = Nmp.name.eq(Nt.Name.u32(), k, eok)
      +hk : {U32.is_lt(O.Right(x2, 7n), 64) == True{} : Bool} =
        (%Equal.sym(U32, O.Right(x2, 7n), 17, shape.kind(x2, 17, 16, whole.u32.shape(n, w0, x1, x2, hx0))) : {U32.is_lt(_, 64) == True{} : Bool}; {==})
      %ek : {FieldsVal(Nt.Special.of(_), m, x1, x2) == b : Bool}
      count.special.eq(1n, m, x1, x2, b, hk, eb)
    case Nt.Wd.ptr{Nt.Cell.pair{_}, _, _, _} _ hr:
      K.none.some(Bool, {FieldsVal(Nt.Special.of(k), m, x1, x2) == b : Bool}, b, hr)
    case Nt.Wd.ptr{Nt.Cell.con{}, _, _, _} _ hr:
      K.none.some(Bool, {FieldsVal(Nt.Special.of(k), m, x1, x2) == b : Bool}, b, hr)
    case Nt.Wd.ptr{Nt.Cell.fun{}, _, _, _} _ hr:
      K.none.some(Bool, {FieldsVal(Nt.Special.of(k), m, x1, x2) == b : Bool}, b, hr)
    case Nt.Wd.ptr{Nt.Cell.exp{}, _, _, _} _ hr:
      K.none.some(Bool, {FieldsVal(Nt.Special.of(k), m, x1, x2) == b : Bool}, b, hr)
    case Nt.Wd.ptr{Nt.Cell.frame{}, _, _, _} _ hr:
      K.none.some(Bool, {FieldsVal(Nt.Special.of(k), m, x1, x2) == b : Bool}, b, hr)
    case Nt.Wd.lab{_} _ hr:
      K.none.some(Bool, {FieldsVal(Nt.Special.of(k), m, x1, x2) == b : Bool}, b, hr)
    case Nt.Wd.rfl{} _ hr:
      K.none.some(Bool, {FieldsVal(Nt.Special.of(k), m, x1, x2) == b : Bool}, b, hr)
    case Nt.Wd.opq{} _ hr:
      K.none.some(Bool, {FieldsVal(Nt.Special.of(k), m, x1, x2) == b : Bool}, b, hr)
    case Nt.Wd.nil{} _ hr:
      K.none.some(Bool, {FieldsVal(Nt.Special.of(k), m, x1, x2) == b : Bool}, b, hr)
    case Nt.Wd.fun{_} _ hr:
      K.none.some(Bool, {FieldsVal(Nt.Special.of(k), m, x1, x2) == b : Bool}, b, hr)
    case Nt.Wd.exp{_} _ hr:
      K.none.some(Bool, {FieldsVal(Nt.Special.of(k), m, x1, x2) == b : Bool}, b, hr)
    case Nt.Wd.arr{_, _, _, _} _ hr:
      K.none.some(Bool, {FieldsVal(Nt.Special.of(k), m, x1, x2) == b : Bool}, b, hr)
    case Nt.Wd.none{} _ hr:
      K.none.some(Bool, {FieldsVal(Nt.Special.of(k), m, x1, x2) == b : Bool}, b, hr)
    case Nt.Wd.hdr{_, _} _ hr:
      K.none.some(Bool, {FieldsVal(Nt.Special.of(k), m, x1, x2) == b : Bool}, b, hr)
    case Nt.Wd.fwd{_} _ hr:
      K.none.some(Bool, {FieldsVal(Nt.Special.of(k), m, x1, x2) == b : Bool}, b, hr)
    case Nt.Wd.adr{_} _ hr:
      K.none.some(Bool, {FieldsVal(Nt.Special.of(k), m, x1, x2) == b : Bool}, b, hr)
    case Nt.Wd.num{_} _ hr:
      K.none.some(Bool, {FieldsVal(Nt.Special.of(k), m, x1, x2) == b : Bool}, b, hr)
    case Nt.Wd.slot{_, _} _ hr:
      K.none.some(Bool, {FieldsVal(Nt.Special.of(k), m, x1, x2) == b : Bool}, b, hr)
    case Nt.Wd.raw{_} _ hr:
      K.none.some(Bool, {FieldsVal(Nt.Special.of(k), m, x1, x2) == b : Bool}, b, hr)
    case Nt.Wd.flat{_, _} _ hr:
      K.none.some(Bool, {FieldsVal(Nt.Special.of(k), m, x1, x2) == b : Bool}, b, hr)

def sound.count(+k: Re.Bs(), +m: Nat, +n: Re.Nums, +rx: Cd.Ref, +ry: Cd.Ref, +x: Nt.Wd, +y: Nt.Wd,
  +x1: U32, +x2: U32, +y1: U32, +y2: U32, +b: Bool,
  +hr: RefOk(n, rx, ry, x1, x2, y1, y2), hx: Re.Is(n, x, x1, x2),
  hrun: {Nt.Test.run(Nt.Test.count{k, m}, x, y) == Some{b} : Maybe<&2, Bool>}) ->
  {StepsResult(n, rx, x1, x2, y1, y2, Cd.Test.steps(Nt.Test.count{k, m}, rx, ry)) == b : Bool}:
  Equal.trans(Bool, StepsResult(n, rx, x1, x2, y1, y2, Cd.Fields.is(Nt.Special.of(k), m, rx)),
    FieldsVal(Nt.Special.of(k), m, x1, x2), b,
    steps.fields(Nt.Special.of(k), m, n, rx, ry, x1, x2, y1, y2, hr),
    sound.count.of(k, m, n, x, y, x1, x2, b, hx, hrun))

# Soundness for Test.exact
# ------------------------

def CellVal(m: Nat, +xk: U32, +x1: U32, +x2: U32) -> Bool:
  match m:
    case 0n:
      TestVal(Ma.Op.eq{}, x1, x2, 0, Wo.High(xk, 16))
    case 1n++p:
      Bool.pick(Bool, Nat.is_lt(p, 15n),
        TestVal(Ma.Op.high{}, x1, x2, 4294967215, Wo.High(xk, U32.or(32, U32.from_nat(1n+p)))),
        TestVal(Ma.Op.lt{}, x1, x2, 0, 0))

def steps.cell.succ(lt: Bool, +p: Nat, +k: Re.Bs(), +xk: U32, +n: Re.Nums, +rx: Cd.Ref, +ry: Cd.Ref,
  +x1: U32, +x2: U32, +y1: U32, +y2: U32,
  +hlk: Re.Label.at(n, k, xk), +hr: RefOk(n, rx, ry, x1, x2, y1, y2)) ->
  {StepsResult(n, rx, x1, x2, y1, y2,
    Bool.pick(List<&2, Cd.Step>, lt, [Cd.Step.need{Ma.Op.high{}, rx, Cd.Ref.const{Cd.Word32.k{4294967215}, Cd.Word32.high{k, U32.or(32, U32.from_nat(1n+p))}}}], Cd.Never(rx))) ==
   Bool.pick(Bool, lt, TestVal(Ma.Op.high{}, x1, x2, 4294967215, Wo.High(xk, U32.or(32, U32.from_nat(1n+p)))), TestVal(Ma.Op.lt{}, x1, x2, 0, 0)) : Bool}:
  match lt:
    case True{}:
      Equal.trans(Bool,
        StepsResult(n, rx, x1, x2, y1, y2, [Cd.Step.need{Ma.Op.high{}, rx, Cd.Ref.const{Cd.Word32.k{4294967215}, Cd.Word32.high{k, U32.or(32, U32.from_nat(1n+p))}}}]),
        TestVal(Ma.Op.high{}, x1, x2, 4294967215, Re.Number(n, Cd.Word32.high{k, U32.or(32, U32.from_nat(1n+p))})),
        TestVal(Ma.Op.high{}, x1, x2, 4294967215, Wo.High(xk, U32.or(32, U32.from_nat(1n+p)))),
        step1.xkw(Ma.Op.high{}, n, rx, ry, x1, x2, y1, y2, 4294967215, Cd.Word32.high{k, U32.or(32, U32.from_nat(1n+p))}, hr),
        Equal.cong(U32, Bool, v => TestVal(Ma.Op.high{}, x1, x2, 4294967215, v),
          Re.Number(n, Cd.Word32.high{k, U32.or(32, U32.from_nat(1n+p))}), Wo.High(xk, U32.or(32, U32.from_nat(1n+p))),
          num.high(n, k, xk, U32.or(32, U32.from_nat(1n+p)), hlk)))
    case False{}:
      step1.xkk(Ma.Op.lt{}, n, rx, ry, x1, x2, y1, y2, 0, 0, hr)

def steps.cell(m: Nat, +k: Re.Bs(), +xk: U32, +n: Re.Nums, +rx: Cd.Ref, +ry: Cd.Ref,
  +x1: U32, +x2: U32, +y1: U32, +y2: U32,
  +hlk: Re.Label.at(n, k, xk), +hr: RefOk(n, rx, ry, x1, x2, y1, y2)) ->
  {StepsResult(n, rx, x1, x2, y1, y2, Cd.Cell.is(m, k, rx)) == CellVal(m, xk, x1, x2) : Bool}:
  match m:
    case 0n:
      Equal.trans(Bool,
        StepsResult(n, rx, x1, x2, y1, y2, [Cd.Step.need{Ma.Op.eq{}, rx, Cd.Ref.const{Cd.Word32.k{0}, Cd.Word32.high{k, 16}}}]),
        TestVal(Ma.Op.eq{}, x1, x2, 0, Re.Number(n, Cd.Word32.high{k, 16})),
        TestVal(Ma.Op.eq{}, x1, x2, 0, Wo.High(xk, 16)),
        step1.xkw(Ma.Op.eq{}, n, rx, ry, x1, x2, y1, y2, 0, Cd.Word32.high{k, 16}, hr),
        Equal.cong(U32, Bool, v => TestVal(Ma.Op.eq{}, x1, x2, 0, v),
          Re.Number(n, Cd.Word32.high{k, 16}), Wo.High(xk, 16), num.high(n, k, xk, 16, hlk)))
    case 1n++p:
      steps.cell.succ(Nat.is_lt(p, 15n), p, k, xk, n, rx, ry, x1, x2, y1, y2, hlk, hr)

def steps.exact.pick(eq: Bool, +s: Nt.Special, +m: Nat, +k: Re.Bs(), +xk: U32, +n: Re.Nums, +rx: Cd.Ref, +ry: Cd.Ref,
  +x1: U32, +x2: U32, +y1: U32, +y2: U32,
  +hlk: Re.Label.at(n, k, xk), +hr: RefOk(n, rx, ry, x1, x2, y1, y2)) ->
  {StepsResult(n, rx, x1, x2, y1, y2, Cd.Steps.join(Bool.pick(List<&2, Cd.Step>, eq, Cd.Special.is(s, rx), Nil{}), Cd.Cell.is(m, k, rx))) ==
   ((eq && SpecialVal(s, x1, x2)) || CellVal(m, xk, x1, x2)) : Bool}:
  match eq:
    case True{}:
      Equal.trans(Bool,
        StepsResult(n, rx, x1, x2, y1, y2, Cd.Steps.join(Cd.Special.is(s, rx), Cd.Cell.is(m, k, rx))),
        SpecialVal(s, x1, x2) || StepsResult(n, rx, x1, x2, y1, y2, Cd.Cell.is(m, k, rx)),
        SpecialVal(s, x1, x2) || CellVal(m, xk, x1, x2),
        steps.special(s, n, rx, ry, x1, x2, y1, y2, Cd.Cell.is(m, k, rx), hr),
        Equal.cong(Bool, Bool, c => SpecialVal(s, x1, x2) || c,
          StepsResult(n, rx, x1, x2, y1, y2, Cd.Cell.is(m, k, rx)), CellVal(m, xk, x1, x2),
          steps.cell(m, k, xk, n, rx, ry, x1, x2, y1, y2, hlk, hr)))
    case False{}:
      steps.cell(m, k, xk, n, rx, ry, x1, x2, y1, y2, hlk, hr)

def shape.cell.high(+hi: U32, +k0: U32, +f0: U32, +xk: U32, +p: Nat,
  +hs: HiShape(hi, k0, f0), +hxk: {N.fits(25n, U32.to_nat(xk)) == True{} : Bool}, +hp: {Nat.is_lt(p, 16n) == True{} : Bool}) ->
  {U32.is_eq(U32.and(hi, 4294967215), Wo.High(xk, U32.or(32, U32.from_nat(p)))) ==
   (U32.is_eq(k0, xk) && U32.is_eq(U32.and(f0, 47), U32.or(32, U32.from_nat(p)))) : Bool}:
  (_, h1) = hs
  (+hk0, +hf0) = h1
  %Equal.sym(U32, U32.and(hi, Wo.High(33554431, 47)), Wo.High(U32.and(k0, 33554431), U32.and(f0, 47)),
    shape.and.mask(hi, k0, f0, 33554431, 47, hs, fits25.max(), {==})) :
    {U32.is_eq(_, Wo.High(xk, U32.or(32, U32.from_nat(p)))) == (U32.is_eq(k0, xk) && U32.is_eq(U32.and(f0, 47), U32.or(32, U32.from_nat(p)))) : Bool}
  %Equal.sym(U32, U32.and(k0, 33554431), k0, and.mask25(k0, hk0)) :
    {U32.is_eq(Wo.High(_, U32.and(f0, 47)), Wo.High(xk, U32.or(32, U32.from_nat(p)))) == (U32.is_eq(k0, xk) && U32.is_eq(U32.and(f0, 47), U32.or(32, U32.from_nat(p)))) : Bool}
  high.eq(k0, U32.and(f0, 47), xk, U32.or(32, U32.from_nat(p)), hk0, and.mask47.fits(f0, hf0), hxk, or32.fits7(p, hp))

def cell.false.ne_kind.succ(lt: Bool, +p: Nat, +xk: U32, +x1: U32, +x2: U32, +k0: U32, +f0: U32,
  +hs: HiShape(x2, k0, f0), +hxk: {N.fits(25n, U32.to_nat(xk)) == True{} : Bool},
  +hne: {U32.is_eq(k0, xk) == False{} : Bool}, +elt: {Nat.is_lt(p, 15n) == lt : Bool}) ->
  {Bool.pick(Bool, lt, TestVal(Ma.Op.high{}, x1, x2, 4294967215, Wo.High(xk, U32.or(32, U32.from_nat(1n+p)))), TestVal(Ma.Op.lt{}, x1, x2, 0, 0)) == False{} : Bool}:
  match lt elt:
    case True{} elt0:
      Equal.trans(Bool, TestVal(Ma.Op.high{}, x1, x2, 4294967215, Wo.High(xk, U32.or(32, U32.from_nat(1n+p)))),
        U32.is_eq(k0, xk) && U32.is_eq(U32.and(f0, 47), U32.or(32, U32.from_nat(1n+p))), False{},
        shape.cell.high(x2, k0, f0, xk, 1n+p, hs, hxk, elt0),
        (%Equal.sym(Bool, U32.is_eq(k0, xk), False{}, hne) : {(_ && U32.is_eq(U32.and(f0, 47), U32.or(32, U32.from_nat(1n+p)))) == False{} : Bool}; {==}))
    case False{} _:
      never.false(x1, x2)

def cell.false.ne_kind(m: Nat, +xk: U32, +x1: U32, +x2: U32, +k0: U32, +f0: U32,
  +hs: HiShape(x2, k0, f0), +hxk: {N.fits(25n, U32.to_nat(xk)) == True{} : Bool},
  +hne: {U32.is_eq(k0, xk) == False{} : Bool}) -> {CellVal(m, xk, x1, x2) == False{} : Bool}:
  match m:
    case 0n:
      eq.hi.false(x1, x2, 0, Wo.High(xk, 16), shape.eq.ne_kind(x2, k0, f0, xk, 16, hs, hxk, {==}, hne))
    case 1n++p:
      cell.false.ne_kind.succ(Nat.is_lt(p, 15n), p, xk, x1, x2, k0, f0, hs, hxk, hne, {==})

def cell.ptr.succ(lt: Bool, +p: Nat, +n: Re.Nums, +j: Re.Bs(), +k: Re.Bs(), +c: Nat, +d: Bool, +u: Bool,
  +xj: U32, +xk: U32, +x1: U32, +x2: U32,
  hinj: LabelsInj(n), +hlj: Re.Label.at(n, j, xj), +hlk: Re.Label.at(n, k, xk),
  +hc16: {Nat.is_lt(c, 16n) == True{} : Bool},
  +hs: HiShape(x2, xj, Cd.Ptr.flags(d, u, c)),
  +elt: {Nat.is_lt(p, 15n) == lt : Bool}) ->
  {Bool.pick(Bool, lt, TestVal(Ma.Op.high{}, x1, x2, 4294967215, Wo.High(xk, U32.or(32, U32.from_nat(1n+p)))), TestVal(Ma.Op.lt{}, x1, x2, 0, 0)) ==
   (Sd.Name.is_eq(j, k) && Nat.is_eq(1n+p, c)) : Bool}:
  match lt elt:
    case True{} elt0:
      +h24k = label.at.lt24(n, k, xk, hlk)
      Equal.trans(Bool,
        TestVal(Ma.Op.high{}, x1, x2, 4294967215, Wo.High(xk, U32.or(32, U32.from_nat(1n+p)))),
        U32.is_eq(xj, xk) && U32.is_eq(U32.and(Cd.Ptr.flags(d, u, c), 47), U32.or(32, U32.from_nat(1n+p))),
        Sd.Name.is_eq(j, k) && Nat.is_eq(1n+p, c),
        shape.cell.high(x2, xj, Cd.Ptr.flags(d, u, c), xk, 1n+p, hs, lt24.fits25(xk, h24k), elt0),
        (%Equal.sym(Bool, U32.is_eq(xj, xk), Sd.Name.is_eq(j, k), label.eq(n, j, k, xj, xk, hinj, hlj, hlk)) :
           {(_ && U32.is_eq(U32.and(Cd.Ptr.flags(d, u, c), 47), U32.or(32, U32.from_nat(1n+p)))) == (Sd.Name.is_eq(j, k) && Nat.is_eq(1n+p, c)) : Bool};
         %Equal.sym(U32, U32.and(Cd.Ptr.flags(d, u, c), 47), U32.or(32, U32.from_nat(c)), ptr.flags.and47(d, u, c, hc16)) :
           {(Sd.Name.is_eq(j, k) && U32.is_eq(_, U32.or(32, U32.from_nat(1n+p)))) == (Sd.Name.is_eq(j, k) && Nat.is_eq(1n+p, c)) : Bool};
         Equal.cong(Bool, Bool, v => Sd.Name.is_eq(j, k) && v,
           U32.is_eq(U32.or(32, U32.from_nat(c)), U32.or(32, U32.from_nat(1n+p))), Nat.is_eq(1n+p, c),
           Equal.trans(Bool, U32.is_eq(U32.or(32, U32.from_nat(c)), U32.or(32, U32.from_nat(1n+p))), Nat.is_eq(c, 1n+p), Nat.is_eq(1n+p, c),
             or32.eq(c, 1n+p, hc16, elt0), Q.neq.sym(c, 1n+p)))))
    case False{} elt0:
      %Equal.sym(Bool, Nat.is_eq(1n+p, c), False{}, nat.ge16.ne(p, c, elt0, hc16)) :
        {TestVal(Ma.Op.lt{}, x1, x2, 0, 0) == (Sd.Name.is_eq(j, k) && _) : Bool}
      Equal.trans(Bool, TestVal(Ma.Op.lt{}, x1, x2, 0, 0), False{}, Sd.Name.is_eq(j, k) && False{},
        never.false(x1, x2), Equal.sym(Bool, Sd.Name.is_eq(j, k) && False{}, False{}, K.and.f(Sd.Name.is_eq(j, k))))

def cell.ptr(m: Nat, +n: Re.Nums, +j: Re.Bs(), +k: Re.Bs(), +c: Nat, +d: Bool, +u: Bool,
  +xj: U32, +xk: U32, +x1: U32, +x2: U32,
  hinj: LabelsInj(n), +hlj: Re.Label.at(n, j, xj), +hlk: Re.Label.at(n, k, xk),
  +hc0: {Nat.is_lt(0n, c) == True{} : Bool}, +hc16: {Nat.is_lt(c, 16n) == True{} : Bool},
  +hs: HiShape(x2, xj, Cd.Ptr.flags(d, u, c))) ->
  {CellVal(m, xk, x1, x2) == (Sd.Name.is_eq(j, k) && Nat.is_eq(m, c)) : Bool}:
  match m:
    case 0n:
      +h24k = label.at.lt24(n, k, xk, hlk)
      +ehi : {U32.is_eq(x2, Wo.High(xk, 16)) == False{} : Bool} =
        Equal.trans(Bool, U32.is_eq(x2, Wo.High(xk, 16)), U32.is_eq(xj, xk) && U32.is_eq(Cd.Ptr.flags(d, u, c), 16), False{},
          shape.eq(x2, xj, Cd.Ptr.flags(d, u, c), xk, 16, hs, lt24.fits25(xk, h24k), {==}),
          (%Equal.sym(Bool, U32.is_eq(Cd.Ptr.flags(d, u, c), 16), False{}, ptr.flags.ne16(d, u, c, hc16)) :
             {(U32.is_eq(xj, xk) && _) == False{} : Bool}; K.and.f(U32.is_eq(xj, xk))))
      %Equal.sym(Bool, Nat.is_eq(0n, c), False{}, K.lt.ne(0n, c, hc0)) :
        {TestVal(Ma.Op.eq{}, x1, x2, 0, Wo.High(xk, 16)) == (Sd.Name.is_eq(j, k) && _) : Bool}
      Equal.trans(Bool, TestVal(Ma.Op.eq{}, x1, x2, 0, Wo.High(xk, 16)), False{}, Sd.Name.is_eq(j, k) && False{},
        eq.hi.false(x1, x2, 0, Wo.High(xk, 16), ehi), Equal.sym(Bool, Sd.Name.is_eq(j, k) && False{}, False{}, K.and.f(Sd.Name.is_eq(j, k))))
    case 1n++p:
      cell.ptr.succ(Nat.is_lt(p, 15n), p, n, j, k, c, d, u, xj, xk, x1, x2, hinj, hlj, hlk, hc16, hs, {==})

def cell.ctor.succ(lt: Bool, +p: Nat, +xj: U32, +xk: U32, +x1: U32, +x2: U32,
  +hs: HiShape(x2, xj, 16), +hxk: {N.fits(25n, U32.to_nat(xk)) == True{} : Bool},
  +elt: {Nat.is_lt(p, 15n) == lt : Bool}) ->
  {Bool.pick(Bool, lt, TestVal(Ma.Op.high{}, x1, x2, 4294967215, Wo.High(xk, U32.or(32, U32.from_nat(1n+p)))), TestVal(Ma.Op.lt{}, x1, x2, 0, 0)) == False{} : Bool}:
  match lt elt:
    case True{} elt0:
      Equal.trans(Bool, TestVal(Ma.Op.high{}, x1, x2, 4294967215, Wo.High(xk, U32.or(32, U32.from_nat(1n+p)))),
        U32.is_eq(xj, xk) && U32.is_eq(0, U32.or(32, U32.from_nat(1n+p))), False{},
        shape.cell.high(x2, xj, 16, xk, 1n+p, hs, hxk, elt0),
        (%Equal.sym(Bool, U32.is_eq(0, U32.or(32, U32.from_nat(1n+p))), False{}, or32.ne0(1n+p, elt0)) :
           {(U32.is_eq(xj, xk) && _) == False{} : Bool}; K.and.f(U32.is_eq(xj, xk))))
    case False{} _:
      never.false(x1, x2)

def cell.ctor(m: Nat, +n: Re.Nums, +j: Re.Bs(), +k: Re.Bs(), +xj: U32, +xk: U32, +x1: U32, +x2: U32,
  hinj: LabelsInj(n), +hlj: Re.Label.at(n, j, xj), +hlk: Re.Label.at(n, k, xk),
  +ex1: {x1 == 0 : U32}, +hs: HiShape(x2, xj, 16)) ->
  {CellVal(m, xk, x1, x2) == (Sd.Name.is_eq(j, k) && Nat.is_eq(m, 0n)) : Bool}:
  match m:
    case 0n:
      +h24k = label.at.lt24(n, k, xk, hlk)
      %Equal.sym(U32, x1, 0, ex1) : {(U32.is_eq(_, 0) && U32.is_eq(x2, Wo.High(xk, 16))) == (Sd.Name.is_eq(j, k) && True{}) : Bool}
      Equal.trans(Bool, U32.is_eq(x2, Wo.High(xk, 16)), Sd.Name.is_eq(j, k), Sd.Name.is_eq(j, k) && True{},
        Equal.trans(Bool, U32.is_eq(x2, Wo.High(xk, 16)), U32.is_eq(xj, xk) && True{}, Sd.Name.is_eq(j, k),
          shape.eq(x2, xj, 16, xk, 16, hs, lt24.fits25(xk, h24k), {==}),
          Equal.trans(Bool, U32.is_eq(xj, xk) && True{}, U32.is_eq(xj, xk), Sd.Name.is_eq(j, k),
            K.and.t(U32.is_eq(xj, xk)), label.eq(n, j, k, xj, xk, hinj, hlj, hlk))),
        Equal.sym(Bool, Sd.Name.is_eq(j, k) && True{}, Sd.Name.is_eq(j, k), K.and.t(Sd.Name.is_eq(j, k))))
    case 1n++p:
      +h24k = label.at.lt24(n, k, xk, hlk)
      Equal.trans(Bool, CellVal(1n+p, xk, x1, x2), False{}, Sd.Name.is_eq(j, k) && False{},
        cell.ctor.succ(Nat.is_lt(p, 15n), p, xj, xk, x1, x2, hs, lt24.fits25(xk, h24k), {==}),
        Equal.sym(Bool, Sd.Name.is_eq(j, k) && False{}, False{}, K.and.f(Sd.Name.is_eq(j, k))))

def cell.odd.succ(lt: Bool, +p: Nat, +xj: U32, +xk: U32, +x1: U32, +x2: U32,
  +hs: HiShape(x2, xj, 0), +hxk: {N.fits(25n, U32.to_nat(xk)) == True{} : Bool},
  +elt: {Nat.is_lt(p, 15n) == lt : Bool}) ->
  {Bool.pick(Bool, lt, TestVal(Ma.Op.high{}, x1, x2, 4294967215, Wo.High(xk, U32.or(32, U32.from_nat(1n+p)))), TestVal(Ma.Op.lt{}, x1, x2, 0, 0)) == False{} : Bool}:
  match lt elt:
    case True{} elt0:
      Equal.trans(Bool, TestVal(Ma.Op.high{}, x1, x2, 4294967215, Wo.High(xk, U32.or(32, U32.from_nat(1n+p)))),
        U32.is_eq(xj, xk) && U32.is_eq(0, U32.or(32, U32.from_nat(1n+p))), False{},
        shape.cell.high(x2, xj, 0, xk, 1n+p, hs, hxk, elt0),
        (%Equal.sym(Bool, U32.is_eq(0, U32.or(32, U32.from_nat(1n+p))), False{}, or32.ne0(1n+p, elt0)) :
           {(U32.is_eq(xj, xk) && _) == False{} : Bool}; K.and.f(U32.is_eq(xj, xk))))
    case False{} _:
      never.false(x1, x2)

def cell.odd(m: Nat, +xj: U32, +xk: U32, +x1: U32, +x2: U32,
  +hs: HiShape(x2, xj, 0), +hxk: {N.fits(25n, U32.to_nat(xk)) == True{} : Bool}) ->
  {CellVal(m, xk, x1, x2) == False{} : Bool}:
  match m:
    case 0n:
      eq.hi.false(x1, x2, 0, Wo.High(xk, 16),
        Equal.trans(Bool, U32.is_eq(x2, Wo.High(xk, 16)), U32.is_eq(xj, xk) && False{}, False{},
          shape.eq(x2, xj, 0, xk, 16, hs, hxk, {==}), K.and.f(U32.is_eq(xj, xk))))
    case 1n++p:
      cell.odd.succ(Nat.is_lt(p, 15n), p, xj, xk, x1, x2, hs, hxk, {==})

def exact.special.eq(c: Bool, +target: Re.Bs(), +k: Re.Bs(), +cnt: Nat, +m: Nat,
  +ecnt: {Cd.Special.count(Nt.Special.of(target)) == cnt : Nat},
  +e: {Sd.Name.is_eq(target, k) == c : Bool}) ->
  {(Nat.is_eq(Cd.Special.count(Nt.Special.of(k)), m) && c) == (c && Nat.is_eq(m, cnt)) : Bool}:
  match c e:
    case False{} _:
      K.and.f(Nat.is_eq(Cd.Special.count(Nt.Special.of(k)), m))
    case True{} e0:
      +ek = Nmp.name.eq(target, k, e0)
      %ek : {(Nat.is_eq(Cd.Special.count(Nt.Special.of(_)), m) && True{}) == Nat.is_eq(m, cnt) : Bool}
      %Equal.sym(Nat, Cd.Special.count(Nt.Special.of(target)), cnt, ecnt) : {(Nat.is_eq(_, m) && True{}) == Nat.is_eq(m, cnt) : Bool}
      Equal.trans(Bool, Nat.is_eq(cnt, m) && True{}, Nat.is_eq(cnt, m), Nat.is_eq(m, cnt),
        K.and.t(Nat.is_eq(cnt, m)), Q.neq.sym(cnt, m))

def exact.combine.special(+target: Re.Bs(), +k: Re.Bs(), +cnt: Nat, +m: Nat, +x1: U32, +x2: U32, +xk: U32,
  +ecnt: {Cd.Special.count(Nt.Special.of(target)) == cnt : Nat},
  +esp: {SpecialVal(Nt.Special.of(k), x1, x2) == Sd.Name.is_eq(target, k) : Bool},
  +ecell: {CellVal(m, xk, x1, x2) == False{} : Bool}) ->
  {((Nat.is_eq(Cd.Special.count(Nt.Special.of(k)), m) && SpecialVal(Nt.Special.of(k), x1, x2)) || CellVal(m, xk, x1, x2)) ==
   (Sd.Name.is_eq(target, k) && Nat.is_eq(m, cnt)) : Bool}:
  %Equal.sym(Bool, SpecialVal(Nt.Special.of(k), x1, x2), Sd.Name.is_eq(target, k), esp) :
    {((Nat.is_eq(Cd.Special.count(Nt.Special.of(k)), m) && _) || CellVal(m, xk, x1, x2)) == (Sd.Name.is_eq(target, k) && Nat.is_eq(m, cnt)) : Bool}
  %Equal.sym(Bool, CellVal(m, xk, x1, x2), False{}, ecell) :
    {((Nat.is_eq(Cd.Special.count(Nt.Special.of(k)), m) && Sd.Name.is_eq(target, k)) || _) == (Sd.Name.is_eq(target, k) && Nat.is_eq(m, cnt)) : Bool}
  Equal.trans(Bool, (Nat.is_eq(Cd.Special.count(Nt.Special.of(k)), m) && Sd.Name.is_eq(target, k)) || False{},
    Nat.is_eq(Cd.Special.count(Nt.Special.of(k)), m) && Sd.Name.is_eq(target, k), Sd.Name.is_eq(target, k) && Nat.is_eq(m, cnt),
    K.or.f(Nat.is_eq(Cd.Special.count(Nt.Special.of(k)), m) && Sd.Name.is_eq(target, k)),
    exact.special.eq(Sd.Name.is_eq(target, k), target, k, cnt, m, ecnt, {==}))

def exact.combine.other(+c: Bool, +sp: Bool, +cell: Bool, +esp: {sp == False{} : Bool}) ->
  {((c && sp) || cell) == cell : Bool}:
  %Equal.sym(Bool, sp, False{}, esp) : {((c && _) || cell) == cell : Bool}
  %Equal.sym(Bool, c && False{}, False{}, K.and.f(c)) : {(_ || cell) == cell : Bool}
  {==}

def sound.exact.of(+k: Re.Bs(), +m: Nat, +xk: U32, +n: Re.Nums, x: Nt.Wd, +y: Nt.Wd, +x1: U32, +x2: U32, +b: Bool,
  hinj: LabelsInj(n), +hlk: Re.Label.at(n, k, xk), hx: Re.Is(n, x, x1, x2),
  hrun: {Nt.Test.run(Nt.Test.exact{k, m}, x, y) == Some{b} : Maybe<&2, Bool>}) ->
  {((Nat.is_eq(Cd.Special.count(Nt.Special.of(k)), m) && SpecialVal(Nt.Special.of(k), x1, x2)) || CellVal(m, xk, x1, x2)) == b : Bool}:
  match x hx hrun:
    case Nt.Wd.odd{+j} +hx0 hr:
      +hxk = lt24.fits25(xk, label.at.lt24(n, k, xk, hlk))
      +esp = special.val.sound(Nt.Special.of(k), k, special.of.is(k), n, Nt.Wd.odd{j}, x1, x2, hx0, {==})
      +hs = whole.odd.shape(n, j, x1, x2, hx0)
      Equal.trans(Bool, (Nat.is_eq(Cd.Special.count(Nt.Special.of(k)), m) && SpecialVal(Nt.Special.of(k), x1, x2)) || CellVal(m, xk, x1, x2),
        CellVal(m, xk, x1, x2), b,
        exact.combine.other(Nat.is_eq(Cd.Special.count(Nt.Special.of(k)), m), SpecialVal(Nt.Special.of(k), x1, x2), CellVal(m, xk, x1, x2), esp),
        Equal.trans(Bool, CellVal(m, xk, x1, x2), False{}, b, cell.odd(m, O.Right(x2, 7n), xk, x1, x2, hs, hxk), K.some.inj(Bool, False{}, b, hr)))
    case Nt.Wd.ptr{Nt.Cell.ctor{+j, +c}, +d, +a, +u} +hx0 hr:
      +esp = special.val.sound(Nt.Special.of(k), k, special.of.is(k), n, Nt.Wd.ptr{Nt.Cell.ctor{j, c}, d, a, u}, x1, x2, hx0, {==})
      +hlj = whole.ptr.ctor.label(n, j, c, d, a, u, x1, x2, hx0)
      +hc0 = whole.ptr.ctor.gt0(n, j, c, d, a, u, x1, x2, hx0)
      +hc16 = whole.ptr.ctor.lt16(n, j, c, d, a, u, x1, x2, hx0)
      +hs = whole.ptr.ctor.shape(n, j, c, d, a, u, x1, x2, hx0)
      Equal.trans(Bool, (Nat.is_eq(Cd.Special.count(Nt.Special.of(k)), m) && SpecialVal(Nt.Special.of(k), x1, x2)) || CellVal(m, xk, x1, x2),
        CellVal(m, xk, x1, x2), b,
        exact.combine.other(Nat.is_eq(Cd.Special.count(Nt.Special.of(k)), m), SpecialVal(Nt.Special.of(k), x1, x2), CellVal(m, xk, x1, x2), esp),
        Equal.trans(Bool, CellVal(m, xk, x1, x2), Sd.Name.is_eq(j, k) && Nat.is_eq(m, c), b,
          cell.ptr(m, n, j, k, c, d, u, O.Right(x2, 7n), xk, x1, x2, hinj, hlj, hlk, hc0, hc16, hs),
          K.some.inj(Bool, Sd.Name.is_eq(j, k) && Nat.is_eq(m, c), b, hr)))
    case Nt.Wd.ctor{+j} +hx0 hr:
      +esp = special.val.sound(Nt.Special.of(k), k, special.of.is(k), n, Nt.Wd.ctor{j}, x1, x2, hx0, {==})
      +hlj = whole.ctor.label(n, j, x1, x2, hx0)
      +hs = whole.ctor.shape(n, j, x1, x2, hx0)
      +ex1 = whole.ctor.lo(n, j, x1, x2, hx0)
      Equal.trans(Bool, (Nat.is_eq(Cd.Special.count(Nt.Special.of(k)), m) && SpecialVal(Nt.Special.of(k), x1, x2)) || CellVal(m, xk, x1, x2),
        CellVal(m, xk, x1, x2), b,
        exact.combine.other(Nat.is_eq(Cd.Special.count(Nt.Special.of(k)), m), SpecialVal(Nt.Special.of(k), x1, x2), CellVal(m, xk, x1, x2), esp),
        Equal.trans(Bool, CellVal(m, xk, x1, x2), Sd.Name.is_eq(j, k) && Nat.is_eq(m, 0n), b,
          cell.ctor(m, n, j, k, O.Right(x2, 7n), xk, x1, x2, hinj, hlj, hlk, ex1, hs),
          K.some.inj(Bool, Sd.Name.is_eq(j, k) && Nat.is_eq(m, 0n), b, hr)))
    case Nt.Wd.nat{0n} +hx0 hr:
      +h63k = label.at.gt63(n, k, xk, hlk)
      +hxk = lt24.fits25(xk, label.at.lt24(n, k, xk, hlk))
      +esp = special.val.sound(Nt.Special.of(k), k, special.of.is(k), n, Nt.Wd.nat{0n}, x1, x2, hx0, {==})
      +hs = whole.nat.shape(n, 0n, x1, x2, hx0)
      +ecell = cell.false.ne_kind(m, xk, x1, x2, 16, 16, hs, hxk, Q.lt.ne(16, xk, Q.lt.trans(16, 63, xk, {==}, h63k)))
      Equal.trans(Bool, (Nat.is_eq(Cd.Special.count(Nt.Special.of(k)), m) && SpecialVal(Nt.Special.of(k), x1, x2)) || CellVal(m, xk, x1, x2),
        Sd.Name.is_eq(Nt.Name.zero(), k) && Nat.is_eq(m, 0n), b,
        exact.combine.special(Nt.Name.zero(), k, 0n, m, x1, x2, xk, {==}, esp, ecell),
        K.some.inj(Bool, Sd.Name.is_eq(Nt.Name.zero(), k) && Nat.is_eq(m, 0n), b, hr))
    case Nt.Wd.nat{1n++q} +hx0 hr:
      +h63k = label.at.gt63(n, k, xk, hlk)
      +hxk = lt24.fits25(xk, label.at.lt24(n, k, xk, hlk))
      +esp = special.val.sound(Nt.Special.of(k), k, special.of.is(k), n, Nt.Wd.nat{1n+q}, x1, x2, hx0, {==})
      +hs = whole.nat.shape(n, 1n+q, x1, x2, hx0)
      +ecell = cell.false.ne_kind(m, xk, x1, x2, 16, 16, hs, hxk, Q.lt.ne(16, xk, Q.lt.trans(16, 63, xk, {==}, h63k)))
      Equal.trans(Bool, (Nat.is_eq(Cd.Special.count(Nt.Special.of(k)), m) && SpecialVal(Nt.Special.of(k), x1, x2)) || CellVal(m, xk, x1, x2),
        Sd.Name.is_eq(Nt.Name.succ(), k) && Nat.is_eq(m, 1n), b,
        exact.combine.special(Nt.Name.succ(), k, 1n, m, x1, x2, xk, {==}, esp, ecell),
        K.some.inj(Bool, Sd.Name.is_eq(Nt.Name.succ(), k) && Nat.is_eq(m, 1n), b, hr))
    case Nt.Wd.word{0n, +w0} +hx0 hr:
      +h63k = label.at.gt63(n, k, xk, hlk)
      +hxk = lt24.fits25(xk, label.at.lt24(n, k, xk, hlk))
      +esp = special.val.sound(Nt.Special.of(k), k, special.of.is(k), n, Nt.Wd.word{0n, w0}, x1, x2, hx0, {==})
      +hs = whole.word.shape(n, 0n, w0, x1, x2, hx0)
      +ecell = cell.false.ne_kind(m, xk, x1, x2, 18, 16, hs, hxk, Q.lt.ne(18, xk, Q.lt.trans(18, 63, xk, {==}, h63k)))
      Equal.trans(Bool, (Nat.is_eq(Cd.Special.count(Nt.Special.of(k)), m) && SpecialVal(Nt.Special.of(k), x1, x2)) || CellVal(m, xk, x1, x2),
        Sd.Name.is_eq(Pg.Program.name.wnil(), k) && Nat.is_eq(m, 0n), b,
        exact.combine.special(Pg.Program.name.wnil(), k, 0n, m, x1, x2, xk, {==}, esp, ecell),
        K.some.inj(Bool, Sd.Name.is_eq(Pg.Program.name.wnil(), k) && Nat.is_eq(m, 0n), b, hr))
    case Nt.Wd.word{1n++q, +w0} +hx0 hr:
      +h63k = label.at.gt63(n, k, xk, hlk)
      +hxk = lt24.fits25(xk, label.at.lt24(n, k, xk, hlk))
      +esp = special.val.sound(Nt.Special.of(k), k, special.of.is(k), n, Nt.Wd.word{1n+q, w0}, x1, x2, hx0, {==})
      +hq = whole.word.le(n, 1n+q, w0, x1, x2, hx0)
      +hs = whole.word.shape(n, 1n+q, w0, x1, x2, hx0)
      +wk = Wo.Kind.word(1n+q)
      +ecell = cell.false.ne_kind(m, xk, x1, x2, wk, 16, hs, hxk, Q.lt.ne(wk, xk, Q.lt.le.trans(wk, 64, xk, word.kind.lt64(1n+q, hq), label.ge64(xk, h63k))))
      Equal.trans(Bool, (Nat.is_eq(Cd.Special.count(Nt.Special.of(k)), m) && SpecialVal(Nt.Special.of(k), x1, x2)) || CellVal(m, xk, x1, x2),
        Sd.Name.is_eq(Pg.Program.name.wcon(), k) && Nat.is_eq(m, 2n), b,
        exact.combine.special(Pg.Program.name.wcon(), k, 2n, m, x1, x2, xk, {==}, esp, ecell),
        K.some.inj(Bool, Sd.Name.is_eq(Pg.Program.name.wcon(), k) && Nat.is_eq(m, 2n), b, hr))
    case Nt.Wd.u32{+w0} +hx0 hr:
      +h63k = label.at.gt63(n, k, xk, hlk)
      +hxk = lt24.fits25(xk, label.at.lt24(n, k, xk, hlk))
      +esp = special.val.sound(Nt.Special.of(k), k, special.of.is(k), n, Nt.Wd.u32{w0}, x1, x2, hx0, {==})
      +hs = whole.u32.shape(n, w0, x1, x2, hx0)
      +ecell = cell.false.ne_kind(m, xk, x1, x2, 17, 16, hs, hxk, Q.lt.ne(17, xk, Q.lt.trans(17, 63, xk, {==}, h63k)))
      Equal.trans(Bool, (Nat.is_eq(Cd.Special.count(Nt.Special.of(k)), m) && SpecialVal(Nt.Special.of(k), x1, x2)) || CellVal(m, xk, x1, x2),
        Sd.Name.is_eq(Nt.Name.u32(), k) && Nat.is_eq(m, 1n), b,
        exact.combine.special(Nt.Name.u32(), k, 1n, m, x1, x2, xk, {==}, esp, ecell),
        K.some.inj(Bool, Sd.Name.is_eq(Nt.Name.u32(), k) && Nat.is_eq(m, 1n), b, hr))
    case Nt.Wd.ptr{Nt.Cell.pair{+q}, +d, +a, +u} +hx0 hr:
      +h63k = label.at.gt63(n, k, xk, hlk)
      +hxk = lt24.fits25(xk, label.at.lt24(n, k, xk, hlk))
      +esp = special.val.sound(Nt.Special.of(k), k, special.of.is(k), n, Nt.Wd.ptr{Nt.Cell.pair{q}, d, a, u}, x1, x2, hx0, {==})
      +hs = whole.ptr.pair.shape(n, q, d, a, u, x1, x2, hx0)
      Equal.trans(Bool, (Nat.is_eq(Cd.Special.count(Nt.Special.of(k)), m) && SpecialVal(Nt.Special.of(k), x1, x2)) || CellVal(m, xk, x1, x2),
        CellVal(m, xk, x1, x2), b,
        exact.combine.other(Nat.is_eq(Cd.Special.count(Nt.Special.of(k)), m), SpecialVal(Nt.Special.of(k), x1, x2), CellVal(m, xk, x1, x2), esp),
        Equal.trans(Bool, CellVal(m, xk, x1, x2), False{}, b,
          cell.false.ne_kind(m, xk, x1, x2, Wo.Kind.pair(q), Cd.Ptr.flags(d, u, 2n), hs, hxk, Q.lt.ne(Wo.Kind.pair(q), xk, Q.lt.trans(Wo.Kind.pair(q), 16, xk, kind.pair.lt16(q), Q.lt.trans(16, 63, xk, {==}, h63k)))),
          K.some.inj(Bool, False{}, b, hr)))
    case Nt.Wd.ptr{Nt.Cell.con{}, +d, +a, +u} +hx0 hr:
      +h63k = label.at.gt63(n, k, xk, hlk)
      +hxk = lt24.fits25(xk, label.at.lt24(n, k, xk, hlk))
      +esp = special.val.sound(Nt.Special.of(k), k, special.of.is(k), n, Nt.Wd.ptr{Nt.Cell.con{}, d, a, u}, x1, x2, hx0, {==})
      +hs = whole.ptr.con.shape(n, d, a, u, x1, x2, hx0)
      Equal.trans(Bool, (Nat.is_eq(Cd.Special.count(Nt.Special.of(k)), m) && SpecialVal(Nt.Special.of(k), x1, x2)) || CellVal(m, xk, x1, x2),
        CellVal(m, xk, x1, x2), b,
        exact.combine.other(Nat.is_eq(Cd.Special.count(Nt.Special.of(k)), m), SpecialVal(Nt.Special.of(k), x1, x2), CellVal(m, xk, x1, x2), esp),
        Equal.trans(Bool, CellVal(m, xk, x1, x2), False{}, b,
          cell.false.ne_kind(m, xk, x1, x2, 9, Cd.Ptr.flags(d, u, 2n), hs, hxk, Q.lt.ne(9, xk, Q.lt.trans(9, 63, xk, {==}, h63k))),
          K.some.inj(Bool, False{}, b, hr)))
    case Nt.Wd.ptr{Nt.Cell.fun{}, +d, +a, +u} +hx0 hr:
      +h63k = label.at.gt63(n, k, xk, hlk)
      +hxk = lt24.fits25(xk, label.at.lt24(n, k, xk, hlk))
      +esp = special.val.sound(Nt.Special.of(k), k, special.of.is(k), n, Nt.Wd.ptr{Nt.Cell.fun{}, d, a, u}, x1, x2, hx0, {==})
      +hs = whole.ptr.fun.shape(n, d, a, u, x1, x2, hx0)
      Equal.trans(Bool, (Nat.is_eq(Cd.Special.count(Nt.Special.of(k)), m) && SpecialVal(Nt.Special.of(k), x1, x2)) || CellVal(m, xk, x1, x2),
        CellVal(m, xk, x1, x2), b,
        exact.combine.other(Nat.is_eq(Cd.Special.count(Nt.Special.of(k)), m), SpecialVal(Nt.Special.of(k), x1, x2), CellVal(m, xk, x1, x2), esp),
        Equal.trans(Bool, CellVal(m, xk, x1, x2), False{}, b,
          cell.false.ne_kind(m, xk, x1, x2, 10, Cd.Ptr.flags(d, u, 0n), hs, hxk, Q.lt.ne(10, xk, Q.lt.trans(10, 63, xk, {==}, h63k))),
          K.some.inj(Bool, False{}, b, hr)))
    case Nt.Wd.ptr{Nt.Cell.exp{}, +d, +a, +u} +hx0 hr:
      +h63k = label.at.gt63(n, k, xk, hlk)
      +hxk = lt24.fits25(xk, label.at.lt24(n, k, xk, hlk))
      +esp = special.val.sound(Nt.Special.of(k), k, special.of.is(k), n, Nt.Wd.ptr{Nt.Cell.exp{}, d, a, u}, x1, x2, hx0, {==})
      +hs = whole.ptr.exp.shape(n, d, a, u, x1, x2, hx0)
      Equal.trans(Bool, (Nat.is_eq(Cd.Special.count(Nt.Special.of(k)), m) && SpecialVal(Nt.Special.of(k), x1, x2)) || CellVal(m, xk, x1, x2),
        CellVal(m, xk, x1, x2), b,
        exact.combine.other(Nat.is_eq(Cd.Special.count(Nt.Special.of(k)), m), SpecialVal(Nt.Special.of(k), x1, x2), CellVal(m, xk, x1, x2), esp),
        Equal.trans(Bool, CellVal(m, xk, x1, x2), False{}, b,
          cell.false.ne_kind(m, xk, x1, x2, 11, Cd.Ptr.flags(d, u, 0n), hs, hxk, Q.lt.ne(11, xk, Q.lt.trans(11, 63, xk, {==}, h63k))),
          K.some.inj(Bool, False{}, b, hr)))
    case Nt.Wd.ptr{Nt.Cell.frame{}, +d, +a, +u} +hx0 hr:
      +h63k = label.at.gt63(n, k, xk, hlk)
      +hxk = lt24.fits25(xk, label.at.lt24(n, k, xk, hlk))
      +esp = special.val.sound(Nt.Special.of(k), k, special.of.is(k), n, Nt.Wd.ptr{Nt.Cell.frame{}, d, a, u}, x1, x2, hx0, {==})
      +hs = whole.ptr.frame.shape(n, d, a, u, x1, x2, hx0)
      Equal.trans(Bool, (Nat.is_eq(Cd.Special.count(Nt.Special.of(k)), m) && SpecialVal(Nt.Special.of(k), x1, x2)) || CellVal(m, xk, x1, x2),
        CellVal(m, xk, x1, x2), b,
        exact.combine.other(Nat.is_eq(Cd.Special.count(Nt.Special.of(k)), m), SpecialVal(Nt.Special.of(k), x1, x2), CellVal(m, xk, x1, x2), esp),
        Equal.trans(Bool, CellVal(m, xk, x1, x2), False{}, b,
          cell.false.ne_kind(m, xk, x1, x2, 12, Cd.Ptr.flags(d, u, 0n), hs, hxk, Q.lt.ne(12, xk, Q.lt.trans(12, 63, xk, {==}, h63k))),
          K.some.inj(Bool, False{}, b, hr)))
    case Nt.Wd.lab{+j} +hx0 hr:
      +h63k = label.at.gt63(n, k, xk, hlk)
      +hxk = lt24.fits25(xk, label.at.lt24(n, k, xk, hlk))
      +esp = special.val.sound(Nt.Special.of(k), k, special.of.is(k), n, Nt.Wd.lab{j}, x1, x2, hx0, {==})
      +hs = whole.lab.shape(n, j, x1, x2, hx0)
      Equal.trans(Bool, (Nat.is_eq(Cd.Special.count(Nt.Special.of(k)), m) && SpecialVal(Nt.Special.of(k), x1, x2)) || CellVal(m, xk, x1, x2),
        CellVal(m, xk, x1, x2), b,
        exact.combine.other(Nat.is_eq(Cd.Special.count(Nt.Special.of(k)), m), SpecialVal(Nt.Special.of(k), x1, x2), CellVal(m, xk, x1, x2), esp),
        Equal.trans(Bool, CellVal(m, xk, x1, x2), False{}, b,
          cell.false.ne_kind(m, xk, x1, x2, 5, 16, hs, hxk, Q.lt.ne(5, xk, Q.lt.trans(5, 63, xk, {==}, h63k))),
          K.some.inj(Bool, False{}, b, hr)))
    case Nt.Wd.rfl{} +hx0 hr:
      +h63k = label.at.gt63(n, k, xk, hlk)
      +hxk = lt24.fits25(xk, label.at.lt24(n, k, xk, hlk))
      +esp = special.val.sound(Nt.Special.of(k), k, special.of.is(k), n, Nt.Wd.rfl{}, x1, x2, hx0, {==})
      +hs = whole.rfl.shape(n, x1, x2, hx0)
      Equal.trans(Bool, (Nat.is_eq(Cd.Special.count(Nt.Special.of(k)), m) && SpecialVal(Nt.Special.of(k), x1, x2)) || CellVal(m, xk, x1, x2),
        CellVal(m, xk, x1, x2), b,
        exact.combine.other(Nat.is_eq(Cd.Special.count(Nt.Special.of(k)), m), SpecialVal(Nt.Special.of(k), x1, x2), CellVal(m, xk, x1, x2), esp),
        Equal.trans(Bool, CellVal(m, xk, x1, x2), False{}, b,
          cell.false.ne_kind(m, xk, x1, x2, 2, 16, hs, hxk, Q.lt.ne(2, xk, Q.lt.trans(2, 63, xk, {==}, h63k))),
          K.some.inj(Bool, False{}, b, hr)))
    case Nt.Wd.opq{} +hx0 hr:
      +h63k = label.at.gt63(n, k, xk, hlk)
      +hxk = lt24.fits25(xk, label.at.lt24(n, k, xk, hlk))
      +esp = special.val.sound(Nt.Special.of(k), k, special.of.is(k), n, Nt.Wd.opq{}, x1, x2, hx0, {==})
      +hs = whole.opq.shape(n, x1, x2, hx0)
      Equal.trans(Bool, (Nat.is_eq(Cd.Special.count(Nt.Special.of(k)), m) && SpecialVal(Nt.Special.of(k), x1, x2)) || CellVal(m, xk, x1, x2),
        CellVal(m, xk, x1, x2), b,
        exact.combine.other(Nat.is_eq(Cd.Special.count(Nt.Special.of(k)), m), SpecialVal(Nt.Special.of(k), x1, x2), CellVal(m, xk, x1, x2), esp),
        Equal.trans(Bool, CellVal(m, xk, x1, x2), False{}, b,
          cell.false.ne_kind(m, xk, x1, x2, 3, 0, hs, hxk, Q.lt.ne(3, xk, Q.lt.trans(3, 63, xk, {==}, h63k))),
          K.some.inj(Bool, False{}, b, hr)))
    case Nt.Wd.nil{} +hx0 hr:
      +h63k = label.at.gt63(n, k, xk, hlk)
      +hxk = lt24.fits25(xk, label.at.lt24(n, k, xk, hlk))
      +esp = special.val.sound(Nt.Special.of(k), k, special.of.is(k), n, Nt.Wd.nil{}, x1, x2, hx0, {==})
      +hs = whole.nil.shape(n, x1, x2, hx0)
      Equal.trans(Bool, (Nat.is_eq(Cd.Special.count(Nt.Special.of(k)), m) && SpecialVal(Nt.Special.of(k), x1, x2)) || CellVal(m, xk, x1, x2),
        CellVal(m, xk, x1, x2), b,
        exact.combine.other(Nat.is_eq(Cd.Special.count(Nt.Special.of(k)), m), SpecialVal(Nt.Special.of(k), x1, x2), CellVal(m, xk, x1, x2), esp),
        Equal.trans(Bool, CellVal(m, xk, x1, x2), False{}, b,
          cell.false.ne_kind(m, xk, x1, x2, 4, 0, hs, hxk, Q.lt.ne(4, xk, Q.lt.trans(4, 63, xk, {==}, h63k))),
          K.some.inj(Bool, False{}, b, hr)))
    case Nt.Wd.fun{+f} +hx0 hr:
      +h63k = label.at.gt63(n, k, xk, hlk)
      +hxk = lt24.fits25(xk, label.at.lt24(n, k, xk, hlk))
      +esp = special.val.sound(Nt.Special.of(k), k, special.of.is(k), n, Nt.Wd.fun{f}, x1, x2, hx0, {==})
      +hs = whole.fun.shape(n, f, x1, x2, hx0)
      Equal.trans(Bool, (Nat.is_eq(Cd.Special.count(Nt.Special.of(k)), m) && SpecialVal(Nt.Special.of(k), x1, x2)) || CellVal(m, xk, x1, x2),
        CellVal(m, xk, x1, x2), b,
        exact.combine.other(Nat.is_eq(Cd.Special.count(Nt.Special.of(k)), m), SpecialVal(Nt.Special.of(k), x1, x2), CellVal(m, xk, x1, x2), esp),
        Equal.trans(Bool, CellVal(m, xk, x1, x2), False{}, b,
          cell.false.ne_kind(m, xk, x1, x2, 10, 0, hs, hxk, Q.lt.ne(10, xk, Q.lt.trans(10, 63, xk, {==}, h63k))),
          K.some.inj(Bool, False{}, b, hr)))
    case Nt.Wd.exp{+f} +hx0 hr:
      +h63k = label.at.gt63(n, k, xk, hlk)
      +hxk = lt24.fits25(xk, label.at.lt24(n, k, xk, hlk))
      +esp = special.val.sound(Nt.Special.of(k), k, special.of.is(k), n, Nt.Wd.exp{f}, x1, x2, hx0, {==})
      +hs = whole.exp.shape(n, f, x1, x2, hx0)
      Equal.trans(Bool, (Nat.is_eq(Cd.Special.count(Nt.Special.of(k)), m) && SpecialVal(Nt.Special.of(k), x1, x2)) || CellVal(m, xk, x1, x2),
        CellVal(m, xk, x1, x2), b,
        exact.combine.other(Nat.is_eq(Cd.Special.count(Nt.Special.of(k)), m), SpecialVal(Nt.Special.of(k), x1, x2), CellVal(m, xk, x1, x2), esp),
        Equal.trans(Bool, CellVal(m, xk, x1, x2), False{}, b,
          cell.false.ne_kind(m, xk, x1, x2, 11, 0, hs, hxk, Q.lt.ne(11, xk, Q.lt.trans(11, 63, xk, {==}, h63k))),
          K.some.inj(Bool, False{}, b, hr)))
    case Nt.Wd.arr{+a, +s0, +k0, +u} +hx0 hr:
      +h24k = label.at.lt24(n, k, xk, hlk)
      +hxk = lt24.fits25(xk, h24k)
      +esp = special.val.sound(Nt.Special.of(k), k, special.of.is(k), n, Nt.Wd.arr{a, s0, k0, u}, x1, x2, hx0, {==})
      +hc = whole.arr.lt24(n, a, s0, k0, u, x1, x2, hx0)
      +hs = whole.arr.shape(n, a, s0, k0, u, x1, x2, hx0)
      +ak = U32.or(16777216, U32.from_nat(Nt.Flat.code(s0, k0)))
      Equal.trans(Bool, (Nat.is_eq(Cd.Special.count(Nt.Special.of(k)), m) && SpecialVal(Nt.Special.of(k), x1, x2)) || CellVal(m, xk, x1, x2),
        CellVal(m, xk, x1, x2), b,
        exact.combine.other(Nat.is_eq(Cd.Special.count(Nt.Special.of(k)), m), SpecialVal(Nt.Special.of(k), x1, x2), CellVal(m, xk, x1, x2), esp),
        Equal.trans(Bool, CellVal(m, xk, x1, x2), False{}, b,
          cell.false.ne_kind(m, xk, x1, x2, ak, Bool.pick(U32, u, 80, 16), hs, hxk,
            Q.eq.sym(xk, ak, False{}, Q.lt.ne(xk, ak, Q.lt.le.trans(xk, 16777216, ak, h24k, arr.kind.ge24(U32.from_nat(Nt.Flat.code(s0, k0)), hc))))),
          K.some.inj(Bool, False{}, b, hr)))
    case Nt.Wd.none{} _ hr:
      K.none.some(Bool, {((Nat.is_eq(Cd.Special.count(Nt.Special.of(k)), m) && SpecialVal(Nt.Special.of(k), x1, x2)) || CellVal(m, xk, x1, x2)) == b : Bool}, b, hr)
    case Nt.Wd.hdr{_, _} _ hr:
      K.none.some(Bool, {((Nat.is_eq(Cd.Special.count(Nt.Special.of(k)), m) && SpecialVal(Nt.Special.of(k), x1, x2)) || CellVal(m, xk, x1, x2)) == b : Bool}, b, hr)
    case Nt.Wd.fwd{_} _ hr:
      K.none.some(Bool, {((Nat.is_eq(Cd.Special.count(Nt.Special.of(k)), m) && SpecialVal(Nt.Special.of(k), x1, x2)) || CellVal(m, xk, x1, x2)) == b : Bool}, b, hr)
    case Nt.Wd.adr{_} _ hr:
      K.none.some(Bool, {((Nat.is_eq(Cd.Special.count(Nt.Special.of(k)), m) && SpecialVal(Nt.Special.of(k), x1, x2)) || CellVal(m, xk, x1, x2)) == b : Bool}, b, hr)
    case Nt.Wd.num{_} _ hr:
      K.none.some(Bool, {((Nat.is_eq(Cd.Special.count(Nt.Special.of(k)), m) && SpecialVal(Nt.Special.of(k), x1, x2)) || CellVal(m, xk, x1, x2)) == b : Bool}, b, hr)
    case Nt.Wd.slot{_, _} _ hr:
      K.none.some(Bool, {((Nat.is_eq(Cd.Special.count(Nt.Special.of(k)), m) && SpecialVal(Nt.Special.of(k), x1, x2)) || CellVal(m, xk, x1, x2)) == b : Bool}, b, hr)
    case Nt.Wd.raw{_} _ hr:
      K.none.some(Bool, {((Nat.is_eq(Cd.Special.count(Nt.Special.of(k)), m) && SpecialVal(Nt.Special.of(k), x1, x2)) || CellVal(m, xk, x1, x2)) == b : Bool}, b, hr)
    case Nt.Wd.flat{_, _} _ hr:
      K.none.some(Bool, {((Nat.is_eq(Cd.Special.count(Nt.Special.of(k)), m) && SpecialVal(Nt.Special.of(k), x1, x2)) || CellVal(m, xk, x1, x2)) == b : Bool}, b, hr)

def sound.exact(+k: Re.Bs(), +m: Nat, +n: Re.Nums, +rx: Cd.Ref, +ry: Cd.Ref, +x: Nt.Wd, +y: Nt.Wd,
  +x1: U32, +x2: U32, +y1: U32, +y2: U32, +b: Bool,
  hinj: LabelsInj(n), +hl: Re.Label(n, k), +hr: RefOk(n, rx, ry, x1, x2, y1, y2),
  hx: Re.Is(n, x, x1, x2), hrun: {Nt.Test.run(Nt.Test.exact{k, m}, x, y) == Some{b} : Maybe<&2, Bool>}) ->
  {StepsResult(n, rx, x1, x2, y1, y2, Cd.Test.steps(Nt.Test.exact{k, m}, rx, ry)) == b : Bool}:
  (+xk, +hlk) = hl
  Equal.trans(Bool,
    StepsResult(n, rx, x1, x2, y1, y2, Cd.Exact.is(Nt.Special.of(k), m, k, rx)),
    (Nat.is_eq(Cd.Special.count(Nt.Special.of(k)), m) && SpecialVal(Nt.Special.of(k), x1, x2)) || CellVal(m, xk, x1, x2),
    b,
    steps.exact.pick(Nat.is_eq(Cd.Special.count(Nt.Special.of(k)), m), Nt.Special.of(k), m, k, xk, n, rx, ry, x1, x2, y1, y2, hlk, hr),
    sound.exact.of(k, m, xk, n, x, y, x1, x2, b, hinj, hlk, hx, hrun))

# Master theorem: Code.Test.steps is sound wrt Native.Test.run for all 27 Nt.Test constructors
# --------------------------------------------------------------------------------------------

def test.sound.rel(r: Nt.Rel, +n: Re.Nums, +rx: Cd.Ref, +ry: Cd.Ref, +x: Nt.Wd, +y: Nt.Wd,
  +x1: U32, +x2: U32, +y1: U32, +y2: U32, +b: Bool,
  +hr: RefOk(n, rx, ry, x1, x2, y1, y2), hx: Re.Is(n, x, x1, x2), hy: Re.Is(n, y, y1, y2),
  hrun: {Nt.Test.run(Nt.Test.rel{r}, x, y) == Some{b} : Maybe<&2, Bool>}) ->
  {StepsResult(n, rx, x1, x2, y1, y2, Cd.Rel.steps(r, rx, ry)) == b : Bool}:
  match r hrun:
    case Nt.Rel.eq{} hrun0:
      Equal.trans(Bool, StepsResult(n, rx, x1, x2, y1, y2, [Cd.Step.need{Ma.Op.eq{}, rx, ry}]), TestVal(Ma.Op.eq{}, x1, x2, y1, y2), b,
        step1.xy(Ma.Op.eq{}, n, rx, ry, x1, x2, y1, y2, hr), sound.rel.eq(n, x, y, x1, x2, y1, y2, b, hx, hy, hrun0))
    case Nt.Rel.lt{} hrun0:
      Equal.trans(Bool, StepsResult(n, rx, x1, x2, y1, y2, [Cd.Step.need{Ma.Op.lt{}, rx, ry}]), TestVal(Ma.Op.lt{}, x1, x2, y1, y2), b,
        step1.xy(Ma.Op.lt{}, n, rx, ry, x1, x2, y1, y2, hr), sound.rel.lt(n, x, y, x1, x2, y1, y2, b, hx, hy, hrun0))
    case Nt.Rel.bit{} hrun0:
      Equal.trans(Bool, StepsResult(n, rx, x1, x2, y1, y2, [Cd.Step.need{Ma.Op.low{}, rx, Cd.Const(1, 1)}]), TestVal(Ma.Op.low{}, x1, x2, 1, 1), b,
        step1.xkk(Ma.Op.low{}, n, rx, ry, x1, x2, y1, y2, 1, 1, hr), sound.rel.bit(n, x, y, x1, x2, b, hx, hrun0))

def test.sound(o: Nt.Test, +n: Re.Nums, +rx: Cd.Ref, +ry: Cd.Ref, +x: Nt.Wd, +y: Nt.Wd,
  +x1: U32, +x2: U32, +y1: U32, +y2: U32, +b: Bool,
  hinj: LabelsInj(n), +hbool: BoolsOk(n), ht: TestOk(n, o), +hr: RefOk(n, rx, ry, x1, x2, y1, y2),
  hx: Re.Is(n, x, x1, x2), hy: Re.Is(n, y, y1, y2),
  hrun: {Nt.Test.run(o, x, y) == Some{b} : Maybe<&2, Bool>}) ->
  {StepsResult(n, rx, x1, x2, y1, y2, Cd.Test.steps(o, rx, ry)) == b : Bool}:
  match o ht hrun:
    case Nt.Test.eq{} _ hrun0:
      Equal.trans(Bool, StepsResult(n, rx, x1, x2, y1, y2, [Cd.Step.need{Ma.Op.eq{}, rx, ry}]), TestVal(Ma.Op.eq{}, x1, x2, y1, y2), b,
        step1.xy(Ma.Op.eq{}, n, rx, ry, x1, x2, y1, y2, hr), sound.eq(n, x, y, x1, x2, y1, y2, b, hx, hy, hrun0))
    case Nt.Test.lt{} _ hrun0:
      Equal.trans(Bool, StepsResult(n, rx, x1, x2, y1, y2, [Cd.Step.need{Ma.Op.lt{}, rx, ry}]), TestVal(Ma.Op.lt{}, x1, x2, y1, y2), b,
        step1.xy(Ma.Op.lt{}, n, rx, ry, x1, x2, y1, y2, hr), sound.lt(n, x, y, x1, x2, y1, y2, b, hx, hy, hrun0))
    case Nt.Test.is_ctor{} _ hrun0:
      Equal.trans(Bool, StepsResult(n, rx, x1, x2, y1, y2, [Cd.Step.need{Ma.Op.kind{}, rx, Cd.Kinds(16, 33554416)}]), TestVal(Ma.Op.kind{}, x1, x2, 16, 33554416), b,
        step1.xkk(Ma.Op.kind{}, n, rx, ry, x1, x2, y1, y2, 16, 33554416, hr),
        sound.is_ctor(n, x, y, x1, x2, b, hx, hrun0))
    case Nt.Test.ctor{+k} hl0 hrun0:
      sound.ctor(k, n, rx, ry, x, y, x1, x2, y1, y2, b, hinj, hl0, hr, hx, hrun0)
    case Nt.Test.count{+k, +m} _ hrun0:
      sound.count(k, m, n, rx, ry, x, y, x1, x2, y1, y2, b, hr, hx, hrun0)
    case Nt.Test.exact{+k, +m} hl0 hrun0:
      sound.exact(k, m, n, rx, ry, x, y, x1, x2, y1, y2, b, hinj, hl0, hr, hx, hrun0)
    case Nt.Test.is_pair{} _ hrun0:
      Equal.trans(Bool, StepsResult(n, rx, x1, x2, y1, y2, [Cd.Step.need{Ma.Op.kind{}, rx, Cd.Kinds(6, 3)}]), TestVal(Ma.Op.kind{}, x1, x2, 6, 3), b,
        step1.xkk(Ma.Op.kind{}, n, rx, ry, x1, x2, y1, y2, 6, 3, hr),
        sound.is_pair(n, x, y, x1, x2, b, hx, hrun0))
    case Nt.Test.pair{+q} _ hrun0:
      Equal.trans(Bool, StepsResult(n, rx, x1, x2, y1, y2, Cd.Kind.is(Wo.Kind.pair(q), rx)), TestVal(Ma.Op.kind{}, x1, x2, Wo.Kind.pair(q), 1), b,
        step1.xkk(Ma.Op.kind{}, n, rx, ry, x1, x2, y1, y2, Wo.Kind.pair(q), 1, hr),
        sound.pair(n, q, x, y, x1, x2, b, hx, hrun0))
    case Nt.Test.live{} _ hrun0:
      Equal.trans(Bool, StepsResult(n, rx, x1, x2, y1, y2, [Cd.Step.need{Ma.Op.kind{}, rx, Cd.Kinds(7, 2)}]), TestVal(Ma.Op.kind{}, x1, x2, 7, 2), b,
        step1.xkk(Ma.Op.kind{}, n, rx, ry, x1, x2, y1, y2, 7, 2, hr),
        sound.live(n, x, y, x1, x2, b, hx, hrun0))
    case Nt.Test.fun{} _ hrun0:
      Equal.trans(Bool, StepsResult(n, rx, x1, x2, y1, y2, Cd.Kind.is(10, rx)), TestVal(Ma.Op.kind{}, x1, x2, 10, 1), b,
        step1.xkk(Ma.Op.kind{}, n, rx, ry, x1, x2, y1, y2, 10, 1, hr),
        sound.fun(n, x, y, x1, x2, b, hx, hrun0))
    case Nt.Test.exp{} _ hrun0:
      Equal.trans(Bool, StepsResult(n, rx, x1, x2, y1, y2, Cd.Kind.is(11, rx)), TestVal(Ma.Op.kind{}, x1, x2, 11, 1), b,
        step1.xkk(Ma.Op.kind{}, n, rx, ry, x1, x2, y1, y2, 11, 1, hr),
        sound.exp(n, x, y, x1, x2, b, hx, hrun0))
    case Nt.Test.is_lab{} _ hrun0:
      Equal.trans(Bool, StepsResult(n, rx, x1, x2, y1, y2, Cd.Kind.is(5, rx)), TestVal(Ma.Op.kind{}, x1, x2, 5, 1), b,
        step1.xkk(Ma.Op.kind{}, n, rx, ry, x1, x2, y1, y2, 5, 1, hr),
        sound.is_lab(n, x, y, x1, x2, b, hx, hrun0))
    case Nt.Test.lab{+k} hl0 hrun0:
      Equal.trans(Bool, StepsResult(n, rx, x1, x2, y1, y2, [Cd.Step.need{Ma.Op.eq{}, rx, Cd.Wd.ref(Nt.Wd.lab{k})}]),
        TestVal(Ma.Op.eq{}, x1, x2, Re.Number(n, Cd.Word32.label{k}), Wo.High(5, 16)), b,
        step1.xwk(Ma.Op.eq{}, n, rx, ry, x1, x2, y1, y2, Cd.Word32.label{k}, Wo.High(5, 16), hr),
        sound.lab(n, k, x, y, x1, x2, b, hinj, hl0, hx, hrun0))
    case Nt.Test.same{} _ hrun0:
      Equal.trans(Bool, StepsResult(n, rx, x1, x2, y1, y2, [Cd.Step.need{Ma.Op.eq{}, rx, ry}]), TestVal(Ma.Op.eq{}, x1, x2, y1, y2), b,
        step1.xy(Ma.Op.eq{}, n, rx, ry, x1, x2, y1, y2, hr), sound.same(n, x, y, x1, x2, y1, y2, b, hinj, hx, hy, hrun0))
    case Nt.Test.rfl{} _ hrun0:
      Equal.trans(Bool, StepsResult(n, rx, x1, x2, y1, y2, [Cd.Step.need{Ma.Op.eq{}, rx, Cd.Wd.ref(Nt.Wd.rfl{})}]),
        TestVal(Ma.Op.eq{}, x1, x2, 0, Wo.High(2, 16)), b,
        step1.xkk(Ma.Op.eq{}, n, rx, ry, x1, x2, y1, y2, 0, Wo.High(2, 16), hr),
        sound.rfl(n, x, y, x1, x2, b, hx, hrun0))
    case Nt.Test.nil{} _ hrun0:
      Equal.trans(Bool, StepsResult(n, rx, x1, x2, y1, y2, [Cd.Step.need{Ma.Op.eq{}, rx, Cd.Wd.ref(Nt.Wd.nil{})}]),
        TestVal(Ma.Op.eq{}, x1, x2, 0, Wo.High(4, 0)), b,
        step1.xkk(Ma.Op.eq{}, n, rx, ry, x1, x2, y1, y2, 0, Wo.High(4, 0), hr),
        sound.nil(n, x, y, x1, x2, b, hx, hrun0))
    case Nt.Test.con{} _ hrun0:
      Equal.trans(Bool, StepsResult(n, rx, x1, x2, y1, y2, Cd.Kind.is(9, rx)), TestVal(Ma.Op.kind{}, x1, x2, 9, 1), b,
        step1.xkk(Ma.Op.kind{}, n, rx, ry, x1, x2, y1, y2, 9, 1, hr),
        sound.con(n, x, y, x1, x2, b, hx, hrun0))
    case Nt.Test.none{} _ hrun0:
      Equal.trans(Bool, StepsResult(n, rx, x1, x2, y1, y2, [Cd.Step.need{Ma.Op.eq{}, rx, Cd.None64()}]),
        TestVal(Ma.Op.eq{}, x1, x2, 4294967295, 4294967295), b,
        step1.xkk(Ma.Op.eq{}, n, rx, ry, x1, x2, y1, y2, 4294967295, 4294967295, hr),
        sound.none(n, x, y, x1, x2, b, hx, hrun0))
    case Nt.Test.small{} _ hrun0:
      Equal.trans(Bool, StepsResult(n, rx, x1, x2, y1, y2, [Cd.Step.need{Ma.Op.near{}, rx, Cd.Const(0, Wo.High(16, 16))}]),
        TestVal(Ma.Op.near{}, x1, x2, 0, Wo.High(16, 16)), b,
        step1.xkk(Ma.Op.near{}, n, rx, ry, x1, x2, y1, y2, 0, Wo.High(16, 16), hr),
        sound.small(n, x, y, x1, x2, b, hx, hrun0))
    case Nt.Test.bits{} _ hrun0:
      +e1 = val.xkk(Ma.Op.high{}, n, rx, ry, x1, x2, y1, y2, 4294967167, Wo.Word.false(), hr)
      +e2 = Equal.trans(Bool,
        TestVal(Ma.Op.kind{}, Ref.lo(n, rx, x1, y1, ry), Ref.hi(n, rx, x2, y2, ry), Re.Number(n, Cd.Word32.k{18}), Re.Number(n, Cd.Word32.k{32})) && True{},
        TestVal(Ma.Op.kind{}, Ref.lo(n, rx, x1, y1, ry), Ref.hi(n, rx, x2, y2, ry), Re.Number(n, Cd.Word32.k{18}), Re.Number(n, Cd.Word32.k{32})),
        TestVal(Ma.Op.kind{}, y1, y2, 18, 32),
        K.and.t(TestVal(Ma.Op.kind{}, Ref.lo(n, rx, x1, y1, ry), Ref.hi(n, rx, x2, y2, ry), Re.Number(n, Cd.Word32.k{18}), Re.Number(n, Cd.Word32.k{32}))),
        val.ykk(Ma.Op.kind{}, n, rx, ry, x1, x2, y1, y2, 18, 32, hr))
      %Equal.sym(Bool, TestVal(Ma.Op.high{}, Ref.lo(n, rx, x1, y1, rx), Ref.hi(n, rx, x2, y2, rx), Re.Number(n, Cd.Word32.k{4294967167}), Re.Number(n, Cd.Word32.k{Wo.Word.false()})),
        TestVal(Ma.Op.high{}, x1, x2, 4294967167, Wo.Word.false()), e1) :
        {(_ && (TestVal(Ma.Op.kind{}, Ref.lo(n, rx, x1, y1, ry), Ref.hi(n, rx, x2, y2, ry), Re.Number(n, Cd.Word32.k{18}), Re.Number(n, Cd.Word32.k{32})) && True{})) == b : Bool}
      %Equal.sym(Bool, TestVal(Ma.Op.kind{}, Ref.lo(n, rx, x1, y1, ry), Ref.hi(n, rx, x2, y2, ry), Re.Number(n, Cd.Word32.k{18}), Re.Number(n, Cd.Word32.k{32})) && True{},
        TestVal(Ma.Op.kind{}, y1, y2, 18, 32), e2) :
        {(TestVal(Ma.Op.high{}, x1, x2, 4294967167, Wo.Word.false()) && _) == b : Bool}
      sound.bits(n, x, y, x1, x2, y1, y2, b, hinj, hbool, hx, hy, hrun0)
    case Nt.Test.num{+t} ht0 hrun0:
      Equal.trans(Bool, StepsResult(n, rx, x1, x2, y1, y2, Cd.Kind.is(Wo.Num.kind(t), rx)), TestVal(Ma.Op.kind{}, x1, x2, Wo.Num.kind(t), 1), b,
        step1.xkk(Ma.Op.kind{}, n, rx, ry, x1, x2, y1, y2, Wo.Num.kind(t), 1, hr),
        sound.num(n, t, x, y, x1, x2, b, ht0, hx, hrun0))
    case Nt.Test.rel{r} _ hrun0:
      test.sound.rel(r, n, rx, ry, x, y, x1, x2, y1, y2, b, hr, hx, hy, hrun0)
    case Nt.Test.ptr{} _ hrun0:
      Equal.trans(Bool, StepsResult(n, rx, x1, x2, y1, y2, [Cd.Step.need{Ma.Op.high{}, rx, Cd.Const(32, 32)}]), TestVal(Ma.Op.high{}, x1, x2, 32, 32), b,
        step1.xkk(Ma.Op.high{}, n, rx, ry, x1, x2, y1, y2, 32, 32, hr),
        sound.ptr(n, x, y, x1, x2, b, hx, hrun0))
    case Nt.Test.data{} _ hrun0:
      Equal.trans(Bool, StepsResult(n, rx, x1, x2, y1, y2, [Cd.Step.need{Ma.Op.high{}, rx, Cd.Const(16, 16)}]), TestVal(Ma.Op.high{}, x1, x2, 16, 16), b,
        step1.xkk(Ma.Op.high{}, n, rx, ry, x1, x2, y1, y2, 16, 16, hr),
        sound.data(n, x, y, x1, x2, b, hx, hrun0))
    case Nt.Test.fwd{} _ hrun0:
      Equal.trans(Bool, StepsResult(n, rx, x1, x2, y1, y2, Cd.Kind.is(13, rx)), TestVal(Ma.Op.kind{}, x1, x2, 13, 1), b,
        step1.xkk(Ma.Op.kind{}, n, rx, ry, x1, x2, y1, y2, 13, 1, hr),
        sound.fwd(n, x, y, x1, x2, b, hx, hrun0))
    case Nt.Test.arr{} _ hrun0:
      Equal.trans(Bool, StepsResult(n, rx, x1, x2, y1, y2, [Cd.Step.need{Ma.Op.high{}, rx, Cd.Const(2147483648, 2147483648)}]),
        TestVal(Ma.Op.high{}, x1, x2, 2147483648, 2147483648), b,
        step1.xkk(Ma.Op.high{}, n, rx, ry, x1, x2, y1, y2, 2147483648, 2147483648, hr),
        sound.arr(n, x, y, x1, x2, b, hx, hrun0))
    case Nt.Test.unique{} _ hrun0:
      Equal.trans(Bool, StepsResult(n, rx, x1, x2, y1, y2, [Cd.Step.need{Ma.Op.high{}, rx, Cd.Const(64, 64)}]), TestVal(Ma.Op.high{}, x1, x2, 64, 64), b,
        step1.xkk(Ma.Op.high{}, n, rx, ry, x1, x2, y1, y2, 64, 64, hr),
        sound.unique(n, x, y, x1, x2, b, hx, hrun0))
