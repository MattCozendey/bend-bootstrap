import Base
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/tree.bend as Tt
import ../impl.bend as Ma

# Machine shader components and constant table
# ============================================

def A(s: Sh.Shader) -> Sh.Code:
  match s:
    case Sh.Shader{_, a, _, _, _}:
      a

def T(s: Sh.Shader) -> Sh.Exp:
  match s:
    case Sh.Shader{_, _, t, _, _}:
      t

def B(s: Sh.Shader) -> Sh.Code:
  match s:
    case Sh.Shader{_, _, _, b, _}:
      b

def Z(s: Sh.Shader) -> Sh.Code:
  match s:
    case Sh.Shader{_, _, _, _, c}:
      c

def Seq(c: Sh.Code, k: Sh.Code) -> Sh.Code:
  match c:
    case Sh.Code.end{}:
      k
    case Sh.Code.set{v, e, d}:
      Sh.Code.set{v, e, Seq(d, k)}
    case Sh.Code.put{b, i, e, d}:
      Sh.Code.put{b, i, e, Seq(d, k)}
    case Sh.Code.if{t, a, b, d}:
      Sh.Code.if{t, a, b, Seq(d, k)}
    case Sh.Code.switch{e, cs, d}:
      Sh.Code.switch{e, cs, Seq(d, k)}
    case Sh.Code.case{a, cs}:
      Sh.Code.case{a, Seq(cs, k)}

def Ops1() -> List<&2, Ma.Op>:
  [Ma.Op.eq{}, Ma.Op.lt{}, Ma.Op.kind{}, Ma.Op.high{}, Ma.Op.low{}, Ma.Op.near{}, Ma.Op.move{}, Ma.Op.add{}, Ma.Op.sub{}, Ma.Op.mul{}, Ma.Op.div{}, Ma.Op.mod{}, Ma.Op.and{}, Ma.Op.or{}, Ma.Op.xor{}, Ma.Op.shl{}, Ma.Op.shr{}, Ma.Op.ones{}]

def Ops2() -> List<&2, Ma.Op>:
  [Ma.Op.zeros{}, Ma.Op.log{}, Ma.Op.nat_add{}, Ma.Op.nat_mul{}, Ma.Op.nat_sub{}, Ma.Op.tag{}, Ma.Op.half{}, Ma.Op.with_low{}, Ma.Op.slot{}, Ma.Op.plus{}, Ma.Op.minus{}, Ma.Op.span{}, Ma.Op.at{}, Ma.Op.words{}, Ma.Op.keep{}, Ma.Op.own{}, Ma.Op.cons{}, Ma.Op.snoc{}]

def Ops3() -> List<&2, Ma.Op>:
  [Ma.Op.bool{}, Ma.Op.label{}, Ma.Op.build{}, Ma.Op.odd{}, Ma.Op.size{}, Ma.Op.load{}, Ma.Op.byte{}, Ma.Op.flat_get{}, Ma.Op.left{}, Ma.Op.right{}, Ma.Op.from{}, Ma.Op.count{}, Ma.Op.arr{}, Ma.Op.new{}, Ma.Op.move_two{}, Ma.Op.arg{}, Ma.Op.arg_two{}, Ma.Op.call_arg{}]

def Ops4() -> List<&2, Ma.Op>:
  [Ma.Op.call_arg_two{}, Ma.Op.store{}, Ma.Op.put{}, Ma.Op.flat_set{}, Ma.Op.set{}, Ma.Op.cell{}, Ma.Op.cell_two{}, Ma.Op.go{}, Ma.Op.jump{}, Ma.Op.jump_one{}, Ma.Op.jump_two{}, Ma.Op.goto{}, Ma.Op.goto_one{}, Ma.Op.call{}, Ma.Op.call_one{}, Ma.Op.return{}, Ma.Op.host{}]

def ops.split() -> {Ma.Ops.all() == List.append(&2, Ma.Op, Ops1(), List.append(&2, Ma.Op, Ops2(), List.append(&2, Ma.Op, Ops3(), Ops4()))) : List<&2, Ma.Op>}:
  {==}

def Turn.head() -> Sh.Code:
  Ma.Let(Ma.Code(), Sh.Exp.at{3, Ma.V(Ma.Pc())}, Ma.Let(Ma.PA(), Sh.Exp.at{3, Ma.Add(Ma.V(Ma.Pc()), Ma.K(1))}, Ma.Let(Ma.PB(), Sh.Exp.at{3, Ma.Add(Ma.V(Ma.Pc()), Ma.K(2))}, Ma.Let(Ma.PD(), Sh.Exp.at{3, Ma.Add(Ma.V(Ma.Pc()), Ma.K(3))},
    Ma.Let(Ma.PE(), Ma.Shr(Ma.V(Ma.Code()), 12), Ma.Let(Ma.Next(), Ma.Add(Ma.V(Ma.Pc()), Ma.K(4)), Ma.Let(Ma.To(), Ma.V(Ma.Fp()), Ma.Let(Ma.Many.var(), Ma.K(0),
      Ma.Operand(Ma.Shr(Ma.V(Ma.Code()), 8), Ma.PA(), Ma.XL(), Ma.XHi(), Ma.Operand(Ma.Shr(Ma.V(Ma.Code()), 10), Ma.PB(), Ma.YL(), Ma.YHi(),
        Ma.Let(Ma.RL(), Ma.X(), Ma.Let(Ma.RH(), Ma.XH(), Ma.Let(Ma.Code(), Ma.And(Ma.V(Ma.Code()), Ma.K(255)), Ma.End())))))))))))))

def Turn.tail() -> Sh.Code:
  Ma.Let(Ma.Pc(), Ma.V(Ma.Next()), Sh.Code.if{Ma.V(Ma.Left()), Ma.Let(Ma.Left(), Ma.Sub(Ma.V(Ma.Left()), Ma.K(1)), Ma.End()), Ma.Let(Ma.Run(), Ma.K(0), Ma.End()), Ma.End()})

def Turn.sw() -> Sh.Code:
  Sh.Code.switch{Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.Ops.cases(Ma.Ops.all()), Ma.Tested(Turn.tail())}

def turn.split() -> {Ma.Turn() == Seq(Turn.head(), Turn.sw()) : Sh.Code}:
  {==}

def Tested.e1() -> Sh.Exp:
  Ma.Lt(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.K(6))

def Tested.b1() -> Sh.Code:
  Sh.Code.if{Ma.Eq(Ma.V(Ma.Ok()), Ma.Shr(Ma.V(Ma.Code()), 7)), Ma.Let(Ma.Next(), Ma.Add(Ma.V(Ma.Pc()), Ma.V(Ma.PD())), Ma.End()), Ma.End(), Ma.End()}

def Tested.e2() -> Sh.Exp:
  Ma.Lt(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.K(71))

def Fl.add() -> Sh.Code:
  Ma.Let(Ma.YL(), Ma.Xor(Ma.Y(), Ma.Shl(Ma.Eq(Ma.V(Ma.Code()), Ma.K(72)), 31)), Ma.Float.add())

def Fl.times() -> Sh.Code:
  Ma.Float.times(Ma.Eq(Ma.V(Ma.Code()), Ma.K(74)))

def Fl.rest() -> Sh.Code:
  Sh.Code.if{Ma.Until(7), Ma.Float.whole(Ma.Eq(Ma.V(Ma.Code()), Ma.Sub(Ma.K(77), Ma.Shr(Ma.X(), 31)))), Ma.Float.nat(), Ma.End()}

def Fl.b3() -> Sh.Code:
  Sh.Code.if{Ma.Until(4), Ma.Float.root(), Fl.rest(), Ma.End()}

def Fl.b2() -> Sh.Code:
  Sh.Code.if{Ma.Until(3), Fl.times(), Fl.b3(), Ma.End()}

def floats.eq() -> {Ma.Floats() == Sh.Code.if{Ma.Until(1), Fl.add(), Fl.b2(), Ma.Give()} : Sh.Code}:
  {==}

def tested.eq() -> {Ma.Tested(Turn.tail()) == Sh.Code.if{Tested.e1(), Tested.b1(), Sh.Code.if{Tested.e2(), Ma.End(), Ma.Floats(), Ma.Given()}, Turn.tail()} : Sh.Code}:
  {==}

# Constants
# ---------

def KS() -> List<&2, U32>:
  [0, 1, 2, 4, 7, 6, 64, 8, 9, 10, 4294967295, 3, 12, 255, 127, 32, 31, 16, 29, 4294967288, 4294967231, 8336, 128, 18, 8208, 656, 15, 13, 3344, 16777215, 2192, 16777216, 80, 71, 73, 72, 2147483648, 2147483647, 2139095040, 23, 8388607, 254, 2143289344, 1000, 75, 74, 24, 132, 126, 76, 873, 8388608, 4194304, 2097152, 1048576, 524288, 262144, 131072, 65536, 32768, 16384, 8192, 4096, 2048, 1024, 512, 256, 367, 79, 1258291200, 1065353216, 77, 150, 158]

def turn.sw.eq() -> {Turn.sw() == Sh.Code.switch{Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.Ops.cases(Ma.Ops.all()), Ma.Tested(Turn.tail())} : Sh.Code}:
  {==}

def shader.parts() -> {Ma.Machine.shader() == Sh.Shader{Ma.Vars.count(), A(Ma.Machine.shader()), T(Ma.Machine.shader()), Ma.Turn(), Z(Ma.Machine.shader())} : Sh.Shader}:
  {==}

def shader.ks() -> {Tt.Shader.ks(Ma.Machine.shader()) == KS() : List<&2, U32>}:
  {==}

def Ids0() -> Sh.Ids:
  Sh.Ids{KS(), 92}

def ids.of.ks() -> {Tt.Ids.of(KS()) == Ids0() : Sh.Ids}:
  {==}

def ids.open(+s: Sh.Shader) -> {Tt.Shader.ids(s) == Tt.Ids.of(Tt.Shader.ks(s)) : Sh.Ids}:
  {==}

def shader.ids() -> {Tt.Shader.ids(Ma.Machine.shader()) == Ids0() : Sh.Ids}:
  Equal.trans(Sh.Ids, Tt.Shader.ids(Ma.Machine.shader()), Tt.Ids.of(Tt.Shader.ks(Ma.Machine.shader())), Ids0(),
    ids.open(Ma.Machine.shader()),
    Equal.trans(Sh.Ids, Tt.Ids.of(Tt.Shader.ks(Ma.Machine.shader())), Tt.Ids.of(KS()), Ids0(),
      Equal.cong(List<&2, U32>, Sh.Ids, ks => Tt.Ids.of(ks), Tt.Shader.ks(Ma.Machine.shader()), KS(), shader.ks()),
      ids.of.ks()))

def shader.label() -> {Sh.Ids.var(Tt.Shader.ids(Ma.Machine.shader()), Ma.Vars.count()) == 120 : U32}:
  Equal.trans(U32, Sh.Ids.var(Tt.Shader.ids(Ma.Machine.shader()), Ma.Vars.count()), Sh.Ids.var(Ids0(), Ma.Vars.count()), 120,
    Equal.cong(Sh.Ids, U32, ids => Sh.Ids.var(ids, Ma.Vars.count()), Tt.Shader.ids(Ma.Machine.shader()), Ids0(), shader.ids()),
    {==})
