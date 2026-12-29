import Base
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/tree.bend as Tt
import ../impl.bend as Ma

# The constants of the machine shader, computed in small pieces
# =============================================================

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

def Ka() -> List<&2, U32>:
  [0, 1, 2, 4, 7, 6, 64, 8, 9, 10, 4294967295]

def Kh() -> List<&2, U32>:
  [0, 1, 2, 4, 7, 6, 64, 8, 9, 10, 4294967295, 3, 12, 255]

def K1() -> List<&2, U32>:
  [0, 1, 2, 4, 7, 6, 64, 8, 9, 10, 4294967295, 3, 12, 255, 127, 32, 31]

def K2() -> List<&2, U32>:
  [0, 1, 2, 4, 7, 6, 64, 8, 9, 10, 4294967295, 3, 12, 255, 127, 32, 31, 16, 29, 4294967288, 4294967231, 8336, 128, 18]

def K3() -> List<&2, U32>:
  [0, 1, 2, 4, 7, 6, 64, 8, 9, 10, 4294967295, 3, 12, 255, 127, 32, 31, 16, 29, 4294967288, 4294967231, 8336, 128, 18, 8208, 656, 15, 13, 3344, 16777215, 2192, 16777216, 80]

def Kfadd() -> List<&2, U32>:
  [0, 1, 2, 4, 7, 6, 64, 8, 9, 10, 4294967295, 3, 12, 255, 127, 32, 31, 16, 29, 4294967288, 4294967231, 8336, 128, 18, 8208, 656, 15, 13, 3344, 16777215, 2192, 16777216, 80, 71, 73, 72, 2147483648, 2147483647, 2139095040, 23, 8388607, 254, 2143289344, 1000]

def Kftimes() -> List<&2, U32>:
  [0, 1, 2, 4, 7, 6, 64, 8, 9, 10, 4294967295, 3, 12, 255, 127, 32, 31, 16, 29, 4294967288, 4294967231, 8336, 128, 18, 8208, 656, 15, 13, 3344, 16777215, 2192, 16777216, 80, 71, 73, 72, 2147483648, 2147483647, 2139095040, 23, 8388607, 254, 2143289344, 1000, 75, 74, 24, 132, 126]

def Kfroot() -> List<&2, U32>:
  [0, 1, 2, 4, 7, 6, 64, 8, 9, 10, 4294967295, 3, 12, 255, 127, 32, 31, 16, 29, 4294967288, 4294967231, 8336, 128, 18, 8208, 656, 15, 13, 3344, 16777215, 2192, 16777216, 80, 71, 73, 72, 2147483648, 2147483647, 2139095040, 23, 8388607, 254, 2143289344, 1000, 75, 74, 24, 132, 126, 76, 873, 8388608, 4194304, 2097152, 1048576, 524288, 262144, 131072, 65536, 32768, 16384, 8192, 4096, 2048, 1024, 512, 256, 367]

def KS() -> List<&2, U32>:
  [0, 1, 2, 4, 7, 6, 64, 8, 9, 10, 4294967295, 3, 12, 255, 127, 32, 31, 16, 29, 4294967288, 4294967231, 8336, 128, 18, 8208, 656, 15, 13, 3344, 16777215, 2192, 16777216, 80, 71, 73, 72, 2147483648, 2147483647, 2139095040, 23, 8388607, 254, 2143289344, 1000, 75, 74, 24, 132, 126, 76, 873, 8388608, 4194304, 2097152, 1048576, 524288, 262144, 131072, 65536, 32768, 16384, 8192, 4096, 2048, 1024, 512, 256, 367, 79, 1258291200, 1065353216, 77, 150, 158]

def ks.seq(c: Sh.Code, +k: Sh.Code, +ks: List<&2, U32>) -> {Sh.Code.ks(Seq(c, k), ks) == Sh.Code.ks(k, Sh.Code.ks(c, ks)) : List<&2, U32>}:
  match c:
    case Sh.Code.end{}:
      {==}
    case Sh.Code.set{_, e, d}:
      ks.seq(d, k, Sh.Exp.ks(e, ks))
    case Sh.Code.put{_, i, e, d}:
      ks.seq(d, k, Sh.Exp.ks(e, Sh.Exp.ks(i, ks)))
    case Sh.Code.if{t, a, b, d}:
      ks.seq(d, k, Sh.Code.ks(b, Sh.Code.ks(a, Sh.Exp.ks(t, ks))))
    case Sh.Code.switch{e, cs, d}:
      ks.seq(d, k, Sh.Code.ks(cs, Sh.Exp.ks(e, ks)))
    case Sh.Code.case{a, cs}:
      ks.seq(cs, k, Sh.Code.ks(a, ks))

def ks.cases.app(xs: List<&2, Ma.Op>, +ys: List<&2, Ma.Op>, +ks: List<&2, U32>) ->
  {Sh.Code.ks(Ma.Ops.cases(List.append(&2, Ma.Op, xs, ys)), ks) == Sh.Code.ks(Ma.Ops.cases(ys), Sh.Code.ks(Ma.Ops.cases(xs), ks)) : List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{o, rest}:
      ks.cases.app(rest, ys, Sh.Code.ks(Ma.Op.code(o), ks))

def ks.a() -> {Sh.Exp.ks(T(Ma.Machine.shader()), Sh.Code.ks(A(Ma.Machine.shader()), [0, 1])) == Ka() : List<&2, U32>}:
  {==}

def ks.h() -> {Sh.Code.ks(Turn.head(), Ka()) == Kh() : List<&2, U32>}:
  {==}

def ks.o1() -> {Sh.Code.ks(Ma.Ops.cases(Ops1()), Sh.Exp.ks(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Kh())) == K1() : List<&2, U32>}:
  {==}

def ks.o2() -> {Sh.Code.ks(Ma.Ops.cases(Ops2()), K1()) == K2() : List<&2, U32>}:
  {==}

def ks.o3() -> {Sh.Code.ks(Ma.Ops.cases(Ops3()), K2()) == K3() : List<&2, U32>}:
  {==}

def ks.o4() -> {Sh.Code.ks(Ma.Ops.cases(Ops4()), K3()) == K3() : List<&2, U32>}:
  {==}

def ks.ops() -> {Sh.Code.ks(Ma.Ops.cases(Ma.Ops.all()), Sh.Exp.ks(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Kh())) == K3() : List<&2, U32>}:
  +s0 = Sh.Exp.ks(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Kh())
  +all_app = List.append(&2, Ma.Op, Ops1(), List.append(&2, Ma.Op, Ops2(), List.append(&2, Ma.Op, Ops3(), Ops4())))
  Equal.trans(List<&2, U32>, Sh.Code.ks(Ma.Ops.cases(Ma.Ops.all()), s0), Sh.Code.ks(Ma.Ops.cases(all_app), s0), K3(),
    Equal.cong(List<&2, Ma.Op>, List<&2, U32>, xs => Sh.Code.ks(Ma.Ops.cases(xs), s0), Ma.Ops.all(), all_app, ops.split()),
    Equal.trans(List<&2, U32>, Sh.Code.ks(Ma.Ops.cases(all_app), s0), Sh.Code.ks(Ma.Ops.cases(List.append(&2, Ma.Op, Ops2(), List.append(&2, Ma.Op, Ops3(), Ops4()))), Sh.Code.ks(Ma.Ops.cases(Ops1()), s0)), K3(),
      ks.cases.app(Ops1(), List.append(&2, Ma.Op, Ops2(), List.append(&2, Ma.Op, Ops3(), Ops4())), s0),
      Equal.trans(List<&2, U32>, Sh.Code.ks(Ma.Ops.cases(List.append(&2, Ma.Op, Ops2(), List.append(&2, Ma.Op, Ops3(), Ops4()))), Sh.Code.ks(Ma.Ops.cases(Ops1()), s0)),
        Sh.Code.ks(Ma.Ops.cases(List.append(&2, Ma.Op, Ops2(), List.append(&2, Ma.Op, Ops3(), Ops4()))), K1()), K3(),
        Equal.cong(List<&2, U32>, List<&2, U32>, ks => Sh.Code.ks(Ma.Ops.cases(List.append(&2, Ma.Op, Ops2(), List.append(&2, Ma.Op, Ops3(), Ops4()))), ks), Sh.Code.ks(Ma.Ops.cases(Ops1()), s0), K1(), ks.o1()),
        Equal.trans(List<&2, U32>, Sh.Code.ks(Ma.Ops.cases(List.append(&2, Ma.Op, Ops2(), List.append(&2, Ma.Op, Ops3(), Ops4()))), K1()),
          Sh.Code.ks(Ma.Ops.cases(List.append(&2, Ma.Op, Ops3(), Ops4())), Sh.Code.ks(Ma.Ops.cases(Ops2()), K1())), K3(),
          ks.cases.app(Ops2(), List.append(&2, Ma.Op, Ops3(), Ops4()), K1()),
          Equal.trans(List<&2, U32>, Sh.Code.ks(Ma.Ops.cases(List.append(&2, Ma.Op, Ops3(), Ops4())), Sh.Code.ks(Ma.Ops.cases(Ops2()), K1())),
            Sh.Code.ks(Ma.Ops.cases(List.append(&2, Ma.Op, Ops3(), Ops4())), K2()), K3(),
            Equal.cong(List<&2, U32>, List<&2, U32>, ks => Sh.Code.ks(Ma.Ops.cases(List.append(&2, Ma.Op, Ops3(), Ops4())), ks), Sh.Code.ks(Ma.Ops.cases(Ops2()), K1()), K2(), ks.o2()),
            Equal.trans(List<&2, U32>, Sh.Code.ks(Ma.Ops.cases(List.append(&2, Ma.Op, Ops3(), Ops4())), K2()),
              Sh.Code.ks(Ma.Ops.cases(Ops4()), Sh.Code.ks(Ma.Ops.cases(Ops3()), K2())), K3(),
              ks.cases.app(Ops3(), Ops4(), K2()),
              Equal.trans(List<&2, U32>, Sh.Code.ks(Ma.Ops.cases(Ops4()), Sh.Code.ks(Ma.Ops.cases(Ops3()), K2())), Sh.Code.ks(Ma.Ops.cases(Ops4()), K3()), K3(),
                Equal.cong(List<&2, U32>, List<&2, U32>, ks => Sh.Code.ks(Ma.Ops.cases(Ops4()), ks), Sh.Code.ks(Ma.Ops.cases(Ops3()), K2()), K3(), ks.o3()), ks.o4())))))))

def ks.fadd() -> {Sh.Code.ks(Fl.add(), Sh.Exp.ks(Ma.Until(1), Sh.Code.ks(Ma.End(), Sh.Exp.ks(Tested.e2(), Sh.Code.ks(Tested.b1(), Sh.Exp.ks(Tested.e1(), K3())))))) == Kfadd() : List<&2, U32>}:
  {==}

def ks.ftimes() -> {Sh.Code.ks(Fl.times(), Sh.Exp.ks(Ma.Until(3), Kfadd())) == Kftimes() : List<&2, U32>}:
  {==}

def ks.froot() -> {Sh.Code.ks(Ma.Float.root(), Sh.Exp.ks(Ma.Until(4), Kftimes())) == Kfroot() : List<&2, U32>}:
  {==}

def ks.frest() -> {Sh.Code.ks(Turn.tail(), Sh.Code.ks(Ma.Given(), Sh.Code.ks(Ma.Give(), Sh.Code.ks(Ma.End(), Sh.Code.ks(Ma.End(), Sh.Code.ks(Fl.rest(), Kfroot())))))) == KS() : List<&2, U32>}:
  {==}

def ks.sw(+e: Sh.Exp, +cs: Sh.Code, +d: Sh.Code, +ks: List<&2, U32>) ->
  {Sh.Code.ks(Sh.Code.switch{e, cs, d}, ks) == Sh.Code.ks(d, Sh.Code.ks(cs, Sh.Exp.ks(e, ks))) : List<&2, U32>}:
  {==}

def ks.if(+t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +ks: List<&2, U32>) ->
  {Sh.Code.ks(Sh.Code.if{t, a, b, d}, ks) == Sh.Code.ks(d, Sh.Code.ks(b, Sh.Code.ks(a, Sh.Exp.ks(t, ks)))) : List<&2, U32>}:
  {==}

def ks.tested() -> {Sh.Code.ks(Ma.Tested(Turn.tail()), K3()) == KS() : List<&2, U32>}:
  +e1 = Tested.e1()
  +b1 = Tested.b1()
  +e2 = Tested.e2()
  +c_f3 : Sh.Code = Sh.Code.if{Ma.Until(4), Ma.Float.root(), Fl.rest(), Ma.End()}
  +c_f2 : Sh.Code = Sh.Code.if{Ma.Until(3), Fl.times(), Fl.b3(), Ma.End()}
  +c_f1 : Sh.Code = Sh.Code.if{Ma.Until(1), Fl.add(), Fl.b2(), Ma.Give()}
  +c_t2 : Sh.Code = Sh.Code.if{e2, Ma.End(), Ma.Floats(), Ma.Given()}
  +c_t1 : Sh.Code = Sh.Code.if{e1, b1, c_t2, Turn.tail()}
  +s0 = Sh.Exp.ks(Ma.Until(1), Sh.Code.ks(Ma.End(), Sh.Exp.ks(e2, Sh.Code.ks(b1, Sh.Exp.ks(e1, K3())))))
  +s1 = Sh.Code.ks(Fl.add(), s0)
  +h_b3 : {Sh.Code.ks(Fl.b3(), Kftimes()) == Sh.Code.ks(Ma.End(), Sh.Code.ks(Fl.rest(), Kfroot())) : List<&2, U32>} =
    Equal.trans(List<&2, U32>, Sh.Code.ks(Fl.b3(), Kftimes()), Sh.Code.ks(c_f3, Kftimes()), Sh.Code.ks(Ma.End(), Sh.Code.ks(Fl.rest(), Kfroot())),
      Equal.cong(Sh.Code, List<&2, U32>, c => Sh.Code.ks(c, Kftimes()), Fl.b3(), c_f3, {==}),
      Equal.trans(List<&2, U32>, Sh.Code.ks(c_f3, Kftimes()), Sh.Code.ks(Ma.End(), Sh.Code.ks(Fl.rest(), Sh.Code.ks(Ma.Float.root(), Sh.Exp.ks(Ma.Until(4), Kftimes())))), Sh.Code.ks(Ma.End(), Sh.Code.ks(Fl.rest(), Kfroot())),
        ks.if(Ma.Until(4), Ma.Float.root(), Fl.rest(), Ma.End(), Kftimes()),
        Equal.cong(List<&2, U32>, List<&2, U32>, ks => Sh.Code.ks(Ma.End(), Sh.Code.ks(Fl.rest(), ks)), Sh.Code.ks(Ma.Float.root(), Sh.Exp.ks(Ma.Until(4), Kftimes())), Kfroot(), ks.froot())))
  +h_b2 : {Sh.Code.ks(Fl.b2(), Kfadd()) == Sh.Code.ks(Ma.End(), Sh.Code.ks(Ma.End(), Sh.Code.ks(Fl.rest(), Kfroot()))) : List<&2, U32>} =
    Equal.trans(List<&2, U32>, Sh.Code.ks(Fl.b2(), Kfadd()), Sh.Code.ks(c_f2, Kfadd()), Sh.Code.ks(Ma.End(), Sh.Code.ks(Ma.End(), Sh.Code.ks(Fl.rest(), Kfroot()))),
      Equal.cong(Sh.Code, List<&2, U32>, c => Sh.Code.ks(c, Kfadd()), Fl.b2(), c_f2, {==}),
      Equal.trans(List<&2, U32>, Sh.Code.ks(c_f2, Kfadd()), Sh.Code.ks(Ma.End(), Sh.Code.ks(Fl.b3(), Sh.Code.ks(Fl.times(), Sh.Exp.ks(Ma.Until(3), Kfadd())))), Sh.Code.ks(Ma.End(), Sh.Code.ks(Ma.End(), Sh.Code.ks(Fl.rest(), Kfroot()))),
        ks.if(Ma.Until(3), Fl.times(), Fl.b3(), Ma.End(), Kfadd()),
        Equal.trans(List<&2, U32>, Sh.Code.ks(Ma.End(), Sh.Code.ks(Fl.b3(), Sh.Code.ks(Fl.times(), Sh.Exp.ks(Ma.Until(3), Kfadd())))), Sh.Code.ks(Ma.End(), Sh.Code.ks(Fl.b3(), Kftimes())), Sh.Code.ks(Ma.End(), Sh.Code.ks(Ma.End(), Sh.Code.ks(Fl.rest(), Kfroot()))),
          Equal.cong(List<&2, U32>, List<&2, U32>, ks => Sh.Code.ks(Ma.End(), Sh.Code.ks(Fl.b3(), ks)), Sh.Code.ks(Fl.times(), Sh.Exp.ks(Ma.Until(3), Kfadd())), Kftimes(), ks.ftimes()),
          Equal.cong(List<&2, U32>, List<&2, U32>, ks => Sh.Code.ks(Ma.End(), ks), Sh.Code.ks(Fl.b3(), Kftimes()), Sh.Code.ks(Ma.End(), Sh.Code.ks(Fl.rest(), Kfroot())), h_b3))))
  +h_fl : {Sh.Code.ks(Ma.Floats(), Sh.Code.ks(Ma.End(), Sh.Exp.ks(e2, Sh.Code.ks(b1, Sh.Exp.ks(e1, K3()))))) == Sh.Code.ks(Ma.Give(), Sh.Code.ks(Ma.End(), Sh.Code.ks(Ma.End(), Sh.Code.ks(Fl.rest(), Kfroot())))) : List<&2, U32>} =
    Equal.trans(List<&2, U32>, Sh.Code.ks(Ma.Floats(), Sh.Code.ks(Ma.End(), Sh.Exp.ks(e2, Sh.Code.ks(b1, Sh.Exp.ks(e1, K3()))))),
      Sh.Code.ks(c_f1, Sh.Code.ks(Ma.End(), Sh.Exp.ks(e2, Sh.Code.ks(b1, Sh.Exp.ks(e1, K3()))))),
      Sh.Code.ks(Ma.Give(), Sh.Code.ks(Ma.End(), Sh.Code.ks(Ma.End(), Sh.Code.ks(Fl.rest(), Kfroot())))),
      Equal.cong(Sh.Code, List<&2, U32>, c => Sh.Code.ks(c, Sh.Code.ks(Ma.End(), Sh.Exp.ks(e2, Sh.Code.ks(b1, Sh.Exp.ks(e1, K3()))))), Ma.Floats(), c_f1, floats.eq()),
      Equal.trans(List<&2, U32>, Sh.Code.ks(c_f1, Sh.Code.ks(Ma.End(), Sh.Exp.ks(e2, Sh.Code.ks(b1, Sh.Exp.ks(e1, K3()))))),
        Sh.Code.ks(Ma.Give(), Sh.Code.ks(Fl.b2(), s1)),
        Sh.Code.ks(Ma.Give(), Sh.Code.ks(Ma.End(), Sh.Code.ks(Ma.End(), Sh.Code.ks(Fl.rest(), Kfroot())))),
        ks.if(Ma.Until(1), Fl.add(), Fl.b2(), Ma.Give(), Sh.Code.ks(Ma.End(), Sh.Exp.ks(e2, Sh.Code.ks(b1, Sh.Exp.ks(e1, K3()))))),
        Equal.trans(List<&2, U32>, Sh.Code.ks(Ma.Give(), Sh.Code.ks(Fl.b2(), s1)), Sh.Code.ks(Ma.Give(), Sh.Code.ks(Fl.b2(), Kfadd())),
          Sh.Code.ks(Ma.Give(), Sh.Code.ks(Ma.End(), Sh.Code.ks(Ma.End(), Sh.Code.ks(Fl.rest(), Kfroot())))),
          Equal.cong(List<&2, U32>, List<&2, U32>, ks => Sh.Code.ks(Ma.Give(), Sh.Code.ks(Fl.b2(), ks)), s1, Kfadd(), ks.fadd()),
          Equal.cong(List<&2, U32>, List<&2, U32>, ks => Sh.Code.ks(Ma.Give(), ks), Sh.Code.ks(Fl.b2(), Kfadd()), Sh.Code.ks(Ma.End(), Sh.Code.ks(Ma.End(), Sh.Code.ks(Fl.rest(), Kfroot()))), h_b2))))
  Equal.trans(List<&2, U32>, Sh.Code.ks(Ma.Tested(Turn.tail()), K3()), Sh.Code.ks(c_t1, K3()), KS(),
    Equal.cong(Sh.Code, List<&2, U32>, c => Sh.Code.ks(c, K3()), Ma.Tested(Turn.tail()), c_t1, tested.eq()),
    Equal.trans(List<&2, U32>, Sh.Code.ks(c_t1, K3()), Sh.Code.ks(Turn.tail(), Sh.Code.ks(c_t2, Sh.Code.ks(b1, Sh.Exp.ks(e1, K3())))), KS(),
      ks.if(e1, b1, c_t2, Turn.tail(), K3()),
      Equal.trans(List<&2, U32>, Sh.Code.ks(Turn.tail(), Sh.Code.ks(c_t2, Sh.Code.ks(b1, Sh.Exp.ks(e1, K3())))),
        Sh.Code.ks(Turn.tail(), Sh.Code.ks(Ma.Given(), Sh.Code.ks(Ma.Floats(), Sh.Code.ks(Ma.End(), Sh.Exp.ks(e2, Sh.Code.ks(b1, Sh.Exp.ks(e1, K3()))))))), KS(),
        Equal.cong(List<&2, U32>, List<&2, U32>, ks => Sh.Code.ks(Turn.tail(), ks), Sh.Code.ks(c_t2, Sh.Code.ks(b1, Sh.Exp.ks(e1, K3()))),
          Sh.Code.ks(Ma.Given(), Sh.Code.ks(Ma.Floats(), Sh.Code.ks(Ma.End(), Sh.Exp.ks(e2, Sh.Code.ks(b1, Sh.Exp.ks(e1, K3())))))),
          ks.if(e2, Ma.End(), Ma.Floats(), Ma.Given(), Sh.Code.ks(b1, Sh.Exp.ks(e1, K3())))),
        Equal.trans(List<&2, U32>, Sh.Code.ks(Turn.tail(), Sh.Code.ks(Ma.Given(), Sh.Code.ks(Ma.Floats(), Sh.Code.ks(Ma.End(), Sh.Exp.ks(e2, Sh.Code.ks(b1, Sh.Exp.ks(e1, K3()))))))),
          Sh.Code.ks(Turn.tail(), Sh.Code.ks(Ma.Given(), Sh.Code.ks(Ma.Give(), Sh.Code.ks(Ma.End(), Sh.Code.ks(Ma.End(), Sh.Code.ks(Fl.rest(), Kfroot())))))), KS(),
          Equal.cong(List<&2, U32>, List<&2, U32>, ks => Sh.Code.ks(Turn.tail(), Sh.Code.ks(Ma.Given(), ks)),
            Sh.Code.ks(Ma.Floats(), Sh.Code.ks(Ma.End(), Sh.Exp.ks(e2, Sh.Code.ks(b1, Sh.Exp.ks(e1, K3()))))),
            Sh.Code.ks(Ma.Give(), Sh.Code.ks(Ma.End(), Sh.Code.ks(Ma.End(), Sh.Code.ks(Fl.rest(), Kfroot())))), h_fl),
          ks.frest()))))

def turn.sw.eq() -> {Turn.sw() == Sh.Code.switch{Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.Ops.cases(Ma.Ops.all()), Ma.Tested(Turn.tail())} : Sh.Code}:
  {==}

def ks.turn() -> {Sh.Code.ks(Ma.Turn(), Ka()) == KS() : List<&2, U32>}:
  +sw : Sh.Code = Sh.Code.switch{Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.Ops.cases(Ma.Ops.all()), Ma.Tested(Turn.tail())}
  Equal.trans(List<&2, U32>, Sh.Code.ks(Ma.Turn(), Ka()), Sh.Code.ks(Seq(Turn.head(), Turn.sw()), Ka()), KS(),
    Equal.cong(Sh.Code, List<&2, U32>, c => Sh.Code.ks(c, Ka()), Ma.Turn(), Seq(Turn.head(), Turn.sw()), turn.split()),
    Equal.trans(List<&2, U32>, Sh.Code.ks(Seq(Turn.head(), Turn.sw()), Ka()), Sh.Code.ks(Turn.sw(), Sh.Code.ks(Turn.head(), Ka())), KS(),
      ks.seq(Turn.head(), Turn.sw(), Ka()),
      Equal.trans(List<&2, U32>, Sh.Code.ks(Turn.sw(), Sh.Code.ks(Turn.head(), Ka())), Sh.Code.ks(Turn.sw(), Kh()), KS(),
        Equal.cong(List<&2, U32>, List<&2, U32>, ks => Sh.Code.ks(Turn.sw(), ks), Sh.Code.ks(Turn.head(), Ka()), Kh(), ks.h()),
        Equal.trans(List<&2, U32>, Sh.Code.ks(Turn.sw(), Kh()), Sh.Code.ks(sw, Kh()), KS(),
          Equal.cong(Sh.Code, List<&2, U32>, c => Sh.Code.ks(c, Kh()), Turn.sw(), sw, turn.sw.eq()),
          Equal.trans(List<&2, U32>, Sh.Code.ks(sw, Kh()), Sh.Code.ks(Ma.Tested(Turn.tail()), Sh.Code.ks(Ma.Ops.cases(Ma.Ops.all()), Sh.Exp.ks(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Kh()))), KS(),
            ks.sw(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.Ops.cases(Ma.Ops.all()), Ma.Tested(Turn.tail()), Kh()),
            Equal.trans(List<&2, U32>, Sh.Code.ks(Ma.Tested(Turn.tail()), Sh.Code.ks(Ma.Ops.cases(Ma.Ops.all()), Sh.Exp.ks(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Kh()))),
              Sh.Code.ks(Ma.Tested(Turn.tail()), K3()), KS(),
              Equal.cong(List<&2, U32>, List<&2, U32>, ks => Sh.Code.ks(Ma.Tested(Turn.tail()), ks),
                Sh.Code.ks(Ma.Ops.cases(Ma.Ops.all()), Sh.Exp.ks(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Kh())), K3(), ks.ops()),
              ks.tested()))))))

def ks.z() -> {Sh.Code.ks(Z(Ma.Machine.shader()), KS()) == KS() : List<&2, U32>}:
  {==}

def shader.parts() -> {Ma.Machine.shader() == Sh.Shader{Ma.Vars.count(), A(Ma.Machine.shader()), T(Ma.Machine.shader()), Ma.Turn(), Z(Ma.Machine.shader())} : Sh.Shader}:
  {==}

def ks.shader.open(+n: U32, +a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code) ->
  {Tt.Shader.ks(Sh.Shader{n, a, t, b, c}) == Sh.Code.ks(c, Sh.Code.ks(b, Sh.Exp.ks(t, Sh.Code.ks(a, [0, 1])))) : List<&2, U32>}:
  {==}

def shader.ks() -> {Tt.Shader.ks(Ma.Machine.shader()) == KS() : List<&2, U32>}:
  +s : Sh.Shader = Sh.Shader{Ma.Vars.count(), A(Ma.Machine.shader()), T(Ma.Machine.shader()), Ma.Turn(), Z(Ma.Machine.shader())}
  Equal.trans(List<&2, U32>, Tt.Shader.ks(Ma.Machine.shader()), Tt.Shader.ks(s), KS(),
    Equal.cong(Sh.Shader, List<&2, U32>, x => Tt.Shader.ks(x), Ma.Machine.shader(), s, shader.parts()),
    Equal.trans(List<&2, U32>, Tt.Shader.ks(s), Sh.Code.ks(Z(Ma.Machine.shader()), Sh.Code.ks(Ma.Turn(), Sh.Exp.ks(T(Ma.Machine.shader()), Sh.Code.ks(A(Ma.Machine.shader()), [0, 1])))), KS(),
      ks.shader.open(Ma.Vars.count(), A(Ma.Machine.shader()), T(Ma.Machine.shader()), Ma.Turn(), Z(Ma.Machine.shader())),
      Equal.trans(List<&2, U32>, Sh.Code.ks(Z(Ma.Machine.shader()), Sh.Code.ks(Ma.Turn(), Sh.Exp.ks(T(Ma.Machine.shader()), Sh.Code.ks(A(Ma.Machine.shader()), [0, 1])))),
        Sh.Code.ks(Z(Ma.Machine.shader()), Sh.Code.ks(Ma.Turn(), Ka())), KS(),
        Equal.cong(List<&2, U32>, List<&2, U32>, ks => Sh.Code.ks(Z(Ma.Machine.shader()), Sh.Code.ks(Ma.Turn(), ks)),
          Sh.Exp.ks(T(Ma.Machine.shader()), Sh.Code.ks(A(Ma.Machine.shader()), [0, 1])), Ka(), ks.a()),
        Equal.trans(List<&2, U32>, Sh.Code.ks(Z(Ma.Machine.shader()), Sh.Code.ks(Ma.Turn(), Ka())), Sh.Code.ks(Z(Ma.Machine.shader()), KS()), KS(),
          Equal.cong(List<&2, U32>, List<&2, U32>, ks => Sh.Code.ks(Z(Ma.Machine.shader()), ks), Sh.Code.ks(Ma.Turn(), Ka()), KS(), ks.turn()),
          ks.z()))))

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
