import Base
import ../src/Shared/shared.bend as Sd
import ../src/Compiler/Native/impl.bend as Nt
import ../src/Compiler/Runtime/impl.bend as Rt
import ../src/Compiler/Flow/impl.bend as Fl
import ../src/Compiler/Select/impl.bend as Sl
import ../src/Targets/Pair/Model/impl.bend as F
import ../src/Targets/shared/roles/codec.bend as Cd

def Bs() -> Data:
  List<&2, Word(8n)>

def B() -> Nat:
  127n

def S0() -> Nt.State:
  Nt.State{Nil{}, Nil{}, 1n, 1n, Nil{}}

def Num.is(w: Nt.Wd) -> Nat:
  match w:
    case Nt.Wd.num{n}:
      n
    case _:
      0n

def Wrote.of(r: Nt.Res) -> Maybe<&2, Bs()>:
  match r:
    case Nt.Res.ret{w, Nt.State{m, _, pages, _, _}}:
      Nt.Mem.bytes(Num.is(w), 0n, 32n, m, pages)
    case _:
      None{}

def wrote(x: U32) -> Maybe<&2, Bs()>:
  Wrote.of(Nt.Ins.run(20n, Cd.Field.put(B(), Rt.A(32n), Rt.N(0n), Cd.Exp.u32(x), Nt.Ins.ret{Rt.L(0n)}), Nil{}, S0(), Cd.Codec.funs(B())))

type Got is Data:
  Got{w: Nt.Wd, at: Nt.Wd}
  Got.none{}

def Got.of(r: Nt.Res) -> Got:
  match r:
    case Nt.Res.ret{w, Nt.State{m, _, _, _, _}}:
      Got{w, Nt.Mem.get(m, Cd.Place.at())}
    case _:
      Got.none{}

def Got.from(s: Maybe<&2, Nt.State>) -> Got:
  match s:
    case Some{s0}:
      Got.of(Nt.Ins.run(20n, Cd.Field.get(B(), Rt.A(32n), Rt.N(1n), Nt.Ins.ret{Rt.L(0n)}), Nil{}, s0, Cd.Codec.funs(B())))
    case None{}:
      Got.none{}

# the field after one other byte, with one byte after it
def got(bs: Bs()) -> Got:
  Got.from(Nt.State.write(S0(), 32n, Con{Sd.Byte.from_u32(9), List.append(&2, Word(8n), bs, [Sd.Byte.from_u32(255)])}))

def U32W(x: U32) -> Nt.Wd:
  Sl.Wd.of(Fl.Val.u32{x})

def w0() -> {wrote(0) == Some{F.Field.put(0n, Nil{})} : Maybe<&2, Bs()>}:
  {==}

def w127() -> {wrote(127) == Some{F.Field.put(127n, Nil{})} : Maybe<&2, Bs()>}:
  {==}

def w128() -> {wrote(128) == Some{F.Field.put(128n, Nil{})} : Maybe<&2, Bs()>}:
  {==}

def w300() -> {wrote(300) == Some{F.Field.put(300n, Nil{})} : Maybe<&2, Bs()>}:
  {==}

def wmax() -> {wrote(4294967295) == Some{[Sd.Byte.from_u32(255), Sd.Byte.from_u32(255), Sd.Byte.from_u32(255), Sd.Byte.from_u32(255), Sd.Byte.from_u32(15)]} : Maybe<&2, Bs()>}:
  {==}

def r0() -> {got(F.Field.put(0n, Nil{})) == Got{U32W(0), Nt.Wd.num{2n}} : Got}:
  {==}

def r300() -> {got(F.Field.put(300n, Nil{})) == Got{U32W(300), Nt.Wd.num{3n}} : Got}:
  {==}

def rmax() -> {got([Sd.Byte.from_u32(255), Sd.Byte.from_u32(255), Sd.Byte.from_u32(255), Sd.Byte.from_u32(255), Sd.Byte.from_u32(15)]) == Got{U32W(4294967295), Nt.Wd.num{6n}} : Got}:
  {==}

# must fail
def bad() -> {wrote(300) == Some{F.Field.put(301n, Nil{})} : Maybe<&2, Bs()>}:
  {==}
