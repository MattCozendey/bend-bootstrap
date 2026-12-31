import Base
import ../src/Targets/Spirv/Model/shared/shared/tree.bend as Tr
import ../src/Targets/Spirv/Model/shared/memory.bend as Mm
import ../src/Targets/Spirv/Shader/impl.bend as Sh
import ../src/Targets/Spirv/Shader/proofs/meaning.bend as Me
import ../src/Targets/Spirv/Machine/impl.bend as Ma
import ../src/Targets/Spirv/Machine/group.bend as G

type Put is Data:
  Put{b: U32, i: U32, x: U32}

def Puts(xs: List<&2, Put>, bs: Maybe<&2, Mm.Buffers>) -> Maybe<&2, Mm.Buffers>:
  match xs:
    case Nil{}:
      bs
    case Con{Put{+b, +i, +x}, rest}:
      Puts(rest, Maybe.bind(&2, Mm.Buffers, Mm.Buffers, bs, +c => Me.Write(c, b, i, x)))

def Sets(xs: List<&2, Put>, vs: List<&2, U32>) -> List<&2, U32>:
  match xs:
    case Nil{}:
      vs
    case Con{Put{_, +i, +x}, rest}:
      Sets(rest, Me.With(U32, vs, i, 0, x))

def Zeros(n: Nat) -> List<&2, U32>:
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      Con{0, Zeros(p)}

def Empty.buffers() -> Mm.Buffers:
  +e = {Mm.Buffer{4096, Tr.Tree.none{}, Tr.Tree.none{}} : Mm.Buffer}
  +big = {Mm.Buffer{4194304, Tr.Tree.none{}, Tr.Tree.none{}} : Mm.Buffer}
  Mm.Buffers.with(Mm.Buffers.with(Mm.Buffers{Tr.Tree.none{}}, 0, e), 1, big)

# registers of the first lane, by their words: hp is 200 bytes before lim
def Regs(+hp: U32) -> List<&2, Put>:
  [Put{0, 16, hp}, Put{0, 18, 2104832}, Put{0, 20, 2105344}, Put{0, 24, 2105344}, Put{0, 28, 536870912}, Put{0, 32, 1000}, Put{0, 34, 8192}, Put{0, 40, 8192}, Put{0, 42, 2105344}, Put{0, 50, 2104832}, Put{0, 54, 8192},
    Put{0, 261, 100}, Put{1, 130, 16384}, Put{1, 132, 16384}, Put{1, 134, 16384}, Put{1, 136, 16384}, Put{1, 138, 16384}, Put{1, 4097, 1}]

def Vs() -> List<&2, U32>:
  Sets([Put{0, G.Rel(), 160}, Put{0, G.Ent(), 5}, Put{0, G.On(), 1}], Zeros(96n))

# what Jumps does when it is Soon and there are lanes
def Code() -> Sh.Code:
  Sh.Code.if{G.Roomy(), G.Seq(G.Each(~(i => G.Record(i)), G.Entries(), 0), G.Show()), Ma.End(), Ma.End()}

def Reads(m: Maybe<&2, Me.St>) -> List<&2, Maybe<&2, U32>>:
  match m:
    case Some{Me.St{_, +bs}}:
      [Me.Read(bs, 0, 16), Me.Read(bs, 0, 40), Me.Read(bs, 0, 50), Me.Read(bs, 0, 42)]
    case None{}:
      Nil{}

def After(+hp: U32) -> List<&2, Maybe<&2, U32>>:
  Reads(Maybe.bind(&2, Mm.Buffers, Me.St, Puts(Regs(hp), Some{Empty.buffers()}), bs => Me.Code.run(Code(), 0, 0, 0, Vs(), bs)))

# hp 200 bytes before the end: 5 records of 48 bytes. The nursery then starts at 2104872 and ends at 2104832
def bad() -> {After(2104632) == [Some{2104872}, Some{2104872}, Some{2104832}, Some{2105344}] : List<&2, Maybe<&2, U32>>}:
  {==}

# control: hp 400 bytes before the end: a new nursery
def good() -> {After(2104432) == [Some{2105344}, Some{2105344}, Some{4201984}, Some{4202496}] : List<&2, Maybe<&2, U32>>}:
  {==}
