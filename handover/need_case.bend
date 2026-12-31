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

# The first lane with pieces, in the last turns of a dispatch. The memory has 200 pages (34), and the lane uses them all (32, 28). top: its old space ends there now (24, in pages). When the
# dispatch began, a stop needed 120 pages (At.need, 261): since then the lane filled its old space, which takes pages that are there and asks nobody (Grow.put of Code/impl.bend). Its nursery
# has 2 MB from the page 100 on, and is nearly full
def Regs(+top: U32) -> List<&2, Put>:
  [Put{0, 16, 8649240}, Put{0, 18, 8650240}, Put{0, 20, 6553600}, Put{0, 24, U32.shln(top, 16n)}, Put{0, 28, 13107200}, Put{0, 32, 200}, Put{0, 34, 200}, Put{0, 40, 6553600}, Put{0, 42, 6553600}, Put{0, 50, 8650240}, Put{0, 54, 8192},
    Put{0, 261, 120}, Put{1, 130, 16384}, Put{1, 132, 16384}, Put{1, 4097, 1}]

def Vs() -> List<&2, U32>:
  Sets([Put{0, G.Rel(), 160}, Put{0, G.Ent(), 2}, Put{0, G.On(), 1}], Zeros(96n))

# what Jumps does when it is Soon and there are lanes
def Code() -> Sh.Code:
  Sh.Code.if{G.Roomy(), G.Seq(G.Each(~(i => G.Record(i)), G.Entries(), 0), G.Show()), Ma.End(), Ma.End()}

def Reads(m: Maybe<&2, Me.St>) -> List<&2, Maybe<&2, U32>>:
  match m:
    case Some{Me.St{_, +bs}}:
      [Me.Read(bs, 0, 16), Me.Read(bs, 0, 50), Me.Read(bs, 0, 28), Me.Read(bs, 0, 32), Me.Read(bs, 0, 34)]
    case None{}:
      Nil{}

def After(+top: U32) -> List<&2, Maybe<&2, U32>>:
  Reads(Maybe.bind(&2, Mm.Buffers, Me.St, Puts(Regs(top), Some{Empty.buffers()}), bs => Me.Code.run(Code(), 0, 0, 0, Vs(), bs)))

# the old space ends at the page 178: the new nursery ends at 210, so the lane uses 210 pages (32) of 200 (34), and it writes past the end of the memory
def bad() -> {After(178) == [Some{11665408}, Some{13762048}, Some{13762560}, Some{210}, Some{200}] : List<&2, Maybe<&2, U32>>}:
  {==}

# control: at the page 110 the new nursery ends at 142, and all is right
def good() -> {After(110) == [Some{7208960}, Some{9305600}, Some{13107200}, Some{200}, Some{200}] : List<&2, Maybe<&2, U32>>}:
  {==}
