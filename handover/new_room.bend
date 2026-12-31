import Base
# A new block may ask for more words than its old one: with a limit of 3 words the old blocks of this home fit, and the new ones do not (297 of 297, solver). No test of the compiler asks the new ones (Blocks.hoists of group.bend)
import ../src/Compiler/Native/impl.bend as Nt
import ../src/Compiler/Flow/impl.bend as Fl
import ../src/Shared/shared.bend as Sd
import ../src/Targets/Spirv/Build/group.bend as Gb

def Key() -> List<&2, Word(8n)>:
  [Sd.Byte.from_u32(102)]

def F(+u: Nat) -> Nt.Fn:
  Nt.Fn.def{Nt.Side.call{}, Key(), u}

def L(i: Nat) -> Fl.Atom:
  Fl.Atom.loc{i}

def Bs() -> List<&2, Fl.Block>:
  [Fl.Block{F(0n), Fl.Way.run{}, 1n, Fl.Code.push{F(1n), [L(0n)], Fl.Code.jump{F(0n), [L(0n)]}}},
    Fl.Block{F(1n), Fl.Way.frame{}, 2n, Fl.Code.push{F(2n), [L(1n)], Fl.Code.jump{F(0n), [L(0n)]}}},
    Fl.Block{F(2n), Fl.Way.frame{}, 2n, Fl.Code.push{F(3n), [L(0n)], Fl.Code.jump{F(0n), [L(1n)]}}},
    Fl.Block{F(3n), Fl.Way.frame{}, 2n, Fl.Code.ret{L(1n)}}]

def Fit(bs: List<&2, Fl.Block>, +m: U32) -> Bool:
  match bs:
    case Nil{}:
      True{}
    case Con{b, rest}:
      Fl.Block.fits(b, m) && Fit(rest, m)

def old() -> {Fit(Bs(), 3) == True{} : Bool}:
  {==}

def new() -> {Fit(Gb.Blocks.early(Bs(), Gb.Blocks.hoists(Bs())), 3) == False{} : Bool}:
  {==}
