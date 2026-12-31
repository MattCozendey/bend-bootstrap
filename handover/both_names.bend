import Base
# A home with a hoisted frame, its blocks and the new ones: their names are not those of their places, so no Ss.Fix with both is Ss.Fix.fine (282 of 282, solver)
import ../src/Compiler/Native/impl.bend as Nt
import ../src/Compiler/Flow/impl.bend as Fl
import ../src/Compiler/Flow/spec.bend as Fs
import ../src/Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../src/Compiler/Select/proofs/sim_spec.bend as Ss
import ../src/Shared/shared.bend as Sd
import ../src/Targets/Spirv/Build/group.bend as Gb

def Key() -> List<&2, Word(8n)>:
  [Sd.Byte.from_u32(102)]

def H() -> Nt.Home:
  Nt.Home.def{Nt.Side.call{}, Key()}

def F(+u: Nat) -> Nt.Fn:
  Nt.Fn.def{Nt.Side.call{}, Key(), u}

def L(i: Nat) -> Fl.Atom:
  Fl.Atom.loc{i}

# 0: calls itself, and F(1) waits. F(1) pushes F(2), which does not need the value, and calls again with it. F(2) pushes F(3), and calls with what it has
def Bs() -> List<&2, Fl.Block>:
  [Fl.Block{F(0n), Fl.Way.run{}, 1n, Fl.Code.push{F(1n), [L(0n)], Fl.Code.jump{F(0n), [L(0n)]}}},
    Fl.Block{F(1n), Fl.Way.frame{}, 2n, Fl.Code.push{F(2n), [L(1n)], Fl.Code.jump{F(0n), [L(0n)]}}},
    Fl.Block{F(2n), Fl.Way.frame{}, 2n, Fl.Code.push{F(3n), [L(0n)], Fl.Code.jump{F(0n), [L(1n)]}}},
    Fl.Block{F(3n), Fl.Way.frame{}, 2n, Fl.Code.ret{L(1n)}}]

def Early() -> List<&2, Fl.Block>:
  Gb.Blocks.early(Bs(), Gb.Blocks.hoists(Bs()))

def is_new() -> {List.length(&2, Fl.Block, Early()) == 2n : Nat}:
  {==}

def old.named() -> {Fs.Blocks.are_of(Bs(), H(), 0n) == True{} : Bool}:
  {==}

def both.named() -> {Fs.Blocks.are_of(List.append(&2, Fl.Block, Bs(), Early()), H(), 0n) == False{} : Bool}:
  {==}

# so no Fix with both versions is fine
def Both() -> List<&2, Fs.Part>:
  [Fs.Part{H(), List.append(&2, Fl.Block, Bs(), Early())}]

def parts() -> {Fs.Parts.are_named(Both()) == False{} : Bool}:
  {==}
