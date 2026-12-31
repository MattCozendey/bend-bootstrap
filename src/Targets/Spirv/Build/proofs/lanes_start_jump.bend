# The start of a program jumps to its main, and that jump has no mark
# ===================================================================
#
# The bodies of the runtime and of the start go into the program by ../impl.bend, which marks nothing. So the words of the start are not
# those that Fun.here of ../../Link/proofs/layout.bend gives when the program has marks.

import Base
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Compiler/Naive/impl.bend as Nv
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Build/impl.bend as Bd
import ../../../../Program/impl.bend as Pg
import ../../Machine/impl.bend as Ma
import ../../Code/impl.bend as Cd

def Kn() -> Bd.Known:
  Bd.Known{0n, Nm.Trie.set(Nv.Sig, Pg.Program.name.main(), Some{Nv.Sig.run{}}, Nm.Trie.empty{}), Nm.Trie.empty{}, False{}}

def Op.is_jump(o: Ma.Op) -> Bool:
  match o:
    case Ma.Op.jump{}:
      True{}
    case Ma.Op.jump_one{}:
      True{}
    case Ma.Op.jump_two{}:
      True{}
    case _:
      False{}

def Word.is_def(d: Cd.Word32) -> Bool:
  match d:
    case Cd.Word32.fn{Nt.Fn.def{_, _, _}}:
      True{}
    case _:
      False{}

def Instrs.go(xs: List<&2, Cd.Instr>) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{Cd.Instr{o, _, _, _, d}, rest}:
      Bool.or(Bool.and(Op.is_jump(o), Word.is_def(d)), Instrs.go(rest))

def Out.go(o: Cd.Out) -> Bool:
  match o:
    case Cd.Out{_, _, xs}:
      Instrs.go(xs)

def Funs.go(fs: List<&2, Nt.Fun>) -> Bool:
  match fs:
    case Nil{}:
      False{}
    case Con{Nt.Fun{_, +n, c}, rest}:
      Bool.or(Out.go(Cd.Ins.code(c, n, Cd.Out{0, n, Nil{}})), Funs.go(rest))

# FACT: a function of the start jumps to a function of a def
def start.jumps() -> {Funs.go(Bd.Start.funs(Kn())) == True{} : Bool}:
  {==}
