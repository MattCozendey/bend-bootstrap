# roles: the names that the law of a pair reads with
# ==================================================

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../Pair/body.bend as B
import ../../proofs/label_laws.bend as Ll
import ../names.bend as Nm

# Names
# -----

def Labels.of(ks: List<&2, Nm.Name()>, +ns: Nm.Names) -> List<&2, B.Label>:
  match ks:
    case Nil{}:
      Nil{}
    case Con{+k, rest}:
      Con{B.Label{Nm.Names.label(ns, k), k}, Labels.of(rest, ns)}

# the names that the law reads with, for the numbers of ns. fs: those of functions, which only the word
# of an offer has
def Names.of(ns: Nm.Names, fs: List<&2, B.Func>) -> B.Names:
  match ns:
    case Nm.Names{+ls, +gs, +ks, +us}:
      B.Names{Labels.of(ks, Nm.Names{ls, gs, ks, us}), fs}

# the numbers of the frames fs, as the law of a pair reads them
def Funcs.of(fs: List<&2, Nt.Fn>, +ns: Nm.Names) -> List<&2, B.Func>:
  match fs:
    case Nil{}: Nil{}
    case Con{+f, rest}: Con{B.Func{Nm.Names.frame(ns, f), f}, Funcs.of(rest, ns)}

def Names.funcs(ns: Nm.Names) -> List<&2, B.Func>:
  match ns:
    case Nm.Names{+ls, +gs, +ks, +fs}: Funcs.of(fs, Nm.Names{ls, gs, ks, fs})

# all names that the law reads for the program with the names ns
def Names.law(+ns: Nm.Names) -> B.Names:
  Names.of(ns, Names.funcs(ns))

# each of ks is what its number says, and the number has at most 24 bits
def Labels.apart(ks: List<&2, Nm.Name()>, +all: List<&2, B.Label>, +ns: Nm.Names) -> Data:
  match ks:
    case Nil{}:
      Unit
    case Con{+k, rest}:
      +n = Nm.Names.label(ns, k)
      Gc.And({B.Labels.find(all, n) == Some{k} : Maybe<&2, Nm.Name()>}, Gc.And({U32.is_lt(n, 16777216) == True{} : Bool}, Labels.apart(rest, all, ns)))

def Names.fine(ns: Nm.Names) -> Data:
  match ns:
    case Nm.Names{+ls, +gs, +ks, +us}:
      +n = {Nm.Names{ls, gs, ks, us} : Nm.Names}
      Labels.apart(ks, Labels.of(ks, n), n)

def Names.count(ns: Nm.Names) -> Nat:
  match ns:
    case Nm.Names{_, _, ks, _}:
      List.length(&2, Nm.Name(), ks)

# fewer than 2^23 labels share the low 22 bits of their hash with one before them. Both linkers refuse a program that has
# more (Labels.fit of the Link of Spirv, for one). The build of a role must do this for ns, too: with 2^23 + 1 of them two
# labels have one number, and the writer would put the name of another label
def Names.few(ns: Nm.Names) -> Data:
  match ns:
    case Nm.Names{+ls, _, _, _}:
      Ll.Few(ls)

def Names.keys(ns: Nm.Names) -> List<&2, Nm.Name()>:
  match ns:
    case Nm.Names{_, _, ks, _}:
      ks

# LAW: then the names of a program are so
law names.fine:
  for +p: Fs.Prog
  for +few: Names.few(Nm.Prog.names(p))
  Names.fine(Nm.Prog.names(p))
