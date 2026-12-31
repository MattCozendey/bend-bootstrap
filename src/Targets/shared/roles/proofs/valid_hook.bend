# roles: the program that a role is built from
# ============================================
#
# To a program p a role adds two homes: a block for each frame that can wait (cut.bend), and the hook, which is stuck here. The ordinary
# law says that the functions of this program are valid. The role has its own function in place of the hook.

import Base
import ../../../../Compiler/shared.bend as Cfg
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Select/impl.bend as Sl
import ../cut.bend as Cu
import ./valid_role.bend as R

# a main calls the hook as a function, and a helper gives a value to it
def Hook.way(e: Cu.End) -> Fl.Way:
  match e:
    case Cu.End.value{}:
      Fl.Way.fun{False{}}
    case Cu.End.call{}:
      Fl.Way.frame{}

def Hook.words(e: Cu.End) -> Nat:
  match e:
    case Cu.End.value{}:
      3n
    case Cu.End.call{}:
      2n

def Hook.block(e: Cu.End) -> Fl.Block:
  Fl.Block{Cu.Hook.fn(), Hook.way(e), 1n, Fl.Code.stuck{}}

def Parts.more(+ps: List<&2, Fs.Part>, +e: Cu.End) -> List<&2, Fs.Part>:
  List.append(&2, Fs.Part, ps, [Fs.Part{Cu.Home.cuts(), Cu.Cuts.blocks(Cu.Parts.cuts(ps, 0n, e))}, Fs.Part{Cu.Home.hook(), [Hook.block(e)]}])

def Prog.more(p: Fs.Prog, +e: Cu.End) -> Fs.Prog:
  match p:
    case Fs.Prog{st, +ps}:
      Fs.Prog{st, Parts.more(ps, e)}

# the function g that a role has for the hook takes as many words
def hook.same(~limits: Cfg.Limits, e: Cu.End, +c: Nt.Ins) -> {R.are.same(Sl.Home.funs(~limits, [Hook.block(e)]), [Nt.Fun{Cu.Hook.fn(), Hook.words(e), c}]) == True{} : Bool}:
  match e:
    case Cu.End.value{}:
      {==}
    case Cu.End.call{}:
      {==}
