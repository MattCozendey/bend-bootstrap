# frames in time: the frames of a block, without the levels that it names
# ======================================================================

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ./hoist_spec.bend as H

def Block.codes(b: Fl.Block, h: Nt.Home, all: List<&2, Fl.Block>) -> Bool:
  match b:
    case Fl.Block{_, _, _, c}:
      H.Code.is_framed(c, h, all)

# H.Blocks.are_framed asks for this, and for H.Start.is_below of each block
def Blocks.codes(bs: List<&2, Fl.Block>, +h: Nt.Home, +all: List<&2, Fl.Block>) -> Bool:
  match bs:
    case Nil{}:
      True{}
    case Con{b, rest}:
      Bool.and(Block.codes(b, h, all), Blocks.codes(rest, h, all))

def Parts.codes(ps: List<&2, Fs.Part>) -> Bool:
  match ps:
    case Nil{}:
      True{}
    case Con{Fs.Part{h, +bs}, rest}:
      Bool.and(Blocks.codes(bs, h, bs), Parts.codes(rest))

def Prog.codes(p: Fs.Prog) -> Bool:
  match p:
    case Fs.Prog{+st, ps}:
      Bool.and(Blocks.codes(st, Nt.Home.rt{}, st), Parts.codes(ps))
