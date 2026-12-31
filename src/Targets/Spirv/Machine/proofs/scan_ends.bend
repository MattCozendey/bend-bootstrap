# A turn of a scan stays at its instruction, or no scan is at work after it
# =========================================================================
#
# At.follow and At.copy of ../group.bend say what is left of a scan. LEMMA ends: after a turn at the marked instruction of Rt.scan the machine is at the same instruction, or both words are 0. It needs nothing of the memory.
# LEMMA other: a turn at the mark of Rt.slide, or at the start of a block, leaves both as they are.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../impl.bend as Ma
import ../group.bend as G
import ./run.bend as R
import ./group_turn.bend as Gt
import ./lane_same.bend as La
import ./known.bend as Kn
import ./known_law.bend as Kl
import ./known_paths.bend as Kp
import ./bulk_touched.bend as Bt

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# 5: a word that is not 0
def Vars() -> List<&2, Kn.Var>:
  Con{Kn.Var{Ma.Next(), Kn.Fact.none{}}, Con{Kn.Var{G.On(), Bt.Num(1)}, Bt.Vars()}}

# the word of the scan that follows a cell, and how many words of a cell are left
def Cells(+follow: Kn.Fact, +copy: Kn.Fact) -> List<&2, Kn.Cell>:
  [Kn.Cell{[4], G.At.follow(), follow}, Kn.Cell{[4], G.At.copy(), copy}]

# the first words of control and the frame are none of those behind the machine
def Fars() -> List<&2, Kn.Far>:
  [Kn.Far{Nil{}, 64, [4], 128}, Kn.Far{[3], 8, [4], 128}]

def Side(+k: U32) -> Kn.Side:
  Kn.Side{[5], Bt.Rules(), [Kn.Cell{[1], 0, Bt.Num(189)}, Kn.Cell{[1], 1, Bt.Num(k)}, Kn.Cell{[1], 2, Bt.Num(0)}]}

def Ends(+k: U32, +follow: Kn.Fact, +copy: Kn.Fact) -> Kp.Ends():
  Kp.Code.paths(G.Group.turn(), 0, 0, [Kn.Env{Vars(), Cells(follow, copy)}], Fars(), Side(k), [Ma.Next(), Ma.Pc()], 61)

# the machine is at the same instruction, or both words are 0
def Env.ends(e: Kn.Env) -> Bool:
  match e:
    case Kn.Env{+v, +c}:
      Bool.or(Kp.Fact.same(Kn.Vars.get(v, Ma.Pc()), Bt.Sym(1)), Kp.Cells.same(c, Cells(Bt.Num(0), Bt.Num(0))))

def All.end(ps: Kp.Envs()) -> Bool:
  match ps:
    case Nil{}:
      True{}
    case Con{e, rest}:
      Bool.and(Env.ends(e), All.end(rest))

def End(m: Kp.Ends()) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{ps}:
      All.end(ps)

def copies() -> Yes(End(Ends(2, Kn.Fact.none{}, Bt.Sym(5)))):
  {==}

def follows() -> Yes(End(Ends(2, Bt.Sym(5), Bt.Num(0)))):
  {==}

def looks() -> Yes(End(Ends(2, Bt.Num(0), Bt.Num(0)))):
  {==}

# slide and early: both words stay. 6 and 7: what they are
def Cells.stay(ps: Kp.Envs()) -> Bool:
  match ps:
    case Nil{}:
      True{}
    case Con{Kn.Env{_, c}, rest}:
      Bool.and(Kp.Cells.same(c, Cells(Bt.Sym(6), Bt.Sym(7))), Cells.stay(rest))

def Stay(m: Kp.Ends()) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{ps}:
      Cells.stay(ps)

def slides() -> Yes(Stay(Ends(1, Bt.Sym(6), Bt.Sym(7)))):
  {==}

def starts() -> Yes(Stay(Ends(3, Bt.Sym(6), Bt.Sym(7)))):
  {==}
