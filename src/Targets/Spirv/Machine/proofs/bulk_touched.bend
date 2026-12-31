# Which words a turn at a marked instruction touches
# ==================================================
#
# LEMMA touches, for each of the three (k: 1 Slide, 2 Scan, 3 Go.early): of control only the words 16 to 63, the first four locals of the frame, and the four words of a scan behind the machine.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../impl.bend as Ma
import ../group.bend as G
import ./bulk_slide.bend as Bs
import ./marked_turn.bend as Mt
import ./together.bend as T
import ./known.bend as Kn
import ./known_law.bend as Kl
import ./known_touches.bend as Kt

def Us() -> Data:
  List<&2, U32>

def Num(+x: U32) -> Kn.Fact:
  Kn.Fact.one{Nil{}, [x]}

def Sym(+k: U32) -> Kn.Fact:
  Kn.Fact.one{[k], [0]}

# 1: the place of the instruction, 2: the frame, 3: its first local in control, 4: where the words behind the machine start
def Vars() -> List<&2, Kn.Var>:
  [Kn.Var{Ma.Pc(), Sym(1)}, Kn.Var{Ma.Fp(), Sym(2)}, Kn.Var{G.Rel(), Sym(4)}, Kn.Var{G.Goes(), Num(0)}, Kn.Var{G.Again(), Num(0)}, Kn.Var{Ma.Code(), Kn.Fact.none{}}, Kn.Var{Ma.PA(), Kn.Fact.none{}}, Kn.Var{Ma.PB(), Kn.Fact.none{}}, Kn.Var{Ma.Many.var(), Kn.Fact.none{}},
    Kn.Var{Ma.W(), Kn.Fact.none{}}, Kn.Var{Ma.U(), Kn.Fact.none{}}]

def Env() -> Kn.Env:
  Kn.Env{Vars(), Nil{}}

def Rules() -> List<&2, Kn.Rule>:
  [Kn.Rule{8, [2], 0, Nil{}, 1, [3], 0}, Kn.Rule{8, [2], 1, Nil{}, 1, [3], 2}, Kn.Rule{8, [2], 2, Nil{}, 1, [3], 4}, Kn.Rule{8, [2], 3, Nil{}, 1, [3], 6}]

def Side(+k: U32) -> Kn.Side:
  Kn.Side{Nil{}, Rules(), [Kn.Cell{[1], 0, Num(189)}, Kn.Cell{[1], 1, Num(k)}, Kn.Cell{[1], 2, Num(0)}]}

def Zones() -> Kt.Zones():
  [Kt.Zone{Nil{}, 16, 48}, Kt.Zone{[3], 0, 8}, Kt.Zone{[4], 96, 4}]

def Fair(+k: U32, +zs: Kt.Zones()) -> Data:
  Kt.Yes(Kt.Code.fair(G.Group.turn(), 0, 0, Env(), Nil{}, Side(k), zs))

def Moves() -> Kt.Zones():
  Con{Kt.Zone.cells{}, Zones()}

def fair.slide() -> Fair(1, Moves()):
  {==}

def fair.scan() -> Fair(2, Moves()):
  {==}

# the turn at the start of a block touches no memory
def fair.early() -> Fair(3, Zones()):
  {==}
