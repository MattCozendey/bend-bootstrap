import Base
import ../../Shader/impl.bend as Sh
import ../impl.bend as Ma
import ../group.bend as G
import ./touched.bend as To
import ./control.bend as C

# What the text of the lane machine says of the words of control that it writes
# =============================================================================
#
# Most of these words have a fixed place: a register, or a link of the lane. No register is the word 1 or 2, and no link is in a bank, a parity or a board, so no lane writes there what the
# others read, and none says which module the host runs next. The rest has a place that the machine works out: the solver lists of which variables. For those the proof needs what the machine knows (W4).

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# the word c of the slice is always of its lane alone: registers from 0 on, not the next module and not the turns
def Reg.own(+c: U32) -> Bool:
  U32.is_lt(c, 128) && Bool.not(C.Common(U32.to_nat(c)))

def Word.own(m: Maybe<&2, Nat>, +who: Nat) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{p}:
      Nat.is_eq(p, who)

# so is the link c, for the first lane and for the others, in each bank, and with each number of lanes
def Link.own(+c: U32) -> Bool:
  +j = U32.to_nat(c)
  Word.own(C.Who(C.Links(0n, False{}, 64), j), 1n) && (Word.own(C.Who(C.Links(0n, True{}, 64), j), 1n) && (Word.own(C.Who(C.Links(1n, False{}, 64), j), 2n) && Word.own(C.Who(C.Links(1n, True{}, 64), j), 2n)))

# an index with a fixed place that is the lane's own
def Bin.is_add(o: Sh.Bin) -> Bool:
  match o:
    case Sh.Bin.add{}:
      True{}
    case _:
      False{}

def Exp.own(i: Sh.Exp) -> Bool:
  match i:
    case Sh.Exp.k{c}:
      Reg.own(c)
    case Sh.Exp.op{o, Sh.Exp.var{r}, Sh.Exp.k{c}}:
      Bin.is_add(o) && (U32.is_eq(r, G.Rel()) && Link.own(c))
    case _:
      False{}

def Exp.has(i: Sh.Exp, +fs: List<&2, U32>) -> Bool:
  match i:
    case Sh.Exp.var{u}:
      Bool.not(To.Other(u, fs))
    case Sh.Exp.at{_, x}:
      Exp.has(x, fs)
    case Sh.Exp.op{_, x, y}:
      Exp.has(x, fs) || Exp.has(y, fs)
    case Sh.Exp.ones{x}:
      Exp.has(x, fs)
    case Sh.Exp.pick{c, x, y}:
      Exp.has(c, fs) || (Exp.has(x, fs) || Exp.has(y, fs))
    case _:
      False{}

# one of the links ls
def Exp.link(i: Sh.Exp, +ls: List<&2, U32>) -> Bool:
  match i:
    case Sh.Exp.op{_, Sh.Exp.var{r}, Sh.Exp.k{c}}:
      U32.is_eq(r, G.Rel()) && Bool.not(To.Other(c, ls))
    case _:
      False{}

# a place that a word of a buffer says: the first lane keeps in the link 123 for which buffer the program asked for pages
def Exp.loads(i: Sh.Exp) -> Bool:
  match i:
    case Sh.Exp.at{_, _}:
      True{}
    case Sh.Exp.op{_, x, y}:
      Exp.loads(x) || Exp.loads(y)
    case _:
      False{}

# each word of control that the sites write has a fixed place of the lane's own, or is one of the links ls, or has a place with one of the variables fs, or one that a word says, when ld
def Sites.own(ss: To.Sites(), +ld: Bool, +ls: List<&2, U32>, +fs: List<&2, U32>) -> Bool:
  match ss:
    case Nil{}:
      True{}
    case Con{To.Site{w, b, +i}, rest}:
      (Bool.not(w) || (Bool.not(U32.is_eq(b, 0)) || (Exp.own(i) || (Exp.link(i, ls) || (Exp.has(i, fs) || (ld && Exp.loads(i))))))) && Sites.own(rest, ld, ls, fs)

def start() -> Yes(Sites.own(To.Code.sites(G.Group.start(), Nil{}), False{}, Nil{}, Nil{})):
  {==}

# in a pass: a frame (Fp), a slot of the stack (U and the like), an entry (Ent, KF), a copy of frames (CH)
def pass() -> Yes(Sites.own(To.Code.sites(G.Group.pass(), Nil{}), True{}, Nil{}, [Ma.Fp(), Ma.U(), G.Ent(), G.T2(), G.Fc(), G.U0(), G.CH()])):
  {==}

# at the end of a dispatch: the parity of the lanes that are not there, and what goes into the other bank, at T (what the first lane says to all) and at J (the board of the lane), and
# the count of the lane, behind the slices
def end() -> Yes(Sites.own(To.Code.sites(G.Group.end(), Nil{}), False{}, [90, 91, 92, 93, 94, 95], [G.T(), G.J(), G.Me()])):
  {==}

# nothing is own that the others read: the solver refuses this for a word of a bank
def banks() -> {[Link.own(50), Link.own(53), Link.own(82), Link.own(90), Link.own(95), Link.own(108), Link.own(109), Link.own(118), Link.own(119), Link.own(127), Link.own(128), Reg.own(2)] ==
  [False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, True{}, True{}, False{}, False{}] : List<&2, Bool>}:
  {==}
