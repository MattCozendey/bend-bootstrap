# What the first lane knows before the call, and the words of control that it touches then
# ======================================================================================
#
# As ./idle_known.bend for a lane without work. The solver computes the tests on the text of each part of the shader: the start with the decision behind it, and the end.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Shader/impl.bend as Sh
import ../impl.bend as Ma
import ../group.bend as G
import ../peers.bend as Pr
import ./banks_text.bend as Bn
import ./known.bend as Kn
import ./known_mine.bend as Km
import ./known_less.bend as Le
import ./idle_known.bend as Ik
import ./lane_union.bend as Lu
import ./reads.bend as Re

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Us() -> Data:
  List<&2, U32>

# The symbols: 2 is where the links are, 5 the size of the program, 8 where the counts start
def Rules() -> List<&2, Kn.Rule>:
  [Kn.Rule{8, [5], 0, [], 5, [2], 4294967168}, Kn.Rule{2, [], 64, [2], 128, [8], 0}, Kn.Rule{2, [], 0, [2], 128, [], 0}]

def Side() -> Kn.Side:
  Kn.Side{Nil{}, Rules(), Ik.Words()}

def Fars() -> List<&2, Kn.Far>:
  [Kn.Far{[2], 128, Nil{}, 128}]

def Link(+d: U32, +f: Kn.Fact) -> Kn.Cell:
  Kn.Cell{[2], d, f}

def W(+ks: Us(), +lo: U32, +n: U32) -> Km.Zone:
  Km.Zone{True{}, ks, lo, n}

# the banks that it writes. b: the bank that this dispatch reads
def Banks(b: Bool) -> Km.Zones():
  match b:
    case True{}:
      [W([2], 50, 1), W([2], 52, 1), W([2], 82, 1), W([2], 107, 1), W([2], 109, 5)]
    case False{}:
      [W([2], 51, 1), W([2], 53, 1), W([2], 83, 1), W([2], 108, 1), W([2], 114, 5)]

def Cat(xs: Km.Zones(), +ys: Km.Zones()) -> Km.Zones():
  List.append(&2, Km.Zone, xs, ys)

# k: there are 2^k lanes
def Zones(+b: Bool, +k: Nat) -> Km.Zones():
  Cat([W(Nil{}, 0, 1), W(Nil{}, 3, 125), Km.Zone{False{}, Nil{}, 0, 128}, W([8], 0, 1), Km.Zone{False{}, [2], 0, 128}, W([2], 0, 50), W([2], 54, 28), W([2], 84, 6), W([2], 96, 11), W([2], 119, 9), W([2], U32.add(90, Gr.U(k)), U32.sub(6, Gr.U(k)))], Banks(b))

def Num(+d: U32) -> Kn.Fact:
  Ik.Num(d)

def Bit(b: Bool) -> U32:
  Bool.pick(U32, b, 1, 0)

# its mode
def Md(q: Bool) -> U32:
  Bool.pick(U32, q, G.Mode.new(), G.Mode.none())

# The start
# ---------

def Start.vars() -> List<&2, Kn.Var>:
  [Kn.Var{G.On(), Num(1)}, Kn.Var{G.Base(), Num(0)}, Kn.Var{G.Me(), Num(0)}, Kn.Var{G.Fail(), Num(0)}, Kn.Var{G.Goes(), Num(0)}, Kn.Var{G.Again(), Num(0)}, Kn.Var{G.Late.var(), Num(0)}, Kn.Var{G.Wish(), Num(0)}, Kn.Var{G.Flat(), Num(0)}, Kn.Var{G.T2(), Num(0)}, Kn.Var{G.U0(), Num(0)}, Kn.Var{G.FL(), Num(0)}, Kn.Var{G.FH(), Num(0)}, Kn.Var{G.Watch(), Num(0)}, Kn.Var{Pr.Peer.parent_bit(), Num(0)}, Kn.Var{G.Turns(), Kn.Fact.none{}}, Kn.Var{G.Vars(), Kn.Fact.none{}}, Kn.Var{G.Rel(), Kn.Fact.none{}}, Kn.Var{Ma.Two(), Kn.Fact.none{}}, Kn.Var{G.Bank(), Kn.Fact.none{}}, Kn.Var{Ma.Run(), Kn.Fact.none{}}, Kn.Var{G.Stage(), Kn.Fact.none{}}, Kn.Var{G.Fc(), Kn.Fact.none{}}, Kn.Var{G.Ent(), Kn.Fact.none{}}, Kn.Var{G.T(), Kn.Fact.none{}}, Kn.Var{G.J(), Kn.Fact.none{}}, Kn.Var{G.Aside(), Kn.Fact.none{}}, Kn.Var{G.CH(), Kn.Fact.none{}}, Kn.Var{G.KL(), Kn.Fact.none{}}, Kn.Var{G.KH(), Kn.Fact.none{}}, Kn.Var{G.Mode(), Kn.Fact.none{}}, Kn.Var{G.Join(), Kn.Fact.none{}}, Kn.Var{G.Ripe(), Kn.Fact.none{}}, Kn.Var{G.Early.var(), Kn.Fact.none{}}, Kn.Var{G.Piece(), Kn.Fact.none{}}, Kn.Var{G.Spec(), Kn.Fact.none{}}, Kn.Var{G.Ready(), Kn.Fact.none{}}]

# b: the bank that it reads. q: the mode
def Start.cells(+b: Bool, +q: Bool) -> List<&2, Kn.Cell>:
  [Link(48, Num(Bit(b))), Link(44, Num(0)), Link(45, Num(0)), Link(104, Num(0)), Link(20, Num(0)), Link(21, Num(0)), Link(49, Num(Md(q))), Link(119, Num(0)), Link(124, Num(0)), Link(123, Kn.Fact.one{Nil{}, [0, 1, 2]})]

def Start.env(+b: Bool, +q: Bool) -> Kn.Env:
  Kn.Env{Start.vars(), Start.cells(b, q)}

# what is known before the decision
def Decide.vars(+b: Bool, +q: Bool) -> List<&2, Kn.Var>:
  [Kn.Var{G.On(), Num(1)}, Kn.Var{Ma.Run(), Num(1)}, Kn.Var{G.Stage(), Num(9)}, Kn.Var{G.Rel(), Ik.Sym(2)}, Kn.Var{Ma.Two(), Ik.Sym(5)}, Kn.Var{G.Bank(), Num(Bit(b))}, Kn.Var{G.Mode(), Num(Md(q))}, Kn.Var{G.Base(), Num(0)}, Kn.Var{G.Me(), Num(0)}, Kn.Var{G.Fail(), Num(0)}, Kn.Var{G.Goes(), Num(0)}, Kn.Var{G.Again(), Num(0)}, Kn.Var{G.Late.var(), Num(0)}, Kn.Var{G.Wish(), Num(0)}, Kn.Var{G.Flat(), Num(0)}, Kn.Var{G.T2(), Num(0)}, Kn.Var{G.U0(), Num(0)}, Kn.Var{G.FL(), Num(0)}, Kn.Var{G.FH(), Num(0)}, Kn.Var{G.Watch(), Num(0)}, Kn.Var{G.Fc(), Num(0)}, Kn.Var{G.Ent(), Num(0)}, Kn.Var{G.Aside(), Num(0)}, Kn.Var{G.Join(), Num(0)}, Kn.Var{G.Ripe(), Num(0)}, Kn.Var{G.T(), Num(0)}, Kn.Var{G.Turns(), Kn.Fact.none{}}, Kn.Var{G.Vars(), Kn.Fact.none{}}, Kn.Var{G.J(), Kn.Fact.none{}}, Kn.Var{G.CH(), Kn.Fact.none{}}, Kn.Var{G.KL(), Kn.Fact.none{}}, Kn.Var{G.KH(), Kn.Fact.none{}}]

def Decide.env(+b: Bool, +q: Bool) -> Kn.Env:
  Kn.Env{Decide.vars(b, q), Start.cells(b, q)}

def Start() -> Sh.Code:
  G.Group.slice(G.Group.start())

def Fair(+c: Sh.Code, +env: Kn.Env, +zs: Km.Zones()) -> Bool:
  Km.Code.fair(c, 0, 0, env, Fars(), Side(), zs)

def start.fair(b: Bool, q: Bool, k: Nat, +h: Yes(Nat.is_lt(k, 7n))) -> Yes(Fair(Start(), Start.env(b, q), Zones(b, k))):
  match b q k:
    case True{} True{} 0n:
      {==}
    case True{} True{} 1n:
      {==}
    case True{} True{} 2n:
      {==}
    case True{} True{} 3n:
      {==}
    case True{} True{} 4n:
      {==}
    case True{} True{} 5n:
      {==}
    case True{} True{} 6n:
      {==}
    case True{} False{} 0n:
      {==}
    case True{} False{} 1n:
      {==}
    case True{} False{} 2n:
      {==}
    case True{} False{} 3n:
      {==}
    case True{} False{} 4n:
      {==}
    case True{} False{} 5n:
      {==}
    case True{} False{} 6n:
      {==}
    case False{} True{} 0n:
      {==}
    case False{} True{} 1n:
      {==}
    case False{} True{} 2n:
      {==}
    case False{} True{} 3n:
      {==}
    case False{} True{} 4n:
      {==}
    case False{} True{} 5n:
      {==}
    case False{} True{} 6n:
      {==}
    case False{} False{} 0n:
      {==}
    case False{} False{} 1n:
      {==}
    case False{} False{} 2n:
      {==}
    case False{} False{} 3n:
      {==}
    case False{} False{} 4n:
      {==}
    case False{} False{} 5n:
      {==}
    case False{} False{} 6n:
      {==}
    case True{} True{} 7n++j:
      K.lt.zero(Yes(Fair(Start(), Start.env(True{}, True{}), Zones(True{}, 7n+j))), j, h)
    case True{} False{} 7n++j:
      K.lt.zero(Yes(Fair(Start(), Start.env(True{}, False{}), Zones(True{}, 7n+j))), j, h)
    case False{} True{} 7n++j:
      K.lt.zero(Yes(Fair(Start(), Start.env(False{}, True{}), Zones(False{}, 7n+j))), j, h)
    case False{} False{} 7n++j:
      K.lt.zero(Yes(Fair(Start(), Start.env(False{}, False{}), Zones(False{}, 7n+j))), j, h)

def start.under(b: Bool, q: Bool) -> Yes(Le.Under(Kn.Code.known(Start(), Start.env(b, q), Fars(), Side()), Decide.env(b, q))):
  match b q:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def decide.fair(b: Bool, q: Bool, k: Nat, +h: Yes(Nat.is_lt(k, 7n))) -> Yes(Fair(Re.Loop(), Decide.env(b, q), Zones(b, k))):
  match b q k:
    case True{} True{} 0n:
      {==}
    case True{} True{} 1n:
      {==}
    case True{} True{} 2n:
      {==}
    case True{} True{} 3n:
      {==}
    case True{} True{} 4n:
      {==}
    case True{} True{} 5n:
      {==}
    case True{} True{} 6n:
      {==}
    case True{} False{} 0n:
      {==}
    case True{} False{} 1n:
      {==}
    case True{} False{} 2n:
      {==}
    case True{} False{} 3n:
      {==}
    case True{} False{} 4n:
      {==}
    case True{} False{} 5n:
      {==}
    case True{} False{} 6n:
      {==}
    case False{} True{} 0n:
      {==}
    case False{} True{} 1n:
      {==}
    case False{} True{} 2n:
      {==}
    case False{} True{} 3n:
      {==}
    case False{} True{} 4n:
      {==}
    case False{} True{} 5n:
      {==}
    case False{} True{} 6n:
      {==}
    case False{} False{} 0n:
      {==}
    case False{} False{} 1n:
      {==}
    case False{} False{} 2n:
      {==}
    case False{} False{} 3n:
      {==}
    case False{} False{} 4n:
      {==}
    case False{} False{} 5n:
      {==}
    case False{} False{} 6n:
      {==}
    case True{} True{} 7n++j:
      K.lt.zero(Yes(Fair(Re.Loop(), Decide.env(True{}, True{}), Zones(True{}, 7n+j))), j, h)
    case True{} False{} 7n++j:
      K.lt.zero(Yes(Fair(Re.Loop(), Decide.env(True{}, False{}), Zones(True{}, 7n+j))), j, h)
    case False{} True{} 7n++j:
      K.lt.zero(Yes(Fair(Re.Loop(), Decide.env(False{}, True{}), Zones(False{}, 7n+j))), j, h)
    case False{} False{} 7n++j:
      K.lt.zero(Yes(Fair(Re.Loop(), Decide.env(False{}, False{}), Zones(False{}, 7n+j))), j, h)

# The end
# -------

# w: the lanes of the dispatch
def End.vars(+b: Bool, +w: U32) -> List<&2, Kn.Var>:
  [Kn.Var{G.On(), Num(1)}, Kn.Var{G.Rel(), Ik.Sym(2)}, Kn.Var{Ma.Two(), Ik.Sym(5)}, Kn.Var{G.Bank(), Num(Bit(b))}, Kn.Var{G.Vars(), Num(w)}, Kn.Var{G.Base(), Num(0)}, Kn.Var{G.Me(), Num(0)}, Kn.Var{G.Fail(), Num(0)}, Kn.Var{G.Fc(), Num(0)}, Kn.Var{G.Ent(), Num(0)}, Kn.Var{G.Ripe(), Num(0)}, Kn.Var{G.Aside(), Kn.Fact.none{}}, Kn.Var{G.Wish(), Kn.Fact.none{}}, Kn.Var{G.T2(), Kn.Fact.none{}}, Kn.Var{G.T(), Kn.Fact.none{}}, Kn.Var{G.J(), Kn.Fact.none{}}, Kn.Var{G.U0(), Kn.Fact.none{}}, Kn.Var{G.Mode(), Kn.Fact.none{}}, Kn.Var{Ma.Run(), Kn.Fact.none{}}, Kn.Var{G.Turns(), Kn.Fact.none{}}]

def End.cells(+b: Bool) -> List<&2, Kn.Cell>:
  [Link(48, Num(Bit(b))), Link(17, Num(0))]

def End.env(+b: Bool, +w: U32) -> Kn.Env:
  Kn.Env{End.vars(b, w), End.cells(b)}

def end.fair(b: Bool, k: Nat, +h: Yes(Nat.is_lt(k, 7n))) -> Yes(Fair(Lu.End(), End.env(b, Gr.U(Bn.Pow(k))), Zones(b, k))):
  match b k:
    case True{} 0n:
      {==}
    case True{} 1n:
      {==}
    case True{} 2n:
      {==}
    case True{} 3n:
      {==}
    case True{} 4n:
      {==}
    case True{} 5n:
      {==}
    case True{} 6n:
      {==}
    case False{} 0n:
      {==}
    case False{} 1n:
      {==}
    case False{} 2n:
      {==}
    case False{} 3n:
      {==}
    case False{} 4n:
      {==}
    case False{} 5n:
      {==}
    case False{} 6n:
      {==}
    case True{} 7n++j:
      K.lt.zero(Yes(Fair(Lu.End(), End.env(True{}, Gr.U(Bn.Pow(7n+j))), Zones(True{}, 7n+j))), j, h)
    case False{} 7n++j:
      K.lt.zero(Yes(Fair(Lu.End(), End.env(False{}, Gr.U(Bn.Pow(7n+j))), Zones(False{}, 7n+j))), j, h)
