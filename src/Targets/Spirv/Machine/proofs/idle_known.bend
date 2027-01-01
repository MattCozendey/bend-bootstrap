# What is known of a lane without work
# ====================================
#
# The symbols, the rules and the words that ./known.bend needs to walk through the code of such a lane, and the zones in which each of its touches is (./known_zones.bend). The solver computes it from the text of the code.

import Base
import ../../Shader/impl.bend as Sh
import ../impl.bend as Ma
import ../group.bend as G
import ../peers.bend as Pr
import ./known.bend as Kn
import ./known_zones.bend as Kz
import ./known_less.bend as Le

def Us() -> Data:
  List<&2, U32>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# The symbols
# -----------
#
# 1: where the slice starts; 2: where the links are in it; 3: the lane; 4: 0 minus the symbol 1; 5: the size of the program; 6: the bank b that this dispatch reads; 7: where the board of this bank is among the links; 8: where the counts start;
# 9: the other bank; 10: where its board is; 11: the epoch that the first lane says; 12: the one that this lane knows; 13: its status; 14: its parity; 15: the one of its class; 16: the last 5 bits of the lane; 17: its own board; 18: the bits
# of it that ask for the boards; 19: the number of its offers; 20 to 27: where the slices of the 8 lanes of a pass start

def Num(+d: U32) -> Kn.Fact:
  Kn.Fact.one{Nil{}, [d]}

def Sym(+k: U32) -> Kn.Fact:
  Kn.Fact.one{[k], [0]}

# minus the start of the slice
def Sub(+ks: Us(), +d: U32) -> Kn.Rule:
  Kn.Rule{1, ks, d, [1], 0, List.append(&2, U32, ks, [4]), d}

# a lane from 1 on
def Lane.rules() -> List<&2, Kn.Rule>:
  [Kn.Rule{6, [3], 0, [], 0, [3], 0}, Kn.Rule{5, [3], 0, [], 31, [16], 0}, Kn.Rule{9, [], 0, [16], 0, [], 0}]

# where things are
def Place.rules() -> List<&2, Kn.Rule>:
  [Kn.Rule{8, [5], 0, [], 5, [2], 4294967168}, Kn.Rule{2, [6], 0, [], 5, [7], 4294967187}, Kn.Rule{7, [6], 0, [], 1, [9], 0}, Kn.Rule{2, [9], 0, [], 5, [10], 4294967187}, Kn.Rule{2, [3], 0, [2], 128, [1], 0}, Kn.Rule{2, [], 64, [2], 128, [8], 0}, Sub([6], 50), Sub([6], 52), Sub([6], 82), Sub([6], 107), Sub([1, 7], 0), Sub([8, 3], 0)]

# the word d of the links
def Link(+d: U32, +f: Kn.Fact) -> Kn.Cell:
  Kn.Cell{[1, 2], d, f}

def Board(+f: Kn.Fact) -> Kn.Cell:
  Kn.Cell{[1, 2, 1, 7, 4], 0, f}

def Words() -> List<&2, Kn.Cell>:
  [Kn.Cell{Nil{}, 4, Sym(5)}]

# which words are not the same: the links and the machine; the links before the boards, and the own board
def Fars() -> List<&2, Kn.Far>:
  [Kn.Far{[1, 2], 128, [1], 128}, Kn.Far{[1, 2], 105, [1, 2, 1, 7, 4], 1}]

# The zones
# ---------

# c: the class of the lane
def Zones(+c: U32) -> Kz.Zones():
  [Kz.Zone{True{}, [1], 0, 1}, Kz.Zone{True{}, [1], 3, 125}, Kz.Zone{True{}, [1, 2], 0, 109}, Kz.Zone{True{}, [1, 2], 119, 9}, Kz.Zone{True{}, [1, 2, 10], 0, 5}, Kz.Zone{True{}, [1, 8, 3, 4], 0, 1}, Kz.Zone{False{}, [1, 2, 6, 4], 50, 1}, Kz.Zone{False{}, [1, 2, 6, 4], 52, 1}, Kz.Zone{False{}, [1, 2, 6, 4], 82, 1}, Kz.Zone{False{}, [1, 2, 6, 4], 107, 1},
    Kz.Zone{False{}, [1, 2, 4], U32.add(90, c), 1}, Kz.Zone{False{}, [1, 2, 1, 7, 4], 0, 5}]

# The first code
# --------------

def Blank(+i: U32) -> Kn.Var:
  Kn.Var{i, Kn.Fact.none{}}

# what stays all the time
def Kept() -> List<&2, Kn.Var>:
  [Kn.Var{G.On(), Num(1)}, Kn.Var{G.Base(), Sym(1)}, Kn.Var{G.Me(), Sym(3)}, Kn.Var{G.Aside(), Num(0)}, Kn.Var{G.Fail(), Num(0)}, Kn.Var{G.Wish(), Num(0)}]

# the free lanes and the offers
def Offers(+f: Kn.Fact) -> List<&2, Kn.Var>:
  [Kn.Var{G.FL(), f}, Kn.Var{G.FH(), f}, Kn.Var{G.OL(), f}, Kn.Var{G.OH(), f}, Kn.Var{G.PL(), f}, Kn.Var{G.PH(), f}, Kn.Var{G.QL(), f}, Kn.Var{G.QH(), f}]

def Cat(xs: List<&2, Kn.Var>, +ys: List<&2, Kn.Var>) -> List<&2, Kn.Var>:
  List.append(&2, Kn.Var, xs, ys)

# pb: the bit of its class
def Start.vars(+pb: U32) -> List<&2, Kn.Var>:
  Cat(Kept(), Cat(Offers(Num(0)), [Kn.Var{Pr.Peer.parent_bit(), Num(pb)}, Blank(G.Rel()), Blank(Ma.Two()), Blank(G.Bank()), Blank(Ma.Run()), Blank(G.Stage()), Blank(G.Fc()), Blank(G.Ripe()), Blank(G.T())]))

# new: another epoch than the one it knows
def Start.cells(new: Bool, +c: U32) -> List<&2, Kn.Cell>:
  Con{Kn.Cell{[1], 0, Sym(13)}, Con{Link(48, Sym(14)), Con{Kn.Cell{[1, 2, 4], U32.add(90, c), Sym(15)}, Con{Kn.Cell{[1, 2, 6, 4], 50, Sym(11)}, Con{Board(Sym(17)),
    Bool.pick(List<&2, Kn.Cell>, new, [Link(47, Sym(12)), Link(17, Kn.Fact.none{}), Link(44, Kn.Fact.none{}), Link(45, Kn.Fact.none{}), Link(104, Kn.Fact.none{})], [Link(47, Sym(11)), Link(17, Num(0)), Link(44, Num(0)), Link(45, Num(0)), Link(104, Num(0))])}}}}}

def Start.env(+c: U32, +new: Bool) -> Kn.Env:
  Kn.Env{Start.vars(U32.shln(1, U32.to_nat(c))), Start.cells(new, c)}

# asks: its own old board asks for the boards. new: the epoch is another one than the one it knows
def Last.rules(+asks: Bool, +new: Bool) -> List<&2, Kn.Rule>:
  [Kn.Rule{5, [17], 0, [], 29, Bool.pick(Us(), asks, [18], Nil{}), 0}, Kn.Rule{10, [13], 0, [], 6, [], 0}, Kn.Rule{7, [14], 0, [15], 0, [6], 0}, Kn.Rule{11, Bool.pick(Us(), new, [11], Nil{}), Bool.pick(U32, new, 0, 1), Bool.pick(Us(), new, [12], Nil{}), 0, [], 1}]

def Side(+c: U32, +asks: Bool, +new: Bool) -> Kn.Side:
  Kn.Side{[3, 18], Con{Sub(Nil{}, U32.add(90, c)), List.append(&2, Kn.Rule, Last.rules(asks, new), List.append(&2, Kn.Rule, Lane.rules(), Place.rules()))}, Words()}

# 20 is how many lanes the dispatch before had, 21 how many this one has, in the first code alone. few: this one has less
def Begin.env(+c: U32, +new: Bool) -> Kn.Env:
  Kn.Env{Con{Blank(G.J()), Con{Blank(G.T2()), Con{Blank(G.U0()), Con{Kn.Var{G.Vars(), Sym(21)}, Start.vars(U32.shln(1, U32.to_nat(c)))}}}}, Con{Kn.Cell{[1, 2, 6, 4], 82, Sym(20)}, Start.cells(new, c)}}

def Begin.side(+c: U32, +new: Bool, +few: Bool) -> Kn.Side:
  Kn.Side{[3, 18], Con{Kn.Rule{12, [21], 0, [20], 0, [], Bool.pick(U32, few, 1, 0)}, Con{Sub(Nil{}, U32.add(90, c)), List.append(&2, Kn.Rule, Last.rules(True{}, new), List.append(&2, Kn.Rule, Lane.rules(), Place.rules()))}}, Words()}

# how many boards it looks at
def Begin.after(+few: Bool) -> Kn.Env:
  Kn.Env{[Kn.Var{G.J(), Sym(Bool.pick(U32, few, 21, 20))}, Kn.Var{G.T2(), Num(0)}, Kn.Var{G.U0(), Num(0)}], Nil{}}

# the words of the first lane that it reads are not its own
def Begin.fars() -> List<&2, Kn.Far>:
  Con{Kn.Far{[1, 2], 128, [1, 2, 6, 4], 83}, Con{Kn.Far{[1], 128, [1, 2, 6, 4], 83}, Fars()}}

def Begin.known(+c: U32, +new: Bool, +few: Bool) -> Bool:
  Le.Under(Kn.Code.known(G.Group.slice(G.Group.start()), Begin.env(c, new), Begin.fars(), Begin.side(c, new, few)), Begin.after(few))

# A pass
# ------

# what each pass begins with. f: what is known of the free lanes and the offers. st: the stage
def Last.cells() -> List<&2, Kn.Cell>:
  [Kn.Cell{[1], 0, Sym(13)}, Board(Sym(17)), Link(17, Num(0)), Link(47, Sym(11))]

def Runs(+st: U32) -> List<&2, Kn.Var>:
  [Kn.Var{G.Rel(), Sym(2)}, Kn.Var{Ma.Two(), Sym(5)}, Kn.Var{G.Bank(), Sym(6)}, Kn.Var{Ma.Run(), Num(1)}, Kn.Var{G.Stage(), Num(st)}, Kn.Var{G.Fc(), Num(0)}, Kn.Var{G.Ripe(), Num(0)}]

def Pass.env(+st: U32, +f: Kn.Fact, +more: List<&2, Kn.Var>) -> Kn.Env:
  Kn.Env{Cat(Kept(), Cat(Offers(f), Cat(Runs(st), more))), Last.cells()}

def Last.more() -> List<&2, Kn.Var>:
  [Blank(G.T2()), Blank(G.T()), Blank(G.KL()), Blank(G.KH()), Blank(G.J())]

# the decision
def Last.env() -> Kn.Env:
  Pass.env(9, Num(0), Last.more())

def Look.more.vars() -> List<&2, Kn.Var>:
  [Blank(G.T2()), Blank(G.T()), Blank(G.CH()), Blank(G.U0())]

# the pass s + 1 looks at the lanes from 8 s on
def Look.env(+s: U32) -> Kn.Env:
  Pass.env(U32.add(s, 1), Kn.Fact.none{}, Look.more.vars())

def Looks(k: Nat, +s: U32, +i: U32) -> List<&2, Kn.Rule>:
  match k:
    case 0n:
      Nil{}
    case 1n+p:
      Con{Kn.Rule{2, [], U32.add(U32.mul(8, s), i), [2], 128, [U32.add(20, i)], 0}, Con{Sub([U32.add(20, i), 7], 0), Looks(p, s, U32.inc(i))}}

def Look.side(+s: U32) -> Kn.Side:
  Kn.Side{[3, 18], List.append(&2, Kn.Rule, Lane.rules(), List.append(&2, Kn.Rule, Place.rules(), Looks(8n, s, 0))), Words()}

def Look.more(k: Nat, +i: U32) -> Kz.Zones():
  match k:
    case 0n:
      Nil{}
    case 1n+p:
      Con{Kz.Zone{False{}, [1, 2, U32.add(20, i), 7, 4], 0, 5}, Look.more(p, U32.inc(i))}

def Look.zones() -> Kz.Zones():
  Con{Kz.Zone{False{}, [1, 2], 47, 1}, Look.more(8n, 0)}

# The end
# -------

def End.env() -> Kn.Env:
  Kn.Env{Cat(Kept(), [Kn.Var{G.Rel(), Sym(2)}, Kn.Var{Ma.Two(), Sym(5)}, Kn.Var{G.Bank(), Sym(6)}, Kn.Var{G.Fc(), Kn.Fact.one{Nil{}, [0, 1, 2, 3, 4]}}, Blank(G.Ripe()), Blank(G.T()), Blank(G.T2()), Blank(G.J()), Blank(G.U0())]), Last.cells()}

# after the decision
def Done.env() -> Kn.Env:
  Kn.Env{Cat(Kept(), [Kn.Var{G.Rel(), Sym(2)}, Kn.Var{Ma.Two(), Sym(5)}, Kn.Var{G.Bank(), Sym(6)}, Kn.Var{Ma.Run(), Num(0)}, Kn.Var{G.Fc(), Kn.Fact.one{Nil{}, [0, 1, 2, 3, 4]}}]), Last.cells()}

def End.more() -> List<&2, Kn.Var>:
  [Blank(G.T()), Blank(G.T2()), Blank(G.J()), Blank(G.U0())]

# The tests
# ---------

def Fair(+c: Sh.Code, +env: Kn.Env, +nz: Kn.Side, +zs: Kz.Zones()) -> Bool:
  Kz.Code.fair(c, 0, 0, env, Fars(), nz, zs)

def Under(+c: Sh.Code, +env: Kn.Env, +nz: Kn.Side, +b: Kn.Env) -> Bool:
  Le.Under(Kn.Code.known(c, env, Fars(), nz), b)
