# The words of control that a turn of the first lane writes, for each operation of its own
# ======================================================================================
#
# After the operands a turn of ../group.bend is a switch and a tail (Rest). For the operations that are not as in ../impl.bend, the solver computes on the text which words of control they write (./known_roads.bend).
# 2 is where the links are, 5 the size of the program, 8 where the counts start, 9 and 10 the two frames, 11 and 12 where the value goes in them, and 13 and 14 the words of these places.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../Shader/impl.bend as Sh
import ../group.bend as G
import ../impl.bend as Ma
import ./first_known.bend as Fk
import ./idle_known.bend as Ik
import ./known.bend as Kn
import ./known_mine.bend as Km
import ./known_paths.bend as Kp
import ./known_roads.bend as Kr

def Us() -> Data:
  List<&2, U32>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# Texts
# -----

def Calls() -> Sh.Code:
  G.When(Ma.Join(G.V(G.Goes()), G.V(G.Again())), G.Seq(G.When(G.V(G.Goes()), G.Jumps()), G.Top.late()))

def Counts() -> Sh.Code:
  Ma.Let(Ma.Pc(), G.V(Ma.Next()), Sh.Code.if{G.V(Ma.Left()), Ma.Let(Ma.Left(), Ma.Sub(G.V(Ma.Left()), G.K(1)), Ma.End()), Ma.Let(Ma.Run(), G.K(0), Ma.End()), Ma.End()})

def Tail() -> Sh.Code:
  G.Seq(Calls(), Ma.Tested(Counts()))

def Which() -> Sh.Exp:
  Ma.And(G.V(Ma.Code()), G.K(127))

# a turn after its operands
def Rest() -> Sh.Code:
  Sh.Code.switch{Which(), G.Group.cases(Ma.Ops.all()), Tail()}

# a return that has to do with forks
def Return() -> Sh.Code:
  G.Return(Ma.End())

# What is known
# -------------

def No() -> Kn.Fact:
  Kn.Fact.none{}

def Rules(+more: List<&2, Kn.Rule>) -> List<&2, Kn.Rule>:
  List.append(&2, Kn.Rule, [Kn.Rule{2, [], 1, [5], 0, [5], 0}, Kn.Rule{8, [5], 0, [], 1, [5, 5], 0}, Kn.Rule{8, [9], 0, [], 1, [17], 0}, Kn.Rule{8, [10], 0, [], 1, [18], 0}], List.append(&2, Kn.Rule, more, Fk.Rules()))

# the value has a place in the frame, or the call is not as the function says
def Placed() -> List<&2, Kn.Rule>:
  [Kn.Rule{8, [9, 11], 0, [], 1, [13], 0}, Kn.Rule{8, [10, 12], 0, [], 1, [14], 0}]

def Side(+more: List<&2, Kn.Rule>, +words: List<&2, Kn.Cell>) -> Kn.Side:
  Kn.Side{Nil{}, Rules(more), List.append(&2, Kn.Cell, words, Ik.Words())}

def Plain.side() -> Kn.Side:
  Side(Placed(), Nil{})

# 16 is the first operand of a goto, and 15 the word of the program there, which is not 11
def Wrong.side() -> Kn.Side:
  Side([Kn.Rule{10, [15], 0, [11], 0, [], 0}], [Kn.Cell{[16], 0, Ik.Sym(15)}])

# how many entries the lane has
def Few() -> Kn.Fact:
  Kn.Fact.one{Nil{}, [0, 1, 2, 3, 4, 5, 6, 7, 8]}

def Most() -> Kn.Fact:
  Kn.Fact.one{Nil{}, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24]}

# en: its entries, ph: the phase of the last one, and whether the next jump is the call beside
def Vars(+b: Bool, +code: U32, +x: Kn.Fact, +en: Kn.Fact, +ph: Kn.Fact) -> List<&2, Kn.Var>:
  [Kn.Var{G.On(), Fk.Num(1)}, Kn.Var{G.Base(), Fk.Num(0)}, Kn.Var{G.Me(), Fk.Num(0)}, Kn.Var{G.Bank(), Fk.Num(Fk.Bit(b))}, Kn.Var{G.Rel(), Ik.Sym(2)}, Kn.Var{Ma.Two(), Ik.Sym(5)}, Kn.Var{G.Fail(), Fk.Num(0)}, Kn.Var{G.Goes(), Fk.Num(0)}, Kn.Var{G.Again(), Fk.Num(0)}, Kn.Var{Ma.Run(), Fk.Num(1)}, Kn.Var{G.Stage(), Fk.Num(0)}, Kn.Var{G.Ent(), en}, Kn.Var{Ma.Fp(), Ik.Sym(9)}, Kn.Var{Ma.Alt(), Ik.Sym(10)}, Kn.Var{Ma.To(), Ik.Sym(9)}, Kn.Var{Ma.PD(), Ik.Sym(11)}, Kn.Var{Ma.PE(), Ik.Sym(12)}, Kn.Var{Ma.Many.var(), Fk.Num(0)}, Kn.Var{Ma.Code(), Fk.Num(code)}, Kn.Var{Ma.XL(), x}, Kn.Var{G.Late.var(), No()}, Kn.Var{G.Wish(), No()}, Kn.Var{G.Flat(), No()}, Kn.Var{G.Taken(), No()}, Kn.Var{G.T2(), No()}, Kn.Var{G.U0(), No()}, Kn.Var{G.Watch(), No()}, Kn.Var{G.Fc(), No()}, Kn.Var{G.T(), No()}, Kn.Var{G.J(), No()}, Kn.Var{G.Aside(), No()}, Kn.Var{G.CH(), No()}, Kn.Var{G.CL(), No()}, Kn.Var{G.GL(), No()}, Kn.Var{G.GH(), No()}, Kn.Var{G.KL(), No()}, Kn.Var{G.KH(), No()}, Kn.Var{G.KF(), No()}, Kn.Var{G.Mode(), No()}, Kn.Var{G.Join(), ph}, Kn.Var{G.Ripe(), No()}, Kn.Var{G.Spec(), No()}, Kn.Var{G.Ready(), No()}, Kn.Var{G.Early.var(), No()}, Kn.Var{G.Came(), No()}, Kn.Var{G.Phase(), ph}, Kn.Var{G.Stop(), No()}, Kn.Var{G.Aged(), No()}, Kn.Var{G.Allowed(), No()}, Kn.Var{G.Piece(), No()}, Kn.Var{G.Lo(), No()}, Kn.Var{Ma.U(), No()}, Kn.Var{Ma.W(), No()}, Kn.Var{Ma.Next(), No()}, Kn.Var{Ma.Sp(), No()}, Kn.Var{Ma.Acc(), No()}, Kn.Var{Ma.YL(), No()}, Kn.Var{Ma.XHi(), No()}, Kn.Var{Ma.YHi(), No()}, Kn.Var{Ma.RL(), No()}, Kn.Var{Ma.RH(), No()}, Kn.Var{Ma.Ok(), No()}]

# The first lane has at most 8 entries, or it offers none of the last ones: then the last one has no phase, and no call beside waits
def Env(+b: Bool, +code: U32, +x: Kn.Fact) -> Kn.Env:
  Kn.Env{Vars(b, code, x, Few(), No()), Nil{}}

def Env.more(+b: Bool, +code: U32, +x: Kn.Fact) -> Kn.Env:
  Kn.Env{Vars(b, code, x, Most(), Fk.Num(0)), Nil{}}

def Envs(+b: Bool, +code: U32, +x: Kn.Fact) -> Kp.Envs():
  [Env(b, code, x), Env.more(b, code, x)]

def W(+ks: Us(), +lo: U32, +n: U32) -> Km.Zone:
  Km.Zone{True{}, ks, lo, n}

# the words of the lane itself
def Own(+b: Bool) -> Km.Zones():
  Fk.Cat([W(Nil{}, 0, 1), W(Nil{}, 3, 125), W([8], 0, 1), W([2], 0, 50), W([2], 54, 28), W([2], 84, 6), W([2], 96, 11), W([2], 119, 9)], Fk.Banks(b))

def Frames() -> Km.Zones():
  [W([17], 0, 84), W([18], 0, 84), W([5, 5], 128, 4)]

def Zones(+b: Bool, +more: Km.Zones()) -> Km.Zones():
  Fk.Cat(more, Fk.Cat(Frames(), Own(b)))

# Each operation. m: whether the instruction has a mark. A goto never has one: then it would go on as a jump with two values
# --------------

# what tells two ends of an operation apart
def Keeps() -> Us():
  [G.Goes(), G.Taken(), G.Fail(), Ma.Fp(), Ma.To(), Ma.PD(), Ma.Many.var()]

def Code.of(+m: Bool, +o: Ma.Op) -> U32:
  Bool.pick(U32, m, U32.add(Ma.Op.number(o), 128), Ma.Op.number(o))

# c is the code of the operation with the number n
def Roads(+c: Sh.Code, +n: U32, +p: Kn.Env, +sd: Kn.Side, +zs: Km.Zones()) -> Kp.Ends():
  Maybe.bind(&2, Kp.Envs(), Kp.Envs(), Kr.Code.roads(c, n, n, [p], Fk.Fars(), sd, Keeps(), 0, zs), +qs => Kr.Code.roads(Tail(), 0, 0, qs, Fk.Fars(), sd, Keeps(), 0, zs))

# each of the two by itself: together the ways of both would be one, which knows less
def Fairs(+c: Sh.Code, +n: U32, +b: Bool, +code: U32, +x: Kn.Fact, +sd: Kn.Side, +zs: Km.Zones()) -> Data:
  K.P2(Yes(Maybe.is_some(&2, Kp.Envs(), Roads(c, n, Env(b, code, x), sd, zs))), Yes(Maybe.is_some(&2, Kp.Envs(), Roads(c, n, Env.more(b, code, x), sd, zs))))

def Fair(+o: Ma.Op, +c: Sh.Code, +b: Bool, +m: Bool, +x: Kn.Fact, +sd: Kn.Side, +zs: Km.Zones()) -> Data:
  Fairs(c, Ma.Op.number(o), b, Code.of(m, o), x, sd, zs)

def at.jump_one(b: Bool, m: Bool) -> Fair(Ma.Op.jump_one{}, G.Group.op(Ma.Op.jump_one{}), b, m, No(), Plain.side(), Zones(b, [W([14], 0, 2)])):
  match b m:
    case True{} True{}:
      ({==}, {==})
    case True{} False{}:
      ({==}, {==})
    case False{} True{}:
      ({==}, {==})
    case False{} False{}:
      ({==}, {==})

def at.jump_two(b: Bool, m: Bool) -> Fair(Ma.Op.jump_two{}, G.Group.op(Ma.Op.jump_two{}), b, m, No(), Plain.side(), Zones(b, [W([14], 0, 4)])):
  match b m:
    case True{} True{}:
      ({==}, {==})
    case True{} False{}:
      ({==}, {==})
    case False{} True{}:
      ({==}, {==})
    case False{} False{}:
      ({==}, {==})

def at.new(b: Bool, m: Bool) -> Fair(Ma.Op.new{}, G.Group.op(Ma.Op.new{}), b, m, No(), Plain.side(), Zones(b, [W([13], 0, 2)])):
  match b m:
    case True{} True{}:
      ({==}, {==})
    case True{} False{}:
      ({==}, {==})
    case False{} True{}:
      ({==}, {==})
    case False{} False{}:
      ({==}, {==})

def at.go(b: Bool, m: Bool) -> Fair(Ma.Op.go{}, G.Group.op(Ma.Op.go{}), b, m, No(), Plain.side(), Zones(b, Nil{})):
  match b m:
    case True{} True{}:
      ({==}, {==})
    case True{} False{}:
      ({==}, {==})
    case False{} True{}:
      ({==}, {==})
    case False{} False{}:
      ({==}, {==})

def at.store(b: Bool, m: Bool) -> Fair(Ma.Op.store{}, G.Group.op(Ma.Op.store{}), b, m, No(), Plain.side(), Zones(b, Nil{})):
  match b m:
    case True{} True{}:
      ({==}, {==})
    case True{} False{}:
      ({==}, {==})
    case False{} True{}:
      ({==}, {==})
    case False{} False{}:
      ({==}, {==})

def at.put(b: Bool, m: Bool) -> Fair(Ma.Op.put{}, G.Group.op(Ma.Op.put{}), b, m, No(), Plain.side(), Zones(b, Nil{})):
  match b m:
    case True{} True{}:
      ({==}, {==})
    case True{} False{}:
      ({==}, {==})
    case False{} True{}:
      ({==}, {==})
    case False{} False{}:
      ({==}, {==})

def at.flat_get(b: Bool, m: Bool) -> Fair(Ma.Op.flat_get{}, G.Group.op(Ma.Op.flat_get{}), b, m, No(), Plain.side(), Zones(b, [W([13], 0, 2)])):
  match b m:
    case True{} True{}:
      ({==}, {==})
    case True{} False{}:
      ({==}, {==})
    case False{} True{}:
      ({==}, {==})
    case False{} False{}:
      ({==}, {==})

def at.flat_set(b: Bool, m: Bool) -> Fair(Ma.Op.flat_set{}, G.Group.op(Ma.Op.flat_set{}), b, m, No(), Plain.side(), Zones(b, Nil{})):
  match b m:
    case True{} True{}:
      ({==}, {==})
    case True{} False{}:
      ({==}, {==})
    case False{} True{}:
      ({==}, {==})
    case False{} False{}:
      ({==}, {==})

def at.host(b: Bool, m: Bool) -> Fair(Ma.Op.host{}, G.Group.op(Ma.Op.host{}), b, m, No(), Plain.side(), Zones(b, Nil{})):
  match b m:
    case True{} True{}:
      ({==}, {==})
    case True{} False{}:
      ({==}, {==})
    case False{} True{}:
      ({==}, {==})
    case False{} False{}:
      ({==}, {==})

def at.goto_one(b: Bool) -> Fair(Ma.Op.goto_one{}, G.Group.op(Ma.Op.goto_one{}), b, False{}, No(), Plain.side(), Zones(b, [W([14], 0, 2)])):
  match b:
    case True{}:
      ({==}, {==})
    case False{}:
      ({==}, {==})

def at.wrong(b: Bool) -> Fair(Ma.Op.goto_one{}, G.Group.op(Ma.Op.goto_one{}), b, False{}, Ik.Sym(16), Wrong.side(), Zones(b, Nil{})):
  match b:
    case True{}:
      ({==}, {==})
    case False{}:
      ({==}, {==})


def at.return(b: Bool, m: Bool) -> Fair(Ma.Op.return{}, Return(), b, m, No(), Side(Nil{}, Nil{}), Zones(b, Nil{})):
  match b m:
    case True{} True{}:
      ({==}, {==})
    case True{} False{}:
      ({==}, {==})
    case False{} True{}:
      ({==}, {==})
    case False{} False{}:
      ({==}, {==})
