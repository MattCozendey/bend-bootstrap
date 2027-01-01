# The words of control that a turn of a calm first lane writes
# ============================================================
#
# As ../../Machine/proofs/turn_zones.bend, for a lane that has no entry, no call beside and nothing to note (Idle of ./lanes_boots.bend). Then it writes none of the words of a bank, and the bank is not known here.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../Shader/impl.bend as Sh
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/first_known.bend as Fk
import ../../Machine/proofs/idle_known.bend as Ik
import ../../Machine/proofs/known.bend as Kn
import ../../Machine/proofs/known_mine.bend as Km
import ../../Machine/proofs/known_paths.bend as Kp
import ../../Machine/proofs/turn_zones.bend as Tz

def Us() -> Data:
  List<&2, U32>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def No() -> Kn.Fact:
  Kn.Fact.none{}

def N(+d: U32) -> Kn.Fact:
  Fk.Num(d)

# the mode of the lane, and what Late.var has
type Mode is Data:
  Mode.none{}
  Mode.new{}
  Mode.late{}

def Mode.number(m: Mode) -> U32:
  match m:
    case Mode.none{}:
      G.Mode.none()
    case Mode.new{}:
      G.Mode.new()
    case Mode.late{}:
      G.Mode.new()

def Mode.late(m: Mode) -> U32:
  match m:
    case Mode.late{}:
      2
    case _:
      0

def Watches() -> Kn.Fact:
  Kn.Fact.one{Nil{}, [0, 4294967295]}

# m: the mode, w: Watch
def Vars(+code: U32, +x: Kn.Fact, +m: Mode, +w: Kn.Fact, +xh: Kn.Fact, +yh: Kn.Fact, +yl: Kn.Fact) -> List<&2, Kn.Var>:
  [Kn.Var{G.On(), N(1)}, Kn.Var{G.Base(), No()}, Kn.Var{G.Me(), N(0)}, Kn.Var{G.Bank(), No()}, Kn.Var{G.Rel(), Ik.Sym(2)}, Kn.Var{Ma.Two(), Ik.Sym(5)}, Kn.Var{G.Fail(), N(0)}, Kn.Var{G.Goes(), N(0)}, Kn.Var{G.Again(), N(0)}, Kn.Var{Ma.Run(), N(1)}, Kn.Var{G.Stage(), N(0)}, Kn.Var{G.Ent(), N(0)},
    Kn.Var{Ma.Fp(), Ik.Sym(9)}, Kn.Var{Ma.Alt(), Ik.Sym(10)}, Kn.Var{Ma.To(), Ik.Sym(9)}, Kn.Var{Ma.PD(), Ik.Sym(11)}, Kn.Var{Ma.PE(), Ik.Sym(12)}, Kn.Var{Ma.Many.var(), N(0)}, Kn.Var{Ma.Code(), N(code)}, Kn.Var{Ma.XL(), x}, Kn.Var{G.Late.var(), N(Mode.late(m))}, Kn.Var{G.Wish(), N(0)}, Kn.Var{G.Flat(), No()}, Kn.Var{G.Taken(), No()}, Kn.Var{G.T2(), No()},
    Kn.Var{G.U0(), No()}, Kn.Var{G.Watch(), w}, Kn.Var{G.Fc(), N(0)}, Kn.Var{G.T(), No()}, Kn.Var{G.J(), No()}, Kn.Var{G.Aside(), N(0)}, Kn.Var{G.CH(), No()}, Kn.Var{G.CL(), No()}, Kn.Var{G.GL(), No()}, Kn.Var{G.GH(), No()}, Kn.Var{G.KL(), No()}, Kn.Var{G.KH(), No()}, Kn.Var{G.KF(), No()}, Kn.Var{G.Mode(), N(Mode.number(m))}, Kn.Var{G.Join(), N(0)}, Kn.Var{G.Ripe(), N(0)},
    Kn.Var{G.Spec(), No()}, Kn.Var{G.Ready(), No()}, Kn.Var{G.Early.var(), N(0)}, Kn.Var{G.Came(), No()}, Kn.Var{G.Phase(), No()}, Kn.Var{G.Stop(), No()}, Kn.Var{G.Aged(), N(0)}, Kn.Var{G.Allowed(), No()}, Kn.Var{G.Piece(), No()}, Kn.Var{G.Lo(), No()}, Kn.Var{Ma.U(), No()}, Kn.Var{Ma.W(), No()}, Kn.Var{Ma.Next(), No()}, Kn.Var{Ma.Sp(), No()}, Kn.Var{Ma.Acc(), No()},
    Kn.Var{Ma.YL(), yl}, Kn.Var{Ma.XHi(), xh}, Kn.Var{Ma.YHi(), yh}, Kn.Var{Ma.RL(), No()}, Kn.Var{Ma.RH(), No()}, Kn.Var{Ma.Ok(), No()}]

# the first lane has no checkpoint
def Env.of(+vs: List<&2, Kn.Var>) -> Kn.Env:
  Kn.Env{vs, [Kn.Cell{[2], G.At.ground(), N(0)}]}

def Env(+code: U32, +m: Mode) -> Kn.Env:
  Env.of(Vars(code, No(), m, Watches(), No(), No(), No()))

def W(+ks: Us(), +lo: U32, +n: U32) -> Km.Zone:
  Km.Zone{True{}, ks, lo, n}

# what the first lane may write while the others have no work (../../Machine/proofs/first_may.bend)
def Own() -> Km.Zones():
  [W(Nil{}, 0, 1), W(Nil{}, 3, 125), W([2], 0, 50), W([2], 96, 4), W([2], 123, 1)]

def Zones(+more: Km.Zones()) -> Km.Zones():
  Fk.Cat(more, Fk.Cat(Tz.Frames(), Own()))

# What the second value of a goto is
# ----------------------------------

def Watch(+b: Bool) -> U32:
  Bool.pick(U32, b, 4294967295, 0)

# low: the bottom frame. at: its low half is the number that the lane looks for. far: it is neither
type Value is Data:
  Value.low{}
  Value.at{b: Bool}
  Value.far{b: Bool}

def Value.watch(y: Value) -> Kn.Fact:
  match y:
    case Value.low{}:
      Watches()
    case Value.at{+b}:
      N(Watch(b))
    case Value.far{+b}:
      N(Watch(b))

def Value.fact(y: Value) -> Kn.Fact:
  match y:
    case Value.low{}:
      N(G.Bottom.bytes())
    case Value.at{+b}:
      N(Watch(b))
    case Value.far{_}:
      Ik.Sym(20)

# 19 is YHi >> 7, 20 is YL, 21 is XHi, and 22 is YHi: no frame
def Bare() -> List<&2, Kn.Rule>:
  [Kn.Rule{9, [22], 0, [], 7, [19], 0}, Kn.Rule{10, [19], 0, [], 12, [], 0}]

def Value.rules(y: Value) -> List<&2, Kn.Rule>:
  match y:
    case Value.low{}:
      Nil{}
    case Value.at{_}:
      Bare()
    case Value.far{+b}:
      Con{Kn.Rule{10, [20], 0, [], Watch(b), [], 0}, Con{Kn.Rule{10, [20], 0, [], G.Bottom.bytes(), [], 0}, Bare()}}

# XHi is not 1920: no return of a collection
def Goto.side(+y: Value) -> Kn.Side:
  Tz.Side(List.append(&2, Kn.Rule, Value.rules(y), Con{Kn.Rule{10, [21], 0, [], 1920, [], 0}, Tz.Placed()}), Nil{})

# 16 is the first operand, and 15 the word of the program there, which is not 11
def Wrong.side(+y: Value) -> Kn.Side:
  Tz.Side(List.append(&2, Kn.Rule, Value.rules(y), [Kn.Rule{10, [21], 0, [], 1920, [], 0}, Kn.Rule{10, [15], 0, [11], 0, [], 0}]), [Kn.Cell{[16], 0, Ik.Sym(15)}])

def Goto.code() -> Sh.Code:
  G.Group.op(Ma.Op.goto_one{})

def Goto.number() -> U32:
  Ma.Op.number(Ma.Op.goto_one{})

def Goto.env(+x: Kn.Fact, +y: Value, +m: Mode) -> Kn.Env:
  Env.of(Vars(Goto.number(), x, m, Value.watch(y), Ik.Sym(21), Ik.Sym(22), Value.fact(y)))

def Fair(+c: Sh.Code, +n: U32, +p: Kn.Env, +sd: Kn.Side, +zs: Km.Zones()) -> Data:
  Yes(Maybe.is_some(&2, Kp.Envs(), Tz.Roads(c, n, p, sd, zs)))

def At(+o: Ma.Op, +c: Sh.Code, +m: Mode, +k: Bool, +sd: Kn.Side, +zs: Km.Zones()) -> Data:
  Fair(c, Ma.Op.number(o), Env(Tz.Code.of(k, o), m), sd, zs)

# Each operation
# --------------

def t.jump_one(m: Mode, k: Bool) -> At(Ma.Op.jump_one{}, G.Group.op(Ma.Op.jump_one{}), m, k, Tz.Plain.side(), Zones([W([14], 0, 2)])):
  match m k:
    case Mode.none{} True{}:
      {==}
    case Mode.none{} False{}:
      {==}
    case Mode.new{} True{}:
      {==}
    case Mode.new{} False{}:
      {==}
    case Mode.late{} True{}:
      {==}
    case Mode.late{} False{}:
      {==}

def t.jump_two(m: Mode, k: Bool) -> At(Ma.Op.jump_two{}, G.Group.op(Ma.Op.jump_two{}), m, k, Tz.Plain.side(), Zones([W([14], 0, 4)])):
  match m k:
    case Mode.none{} True{}:
      {==}
    case Mode.none{} False{}:
      {==}
    case Mode.new{} True{}:
      {==}
    case Mode.new{} False{}:
      {==}
    case Mode.late{} True{}:
      {==}
    case Mode.late{} False{}:
      {==}

def t.new(m: Mode, k: Bool) -> At(Ma.Op.new{}, G.Group.op(Ma.Op.new{}), m, k, Tz.Plain.side(), Zones([W([13], 0, 2)])):
  match m k:
    case Mode.none{} True{}:
      {==}
    case Mode.none{} False{}:
      {==}
    case Mode.new{} True{}:
      {==}
    case Mode.new{} False{}:
      {==}
    case Mode.late{} True{}:
      {==}
    case Mode.late{} False{}:
      {==}

def t.go(m: Mode, k: Bool) -> At(Ma.Op.go{}, G.Group.op(Ma.Op.go{}), m, k, Tz.Plain.side(), Zones(Nil{})):
  match m k:
    case Mode.none{} True{}:
      {==}
    case Mode.none{} False{}:
      {==}
    case Mode.new{} True{}:
      {==}
    case Mode.new{} False{}:
      {==}
    case Mode.late{} True{}:
      {==}
    case Mode.late{} False{}:
      {==}

def t.store(m: Mode, k: Bool) -> At(Ma.Op.store{}, G.Group.op(Ma.Op.store{}), m, k, Tz.Plain.side(), Zones(Nil{})):
  match m k:
    case Mode.none{} True{}:
      {==}
    case Mode.none{} False{}:
      {==}
    case Mode.new{} True{}:
      {==}
    case Mode.new{} False{}:
      {==}
    case Mode.late{} True{}:
      {==}
    case Mode.late{} False{}:
      {==}

def t.put(m: Mode, k: Bool) -> At(Ma.Op.put{}, G.Group.op(Ma.Op.put{}), m, k, Tz.Plain.side(), Zones(Nil{})):
  match m k:
    case Mode.none{} True{}:
      {==}
    case Mode.none{} False{}:
      {==}
    case Mode.new{} True{}:
      {==}
    case Mode.new{} False{}:
      {==}
    case Mode.late{} True{}:
      {==}
    case Mode.late{} False{}:
      {==}

def t.flat_get(m: Mode, k: Bool) -> At(Ma.Op.flat_get{}, G.Group.op(Ma.Op.flat_get{}), m, k, Tz.Plain.side(), Zones([W([13], 0, 2)])):
  match m k:
    case Mode.none{} True{}:
      {==}
    case Mode.none{} False{}:
      {==}
    case Mode.new{} True{}:
      {==}
    case Mode.new{} False{}:
      {==}
    case Mode.late{} True{}:
      {==}
    case Mode.late{} False{}:
      {==}

def t.flat_set(m: Mode, k: Bool) -> At(Ma.Op.flat_set{}, G.Group.op(Ma.Op.flat_set{}), m, k, Tz.Plain.side(), Zones(Nil{})):
  match m k:
    case Mode.none{} True{}:
      {==}
    case Mode.none{} False{}:
      {==}
    case Mode.new{} True{}:
      {==}
    case Mode.new{} False{}:
      {==}
    case Mode.late{} True{}:
      {==}
    case Mode.late{} False{}:
      {==}

def t.host(m: Mode, k: Bool) -> At(Ma.Op.host{}, G.Group.op(Ma.Op.host{}), m, k, Tz.Plain.side(), Zones(Nil{})):
  match m k:
    case Mode.none{} True{}:
      {==}
    case Mode.none{} False{}:
      {==}
    case Mode.new{} True{}:
      {==}
    case Mode.new{} False{}:
      {==}
    case Mode.late{} True{}:
      {==}
    case Mode.late{} False{}:
      {==}

def t.return(m: Mode, k: Bool) -> At(Ma.Op.return{}, Tz.Return(), m, k, Tz.Side(Nil{}, Nil{}), Zones(Nil{})):
  match m k:
    case Mode.none{} True{}:
      {==}
    case Mode.none{} False{}:
      {==}
    case Mode.new{} True{}:
      {==}
    case Mode.new{} False{}:
      {==}
    case Mode.late{} True{}:
      {==}
    case Mode.late{} False{}:
      {==}

def t.goto_one(m: Mode, y: Value) -> Fair(Goto.code(), Goto.number(), Goto.env(No(), y, m), Goto.side(y), Zones([W([14], 0, 2)])):
  match m y:
    case Mode.none{} Value.low{}:
      {==}
    case Mode.none{} Value.at{True{}}:
      {==}
    case Mode.none{} Value.at{False{}}:
      {==}
    case Mode.none{} Value.far{True{}}:
      {==}
    case Mode.none{} Value.far{False{}}:
      {==}
    case Mode.new{} Value.low{}:
      {==}
    case Mode.new{} Value.at{True{}}:
      {==}
    case Mode.new{} Value.at{False{}}:
      {==}
    case Mode.new{} Value.far{True{}}:
      {==}
    case Mode.new{} Value.far{False{}}:
      {==}
    case Mode.late{} Value.low{}:
      {==}
    case Mode.late{} Value.at{True{}}:
      {==}
    case Mode.late{} Value.at{False{}}:
      {==}
    case Mode.late{} Value.far{True{}}:
      {==}
    case Mode.late{} Value.far{False{}}:
      {==}

def t.wrong(m: Mode, y: Value) -> Fair(Goto.code(), Goto.number(), Goto.env(Ik.Sym(16), y, m), Wrong.side(y), Zones(Nil{})):
  match m y:
    case Mode.none{} Value.low{}:
      {==}
    case Mode.none{} Value.at{True{}}:
      {==}
    case Mode.none{} Value.at{False{}}:
      {==}
    case Mode.none{} Value.far{True{}}:
      {==}
    case Mode.none{} Value.far{False{}}:
      {==}
    case Mode.new{} Value.low{}:
      {==}
    case Mode.new{} Value.at{True{}}:
      {==}
    case Mode.new{} Value.at{False{}}:
      {==}
    case Mode.new{} Value.far{True{}}:
      {==}
    case Mode.new{} Value.far{False{}}:
      {==}
    case Mode.late{} Value.low{}:
      {==}
    case Mode.late{} Value.at{True{}}:
      {==}
    case Mode.late{} Value.at{False{}}:
      {==}
    case Mode.late{} Value.far{True{}}:
      {==}
    case Mode.late{} Value.far{False{}}:
      {==}
