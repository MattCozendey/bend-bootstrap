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

def Nums(vs: List<&2, Kn.Var>) -> List<&2, Kn.Var>:
  vs

def No() -> Kn.Fact:
  Kn.Fact.none{}

def N(+d: U32) -> Kn.Fact:
  Fk.Num(d)

def Watches() -> Kn.Fact:
  Kn.Fact.one{Nil{}, [0, 4294967295]}

# m: the mode, l: Late.var
def Vars(+code: U32, +x: Kn.Fact, +m: U32, +l: U32) -> List<&2, Kn.Var>:
  [Kn.Var{G.On(), N(1)}, Kn.Var{G.Base(), No()}, Kn.Var{G.Me(), N(0)}, Kn.Var{G.Bank(), No()}, Kn.Var{G.Rel(), Ik.Sym(2)}, Kn.Var{Ma.Two(), Ik.Sym(5)}, Kn.Var{G.Fail(), N(0)}, Kn.Var{G.Goes(), N(0)}, Kn.Var{G.Again(), N(0)}, Kn.Var{Ma.Run(), N(1)}, Kn.Var{G.Stage(), N(0)}, Kn.Var{G.Ent(), N(0)},
    Kn.Var{Ma.Fp(), Ik.Sym(9)}, Kn.Var{Ma.Alt(), Ik.Sym(10)}, Kn.Var{Ma.To(), Ik.Sym(9)}, Kn.Var{Ma.PD(), Ik.Sym(11)}, Kn.Var{Ma.PE(), Ik.Sym(12)}, Kn.Var{Ma.Many.var(), N(0)}, Kn.Var{Ma.Code(), N(code)}, Kn.Var{Ma.XL(), x}, Kn.Var{G.Late.var(), N(l)}, Kn.Var{G.Wish(), N(0)}, Kn.Var{G.Flat(), No()}, Kn.Var{G.Taken(), No()}, Kn.Var{G.T2(), No()},
    Kn.Var{G.U0(), No()}, Kn.Var{G.Watch(), Watches()}, Kn.Var{G.Fc(), N(0)}, Kn.Var{G.T(), No()}, Kn.Var{G.J(), No()}, Kn.Var{G.Aside(), N(0)}, Kn.Var{G.CH(), No()}, Kn.Var{G.CL(), No()}, Kn.Var{G.GL(), No()}, Kn.Var{G.GH(), No()}, Kn.Var{G.KL(), No()}, Kn.Var{G.KH(), No()}, Kn.Var{G.KF(), No()}, Kn.Var{G.Mode(), N(m)}, Kn.Var{G.Join(), N(0)}, Kn.Var{G.Ripe(), N(0)},
    Kn.Var{G.Spec(), No()}, Kn.Var{G.Ready(), No()}, Kn.Var{G.Early.var(), N(0)}, Kn.Var{G.Came(), No()}, Kn.Var{G.Phase(), No()}, Kn.Var{G.Stop(), No()}, Kn.Var{G.Aged(), N(0)}, Kn.Var{G.Allowed(), No()}, Kn.Var{G.Piece(), No()}, Kn.Var{G.Lo(), No()}, Kn.Var{Ma.U(), No()}, Kn.Var{Ma.W(), No()}, Kn.Var{Ma.Next(), No()}, Kn.Var{Ma.Sp(), No()}, Kn.Var{Ma.Acc(), No()},
    Kn.Var{Ma.YL(), No()}, Kn.Var{Ma.XHi(), No()}, Kn.Var{Ma.YHi(), No()}, Kn.Var{Ma.RL(), No()}, Kn.Var{Ma.RH(), No()}, Kn.Var{Ma.Ok(), No()}]

# the first lane has no checkpoint
def Env(+code: U32, +x: Kn.Fact, +m: U32, +l: U32) -> Kn.Env:
  Kn.Env{Vars(code, x, m, l), [Kn.Cell{[2], G.At.ground(), N(0)}]}

def W(+ks: Us(), +lo: U32, +n: U32) -> Km.Zone:
  Km.Zone{True{}, ks, lo, n}

# what the first lane may write while the others have no work (../../Machine/proofs/first_may.bend)
def Own() -> Km.Zones():
  [W(Nil{}, 0, 1), W(Nil{}, 3, 125), W([8], 0, 1), W([2], 0, 50), W([2], 96, 4), W([2], 123, 1)]

def Zones(+more: Km.Zones()) -> Km.Zones():
  Fk.Cat(more, Fk.Cat(Tz.Frames(), Own()))

# YL is neither w nor the low half of the bottom frame
def Far(+w: U32) -> List<&2, Kn.Rule>:
  [Kn.Rule{10, [20], 0, [], w, [], 0}, Kn.Rule{10, [20], 0, [], G.Bottom.bytes(), [], 0}]

# a goto that is no return of a collection, XHi is not 1920, and gives no frame, or the bottom frame
# 15 is XHi, 16 is YHi, 19 is YHi without its last seven bits, and 20 is YL, where that is no number that the lane looks for. w: Watch
def Goto.side(+more: List<&2, Kn.Rule>) -> Kn.Side:
  Tz.Side(List.append(&2, Kn.Rule, more, Con{Kn.Rule{10, [15], 0, [], 1920, [], 0}, Tz.Placed()}), Nil{})

def Bare() -> List<&2, Kn.Rule>:
  [Kn.Rule{9, [16], 0, [], 7, [19], 0}, Kn.Rule{10, [19], 0, [], 12, [], 0}]

def Goto.env(+yl: Kn.Fact, +m: U32, +l: U32, +w: Kn.Fact) -> Kn.Env:
  Kn.Env.set(Kn.Env.set(Kn.Env.set(Kn.Env.set(Env(Ma.Op.number(Ma.Op.goto_one{}), No(), m, l), Ma.XHi(), Ik.Sym(15)), Ma.YHi(), Ik.Sym(16)), Ma.YL(), yl), G.Watch(), w)

def Goto.fair(+more: List<&2, Kn.Rule>, +yl: Kn.Fact, +q: U32, +l: U32, +w: Kn.Fact) -> Data:
  Yes(Maybe.is_some(&2, Kp.Envs(), Tz.Roads(G.Group.op(Ma.Op.goto_one{}), Ma.Op.number(Ma.Op.goto_one{}), Goto.env(yl, q, l, w), Goto.side(more), Zones([W([14], 0, 2)]))))

def Fair.at(+o: Ma.Op, +c: Sh.Code, +m: Bool, +x: Kn.Fact, +sd: Kn.Side, +zs: Km.Zones(), +q: U32, +l: U32) -> Data:
  Yes(Maybe.is_some(&2, Kp.Envs(), Tz.Roads(c, Ma.Op.number(o), Env(Tz.Code.of(m, o), x, q, l), sd, zs)))

def t.jump_one.none.zero() -> Fair.at(Ma.Op.jump_one{}, G.Group.op(Ma.Op.jump_one{}), False{}, No(), Tz.Plain.side(), Zones([W([14], 0, 2)]), G.Mode.none(), 0):
  {==}

def t.jump_one.new.zero() -> Fair.at(Ma.Op.jump_one{}, G.Group.op(Ma.Op.jump_one{}), False{}, No(), Tz.Plain.side(), Zones([W([14], 0, 2)]), G.Mode.new(), 0):
  {==}

def t.jump_one.new.late() -> Fair.at(Ma.Op.jump_one{}, G.Group.op(Ma.Op.jump_one{}), False{}, No(), Tz.Plain.side(), Zones([W([14], 0, 2)]), G.Mode.new(), 2):
  {==}

def t.jump_two.none.zero() -> Fair.at(Ma.Op.jump_two{}, G.Group.op(Ma.Op.jump_two{}), False{}, No(), Tz.Plain.side(), Zones([W([14], 0, 4)]), G.Mode.none(), 0):
  {==}

def t.jump_two.new.zero() -> Fair.at(Ma.Op.jump_two{}, G.Group.op(Ma.Op.jump_two{}), False{}, No(), Tz.Plain.side(), Zones([W([14], 0, 4)]), G.Mode.new(), 0):
  {==}

def t.jump_two.new.late() -> Fair.at(Ma.Op.jump_two{}, G.Group.op(Ma.Op.jump_two{}), False{}, No(), Tz.Plain.side(), Zones([W([14], 0, 4)]), G.Mode.new(), 2):
  {==}

def t.new.none.zero() -> Fair.at(Ma.Op.new{}, G.Group.op(Ma.Op.new{}), False{}, No(), Tz.Plain.side(), Zones([W([13], 0, 2)]), G.Mode.none(), 0):
  {==}

def t.new.new.zero() -> Fair.at(Ma.Op.new{}, G.Group.op(Ma.Op.new{}), False{}, No(), Tz.Plain.side(), Zones([W([13], 0, 2)]), G.Mode.new(), 0):
  {==}

def t.new.new.late() -> Fair.at(Ma.Op.new{}, G.Group.op(Ma.Op.new{}), False{}, No(), Tz.Plain.side(), Zones([W([13], 0, 2)]), G.Mode.new(), 2):
  {==}

def t.store.none.zero() -> Fair.at(Ma.Op.store{}, G.Group.op(Ma.Op.store{}), False{}, No(), Tz.Plain.side(), Zones(Nil{}), G.Mode.none(), 0):
  {==}

def t.store.new.zero() -> Fair.at(Ma.Op.store{}, G.Group.op(Ma.Op.store{}), False{}, No(), Tz.Plain.side(), Zones(Nil{}), G.Mode.new(), 0):
  {==}

def t.store.new.late() -> Fair.at(Ma.Op.store{}, G.Group.op(Ma.Op.store{}), False{}, No(), Tz.Plain.side(), Zones(Nil{}), G.Mode.new(), 2):
  {==}

def t.put.none.zero() -> Fair.at(Ma.Op.put{}, G.Group.op(Ma.Op.put{}), False{}, No(), Tz.Plain.side(), Zones(Nil{}), G.Mode.none(), 0):
  {==}

def t.put.new.zero() -> Fair.at(Ma.Op.put{}, G.Group.op(Ma.Op.put{}), False{}, No(), Tz.Plain.side(), Zones(Nil{}), G.Mode.new(), 0):
  {==}

def t.put.new.late() -> Fair.at(Ma.Op.put{}, G.Group.op(Ma.Op.put{}), False{}, No(), Tz.Plain.side(), Zones(Nil{}), G.Mode.new(), 2):
  {==}

def t.flat_get.none.zero() -> Fair.at(Ma.Op.flat_get{}, G.Group.op(Ma.Op.flat_get{}), False{}, No(), Tz.Plain.side(), Zones([W([13], 0, 2)]), G.Mode.none(), 0):
  {==}

def t.flat_get.new.zero() -> Fair.at(Ma.Op.flat_get{}, G.Group.op(Ma.Op.flat_get{}), False{}, No(), Tz.Plain.side(), Zones([W([13], 0, 2)]), G.Mode.new(), 0):
  {==}

def t.flat_get.new.late() -> Fair.at(Ma.Op.flat_get{}, G.Group.op(Ma.Op.flat_get{}), False{}, No(), Tz.Plain.side(), Zones([W([13], 0, 2)]), G.Mode.new(), 2):
  {==}

def t.flat_set.none.zero() -> Fair.at(Ma.Op.flat_set{}, G.Group.op(Ma.Op.flat_set{}), False{}, No(), Tz.Plain.side(), Zones(Nil{}), G.Mode.none(), 0):
  {==}

def t.flat_set.new.zero() -> Fair.at(Ma.Op.flat_set{}, G.Group.op(Ma.Op.flat_set{}), False{}, No(), Tz.Plain.side(), Zones(Nil{}), G.Mode.new(), 0):
  {==}

def t.flat_set.new.late() -> Fair.at(Ma.Op.flat_set{}, G.Group.op(Ma.Op.flat_set{}), False{}, No(), Tz.Plain.side(), Zones(Nil{}), G.Mode.new(), 2):
  {==}

def t.host.none.zero() -> Fair.at(Ma.Op.host{}, G.Group.op(Ma.Op.host{}), False{}, No(), Tz.Plain.side(), Zones(Nil{}), G.Mode.none(), 0):
  {==}

def t.host.new.zero() -> Fair.at(Ma.Op.host{}, G.Group.op(Ma.Op.host{}), False{}, No(), Tz.Plain.side(), Zones(Nil{}), G.Mode.new(), 0):
  {==}

def t.host.new.late() -> Fair.at(Ma.Op.host{}, G.Group.op(Ma.Op.host{}), False{}, No(), Tz.Plain.side(), Zones(Nil{}), G.Mode.new(), 2):
  {==}

def t.return.none.zero() -> Fair.at(Ma.Op.return{}, Tz.Return(), False{}, No(), Tz.Side(Nil{}, Nil{}), Zones(Nil{}), G.Mode.none(), 0):
  {==}

def t.return.new.zero() -> Fair.at(Ma.Op.return{}, Tz.Return(), False{}, No(), Tz.Side(Nil{}, Nil{}), Zones(Nil{}), G.Mode.new(), 0):
  {==}

def t.return.new.late() -> Fair.at(Ma.Op.return{}, Tz.Return(), False{}, No(), Tz.Side(Nil{}, Nil{}), Zones(Nil{}), G.Mode.new(), 2):
  {==}

def t.go.none.zero() -> Fair.at(Ma.Op.go{}, G.Group.op(Ma.Op.go{}), False{}, No(), Tz.Plain.side(), Zones(Nil{}), G.Mode.none(), 0):
  {==}

def t.go.new.zero() -> Fair.at(Ma.Op.go{}, G.Group.op(Ma.Op.go{}), False{}, No(), Tz.Plain.side(), Zones(Nil{}), G.Mode.new(), 0):
  {==}

def t.go.new.late() -> Fair.at(Ma.Op.go{}, G.Group.op(Ma.Op.go{}), False{}, No(), Tz.Plain.side(), Zones(Nil{}), G.Mode.new(), 2):
  {==}

def t.goto_low.none.zero() -> Goto.fair(Nil{}, N(G.Bottom.bytes()), G.Mode.none(), 0, Watches()):
  {==}

def t.goto_at.none.zero.w0() -> Goto.fair(Bare(), N(0), G.Mode.none(), 0, N(0)):
  {==}

def t.goto_far.none.zero.w0() -> Goto.fair(List.append(&2, Kn.Rule, Far(0), Bare()), Ik.Sym(20), G.Mode.none(), 0, N(0)):
  {==}

def t.goto_at.none.zero.w4() -> Goto.fair(Bare(), N(4294967295), G.Mode.none(), 0, N(4294967295)):
  {==}

def t.goto_far.none.zero.w4() -> Goto.fair(List.append(&2, Kn.Rule, Far(4294967295), Bare()), Ik.Sym(20), G.Mode.none(), 0, N(4294967295)):
  {==}

def t.goto_low.new.zero() -> Goto.fair(Nil{}, N(G.Bottom.bytes()), G.Mode.new(), 0, Watches()):
  {==}

def t.goto_at.new.zero.w0() -> Goto.fair(Bare(), N(0), G.Mode.new(), 0, N(0)):
  {==}

def t.goto_far.new.zero.w0() -> Goto.fair(List.append(&2, Kn.Rule, Far(0), Bare()), Ik.Sym(20), G.Mode.new(), 0, N(0)):
  {==}

def t.goto_at.new.zero.w4() -> Goto.fair(Bare(), N(4294967295), G.Mode.new(), 0, N(4294967295)):
  {==}

def t.goto_far.new.zero.w4() -> Goto.fair(List.append(&2, Kn.Rule, Far(4294967295), Bare()), Ik.Sym(20), G.Mode.new(), 0, N(4294967295)):
  {==}

def t.goto_low.new.late() -> Goto.fair(Nil{}, N(G.Bottom.bytes()), G.Mode.new(), 2, Watches()):
  {==}

def t.goto_at.new.late.w0() -> Goto.fair(Bare(), N(0), G.Mode.new(), 2, N(0)):
  {==}

def t.goto_far.new.late.w0() -> Goto.fair(List.append(&2, Kn.Rule, Far(0), Bare()), Ik.Sym(20), G.Mode.new(), 2, N(0)):
  {==}

def t.goto_at.new.late.w4() -> Goto.fair(Bare(), N(4294967295), G.Mode.new(), 2, N(4294967295)):
  {==}

def t.goto_far.new.late.w4() -> Goto.fair(List.append(&2, Kn.Rule, Far(4294967295), Bare()), Ik.Sym(20), G.Mode.new(), 2, N(4294967295)):
  {==}
