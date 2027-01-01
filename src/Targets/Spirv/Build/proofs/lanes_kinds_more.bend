# What a turn of the kinds says and asks says
# ===========================================
#
# As ./lanes_kinds.bend, for two more kinds.
#
#   is.says   FACT: the instruction is a return to the last frame that the lane watches, which is the one of its own work (the phase is 3), and the task that offered it was not left
#   is.asks   FACT: the instruction is a question to the host, and not one that sends the first lane back to its checkpoint

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/passes.bend as Pa
import ./lanes_lane.bend as L

def Num(d: L.Deed) -> Nat:
  match d:
    case L.Deed.asks{}:
      1n
    case L.Deed.says{}:
      5n
    case _:
      0n

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def No(b: Bool) -> Data:
  {b == False{} : Bool}

# d is of the kind k, or not
def Of(d: L.Deed, +k: Nat) -> Data:
  {Nat.is_eq(Num(d), k) == True{} : Bool}

def Not(d: L.Deed, +k: Nat) -> Data:
  {Nat.is_eq(Num(d), k) == False{} : Bool}

def both(-G: Data, +d: L.Deed, +k: Nat, a: Of(d, k), b: Not(d, k)) -> G:
  K.ft(G, Equal.trans(Bool, True{}, Nat.is_eq(Num(d), k), False{}, Equal.sym(Bool, Nat.is_eq(Num(d), k), True{}, a), b))

def not.pick(b: Bool, +a: L.Deed, +c: L.Deed, +k: Nat, x: Not(a, k), y: Not(c, k)) -> Not(L.Deed.pick(b, a, c), k):
  match b:
    case True{}:
      x
    case False{}:
      y

# the second one is not of the kind, so the test said yes
def first(b: Bool, +a: L.Deed, +c: L.Deed, +k: Nat, h: Of(L.Deed.pick(b, a, c), k), n: Not(c, k)) -> Gc.And(Yes(b), Of(a, k)):
  match b:
    case True{}:
      ({==}, h)
    case False{}:
      both(Gc.And(Yes(False{}), Of(a, k)), c, k, h, n)

# the first one is not, so it said no
def second(b: Bool, +a: L.Deed, +c: L.Deed, +k: Nat, h: Of(L.Deed.pick(b, a, c), k), n: Not(a, k)) -> Gc.And(No(b), Of(c, k)):
  match b:
    case True{}:
      both(Gc.And(No(True{}), Of(c, k)), a, k, h, n)
    case False{}:
      ({==}, h)

# The questions
# -------------

def Return(+n: U32, +x: Me.St) -> Bool:
  L.Is(G.Op.is(Ma.Op.goto_one{}), n, x) && L.Is(Ma.Eq(Sh.Exp.at{1, Ma.Shr(G.V(G.KL()), 2)}, Ma.X()), n, x)

def Joins(+n: U32, +x: Me.St) -> Bool:
  L.Is(G.V(G.Join()), n, x)

def Watched(+n: U32, +x: Me.St) -> Bool:
  L.Is(Ma.Eq(G.V(G.KL()), G.V(G.Watch())), n, x)

def Phase(+n: U32, +x: Me.St, +p: U32) -> Bool:
  L.Is(Ma.Eq(G.V(G.Phase()), G.K(p)), n, x)

def Left(+n: U32, +x: Me.St) -> Bool:
  L.Is(G.Rec(G.M(G.K(G.At.own())), Ma.Add(G.K(6), G.V(G.Bank()))), n, x)

def Owns(+n: U32, +x: Me.St) -> L.Deed:
  L.Deed.pick(Left(n, x), L.Deed.adopts{}, L.Deed.says{})

def Beside(+n: U32, +y: Me.St) -> L.Deed:
  L.Deed.pick(L.Is(G.V(G.Stage()), n, y), L.Deed.parks{}, L.Deed.pick(L.Is(L.Doing.exp(4), n, y), L.Deed.leaves{}, L.Deed.pick(L.Is(G.V(G.Taken()), n, y), L.Deed.gets{}, L.Deed.beside{})))

# A value for a frame, or a call on one
# -------------------------------------

def Given(+n: U32, +x: Me.St) -> L.Deed:
  L.Deed.pick(Joins(n, x), L.Deed.skips{}, L.Deed.pick(Watched(n, x), L.Deed.pick(Phase(n, x, 1), L.Deed.joins{}, L.Deed.pick(Phase(n, x, 3), Owns(n, x), L.Deed.pops{})), L.Deed.calls{}))

def Called(+n: U32, +x: Me.St, +y: Me.St) -> L.Deed:
  L.Deed.pick(Joins(n, x), Beside(n, y), L.Deed.notes{})

# what the kind k says of the variables x before the jump
def Frame(k: Nat, +n: U32, +x: Me.St) -> Data:
  match k:
    case 5n:
      Gc.And(Yes(Return(n, x)), Gc.And(No(Joins(n, x)), Gc.And(Yes(Watched(n, x)), Gc.And(Yes(Phase(n, x, 3)), No(Left(n, x))))))
    case _:
      Empty

def Some.frame(+n: U32, +x: Me.St, +k: Nat) -> Data:
  Hp.Ex(Nat, i => Gc.And({k == i : Nat}, Frame(i, n, x)))

def beside.not(+n: U32, +y: Me.St, +k: Nat, +z: {Nat.is_eq(0n, k) == False{} : Bool}) -> Not(Beside(n, y), k):
  not.pick(L.Is(G.V(G.Stage()), n, y), L.Deed.parks{}, L.Deed.pick(L.Is(L.Doing.exp(4), n, y), L.Deed.leaves{}, L.Deed.pick(L.Is(G.V(G.Taken()), n, y), L.Deed.gets{}, L.Deed.beside{})), k, z,
    not.pick(L.Is(L.Doing.exp(4), n, y), L.Deed.leaves{}, L.Deed.pick(L.Is(G.V(G.Taken()), n, y), L.Deed.gets{}, L.Deed.beside{}), k, z, not.pick(L.Is(G.V(G.Taken()), n, y), L.Deed.gets{}, L.Deed.beside{}, k, z, z)))

def owns.if(o: Bool, +n: U32, +x: Me.St, +k: Nat, +z: {Nat.is_eq(0n, k) == False{} : Bool}, +er: Yes(Return(n, x)), +ej: No(Joins(n, x)), +ew: Yes(Watched(n, x)), +e3: Yes(Phase(n, x, 3)), +eo: {Left(n, x) == o : Bool}, h: Of(L.Deed.pick(o, L.Deed.adopts{}, L.Deed.says{}), k)) -> Some.frame(n, x, k):
  match o:
    case True{}:
      both(Some.frame(n, x, k), L.Deed.adopts{}, k, h, z)
    case False{}:
      (5n, (Equal.sym(Nat, 5n, k, K.eq.nat(5n, k, h)), (er, (ej, (ew, (e3, eo))))))

def frame.if(r: Bool, j: Bool, w: Bool, p1: Bool, p3: Bool, +n: U32, +x: Me.St, +y: Me.St, +k: Nat, +z: {Nat.is_eq(0n, k) == False{} : Bool},
  +er: {Return(n, x) == r : Bool}, +ej: {Joins(n, x) == j : Bool}, +ew: {Watched(n, x) == w : Bool}, +e3: {Phase(n, x, 3) == p3 : Bool},
  h: Of(L.Deed.pick(r, L.Deed.pick(j, L.Deed.skips{}, L.Deed.pick(w, L.Deed.pick(p1, L.Deed.joins{}, L.Deed.pick(p3, Owns(n, x), L.Deed.pops{})), L.Deed.calls{})), L.Deed.pick(j, Beside(n, y), L.Deed.notes{})), k)) -> Some.frame(n, x, k):
  match r j w p1 p3:
    case True{} True{} _ _ _:
      both(Some.frame(n, x, k), L.Deed.skips{}, k, h, z)
    case True{} False{} True{} True{} _:
      both(Some.frame(n, x, k), L.Deed.joins{}, k, h, z)
    case True{} False{} True{} False{} True{}:
      owns.if(Left(n, x), n, x, k, z, er, ej, ew, e3, {==}, h)
    case True{} False{} True{} False{} False{}:
      both(Some.frame(n, x, k), L.Deed.pops{}, k, h, z)
    case True{} False{} False{} _ _:
      both(Some.frame(n, x, k), L.Deed.calls{}, k, h, z)
    case False{} True{} _ _ _:
      both(Some.frame(n, x, k), Beside(n, y), k, h, beside.not(n, y, k, z))
    case False{} False{} _ _ _:
      both(Some.frame(n, x, k), L.Deed.notes{}, k, h, z)

def framed(+n: U32, +x: Me.St, +k: Nat, h: Hp.Ex(Nat, i => Gc.And({k == i : Nat}, Frame(i, n, x)))) -> Frame(k, n, x):
  (+i, (+e, f)) = h
  %Equal.sym(Nat, k, i, e) : Frame(_, n, x)
  f

# LEMMA
def frame(+n: U32, +x: Me.St, +y: Me.St, +k: Nat, +z: {Nat.is_eq(0n, k) == False{} : Bool}, h: Of(L.Deed.frame(n, x, y), k)) -> Frame(k, n, x):
  framed(n, x, k, frame.if(Return(n, x), Joins(n, x), Watched(n, x), Phase(n, x, 1), Phase(n, x, 3), n, x, y, k, z, {==}, {==}, {==}, {==}, h))

# The jump
# --------

def Collected(+n: U32, +x: Me.St) -> Bool:
  L.Is(Ma.And(G.Op.is(Ma.Op.goto_one{}), Ma.Eq(Ma.XH(), G.K(1920))), n, x)

def Last(+n: U32, +x: Me.St) -> Bool:
  L.Is(Ma.And(G.Op.is(Ma.Op.goto_one{}), Ma.Eq(G.V(G.KL()), G.K(G.Bottom.bytes()))), n, x) && L.Is(Ma.Eq(Sh.Exp.at{1, G.K(U32.shrn(G.Bottom.bytes(), 2n))}, Ma.X()), n, x)

# x: with the keys. It is a jump with a frame, none of a collection and not the end of the turn
def Jump(+k: Nat, +n: U32, +x: Me.St) -> Data:
  Gc.And(No(Collected(n, x)), Gc.And(No(Last(n, x)), Gc.And(Yes(L.Is(G.IsFrame(G.V(G.KH())), n, x)), Frame(k, n, x))))

def jump.in(+n: U32, +x: Me.St, +y: Me.St, +k: Nat, +z: {Nat.is_eq(0n, k) == False{} : Bool}, h: Gc.And(Yes(L.Is(G.IsFrame(G.V(G.KH())), n, x)), Of(L.Deed.frame(n, x, y), k))) -> Gc.And(Yes(L.Is(G.IsFrame(G.V(G.KH())), n, x)), Frame(k, n, x)):
  (a, b) = h
  (a, frame(n, x, y, k, z, b))

def jump.last(+n: U32, +x: Me.St, +y: Me.St, +k: Nat, +z: {Nat.is_eq(0n, k) == False{} : Bool}, h: Gc.And(No(Last(n, x)), Of(L.Deed.pick(L.Is(G.IsFrame(G.V(G.KH())), n, x), L.Deed.frame(n, x, y), L.Deed.calls{}), k))) -> Gc.And(No(Last(n, x)), Gc.And(Yes(L.Is(G.IsFrame(G.V(G.KH())), n, x)), Frame(k, n, x))):
  (a, b) = h
  (a, jump.in(n, x, y, k, z, first(L.Is(G.IsFrame(G.V(G.KH())), n, x), L.Deed.frame(n, x, y), L.Deed.calls{}, k, b, z)))

def jump.of(+n: U32, +x: Me.St, +y: Me.St, +k: Nat, +z: {Nat.is_eq(0n, k) == False{} : Bool}, h: Gc.And(No(Collected(n, x)), Of(L.Deed.pick(Last(n, x), L.Deed.last{}, L.Deed.pick(L.Is(G.IsFrame(G.V(G.KH())), n, x), L.Deed.frame(n, x, y), L.Deed.calls{})), k))) -> Jump(k, n, x):
  (a, b) = h
  (a, jump.last(n, x, y, k, z, second(Last(n, x), L.Deed.last{}, L.Deed.pick(L.Is(G.IsFrame(G.V(G.KH())), n, x), L.Deed.frame(n, x, y), L.Deed.calls{}), k, b, z)))

# LEMMA
def jump(+n: U32, +x: Me.St, +y: Me.St, +k: Nat, +z: {Nat.is_eq(0n, k) == False{} : Bool}, h: Of(L.Deed.jump(n, x, y), k)) -> Jump(k, n, x):
  jump.of(n, x, y, k, z, second(Collected(n, x), L.Deed.collected{}, L.Deed.pick(Last(n, x), L.Deed.last{}, L.Deed.pick(L.Is(G.IsFrame(G.V(G.KH())), n, x), L.Deed.frame(n, x, y), L.Deed.calls{})), k, h, z))

# Nothing else comes in this turn
# -------------------------------

def Known(+n: U32, +z: Me.St) -> Bool:
  L.Is(Ma.And(Ma.Ne(G.V(G.Goes()), G.K(0)), Ma.Eq(G.Changed(), G.K(0))), n, z)

def Due(+n: U32, +z: Me.St) -> Bool:
  Known(n, z) && L.Is(G.Due(), n, z)

def Soon(+n: U32, +z: Me.St) -> Bool:
  Known(n, z) && L.Is(G.Soon(), n, z)

def Learns(+n: U32, +y: Me.St) -> Bool:
  L.Is(Ma.Eq(G.V(G.Stage()), G.K(12)), n, y)

def Late(+n: U32, +x: Me.St, +y: Me.St) -> Bool:
  L.Is(G.V(G.Late.var()), n, x) && Bool.not(L.Is(G.V(G.Late.var()), n, y))

# x: with the keys; y: after Before; z: after the operation
def Quiet(+n: U32, +x: Me.St, +y: Me.St, +z: Me.St) -> Data:
  Gc.And(No(Due(n, z)), Gc.And(No(Soon(n, z)), Gc.And(No(Learns(n, y)), No(Late(n, x, y)))))

def Rest3(+n: U32, +x: Me.St, +y: Me.St) -> L.Deed:
  L.Deed.pick(Late(n, x, y), L.Deed.lates{}, L.Deed.jump(n, x, y))

def Rest2(+n: U32, +x: Me.St, +y: Me.St) -> L.Deed:
  L.Deed.pick(Learns(n, y), L.Deed.learns{}, Rest3(n, x, y))

def Shows(+n: U32, +z: Me.St) -> L.Deed:
  L.Deed.pick(L.Is(G.Bare(), n, z), L.Deed.wants{}, L.Deed.shows{})

def Rest1(+n: U32, +x: Me.St, +y: Me.St, +z: Me.St) -> L.Deed:
  L.Deed.pick(Soon(n, z), Shows(n, z), Rest2(n, x, y))

def after3(+n: U32, +x: Me.St, +y: Me.St, +k: Nat, +o: {Nat.is_eq(0n, k) == False{} : Bool}, h: Gc.And(No(Late(n, x, y)), Of(L.Deed.jump(n, x, y), k))) -> Gc.And(No(Late(n, x, y)), Jump(k, n, x)):
  (a, b) = h
  (a, jump(n, x, y, k, o, b))

def after2(+n: U32, +x: Me.St, +y: Me.St, +k: Nat, +o: {Nat.is_eq(0n, k) == False{} : Bool}, h: Gc.And(No(Learns(n, y)), Of(Rest3(n, x, y), k))) -> Gc.And(No(Learns(n, y)), Gc.And(No(Late(n, x, y)), Jump(k, n, x))):
  (a, b) = h
  (a, after3(n, x, y, k, o, second(Late(n, x, y), L.Deed.lates{}, L.Deed.jump(n, x, y), k, b, o)))

def after1(+n: U32, +x: Me.St, +y: Me.St, +z: Me.St, +k: Nat, +o: {Nat.is_eq(0n, k) == False{} : Bool}, h: Gc.And(No(Soon(n, z)), Of(Rest2(n, x, y), k))) -> Gc.And(No(Soon(n, z)), Gc.And(No(Learns(n, y)), Gc.And(No(Late(n, x, y)), Jump(k, n, x)))):
  (a, b) = h
  (a, after2(n, x, y, k, o, second(Learns(n, y), L.Deed.learns{}, Rest3(n, x, y), k, b, o)))

def after0(+n: U32, +x: Me.St, +y: Me.St, +z: Me.St, +k: Nat, +o: {Nat.is_eq(0n, k) == False{} : Bool}, h: Gc.And(No(Due(n, z)), Of(Rest1(n, x, y, z), k))) -> Gc.And(No(Due(n, z)), Gc.And(No(Soon(n, z)), Gc.And(No(Learns(n, y)), Gc.And(No(Late(n, x, y)), Jump(k, n, x))))):
  (a, b) = h
  (a, after1(n, x, y, z, k, o, second(Soon(n, z), Shows(n, z), Rest2(n, x, y), k, b, not.pick(L.Is(G.Bare(), n, z), L.Deed.wants{}, L.Deed.shows{}, k, o, o))))

def quiet.of(+n: U32, +x: Me.St, +y: Me.St, +z: Me.St, +k: Nat, h: Gc.And(No(Due(n, z)), Gc.And(No(Soon(n, z)), Gc.And(No(Learns(n, y)), Gc.And(No(Late(n, x, y)), Jump(k, n, x)))))) -> Gc.And(Quiet(n, x, y, z), Jump(k, n, x)):
  (a, (b, (c, (d, e)))) = h
  ((a, (b, (c, d))), e)

# LEMMA
def after(+n: U32, +x: Me.St, +y: Me.St, +z: Me.St, +k: Nat, +o: {Nat.is_eq(0n, k) == False{} : Bool}, h: Of(L.Deed.after(n, x, y, z), k)) -> Gc.And(Quiet(n, x, y, z), Jump(k, n, x)):
  quiet.of(n, x, y, z, k, after0(n, x, y, z, k, o, second(Due(n, z), L.Deed.halts{}, Rest1(n, x, y, z), k, h, o)))

# The instruction
# ---------------

# with the keys, after Before, and after the operation
def Keys(+n: U32, +x: Me.St) -> Me.St:
  L.From(L.Does(L.Keys.code(), n, x), x)

def Before(+n: U32, +x: Me.St) -> Me.St:
  L.From(L.Does(L.Before.code(), n, x), x)

def Done(+n: U32, +x: Me.St) -> Me.St:
  L.From(L.Does(L.Op.code(), n, Before(n, x)), Before(n, x))

# x: after the operation as the lane has it
def Marked(+k: Nat, +n: U32, +x: Me.St) -> Data:
  Gc.And(Yes(L.Is(G.V(G.Goes()), n, x)), Gc.And(Yes(L.Is(G.Safe(), n, x)), Gc.And(Quiet(n, Keys(n, x), Before(n, x), Done(n, x)), Jump(k, n, Keys(n, x)))))

def marked2(+n: U32, +x: Me.St, +k: Nat, +o: {Nat.is_eq(0n, k) == False{} : Bool}, h: Gc.And(Yes(L.Is(G.Safe(), n, x)), Of(L.Deed.after(n, Keys(n, x), Before(n, x), Done(n, x)), k))) -> Gc.And(Yes(L.Is(G.Safe(), n, x)), Gc.And(Quiet(n, Keys(n, x), Before(n, x), Done(n, x)), Jump(k, n, Keys(n, x)))):
  (a, b) = h
  (a, after(n, Keys(n, x), Before(n, x), Done(n, x), k, o, b))

def marked1(+n: U32, +x: Me.St, +k: Nat, +o: {Nat.is_eq(0n, k) == False{} : Bool}, h: Gc.And(Yes(L.Is(G.V(G.Goes()), n, x)), Of(L.Deed.jumps(n, x), k))) -> Marked(k, n, x):
  (a, b) = h
  (a, marked2(n, x, k, o, first(L.Is(G.Safe(), n, x), L.Deed.after(n, Keys(n, x), Before(n, x), Done(n, x)), L.Deed.inner{}, k, b, o)))

# LEMMA
def marked(+n: U32, +x: Me.St, +k: Nat, +o: {Nat.is_eq(0n, k) == False{} : Bool}, h: Of(L.Deed.marked(n, x), k)) -> Marked(k, n, x):
  marked1(n, x, k, o, first(L.Is(G.V(G.Goes()), n, x), L.Deed.jumps(n, x), L.Deed.plain{}, k, h, o))

def no.jump(+n: U32, +x: Me.St, h: Marked(1n, n, x)) -> Empty:
  (_, (_, (_, (_, (_, (_, e)))))) = h
  e

# a jump is no question
def ask.if(q: Bool, +n: U32, +x: Me.St, e: {Nat.is_eq(Num(L.Deed.marked(n, x)), 1n) == q : Bool}) -> Not(L.Deed.marked(n, x), 1n):
  match q:
    case True{}:
      Empty.absurd(Not(L.Deed.marked(n, x), 1n), no.jump(n, x, marked(n, x, 1n, {==}, e)))
    case False{}:
      e

def no.ask(+n: U32, +x: Me.St) -> Not(L.Deed.marked(n, x), 1n):
  ask.if(Nat.is_eq(Num(L.Deed.marked(n, x)), 1n), n, x, {==})

# after the operation o as the lane has it
def Op(o: Ma.Op, +n: U32, +x: Me.St) -> Me.St:
  L.From(L.Does(G.Group.op(o), n, x), x)

def Is.op(o: Ma.Op, +n: U32, +x: Me.St) -> Bool:
  L.Is(L.Op.exp(o), n, x)

def One() -> Ma.Op:
  Ma.Op.jump_one{}

def Two() -> Ma.Op:
  Ma.Op.jump_two{}

def To() -> Ma.Op:
  Ma.Op.goto_one{}

def New(+n: U32, +x: Me.St) -> Bool:
  Is.op(Ma.Op.new{}, n, x) && L.Is(G.IsFrame(Ma.YH()), n, x)

# the host refused memory, and there is a checkpoint
def Back(+n: U32, +x: Me.St) -> Bool:
  L.Is(Ma.And(Ma.Eq(G.V(G.Me()), G.K(0)), Ma.And(Ma.Eq(G.V(Ma.PD()), G.K(5)), Ma.Ne(G.M(G.K(G.At.ground())), G.K(0)))), n, x)

def Again(+n: U32, +x: Me.St) -> L.Deed:
  L.Deed.pick(Back(n, x), L.Deed.again{}, L.Deed.asks{})

def Ends(+n: U32, +x: Me.St) -> L.Deed:
  L.Deed.pick(Is.op(Ma.Op.return{}, n, x), L.Deed.returns{}, L.Deed.plain{})

def Hosts(+n: U32, +x: Me.St) -> L.Deed:
  L.Deed.pick(Is.op(Ma.Op.host{}, n, x), Again(n, x), Ends(n, x))

def Flats(+n: U32, +x: Me.St) -> L.Deed:
  L.Deed.pick(Is.op(Ma.Op.flat_get{}, n, x) || Is.op(Ma.Op.flat_set{}, n, x), L.Deed.arrays{}, Hosts(n, x))

def Bulks(+n: U32, +x: Me.St) -> L.Deed:
  L.Deed.pick(Is.op(Ma.Op.go{}, n, x) && L.Is(Ma.Shr(G.V(Ma.Code()), 7), n, x), L.Deed.bulk{}, Flats(n, x))

def News(+n: U32, +x: Me.St) -> L.Deed:
  L.Deed.pick(New(n, x), L.Deed.pushes{}, Bulks(n, x))

def Tos(+n: U32, +x: Me.St) -> L.Deed:
  L.Deed.pick(Is.op(To(), n, x), L.Deed.marked(n, Op(To(), n, x)), News(n, x))

def Twos(+n: U32, +x: Me.St) -> L.Deed:
  L.Deed.pick(Is.op(Two(), n, x), L.Deed.marked(n, Op(Two(), n, x)), Tos(n, x))

def hosts.not(+n: U32, +x: Me.St, +k: Nat, +o: {Nat.is_eq(0n, k) == False{} : Bool}, +p: {Nat.is_eq(1n, k) == False{} : Bool}) -> Not(Hosts(n, x), k):
  not.pick(Is.op(Ma.Op.host{}, n, x), Again(n, x), Ends(n, x), k, not.pick(Back(n, x), L.Deed.again{}, L.Deed.asks{}, k, o, p), not.pick(Is.op(Ma.Op.return{}, n, x), L.Deed.returns{}, L.Deed.plain{}, k, o, o))

def bulks.not(+n: U32, +x: Me.St, +k: Nat, +o: {Nat.is_eq(0n, k) == False{} : Bool}, +p: {Nat.is_eq(1n, k) == False{} : Bool}) -> Not(Bulks(n, x), k):
  not.pick(Is.op(Ma.Op.go{}, n, x) && L.Is(Ma.Shr(G.V(Ma.Code()), 7), n, x), L.Deed.bulk{}, Flats(n, x), k, o, not.pick(Is.op(Ma.Op.flat_get{}, n, x) || Is.op(Ma.Op.flat_set{}, n, x), L.Deed.arrays{}, Hosts(n, x), k, o, hosts.not(n, x, k, o, p)))

# x: with the instruction. The kind k of a jump: the jump that it is, and what it says after that
def Jumps(+k: Nat, +n: U32, +x: Me.St) -> Data:
  Gc.Alt(Gc.And(Yes(Is.op(One(), n, x)), Marked(k, n, Op(One(), n, x))), Gc.Alt(Gc.And(Yes(Is.op(Two(), n, x)), Marked(k, n, Op(Two(), n, x))), Gc.And(Yes(Is.op(To(), n, x)), Marked(k, n, Op(To(), n, x)))))

def one.if(q: Bool, +o: Ma.Op, +n: U32, +x: Me.St, +k: Nat, +z: {Nat.is_eq(0n, k) == False{} : Bool}, +c: L.Deed, +e: {Is.op(o, n, x) == q : Bool}, h: Of(L.Deed.pick(q, L.Deed.marked(n, Op(o, n, x)), c), k)) -> Gc.Alt(Gc.And(Yes(Is.op(o, n, x)), Marked(k, n, Op(o, n, x))), Of(c, k)):
  match q:
    case True{}:
      Inl{(e, marked(n, Op(o, n, x), k, z, h))}
    case False{}:
      Inr{h}

def news.not(+n: U32, +x: Me.St, +k: Nat, +o: {Nat.is_eq(0n, k) == False{} : Bool}, +p: {Nat.is_eq(1n, k) == False{} : Bool}) -> Not(News(n, x), k):
  not.pick(New(n, x), L.Deed.pushes{}, Bulks(n, x), k, o, bulks.not(n, x, k, o, p))

def tos(+n: U32, +x: Me.St, +k: Nat, +o: {Nat.is_eq(0n, k) == False{} : Bool}, +p: {Nat.is_eq(1n, k) == False{} : Bool}, h: Gc.Alt(Gc.And(Yes(Is.op(To(), n, x)), Marked(k, n, Op(To(), n, x))), Of(News(n, x), k))) -> Gc.And(Yes(Is.op(To(), n, x)), Marked(k, n, Op(To(), n, x))):
  match h:
    case Inl{a}:
      a
    case Inr{b}:
      both(Gc.And(Yes(Is.op(To(), n, x)), Marked(k, n, Op(To(), n, x))), News(n, x), k, b, news.not(n, x, k, o, p))

def twos(+n: U32, +x: Me.St, +k: Nat, +o: {Nat.is_eq(0n, k) == False{} : Bool}, +p: {Nat.is_eq(1n, k) == False{} : Bool}, h: Gc.Alt(Gc.And(Yes(Is.op(Two(), n, x)), Marked(k, n, Op(Two(), n, x))), Of(Tos(n, x), k))) ->
  Gc.Alt(Gc.And(Yes(Is.op(Two(), n, x)), Marked(k, n, Op(Two(), n, x))), Gc.And(Yes(Is.op(To(), n, x)), Marked(k, n, Op(To(), n, x)))):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{b}:
      Inr{tos(n, x, k, o, p, one.if(Is.op(To(), n, x), To(), n, x, k, o, News(n, x), {==}, b))}

def ones(+n: U32, +x: Me.St, +k: Nat, +o: {Nat.is_eq(0n, k) == False{} : Bool}, +p: {Nat.is_eq(1n, k) == False{} : Bool}, h: Gc.Alt(Gc.And(Yes(Is.op(One(), n, x)), Marked(k, n, Op(One(), n, x))), Of(Twos(n, x), k))) -> Jumps(k, n, x):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{b}:
      Inr{twos(n, x, k, o, p, one.if(Is.op(Two(), n, x), Two(), n, x, k, o, Tos(n, x), {==}, b))}

# LEMMA: a jump
def jumps(+n: U32, +x: Me.St, +k: Nat, +o: {Nat.is_eq(0n, k) == False{} : Bool}, +p: {Nat.is_eq(1n, k) == False{} : Bool}, h: Of(L.Deed.op(n, x), k)) -> Jumps(k, n, x):
  ones(n, x, k, o, p, one.if(Is.op(One(), n, x), One(), n, x, k, o, Twos(n, x), {==}, h))

# LEMMA: a question
def Asks(+n: U32, +x: Me.St) -> Data:
  Gc.And(Yes(Is.op(Ma.Op.host{}, n, x)), No(Back(n, x)))

def ask6(+n: U32, +x: Me.St, +a: Yes(Is.op(Ma.Op.host{}, n, x)), h: Gc.And(No(Back(n, x)), Of(L.Deed.asks{}, 1n))) -> Asks(n, x):
  (b, _) = h
  (a, b)

def ask5(+n: U32, +x: Me.St, h: Gc.And(Yes(Is.op(Ma.Op.host{}, n, x)), Of(Again(n, x), 1n))) -> Asks(n, x):
  (+a, b) = h
  ask6(n, x, a, second(Back(n, x), L.Deed.again{}, L.Deed.asks{}, 1n, b, {==}))

def ask4(+n: U32, +x: Me.St, h: Gc.And(No(Is.op(Ma.Op.flat_get{}, n, x) || Is.op(Ma.Op.flat_set{}, n, x)), Of(Hosts(n, x), 1n))) -> Asks(n, x):
  (_, b) = h
  ask5(n, x, first(Is.op(Ma.Op.host{}, n, x), Again(n, x), Ends(n, x), 1n, b, not.pick(Is.op(Ma.Op.return{}, n, x), L.Deed.returns{}, L.Deed.plain{}, 1n, {==}, {==})))

def ask3(+n: U32, +x: Me.St, h: Gc.And(No(Is.op(Ma.Op.go{}, n, x) && L.Is(Ma.Shr(G.V(Ma.Code()), 7), n, x)), Of(Flats(n, x), 1n))) -> Asks(n, x):
  (_, b) = h
  ask4(n, x, second(Is.op(Ma.Op.flat_get{}, n, x) || Is.op(Ma.Op.flat_set{}, n, x), L.Deed.arrays{}, Hosts(n, x), 1n, b, {==}))

def ask2(+n: U32, +x: Me.St, h: Gc.And(No(New(n, x)), Of(Bulks(n, x), 1n))) -> Asks(n, x):
  (_, b) = h
  ask3(n, x, second(Is.op(Ma.Op.go{}, n, x) && L.Is(Ma.Shr(G.V(Ma.Code()), 7), n, x), L.Deed.bulk{}, Flats(n, x), 1n, b, {==}))

def ask1(+n: U32, +x: Me.St, h: Gc.And(No(Is.op(To(), n, x)), Of(News(n, x), 1n))) -> Asks(n, x):
  (_, b) = h
  ask2(n, x, second(New(n, x), L.Deed.pushes{}, Bulks(n, x), 1n, b, {==}))

def ask0(+n: U32, +x: Me.St, h: Gc.And(No(Is.op(Two(), n, x)), Of(Tos(n, x), 1n))) -> Asks(n, x):
  (_, b) = h
  ask1(n, x, second(Is.op(To(), n, x), L.Deed.marked(n, Op(To(), n, x)), News(n, x), 1n, b, no.ask(n, Op(To(), n, x))))

def ask(+n: U32, +x: Me.St, h: Gc.And(No(Is.op(One(), n, x)), Of(Twos(n, x), 1n))) -> Asks(n, x):
  (_, b) = h
  ask0(n, x, second(Is.op(Two(), n, x), L.Deed.marked(n, Op(Two(), n, x)), Tos(n, x), 1n, b, no.ask(n, Op(Two(), n, x))))

def asks(+n: U32, +x: Me.St, h: Of(L.Deed.op(n, x), 1n)) -> Asks(n, x):
  ask(n, x, second(Is.op(One(), n, x), L.Deed.marked(n, Op(One(), n, x)), Twos(n, x), 1n, h, no.ask(n, Op(One(), n, x))))

# The turn
# --------

def Fails(+n: U32, +x: Me.St) -> Bool:
  L.Is(G.V(G.Fail()), n, L.From(L.Run(Pa.Pass(), n, x), x))

# with the instruction in its variables
def Fetched(+n: U32, +x: Me.St) -> Me.St:
  L.From(L.Does(L.Fetch.code(), n, x), x)

def ran(+n: U32, +x: Me.St, m: Maybe<&2, Me.St>, +k: Nat, +o: {Nat.is_eq(0n, k) == False{} : Bool}, h: Of(L.Deed.ran(n, m), k)) -> Of(L.Deed.op(n, L.From(m, x)), k):
  match m:
    case None{}:
      both(Of(L.Deed.op(n, x), k), L.Deed.plain{}, k, h, o)
    case Some{+y}:
      h

def ran.in(+n: U32, +x: Me.St, +k: Nat, +o: {Nat.is_eq(0n, k) == False{} : Bool}, h: Gc.And(No(Fails(n, x)), Of(L.Deed.ran(n, L.Does(L.Fetch.code(), n, x)), k))) -> Gc.And(No(Fails(n, x)), Of(L.Deed.op(n, Fetched(n, x)), k)):
  (a, b) = h
  (a, ran(n, x, L.Does(L.Fetch.code(), n, x), k, o, b))

def of.in(+n: U32, +x: Me.St, +d: L.Deed, +k: Nat, +e: {L.Deed.of(n, x) == d : L.Deed}, +m: Of(d, k), +o: {Nat.is_eq(0n, k) == False{} : Bool}) -> Gc.And(No(Fails(n, x)), Of(L.Deed.op(n, Fetched(n, x)), k)):
  ran.in(n, x, k, o, second(Fails(n, x), L.Deed.fails{}, L.Deed.ran(n, L.Does(L.Fetch.code(), n, x)), k, (%Equal.sym(L.Deed, L.Deed.of(n, x), d, e) : Of(_, k); m), o))

def right.jump(+n: U32, +x: Me.St, +k: Nat, +o: {Nat.is_eq(0n, k) == False{} : Bool}, +p: {Nat.is_eq(1n, k) == False{} : Bool}, h: Gc.And(No(Fails(n, x)), Of(L.Deed.op(n, Fetched(n, x)), k))) -> Gc.And(No(Fails(n, x)), Jumps(k, n, Fetched(n, x))):
  (a, b) = h
  (a, jumps(n, Fetched(n, x), k, o, p, b))

def right.asks(+n: U32, +x: Me.St, h: Gc.And(No(Fails(n, x)), Of(L.Deed.op(n, Fetched(n, x)), 1n))) -> Gc.And(No(Fails(n, x)), Asks(n, Fetched(n, x))):
  (a, b) = h
  (a, asks(n, Fetched(n, x), b))

def is.asks(+n: U32, +x: Me.St, +e: {L.Deed.of(n, x) == L.Deed.asks{} : L.Deed}) -> Gc.And(No(Fails(n, x)), Asks(n, Fetched(n, x))):
  right.asks(n, x, of.in(n, x, L.Deed.asks{}, 1n, e, {==}, {==}))

def is.says(+n: U32, +x: Me.St, +e: {L.Deed.of(n, x) == L.Deed.says{} : L.Deed}) -> Gc.And(No(Fails(n, x)), Jumps(5n, n, Fetched(n, x))):
  right.jump(n, x, 5n, {==}, {==}, of.in(n, x, L.Deed.says{}, 5n, e, {==}, {==}))
