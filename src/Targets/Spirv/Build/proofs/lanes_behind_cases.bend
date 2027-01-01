# The kinds gets, collected and learns are no jump that keeps the entries
# =======================================================================
#
# Leads.law, Heads.law and Puts.law of ./lanes_behind_goes.bend do not hold for them. What the kind says of the turn, and the clause of the law that it contradicts:
#   gets       the lane is before the call beside (Join is not 0): LEMMA gets.low, not Low. Taken is 1 behind Before: LEMMA gets.known, no known function there (Lc.Known.fn), which Pu.Vars asks
#   collected  the return takes the word 1920, and gives no value to a frame: LEMMA collected.heads, not Ld.Heads
#   learns     Stage is 12 behind Before

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/known_roads.bend as Kr
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/names.bend as Nm
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/slice.bend as Sc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_behind_lead.bend as Ld
import ./lanes_behind_valued.bend as Va
import ./lanes_block.bend as Bl
import ./lanes_holds.bend as H
import ./lanes_jumps.bend as J
import ./lanes_kinds.bend as Kd
import ./lanes_lane.bend as L
import ./lanes_lane_call.bend as Lc
import ./lanes_learn_turn.bend as Lt
import ./lanes_next_means.bend as Me2
import ./lanes_next_on.bend as No
import ./lanes_now.bend as N
import ./lanes_on_view.bend as V
import ./lanes_state.bend as S
import ./lanes_steps.bend as T
import ./lanes_turn_last.bend as Tl
import ./lanes_value_deed.bend as Vd

def Vs() -> Data:
  List<&2, U32>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def No2(b: Bool) -> Data:
  {b == False{} : Bool}

# The way back from the kind
# --------------------------

def Num(d: L.Deed) -> Nat:
  match d:
    case L.Deed.collected{}:
      1n
    case L.Deed.gets{}:
      2n
    case L.Deed.learns{}:
      3n
    case L.Deed.lates{}:
      4n
    case L.Deed.beside{}:
      5n
    case _:
      0n

def Of(d: L.Deed, +k: Nat) -> Data:
  {Nat.is_eq(Num(d), k) == True{} : Bool}

def Not(d: L.Deed, +k: Nat) -> Data:
  {Nat.is_eq(Num(d), k) == False{} : Bool}

def Other(+k: Nat) -> Data:
  {Nat.is_eq(0n, k) == False{} : Bool}

def both(-G0: Data, +d: L.Deed, +k: Nat, a: Of(d, k), b: Not(d, k)) -> G0:
  K.ft(G0, Equal.trans(Bool, True{}, Nat.is_eq(Num(d), k), False{}, Equal.sym(Bool, Nat.is_eq(Num(d), k), True{}, a), b))

def not.pick(b: Bool, +a: L.Deed, +c: L.Deed, +k: Nat, x: Not(a, k), y: Not(c, k)) -> Not(L.Deed.pick(b, a, c), k):
  match b:
    case True{}:
      x
    case False{}:
      y

def first(b: Bool, +a: L.Deed, +c: L.Deed, +k: Nat, h: Of(L.Deed.pick(b, a, c), k), n: Not(c, k)) -> Gc.And(Yes(b), Of(a, k)):
  match b:
    case True{}:
      ({==}, h)
    case False{}:
      both(Gc.And(Yes(False{}), Of(a, k)), c, k, h, n)

def second(b: Bool, +a: L.Deed, +c: L.Deed, +k: Nat, h: Of(L.Deed.pick(b, a, c), k), n: Not(a, k)) -> Gc.And(No2(b), Of(c, k)):
  match b:
    case True{}:
      both(Gc.And(No2(True{}), Of(c, k)), a, k, h, n)
    case False{}:
      ({==}, h)

def snd(-A: Data, -B: Data, h: Gc.And(A, B)) -> B:
  (_, b) = h
  b

def fst(-A: Data, -B: Data, h: Gc.And(A, B)) -> A:
  (a, _) = h
  a

# x: after the operation of the jump
def Rest(+k: Nat, +n: U32, +y: Me.St) -> Data:
  Gc.And(Yes(L.Is(G.Safe(), n, y)), Of(Kd.Rest2(n, Kd.Keys(n, y), Kd.Before(n, y)), k))

def rest(+n: U32, +x: Me.St, +y: Me.St, +z: Me.St, +k: Nat, +o: Other(k), h: Of(L.Deed.after(n, x, y, z), k)) -> Of(Kd.Rest2(n, x, y), k):
  snd(No2(Kd.Soon(n, z)), Of(Kd.Rest2(n, x, y), k), second(Kd.Soon(n, z), Kd.Shows(n, z), Kd.Rest2(n, x, y), k, snd(No2(Kd.Due(n, z)), Of(Kd.Rest1(n, x, y, z), k), second(Kd.Due(n, z), L.Deed.halts{}, Kd.Rest1(n, x, y, z), k, h, o)), not.pick(L.Is(G.Bare(), n, z), L.Deed.wants{}, L.Deed.shows{}, k, o, o)))

def safe(+n: U32, +y: Me.St, +k: Nat, +o: Other(k), h: Gc.And(Yes(L.Is(G.Safe(), n, y)), Of(L.Deed.after(n, Kd.Keys(n, y), Kd.Before(n, y), Kd.Done(n, y)), k))) -> Rest(k, n, y):
  (a, b) = h
  (a, rest(n, Kd.Keys(n, y), Kd.Before(n, y), Kd.Done(n, y), k, o, b))

def marked(+n: U32, +y: Me.St, +k: Nat, +o: Other(k), h: Of(L.Deed.marked(n, y), k)) -> Rest(k, n, y):
  safe(n, y, k, o, first(L.Is(G.Safe(), n, y), L.Deed.after(n, Kd.Keys(n, y), Kd.Before(n, y), Kd.Done(n, y)), L.Deed.inner{}, k, snd(Yes(L.Is(G.V(G.Goes()), n, y)), Of(L.Deed.jumps(n, y), k), first(L.Is(G.V(G.Goes()), n, y), L.Deed.jumps(n, y), L.Deed.plain{}, k, h, o)), o))

def bulks.not(+n: U32, +x: Me.St, +k: Nat, +o: Other(k)) -> Not(Kd.News(n, x), k):
  not.pick(Kd.New(n, x), L.Deed.pushes{}, Kd.Bulks(n, x), k, o, not.pick(Kd.Is.op(Ma.Op.go{}, n, x) && L.Is(Ma.Shr(G.V(Ma.Code()), 7), n, x), L.Deed.bulk{}, Kd.Flats(n, x), k, o,
    not.pick(Kd.Is.op(Ma.Op.flat_get{}, n, x) || Kd.Is.op(Ma.Op.flat_set{}, n, x), L.Deed.arrays{}, Kd.Hosts(n, x), k, o,
      not.pick(Kd.Is.op(Ma.Op.host{}, n, x), Kd.Again(n, x), Kd.Ends(n, x), k, not.pick(L.Is(Ma.And(Ma.Eq(G.V(G.Me()), G.K(0)), Ma.And(Ma.Eq(G.V(Ma.PD()), G.K(5)), Ma.Ne(G.M(G.K(G.At.ground())), G.K(0)))), n, x), L.Deed.again{}, L.Deed.asks{}, k, o, o),
        not.pick(Kd.Is.op(Ma.Op.return{}, n, x), L.Deed.returns{}, L.Deed.plain{}, k, o, o)))))

# x: with the instruction
def Jumps(+k: Nat, +n: U32, +x: Me.St) -> Data:
  Hp.Ex(Lt.Way, w => Gc.And(Rest(k, n, Kd.Op(Lt.Op(w), n, x)), {Lc.Marked(n, x) == Kd.Op(Lt.Op(w), n, x) : Me.St}))

def pick.same(b: Bool, +a: Me.St) -> {a == Bool.pick(Me.St, b, a, a) : Me.St}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# s: where the lane is when it is another jump
def one(b: Bool, +w: Lt.Way, +n: U32, +x: Me.St, +k: Nat, +o: Other(k), +c: L.Deed, +s: Me.St, h: Of(L.Deed.pick(b, L.Deed.marked(n, Kd.Op(Lt.Op(w), n, x)), c), k), e: {Lc.Marked(n, x) == Bool.pick(Me.St, b, Kd.Op(Lt.Op(w), n, x), s) : Me.St}, next: Of(c, k) -> {Lc.Marked(n, x) == s : Me.St} -> Jumps(k, n, x)) -> Jumps(k, n, x):
  match b:
    case True{}:
      (w, (marked(n, Kd.Op(Lt.Op(w), n, x), k, o, h), e))
    case False{}:
      next(h)(e)

def Two.of(+n: U32, +x: Me.St) -> Me.St:
  Bool.pick(Me.St, Kd.Is.op(Kd.Two(), n, x), Kd.Op(Kd.Two(), n, x), Kd.Op(Kd.To(), n, x))

def op(+n: U32, +x: Me.St, +k: Nat, +o: Other(k), h: Of(L.Deed.op(n, x), k)) -> Jumps(k, n, x):
  one(Kd.Is.op(Kd.One(), n, x), Lt.Way.one{}, n, x, k, o, Kd.Twos(n, x), Two.of(n, x), h, {==}, h1 => e1 =>
    one(Kd.Is.op(Kd.Two(), n, x), Lt.Way.two{}, n, x, k, o, Kd.Tos(n, x), Kd.Op(Kd.To(), n, x), h1, e1, h2 => e2 =>
      one(Kd.Is.op(Kd.To(), n, x), Lt.Way.goto{}, n, x, k, o, Kd.News(n, x), Kd.Op(Kd.To(), n, x), h2, Equal.trans(Me.St, Lc.Marked(n, x), Kd.Op(Kd.To(), n, x), Bool.pick(Me.St, Kd.Is.op(Kd.To(), n, x), Kd.Op(Kd.To(), n, x), Kd.Op(Kd.To(), n, x)), e2, pick.same(Kd.Is.op(Kd.To(), n, x), Kd.Op(Kd.To(), n, x))),
        h3 => e3 => both(Jumps(k, n, x), Kd.News(n, x), k, h3, bulks.not(n, x, k, o)))))

def ran(+n: U32, +x: Me.St, m: Maybe<&2, Me.St>, +k: Nat, +o: Other(k), h: Of(L.Deed.ran(n, m), k)) -> Of(L.Deed.op(n, L.From(m, x)), k):
  match m:
    case None{}:
      both(Of(L.Deed.op(n, x), k), L.Deed.plain{}, k, h, o)
    case Some{+y}:
      h

# LEMMA
def jumps(+n: U32, +x: Me.St, +d: L.Deed, +k: Nat, +o: Other(k), +m: Of(d, k), +e: {L.Deed.of(n, x) == d : L.Deed}) -> Jumps(k, n, Kd.Fetched(n, x)):
  op(n, Kd.Fetched(n, x), k, o, ran(n, x, L.Does(L.Fetch.code(), n, x), k, o, snd(No2(Kd.Fails(n, x)), Of(L.Deed.ran(n, L.Does(L.Fetch.code(), n, x)), k),
    second(Kd.Fails(n, x), L.Deed.fails{}, L.Deed.ran(n, L.Does(L.Fetch.code(), n, x)), k, (%Equal.sym(L.Deed, L.Deed.of(n, x), d, e) : Of(_, k); m), o))))

# The kinds behind Before
# -----------------------

def frame.not(+n: U32, +x: Me.St, +y: Me.St) -> Not(L.Deed.frame(n, x, y), 1n):
  not.pick(Kd.Return(n, x), Kd.Given(n, x), Kd.Called(n, x, y), 1n,
    not.pick(Kd.Joins(n, x), L.Deed.skips{}, L.Deed.pick(Kd.Watched(n, x), L.Deed.pick(Kd.Phase(n, x, 1), L.Deed.joins{}, L.Deed.pick(Kd.Phase(n, x, 3), Kd.Owns(n, x), L.Deed.pops{})), L.Deed.calls{}), 1n, {==},
      not.pick(Kd.Watched(n, x), L.Deed.pick(Kd.Phase(n, x, 1), L.Deed.joins{}, L.Deed.pick(Kd.Phase(n, x, 3), Kd.Owns(n, x), L.Deed.pops{})), L.Deed.calls{}, 1n,
        not.pick(Kd.Phase(n, x, 1), L.Deed.joins{}, L.Deed.pick(Kd.Phase(n, x, 3), Kd.Owns(n, x), L.Deed.pops{}), 1n, {==}, not.pick(Kd.Phase(n, x, 3), Kd.Owns(n, x), L.Deed.pops{}, 1n, not.pick(L.Is(G.Rec(G.M(G.K(G.At.own())), Ma.Add(G.K(6), G.V(G.Bank()))), n, x), L.Deed.adopts{}, L.Deed.says{}, 1n, {==}, {==}), {==})), {==})),
    not.pick(Kd.Joins(n, x), Kd.Beside(n, y), L.Deed.notes{}, 1n, not.pick(L.Is(G.V(G.Stage()), n, y), L.Deed.parks{}, L.Deed.pick(L.Is(L.Doing.exp(4), n, y), L.Deed.leaves{}, L.Deed.pick(L.Is(G.V(G.Taken()), n, y), L.Deed.gets{}, L.Deed.beside{})), 1n, {==},
      not.pick(L.Is(L.Doing.exp(4), n, y), L.Deed.leaves{}, L.Deed.pick(L.Is(G.V(G.Taken()), n, y), L.Deed.gets{}, L.Deed.beside{}), 1n, {==}, not.pick(L.Is(G.V(G.Taken()), n, y), L.Deed.gets{}, L.Deed.beside{}, 1n, {==}, {==}))), {==}))

def jump.of(+n: U32, +x: Me.St, +y: Me.St, +k: Nat, +l0: Not(L.Deed.learns{}, k), +t0: Not(L.Deed.lates{}, k), h: Of(Kd.Rest2(n, x, y), k)) -> Of(L.Deed.jump(n, x, y), k):
  snd(No2(Kd.Late(n, x, y)), Of(L.Deed.jump(n, x, y), k), second(Kd.Late(n, x, y), L.Deed.lates{}, L.Deed.jump(n, x, y), k, snd(No2(Kd.Learns(n, y)), Of(Kd.Rest3(n, x, y), k), second(Kd.Learns(n, y), L.Deed.learns{}, Kd.Rest3(n, x, y), k, h, l0)), t0))

def collected.at(+n: U32, +x: Me.St, +y: Me.St, h: Of(Kd.Rest2(n, x, y), 1n)) -> Yes(Kd.Collected(n, x)):
  +c1 = L.Deed.pick(L.Is(G.IsFrame(G.V(G.KH())), n, x), L.Deed.frame(n, x, y), L.Deed.calls{})
  fst(Yes(Kd.Collected(n, x)), Of(L.Deed.collected{}, 1n), first(Kd.Collected(n, x), L.Deed.collected{}, L.Deed.pick(Kd.Last(n, x), L.Deed.last{}, c1), 1n, jump.of(n, x, y, 1n, {==}, {==}, h),
    not.pick(Kd.Last(n, x), L.Deed.last{}, c1, 1n, {==}, not.pick(L.Is(G.IsFrame(G.V(G.KH())), n, x), L.Deed.frame(n, x, y), L.Deed.calls{}, 1n, frame.not(n, x, y), {==}))))

# the lane was before the call beside, and the jump has its value
def Gets(+n: U32, +x: Me.St, +y: Me.St) -> Data:
  Gc.And(Yes(Kd.Joins(n, x)), Yes(L.Is(G.V(G.Taken()), n, y)))

def gets.last(+n: U32, +x: Me.St, +y: Me.St, h: Gc.And(Yes(Kd.Joins(n, x)), Of(Kd.Beside(n, y), 2n))) -> Gets(n, x, y):
  (a, b) = h
  +t = L.Deed.pick(L.Is(G.V(G.Taken()), n, y), L.Deed.gets{}, L.Deed.beside{})
  (a, fst(Yes(L.Is(G.V(G.Taken()), n, y)), Of(L.Deed.gets{}, 2n), first(L.Is(G.V(G.Taken()), n, y), L.Deed.gets{}, L.Deed.beside{}, 2n,
    snd(No2(L.Is(L.Doing.exp(4), n, y)), Of(t, 2n), second(L.Is(L.Doing.exp(4), n, y), L.Deed.leaves{}, t, 2n, snd(No2(L.Is(G.V(G.Stage()), n, y)), Of(L.Deed.pick(L.Is(L.Doing.exp(4), n, y), L.Deed.leaves{}, t), 2n), second(L.Is(G.V(G.Stage()), n, y), L.Deed.parks{}, L.Deed.pick(L.Is(L.Doing.exp(4), n, y), L.Deed.leaves{}, t), 2n, b, {==})), {==})), {==})))

def given.not(+n: U32, +x: Me.St) -> Not(Kd.Given(n, x), 2n):
  not.pick(Kd.Joins(n, x), L.Deed.skips{}, L.Deed.pick(Kd.Watched(n, x), L.Deed.pick(Kd.Phase(n, x, 1), L.Deed.joins{}, L.Deed.pick(Kd.Phase(n, x, 3), Kd.Owns(n, x), L.Deed.pops{})), L.Deed.calls{}), 2n, {==},
    not.pick(Kd.Watched(n, x), L.Deed.pick(Kd.Phase(n, x, 1), L.Deed.joins{}, L.Deed.pick(Kd.Phase(n, x, 3), Kd.Owns(n, x), L.Deed.pops{})), L.Deed.calls{}, 2n,
      not.pick(Kd.Phase(n, x, 1), L.Deed.joins{}, L.Deed.pick(Kd.Phase(n, x, 3), Kd.Owns(n, x), L.Deed.pops{}), 2n, {==}, not.pick(Kd.Phase(n, x, 3), Kd.Owns(n, x), L.Deed.pops{}, 2n, not.pick(L.Is(G.Rec(G.M(G.K(G.At.own())), Ma.Add(G.K(6), G.V(G.Bank()))), n, x), L.Deed.adopts{}, L.Deed.says{}, 2n, {==}, {==}), {==})), {==}))

def gets.at(+n: U32, +x: Me.St, +y: Me.St, h: Of(Kd.Rest2(n, x, y), 2n)) -> Gets(n, x, y):
  +c1 = L.Deed.pick(L.Is(G.IsFrame(G.V(G.KH())), n, x), L.Deed.frame(n, x, y), L.Deed.calls{})
  gets.last(n, x, y, first(Kd.Joins(n, x), Kd.Beside(n, y), L.Deed.notes{}, 2n, snd(No2(Kd.Return(n, x)), Of(Kd.Called(n, x, y), 2n), second(Kd.Return(n, x), Kd.Given(n, x), Kd.Called(n, x, y), 2n,
    snd(Yes(L.Is(G.IsFrame(G.V(G.KH())), n, x)), Of(L.Deed.frame(n, x, y), 2n), first(L.Is(G.IsFrame(G.V(G.KH())), n, x), L.Deed.frame(n, x, y), L.Deed.calls{}, 2n,
      snd(No2(Kd.Last(n, x)), Of(c1, 2n), second(Kd.Last(n, x), L.Deed.last{}, c1, 2n, snd(No2(Kd.Collected(n, x)), Of(L.Deed.pick(Kd.Last(n, x), L.Deed.last{}, c1), 2n), second(Kd.Collected(n, x), L.Deed.collected{}, L.Deed.pick(Kd.Last(n, x), L.Deed.last{}, c1), 2n, jump.of(n, x, y, 2n, {==}, {==}, h), {==})), {==})), {==})), given.not(n, x))), {==}))

# What a collection leaves
# ------------------------

def never.code(w: Lt.Way) -> {Nm.Never(G.Group.op(Lt.Op(w)), Ma.Code()) == True{} : Bool}:
  match w:
    case Lt.Way.one{}:
      {==}
    case Lt.Way.two{}:
      {==}
    case Lt.Way.goto{}:
      {==}

def never.high(w: Lt.Way) -> {Nm.Never(G.Group.op(Lt.Op(w)), Ma.XHi()) == True{} : Bool}:
  match w:
    case Lt.Way.one{}:
      {==}
    case Lt.Way.two{}:
      {==}
    case Lt.Way.goto{}:
      {==}

def never.join(w: Lt.Way) -> {Nm.Never(G.Group.op(Lt.Op(w)), G.Join()) == True{} : Bool}:
  match w:
    case Lt.Way.one{}:
      {==}
    case Lt.Way.two{}:
      {==}
    case Lt.Way.goto{}:
      {==}

# the keys and the operation leave the variable i
def stays(+w: Lt.Way, +n: U32, +x: Me.St, +i: U32, +a: {Nm.Never(L.Keys.code(), i) == True{} : Bool}, +b: {Nm.Never(G.Group.op(Lt.Op(w)), i) == True{} : Bool}) -> {Vd.D(Kd.Keys(n, Kd.Op(Lt.Op(w), n, x)), i) == Vd.D(x, i) : U32}:
  Equal.trans(U32, Vd.D(Kd.Keys(n, Kd.Op(Lt.Op(w), n, x)), i), Vd.D(Kd.Op(Lt.Op(w), n, x), i), Vd.D(x, i), Vd.stay(L.Keys.code(), n, Kd.Op(Lt.Op(w), n, x), i, a), Vd.stay(G.Group.op(Lt.Op(w)), n, x, i, b))

def and.bits(b: Bool, c: Bool) -> {Me.Bin.eval(Sh.Bin.and{}, Me.Bit(b), Me.Bit(c)) == Some{Me.Bit(b && c)} : Maybe<&2, U32>}:
  match b c:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def held(+x: Me.St, +i: U32, +l: Tl.Long(x), +ok: Le.Yes(Le.Ok(i))) -> S.Vars.has(C.St.vs(x), i, Vd.D(x, i)):
  Tl.has(x, i, l, ok)

def collects.of(+c: U32, +h: U32, q: Gc.And(Yes(U32.is_eq(c, 66)), Yes(U32.is_eq(h, 1920)))) -> Gc.And({c == 66 : U32}, {h == 1920 : U32}):
  (a, b) = q
  (Q.eq.of(c, 66, a), Q.eq.of(h, 1920, b))

# x: with the keys
def collects(+n: U32, +x: Me.St, +l: Tl.Long(x), h: Yes(Kd.Collected(n, x))) -> Gc.And({Vd.D(x, Ma.Code()) == 66 : U32}, {Vd.D(x, Ma.XHi()) == 1920 : U32}):
  +b = U32.is_eq(Vd.D(x, Ma.Code()), 66)
  +c = U32.is_eq(Vd.D(x, Ma.XHi()), 1920)
  collects.of(Vd.D(x, Ma.Code()), Vd.D(x, Ma.XHi()), Vd.both(b, c, Tl.is.true(Tl.Collects(), n, x, b && c, l, Sc.eval.op(Sh.Bin.and{}, G.Op.is(Ma.Op.goto_one{}), Ma.Eq(Ma.XH(), G.K(1920)), n, C.St.vs(x), C.St.bs(x), Me.Bit(b), Me.Bit(c), Me.Bit(b && c),
    Tl.eq.val(G.V(Ma.Code()), 66, n, x, Vd.D(x, Ma.Code()), held(x, Ma.Code(), l, {==})), Tl.eq.val(Ma.XH(), 1920, n, x, Vd.D(x, Ma.XHi()), held(x, Ma.XHi(), l, {==})), and.bits(b, c)), h)))

def return.back(+w: Lt.Way, +n: U32, +x: Me.St, h: Gc.And({Vd.D(Kd.Keys(n, Kd.Op(Lt.Op(w), n, x)), Ma.Code()) == 66 : U32}, {Vd.D(Kd.Keys(n, Kd.Op(Lt.Op(w), n, x)), Ma.XHi()) == 1920 : U32})) -> Gc.And({Vd.D(x, Ma.Code()) == 66 : U32}, {Vd.D(x, Ma.XHi()) == 1920 : U32}):
  (a, b) = h
  ((%stays(w, n, x, Ma.Code(), {==}, never.code(w)) : {_ == 66 : U32}; a), (%stays(w, n, x, Ma.XHi(), {==}, never.high(w)) : {_ == 1920 : U32}; b))

def return.of(+n: U32, +x: Me.St, +l: Tl.Long(x), h: Jumps(1n, n, x)) -> Gc.And({Vd.D(x, Ma.Code()) == 66 : U32}, {Vd.D(x, Ma.XHi()) == 1920 : U32}):
  (+w, ((_, r), _)) = h
  +y = Kd.Op(Lt.Op(w), n, x)
  return.back(w, n, x, collects(n, Kd.Keys(n, y), Vd.len.keys(n, y, Vd.len.op(Lt.Op(w), n, x, l)), collected.at(n, Kd.Keys(n, y), Kd.Before(n, y), r)))

# FACT. x: where the turn begins
def found(+n: U32, +x: Me.St, +l: Tl.Long(x), +e: {L.Deed.of(n, x) == L.Deed.collected{} : L.Deed}) -> Gc.And({Vd.D(Kd.Fetched(n, x), Ma.Code()) == 66 : U32}, {Vd.D(Kd.Fetched(n, x), Ma.XHi()) == 1920 : U32}):
  return.of(n, Kd.Fetched(n, x), Tl.len(L.Fetch.code(), n, x, l), jumps(n, x, L.Deed.collected{}, 1n, {==}, {==}, e))

# the jump is not sure
def unsure(+xs: Vs(), +v: Mm.Buffers, +hc: S.Vars.has(xs, Ma.Code(), 66), +hx: S.Vars.has(xs, Ma.XHi(), 1920)) -> R.Is(N.Sure(), xs, v, 0):
  +one = Ma.Eq(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.K(63))
  +two = Ma.Eq(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.K(64))
  R.bin(Sh.Bin.or{}, Ma.And(G.Op.is(Ma.Op.goto_one{}), Ma.Ne(Ma.XH(), Ma.K(1920))), Ma.And(Ma.Shr(Ma.V(Ma.Code()), 7), Ma.Join(one, two)), xs, v, 0, 0, 0,
    R.bin(Sh.Bin.and{}, G.Op.is(Ma.Op.goto_one{}), Ma.Ne(Ma.XH(), Ma.K(1920)), xs, v, 1, 0, 0, R.bin(Sh.Bin.eq{}, Ma.V(Ma.Code()), Ma.K(66), xs, v, 66, 66, 1, hc, {==}, {==}), R.bin(Sh.Bin.ne{}, Ma.XH(), Ma.K(1920), xs, v, 1920, 1920, 0, hx, {==}, {==}), {==}),
    R.bin(Sh.Bin.and{}, Ma.Shr(Ma.V(Ma.Code()), 7), Ma.Join(one, two), xs, v, 0, 0, 0, R.bin(Sh.Bin.shr{}, Ma.V(Ma.Code()), Ma.K(7), xs, v, 66, 7, 0, hc, {==}, {==}),
      R.bin(Sh.Bin.or{}, one, two, xs, v, 0, 0, 0, R.bin(Sh.Bin.eq{}, Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.K(63), xs, v, 66, 63, 0, R.bin(Sh.Bin.and{}, Ma.V(Ma.Code()), Ma.K(127), xs, v, 66, 127, 66, hc, {==}, {==}), {==}, {==}),
        R.bin(Sh.Bin.eq{}, Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.K(64), xs, v, 66, 64, 0, R.bin(Sh.Bin.and{}, Ma.V(Ma.Code()), Ma.K(127), xs, v, 66, 127, 66, hc, {==}, {==}), {==}, {==}), {==}), {==}), {==})

def unsure.not(+xs: Vs(), +v: Mm.Buffers, +x1: U32, +z: R.Is(N.Sure(), xs, v, 0), +s: R.Is(N.Sure(), xs, v, x1), +ne: {U32.is_ne(x1, 0) == True{} : Bool}) -> Empty:
  K.ff(Empty, (%Equal.sym(U32, 0, x1, K.some.inj(U32, 0, x1, Equal.trans(Maybe<&2, U32>, Some{0}, Me.Exp.eval(N.Sure(), 0, xs, v), Some{x1}, Equal.sym(Maybe<&2, U32>, Me.Exp.eval(N.Sure(), 0, xs, v), Some{0}, z), s))) : {U32.is_ne(_, 0) == True{} : Bool}; ne))

def heads.of(+n: U32, +more: Vs(), +v: Mm.Buffers, +xs: Vs(), +b1: Mm.Buffers, +x1: U32, +fx: Gt.Full(xs), +l: Tl.Long(Me.St{Gt.Lane.vars(xs, more), b1}), +sure: R.Is(N.Sure(), xs, v, x1), +ne: {U32.is_ne(x1, 0) == True{} : Bool},
  h: Gc.And({Vd.D(Me.St{Gt.Lane.vars(xs, more), b1}, Ma.Code()) == 66 : U32}, {Vd.D(Me.St{Gt.Lane.vars(xs, more), b1}, Ma.XHi()) == 1920 : U32})) -> Empty:
  (+a, +b) = h
  +us = Gt.Lane.vars(xs, more)
  unsure.not(xs, v, x1, unsure(xs, v, Va.front(xs, more, Ma.Code(), 66, fx, {==}, (%a : S.Vars.has(us, Ma.Code(), _); held(Me.St{us, b1}, Ma.Code(), l, {==}))), Va.front(xs, more, Ma.XHi(), 1920, fx, {==}, (%b : S.Vars.has(us, Ma.XHi(), _); held(Me.St{us, b1}, Ma.XHi(), l, {==})))), sure, ne)

def heads.at(+n: U32, +vm: Vs(), +more: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +xs: Vs(), +x1: U32, +full: Gt.Full(vm), +l: Tl.Long(Me.St{Gt.Lane.vars(vm, more), bs}), +hd: Gt.Runs(Ks.Turn.head(), 0, 0, vm, v, xs, v), +sure: R.Is(N.Sure(), xs, v, x1), +ne: {U32.is_ne(x1, 0) == True{} : Bool},
  e: V.Ended(L.Fetch.code(), n, Gt.Lane.vars(vm, more), bs, Gt.Lane.vars(xs, more), v, start, size), h: Gc.And({Vd.D(Kd.Fetched(n, Me.St{Gt.Lane.vars(vm, more), bs}), Ma.Code()) == 66 : U32}, {Vd.D(Kd.Fetched(n, Me.St{Gt.Lane.vars(vm, more), bs}), Ma.XHi()) == 1920 : U32})) -> Empty:
  (+b1, (+e, _)) = e
  +x = {Me.St{Gt.Lane.vars(vm, more), bs} : Me.St}
  +y = {Me.St{Gt.Lane.vars(xs, more), b1} : Me.St}
  +q = {V.from(L.Fetch.code(), n, x, y, x, e) : {L.From(L.Does(L.Fetch.code(), n, x), x) == y : Me.St}}
  heads.of(n, more, v, xs, b1, x1, Gt.wide.full(Ks.Turn.head(), 0, 0, vm, v, xs, v, {==}, full, hd), (%q : Tl.Long(_); Tl.len(L.Fetch.code(), n, x, l)), sure, ne, (%q : Gc.And({Vd.D(_, Ma.Code()) == 66 : U32}, {Vd.D(_, Ma.XHi()) == 1920 : U32}); h))

# LEMMA. With the kind collected no head says a sure jump: Heads.law and the second part of Leads.law do not hold
def collected.heads(+n: U32, +vm: Vs(), +more: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +xs: Vs(), +x1: U32, +full: Gt.Full(vm), +l: Tl.Long(Me.St{Gt.Lane.vars(vm, more), bs}), +se: V.Sees(Gt.Lane.vars(vm, more), v, bs, start, size), +e: {L.Deed.of(n, Me.St{Gt.Lane.vars(vm, more), bs}) == L.Deed.collected{} : L.Deed}, h: Ld.Heads(v, vm, xs, x1)) -> Empty:
  (+hd, (+sure, (+ne, _))) = h
  heads.at(n, vm, more, v, bs, start, size, xs, x1, full, l, hd, sure, ne, V.does(L.Fetch.code(), n, Gt.Lane.vars(vm, more), v, bs, Gt.Lane.vars(xs, more), v, start, size, {==}, se, Gt.wide.run(Ks.Turn.head(), 0, 0, vm, more, v, xs, v, {==}, full, hd)), found(n, Me.St{Gt.Lane.vars(vm, more), bs}, l, e))

# No function that is known
# -------------------------

def stays.taken() -> {Nm.Never(L.Op.code(), G.Taken()) == True{} : Bool}:
  {==}

def and.no(b: Bool, c: Bool, +h: No2(c)) -> No2(b && c):
  match b:
    case True{}:
      h
    case False{}:
      {==}

def not.zero(b: Bool, +t: U32, +f: U32, +e: {U32.is_eq(U32.or(t, f), 0) == b : Bool}, +ne: {U32.is_ne(t, 0) == True{} : Bool}) -> No2(b):
  match b:
    case True{}:
      K.ff(No2(True{}), (%K.p2.fst({t == 0 : U32}, {f == 0 : U32}, Kr.or.zero(t, f, Q.eq.of(U32.or(t, f), 0, e))) : {U32.is_ne(_, 0) == True{} : Bool}; ne))
    case False{}:
      {==}

# Taken is not 0
def unknown(+n: U32, +z: Me.St, +l: Tl.Long(z), +ne: {U32.is_ne(Vd.D(z, G.Taken()), 0) == True{} : Bool}) -> No2(Lc.Known.fn(n, z)):
  +t = Vd.D(z, G.Taken())
  +f = Vd.D(z, G.Fail())
  +g = Vd.D(z, G.Goes())
  +b = Bool.not(U32.is_eq(g, 0))
  +c = U32.is_eq(U32.or(t, f), 0)
  +e = Ma.And(Ma.Ne(G.V(G.Goes()), G.K(0)), Ma.Eq(G.Changed(), G.K(0)))
  Equal.trans(Bool, L.Is(e, n, z), b && c, False{}, Vd.bit(e, n, z, b && c, l, Sc.eval.op(Sh.Bin.and{}, Ma.Ne(G.V(G.Goes()), G.K(0)), Ma.Eq(G.Changed(), G.K(0)), n, C.St.vs(z), C.St.bs(z), Me.Bit(b), Me.Bit(c), Me.Bit(b && c),
    Sc.eval.op(Sh.Bin.ne{}, G.V(G.Goes()), G.K(0), n, C.St.vs(z), C.St.bs(z), g, 0, Me.Bit(b), held(z, G.Goes(), l, {==}), {==}, {==}),
    Tl.eq.val(G.Changed(), 0, n, z, U32.or(t, f), Sc.eval.op(Sh.Bin.or{}, G.V(G.Taken()), G.V(G.Fail()), n, C.St.vs(z), C.St.bs(z), t, f, U32.or(t, f), held(z, G.Taken(), l, {==}), held(z, G.Fail(), l, {==}), {==})), and.bits(b, c))), and.no(b, c, not.zero(c, t, f, {==}, ne)))

# y: behind Before
def done.unknown(+n: U32, +y: Me.St, +l: Tl.Long(y), +h: Yes(L.Is(G.V(G.Taken()), n, y))) -> No2(Lc.Known.fn(n, Lc.Op.done(n, y))):
  unknown(n, Lc.Op.done(n, y), Tl.len(L.Op.code(), n, y, l), (%Equal.sym(U32, Vd.D(Lc.Op.done(n, y), G.Taken()), Vd.D(y, G.Taken()), Vd.stay(L.Op.code(), n, y, G.Taken(), {==})) : {U32.is_ne(_, 0) == True{} : Bool};
    (%Tl.ask.is(G.V(G.Taken()), n, y, Vd.D(y, G.Taken()), l, held(y, G.Taken(), l, {==})) : {U32.is_ne(_, 0) == True{} : Bool}; h)))

def known.of(+n: U32, +x: Me.St, +l: Tl.Long(Kd.Fetched(n, x)), h: Jumps(2n, n, Kd.Fetched(n, x))) -> No2(Lc.Known.fn(n, Lc.Behind(n, x))):
  (+w, ((_, +r), +e)) = h
  +y = Kd.Op(Lt.Op(w), n, Kd.Fetched(n, x))
  %Equal.sym(Me.St, Lc.Marked(n, Kd.Fetched(n, x)), y, e) : No2(Lc.Known.fn(n, Lc.Op.done(n, Lc.Keyed(n, _))))
  done.unknown(n, Kd.Before(n, y), Tl.len(L.Before.code(), n, y, Vd.len.op(Lt.Op(w), n, Kd.Fetched(n, x), l)), snd(Yes(Kd.Joins(n, Kd.Keys(n, y))), Yes(L.Is(G.V(G.Taken()), n, Kd.Before(n, y))), gets.at(n, Kd.Keys(n, y), Kd.Before(n, y), r)))

# LEMMA. With the kind gets the pass comes to no function that is known behind the operation: Pu.Vars, and so Puts.law, does not hold
def gets.known(+n: U32, +x: Me.St, +l: Tl.Long(x), +e: {L.Deed.of(n, x) == L.Deed.gets{} : L.Deed}) -> No2(Lc.Known.fn(n, Lc.Behind(n, x))):
  known.of(n, x, Tl.len(L.Fetch.code(), n, x, l), jumps(n, x, L.Deed.gets{}, 2n, {==}, {==}, e))
