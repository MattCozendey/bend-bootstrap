# What the kinds leaves and parks say
# ===================================
#
# The way back from Deed.of of ./lanes_lane.bend, as ./lanes_kind_calls.bend has it for the kind calls. LEMMAS is.leaves, is.parks: the turn is one of the three jumps, the mark is set at the depth 1, nothing more comes in this turn, and the jump
# goes on under a frame, which is no return, while the lane is on the way to the call beside of its last entry (Join). Behind Before, the lane puts its place away (Stage), or its word 17 is 4.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ./lanes_lane.bend as L
import ./lanes_kinds.bend as Kd

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def No(b: Bool) -> Data:
  {b == False{} : Bool}

# k: parks, or else leaves
def Called(+k: Bool, d: L.Deed) -> Bool:
  match d:
    case L.Deed.parks{}:
      k
    case L.Deed.leaves{}:
      Bool.not(k)
    case _:
      False{}

def Of(+k: Bool, d: L.Deed) -> Data:
  Yes(Called(k, d))

def Not(+k: Bool, d: L.Deed) -> Data:
  No(Called(k, d))

def both(+k: Bool, -G: Data, +d: L.Deed, a: Of(k, d), b: Not(k, d)) -> G:
  K.ft(G, Equal.trans(Bool, True{}, Called(k, d), False{}, Equal.sym(Bool, Called(k, d), True{}, a), b))

def not.pick(+k: Bool, b: Bool, +a: L.Deed, +c: L.Deed, x: Not(k, a), y: Not(k, c)) -> Not(k, L.Deed.pick(b, a, c)):
  match b:
    case True{}:
      x
    case False{}:
      y

def first(+k: Bool, b: Bool, +a: L.Deed, +c: L.Deed, h: Of(k, L.Deed.pick(b, a, c)), n: Not(k, c)) -> Gc.And(Yes(b), Of(k, a)):
  match b:
    case True{}:
      ({==}, h)
    case False{}:
      both(k, Gc.And(Yes(False{}), Of(k, a)), c, h, n)

def second(+k: Bool, b: Bool, +a: L.Deed, +c: L.Deed, h: Of(k, L.Deed.pick(b, a, c)), n: Not(k, a)) -> Gc.And(No(b), Of(k, c)):
  match b:
    case True{}:
      both(k, Gc.And(No(True{}), Of(k, c)), a, h, n)
    case False{}:
      ({==}, h)

# The jump
# --------

def Framed(+n: U32, +x: Me.St) -> Bool:
  L.Is(G.IsFrame(G.V(G.KH())), n, x)

def Stage(+n: U32, +y: Me.St) -> Bool:
  L.Is(G.V(G.Stage()), n, y)

def Four(+n: U32, +y: Me.St) -> Bool:
  L.Is(L.Doing.exp(4), n, y)

# y: behind Before
def Away(k: Bool, +n: U32, +y: Me.St) -> Data:
  match k:
    case True{}:
      Yes(Stage(n, y))
    case False{}:
      Gc.And(No(Stage(n, y)), Yes(Four(n, y)))

# x: with the keys
def Jump(+k: Bool, +n: U32, +x: Me.St, +y: Me.St) -> Data:
  Gc.And(No(Kd.Collected(n, x)), Gc.And(No(Kd.Last(n, x)), Gc.And(Yes(Framed(n, x)), Gc.And(No(Kd.Return(n, x)), Gc.And(Yes(Kd.Joins(n, x)), Away(k, n, y))))))

def given.not(+k: Bool, +n: U32, +x: Me.St) -> Not(k, Kd.Given(n, x)):
  +c = L.Deed.pick(Kd.Phase(n, x, 3), Kd.Owns(n, x), L.Deed.pops{})
  +b = L.Deed.pick(Kd.Phase(n, x, 1), L.Deed.joins{}, c)
  not.pick(k, Kd.Joins(n, x), L.Deed.skips{}, L.Deed.pick(Kd.Watched(n, x), b, L.Deed.calls{}), {==}, not.pick(k, Kd.Watched(n, x), b, L.Deed.calls{},
    not.pick(k, Kd.Phase(n, x, 1), L.Deed.joins{}, c, {==}, not.pick(k, Kd.Phase(n, x, 3), Kd.Owns(n, x), L.Deed.pops{},
      not.pick(k, L.Is(G.Rec(G.M(G.K(G.At.own())), Ma.Add(G.K(6), G.V(G.Bank()))), n, x), L.Deed.adopts{}, L.Deed.says{}, {==}, {==}), {==})), {==}))

def Gets(+n: U32, +y: Me.St) -> L.Deed:
  L.Deed.pick(L.Is(G.V(G.Taken()), n, y), L.Deed.gets{}, L.Deed.beside{})

def gets.not(+k: Bool, +n: U32, +y: Me.St) -> Not(k, Gets(n, y)):
  not.pick(k, L.Is(G.V(G.Taken()), n, y), L.Deed.gets{}, L.Deed.beside{}, {==}, {==})

def four(+n: U32, +y: Me.St, h: Gc.And(No(Stage(n, y)), Of(False{}, L.Deed.pick(Four(n, y), L.Deed.leaves{}, Gets(n, y))))) -> Away(False{}, n, y):
  (a, b) = h
  (a, K.p2.fst(Yes(Four(n, y)), Of(False{}, L.Deed.leaves{}), first(False{}, Four(n, y), L.Deed.leaves{}, Gets(n, y), b, gets.not(False{}, n, y))))

def away(k: Bool, +n: U32, +y: Me.St, h: Of(k, Kd.Beside(n, y))) -> Away(k, n, y):
  match k:
    case True{}:
      K.p2.fst(Yes(Stage(n, y)), Of(True{}, L.Deed.parks{}), first(True{}, Stage(n, y), L.Deed.parks{}, L.Deed.pick(Four(n, y), L.Deed.leaves{}, Gets(n, y)), h, not.pick(True{}, Four(n, y), L.Deed.leaves{}, Gets(n, y), {==}, gets.not(True{}, n, y))))
    case False{}:
      four(n, y, second(False{}, Stage(n, y), L.Deed.parks{}, L.Deed.pick(Four(n, y), L.Deed.leaves{}, Gets(n, y)), h, {==}))

def joined(+k: Bool, +n: U32, +x: Me.St, +y: Me.St, h: Gc.And(Yes(Kd.Joins(n, x)), Of(k, Kd.Beside(n, y)))) -> Gc.And(Yes(Kd.Joins(n, x)), Away(k, n, y)):
  (a, b) = h
  (a, away(k, n, y, b))

def called(+k: Bool, +n: U32, +x: Me.St, +y: Me.St, h: Gc.And(No(Kd.Return(n, x)), Of(k, Kd.Called(n, x, y)))) -> Gc.And(No(Kd.Return(n, x)), Gc.And(Yes(Kd.Joins(n, x)), Away(k, n, y))):
  (a, b) = h
  (a, joined(k, n, x, y, first(k, Kd.Joins(n, x), Kd.Beside(n, y), L.Deed.notes{}, b, {==})))

def jump3(+k: Bool, +n: U32, +x: Me.St, +y: Me.St, h: Gc.And(Yes(Framed(n, x)), Of(k, L.Deed.frame(n, x, y)))) -> Gc.And(Yes(Framed(n, x)), Gc.And(No(Kd.Return(n, x)), Gc.And(Yes(Kd.Joins(n, x)), Away(k, n, y)))):
  (a, b) = h
  (a, called(k, n, x, y, second(k, Kd.Return(n, x), Kd.Given(n, x), Kd.Called(n, x, y), b, given.not(k, n, x))))

def jump2(+k: Bool, +n: U32, +x: Me.St, +y: Me.St, h: Gc.And(No(Kd.Last(n, x)), Of(k, L.Deed.pick(Framed(n, x), L.Deed.frame(n, x, y), L.Deed.calls{})))) -> Gc.And(No(Kd.Last(n, x)), Gc.And(Yes(Framed(n, x)), Gc.And(No(Kd.Return(n, x)), Gc.And(Yes(Kd.Joins(n, x)), Away(k, n, y))))):
  (a, b) = h
  (a, jump3(k, n, x, y, first(k, Framed(n, x), L.Deed.frame(n, x, y), L.Deed.calls{}, b, {==})))

def jump1(+k: Bool, +n: U32, +x: Me.St, +y: Me.St, h: Gc.And(No(Kd.Collected(n, x)), Of(k, L.Deed.pick(Kd.Last(n, x), L.Deed.last{}, L.Deed.pick(Framed(n, x), L.Deed.frame(n, x, y), L.Deed.calls{}))))) -> Jump(k, n, x, y):
  (a, b) = h
  (a, jump2(k, n, x, y, second(k, Kd.Last(n, x), L.Deed.last{}, L.Deed.pick(Framed(n, x), L.Deed.frame(n, x, y), L.Deed.calls{}), b, {==})))

def jump(+k: Bool, +n: U32, +x: Me.St, +y: Me.St, h: Of(k, L.Deed.jump(n, x, y))) -> Jump(k, n, x, y):
  jump1(k, n, x, y, second(k, Kd.Collected(n, x), L.Deed.collected{}, L.Deed.pick(Kd.Last(n, x), L.Deed.last{}, L.Deed.pick(Framed(n, x), L.Deed.frame(n, x, y), L.Deed.calls{})), h, {==}))

# Nothing else comes in this turn
# -------------------------------

def after3(+k: Bool, +n: U32, +x: Me.St, +y: Me.St, h: Gc.And(No(Kd.Late(n, x, y)), Of(k, L.Deed.jump(n, x, y)))) -> Gc.And(No(Kd.Late(n, x, y)), Jump(k, n, x, y)):
  (a, b) = h
  (a, jump(k, n, x, y, b))

def after2(+k: Bool, +n: U32, +x: Me.St, +y: Me.St, h: Gc.And(No(Kd.Learns(n, y)), Of(k, Kd.Rest3(n, x, y)))) -> Gc.And(No(Kd.Learns(n, y)), Gc.And(No(Kd.Late(n, x, y)), Jump(k, n, x, y))):
  (a, b) = h
  (a, after3(k, n, x, y, second(k, Kd.Late(n, x, y), L.Deed.lates{}, L.Deed.jump(n, x, y), b, {==})))

def after1(+k: Bool, +n: U32, +x: Me.St, +y: Me.St, +z: Me.St, h: Gc.And(No(Kd.Soon(n, z)), Of(k, Kd.Rest2(n, x, y)))) -> Gc.And(No(Kd.Soon(n, z)), Gc.And(No(Kd.Learns(n, y)), Gc.And(No(Kd.Late(n, x, y)), Jump(k, n, x, y)))):
  (a, b) = h
  (a, after2(k, n, x, y, second(k, Kd.Learns(n, y), L.Deed.learns{}, Kd.Rest3(n, x, y), b, {==})))

def after0(+k: Bool, +n: U32, +x: Me.St, +y: Me.St, +z: Me.St, h: Gc.And(No(Kd.Due(n, z)), Of(k, Kd.Rest1(n, x, y, z)))) -> Gc.And(No(Kd.Due(n, z)), Gc.And(No(Kd.Soon(n, z)), Gc.And(No(Kd.Learns(n, y)), Gc.And(No(Kd.Late(n, x, y)), Jump(k, n, x, y))))):
  (a, b) = h
  (a, after1(k, n, x, y, z, second(k, Kd.Soon(n, z), Kd.Shows(n, z), Kd.Rest2(n, x, y), b, not.pick(k, L.Is(G.Bare(), n, z), L.Deed.wants{}, L.Deed.shows{}, {==}, {==}))))

def quiet.of(+k: Bool, +n: U32, +x: Me.St, +y: Me.St, +z: Me.St, h: Gc.And(No(Kd.Due(n, z)), Gc.And(No(Kd.Soon(n, z)), Gc.And(No(Kd.Learns(n, y)), Gc.And(No(Kd.Late(n, x, y)), Jump(k, n, x, y)))))) -> Gc.And(Kd.Quiet(n, x, y, z), Jump(k, n, x, y)):
  (a, (b, (c, (d, e)))) = h
  ((a, (b, (c, d))), e)

def after(+k: Bool, +n: U32, +x: Me.St, +y: Me.St, +z: Me.St, h: Of(k, L.Deed.after(n, x, y, z))) -> Gc.And(Kd.Quiet(n, x, y, z), Jump(k, n, x, y)):
  quiet.of(k, n, x, y, z, after0(k, n, x, y, z, second(k, Kd.Due(n, z), L.Deed.halts{}, Kd.Rest1(n, x, y, z), h, {==})))

# The instruction
# ---------------

# x: after the operation as the lane has it
def Marked(+k: Bool, +n: U32, +x: Me.St) -> Data:
  Gc.And(Yes(L.Is(G.V(G.Goes()), n, x)), Gc.And(Yes(L.Is(G.Safe(), n, x)), Gc.And(Kd.Quiet(n, Kd.Keys(n, x), Kd.Before(n, x), Kd.Done(n, x)), Jump(k, n, Kd.Keys(n, x), Kd.Before(n, x)))))

def marked2(+k: Bool, +n: U32, +x: Me.St, h: Gc.And(Yes(L.Is(G.Safe(), n, x)), Of(k, L.Deed.after(n, Kd.Keys(n, x), Kd.Before(n, x), Kd.Done(n, x))))) -> Gc.And(Yes(L.Is(G.Safe(), n, x)), Gc.And(Kd.Quiet(n, Kd.Keys(n, x), Kd.Before(n, x), Kd.Done(n, x)), Jump(k, n, Kd.Keys(n, x), Kd.Before(n, x)))):
  (a, b) = h
  (a, after(k, n, Kd.Keys(n, x), Kd.Before(n, x), Kd.Done(n, x), b))

def marked1(+k: Bool, +n: U32, +x: Me.St, h: Gc.And(Yes(L.Is(G.V(G.Goes()), n, x)), Of(k, L.Deed.jumps(n, x)))) -> Marked(k, n, x):
  (a, b) = h
  (a, marked2(k, n, x, first(k, L.Is(G.Safe(), n, x), L.Deed.after(n, Kd.Keys(n, x), Kd.Before(n, x), Kd.Done(n, x)), L.Deed.inner{}, b, {==})))

def marked(+k: Bool, +n: U32, +x: Me.St, h: Of(k, L.Deed.marked(n, x))) -> Marked(k, n, x):
  marked1(k, n, x, first(k, L.Is(G.V(G.Goes()), n, x), L.Deed.jumps(n, x), L.Deed.plain{}, h, {==}))

def By(+k: Bool, o: Ma.Op, +n: U32, +x: Me.St) -> Data:
  Gc.And(Yes(Kd.Is.op(o, n, x)), Marked(k, n, Kd.Op(o, n, x)))

# x: with the instruction
def Jumps(+k: Bool, +n: U32, +x: Me.St) -> Data:
  Gc.Alt(By(k, Ma.Op.jump_one{}, n, x), Gc.Alt(By(k, Ma.Op.jump_two{}, n, x), By(k, Ma.Op.goto_one{}, n, x)))

def one.if(+k: Bool, q: Bool, +o: Ma.Op, +n: U32, +x: Me.St, +c: L.Deed, +e: {Kd.Is.op(o, n, x) == q : Bool}, h: Of(k, L.Deed.pick(q, L.Deed.marked(n, Kd.Op(o, n, x)), c))) -> Gc.Alt(By(k, o, n, x), Of(k, c)):
  match q:
    case True{}:
      Inl{(e, marked(k, n, Kd.Op(o, n, x), h))}
    case False{}:
      Inr{h}

def hosts.not(+k: Bool, +n: U32, +x: Me.St) -> Not(k, Kd.Hosts(n, x)):
  not.pick(k, Kd.Is.op(Ma.Op.host{}, n, x), Kd.Again(n, x), Kd.Ends(n, x), not.pick(k, L.Is(Ma.And(Ma.Eq(G.V(G.Me()), G.K(0)), Ma.And(Ma.Eq(G.V(Ma.PD()), G.K(5)), Ma.Ne(G.M(G.K(G.At.ground())), G.K(0)))), n, x), L.Deed.again{}, L.Deed.asks{}, {==}, {==}),
    not.pick(k, Kd.Is.op(Ma.Op.return{}, n, x), L.Deed.returns{}, L.Deed.plain{}, {==}, {==}))

def news.not(+k: Bool, +n: U32, +x: Me.St) -> Not(k, Kd.News(n, x)):
  not.pick(k, Kd.New(n, x), L.Deed.pushes{}, Kd.Bulks(n, x), {==}, not.pick(k, Kd.Is.op(Ma.Op.go{}, n, x) && L.Is(Ma.Shr(G.V(Ma.Code()), 7), n, x), L.Deed.bulk{}, Kd.Flats(n, x), {==},
    not.pick(k, Kd.Is.op(Ma.Op.flat_get{}, n, x) || Kd.Is.op(Ma.Op.flat_set{}, n, x), L.Deed.arrays{}, Kd.Hosts(n, x), {==}, hosts.not(k, n, x))))

def tos(+k: Bool, +n: U32, +x: Me.St, h: Gc.Alt(By(k, Ma.Op.goto_one{}, n, x), Of(k, Kd.News(n, x)))) -> By(k, Ma.Op.goto_one{}, n, x):
  match h:
    case Inl{a}:
      a
    case Inr{b}:
      both(k, By(k, Ma.Op.goto_one{}, n, x), Kd.News(n, x), b, news.not(k, n, x))

def twos(+k: Bool, +n: U32, +x: Me.St, h: Gc.Alt(By(k, Ma.Op.jump_two{}, n, x), Of(k, Kd.Tos(n, x)))) -> Gc.Alt(By(k, Ma.Op.jump_two{}, n, x), By(k, Ma.Op.goto_one{}, n, x)):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{b}:
      Inr{tos(k, n, x, one.if(k, Kd.Is.op(Ma.Op.goto_one{}, n, x), Ma.Op.goto_one{}, n, x, Kd.News(n, x), {==}, b))}

def ones(+k: Bool, +n: U32, +x: Me.St, h: Gc.Alt(By(k, Ma.Op.jump_one{}, n, x), Of(k, Kd.Twos(n, x)))) -> Jumps(k, n, x):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{b}:
      Inr{twos(k, n, x, one.if(k, Kd.Is.op(Ma.Op.jump_two{}, n, x), Ma.Op.jump_two{}, n, x, Kd.Tos(n, x), {==}, b))}

def jumps(+k: Bool, +n: U32, +x: Me.St, h: Of(k, L.Deed.op(n, x))) -> Jumps(k, n, x):
  ones(k, n, x, one.if(k, Kd.Is.op(Ma.Op.jump_one{}, n, x), Ma.Op.jump_one{}, n, x, Kd.Twos(n, x), {==}, h))

# The turn
# --------

# the turn as the kind has it
def Is.kind(+k: Bool, +n: U32, +x: Me.St) -> Data:
  Gc.And(No(Kd.Fails(n, x)), Jumps(k, n, Kd.Fetched(n, x)))

def ran(+k: Bool, +n: U32, +x: Me.St, m: Maybe<&2, Me.St>, h: Of(k, L.Deed.ran(n, m))) -> Of(k, L.Deed.op(n, L.From(m, x))):
  match m:
    case None{}:
      both(k, Of(k, L.Deed.op(n, x)), L.Deed.plain{}, h, {==})
    case Some{+y}:
      h

def turn(+k: Bool, +n: U32, +x: Me.St, h: Gc.And(No(Kd.Fails(n, x)), Of(k, L.Deed.ran(n, L.Does(L.Fetch.code(), n, x))))) -> Is.kind(k, n, x):
  (a, b) = h
  (a, jumps(k, n, Kd.Fetched(n, x), ran(k, n, x, L.Does(L.Fetch.code(), n, x), b)))

def is.kind(+k: Bool, +n: U32, +x: Me.St, +d: L.Deed, +e: {L.Deed.of(n, x) == d : L.Deed}, h: Of(k, d)) -> Is.kind(k, n, x):
  turn(k, n, x, second(k, Kd.Fails(n, x), L.Deed.fails{}, L.Deed.ran(n, L.Does(L.Fetch.code(), n, x)), (%Equal.sym(L.Deed, L.Deed.of(n, x), d, e) : Of(k, _); h), {==}))

# LEMMA
def is.leaves(+n: U32, +x: Me.St, +e: {L.Deed.of(n, x) == L.Deed.leaves{} : L.Deed}) -> Is.kind(False{}, n, x):
  is.kind(False{}, n, x, L.Deed.leaves{}, e, {==})

# LEMMA
def is.parks(+n: U32, +x: Me.St, +e: {L.Deed.of(n, x) == L.Deed.parks{} : L.Deed}) -> Is.kind(True{}, n, x):
  is.kind(True{}, n, x, L.Deed.parks{}, e, {==})
