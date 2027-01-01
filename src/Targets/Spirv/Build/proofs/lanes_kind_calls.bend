# What the kind calls says
# ========================
#
# The way back from Deed.of of ./lanes_lane.bend, as ./lanes_kinds.bend has it for the other jumps. LEMMA is.calls: the turn is one of the three jumps, the mark is set at the depth 1, nothing more comes in this turn, and the jump
# goes on with no frame, or it gives a value to a frame that the lane does not watch.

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

def Called(d: L.Deed) -> Bool:
  match d:
    case L.Deed.calls{}:
      True{}
    case _:
      False{}

def Of(d: L.Deed) -> Data:
  Yes(Called(d))

def Not(d: L.Deed) -> Data:
  No(Called(d))

def both(-G: Data, +d: L.Deed, a: Of(d), b: Not(d)) -> G:
  K.ft(G, Equal.trans(Bool, True{}, Called(d), False{}, Equal.sym(Bool, Called(d), True{}, a), b))

def not.pick(b: Bool, +a: L.Deed, +c: L.Deed, x: Not(a), y: Not(c)) -> Not(L.Deed.pick(b, a, c)):
  match b:
    case True{}:
      x
    case False{}:
      y

def first(b: Bool, +a: L.Deed, +c: L.Deed, h: Of(L.Deed.pick(b, a, c)), n: Not(c)) -> Gc.And(Yes(b), Of(a)):
  match b:
    case True{}:
      ({==}, h)
    case False{}:
      both(Gc.And(Yes(False{}), Of(a)), c, h, n)

def second(b: Bool, +a: L.Deed, +c: L.Deed, h: Of(L.Deed.pick(b, a, c)), n: Not(a)) -> Gc.And(No(b), Of(c)):
  match b:
    case True{}:
      both(Gc.And(No(True{}), Of(c)), a, h, n)
    case False{}:
      ({==}, h)

# The jump
# --------

def Framed(+n: U32, +x: Me.St) -> Bool:
  L.Is(G.IsFrame(G.V(G.KH())), n, x)

# a value for a frame that the lane does not watch
def Passes(+n: U32, +x: Me.St) -> Data:
  Gc.And(Yes(Kd.Return(n, x)), Gc.And(No(Kd.Joins(n, x)), No(Kd.Watched(n, x))))

# x: with the keys
def Jump(+n: U32, +x: Me.St) -> Data:
  Gc.And(No(Kd.Collected(n, x)), Gc.And(No(Kd.Last(n, x)), Gc.Alt(No(Framed(n, x)), Gc.And(Yes(Framed(n, x)), Passes(n, x)))))

def given.if(j: Bool, w: Bool, +n: U32, +x: Me.St, +ej: {Kd.Joins(n, x) == j : Bool}, +ew: {Kd.Watched(n, x) == w : Bool},
  h: Of(L.Deed.pick(j, L.Deed.skips{}, L.Deed.pick(w, L.Deed.pick(Kd.Phase(n, x, 1), L.Deed.joins{}, L.Deed.pick(Kd.Phase(n, x, 3), Kd.Owns(n, x), L.Deed.pops{})), L.Deed.calls{})))) -> Gc.And(No(Kd.Joins(n, x)), No(Kd.Watched(n, x))):
  match j w:
    case True{} _:
      both(Gc.And(No(Kd.Joins(n, x)), No(Kd.Watched(n, x))), L.Deed.skips{}, h, {==})
    case False{} True{}:
      both(Gc.And(No(Kd.Joins(n, x)), No(Kd.Watched(n, x))), L.Deed.pick(Kd.Phase(n, x, 1), L.Deed.joins{}, L.Deed.pick(Kd.Phase(n, x, 3), Kd.Owns(n, x), L.Deed.pops{})), h,
        not.pick(Kd.Phase(n, x, 1), L.Deed.joins{}, L.Deed.pick(Kd.Phase(n, x, 3), Kd.Owns(n, x), L.Deed.pops{}), {==}, not.pick(Kd.Phase(n, x, 3), Kd.Owns(n, x), L.Deed.pops{},
          not.pick(L.Is(G.Rec(G.M(G.K(G.At.own())), Ma.Add(G.K(6), G.V(G.Bank()))), n, x), L.Deed.adopts{}, L.Deed.says{}, {==}, {==}), {==})))
    case False{} False{}:
      (ej, ew)

def beside.not(+n: U32, +y: Me.St) -> Not(Kd.Beside(n, y)):
  not.pick(L.Is(G.V(G.Stage()), n, y), L.Deed.parks{}, L.Deed.pick(L.Is(L.Doing.exp(4), n, y), L.Deed.leaves{}, L.Deed.pick(L.Is(G.V(G.Taken()), n, y), L.Deed.gets{}, L.Deed.beside{})), {==},
    not.pick(L.Is(L.Doing.exp(4), n, y), L.Deed.leaves{}, L.Deed.pick(L.Is(G.V(G.Taken()), n, y), L.Deed.gets{}, L.Deed.beside{}), {==}, not.pick(L.Is(G.V(G.Taken()), n, y), L.Deed.gets{}, L.Deed.beside{}, {==}, {==})))

def passes(+n: U32, +x: Me.St, h: Gc.And(Yes(Kd.Return(n, x)), Of(Kd.Given(n, x)))) -> Passes(n, x):
  (a, b) = h
  (a, given.if(Kd.Joins(n, x), Kd.Watched(n, x), n, x, {==}, {==}, b))

def frame(+n: U32, +x: Me.St, +y: Me.St, h: Of(L.Deed.frame(n, x, y))) -> Passes(n, x):
  passes(n, x, first(Kd.Return(n, x), Kd.Given(n, x), Kd.Called(n, x, y), h, not.pick(Kd.Joins(n, x), Kd.Beside(n, y), L.Deed.notes{}, beside.not(n, y), {==})))

def framed.if(b: Bool, +n: U32, +x: Me.St, +y: Me.St, +e: {Framed(n, x) == b : Bool}, h: Of(L.Deed.pick(b, L.Deed.frame(n, x, y), L.Deed.calls{}))) -> Gc.Alt(No(Framed(n, x)), Gc.And(Yes(Framed(n, x)), Passes(n, x))):
  match b:
    case True{}:
      Inr{(e, frame(n, x, y, h))}
    case False{}:
      Inl{e}

def jump2(+n: U32, +x: Me.St, +y: Me.St, h: Gc.And(No(Kd.Last(n, x)), Of(L.Deed.pick(Framed(n, x), L.Deed.frame(n, x, y), L.Deed.calls{})))) -> Gc.And(No(Kd.Last(n, x)), Gc.Alt(No(Framed(n, x)), Gc.And(Yes(Framed(n, x)), Passes(n, x)))):
  (a, b) = h
  (a, framed.if(Framed(n, x), n, x, y, {==}, b))

def jump1(+n: U32, +x: Me.St, +y: Me.St, h: Gc.And(No(Kd.Collected(n, x)), Of(L.Deed.pick(Kd.Last(n, x), L.Deed.last{}, L.Deed.pick(Framed(n, x), L.Deed.frame(n, x, y), L.Deed.calls{}))))) -> Jump(n, x):
  (a, b) = h
  (a, jump2(n, x, y, second(Kd.Last(n, x), L.Deed.last{}, L.Deed.pick(Framed(n, x), L.Deed.frame(n, x, y), L.Deed.calls{}), b, {==})))

def jump(+n: U32, +x: Me.St, +y: Me.St, h: Of(L.Deed.jump(n, x, y))) -> Jump(n, x):
  jump1(n, x, y, second(Kd.Collected(n, x), L.Deed.collected{}, L.Deed.pick(Kd.Last(n, x), L.Deed.last{}, L.Deed.pick(Framed(n, x), L.Deed.frame(n, x, y), L.Deed.calls{})), h, {==}))

# Nothing else comes in this turn
# -------------------------------

def after3(+n: U32, +x: Me.St, +y: Me.St, h: Gc.And(No(Kd.Late(n, x, y)), Of(L.Deed.jump(n, x, y)))) -> Gc.And(No(Kd.Late(n, x, y)), Jump(n, x)):
  (a, b) = h
  (a, jump(n, x, y, b))

def after2(+n: U32, +x: Me.St, +y: Me.St, h: Gc.And(No(Kd.Learns(n, y)), Of(Kd.Rest3(n, x, y)))) -> Gc.And(No(Kd.Learns(n, y)), Gc.And(No(Kd.Late(n, x, y)), Jump(n, x))):
  (a, b) = h
  (a, after3(n, x, y, second(Kd.Late(n, x, y), L.Deed.lates{}, L.Deed.jump(n, x, y), b, {==})))

def after1(+n: U32, +x: Me.St, +y: Me.St, +z: Me.St, h: Gc.And(No(Kd.Soon(n, z)), Of(Kd.Rest2(n, x, y)))) -> Gc.And(No(Kd.Soon(n, z)), Gc.And(No(Kd.Learns(n, y)), Gc.And(No(Kd.Late(n, x, y)), Jump(n, x)))):
  (a, b) = h
  (a, after2(n, x, y, second(Kd.Learns(n, y), L.Deed.learns{}, Kd.Rest3(n, x, y), b, {==})))

def after0(+n: U32, +x: Me.St, +y: Me.St, +z: Me.St, h: Gc.And(No(Kd.Due(n, z)), Of(Kd.Rest1(n, x, y, z)))) -> Gc.And(No(Kd.Due(n, z)), Gc.And(No(Kd.Soon(n, z)), Gc.And(No(Kd.Learns(n, y)), Gc.And(No(Kd.Late(n, x, y)), Jump(n, x))))):
  (a, b) = h
  (a, after1(n, x, y, z, second(Kd.Soon(n, z), Kd.Shows(n, z), Kd.Rest2(n, x, y), b, not.pick(L.Is(G.Bare(), n, z), L.Deed.wants{}, L.Deed.shows{}, {==}, {==}))))

def quiet.of(+n: U32, +x: Me.St, +y: Me.St, +z: Me.St, h: Gc.And(No(Kd.Due(n, z)), Gc.And(No(Kd.Soon(n, z)), Gc.And(No(Kd.Learns(n, y)), Gc.And(No(Kd.Late(n, x, y)), Jump(n, x)))))) -> Gc.And(Kd.Quiet(n, x, y, z), Jump(n, x)):
  (a, (b, (c, (d, e)))) = h
  ((a, (b, (c, d))), e)

def after(+n: U32, +x: Me.St, +y: Me.St, +z: Me.St, h: Of(L.Deed.after(n, x, y, z))) -> Gc.And(Kd.Quiet(n, x, y, z), Jump(n, x)):
  quiet.of(n, x, y, z, after0(n, x, y, z, second(Kd.Due(n, z), L.Deed.halts{}, Kd.Rest1(n, x, y, z), h, {==})))

# The instruction
# ---------------

# x: after the operation as the lane has it
def Marked(+n: U32, +x: Me.St) -> Data:
  Gc.And(Yes(L.Is(G.V(G.Goes()), n, x)), Gc.And(Yes(L.Is(G.Safe(), n, x)), Gc.And(Kd.Quiet(n, Kd.Keys(n, x), Kd.Before(n, x), Kd.Done(n, x)), Jump(n, Kd.Keys(n, x)))))

def marked2(+n: U32, +x: Me.St, h: Gc.And(Yes(L.Is(G.Safe(), n, x)), Of(L.Deed.after(n, Kd.Keys(n, x), Kd.Before(n, x), Kd.Done(n, x))))) -> Gc.And(Yes(L.Is(G.Safe(), n, x)), Gc.And(Kd.Quiet(n, Kd.Keys(n, x), Kd.Before(n, x), Kd.Done(n, x)), Jump(n, Kd.Keys(n, x)))):
  (a, b) = h
  (a, after(n, Kd.Keys(n, x), Kd.Before(n, x), Kd.Done(n, x), b))

def marked1(+n: U32, +x: Me.St, h: Gc.And(Yes(L.Is(G.V(G.Goes()), n, x)), Of(L.Deed.jumps(n, x)))) -> Marked(n, x):
  (a, b) = h
  (a, marked2(n, x, first(L.Is(G.Safe(), n, x), L.Deed.after(n, Kd.Keys(n, x), Kd.Before(n, x), Kd.Done(n, x)), L.Deed.inner{}, b, {==})))

def marked(+n: U32, +x: Me.St, h: Of(L.Deed.marked(n, x))) -> Marked(n, x):
  marked1(n, x, first(L.Is(G.V(G.Goes()), n, x), L.Deed.jumps(n, x), L.Deed.plain{}, h, {==}))

def By(o: Ma.Op, +n: U32, +x: Me.St) -> Data:
  Gc.And(Yes(Kd.Is.op(o, n, x)), Marked(n, Kd.Op(o, n, x)))

# x: with the instruction
def Jumps(+n: U32, +x: Me.St) -> Data:
  Gc.Alt(By(Ma.Op.jump_one{}, n, x), Gc.Alt(By(Ma.Op.jump_two{}, n, x), By(Ma.Op.goto_one{}, n, x)))

def one.if(q: Bool, +o: Ma.Op, +n: U32, +x: Me.St, +c: L.Deed, +e: {Kd.Is.op(o, n, x) == q : Bool}, h: Of(L.Deed.pick(q, L.Deed.marked(n, Kd.Op(o, n, x)), c))) -> Gc.Alt(By(o, n, x), Of(c)):
  match q:
    case True{}:
      Inl{(e, marked(n, Kd.Op(o, n, x), h))}
    case False{}:
      Inr{h}

def hosts.not(+n: U32, +x: Me.St) -> Not(Kd.Hosts(n, x)):
  not.pick(Kd.Is.op(Ma.Op.host{}, n, x), Kd.Again(n, x), Kd.Ends(n, x), not.pick(L.Is(Ma.And(Ma.Eq(G.V(G.Me()), G.K(0)), Ma.And(Ma.Eq(G.V(Ma.PD()), G.K(5)), Ma.Ne(G.M(G.K(G.At.ground())), G.K(0)))), n, x), L.Deed.again{}, L.Deed.asks{}, {==}, {==}),
    not.pick(Kd.Is.op(Ma.Op.return{}, n, x), L.Deed.returns{}, L.Deed.plain{}, {==}, {==}))

def news.not(+n: U32, +x: Me.St) -> Not(Kd.News(n, x)):
  not.pick(Kd.New(n, x), L.Deed.pushes{}, Kd.Bulks(n, x), {==}, not.pick(Kd.Is.op(Ma.Op.go{}, n, x) && L.Is(Ma.Shr(G.V(Ma.Code()), 7), n, x), L.Deed.bulk{}, Kd.Flats(n, x), {==},
    not.pick(Kd.Is.op(Ma.Op.flat_get{}, n, x) || Kd.Is.op(Ma.Op.flat_set{}, n, x), L.Deed.arrays{}, Kd.Hosts(n, x), {==}, hosts.not(n, x))))

def tos(+n: U32, +x: Me.St, h: Gc.Alt(By(Ma.Op.goto_one{}, n, x), Of(Kd.News(n, x)))) -> By(Ma.Op.goto_one{}, n, x):
  match h:
    case Inl{a}:
      a
    case Inr{b}:
      both(By(Ma.Op.goto_one{}, n, x), Kd.News(n, x), b, news.not(n, x))

def twos(+n: U32, +x: Me.St, h: Gc.Alt(By(Ma.Op.jump_two{}, n, x), Of(Kd.Tos(n, x)))) -> Gc.Alt(By(Ma.Op.jump_two{}, n, x), By(Ma.Op.goto_one{}, n, x)):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{b}:
      Inr{tos(n, x, one.if(Kd.Is.op(Ma.Op.goto_one{}, n, x), Ma.Op.goto_one{}, n, x, Kd.News(n, x), {==}, b))}

def ones(+n: U32, +x: Me.St, h: Gc.Alt(By(Ma.Op.jump_one{}, n, x), Of(Kd.Twos(n, x)))) -> Jumps(n, x):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{b}:
      Inr{twos(n, x, one.if(Kd.Is.op(Ma.Op.jump_two{}, n, x), Ma.Op.jump_two{}, n, x, Kd.Tos(n, x), {==}, b))}

def jumps(+n: U32, +x: Me.St, h: Of(L.Deed.op(n, x))) -> Jumps(n, x):
  ones(n, x, one.if(Kd.Is.op(Ma.Op.jump_one{}, n, x), Ma.Op.jump_one{}, n, x, Kd.Twos(n, x), {==}, h))

# The turn
# --------

# the turn as the kind has it
def Is.calls(+n: U32, +x: Me.St) -> Data:
  Gc.And(No(Kd.Fails(n, x)), Jumps(n, Kd.Fetched(n, x)))

def ran(+n: U32, +x: Me.St, m: Maybe<&2, Me.St>, h: Of(L.Deed.ran(n, m))) -> Of(L.Deed.op(n, L.From(m, x))):
  match m:
    case None{}:
      both(Of(L.Deed.op(n, x)), L.Deed.plain{}, h, {==})
    case Some{+y}:
      h

def turn(+n: U32, +x: Me.St, h: Gc.And(No(Kd.Fails(n, x)), Of(L.Deed.ran(n, L.Does(L.Fetch.code(), n, x))))) -> Is.calls(n, x):
  (a, b) = h
  (a, jumps(n, Kd.Fetched(n, x), ran(n, x, L.Does(L.Fetch.code(), n, x), b)))

# LEMMA
def is.calls(+n: U32, +x: Me.St, +e: {L.Deed.of(n, x) == L.Deed.calls{} : L.Deed}) -> Is.calls(n, x):
  turn(n, x, second(Kd.Fails(n, x), L.Deed.fails{}, L.Deed.ran(n, L.Does(L.Fetch.code(), n, x)), (%Equal.sym(L.Deed, L.Deed.of(n, x), L.Deed.calls{}, e) : Of(_); {==}), {==}))
