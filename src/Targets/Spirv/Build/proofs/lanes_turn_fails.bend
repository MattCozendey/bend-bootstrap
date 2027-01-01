# A turn in which the work of a lane fails
# ========================================
#
# Turn.law(Deed.fails{}) of ./lanes_lane.bend, from one premise, After.law: the state when the lane ends right after this turn. All else is here: the turn has an end, Fail is not 0 there, and so Run is 0
# (fail_stops.bend) and the loop stops, whatever the instruction was and wherever GiveUp stands.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/rows.bend as Ro
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/proofs/fail_stops.bend as Fs
import ./lanes_state.bend as S
import ./lanes_steps.bend as T
import ./lanes_main.bend as M
import ./lanes_lane.bend as L

def End() -> Data:
  Maybe<&2, Me.St>

# Which kind it is
# ----------------

# every kind but this one
def Other(q: L.Deed) -> Data:
  match q:
    case L.Deed.fails{}:
      Empty
    case _:
      Unit

def pick(b: Bool, a: L.Deed, c: L.Deed, h: Other(a), g: Other(c)) -> Other(L.Deed.pick(b, a, c)):
  match b:
    case True{}:
      h
    case False{}:
      g

def frame(+n: U32, +x: Me.St, +y: Me.St) -> Other(L.Deed.frame(n, x, y)):
  pick(L.Is(G.Op.is(Ma.Op.goto_one{}), n, x) && L.Is(Ma.Eq(Sh.Exp.at{1, Ma.Shr(G.V(G.KL()), 2)}, Ma.X()), n, x), L.Deed.pick(L.Is(G.V(G.Join()), n, x), L.Deed.skips{}, L.Deed.pick(L.Is(Ma.Eq(G.V(G.KL()), G.V(G.Watch())), n, x), L.Deed.pick(L.Is(Ma.Eq(G.V(G.Phase()), G.K(1)), n, x), L.Deed.joins{}, L.Deed.pick(L.Is(Ma.Eq(G.V(G.Phase()), G.K(3)), n, x), L.Deed.pick(L.Is(G.Rec(G.M(G.K(G.At.own())), Ma.Add(G.K(6), G.V(G.Bank()))), n, x), L.Deed.adopts{}, L.Deed.says{}), L.Deed.pops{})), L.Deed.calls{})), L.Deed.pick(L.Is(G.V(G.Join()), n, x), L.Deed.pick(L.Is(G.V(G.Stage()), n, y), L.Deed.parks{}, L.Deed.pick(L.Is(L.Doing.exp(4), n, y), L.Deed.leaves{}, L.Deed.pick(L.Is(G.V(G.Taken()), n, y), L.Deed.gets{}, L.Deed.beside{}))), L.Deed.notes{}), pick(L.Is(G.V(G.Join()), n, x), L.Deed.skips{}, L.Deed.pick(L.Is(Ma.Eq(G.V(G.KL()), G.V(G.Watch())), n, x), L.Deed.pick(L.Is(Ma.Eq(G.V(G.Phase()), G.K(1)), n, x), L.Deed.joins{}, L.Deed.pick(L.Is(Ma.Eq(G.V(G.Phase()), G.K(3)), n, x), L.Deed.pick(L.Is(G.Rec(G.M(G.K(G.At.own())), Ma.Add(G.K(6), G.V(G.Bank()))), n, x), L.Deed.adopts{}, L.Deed.says{}), L.Deed.pops{})), L.Deed.calls{}), Unit{}, pick(L.Is(Ma.Eq(G.V(G.KL()), G.V(G.Watch())), n, x), L.Deed.pick(L.Is(Ma.Eq(G.V(G.Phase()), G.K(1)), n, x), L.Deed.joins{}, L.Deed.pick(L.Is(Ma.Eq(G.V(G.Phase()), G.K(3)), n, x), L.Deed.pick(L.Is(G.Rec(G.M(G.K(G.At.own())), Ma.Add(G.K(6), G.V(G.Bank()))), n, x), L.Deed.adopts{}, L.Deed.says{}), L.Deed.pops{})), L.Deed.calls{}, pick(L.Is(Ma.Eq(G.V(G.Phase()), G.K(1)), n, x), L.Deed.joins{}, L.Deed.pick(L.Is(Ma.Eq(G.V(G.Phase()), G.K(3)), n, x), L.Deed.pick(L.Is(G.Rec(G.M(G.K(G.At.own())), Ma.Add(G.K(6), G.V(G.Bank()))), n, x), L.Deed.adopts{}, L.Deed.says{}), L.Deed.pops{}), Unit{}, pick(L.Is(Ma.Eq(G.V(G.Phase()), G.K(3)), n, x), L.Deed.pick(L.Is(G.Rec(G.M(G.K(G.At.own())), Ma.Add(G.K(6), G.V(G.Bank()))), n, x), L.Deed.adopts{}, L.Deed.says{}), L.Deed.pops{}, pick(L.Is(G.Rec(G.M(G.K(G.At.own())), Ma.Add(G.K(6), G.V(G.Bank()))), n, x), L.Deed.adopts{}, L.Deed.says{}, Unit{}, Unit{}), Unit{})), Unit{})), pick(L.Is(G.V(G.Join()), n, x), L.Deed.pick(L.Is(G.V(G.Stage()), n, y), L.Deed.parks{}, L.Deed.pick(L.Is(L.Doing.exp(4), n, y), L.Deed.leaves{}, L.Deed.pick(L.Is(G.V(G.Taken()), n, y), L.Deed.gets{}, L.Deed.beside{}))), L.Deed.notes{}, pick(L.Is(G.V(G.Stage()), n, y), L.Deed.parks{}, L.Deed.pick(L.Is(L.Doing.exp(4), n, y), L.Deed.leaves{}, L.Deed.pick(L.Is(G.V(G.Taken()), n, y), L.Deed.gets{}, L.Deed.beside{})), Unit{}, pick(L.Is(L.Doing.exp(4), n, y), L.Deed.leaves{}, L.Deed.pick(L.Is(G.V(G.Taken()), n, y), L.Deed.gets{}, L.Deed.beside{}), Unit{}, pick(L.Is(G.V(G.Taken()), n, y), L.Deed.gets{}, L.Deed.beside{}, Unit{}, Unit{}))), Unit{}))

def jump(+n: U32, +x: Me.St, +y: Me.St) -> Other(L.Deed.jump(n, x, y)):
  pick(L.Is(Ma.And(G.Op.is(Ma.Op.goto_one{}), Ma.Eq(Ma.XH(), G.K(1920))), n, x), L.Deed.collected{}, L.Deed.pick(L.Is(Ma.And(G.Op.is(Ma.Op.goto_one{}), Ma.Eq(G.V(G.KL()), G.K(G.Bottom.bytes()))), n, x) && L.Is(Ma.Eq(Sh.Exp.at{1, G.K(U32.shrn(G.Bottom.bytes(), 2n))}, Ma.X()), n, x), L.Deed.last{}, L.Deed.pick(L.Is(G.IsFrame(G.V(G.KH())), n, x), L.Deed.frame(n, x, y), L.Deed.calls{})), Unit{}, pick(L.Is(Ma.And(G.Op.is(Ma.Op.goto_one{}), Ma.Eq(G.V(G.KL()), G.K(G.Bottom.bytes()))), n, x) && L.Is(Ma.Eq(Sh.Exp.at{1, G.K(U32.shrn(G.Bottom.bytes(), 2n))}, Ma.X()), n, x), L.Deed.last{}, L.Deed.pick(L.Is(G.IsFrame(G.V(G.KH())), n, x), L.Deed.frame(n, x, y), L.Deed.calls{}), Unit{}, pick(L.Is(G.IsFrame(G.V(G.KH())), n, x), L.Deed.frame(n, x, y), L.Deed.calls{}, frame(n, x, y), Unit{})))

def after(+n: U32, +x: Me.St, +y: Me.St, +z: Me.St) -> Other(L.Deed.after(n, x, y, z)):
  +on = L.Is(Ma.And(Ma.Ne(G.V(G.Goes()), G.K(0)), Ma.Eq(G.Changed(), G.K(0))), n, z)
  pick(on && L.Is(G.Due(), n, z), L.Deed.halts{}, L.Deed.pick(on && L.Is(G.Soon(), n, z), L.Deed.pick(L.Is(G.Bare(), n, z), L.Deed.wants{}, L.Deed.shows{}), L.Deed.pick(L.Is(Ma.Eq(G.V(G.Stage()), G.K(12)), n, y), L.Deed.learns{}, L.Deed.pick(L.Is(G.V(G.Late.var()), n, x) && Bool.not(L.Is(G.V(G.Late.var()), n, y)), L.Deed.lates{}, L.Deed.jump(n, x, y)))), Unit{}, pick(on && L.Is(G.Soon(), n, z), L.Deed.pick(L.Is(G.Bare(), n, z), L.Deed.wants{}, L.Deed.shows{}), L.Deed.pick(L.Is(Ma.Eq(G.V(G.Stage()), G.K(12)), n, y), L.Deed.learns{}, L.Deed.pick(L.Is(G.V(G.Late.var()), n, x) && Bool.not(L.Is(G.V(G.Late.var()), n, y)), L.Deed.lates{}, L.Deed.jump(n, x, y))), pick(L.Is(G.Bare(), n, z), L.Deed.wants{}, L.Deed.shows{}, Unit{}, Unit{}), pick(L.Is(Ma.Eq(G.V(G.Stage()), G.K(12)), n, y), L.Deed.learns{}, L.Deed.pick(L.Is(G.V(G.Late.var()), n, x) && Bool.not(L.Is(G.V(G.Late.var()), n, y)), L.Deed.lates{}, L.Deed.jump(n, x, y)), Unit{}, pick(L.Is(G.V(G.Late.var()), n, x) && Bool.not(L.Is(G.V(G.Late.var()), n, y)), L.Deed.lates{}, L.Deed.jump(n, x, y), Unit{}, jump(n, x, y)))))

def keyed(+n: U32, +x: Me.St, +y: Me.St) -> Other(L.Deed.keyed(n, x, y)):
  after(n, x, y, L.From(L.Does(L.Op.code(), n, y), y))

def jumps(+n: U32, +x: Me.St) -> Other(L.Deed.jumps(n, x)):
  pick(L.Is(G.Safe(), n, x), L.Deed.keyed(n, L.From(L.Does(L.Keys.code(), n, x), x), L.From(L.Does(L.Before.code(), n, x), x)), L.Deed.inner{}, keyed(n, L.From(L.Does(L.Keys.code(), n, x), x), L.From(L.Does(L.Before.code(), n, x), x)), Unit{})

def marked(+n: U32, +x: Me.St) -> Other(L.Deed.marked(n, x)):
  pick(L.Is(G.V(G.Goes()), n, x), L.Deed.jumps(n, x), L.Deed.plain{}, jumps(n, x), Unit{})

def op(+n: U32, +x: Me.St) -> Other(L.Deed.op(n, x)):
  pick(L.Is(L.Op.exp(Ma.Op.jump_one{}), n, x), L.Deed.marked(n, L.From(L.Does(G.Group.op(Ma.Op.jump_one{}), n, x), x)), L.Deed.pick(L.Is(L.Op.exp(Ma.Op.jump_two{}), n, x), L.Deed.marked(n, L.From(L.Does(G.Group.op(Ma.Op.jump_two{}), n, x), x)), L.Deed.pick(L.Is(L.Op.exp(Ma.Op.goto_one{}), n, x), L.Deed.marked(n, L.From(L.Does(G.Group.op(Ma.Op.goto_one{}), n, x), x)), L.Deed.pick(L.Is(L.Op.exp(Ma.Op.new{}), n, x) && L.Is(G.IsFrame(Ma.YH()), n, x), L.Deed.pushes{}, L.Deed.pick(L.Is(L.Op.exp(Ma.Op.go{}), n, x) && L.Is(Ma.Shr(G.V(Ma.Code()), 7), n, x), L.Deed.bulk{}, L.Deed.pick(L.Is(L.Op.exp(Ma.Op.flat_get{}), n, x) || L.Is(L.Op.exp(Ma.Op.flat_set{}), n, x), L.Deed.arrays{}, L.Deed.pick(L.Is(L.Op.exp(Ma.Op.host{}), n, x), L.Deed.pick(L.Is(Ma.And(Ma.Eq(G.V(G.Me()), G.K(0)), Ma.And(Ma.Eq(G.V(Ma.PD()), G.K(5)), Ma.Ne(G.M(G.K(G.At.ground())), G.K(0)))), n, x), L.Deed.again{}, L.Deed.asks{}), L.Deed.pick(L.Is(L.Op.exp(Ma.Op.return{}), n, x), L.Deed.returns{}, L.Deed.plain{}))))))), marked(n, L.From(L.Does(G.Group.op(Ma.Op.jump_one{}), n, x), x)), pick(L.Is(L.Op.exp(Ma.Op.jump_two{}), n, x), L.Deed.marked(n, L.From(L.Does(G.Group.op(Ma.Op.jump_two{}), n, x), x)), L.Deed.pick(L.Is(L.Op.exp(Ma.Op.goto_one{}), n, x), L.Deed.marked(n, L.From(L.Does(G.Group.op(Ma.Op.goto_one{}), n, x), x)), L.Deed.pick(L.Is(L.Op.exp(Ma.Op.new{}), n, x) && L.Is(G.IsFrame(Ma.YH()), n, x), L.Deed.pushes{}, L.Deed.pick(L.Is(L.Op.exp(Ma.Op.go{}), n, x) && L.Is(Ma.Shr(G.V(Ma.Code()), 7), n, x), L.Deed.bulk{}, L.Deed.pick(L.Is(L.Op.exp(Ma.Op.flat_get{}), n, x) || L.Is(L.Op.exp(Ma.Op.flat_set{}), n, x), L.Deed.arrays{}, L.Deed.pick(L.Is(L.Op.exp(Ma.Op.host{}), n, x), L.Deed.pick(L.Is(Ma.And(Ma.Eq(G.V(G.Me()), G.K(0)), Ma.And(Ma.Eq(G.V(Ma.PD()), G.K(5)), Ma.Ne(G.M(G.K(G.At.ground())), G.K(0)))), n, x), L.Deed.again{}, L.Deed.asks{}), L.Deed.pick(L.Is(L.Op.exp(Ma.Op.return{}), n, x), L.Deed.returns{}, L.Deed.plain{})))))), marked(n, L.From(L.Does(G.Group.op(Ma.Op.jump_two{}), n, x), x)), pick(L.Is(L.Op.exp(Ma.Op.goto_one{}), n, x), L.Deed.marked(n, L.From(L.Does(G.Group.op(Ma.Op.goto_one{}), n, x), x)), L.Deed.pick(L.Is(L.Op.exp(Ma.Op.new{}), n, x) && L.Is(G.IsFrame(Ma.YH()), n, x), L.Deed.pushes{}, L.Deed.pick(L.Is(L.Op.exp(Ma.Op.go{}), n, x) && L.Is(Ma.Shr(G.V(Ma.Code()), 7), n, x), L.Deed.bulk{}, L.Deed.pick(L.Is(L.Op.exp(Ma.Op.flat_get{}), n, x) || L.Is(L.Op.exp(Ma.Op.flat_set{}), n, x), L.Deed.arrays{}, L.Deed.pick(L.Is(L.Op.exp(Ma.Op.host{}), n, x), L.Deed.pick(L.Is(Ma.And(Ma.Eq(G.V(G.Me()), G.K(0)), Ma.And(Ma.Eq(G.V(Ma.PD()), G.K(5)), Ma.Ne(G.M(G.K(G.At.ground())), G.K(0)))), n, x), L.Deed.again{}, L.Deed.asks{}), L.Deed.pick(L.Is(L.Op.exp(Ma.Op.return{}), n, x), L.Deed.returns{}, L.Deed.plain{}))))), marked(n, L.From(L.Does(G.Group.op(Ma.Op.goto_one{}), n, x), x)), pick(L.Is(L.Op.exp(Ma.Op.new{}), n, x) && L.Is(G.IsFrame(Ma.YH()), n, x), L.Deed.pushes{}, L.Deed.pick(L.Is(L.Op.exp(Ma.Op.go{}), n, x) && L.Is(Ma.Shr(G.V(Ma.Code()), 7), n, x), L.Deed.bulk{}, L.Deed.pick(L.Is(L.Op.exp(Ma.Op.flat_get{}), n, x) || L.Is(L.Op.exp(Ma.Op.flat_set{}), n, x), L.Deed.arrays{}, L.Deed.pick(L.Is(L.Op.exp(Ma.Op.host{}), n, x), L.Deed.pick(L.Is(Ma.And(Ma.Eq(G.V(G.Me()), G.K(0)), Ma.And(Ma.Eq(G.V(Ma.PD()), G.K(5)), Ma.Ne(G.M(G.K(G.At.ground())), G.K(0)))), n, x), L.Deed.again{}, L.Deed.asks{}), L.Deed.pick(L.Is(L.Op.exp(Ma.Op.return{}), n, x), L.Deed.returns{}, L.Deed.plain{})))), Unit{}, pick(L.Is(L.Op.exp(Ma.Op.go{}), n, x) && L.Is(Ma.Shr(G.V(Ma.Code()), 7), n, x), L.Deed.bulk{}, L.Deed.pick(L.Is(L.Op.exp(Ma.Op.flat_get{}), n, x) || L.Is(L.Op.exp(Ma.Op.flat_set{}), n, x), L.Deed.arrays{}, L.Deed.pick(L.Is(L.Op.exp(Ma.Op.host{}), n, x), L.Deed.pick(L.Is(Ma.And(Ma.Eq(G.V(G.Me()), G.K(0)), Ma.And(Ma.Eq(G.V(Ma.PD()), G.K(5)), Ma.Ne(G.M(G.K(G.At.ground())), G.K(0)))), n, x), L.Deed.again{}, L.Deed.asks{}), L.Deed.pick(L.Is(L.Op.exp(Ma.Op.return{}), n, x), L.Deed.returns{}, L.Deed.plain{}))), Unit{}, pick(L.Is(L.Op.exp(Ma.Op.flat_get{}), n, x) || L.Is(L.Op.exp(Ma.Op.flat_set{}), n, x), L.Deed.arrays{}, L.Deed.pick(L.Is(L.Op.exp(Ma.Op.host{}), n, x), L.Deed.pick(L.Is(Ma.And(Ma.Eq(G.V(G.Me()), G.K(0)), Ma.And(Ma.Eq(G.V(Ma.PD()), G.K(5)), Ma.Ne(G.M(G.K(G.At.ground())), G.K(0)))), n, x), L.Deed.again{}, L.Deed.asks{}), L.Deed.pick(L.Is(L.Op.exp(Ma.Op.return{}), n, x), L.Deed.returns{}, L.Deed.plain{})), Unit{}, pick(L.Is(L.Op.exp(Ma.Op.host{}), n, x), L.Deed.pick(L.Is(Ma.And(Ma.Eq(G.V(G.Me()), G.K(0)), Ma.And(Ma.Eq(G.V(Ma.PD()), G.K(5)), Ma.Ne(G.M(G.K(G.At.ground())), G.K(0)))), n, x), L.Deed.again{}, L.Deed.asks{}), L.Deed.pick(L.Is(L.Op.exp(Ma.Op.return{}), n, x), L.Deed.returns{}, L.Deed.plain{}), pick(L.Is(Ma.And(Ma.Eq(G.V(G.Me()), G.K(0)), Ma.And(Ma.Eq(G.V(Ma.PD()), G.K(5)), Ma.Ne(G.M(G.K(G.At.ground())), G.K(0)))), n, x), L.Deed.again{}, L.Deed.asks{}, Unit{}, Unit{}), pick(L.Is(L.Op.exp(Ma.Op.return{}), n, x), L.Deed.returns{}, L.Deed.plain{}, Unit{}, Unit{}))))))))

def ran(+n: U32, m: Maybe<&2, Me.St>) -> Other(L.Deed.ran(n, m)):
  match m:
    case None{}:
      Unit{}
    case Some{+y}:
      op(n, y)

def of.if(b: Bool, c: L.Deed, h: Other(c), e: {L.Deed.pick(b, L.Deed.fails{}, c) == L.Deed.fails{} : L.Deed}) -> {b == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      Empty.absurd({False{} == True{} : Bool}, (%e : Other(_); h))

def failed(+n: U32, +x: Me.St, e: {L.Deed.of(n, x) == L.Deed.fails{} : L.Deed}) -> {L.Is(G.V(G.Fail()), n, L.From(L.Run(Pa.Pass(), n, x), x)) == True{} : Bool}:
  of.if(L.Is(G.V(G.Fail()), n, L.From(L.Run(Pa.Pass(), n, x), x)), L.Deed.ran(n, L.Does(L.Fetch.code(), n, x)), ran(n, L.Does(L.Fetch.code(), n, x)), e)

# What the question says
# ----------------------

def not.no(b: Bool, h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      K.ff({True{} == False{} : Bool}, h)
    case False{}:
      {==}

def Asked.has(m: Maybe<&2, U32>, +vs: List<&2, U32>, +m2: Mm.Buffers, +t: Le.There(vs, G.T()), +e: {Me.At(U32, vs, G.Fail(), 0) == m : Maybe<&2, U32>}, h: {U32.is_ne(L.Asked(Maybe.bind(&2, U32, Me.St, m, a => Some{Me.St{Me.With(U32, vs, G.T(), 0, a), m2}})), 0) == True{} : Bool}) ->
  Hp.Ex(U32, f => Gc.And(S.Vars.has(vs, G.Fail(), f), {U32.is_eq(f, 0) == False{} : Bool})):
  match m:
    case None{}:
      K.ff((Hp.Ex(U32, f => Gc.And(S.Vars.has(vs, G.Fail(), f), {U32.is_eq(f, 0) == False{} : Bool}))), h)
    case Some{+f}:
      (f, (e, not.no(U32.is_eq(f, 0), (%Le.with.same(vs, G.T(), 0, f, t) : {U32.is_ne(Maybe.default(&2, U32, _, 0), 0) == True{} : Bool}; h))))

def Fails(+vs: List<&2, U32>) -> Data:
  Hp.Ex(U32, f => Gc.And(S.Vars.has(vs, G.Fail(), f), {U32.is_eq(f, 0) == False{} : Bool}))

def asked(+n: U32, +x: Me.St, +r: Le.Room(C.St.vs(x)), h: {L.Is(G.V(G.Fail()), n, x) == True{} : Bool}) -> Fails(C.St.vs(x)):
  Asked.has(Me.At(U32, C.St.vs(x), G.Fail(), 0), C.St.vs(x), C.St.bs(x), Le.there(C.St.vs(x), G.T(), r, {==}), {==}, h)

# The pass
# --------

# in no stage the pass is a turn
def turn(+n: U32, +vs: List<&2, U32>, +m: Mm.Buffers, h: S.Vars.has(vs, G.Stage(), 0)) -> {Me.Code.run(Pa.Pass(), n, 0, 0, vs, m) == Me.Code.run(G.Group.slice(G.Group.turn()), n, 0, 0, vs, m) : End()}:
  +o = Me.Code.run(G.Group.slice(G.Group.turn()), n, 0, 0, vs, m)
  +a = {G.Group.slice(Sh.Code.if{Ma.Lt(G.V(G.Stage()), G.K(9)), G.Board.pass(), Sh.Code.if{Ma.Eq(G.V(G.Stage()), G.K(9)), G.Group.decide(), Sh.Code.if{Ma.Eq(G.V(G.Stage()), G.K(12)), G.Learn.pass(), G.Park.pass(), Ma.End()}, Ma.End()}, Ma.End()}) : Sh.Code}
  %Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, G.Stage(), 0), Some{0}, h) : {Maybe.bind(&2, U32, Me.St, _, z => Me.St.then(Bool.pick(End(), U32.is_ne(z, 0), Me.Code.run(a, n, 0, 0, vs, m), o), ws => ds => Some{Me.St{ws, ds}})) == o : End()}
  Ro.then.end(o)

def long(d: M.Disp) -> {List.length(&2, U32, M.Vars(d)) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}:
  match d:
    case M.Disp{_, _, _}:
      {==}

def room.known(+h: L.Here, +x: Me.St, k: L.Known(h, x)) -> {List.length(&2, U32, C.St.vs(x)) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}:
  match k:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, e}}}}:
      Equal.trans(Nat, List.length(&2, U32, C.St.vs(x)), List.length(&2, U32, M.Vars(L.Here.d(h))), Nat.add(U32.to_nat(G.Vars()), 2n), e, long(L.Here.d(h)))

def room.after(+c: Sh.Code, +n: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +ws: List<&2, U32>, +u: Mm.Buffers, e: {Me.Code.run(c, n, 0, 0, vs, m) == Some{Me.St{ws, u}} : End()}, l: {List.length(&2, U32, vs) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}) -> Le.Room(ws):
  T.room(ws, Equal.trans(Nat, List.length(&2, U32, ws), List.length(&2, U32, vs), Nat.add(U32.to_nat(G.Vars()), 2n), (%e : T.Same(vs, _); T.same(c, n, 0, 0, vs, m)), l))

# The law
# -------

# THE STATE WHEN THE LANE SAVES ITS WORDS RIGHT AFTER A TURN IN WHICH ITS WORK FAILED. Open: Fail.code gives the work back (lanes_gives_up.bend) and the state has the offer open again (lanes_given_up.bend);
# what is left is that the turn wrote only words of the lane before it failed
def After.law() -> Type:
  @+h: L.Here -> @+x: Me.St -> M.Right(L.Here.t(h)) -> Gc.Le(1n+L.Here.l(h), M.Turn.w(L.Here.t(h))) -> L.Works(h, x) -> @+y: Me.St -> {L.Run(Pa.Pass(), L.Here.n(h), x) == Some{y} : End()} -> @+f: U32 -> S.Vars.has(C.St.vs(y), G.Fail(), f) -> {U32.is_eq(f, 0) == False{} : Bool} -> L.Saved(True{}, h, y)

def no.fail(-A: Type, +vs: List<&2, U32>, +h0: S.Vars.has(vs, G.Fail(), 0), h: Fails(vs)) -> A:
  match h:
    case Tuple{+f, Tuple{+e, +nz}}:
      K.ft(A, (%nz : {True{} == _ : Bool}; %Equal.sym(U32, f, 0, K.some.inj(U32, f, 0, Equal.trans(Maybe<&2, U32>, Some{f}, Me.At(U32, vs, G.Fail(), 0), Some{0}, Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, G.Fail(), 0), Some{f}, e), h0))) : {True{} == U32.is_eq(_, 0) : Bool}; {==}))

def ended(+h: L.Here, +x: Me.St, +ws: List<&2, U32>, +u: Mm.Buffers, +l: {List.length(&2, U32, C.St.vs(x)) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}, +st: S.Vars.has(C.St.vs(x), G.Stage(), 0), +r1: S.Vars.has(C.St.vs(x), Ma.Run(), 1), +f0: S.Vars.has(C.St.vs(x), G.Fail(), 0),
  +e: {L.Run(Pa.Pass(), L.Here.n(h), x) == Some{Me.St{ws, u}} : End()}, fa: Fails(ws), rest: @+f: U32 -> S.Vars.has(ws, G.Fail(), f) -> {U32.is_eq(f, 0) == False{} : Bool} -> L.Saved(True{}, h, Me.St{ws, u})) -> L.Goes(h, x):
  match fa:
    case Tuple{+f, Tuple{+hf, +nz}}:
      +n = L.Here.n(h)
      +vs = C.St.vs(x)
      +m = C.St.bs(x)
      (0n, (Me.St{ws, u}, ((Me.St{ws, u}, (((1, (r1, {==})), e), {==})), Inr{(Fs.stops(n, vs, m, ws, u, f, T.room(vs, l), f0,
        Equal.trans(End(), Me.Code.run(G.Group.slice(G.Group.turn()), n, 0, 0, vs, m), Me.Code.run(Pa.Pass(), n, 0, 0, vs, m), Some{Me.St{ws, u}}, Equal.sym(End(), Me.Code.run(Pa.Pass(), n, 0, 0, vs, m), Me.Code.run(G.Group.slice(G.Group.turn()), n, 0, 0, vs, m), turn(n, vs, m, st)), e), hf, nz), rest(f)(hf)(nz))})))

def by.end(o: End(), +h: L.Here, +x: Me.St, +l: {List.length(&2, U32, C.St.vs(x)) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}, +st: S.Vars.has(C.St.vs(x), G.Stage(), 0), +r1: S.Vars.has(C.St.vs(x), Ma.Run(), 1), +f0: S.Vars.has(C.St.vs(x), G.Fail(), 0),
  +e: {L.Run(Pa.Pass(), L.Here.n(h), x) == o : End()}, +q: {L.Is(G.V(G.Fail()), L.Here.n(h), L.From(o, x)) == True{} : Bool}, rest: @+y: Me.St -> {L.Run(Pa.Pass(), L.Here.n(h), x) == Some{y} : End()} -> @+f: U32 -> S.Vars.has(C.St.vs(y), G.Fail(), f) -> {U32.is_eq(f, 0) == False{} : Bool} -> L.Saved(True{}, h, y)) -> L.Goes(h, x):
  match o e q:
    case None{} _ +q:
      no.fail(L.Goes(h, x), C.St.vs(x), f0, asked(L.Here.n(h), x, T.room(C.St.vs(x), l), q))
    case Some{Me.St{+ws, +u}} +e +q:
      ended(h, x, ws, u, l, st, r1, f0, e, asked(L.Here.n(h), Me.St{ws, u}, room.after(Pa.Pass(), L.Here.n(h), C.St.vs(x), C.St.bs(x), ws, u, e, l), q), rest(Me.St{ws, u})(e))

def go(after: After.law(), +h: L.Here, +x: Me.St, right: M.Right(L.Here.t(h)), +le: Gc.Le(1n+L.Here.l(h), M.Turn.w(L.Here.t(h))), +e: {L.Deed.of(L.Here.n(h), x) == L.Deed.fails{} : L.Deed}, w: L.Works(h, x)) -> L.Goes(h, x):
  match w:
    case Tuple{Tuple{+st, Tuple{+r1, Tuple{Tuple{+kn, Tuple{+lo, Tuple{+wa, Tuple{+f0, +ga}}}}, +wt}}}, r}:
      by.end(L.Run(Pa.Pass(), L.Here.n(h), x), h, x, room.known(h, x, kn), st, r1, f0, {==}, failed(L.Here.n(h), x, e), after(h)(x)(right)(le)(((st, (r1, ((kn, (lo, (wa, (f0, ga)))), wt))), r)))

# LEMMA: Turn.law of this kind, from the state after it
def fails(after: After.law()) -> L.Turn.law(L.Deed.fails{}):
  +h => +x => right => +le => _ => +e => w => go(after, h, x, right, le, e, w)
