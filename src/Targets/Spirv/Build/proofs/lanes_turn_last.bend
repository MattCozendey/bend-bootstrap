# The last jump of a turn: which turn it is
# ==========================================
#
# FACT returns: what L.Deed.of(n, x) == last says. The instruction is the return (goto_one), it goes back to the bottom frame, no lane is stopped and none shows its calls in this pass, and no walk begins.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/numop.bend as Q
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
import ../../Machine/proofs/names.bend as Nm
import ./lanes_note_run.bend as Nr
import ../../Machine/proofs/words.bend as Wo
import ./lanes_state.bend as S
import ./lanes_steps.bend as T
import ./lanes_main.bend as M
import ./lanes_lane.bend as L

# Kinds that are not this one
# ---------------------------

def Not(q: L.Deed) -> Data:
  match q:
    case L.Deed.last{}:
      Empty
    case _:
      Unit

def pick(b: Bool, a: L.Deed, c: L.Deed, h: Not(a), g: Not(c)) -> Not(L.Deed.pick(b, a, c)):
  match b:
    case True{}:
      h
    case False{}:
      g

def Last(q: L.Deed) -> Data:
  {q == L.Deed.last{} : L.Deed}

def is.not(-A: Data, +q: L.Deed, h: Not(q), +e: Last(q)) -> A:
  Empty.absurd(A, (%e : Not(_); h))

# a question whose yes is another kind
def no(b: Bool, +a: L.Deed, +c: L.Deed, h: Not(a), e: Last(L.Deed.pick(b, a, c))) -> Gc.And({b == False{} : Bool}, Last(c)):
  match b:
    case True{}:
      is.not(Gc.And({True{} == False{} : Bool}, Last(c)), a, h, e)
    case False{}:
      ({==}, e)

# a question whose no is another kind
def yes(b: Bool, +a: L.Deed, +c: L.Deed, h: Not(c), e: Last(L.Deed.pick(b, a, c))) -> Gc.And({b == True{} : Bool}, Last(a)):
  match b:
    case True{}:
      ({==}, e)
    case False{}:
      is.not(Gc.And({False{} == True{} : Bool}, Last(a)), c, h, e)

# The questions of a jump
# -----------------------

def On() -> Sh.Exp:
  Ma.And(Ma.Ne(G.V(G.Goes()), G.K(0)), Ma.Eq(G.Changed(), G.K(0)))

def Collects() -> Sh.Exp:
  Ma.And(G.Op.is(Ma.Op.goto_one{}), Ma.Eq(Ma.XH(), G.K(1920)))

def Bottoms() -> Sh.Exp:
  Ma.And(G.Op.is(Ma.Op.goto_one{}), Ma.Eq(G.V(G.KL()), G.K(G.Bottom.bytes())))

def Returns() -> Sh.Exp:
  Ma.Eq(Sh.Exp.at{1, G.K(U32.shrn(G.Bottom.bytes(), 2n))}, Ma.X())

def frame(+n: U32, +x: Me.St, +y: Me.St) -> Not(L.Deed.frame(n, x, y)):
  +b1 = L.Is(G.V(G.Join()), n, x)
  +c1 = L.Deed.pick(L.Is(Ma.Eq(G.V(G.Phase()), G.K(3)), n, x), L.Deed.pick(L.Is(G.Rec(G.M(G.K(G.At.own())), Ma.Add(G.K(6), G.V(G.Bank()))), n, x), L.Deed.adopts{}, L.Deed.says{}), L.Deed.pops{})
  +c2 = L.Deed.pick(L.Is(Ma.Eq(G.V(G.Phase()), G.K(1)), n, x), L.Deed.joins{}, c1)
  +c3 = L.Deed.pick(L.Is(Ma.Eq(G.V(G.KL()), G.V(G.Watch())), n, x), c2, L.Deed.calls{})
  +d1 = L.Deed.pick(L.Is(G.V(G.Taken()), n, y), L.Deed.gets{}, L.Deed.beside{})
  +d2 = L.Deed.pick(L.Is(L.Doing.exp(4), n, y), L.Deed.leaves{}, d1)
  +d3 = L.Deed.pick(L.Is(G.V(G.Stage()), n, y), L.Deed.parks{}, d2)
  pick(L.Is(G.Op.is(Ma.Op.goto_one{}), n, x) && L.Is(Ma.Eq(Sh.Exp.at{1, Ma.Shr(G.V(G.KL()), 2)}, Ma.X()), n, x), L.Deed.pick(b1, L.Deed.skips{}, c3), L.Deed.pick(b1, d3, L.Deed.notes{}),
    pick(b1, L.Deed.skips{}, c3, Unit{}, pick(L.Is(Ma.Eq(G.V(G.KL()), G.V(G.Watch())), n, x), c2, L.Deed.calls{}, pick(L.Is(Ma.Eq(G.V(G.Phase()), G.K(1)), n, x), L.Deed.joins{}, c1, Unit{},
      pick(L.Is(Ma.Eq(G.V(G.Phase()), G.K(3)), n, x), L.Deed.pick(L.Is(G.Rec(G.M(G.K(G.At.own())), Ma.Add(G.K(6), G.V(G.Bank()))), n, x), L.Deed.adopts{}, L.Deed.says{}), L.Deed.pops{}, pick(L.Is(G.Rec(G.M(G.K(G.At.own())), Ma.Add(G.K(6), G.V(G.Bank()))), n, x), L.Deed.adopts{}, L.Deed.says{}, Unit{}, Unit{}), Unit{})), Unit{})),
    pick(b1, d3, L.Deed.notes{}, pick(L.Is(G.V(G.Stage()), n, y), L.Deed.parks{}, d2, Unit{}, pick(L.Is(L.Doing.exp(4), n, y), L.Deed.leaves{}, d1, Unit{}, pick(L.Is(G.V(G.Taken()), n, y), L.Deed.gets{}, L.Deed.beside{}, Unit{}, Unit{}))), Unit{}))

# x: with the keys of the jump
def Jump.says(+n: U32, +x: Me.St) -> Data:
  Gc.And({L.Is(Collects(), n, x) == False{} : Bool}, Gc.And({L.Is(Bottoms(), n, x) == True{} : Bool}, {L.Is(Returns(), n, x) == True{} : Bool}))

def both(a: Bool, b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> Gc.And({a == True{} : Bool}, {b == True{} : Bool}):
  match a b:
    case True{} True{}:
      ({==}, {==})
    case True{} False{}:
      K.ff(Gc.And({True{} == True{} : Bool}, {False{} == True{} : Bool}), h)
    case False{} +b0:
      K.ff(Gc.And({False{} == True{} : Bool}, {b0 == True{} : Bool}), h)

def jump.two(+n: U32, +x: Me.St, h: Gc.And({L.Is(Collects(), n, x) == False{} : Bool}, Gc.And({(L.Is(Bottoms(), n, x) && L.Is(Returns(), n, x)) == True{} : Bool}, Last(L.Deed.last{})))) -> Jump.says(n, x):
  match h:
    case Tuple{a, Tuple{b, _}}:
      (a, both(L.Is(Bottoms(), n, x), L.Is(Returns(), n, x), b))

def jump.one(+n: U32, +x: Me.St, +y: Me.St, h: Gc.And({L.Is(Collects(), n, x) == False{} : Bool}, Last(L.Deed.pick(L.Is(Bottoms(), n, x) && L.Is(Returns(), n, x), L.Deed.last{}, L.Deed.pick(L.Is(G.IsFrame(G.V(G.KH())), n, x), L.Deed.frame(n, x, y), L.Deed.calls{}))))) -> Jump.says(n, x):
  match h:
    case Tuple{a, b}:
      +c = L.Deed.pick(L.Is(G.IsFrame(G.V(G.KH())), n, x), L.Deed.frame(n, x, y), L.Deed.calls{})
      jump.two(n, x, (a, yes(L.Is(Bottoms(), n, x) && L.Is(Returns(), n, x), L.Deed.last{}, c, pick(L.Is(G.IsFrame(G.V(G.KH())), n, x), L.Deed.frame(n, x, y), L.Deed.calls{}, frame(n, x, y), Unit{}), b)))

def jump(+n: U32, +x: Me.St, +y: Me.St, e: Last(L.Deed.jump(n, x, y))) -> Jump.says(n, x):
  jump.one(n, x, y, no(L.Is(Collects(), n, x), L.Deed.collected{}, L.Deed.pick(L.Is(Bottoms(), n, x) && L.Is(Returns(), n, x), L.Deed.last{}, L.Deed.pick(L.Is(G.IsFrame(G.V(G.KH())), n, x), L.Deed.frame(n, x, y), L.Deed.calls{})), Unit{}, e))

# x: with the keys, y: after Before, z: after the operation
def After.says(+n: U32, +x: Me.St, +y: Me.St, +z: Me.St) -> Data:
  Gc.And(Gc.And({(L.Is(On(), n, z) && L.Is(G.Due(), n, z)) == False{} : Bool}, {(L.Is(On(), n, z) && L.Is(G.Soon(), n, z)) == False{} : Bool}),
    Gc.And(Gc.And({L.Is(Ma.Eq(G.V(G.Stage()), G.K(12)), n, y) == False{} : Bool}, {(L.Is(G.V(G.Late.var()), n, x) && Bool.not(L.Is(G.V(G.Late.var()), n, y))) == False{} : Bool}), Jump.says(n, x)))

def then(-A: Data, -B: Data, -C: Data, h: Gc.And(A, B), f: B -> C) -> Gc.And(A, C):
  match h:
    case Tuple{a, b}:
      (a, f(b))

def four(-A: Data, -B: Data, -C: Data, -D: Data, -E: Data, h: Gc.And(A, Gc.And(B, Gc.And(C, Gc.And(D, E))))) -> Gc.And(Gc.And(A, B), Gc.And(Gc.And(C, D), E)):
  match h:
    case Tuple{a, Tuple{b, Tuple{c, Tuple{d, e}}}}:
      ((a, b), ((c, d), e))

def after(+n: U32, +x: Me.St, +y: Me.St, +z: Me.St, e: Last(L.Deed.after(n, x, y, z))) -> After.says(n, x, y, z):
  +b1 = L.Is(On(), n, z) && L.Is(G.Due(), n, z)
  +b2 = L.Is(On(), n, z) && L.Is(G.Soon(), n, z)
  +b3 = L.Is(Ma.Eq(G.V(G.Stage()), G.K(12)), n, y)
  +b4 = L.Is(G.V(G.Late.var()), n, x) && Bool.not(L.Is(G.V(G.Late.var()), n, y))
  +w = L.Deed.pick(L.Is(G.Bare(), n, z), L.Deed.wants{}, L.Deed.shows{})
  +c4 = L.Deed.jump(n, x, y)
  +c3 = L.Deed.pick(b4, L.Deed.lates{}, c4)
  +c2 = L.Deed.pick(b3, L.Deed.learns{}, c3)
  +c1 = L.Deed.pick(b2, w, c2)
  four({b1 == False{} : Bool}, {b2 == False{} : Bool}, {b3 == False{} : Bool}, {b4 == False{} : Bool}, Jump.says(n, x),
    then({b1 == False{} : Bool}, Last(c1), Gc.And({b2 == False{} : Bool}, Gc.And({b3 == False{} : Bool}, Gc.And({b4 == False{} : Bool}, Jump.says(n, x)))), no(b1, L.Deed.halts{}, c1, Unit{}, e),
      e1 => then({b2 == False{} : Bool}, Last(c2), Gc.And({b3 == False{} : Bool}, Gc.And({b4 == False{} : Bool}, Jump.says(n, x))), no(b2, w, c2, pick(L.Is(G.Bare(), n, z), L.Deed.wants{}, L.Deed.shows{}, Unit{}, Unit{}), e1),
        e2 => then({b3 == False{} : Bool}, Last(c3), Gc.And({b4 == False{} : Bool}, Jump.says(n, x)), no(b3, L.Deed.learns{}, c3, Unit{}, e2),
          e3 => then({b4 == False{} : Bool}, Last(c4), Jump.says(n, x), no(b4, L.Deed.lates{}, c4, Unit{}, e3), e4 => jump(n, x, y, e4))))))

# The operation
# -------------

# the lane after the head of its turn, and after the operation o
def Fetched(+n: U32, +x: Me.St) -> Me.St:
  L.From(L.Does(L.Fetch.code(), n, x), x)

def Opened(+o: Ma.Op, +n: U32, +x: Me.St) -> Me.St:
  L.From(L.Does(G.Group.op(o), n, x), x)

def Keyed(+n: U32, +x: Me.St) -> Me.St:
  L.From(L.Does(L.Keys.code(), n, x), x)

def Begun(+n: U32, +x: Me.St) -> Me.St:
  L.From(L.Does(L.Before.code(), n, x), x)

def Done(+n: U32, +y: Me.St) -> Me.St:
  L.From(L.Does(L.Op.code(), n, y), y)

# x: after the operation
def Marked.says(+n: U32, +x: Me.St) -> Data:
  Gc.And({L.Is(G.V(G.Goes()), n, x) == True{} : Bool}, Gc.And({L.Is(G.Safe(), n, x) == True{} : Bool}, After.says(n, Keyed(n, x), Begun(n, x), Done(n, Begun(n, x)))))

def marked(+n: U32, +x: Me.St, e: Last(L.Deed.marked(n, x))) -> Marked.says(n, x):
  +A = {L.Deed.keyed(n, Keyed(n, x), Begun(n, x)) : L.Deed}
  then({L.Is(G.V(G.Goes()), n, x) == True{} : Bool}, Last(L.Deed.jumps(n, x)), Gc.And({L.Is(G.Safe(), n, x) == True{} : Bool}, After.says(n, Keyed(n, x), Begun(n, x), Done(n, Begun(n, x)))), yes(L.Is(G.V(G.Goes()), n, x), L.Deed.jumps(n, x), L.Deed.plain{}, Unit{}, e),
    e1 => then({L.Is(G.Safe(), n, x) == True{} : Bool}, Last(A), After.says(n, Keyed(n, x), Begun(n, x), Done(n, Begun(n, x))), yes(L.Is(G.Safe(), n, x), A, L.Deed.inner{}, Unit{}, e1), e2 => after(n, Keyed(n, x), Begun(n, x), Done(n, Begun(n, x)), e2)))

def Op.says(+o: Ma.Op, +n: U32, +x: Me.St) -> Data:
  Gc.And({L.Is(L.Op.exp(o), n, x) == True{} : Bool}, Marked.says(n, Opened(o, n, x)))

# what comes behind the jumps is no jump
def Others(+n: U32, +x: Me.St) -> L.Deed:
  L.Deed.pick(L.Is(L.Op.exp(Ma.Op.new{}), n, x) && L.Is(G.IsFrame(Ma.YH()), n, x), L.Deed.pushes{}, L.Deed.pick(L.Is(L.Op.exp(Ma.Op.go{}), n, x) && L.Is(Ma.Shr(G.V(Ma.Code()), 7), n, x), L.Deed.bulk{}, L.Deed.pick(L.Is(L.Op.exp(Ma.Op.flat_get{}), n, x) || L.Is(L.Op.exp(Ma.Op.flat_set{}), n, x), L.Deed.arrays{},
    L.Deed.pick(L.Is(L.Op.exp(Ma.Op.host{}), n, x), L.Deed.pick(L.Is(Ma.And(Ma.Eq(G.V(G.Me()), G.K(0)), Ma.And(Ma.Eq(G.V(Ma.PD()), G.K(5)), Ma.Ne(G.M(G.K(G.At.ground())), G.K(0)))), n, x), L.Deed.again{}, L.Deed.asks{}), L.Deed.pick(L.Is(L.Op.exp(Ma.Op.return{}), n, x), L.Deed.returns{}, L.Deed.plain{})))))

def others(+n: U32, +x: Me.St) -> Not(Others(n, x)):
  +d1 = L.Deed.pick(L.Is(L.Op.exp(Ma.Op.return{}), n, x), L.Deed.returns{}, L.Deed.plain{})
  +a1 = L.Deed.pick(L.Is(Ma.And(Ma.Eq(G.V(G.Me()), G.K(0)), Ma.And(Ma.Eq(G.V(Ma.PD()), G.K(5)), Ma.Ne(G.M(G.K(G.At.ground())), G.K(0)))), n, x), L.Deed.again{}, L.Deed.asks{})
  +d2 = L.Deed.pick(L.Is(L.Op.exp(Ma.Op.host{}), n, x), a1, d1)
  +d3 = L.Deed.pick(L.Is(L.Op.exp(Ma.Op.flat_get{}), n, x) || L.Is(L.Op.exp(Ma.Op.flat_set{}), n, x), L.Deed.arrays{}, d2)
  +d4 = L.Deed.pick(L.Is(L.Op.exp(Ma.Op.go{}), n, x) && L.Is(Ma.Shr(G.V(Ma.Code()), 7), n, x), L.Deed.bulk{}, d3)
  pick(L.Is(L.Op.exp(Ma.Op.new{}), n, x) && L.Is(G.IsFrame(Ma.YH()), n, x), L.Deed.pushes{}, d4, Unit{}, pick(L.Is(L.Op.exp(Ma.Op.go{}), n, x) && L.Is(Ma.Shr(G.V(Ma.Code()), 7), n, x), L.Deed.bulk{}, d3, Unit{}, pick(L.Is(L.Op.exp(Ma.Op.flat_get{}), n, x) || L.Is(L.Op.exp(Ma.Op.flat_set{}), n, x), L.Deed.arrays{}, d2, Unit{},
    pick(L.Is(L.Op.exp(Ma.Op.host{}), n, x), a1, d1, pick(L.Is(Ma.And(Ma.Eq(G.V(G.Me()), G.K(0)), Ma.And(Ma.Eq(G.V(Ma.PD()), G.K(5)), Ma.Ne(G.M(G.K(G.At.ground())), G.K(0)))), n, x), L.Deed.again{}, L.Deed.asks{}, Unit{}, Unit{}), pick(L.Is(L.Op.exp(Ma.Op.return{}), n, x), L.Deed.returns{}, L.Deed.plain{}, Unit{}, Unit{})))))

def choose(b: Bool, +a: L.Deed, +c: L.Deed, e: Last(L.Deed.pick(b, a, c))) -> Gc.Alt(Gc.And({b == True{} : Bool}, Last(a)), Last(c)):
  match b:
    case True{}: Inl{({==}, e)}
    case False{}: Inr{e}

def Kinds(+n: U32, +x: Me.St) -> Data:
  Gc.Alt(Op.says(Ma.Op.jump_one{}, n, x), Gc.Alt(Op.says(Ma.Op.jump_two{}, n, x), Op.says(Ma.Op.goto_one{}, n, x)))

def one(+o: Ma.Op, +n: U32, +x: Me.St, h: Gc.And({L.Is(L.Op.exp(o), n, x) == True{} : Bool}, Last(L.Deed.marked(n, Opened(o, n, x))))) -> Op.says(o, n, x):
  then({L.Is(L.Op.exp(o), n, x) == True{} : Bool}, Last(L.Deed.marked(n, Opened(o, n, x))), Marked.says(n, Opened(o, n, x)), h, e => marked(n, Opened(o, n, x), e))

def By(+o: Ma.Op, +n: U32, +x: Me.St, +c: L.Deed) -> L.Deed:
  L.Deed.pick(L.Is(L.Op.exp(o), n, x), L.Deed.marked(n, Opened(o, n, x)), c)

def third(+n: U32, +x: Me.St, e: Last(By(Ma.Op.goto_one{}, n, x, Others(n, x)))) -> Kinds(n, x):
  Inr{Inr{one(Ma.Op.goto_one{}, n, x, yes(L.Is(L.Op.exp(Ma.Op.goto_one{}), n, x), L.Deed.marked(n, Opened(Ma.Op.goto_one{}, n, x)), Others(n, x), others(n, x), e))}}

def second(+n: U32, +x: Me.St, h: Gc.Alt(Gc.And({L.Is(L.Op.exp(Ma.Op.jump_two{}), n, x) == True{} : Bool}, Last(L.Deed.marked(n, Opened(Ma.Op.jump_two{}, n, x)))), Last(By(Ma.Op.goto_one{}, n, x, Others(n, x))))) -> Kinds(n, x):
  match h:
    case Inl{a}: Inr{Inl{one(Ma.Op.jump_two{}, n, x, a)}}
    case Inr{e}: third(n, x, e)

def first(+n: U32, +x: Me.St, h: Gc.Alt(Gc.And({L.Is(L.Op.exp(Ma.Op.jump_one{}), n, x) == True{} : Bool}, Last(L.Deed.marked(n, Opened(Ma.Op.jump_one{}, n, x)))), Last(By(Ma.Op.jump_two{}, n, x, By(Ma.Op.goto_one{}, n, x, Others(n, x)))))) -> Kinds(n, x):
  match h:
    case Inl{a}: Inl{one(Ma.Op.jump_one{}, n, x, a)}
    case Inr{e}: second(n, x, choose(L.Is(L.Op.exp(Ma.Op.jump_two{}), n, x), L.Deed.marked(n, Opened(Ma.Op.jump_two{}, n, x)), By(Ma.Op.goto_one{}, n, x, Others(n, x)), e))

def op(+n: U32, +x: Me.St, e: Last(L.Deed.op(n, x))) -> Kinds(n, x):
  first(n, x, choose(L.Is(L.Op.exp(Ma.Op.jump_one{}), n, x), L.Deed.marked(n, Opened(Ma.Op.jump_one{}, n, x)), By(Ma.Op.jump_two{}, n, x, By(Ma.Op.goto_one{}, n, x, Others(n, x))), e))

def Seen(+n: U32, +x: Me.St) -> Data:
  Gc.And({L.Is(G.V(G.Fail()), n, L.From(L.Run(Pa.Pass(), n, x), x)) == False{} : Bool}, Kinds(n, Fetched(n, x)))

def ran(+n: U32, +x: Me.St, m: Maybe<&2, Me.St>, e: Last(L.Deed.ran(n, m))) -> Last(L.Deed.op(n, L.From(m, x))):
  match m:
    case None{}:
      is.not(Last(L.Deed.op(n, x)), L.Deed.plain{}, Unit{}, e)
    case Some{+y}:
      e

# FACT
def seen(+n: U32, +x: Me.St, e: Last(L.Deed.of(n, x))) -> Seen(n, x):
  then({L.Is(G.V(G.Fail()), n, L.From(L.Run(Pa.Pass(), n, x), x)) == False{} : Bool}, Last(L.Deed.ran(n, L.Does(L.Fetch.code(), n, x))), Kinds(n, Fetched(n, x)), no(L.Is(G.V(G.Fail()), n, L.From(L.Run(Pa.Pass(), n, x), x)), L.Deed.fails{}, L.Deed.ran(n, L.Does(L.Fetch.code(), n, x)), Unit{}, e), g => op(n, Fetched(n, x), ran(n, x, L.Does(L.Fetch.code(), n, x), g)))

# It is the return
# ----------------
# The other two jumps have another number in the word of the instruction, which no code sets behind the head of the turn.

def Long(+x: Me.St) -> Data:
  {List.length(&2, U32, C.St.vs(x)) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}

def len.of(e: Maybe<&2, Me.St>, +x: Me.St, h: T.Same(C.St.vs(x), e), +l: Long(x)) -> Long(L.From(e, x)):
  match e:
    case None{}:
      l
    case Some{Me.St{+ws, _}}:
      Equal.trans(Nat, List.length(&2, U32, ws), List.length(&2, U32, C.St.vs(x)), Nat.add(U32.to_nat(G.Vars()), 2n), h, l)

def len(+c: Sh.Code, +n: U32, +x: Me.St, +l: Long(x)) -> Long(L.From(L.Does(c, n, x), x)):
  len.of(L.Does(c, n, x), x, T.same(G.Group.slice(c), n, 0, 0, C.St.vs(x), C.St.bs(x)), l)

def keeps.of(e: Maybe<&2, Me.St>, +x: Me.St, +k: U32, h: @+ws: List<&2, U32> -> @+u: Mm.Buffers -> {e == Some{Me.St{ws, u}} : Maybe<&2, Me.St>} -> {Me.At(U32, ws, k, 0) == Me.At(U32, C.St.vs(x), k, 0) : Maybe<&2, U32>}) ->
  {Me.At(U32, C.St.vs(L.From(e, x)), k, 0) == Me.At(U32, C.St.vs(x), k, 0) : Maybe<&2, U32>}:
  match e h:
    case None{} _:
      {==}
    case Some{Me.St{+ws, +u}} g:
      g(ws)(u)({==})

# the variable k is the same after c
def keeps(+c: Sh.Code, +n: U32, +x: Me.St, +k: U32, +w: {Nm.Never(c, k) == True{} : Bool}) -> {Me.At(U32, C.St.vs(L.From(L.Does(c, n, x), x)), k, 0) == Me.At(U32, C.St.vs(x), k, 0) : Maybe<&2, U32>}:
  keeps.of(L.Does(c, n, x), x, k, +ws => +u => h => Nm.names(c, k, w)(n)(C.St.vs(x))(C.St.bs(x))(ws)(u)(h))

def ask.is(+e: Sh.Exp, +n: U32, +x: Me.St, +a: U32, +l: Long(x), h: {Me.Exp.eval(Ma.Lane.exp(~(b => i => G.Group.index(b, i)), e), n, C.St.vs(x), C.St.bs(x)) == Some{a} : Maybe<&2, U32>}) -> {L.Ask(e, n, x) == a : U32}:
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(Ma.Lane.exp(~(b => i => G.Group.index(b, i)), e), n, C.St.vs(x), C.St.bs(x)), Some{a}, h) : {L.Asked(Maybe.bind(&2, U32, Me.St, _, z => Some{Me.St{Me.With(U32, C.St.vs(x), G.T(), 0, z), C.St.bs(x)}})) == a : U32}
  Equal.cong(Maybe<&2, U32>, U32, z => Maybe.default(&2, U32, z, 0), Me.At(U32, Me.With(U32, C.St.vs(x), G.T(), 0, a), G.T(), 0), Some{a}, Le.with.same(C.St.vs(x), G.T(), 0, a, Le.there(C.St.vs(x), G.T(), T.room(C.St.vs(x), l), {==})))

def bit.true(b: Bool, h: {U32.is_ne(Me.Bit(b), 0) == True{} : Bool}) -> {b == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      h

# the question e, whose value is the bit b, has the answer yes
def is.true(+e: Sh.Exp, +n: U32, +x: Me.St, +b: Bool, +l: Long(x), +v: {Me.Exp.eval(Ma.Lane.exp(~(b => i => G.Group.index(b, i)), e), n, C.St.vs(x), C.St.bs(x)) == Some{Me.Bit(b)} : Maybe<&2, U32>}, h: {L.Is(e, n, x) == True{} : Bool}) -> {b == True{} : Bool}:
  bit.true(b, (%ask.is(e, n, x, Me.Bit(b), l, v) : {U32.is_ne(_, 0) == True{} : Bool}; h))

def D(+x: Me.St, +i: U32) -> U32:
  T.D(C.St.vs(x), i)

def has(+x: Me.St, +i: U32, +l: Long(x), +ok: Le.Yes(Le.Ok(i))) -> L.Var(x, i, D(x, i)):
  T.held(C.St.vs(x), i, T.room(C.St.vs(x), l), ok)

def eq.val(+a: Sh.Exp, +k: U32, +n: U32, +x: Me.St, +y: U32, h: {Me.Exp.eval(a, n, C.St.vs(x), C.St.bs(x)) == Some{y} : Maybe<&2, U32>}) -> {Me.Exp.eval(Ma.Eq(a, G.K(k)), n, C.St.vs(x), C.St.bs(x)) == Some{Me.Bit(U32.is_eq(y, k))} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(a, n, C.St.vs(x), C.St.bs(x)), Some{y}, h) : {Maybe.bind(&2, U32, U32, _, z => Me.Bin.eval(Sh.Bin.eq{}, z, k)) == Some{Me.Bit(U32.is_eq(y, k))} : Maybe<&2, U32>}
  {==}

def and.val(+a: Sh.Exp, +b: Sh.Exp, +n: U32, +x: Me.St, +p: Bool, +q: Bool, ha: {Me.Exp.eval(a, n, C.St.vs(x), C.St.bs(x)) == Some{Me.Bit(p)} : Maybe<&2, U32>}, hb: {Me.Exp.eval(b, n, C.St.vs(x), C.St.bs(x)) == Some{Me.Bit(q)} : Maybe<&2, U32>}) -> {Me.Exp.eval(Ma.And(a, b), n, C.St.vs(x), C.St.bs(x)) == Some{Me.Bit(Bool.and(p, q))} : Maybe<&2, U32>}:
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(a, n, C.St.vs(x), C.St.bs(x)), Some{Me.Bit(p)}, ha) : {Maybe.bind(&2, U32, U32, _, y => Maybe.bind(&2, U32, U32, Me.Exp.eval(b, n, C.St.vs(x), C.St.bs(x)), z => Me.Bin.eval(Sh.Bin.and{}, y, z))) == Some{Me.Bit(Bool.and(p, q))} : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(b, n, C.St.vs(x), C.St.bs(x)), Some{Me.Bit(q)}, hb) : {Maybe.bind(&2, U32, U32, _, z => Me.Bin.eval(Sh.Bin.and{}, Me.Bit(p), z)) == Some{Me.Bit(Bool.and(p, q))} : Maybe<&2, U32>}
  Nr.both(p, q)

# the word of the instruction, without the bit that says whether the function is known
def op.is(+o: Ma.Op, +n: U32, +x: Me.St, +l: Long(x), h: {L.Is(L.Op.exp(o), n, x) == True{} : Bool}) -> {U32.is_eq(U32.and(D(x, Ma.Code()), 127), Ma.Op.number(o)) == True{} : Bool}:
  +c = D(x, Ma.Code())
  +hc = {has(x, Ma.Code(), l, {==}) : L.Var(x, Ma.Code(), c)}
  +v = {(%Equal.sym(Maybe<&2, U32>, Me.At(U32, C.St.vs(x), Ma.Code(), 0), Some{c}, hc) : {Maybe.bind(&2, U32, U32, _, z => Me.Bin.eval(Sh.Bin.and{}, z, 127)) == Some{U32.and(c, 127)} : Maybe<&2, U32>}; {==}) : {Me.Exp.eval(Ma.And(G.V(Ma.Code()), G.K(127)), n, C.St.vs(x), C.St.bs(x)) == Some{U32.and(c, 127)} : Maybe<&2, U32>}}
  is.true(L.Op.exp(o), n, x, U32.is_eq(U32.and(c, 127), Ma.Op.number(o)), l, eq.val(Ma.And(G.V(Ma.Code()), G.K(127)), Ma.Op.number(o), n, x, U32.and(c, 127), v), h)

def bottoms(+n: U32, +x: Me.St, +l: Long(x), h: {L.Is(Bottoms(), n, x) == True{} : Bool}) -> Gc.And({U32.is_eq(D(x, Ma.Code()), Ma.Op.number(Ma.Op.goto_one{})) == True{} : Bool}, {U32.is_eq(D(x, G.KL()), G.Bottom.bytes()) == True{} : Bool}):
  +c = D(x, Ma.Code())
  +a = D(x, G.KL())
  +p = U32.is_eq(c, Ma.Op.number(Ma.Op.goto_one{}))
  +q = U32.is_eq(a, G.Bottom.bytes())
  both(p, q, is.true(Bottoms(), n, x, Bool.and(p, q), l, and.val(G.Op.is(Ma.Op.goto_one{}), Ma.Eq(G.V(G.KL()), G.K(G.Bottom.bytes())), n, x, p, q,
    eq.val(G.V(Ma.Code()), Ma.Op.number(Ma.Op.goto_one{}), n, x, c, has(x, Ma.Code(), l, {==})), eq.val(G.V(G.KL()), G.Bottom.bytes(), n, x, a, has(x, G.KL(), l, {==}))), h))

def the.bottoms(+n: U32, +x: Me.St, h: Marked.says(n, x)) -> {L.Is(Bottoms(), n, Keyed(n, x)) == True{} : Bool}:
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{b, _}}}}}}:
      b

# the word of the instruction after the operation o and the keys
def code.same(+o: Ma.Op, +n: U32, +x: Me.St, +w: {Nm.Never(G.Group.op(o), Ma.Code()) == True{} : Bool}) -> {D(Keyed(n, Opened(o, n, x)), Ma.Code()) == D(x, Ma.Code()) : U32}:
  Equal.cong(Maybe<&2, U32>, U32, z => Maybe.default(&2, U32, z, 0), Me.At(U32, C.St.vs(Keyed(n, Opened(o, n, x))), Ma.Code(), 0), Me.At(U32, C.St.vs(x), Ma.Code(), 0),
    Equal.trans(Maybe<&2, U32>, Me.At(U32, C.St.vs(Keyed(n, Opened(o, n, x))), Ma.Code(), 0), Me.At(U32, C.St.vs(Opened(o, n, x)), Ma.Code(), 0), Me.At(U32, C.St.vs(x), Ma.Code(), 0), keeps(L.Keys.code(), n, Opened(o, n, x), Ma.Code(), {==}), keeps(G.Group.op(o), n, x, Ma.Code(), w)))

def clash(-A: Data, +o: Ma.Op, +n: U32, +x: Me.St, +w: {Nm.Never(G.Group.op(o), Ma.Code()) == True{} : Bool}, +far: {U32.is_eq(U32.and(Ma.Op.number(Ma.Op.goto_one{}), 127), Ma.Op.number(o)) == False{} : Bool},
  h: {U32.is_eq(U32.and(D(x, Ma.Code()), 127), Ma.Op.number(o)) == True{} : Bool}, g: Gc.And({U32.is_eq(D(Keyed(n, Opened(o, n, x)), Ma.Code()), Ma.Op.number(Ma.Op.goto_one{})) == True{} : Bool}, {U32.is_eq(D(Keyed(n, Opened(o, n, x)), G.KL()), G.Bottom.bytes()) == True{} : Bool})) -> A:
  match g:
    case Tuple{b, _}:
      +e = {Equal.trans(U32, D(x, Ma.Code()), D(Keyed(n, Opened(o, n, x)), Ma.Code()), Ma.Op.number(Ma.Op.goto_one{}), Equal.sym(U32, D(Keyed(n, Opened(o, n, x)), Ma.Code()), D(x, Ma.Code()), code.same(o, n, x, w)), Q.eq.of(D(Keyed(n, Opened(o, n, x)), Ma.Code()), Ma.Op.number(Ma.Op.goto_one{}), b)) : {D(x, Ma.Code()) == Ma.Op.number(Ma.Op.goto_one{}) : U32}}
      K.ff(A, (%far : {_ == True{} : Bool}; %e : {U32.is_eq(U32.and(_, 127), Ma.Op.number(o)) == True{} : Bool}; h))

def other(-A: Data, +o: Ma.Op, +n: U32, +x: Me.St, +l: Long(x), +w: {Nm.Never(G.Group.op(o), Ma.Code()) == True{} : Bool}, +far: {U32.is_eq(U32.and(Ma.Op.number(Ma.Op.goto_one{}), 127), Ma.Op.number(o)) == False{} : Bool}, h: Op.says(o, n, x)) -> A:
  match h:
    case Tuple{a, b}:
      clash(A, o, n, x, w, far, op.is(o, n, x, l, a), bottoms(n, Keyed(n, Opened(o, n, x)), len(L.Keys.code(), n, Opened(o, n, x), len(G.Group.op(o), n, x, l)), the.bottoms(n, Opened(o, n, x), b)))

def goto(+n: U32, +x: Me.St, +l: Long(x), h: Kinds(n, x)) -> Op.says(Ma.Op.goto_one{}, n, x):
  match h:
    case Inl{a}:
      other(Op.says(Ma.Op.goto_one{}, n, x), Ma.Op.jump_one{}, n, x, l, {==}, {==}, a)
    case Inr{Inl{a}}:
      other(Op.says(Ma.Op.goto_one{}, n, x), Ma.Op.jump_two{}, n, x, l, {==}, {==}, a)
    case Inr{Inr{a}}:
      a

# FACT: the instruction is the return, and all that Op.says tells of it
def returns(+n: U32, +x: Me.St, +l: Long(x), e: Last(L.Deed.of(n, x))) -> Gc.And({L.Is(G.V(G.Fail()), n, L.From(L.Run(Pa.Pass(), n, x), x)) == False{} : Bool}, Op.says(Ma.Op.goto_one{}, n, Fetched(n, x))):
  then({L.Is(G.V(G.Fail()), n, L.From(L.Run(Pa.Pass(), n, x), x)) == False{} : Bool}, Kinds(n, Fetched(n, x)), Op.says(Ma.Op.goto_one{}, n, Fetched(n, x)), seen(n, x, e), k => goto(n, Fetched(n, x), len(L.Fetch.code(), n, x, l), k))
