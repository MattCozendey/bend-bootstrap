# A turn that gives a value to the frame of an offer: the phase of the last entry is 1
# ====================================================================================
#
# For Own.law of ./lanes_joins_law.bend. L.Deed.of of ./lanes_lane.bend asks for the phase after the head of the turn, the mark and the keys, and none of the three sets it.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/lens.bend as Le
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/names.bend as Na
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/proofs/sizes.bend as Sz
import ../../Machine/proofs/together_step.bend as Ts
import ../../Machine/proofs/width.bend as Wd
import ./lanes_enter_way.bend as En
import ./lanes_lane.bend as Lane
import ./lanes_end_facts.bend as Ef

# The states of one turn
# ----------------------

# y has as many variables as x, and its phase
def Alike(+x: Me.St, +y: Me.St) -> Data:
  Gc.And({List.length(&2, U32, C.St.vs(y)) == List.length(&2, U32, C.St.vs(x)) : Nat}, {Me.At(U32, C.St.vs(y), G.Phase(), 0) == Me.At(U32, C.St.vs(x), G.Phase(), 0) : Maybe<&2, U32>})

def both(+x: Me.St, +y: Me.St, +z: Me.St, a: Alike(x, y), b: Alike(y, z)) -> Alike(x, z):
  match a b:
    case Tuple{a1, a2} Tuple{b1, b2}:
      (Equal.trans(Nat, List.length(&2, U32, C.St.vs(z)), List.length(&2, U32, C.St.vs(y)), List.length(&2, U32, C.St.vs(x)), b1, a1),
        Equal.trans(Maybe<&2, U32>, Me.At(U32, C.St.vs(z), G.Phase(), 0), Me.At(U32, C.St.vs(y), G.Phase(), 0), Me.At(U32, C.St.vs(x), G.Phase(), 0), b2, a2))

def alike.if(m: Maybe<&2, Me.St>, +c: Sh.Code, +n: U32, x: Me.St, +w: {Sz.Plain(c) == True{} : Bool}, +nv: {Na.Never(c, G.Phase()) == True{} : Bool}, +e: {Lane.Does(c, n, x) == m : Maybe<&2, Me.St>}) -> Alike(x, Lane.From(m, x)):
  match m x e:
    case None{} Me.St{+vs, +bs} _:
      ({==}, {==})
    case Some{Me.St{+us, +ds}} Me.St{+vs, +bs} +e1:
      +a = {Le.lens(c, w)(n)(vs)(bs)(us)(ds)(e1) : {List.length(&2, U32, us) == List.length(&2, U32, vs) : Nat}}
      +b = {Na.names(c, G.Phase(), nv)(n)(vs)(bs)(us)(ds)(e1) : {Me.At(U32, us, G.Phase(), 0) == Me.At(U32, vs, G.Phase(), 0) : Maybe<&2, U32>}}
      (a, b)

def alike(+c: Sh.Code, +n: U32, +x: Me.St, +w: {Sz.Plain(c) == True{} : Bool}, +nv: {Na.Never(c, G.Phase()) == True{} : Bool}) -> Alike(x, Lane.From(Lane.Does(c, n, x), x)):
  alike.if(Lane.Does(c, n, x), c, n, x, w, nv, {==})

# The question
# ------------

def Asks() -> Sh.Exp:
  Ma.Eq(G.V(G.Phase()), G.K(1))

def bit.is(q: Bool, h: {U32.is_ne(Me.Bit(q), 0) == True{} : Bool}) -> {q == True{} : Bool}:
  match q:
    case True{}:
      {==}
    case False{}:
      h

def one.of(+y: U32, h: {U32.is_ne(Me.Bit(U32.is_eq(y, 1)), 0) == True{} : Bool}) -> {y == 1 : U32}:
  No.eq.of(y, 1, bit.is(U32.is_eq(y, 1), h))

def one.has(+n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +r: L.Room(vs), +h: {Lane.Is(Asks(), n, Me.St{vs, bs}) == True{} : Bool}, x: Hp.Ex(U32, y => Ef.Has(vs, G.Phase(), y))) -> Ef.Has(vs, G.Phase(), 1):
  match x:
    case (+y, +hy):
      +a = {Me.Bit(U32.is_eq(y, 1)) : U32}
      +ev = {Wd.op(Sh.Bin.eq{}, G.V(G.Phase()), G.K(1), n, vs, bs, y, 1, a, hy, {==}, {==}) : {V.Num(Asks(), n, vs, bs) == Some{a} : Maybe<&2, U32>}}
      %one.of(y, (%En.value(Asks(), n, vs, bs, a, r, ev) : {U32.is_ne(_, 0) == True{} : Bool}; h)) : Ef.Has(vs, G.Phase(), _)
      hy

def one(+n: U32, x: Me.St, +en: Le.Enough(C.St.vs(x)), +h: {Lane.Is(Asks(), n, x) == True{} : Bool}) -> Ef.Has(C.St.vs(x), G.Phase(), 1):
  match x en h:
    case Me.St{+vs, +bs} +en +h:
      +r = {Le.room(vs, en) : L.Room(vs)}
      one.has(n, vs, bs, r, h, Ts.some.of(Me.At(U32, vs, G.Phase(), 0), L.there(vs, G.Phase(), r, {==})))

def back(+x: Me.St, +y: Me.St, +n: U32, +en: Le.Enough(C.St.vs(x)), +h: {Lane.Is(Asks(), n, y) == True{} : Bool}, a: Alike(x, y)) -> Ef.Has(C.St.vs(x), G.Phase(), 1):
  match a:
    case (+a, +b):
      Equal.trans(Maybe<&2, U32>, Me.At(U32, C.St.vs(x), G.Phase(), 0), Me.At(U32, C.St.vs(y), G.Phase(), 0), Some{1}, Equal.sym(Maybe<&2, U32>, Me.At(U32, C.St.vs(y), G.Phase(), 0), Me.At(U32, C.St.vs(x), G.Phase(), 0), b),
        one(n, y, (%Equal.sym(Nat, List.length(&2, U32, C.St.vs(y)), List.length(&2, U32, C.St.vs(x)), a) : {Nat.is_le(U32.to_nat(G.Vars()), _) == True{} : Bool}; en), h))

# The kinds
# ---------

def Is.joins(d: Lane.Deed) -> Bool:
  match d:
    case Lane.Deed.joins{}:
      True{}
    case _:
      False{}

# f holds when the kind is this one
def Says(d: Lane.Deed, f: Data) -> Data:
  Gc.Alt({Is.joins(d) == False{} : Bool}, f)

def pick(b: Bool, +a: Lane.Deed, +c: Lane.Deed, -f: Data, h: {b == True{} : Bool} -> Says(a, f), g: Says(c, f)) -> Says(Lane.Deed.pick(b, a, c), f):
  match b:
    case True{}:
      h({==})
    case False{}:
      g

def no(-d: Lane.Deed, -f: Data, e: {Is.joins(d) == False{} : Bool}) -> Says(d, f):
  Inl{e}

def Fact(+x: Me.St) -> Data:
  Ef.Has(C.St.vs(x), G.Phase(), 1)

# x: with the keys; y: after Before
def frame(+x0: Me.St, +n: U32, +x: Me.St, +y: Me.St, +en: Le.Enough(C.St.vs(x0)), +a: Alike(x0, x)) -> Says(Lane.Deed.frame(n, x, y), Fact(x0)):
  pick(Lane.Is(G.Op.is(Ma.Op.goto_one{}), n, x) && Lane.Is(Ma.Eq(Sh.Exp.at{1, Ma.Shr(G.V(G.KL()), 2)}, Ma.X()), n, x), Lane.Deed.pick(Lane.Is(G.V(G.Join()), n, x), Lane.Deed.skips{}, Lane.Deed.pick(Lane.Is(Ma.Eq(G.V(G.KL()), G.V(G.Watch())), n, x), Lane.Deed.pick(Lane.Is(Asks(), n, x), Lane.Deed.joins{}, Lane.Deed.pick(Lane.Is(Ma.Eq(G.V(G.Phase()), G.K(3)), n, x), Lane.Deed.pick(Lane.Is(G.Rec(G.M(G.K(G.At.own())), Ma.Add(G.K(6), G.V(G.Bank()))), n, x), Lane.Deed.adopts{}, Lane.Deed.says{}), Lane.Deed.pops{})), Lane.Deed.calls{})), Lane.Deed.pick(Lane.Is(G.V(G.Join()), n, x), Lane.Deed.pick(Lane.Is(G.V(G.Stage()), n, y), Lane.Deed.parks{}, Lane.Deed.pick(Lane.Is(Lane.Doing.exp(4), n, y), Lane.Deed.leaves{}, Lane.Deed.pick(Lane.Is(G.V(G.Taken()), n, y), Lane.Deed.gets{}, Lane.Deed.beside{}))), Lane.Deed.notes{}), Fact(x0), _ => pick(Lane.Is(G.V(G.Join()), n, x), Lane.Deed.skips{}, Lane.Deed.pick(Lane.Is(Ma.Eq(G.V(G.KL()), G.V(G.Watch())), n, x), Lane.Deed.pick(Lane.Is(Asks(), n, x), Lane.Deed.joins{}, Lane.Deed.pick(Lane.Is(Ma.Eq(G.V(G.Phase()), G.K(3)), n, x), Lane.Deed.pick(Lane.Is(G.Rec(G.M(G.K(G.At.own())), Ma.Add(G.K(6), G.V(G.Bank()))), n, x), Lane.Deed.adopts{}, Lane.Deed.says{}), Lane.Deed.pops{})), Lane.Deed.calls{}), Fact(x0), _ => no(Lane.Deed.skips{}, Fact(x0), {==}), pick(Lane.Is(Ma.Eq(G.V(G.KL()), G.V(G.Watch())), n, x), Lane.Deed.pick(Lane.Is(Asks(), n, x), Lane.Deed.joins{}, Lane.Deed.pick(Lane.Is(Ma.Eq(G.V(G.Phase()), G.K(3)), n, x), Lane.Deed.pick(Lane.Is(G.Rec(G.M(G.K(G.At.own())), Ma.Add(G.K(6), G.V(G.Bank()))), n, x), Lane.Deed.adopts{}, Lane.Deed.says{}), Lane.Deed.pops{})), Lane.Deed.calls{}, Fact(x0), _ => pick(Lane.Is(Asks(), n, x), Lane.Deed.joins{}, Lane.Deed.pick(Lane.Is(Ma.Eq(G.V(G.Phase()), G.K(3)), n, x), Lane.Deed.pick(Lane.Is(G.Rec(G.M(G.K(G.At.own())), Ma.Add(G.K(6), G.V(G.Bank()))), n, x), Lane.Deed.adopts{}, Lane.Deed.says{}), Lane.Deed.pops{}), Fact(x0), h => Inr{back(x0, x, n, en, h, a)}, pick(Lane.Is(Ma.Eq(G.V(G.Phase()), G.K(3)), n, x), Lane.Deed.pick(Lane.Is(G.Rec(G.M(G.K(G.At.own())), Ma.Add(G.K(6), G.V(G.Bank()))), n, x), Lane.Deed.adopts{}, Lane.Deed.says{}), Lane.Deed.pops{}, Fact(x0), _ => pick(Lane.Is(G.Rec(G.M(G.K(G.At.own())), Ma.Add(G.K(6), G.V(G.Bank()))), n, x), Lane.Deed.adopts{}, Lane.Deed.says{}, Fact(x0), _ => no(Lane.Deed.adopts{}, Fact(x0), {==}), no(Lane.Deed.says{}, Fact(x0), {==})), no(Lane.Deed.pops{}, Fact(x0), {==}))), no(Lane.Deed.calls{}, Fact(x0), {==}))), pick(Lane.Is(G.V(G.Join()), n, x), Lane.Deed.pick(Lane.Is(G.V(G.Stage()), n, y), Lane.Deed.parks{}, Lane.Deed.pick(Lane.Is(Lane.Doing.exp(4), n, y), Lane.Deed.leaves{}, Lane.Deed.pick(Lane.Is(G.V(G.Taken()), n, y), Lane.Deed.gets{}, Lane.Deed.beside{}))), Lane.Deed.notes{}, Fact(x0), _ => pick(Lane.Is(G.V(G.Stage()), n, y), Lane.Deed.parks{}, Lane.Deed.pick(Lane.Is(Lane.Doing.exp(4), n, y), Lane.Deed.leaves{}, Lane.Deed.pick(Lane.Is(G.V(G.Taken()), n, y), Lane.Deed.gets{}, Lane.Deed.beside{})), Fact(x0), _ => no(Lane.Deed.parks{}, Fact(x0), {==}), pick(Lane.Is(Lane.Doing.exp(4), n, y), Lane.Deed.leaves{}, Lane.Deed.pick(Lane.Is(G.V(G.Taken()), n, y), Lane.Deed.gets{}, Lane.Deed.beside{}), Fact(x0), _ => no(Lane.Deed.leaves{}, Fact(x0), {==}), pick(Lane.Is(G.V(G.Taken()), n, y), Lane.Deed.gets{}, Lane.Deed.beside{}, Fact(x0), _ => no(Lane.Deed.gets{}, Fact(x0), {==}), no(Lane.Deed.beside{}, Fact(x0), {==})))), no(Lane.Deed.notes{}, Fact(x0), {==})))

def jump(+x0: Me.St, +n: U32, +x: Me.St, +y: Me.St, +en: Le.Enough(C.St.vs(x0)), +a: Alike(x0, x)) -> Says(Lane.Deed.jump(n, x, y), Fact(x0)):
  pick(Lane.Is(Ma.And(G.Op.is(Ma.Op.goto_one{}), Ma.Eq(Ma.XH(), G.K(1920))), n, x), Lane.Deed.collected{}, Lane.Deed.pick(Lane.Is(Ma.And(G.Op.is(Ma.Op.goto_one{}), Ma.Eq(G.V(G.KL()), G.K(G.Bottom.bytes()))), n, x) && Lane.Is(Ma.Eq(Sh.Exp.at{1, G.K(U32.shrn(G.Bottom.bytes(), 2n))}, Ma.X()), n, x), Lane.Deed.last{}, Lane.Deed.pick(Lane.Is(G.IsFrame(G.V(G.KH())), n, x), Lane.Deed.frame(n, x, y), Lane.Deed.calls{})), Fact(x0), _ => no(Lane.Deed.collected{}, Fact(x0), {==}), pick(Lane.Is(Ma.And(G.Op.is(Ma.Op.goto_one{}), Ma.Eq(G.V(G.KL()), G.K(G.Bottom.bytes()))), n, x) && Lane.Is(Ma.Eq(Sh.Exp.at{1, G.K(U32.shrn(G.Bottom.bytes(), 2n))}, Ma.X()), n, x), Lane.Deed.last{}, Lane.Deed.pick(Lane.Is(G.IsFrame(G.V(G.KH())), n, x), Lane.Deed.frame(n, x, y), Lane.Deed.calls{}), Fact(x0), _ => no(Lane.Deed.last{}, Fact(x0), {==}), pick(Lane.Is(G.IsFrame(G.V(G.KH())), n, x), Lane.Deed.frame(n, x, y), Lane.Deed.calls{}, Fact(x0), _ => frame(x0, n, x, y, en, a), no(Lane.Deed.calls{}, Fact(x0), {==}))))

def after(+x0: Me.St, +n: U32, +x: Me.St, +y: Me.St, +en: Le.Enough(C.St.vs(x0)), +a: Alike(x0, x), +z: Me.St) -> Says(Lane.Deed.after(n, x, y, z), Fact(x0)):
  +on = Lane.Is(Ma.And(Ma.Ne(G.V(G.Goes()), G.K(0)), Ma.Eq(G.Changed(), G.K(0))), n, z)
  pick(on && Lane.Is(G.Due(), n, z), Lane.Deed.halts{}, Lane.Deed.pick(on && Lane.Is(G.Soon(), n, z), Lane.Deed.pick(Lane.Is(G.Bare(), n, z), Lane.Deed.wants{}, Lane.Deed.shows{}), Lane.Deed.pick(Lane.Is(Ma.Eq(G.V(G.Stage()), G.K(12)), n, y), Lane.Deed.learns{}, Lane.Deed.pick(Lane.Is(G.V(G.Late.var()), n, x) && Bool.not(Lane.Is(G.V(G.Late.var()), n, y)), Lane.Deed.lates{}, Lane.Deed.jump(n, x, y)))), Fact(x0), _ => no(Lane.Deed.halts{}, Fact(x0), {==}), pick(on && Lane.Is(G.Soon(), n, z), Lane.Deed.pick(Lane.Is(G.Bare(), n, z), Lane.Deed.wants{}, Lane.Deed.shows{}), Lane.Deed.pick(Lane.Is(Ma.Eq(G.V(G.Stage()), G.K(12)), n, y), Lane.Deed.learns{}, Lane.Deed.pick(Lane.Is(G.V(G.Late.var()), n, x) && Bool.not(Lane.Is(G.V(G.Late.var()), n, y)), Lane.Deed.lates{}, Lane.Deed.jump(n, x, y))), Fact(x0), _ => pick(Lane.Is(G.Bare(), n, z), Lane.Deed.wants{}, Lane.Deed.shows{}, Fact(x0), _ => no(Lane.Deed.wants{}, Fact(x0), {==}), no(Lane.Deed.shows{}, Fact(x0), {==})), pick(Lane.Is(Ma.Eq(G.V(G.Stage()), G.K(12)), n, y), Lane.Deed.learns{}, Lane.Deed.pick(Lane.Is(G.V(G.Late.var()), n, x) && Bool.not(Lane.Is(G.V(G.Late.var()), n, y)), Lane.Deed.lates{}, Lane.Deed.jump(n, x, y)), Fact(x0), _ => no(Lane.Deed.learns{}, Fact(x0), {==}), pick(Lane.Is(G.V(G.Late.var()), n, x) && Bool.not(Lane.Is(G.V(G.Late.var()), n, y)), Lane.Deed.lates{}, Lane.Deed.jump(n, x, y), Fact(x0), _ => no(Lane.Deed.lates{}, Fact(x0), {==}), jump(x0, n, x, y, en, a)))))

def jumps(+x0: Me.St, +n: U32, +x: Me.St, +en: Le.Enough(C.St.vs(x0)), +a: Alike(x0, x)) -> Says(Lane.Deed.jumps(n, x), Fact(x0)):
  +k = Lane.From(Lane.Does(Lane.Keys.code(), n, x), x)
  +y = Lane.From(Lane.Does(Lane.Before.code(), n, x), x)
  pick(Lane.Is(G.Safe(), n, x), Lane.Deed.keyed(n, k, y), Lane.Deed.inner{}, Fact(x0), _ => after(x0, n, k, y, en, both(x0, x, k, a, alike(Lane.Keys.code(), n, x, {==}, {==})), Lane.From(Lane.Does(Lane.Op.code(), n, y), y)), no(Lane.Deed.inner{}, Fact(x0), {==}))

def marked(+x0: Me.St, +n: U32, +x: Me.St, +en: Le.Enough(C.St.vs(x0)), +a: Alike(x0, x)) -> Says(Lane.Deed.marked(n, x), Fact(x0)):
  pick(Lane.Is(G.V(G.Goes()), n, x), Lane.Deed.jumps(n, x), Lane.Deed.plain{}, Fact(x0), _ => jumps(x0, n, x, en, a), no(Lane.Deed.plain{}, Fact(x0), {==}))

def op(+x0: Me.St, +n: U32, +x: Me.St, +en: Le.Enough(C.St.vs(x0)), +a: Alike(x0, x)) -> Says(Lane.Deed.op(n, x), Fact(x0)):
  pick(Lane.Is(Lane.Op.exp(Ma.Op.jump_one{}), n, x), Lane.Deed.marked(n, Lane.From(Lane.Does(G.Group.op(Ma.Op.jump_one{}), n, x), x)), Lane.Deed.pick(Lane.Is(Lane.Op.exp(Ma.Op.jump_two{}), n, x), Lane.Deed.marked(n, Lane.From(Lane.Does(G.Group.op(Ma.Op.jump_two{}), n, x), x)), Lane.Deed.pick(Lane.Is(Lane.Op.exp(Ma.Op.goto_one{}), n, x), Lane.Deed.marked(n, Lane.From(Lane.Does(G.Group.op(Ma.Op.goto_one{}), n, x), x)), Lane.Deed.pick(Lane.Is(Lane.Op.exp(Ma.Op.new{}), n, x) && Lane.Is(G.IsFrame(Ma.YH()), n, x), Lane.Deed.pushes{}, Lane.Deed.pick(Lane.Is(Lane.Op.exp(Ma.Op.go{}), n, x) && Lane.Is(Ma.Shr(G.V(Ma.Code()), 7), n, x), Lane.Deed.bulk{}, Lane.Deed.pick(Lane.Is(Lane.Op.exp(Ma.Op.flat_get{}), n, x) || Lane.Is(Lane.Op.exp(Ma.Op.flat_set{}), n, x), Lane.Deed.arrays{}, Lane.Deed.pick(Lane.Is(Lane.Op.exp(Ma.Op.host{}), n, x), Lane.Deed.pick(Lane.Is(Ma.And(Ma.Eq(G.V(G.Me()), G.K(0)), Ma.And(Ma.Eq(G.V(Ma.PD()), G.K(5)), Ma.Ne(G.M(G.K(G.At.ground())), G.K(0)))), n, x), Lane.Deed.again{}, Lane.Deed.asks{}), Lane.Deed.pick(Lane.Is(Lane.Op.exp(Ma.Op.return{}), n, x), Lane.Deed.returns{}, Lane.Deed.plain{}))))))), Fact(x0), _ => marked(x0, n, Lane.From(Lane.Does(G.Group.op(Ma.Op.jump_one{}), n, x), x), en, both(x0, x, Lane.From(Lane.Does(G.Group.op(Ma.Op.jump_one{}), n, x), x), a, alike(G.Group.op(Ma.Op.jump_one{}), n, x, {==}, {==}))), pick(Lane.Is(Lane.Op.exp(Ma.Op.jump_two{}), n, x), Lane.Deed.marked(n, Lane.From(Lane.Does(G.Group.op(Ma.Op.jump_two{}), n, x), x)), Lane.Deed.pick(Lane.Is(Lane.Op.exp(Ma.Op.goto_one{}), n, x), Lane.Deed.marked(n, Lane.From(Lane.Does(G.Group.op(Ma.Op.goto_one{}), n, x), x)), Lane.Deed.pick(Lane.Is(Lane.Op.exp(Ma.Op.new{}), n, x) && Lane.Is(G.IsFrame(Ma.YH()), n, x), Lane.Deed.pushes{}, Lane.Deed.pick(Lane.Is(Lane.Op.exp(Ma.Op.go{}), n, x) && Lane.Is(Ma.Shr(G.V(Ma.Code()), 7), n, x), Lane.Deed.bulk{}, Lane.Deed.pick(Lane.Is(Lane.Op.exp(Ma.Op.flat_get{}), n, x) || Lane.Is(Lane.Op.exp(Ma.Op.flat_set{}), n, x), Lane.Deed.arrays{}, Lane.Deed.pick(Lane.Is(Lane.Op.exp(Ma.Op.host{}), n, x), Lane.Deed.pick(Lane.Is(Ma.And(Ma.Eq(G.V(G.Me()), G.K(0)), Ma.And(Ma.Eq(G.V(Ma.PD()), G.K(5)), Ma.Ne(G.M(G.K(G.At.ground())), G.K(0)))), n, x), Lane.Deed.again{}, Lane.Deed.asks{}), Lane.Deed.pick(Lane.Is(Lane.Op.exp(Ma.Op.return{}), n, x), Lane.Deed.returns{}, Lane.Deed.plain{})))))), Fact(x0), _ => marked(x0, n, Lane.From(Lane.Does(G.Group.op(Ma.Op.jump_two{}), n, x), x), en, both(x0, x, Lane.From(Lane.Does(G.Group.op(Ma.Op.jump_two{}), n, x), x), a, alike(G.Group.op(Ma.Op.jump_two{}), n, x, {==}, {==}))), pick(Lane.Is(Lane.Op.exp(Ma.Op.goto_one{}), n, x), Lane.Deed.marked(n, Lane.From(Lane.Does(G.Group.op(Ma.Op.goto_one{}), n, x), x)), Lane.Deed.pick(Lane.Is(Lane.Op.exp(Ma.Op.new{}), n, x) && Lane.Is(G.IsFrame(Ma.YH()), n, x), Lane.Deed.pushes{}, Lane.Deed.pick(Lane.Is(Lane.Op.exp(Ma.Op.go{}), n, x) && Lane.Is(Ma.Shr(G.V(Ma.Code()), 7), n, x), Lane.Deed.bulk{}, Lane.Deed.pick(Lane.Is(Lane.Op.exp(Ma.Op.flat_get{}), n, x) || Lane.Is(Lane.Op.exp(Ma.Op.flat_set{}), n, x), Lane.Deed.arrays{}, Lane.Deed.pick(Lane.Is(Lane.Op.exp(Ma.Op.host{}), n, x), Lane.Deed.pick(Lane.Is(Ma.And(Ma.Eq(G.V(G.Me()), G.K(0)), Ma.And(Ma.Eq(G.V(Ma.PD()), G.K(5)), Ma.Ne(G.M(G.K(G.At.ground())), G.K(0)))), n, x), Lane.Deed.again{}, Lane.Deed.asks{}), Lane.Deed.pick(Lane.Is(Lane.Op.exp(Ma.Op.return{}), n, x), Lane.Deed.returns{}, Lane.Deed.plain{}))))), Fact(x0), _ => marked(x0, n, Lane.From(Lane.Does(G.Group.op(Ma.Op.goto_one{}), n, x), x), en, both(x0, x, Lane.From(Lane.Does(G.Group.op(Ma.Op.goto_one{}), n, x), x), a, alike(G.Group.op(Ma.Op.goto_one{}), n, x, {==}, {==}))), pick(Lane.Is(Lane.Op.exp(Ma.Op.new{}), n, x) && Lane.Is(G.IsFrame(Ma.YH()), n, x), Lane.Deed.pushes{}, Lane.Deed.pick(Lane.Is(Lane.Op.exp(Ma.Op.go{}), n, x) && Lane.Is(Ma.Shr(G.V(Ma.Code()), 7), n, x), Lane.Deed.bulk{}, Lane.Deed.pick(Lane.Is(Lane.Op.exp(Ma.Op.flat_get{}), n, x) || Lane.Is(Lane.Op.exp(Ma.Op.flat_set{}), n, x), Lane.Deed.arrays{}, Lane.Deed.pick(Lane.Is(Lane.Op.exp(Ma.Op.host{}), n, x), Lane.Deed.pick(Lane.Is(Ma.And(Ma.Eq(G.V(G.Me()), G.K(0)), Ma.And(Ma.Eq(G.V(Ma.PD()), G.K(5)), Ma.Ne(G.M(G.K(G.At.ground())), G.K(0)))), n, x), Lane.Deed.again{}, Lane.Deed.asks{}), Lane.Deed.pick(Lane.Is(Lane.Op.exp(Ma.Op.return{}), n, x), Lane.Deed.returns{}, Lane.Deed.plain{})))), Fact(x0), _ => no(Lane.Deed.pushes{}, Fact(x0), {==}), pick(Lane.Is(Lane.Op.exp(Ma.Op.go{}), n, x) && Lane.Is(Ma.Shr(G.V(Ma.Code()), 7), n, x), Lane.Deed.bulk{}, Lane.Deed.pick(Lane.Is(Lane.Op.exp(Ma.Op.flat_get{}), n, x) || Lane.Is(Lane.Op.exp(Ma.Op.flat_set{}), n, x), Lane.Deed.arrays{}, Lane.Deed.pick(Lane.Is(Lane.Op.exp(Ma.Op.host{}), n, x), Lane.Deed.pick(Lane.Is(Ma.And(Ma.Eq(G.V(G.Me()), G.K(0)), Ma.And(Ma.Eq(G.V(Ma.PD()), G.K(5)), Ma.Ne(G.M(G.K(G.At.ground())), G.K(0)))), n, x), Lane.Deed.again{}, Lane.Deed.asks{}), Lane.Deed.pick(Lane.Is(Lane.Op.exp(Ma.Op.return{}), n, x), Lane.Deed.returns{}, Lane.Deed.plain{}))), Fact(x0), _ => no(Lane.Deed.bulk{}, Fact(x0), {==}), pick(Lane.Is(Lane.Op.exp(Ma.Op.flat_get{}), n, x) || Lane.Is(Lane.Op.exp(Ma.Op.flat_set{}), n, x), Lane.Deed.arrays{}, Lane.Deed.pick(Lane.Is(Lane.Op.exp(Ma.Op.host{}), n, x), Lane.Deed.pick(Lane.Is(Ma.And(Ma.Eq(G.V(G.Me()), G.K(0)), Ma.And(Ma.Eq(G.V(Ma.PD()), G.K(5)), Ma.Ne(G.M(G.K(G.At.ground())), G.K(0)))), n, x), Lane.Deed.again{}, Lane.Deed.asks{}), Lane.Deed.pick(Lane.Is(Lane.Op.exp(Ma.Op.return{}), n, x), Lane.Deed.returns{}, Lane.Deed.plain{})), Fact(x0), _ => no(Lane.Deed.arrays{}, Fact(x0), {==}), pick(Lane.Is(Lane.Op.exp(Ma.Op.host{}), n, x), Lane.Deed.pick(Lane.Is(Ma.And(Ma.Eq(G.V(G.Me()), G.K(0)), Ma.And(Ma.Eq(G.V(Ma.PD()), G.K(5)), Ma.Ne(G.M(G.K(G.At.ground())), G.K(0)))), n, x), Lane.Deed.again{}, Lane.Deed.asks{}), Lane.Deed.pick(Lane.Is(Lane.Op.exp(Ma.Op.return{}), n, x), Lane.Deed.returns{}, Lane.Deed.plain{}), Fact(x0), _ => pick(Lane.Is(Ma.And(Ma.Eq(G.V(G.Me()), G.K(0)), Ma.And(Ma.Eq(G.V(Ma.PD()), G.K(5)), Ma.Ne(G.M(G.K(G.At.ground())), G.K(0)))), n, x), Lane.Deed.again{}, Lane.Deed.asks{}, Fact(x0), _ => no(Lane.Deed.again{}, Fact(x0), {==}), no(Lane.Deed.asks{}, Fact(x0), {==})), pick(Lane.Is(Lane.Op.exp(Ma.Op.return{}), n, x), Lane.Deed.returns{}, Lane.Deed.plain{}, Fact(x0), _ => no(Lane.Deed.returns{}, Fact(x0), {==}), no(Lane.Deed.plain{}, Fact(x0), {==})))))))))

def ran(+n: U32, +x: Me.St, +en: Le.Enough(C.St.vs(x)), m: Maybe<&2, Me.St>, a: Alike(x, Lane.From(m, x))) -> Says(Lane.Deed.ran(n, m), Fact(x)):
  match m a:
    case None{} _:
      no(Lane.Deed.plain{}, Fact(x), {==})
    case Some{+y} +b:
      op(x, n, y, en, b)

def of(+n: U32, +x: Me.St, +en: Le.Enough(C.St.vs(x))) -> Says(Lane.Deed.of(n, x), Fact(x)):
  +m = Lane.Does(Lane.Fetch.code(), n, x)
  pick(Lane.Is(G.V(G.Fail()), n, Lane.From(Lane.Run(Pa.Pass(), n, x), x)), Lane.Deed.fails{}, Lane.Deed.ran(n, m), Fact(x), _ => no(Lane.Deed.fails{}, Fact(x), {==}), ran(n, x, en, m, alike(Lane.Fetch.code(), n, x, {==}, {==})))

def joined(-f: Data, h: Says(Lane.Deed.joins{}, f)) -> f:
  match h:
    case Inl{e}:
      K.ff(f, Equal.sym(Bool, True{}, False{}, e))
    case Inr{a}:
      a

# LEMMA
def joins(+n: U32, +x: Me.St, +en: Le.Enough(C.St.vs(x)), e: {Lane.Deed.of(n, x) == Lane.Deed.joins{} : Lane.Deed}) -> Ef.Has(C.St.vs(x), G.Phase(), 1):
  joined(Fact(x), (%e : Says(_, Fact(x)); of(n, x, en)))
