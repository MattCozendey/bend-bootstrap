# A call where the lane stops all: what comes behind it is Halt
# =============================================================
#
# The function is known (Known.fn of ./lanes_lane_call.bend) and a stop is due. Then the lane has nothing parked and wants a stop.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/passes_modes.bend as Pm
import ../../Machine/proofs/leaves.bend as Lv
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/areas_then.bend as T
import ./lanes_state.bend as S
import ./lanes_lane.bend as L
import ./lanes_lane_call.bend as Lc
import ./lanes_lane_quiet.bend as Lq
import ./lanes_turn_last.bend as Tl
import ./lanes_value_deed.bend as Vd
import ./lanes_behind_cases.bend as Bc
import ./lanes_wants_pass.bend as Wp

def Vs() -> Data:
  List<&2, U32>

def Ms() -> Data:
  Maybe<&2, Me.St>

def first.and(b: Bool, c: Bool, h: {b && c == True{} : Bool}) -> {b == True{} : Bool}:
  match b h:
    case True{} _:
      {==}
    case False{} h0:
      h0

# The function is known
# ---------------------

def goes(+n: U32, +z: Me.St, +l: Tl.Long(z), +h: {Lc.Known.fn(n, z) == True{} : Bool}) -> {U32.is_ne(Vd.D(z, G.Goes()), 0) == True{} : Bool}:
  +t = Vd.D(z, G.Taken())
  +f = Vd.D(z, G.Fail())
  +g = Vd.D(z, G.Goes())
  +b = Bool.not(U32.is_eq(g, 0))
  +c = U32.is_eq(U32.or(t, f), 0)
  +e = Ma.And(Ma.Ne(G.V(G.Goes()), G.K(0)), Ma.Eq(G.Changed(), G.K(0)))
  first.and(b, c, Tl.is.true(e, n, z, b && c, l, Sc.eval.op(Sh.Bin.and{}, Ma.Ne(G.V(G.Goes()), G.K(0)), Ma.Eq(G.Changed(), G.K(0)), n, C.St.vs(z), C.St.bs(z), Me.Bit(b), Me.Bit(c), Me.Bit(b && c),
    Sc.eval.op(Sh.Bin.ne{}, G.V(G.Goes()), G.K(0), n, C.St.vs(z), C.St.bs(z), g, 0, Me.Bit(b), Bc.held(z, G.Goes(), l, {==}), {==}, {==}),
    Tl.eq.val(G.Changed(), 0, n, z, U32.or(t, f), Sc.eval.op(Sh.Bin.or{}, G.V(G.Taken()), G.V(G.Fail()), n, C.St.vs(z), C.St.bs(z), t, f, U32.or(t, f), Bc.held(z, G.Taken(), l, {==}), Bc.held(z, G.Fail(), l, {==}), {==})), Bc.and.bits(b, c)), h))

# The arm
# -------

def yes(+e: Sh.Exp, +n: U32, +vs: Vs(), +bs: Mm.Buffers, h: Lq.Answer(e, n, vs, bs, True{})) -> Wp.Yes(e, n, vs, bs):
  h

# LEMMA
def arm(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +l: Tl.Long(Me.St{vs, bs}), +rm: Le.Room(vs), +hv: Lv.Value(Me.At(U32, vs, G.Vars(), 0)), +on: {Lc.Known.fn(n, Me.St{vs, bs}) == True{} : Bool}, +due: {L.Is(G.Due(), n, Me.St{vs, bs}) == True{} : Bool}) -> {L.Does(Lc.Due.code(), n, Me.St{vs, bs}) == L.Does(G.Halt(G.V(G.KF())), n, Me.St{vs, bs}) : Ms()}:
  Equal.trans(Ms(), T.Code(Wp.Due.code(), n, vs, bs), T.Code(Wp.Known.code(), n, vs, bs), T.Code(G.Halt(G.V(G.KF())), n, vs, bs),
    Wp.part.yes(G.V(G.Goes()), Wp.Known.code(), Ma.End(), n, vs, bs, (Vd.D(Me.St{vs, bs}, G.Goes()), (Bc.held(Me.St{vs, bs}, G.Goes(), l, {==}), goes(n, Me.St{vs, bs}, l, on)))),
    Wp.part.yes(G.Due(), G.Halt(G.V(G.KF())), Wp.Soon.code(), n, vs, bs, yes(G.Due(), n, vs, bs, Lq.answer(G.Due(), n, vs, bs, True{}, rm, hv, {==}, due))))

# What a stop that is due says of the lane
# ----------------------------------------

def or.bits(a: Bool, b: Bool) -> {Me.Bin.eval(Sh.Bin.or{}, Me.Bit(a), Me.Bit(b)) == Some{Me.Bit(a || b)} : Maybe<&2, U32>}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

# the lowest bit of the wish, when b
def Low(+w: U32, +b: Bool) -> U32:
  U32.and(w, Me.Bit(b))

def Value(+a: U32, +w: U32, +j: U32, +t: U32) -> U32:
  U32.and(Me.Bit(U32.is_eq(a, 0)), U32.or(Me.Bit(U32.is_eq(w, 2)), Low(w, U32.is_eq(j, 0) && U32.is_lt(t, G.Soon.turns()))))

def value(+n: U32, +z: Me.St, +l: Tl.Long(z)) -> {Me.Exp.eval(Ma.Lane.exp(~(b => i => G.Group.index(b, i)), G.Due()), n, C.St.vs(z), C.St.bs(z)) == Some{Value(Vd.D(z, G.Aside()), Vd.D(z, G.Wish()), Vd.D(z, G.Join()), Vd.D(z, Ma.Left()))} : Maybe<&2, U32>}:
  +a = Vd.D(z, G.Aside())
  +w = Vd.D(z, G.Wish())
  +j = Vd.D(z, G.Join())
  +t = Vd.D(z, Ma.Left())
  +q = {U32.is_eq(j, 0) && U32.is_lt(t, G.Soon.turns()) : Bool}
  +vs = C.St.vs(z)
  +bs = C.St.bs(z)
  +e4 = Ma.And(Ma.Eq(G.V(G.Join()), G.K(0)), Ma.Lt(G.V(Ma.Left()), G.K(G.Soon.turns())))
  +e3 = Ma.And(G.V(G.Wish()), e4)
  +e2 = Ma.Join(Ma.Eq(G.V(G.Wish()), G.K(2)), e3)
  Sc.eval.op(Sh.Bin.and{}, Ma.Eq(G.V(G.Aside()), G.K(0)), e2, n, vs, bs, Me.Bit(U32.is_eq(a, 0)), U32.or(Me.Bit(U32.is_eq(w, 2)), Low(w, q)), Value(a, w, j, t),
    Tl.eq.val(G.V(G.Aside()), 0, n, z, a, Bc.held(z, G.Aside(), l, {==})),
    Sc.eval.op(Sh.Bin.or{}, Ma.Eq(G.V(G.Wish()), G.K(2)), e3, n, vs, bs, Me.Bit(U32.is_eq(w, 2)), Low(w, q), U32.or(Me.Bit(U32.is_eq(w, 2)), Low(w, q)), Tl.eq.val(G.V(G.Wish()), 2, n, z, w, Bc.held(z, G.Wish(), l, {==})),
      Sc.eval.op(Sh.Bin.and{}, G.V(G.Wish()), e4, n, vs, bs, w, Me.Bit(q), Low(w, q), Bc.held(z, G.Wish(), l, {==}),
        Sc.eval.op(Sh.Bin.and{}, Ma.Eq(G.V(G.Join()), G.K(0)), Ma.Lt(G.V(Ma.Left()), G.K(G.Soon.turns())), n, vs, bs, Me.Bit(U32.is_eq(j, 0)), Me.Bit(U32.is_lt(t, G.Soon.turns())), Me.Bit(q), Tl.eq.val(G.V(G.Join()), 0, n, z, j, Bc.held(z, G.Join(), l, {==})),
          Sc.eval.op(Sh.Bin.lt{}, G.V(Ma.Left()), G.K(G.Soon.turns()), n, vs, bs, t, G.Soon.turns(), Me.Bit(U32.is_lt(t, G.Soon.turns())), Bc.held(z, Ma.Left(), l, {==}), {==}, {==}), Bc.and.bits(U32.is_eq(j, 0), U32.is_lt(t, G.Soon.turns()))), {==}), {==}), {==})

def due.ne(+n: U32, +z: Me.St, +l: Tl.Long(z), +due: {L.Is(G.Due(), n, z) == True{} : Bool}) -> {U32.is_ne(Value(Vd.D(z, G.Aside()), Vd.D(z, G.Wish()), Vd.D(z, G.Join()), Vd.D(z, Ma.Left())), 0) == True{} : Bool}:
  %Tl.ask.is(G.Due(), n, z, Value(Vd.D(z, G.Aside()), Vd.D(z, G.Wish()), Vd.D(z, G.Join()), Vd.D(z, Ma.Left())), l, value(n, z, l)) : {U32.is_ne(_, 0) == True{} : Bool}
  due

def aside.if(b: Bool, +x: U32, h: {U32.is_ne(U32.and(Me.Bit(b), x), 0) == True{} : Bool}) -> {b == True{} : Bool}:
  match b h:
    case True{} _:
      {==}
    case False{} h0:
      %Pm.zero.and(x) : {U32.is_ne(_, 0) == True{} : Bool}
      h0

def wish.if(b: Bool, q: Bool, h: {U32.is_ne(U32.and(Me.Bit(b), U32.or(Me.Bit(U32.is_eq(0, 2)), Low(0, q))), 0) == True{} : Bool}) -> Empty:
  match b q h:
    case True{} True{} h0:
      K.ff(Empty, h0)
    case True{} False{} h0:
      K.ff(Empty, h0)
    case False{} True{} h0:
      K.ff(Empty, h0)
    case False{} False{} h0:
      K.ff(Empty, h0)

# LEMMA: nothing is parked
def aside(+n: U32, +z: Me.St, +l: Tl.Long(z), +due: {L.Is(G.Due(), n, z) == True{} : Bool}) -> {U32.is_eq(Vd.D(z, G.Aside()), 0) == True{} : Bool}:
  aside.if(U32.is_eq(Vd.D(z, G.Aside()), 0), U32.or(Me.Bit(U32.is_eq(Vd.D(z, G.Wish()), 2)), Low(Vd.D(z, G.Wish()), U32.is_eq(Vd.D(z, G.Join()), 0) && U32.is_lt(Vd.D(z, Ma.Left()), G.Soon.turns()))), due.ne(n, z, l, due))

# LEMMA: a stop is wanted
def wish(+n: U32, +z: Me.St, +l: Tl.Long(z), +due: {L.Is(G.Due(), n, z) == True{} : Bool}, +e: {Vd.D(z, G.Wish()) == 0 : U32}) -> Empty:
  wish.if(U32.is_eq(Vd.D(z, G.Aside()), 0), U32.is_eq(Vd.D(z, G.Join()), 0) && U32.is_lt(Vd.D(z, Ma.Left()), G.Soon.turns()), (%e : {U32.is_ne(Value(Vd.D(z, G.Aside()), _, Vd.D(z, G.Join()), Vd.D(z, Ma.Left())), 0) == True{} : Bool}; due.ne(n, z, l, due)))
