# No return of a collection in a pass that is not marked
# ======================================================
#
# The goto with a value to the frame 1920 goes back from a collection (Back of ./lanes_now.bend). Such a jump is marked (Goto.also of ../../Machine/proofs/group_turn.bend), so it is no turn of a pass of the kinds plain and arrays (Mute of ./lanes_inside_mute.bend). LEMMA none

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32.bend as U32p
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/passes_step.bend as Ps
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/turn_same.bend as Ts
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_lane.bend as L
import ./lanes_hops_kind.bend as Hk
import ./lanes_hops_jump.bend as Hj
import ./lanes_inside_mute.bend as Mu
import ./lanes_inside_ended.bend as En
import ./lanes_inside_ahead.bend as Ah
import ./lanes_inside_turned.bend as Itd
import ./lanes_inside_quit.bend as Qu

def Vs() -> Data:
  List<&2, U32>

def Opt() -> Data:
  Maybe<&2, U32>

def nothing(-X: Type, +x: U32, h: {None{} == Some{x} : Opt()}) -> X:
  K.ff(X, Equal.cong(Opt(), Bool, m => Maybe.is_some(&2, U32, m), None{}, Some{x}, h))

# What Back says
# --------------

def bits(a: Bool, b: Bool, +x: U32, +e: {U32.and(Me.Bit(a), Me.Bit(b)) == x : U32}, +n: {U32.is_ne(x, 0) == True{} : Bool}) -> Gc.And({a == True{} : Bool}, {b == True{} : Bool}):
  match a b:
    case True{} True{}:
      ({==}, {==})
    case True{} False{}:
      K.ff(Gc.And({True{} == True{} : Bool}, {False{} == True{} : Bool}), (%Equal.sym(U32, 0, x, e) : {U32.is_ne(_, 0) == True{} : Bool}; n))
    case False{} True{}:
      K.ff(Gc.And({False{} == True{} : Bool}, {True{} == True{} : Bool}), (%Equal.sym(U32, 0, x, e) : {U32.is_ne(_, 0) == True{} : Bool}; n))
    case False{} False{}:
      K.ff(Gc.And({False{} == True{} : Bool}, {False{} == True{} : Bool}), (%Equal.sym(U32, 0, x, e) : {U32.is_ne(_, 0) == True{} : Bool}; n))

def Said(+a: Opt(), +b: Opt()) -> Data:
  Gc.And({a == Some{66} : Opt()}, {b == Some{1920} : Opt()})

def said.of(+c: U32, +h: U32, e: Gc.And({U32.is_eq(c, 66) == True{} : Bool}, {U32.is_eq(h, 1920) == True{} : Bool})) -> Said(Some{c}, Some{h}):
  (+p, +q) = e
  (Equal.cong(U32, Opt(), y => Some{y}, c, 66, U32p.u32.eq(c, 66, p)), Equal.cong(U32, Opt(), y => Some{y}, h, 1920, U32p.u32.eq(h, 1920, q)))

def Both(a: Opt(), +b: Opt()) -> Opt():
  Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, a, +x => Maybe.bind(&2, U32, U32, Some{66}, y => Me.Bin.eval(Sh.Bin.eq{}, x, y))), +p => Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, b, +x => Maybe.bind(&2, U32, U32, Some{1920}, y => Me.Bin.eval(Sh.Bin.eq{}, x, y))), q => Me.Bin.eval(Sh.Bin.and{}, p, q)))

def said(a: Opt(), b: Opt(), +x: U32, +e: {Both(a, b) == Some{x} : Opt()}, +n: {U32.is_ne(x, 0) == True{} : Bool}) -> Said(a, b):
  match a b:
    case None{} +b:
      nothing(Said(None{}, b), x, e)
    case Some{+c} None{}:
      nothing(Said(Some{c}, None{}), x, e)
    case Some{+c} Some{+h}:
      said.of(c, h, bits(U32.is_eq(c, 66), U32.is_eq(h, 1920), x, K.some.inj(U32, U32.and(Me.Bit(U32.is_eq(c, 66)), Me.Bit(U32.is_eq(h, 1920))), x, e), n))

# the operation is the goto with a value, and the high half of it is that of the frame 1920
def back.says(+us: Vs(), +u: Mm.Buffers, +x: U32, +e: R.Is(N.Back(), us, u, x), +n: {U32.is_ne(x, 0) == True{} : Bool}) -> Said(Me.At(U32, us, Ma.Code(), 0), Me.At(U32, us, Ma.XHi(), 0)):
  said(Me.At(U32, us, Ma.Code(), 0), Me.At(U32, us, Ma.XHi(), 0), x, e, n)

# The turn is a jump with a mark
# ------------------------------

def Goes(a: Opt(), +b: Opt(), +c: Opt()) -> Opt():
  Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, a, +x => Maybe.bind(&2, U32, U32, Some{1920}, y => Me.Bin.eval(Sh.Bin.eq{}, x, y))), +p => Maybe.bind(&2, U32, U32, b, q => Me.Bin.eval(Sh.Bin.or{}, p, q))), +p => Maybe.bind(&2, U32, U32, c, q => Me.Bin.eval(Sh.Bin.or{}, p, q)))

def marked(b: Opt(), c: Opt(), +h: {Goes(Some{1920}, b, c) == Some{0} : Opt()}) -> Empty:
  match b c:
    case None{} _:
      nothing(Empty, 0, h)
    case Some{+y} None{}:
      nothing(Empty, 0, h)
    case Some{+y} Some{+z}:
      K.ff(Empty, (%Itd.or.zero(1, y, Itd.or.zero(U32.or(1, y), z, K.some.inj(U32, U32.or(U32.or(1, y), z), 0, h))) : {False{} == U32.is_eq(_, 0) : Bool}; {==}))

def loud.of(+xs: Vs(), +y: Mm.Buffers, +hx: S.Vars.has(xs, Ma.XHi(), 1920), q: Gt.Marked.quiet(Ma.Y(), Ma.YH(), Gt.Goto.also(), xs, y)) -> Empty:
  (+z, _) = q
  marked(Me.Exp.eval(Ma.Join(Ma.Eq(Ma.Y(), Ma.V(G.Watch())), Ma.Eq(Ma.Y(), Ma.K(G.Bottom.bytes()))), 0, xs, y), Me.Exp.eval(Ma.Join(Ma.V(G.Join()), Ma.Join(Ma.V(G.Late.var()), Ma.Join(G.Due(), G.Soon()))), 0, xs, y),
    (%hx : {Goes(_, Me.Exp.eval(Ma.Join(Ma.Eq(Ma.Y(), Ma.V(G.Watch())), Ma.Eq(Ma.Y(), Ma.K(G.Bottom.bytes()))), 0, xs, y), Me.Exp.eval(Ma.Join(Ma.V(G.Join()), Ma.Join(Ma.V(G.Late.var()), Ma.Join(G.Due(), G.Soon()))), 0, xs, y)) == Some{0} : Opt()}; z))

def loud(+k: U32, +xs: Vs(), +y: Mm.Buffers, +zs: Vs(), +z: Mm.Buffers, +more: Vs(), +ek: {66 == k : U32}, +hx: S.Vars.has(xs, Ma.XHi(), 1920), q: Gt.Ops.quiet(Ma.Ops.all(), k, 0, Gt.Lane.vars(xs, more), y, Gt.Lane.vars(zs, more), z)) -> Empty:
  loud.of(Gt.Lane.vars(xs, more), y, Gt.at.app(xs, more, Ma.XHi(), 0, 1920, hx), (%Equal.sym(U32, 66, k, ek) : Gt.Ops.quiet(Ma.Ops.all(), _, 0, Gt.Lane.vars(xs, more), y, Gt.Lane.vars(zs, more), z); q))

# the second part of the turn, from behind its head
def rest(+vm: Vs(), +v: Mm.Buffers, +us: Vs(), +u: Mm.Buffers, +xs: Vs(), +y: Mm.Buffers, +run: Gt.Runs(Ma.Turn(), 0, 0, vm, v, us, u), +h: {R.Run(Ks.Turn.head(), 0, 0, vm, v) == Some{Me.St{xs, y}} : R.End()}) -> {R.Run(Ks.Turn.sw(), 0, 0, xs, y) == Some{Me.St{us, u}} : R.End()}:
  %h : {R.Then(_, Ks.Turn.sw(), 0, 0) == Some{Me.St{us, u}} : R.End()}
  %Ts.turn.split(vm, v) : {_ == Some{Me.St{us, u}} : R.End()}
  run

def jump(+k: U32, +xs: Vs(), +y: Mm.Buffers, +zs: Vs(), +z: Mm.Buffers, +us: Vs(), +u: Mm.Buffers, +more: Vs(), +sw: {R.Run(Ks.Turn.sw(), 0, 0, xs, y) == Some{Me.St{us, u}} : R.End()}, +a: R.Is(Mu.Num(), xs, y, k), q: Gt.Ops.quiet(Ma.Ops.all(), k, 0, Gt.Lane.vars(xs, more), y, Gt.Lane.vars(zs, more), z), s: Said(Me.At(U32, us, Ma.Code(), 0), Me.At(U32, us, Ma.XHi(), 0))) -> Empty:
  (+c, +hx) = s
  +hc = {Equal.trans(Opt(), Me.At(U32, xs, Ma.Code(), 0), Me.At(U32, us, Ma.Code(), 0), Some{66}, Equal.sym(Opt(), Me.At(U32, us, Ma.Code(), 0), Me.At(U32, xs, Ma.Code(), 0), Ts.stays(Ks.Turn.sw(), 0, 0, Ma.Code(), xs, y, Me.St{us, u}, {==}, sw)), c) : S.Vars.has(xs, Ma.Code(), 66)}
  +h1 = {Hj.high.at(66, {==}, Ma.Goto(Ma.K(1)), xs, y, us, u, hc, {==}, {==}, {==}, {==}, {==}, sw) : {Me.At(U32, us, Ma.XHi(), 0) == Me.At(U32, xs, Ma.XHi(), 0) : Opt()}}
  loud(k, xs, y, zs, z, more, En.num.is(xs, y, 66, k, Hk.code.low(xs, y, 66, 66, hc, {==}), a), Equal.trans(Opt(), Me.At(U32, xs, Ma.XHi(), 0), Me.At(U32, us, Ma.XHi(), 0), Some{1920}, Equal.sym(Opt(), Me.At(U32, us, Ma.XHi(), 0), Me.At(U32, xs, Ma.XHi(), 0), h1), hx), q)

def quiet(m: Gt.Mid, +vm: Vs(), +v: Mm.Buffers, +us: Vs(), +u: Mm.Buffers, +more: Vs(), +run: Gt.Runs(Ma.Turn(), 0, 0, vm, v, us, u), mid: Gt.Mid.is(vm, v, m), q: Gt.Mid.quiet(m, more), s: Said(Me.At(U32, us, Ma.Code(), 0), Me.At(U32, us, Ma.XHi(), 0))) -> Empty:
  match m mid:
    case Gt.Mid{+k, +xs, +y, +zs, +z} Tuple{+h, Tuple{+a, _}}:
      jump(k, xs, y, zs, z, us, u, more, rest(vm, v, us, u, xs, y, run, h), a, q, s)

# The turn that reads a word of the arrays is no jump
# ---------------------------------------------------

def code.of(a: Opt(), +k: U32, +h: {Maybe.bind(&2, U32, U32, a, +x => Maybe.bind(&2, U32, U32, Some{127}, y => Me.Bin.eval(Sh.Bin.and{}, x, y))) == Some{k} : Opt()}) -> Hp.Ex(U32, c => Gc.And({a == Some{c} : Opt()}, {U32.and(c, 127) == k : U32})):
  match a:
    case None{}:
      nothing(Hp.Ex(U32, c => Gc.And({None{} == Some{c} : Opt()}, {U32.and(c, 127) == k : U32})), k, h)
    case Some{+c}:
      (c, ({==}, K.some.inj(U32, U32.and(c, 127), k, h)))

def reads.of(+c: U32, +k: U32, +ec: {c == 66 : U32}, +ek: {U32.and(c, 127) == k : U32}) -> {66 == k : U32}:
  %ec : {U32.and(_, 127) == k : U32}
  ek

def reads.at(+xs: Vs(), +y: Mm.Buffers, +us: Vs(), +u: Mm.Buffers, +a: Hp.Ex(U32, c => Gc.And({Me.At(U32, xs, Ma.Code(), 0) == Some{c} : Opt()}, {U32.and(c, 127) == Ma.Op.number(Ma.Op.flat_get{}) : U32})), +run: Gt.Runs(Ma.Tested(Ks.Turn.tail()), 0, 0, Gt.Heads.none(xs), y, us, u), s: Said(Me.At(U32, us, Ma.Code(), 0), Me.At(U32, us, Ma.XHi(), 0))) -> Empty:
  match a s:
    case Tuple{+c, Tuple{+hc, +ek}} Tuple{+hu, _}:
      +x1 = Me.With(U32, xs, Ma.RL(), 0, 0)
      +x2 = Me.With(U32, x1, Ma.RH(), 0, 0)
      +h3 = {Ps.held.other(x2, Ma.Many.var(), Ma.Code(), c, 1, {==}, Ps.held.other(x1, Ma.RH(), Ma.Code(), c, 0, {==}, Ps.held.other(xs, Ma.RL(), Ma.Code(), c, 0, {==}, hc))) : S.Vars.has(Gt.Heads.none(xs), Ma.Code(), c)}
      +ec = {K.some.inj(U32, c, 66, Equal.trans(Opt(), Some{c}, Me.At(U32, us, Ma.Code(), 0), Some{66}, Equal.sym(Opt(), Me.At(U32, us, Ma.Code(), 0), Some{c}, Equal.trans(Opt(), Me.At(U32, us, Ma.Code(), 0), Me.At(U32, Gt.Heads.none(xs), Ma.Code(), 0), Some{c}, Ts.stays(Ma.Tested(Ks.Turn.tail()), 0, 0, Ma.Code(), Gt.Heads.none(xs), y, Me.St{us, u}, {==}, run), h3)), hu)) : {c == 66 : U32}}
      K.ff(Empty, (%reads.of(c, Ma.Op.number(Ma.Op.flat_get{}), ec, ek) : {False{} == U32.is_eq(_, Ma.Op.number(Ma.Op.flat_get{})) : Bool}; {==}))

# LEMMA. n: the number of the lane
def none(+n: U32, +vm: Vs(), +more: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +wd: U32, +me: U32, +us: Vs(), +u: Mm.Buffers, +x: U32, la: Qu.Lane(vm, more, v, bs, start, size, wd, me), +mu: Mu.Mute(L.Deed.of(n, Me.St{Gt.Lane.vars(vm, more), bs})), t: Ah.Turned(vm, more, v, us, u), +b: R.Is(N.Back(), us, u, x), +e: {U32.is_ne(x, 0) == True{} : Bool}) -> Empty:
  match la t:
    case Tuple{Tuple{+se, +lg}, Tuple{+full, Tuple{+ow, _}}} Inl{Tuple{+run, Tuple{+m, Tuple{+mid, Tuple{+fr, +s}}}}}:
      quiet(m, vm, v, us, u, more, run, mid, Itd.quiet(m, more, s, Mu.mute(n, vm, more, v, bs, start, size, wd, m, se, lg, full, ow, mid, fr, mu)), back.says(us, u, x, b, e))
    case _ Inr{Tuple{+xs, Tuple{+y, Tuple{Tuple{_, +a}, Tuple{_, +run}}}}}:
      reads.at(xs, y, us, u, code.of(Me.At(U32, xs, Ma.Code(), 0), Ma.Op.number(Ma.Op.flat_get{}), a), run, back.says(us, u, x, b, e))
