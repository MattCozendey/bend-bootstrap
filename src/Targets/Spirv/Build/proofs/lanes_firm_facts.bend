# What a jump that is Firm says of the turn
# =========================================
#
# Firm of ./lanes_behind_firm.bend asks the instruction that the lane fetched. LEMMA springs: the instruction is one of the three jumps. LEMMA heads: when the head of the turn runs on the view, the jump is sure there too. LEMMA framed: the
# keys after the mark say a frame too, whatever the jump is.

import Base
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/names.bend as Nm
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/turn_same.bend as Ts
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_behind_lead.bend as Ld
import ./lanes_behind_op.bend as Op
import ./lanes_behind_valued.bend as Va
import ./lanes_jumps.bend as J
import ./lanes_kinds.bend as Kd
import ./lanes_lane.bend as L
import ./lanes_now.bend as N
import ./lanes_on_view.bend as V
import ./lanes_sprung.bend as Sp
import ./lanes_state.bend as S
import ./lanes_steps.bend as T
import ./lanes_turn_last.bend as Tl
import ./lanes_value_deed.bend as Vd

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# N.Sure has a value that is not 0
def Sure(+vs: Vs(), +m: Mm.Buffers) -> Data:
  Hp.Ex(U32, a => Gc.And(R.Is(N.Sure(), vs, m, a), {U32.is_ne(a, 0) == True{} : Bool}))

def sure(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +l: Tl.Long(Me.St{vs, bs}), h: Yes(L.Is(N.Sure(), n, Me.St{vs, bs}))) -> Sure(vs, bs):
  Vd.yes(N.Sure(), n, Me.St{vs, bs}, l, h)

# The instruction
# ---------------

def springs.of(+x: Me.St, +l: Tl.Long(x), h: Sure(C.St.vs(x), C.St.bs(x))) -> Sp.Springs(Tl.D(x, Ma.Code())):
  (+a, (+e, +z)) = h
  Sp.springs(C.St.vs(x), C.St.bs(x), Tl.D(x, Ma.Code()), a, Tl.has(x, Ma.Code(), l, {==}), e, z)

# LEMMA. x: after the head
def springs(+n: U32, x: Me.St, +l: Tl.Long(x), h: Yes(L.Is(N.Sure(), n, x))) -> Sp.Springs(Tl.D(x, Ma.Code())):
  match x l h:
    case Me.St{+vs, +bs} +l h:
      springs.of(Me.St{vs, bs}, l, sure(n, vs, bs, l, h))

# The head on the view
# --------------------

def word(+xs: Vs(), +more: Vs(), +i: U32, +bs: Mm.Buffers, +fx: Gt.Full(xs), +l: Tl.Long(Me.St{Gt.Lane.vars(xs, more), bs}), +ok: Le.Yes(Le.Ok(i)), +o: Ts.Yes(Gt.Has(Gt.First(), i, 0))) -> {Me.At(U32, xs, i, 0) == Me.At(U32, Gt.Lane.vars(xs, more), i, 0) : Mu()}:
  +us = Gt.Lane.vars(xs, more)
  +h = {T.held(us, i, T.room(us, l), ok) : S.Vars.has(us, i, T.D(us, i))}
  Equal.trans(Mu(), Me.At(U32, xs, i, 0), Some{T.D(us, i)}, Me.At(U32, us, i, 0), Va.front(xs, more, i, T.D(us, i), fx, o, h), Equal.sym(Mu(), Me.At(U32, us, i, 0), Some{T.D(us, i)}, h))

def heads.in(+vm: Vs(), +more: Vs(), +v: Mm.Buffers, +xs: Vs(), +b1: Mm.Buffers, +hd: Gt.Runs(Ks.Turn.head(), 0, 0, vm, v, xs, v), +fx: Gt.Full(xs), +l: Tl.Long(Me.St{Gt.Lane.vars(xs, more), b1}), +sp: S.Vars.has(vm, Ma.Sp(), 1), h: Sure(Gt.Lane.vars(xs, more), b1)) -> Hp.Ex(U32, x1 => Ld.Heads(v, vm, xs, x1)):
  (+a, (+e, +z)) = h
  +us = Gt.Lane.vars(xs, more)
  (a, (hd, (Equal.trans(Mu(), Me.Exp.eval(N.Sure(), 0, xs, v), Op.Asks(Me.At(U32, xs, Ma.Code(), 0), Me.At(U32, xs, Ma.XHi(), 0)), Some{a}, Op.asks(xs, v),
    Op.sure.at(Me.At(U32, xs, Ma.Code(), 0), Me.At(U32, xs, Ma.XHi(), 0), Me.At(U32, us, Ma.Code(), 0), Me.At(U32, us, Ma.XHi(), 0), a, word(xs, more, Ma.Code(), b1, fx, l, {==}, {==}), word(xs, more, Ma.XHi(), b1, fx, l, {==}, {==}),
      Equal.trans(Mu(), Op.Asks(Me.At(U32, us, Ma.Code(), 0), Me.At(U32, us, Ma.XHi(), 0)), Me.Exp.eval(N.Sure(), 0, us, b1), Some{a}, Equal.sym(Mu(), Me.Exp.eval(N.Sure(), 0, us, b1), Op.Asks(Me.At(U32, us, Ma.Code(), 0), Me.At(U32, us, Ma.XHi(), 0)), Op.asks(us, b1)), e))), (z, sp))))

def heads.of(+n: U32, +vm: Vs(), +more: Vs(), +v: Mm.Buffers, +xs: Vs(), +b1: Mm.Buffers, +full: Gt.Full(vm), +hd: Gt.Runs(Ks.Turn.head(), 0, 0, vm, v, xs, v), +fx: Gt.Full(xs), +l: Tl.Long(Me.St{Gt.Lane.vars(xs, more), b1}), +sp: L.Var(Me.St{Gt.Lane.vars(xs, more), b1}, Ma.Sp(), 1), h: Yes(L.Is(N.Sure(), n, Me.St{Gt.Lane.vars(xs, more), b1}))) -> Hp.Ex(U32, x1 => Ld.Heads(v, vm, xs, x1)):
  heads.in(vm, more, v, xs, b1, hd, fx, l, Va.depth(vm, v, xs, full, hd, Va.front(xs, more, Ma.Sp(), 1, fx, {==}, sp), Ts.some(vm, Ma.Sp(), 0, (%Equal.sym(Vs(), Gt.Shape(vm), Gt.First(), full) : Ts.Yes(Gt.Has(_, Ma.Sp(), 0)); {==}))), sure(n, Gt.Lane.vars(xs, more), b1, l, h))

def heads.at(+n: U32, +vm: Vs(), +more: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +xs: Vs(), +full: Gt.Full(vm), +l: Tl.Long(Me.St{Gt.Lane.vars(vm, more), bs}), +hd: Gt.Runs(Ks.Turn.head(), 0, 0, vm, v, xs, v), e: V.Ended(L.Fetch.code(), n, Gt.Lane.vars(vm, more), bs, Gt.Lane.vars(xs, more), v, start, size),
  +sp: L.Var(Kd.Fetched(n, Me.St{Gt.Lane.vars(vm, more), bs}), Ma.Sp(), 1), +h: Yes(L.Is(N.Sure(), n, Kd.Fetched(n, Me.St{Gt.Lane.vars(vm, more), bs})))) -> Hp.Ex(U32, x1 => Ld.Heads(v, vm, xs, x1)):
  match e:
    case Tuple{+b1, Tuple{+e, _}}:
      +x = {Me.St{Gt.Lane.vars(vm, more), bs} : Me.St}
      +y = {Me.St{Gt.Lane.vars(xs, more), b1} : Me.St}
      +q = {V.from(L.Fetch.code(), n, x, y, x, e) : {L.From(L.Does(L.Fetch.code(), n, x), x) == y : Me.St}}
      heads.of(n, vm, more, v, xs, b1, full, hd, Gt.wide.full(Ks.Turn.head(), 0, 0, vm, v, xs, v, {==}, full, hd), (%q : Tl.Long(_); Tl.len(L.Fetch.code(), n, x, l)), (%q : L.Var(_, Ma.Sp(), 1); sp), (%q : Yes(L.Is(N.Sure(), n, _)); h))

# LEMMA
def heads(+n: U32, +vm: Vs(), +more: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +xs: Vs(), +full: Gt.Full(vm), +l: Tl.Long(Me.St{Gt.Lane.vars(vm, more), bs}), +se: V.Sees(Gt.Lane.vars(vm, more), v, bs, start, size), +hd: Gt.Runs(Ks.Turn.head(), 0, 0, vm, v, xs, v),
  +sp: L.Var(Kd.Fetched(n, Me.St{Gt.Lane.vars(vm, more), bs}), Ma.Sp(), 1), +h: Yes(L.Is(N.Sure(), n, Kd.Fetched(n, Me.St{Gt.Lane.vars(vm, more), bs})))) -> Hp.Ex(U32, x1 => Ld.Heads(v, vm, xs, x1)):
  heads.at(n, vm, more, v, bs, start, size, xs, full, l, hd, V.does(L.Fetch.code(), n, Gt.Lane.vars(vm, more), v, bs, Gt.Lane.vars(xs, more), v, start, size, {==}, se, Gt.wide.run(Ks.Turn.head(), 0, 0, vm, more, v, xs, v, {==}, full, hd)), sp, h)

# no call of the machine is open
def safe(+o: Ma.Op, +n: U32, +x: Me.St, +l: Tl.Long(x), +w: {Nm.Never(G.Group.op(o), Ma.Sp()) == True{} : Bool}, h: {L.Is(G.Safe(), n, Kd.Op(o, n, x)) == True{} : Bool}) -> L.Var(x, Ma.Sp(), 1):
  +y = Kd.Op(o, n, x)
  +e = {Equal.trans(U32, Tl.D(x, Ma.Sp()), Tl.D(y, Ma.Sp()), 1, Equal.sym(U32, Tl.D(y, Ma.Sp()), Tl.D(x, Ma.Sp()), Vd.stay(G.Group.op(o), n, x, Ma.Sp(), w)), Q.eq.of(Tl.D(y, Ma.Sp()), 1, Vd.is.eq(Ma.Sp(), 1, n, y, Vd.len.op(o, n, x, l), {==}, True{}, h))) : {Tl.D(x, Ma.Sp()) == 1 : U32}}
  %e : S.Vars.has(C.St.vs(x), Ma.Sp(), _)
  Tl.has(x, Ma.Sp(), l, {==})

# The keys
# --------

def One(+c: U32) -> U32:
  Me.Bit(U32.is_eq(U32.and(c, 127), 63))

# the second word of the key, when the code is c
def Kh(+c: U32, +xh: U32, +yh: U32) -> U32:
  Me.Pick(One(c), xh, yh)

def one.is(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +c: U32, +hc: S.Vars.has(vs, Ma.Code(), c)) -> {Vd.On(L.Op.exp(Ma.Op.jump_one{}), n, Me.St{vs, bs}) == Some{One(c)} : Mu()}:
  Sc.eval.op(Sh.Bin.eq{}, Ma.And(G.V(Ma.Code()), G.K(127)), G.K(63), n, vs, bs, U32.and(c, 127), 63, One(c), Sc.eval.op(Sh.Bin.and{}, G.V(Ma.Code()), G.K(127), n, vs, bs, c, 127, U32.and(c, 127), hc, {==}, {==}), {==}, {==})

def Keyed(+vs: Vs(), +c: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +d: U32) -> Vs():
  Me.With(U32, Me.With(U32, Me.With(U32, vs, G.KL(), 0, Me.Pick(One(c), xl, yl)), G.KH(), 0, Kh(c, xh, yh)), G.KF(), 0, Me.Pick(Me.Bit(U32.is_eq(c, 66)), xl, d))

def keyed(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +c: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +d: U32, +hc: S.Vars.has(vs, Ma.Code(), c), +h1: S.Vars.has(vs, Ma.XL(), xl), +h2: S.Vars.has(vs, Ma.XHi(), xh), +h3: S.Vars.has(vs, Ma.YL(), yl), +h4: S.Vars.has(vs, Ma.YHi(), yh), +h5: S.Vars.has(vs, Ma.PD(), d)) ->
  {L.Does(L.Keys.code(), n, Me.St{vs, bs}) == Some{Me.St{Keyed(vs, c, xl, xh, yl, yh, d), bs}} : Maybe<&2, Me.St>}:
  +a1 = {Me.Pick(One(c), xl, yl) : U32}
  +a2 = {Kh(c, xh, yh) : U32}
  +a3 = {Me.Pick(Me.Bit(U32.is_eq(c, 66)), xl, d) : U32}
  +w1 = {Me.With(U32, vs, G.KL(), 0, a1) : Vs()}
  +w2 = {Me.With(U32, w1, G.KH(), 0, a2) : Vs()}
  +c3 = {Ma.Let(G.KF(), G.Pick(G.Op.is(Ma.Op.goto_one{}), Ma.X(), G.V(Ma.PD())), Ma.End()) : Sh.Code}
  +c2 = {Ma.Let(G.KH(), G.Pick(L.Op.exp(Ma.Op.jump_one{}), Ma.XH(), Ma.YH()), c3) : Sh.Code}
  +hc1 = {Vd.over(vs, G.KL(), a1, Ma.Code(), c, {==}, hc) : S.Vars.has(w1, Ma.Code(), c)}
  +hc2 = {Vd.over(w1, G.KH(), a2, Ma.Code(), c, {==}, hc1) : S.Vars.has(w2, Ma.Code(), c)}
  +end = {Some{Me.St{Keyed(vs, c, xl, xh, yl, yh, d), bs}} : Maybe<&2, Me.St>}
  Equal.trans(Maybe<&2, Me.St>, L.Does(L.Keys.code(), n, Me.St{vs, bs}), L.Does(c2, n, Me.St{w1, bs}), end, Vd.set(G.KL(), G.Pick(L.Op.exp(Ma.Op.jump_one{}), Ma.X(), Ma.Y()), c2, n, vs, bs, a1, Sc.eval.pick(L.Op.exp(Ma.Op.jump_one{}), Ma.X(), Ma.Y(), n, vs, bs, One(c), xl, yl, a1, one.is(n, vs, bs, c, hc), h1, h3, {==})),
    Equal.trans(Maybe<&2, Me.St>, L.Does(c2, n, Me.St{w1, bs}), L.Does(c3, n, Me.St{w2, bs}), end, Vd.set(G.KH(), G.Pick(L.Op.exp(Ma.Op.jump_one{}), Ma.XH(), Ma.YH()), c3, n, w1, bs, a2, Sc.eval.pick(L.Op.exp(Ma.Op.jump_one{}), Ma.XH(), Ma.YH(), n, w1, bs, One(c), xh, yh, a2, one.is(n, w1, bs, c, hc1), Vd.over(vs, G.KL(), a1, Ma.XHi(), xh, {==}, h2), Vd.over(vs, G.KL(), a1, Ma.YHi(), yh, {==}, h4), {==})),
      Vd.set(G.KF(), G.Pick(G.Op.is(Ma.Op.goto_one{}), Ma.X(), G.V(Ma.PD())), Ma.End(), n, w2, bs, a3, Sc.eval.pick(G.Op.is(Ma.Op.goto_one{}), Ma.X(), G.V(Ma.PD()), n, w2, bs, Me.Bit(U32.is_eq(c, 66)), xl, d, a3, Sc.eval.op(Sh.Bin.eq{}, G.V(Ma.Code()), G.K(66), n, w2, bs, c, 66, Me.Bit(U32.is_eq(c, 66)), hc2, {==}, {==}),
        Vd.over(w1, G.KH(), a2, Ma.XL(), xl, {==}, Vd.over(vs, G.KL(), a1, Ma.XL(), xl, {==}, h1)), Vd.over(w1, G.KH(), a2, Ma.PD(), d, {==}, Vd.over(vs, G.KL(), a1, Ma.PD(), d, {==}, h5)), {==}))))

def Key(+x: Me.St) -> U32:
  Kh(Tl.D(x, Ma.Code()), Tl.D(x, Ma.XHi()), Tl.D(x, Ma.YHi()))

def frame.in(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +l: Tl.Long(Me.St{vs, bs})) -> {L.Is(G.IsFrame(G.V(G.KH())), n, Kd.Keys(n, Me.St{vs, bs})) == J.Jump.is_frame(Key(Me.St{vs, bs})) : Bool}:
  +x = {Me.St{vs, bs} : Me.St}
  +ks = {Keyed(vs, Tl.D(x, Ma.Code()), Tl.D(x, Ma.XL()), Tl.D(x, Ma.XHi()), Tl.D(x, Ma.YL()), Tl.D(x, Ma.YHi()), Tl.D(x, Ma.PD())) : Vs()}
  +e = {V.from(L.Keys.code(), n, x, Me.St{ks, bs}, x, keyed(n, vs, bs, Tl.D(x, Ma.Code()), Tl.D(x, Ma.XL()), Tl.D(x, Ma.XHi()), Tl.D(x, Ma.YL()), Tl.D(x, Ma.YHi()), Tl.D(x, Ma.PD()), Tl.has(x, Ma.Code(), l, {==}), Tl.has(x, Ma.XL(), l, {==}), Tl.has(x, Ma.XHi(), l, {==}), Tl.has(x, Ma.YL(), l, {==}), Tl.has(x, Ma.YHi(), l, {==}), Tl.has(x, Ma.PD(), l, {==}))) : {Kd.Keys(n, x) == Me.St{ks, bs} : Me.St}}
  +us = {[Le.Known{G.KF(), Me.Pick(Me.Bit(U32.is_eq(Tl.D(x, Ma.Code()), 66)), Tl.D(x, Ma.XL()), Tl.D(x, Ma.PD()))}, Le.Known{G.KH(), Key(x)}, Le.Known{G.KL(), Me.Pick(One(Tl.D(x, Ma.Code())), Tl.D(x, Ma.XL()), Tl.D(x, Ma.YL()))}] : Le.Sets()}
  +lk = {(%e : Tl.Long(_); Vd.len.keys(n, x, l)) : Tl.Long(Me.St{ks, bs})}
  %Equal.sym(Me.St, Kd.Keys(n, x), Me.St{ks, bs}, e) : {L.Is(G.IsFrame(G.V(G.KH())), n, _) == J.Jump.is_frame(Key(x)) : Bool}
  Vd.bit(G.IsFrame(G.V(G.KH())), n, Me.St{ks, bs}, J.Jump.is_frame(Key(x)), lk, Vd.frame(n, ks, bs, Key(x), Le.knows(us, vs, G.KH(), Key(x), T.room(vs, l), {==}, {==})))

def frame.is(+n: U32, x: Me.St, +l: Tl.Long(x)) -> {L.Is(G.IsFrame(G.V(G.KH())), n, Kd.Keys(n, x)) == J.Jump.is_frame(Key(x)) : Bool}:
  match x l:
    case Me.St{+vs, +bs} +l:
      frame.in(n, vs, bs, l)

def key.same(+a: U32, +b: U32, +c: U32, +d: U32, +e: U32, +f: U32, +h1: {a == d : U32}, +h2: {b == e : U32}, +h3: {c == f : U32}) -> {J.Jump.is_frame(Kh(a, b, c)) == J.Jump.is_frame(Kh(d, e, f)) : Bool}:
  %h1 : {J.Jump.is_frame(Kh(a, b, c)) == J.Jump.is_frame(Kh(_, e, f)) : Bool}
  %h2 : {J.Jump.is_frame(Kh(a, b, c)) == J.Jump.is_frame(Kh(a, _, f)) : Bool}
  %h3 : {J.Jump.is_frame(Kh(a, b, c)) == J.Jump.is_frame(Kh(a, b, _)) : Bool}
  {==}

# LEMMA. x: after the head; the mark leaves the words of the key
def framed(+o: Ma.Op, +n: U32, +x: Me.St, +l: Tl.Long(x), +w1: {Nm.Never(G.Group.op(o), Ma.Code()) == True{} : Bool}, +w2: {Nm.Never(G.Group.op(o), Ma.XHi()) == True{} : Bool}, +w3: {Nm.Never(G.Group.op(o), Ma.YHi()) == True{} : Bool}) ->
  {L.Is(G.IsFrame(G.V(G.KH())), n, Kd.Keys(n, Kd.Op(o, n, x))) == L.Is(G.IsFrame(G.V(G.KH())), n, Kd.Keys(n, x)) : Bool}:
  +y = Kd.Op(o, n, x)
  +fr = {G.IsFrame(G.V(G.KH())) : Sh.Exp}
  Equal.trans(Bool, L.Is(fr, n, Kd.Keys(n, y)), J.Jump.is_frame(Key(y)), L.Is(fr, n, Kd.Keys(n, x)), frame.is(n, y, Vd.len.op(o, n, x, l)),
    Equal.trans(Bool, J.Jump.is_frame(Key(y)), J.Jump.is_frame(Key(x)), L.Is(fr, n, Kd.Keys(n, x)),
      key.same(Tl.D(y, Ma.Code()), Tl.D(y, Ma.XHi()), Tl.D(y, Ma.YHi()), Tl.D(x, Ma.Code()), Tl.D(x, Ma.XHi()), Tl.D(x, Ma.YHi()), Vd.stay(G.Group.op(o), n, x, Ma.Code(), w1), Vd.stay(G.Group.op(o), n, x, Ma.XHi(), w2), Vd.stay(G.Group.op(o), n, x, Ma.YHi(), w3)),
      Equal.sym(Bool, L.Is(fr, n, Kd.Keys(n, x)), J.Jump.is_frame(Key(x)), frame.is(n, x, l))))
