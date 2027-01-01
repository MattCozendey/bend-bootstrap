# The head of a turn that gives a value to the watched frame
# =========================================================
#
# LEMMA heads: when the kind of the turn is pops or joins (Deeds of ./lanes_value_deed.bend), and the head of the turn runs on the view, then the turn says a jump that is sure (Heads of ./lanes_behind_lead.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/lane_same.bend as La
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/turn_same.bend as Ts
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_behind_lead.bend as Ld
import ./lanes_bulk.bend as Blk
import ./lanes_kinds.bend as Kd
import ./lanes_lane.bend as L
import ./lanes_now.bend as N
import ./lanes_on_view.bend as V
import ./lanes_state.bend as S
import ./lanes_steps.bend as T
import ./lanes_turn_last.bend as Tl
import ./lanes_value_deed.bend as Vd
import ./lanes_value_met.bend as Vm

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def ne.some(+b: Bool, +k: {b == False{} : Bool}) -> {Some{Me.Bit(Bool.not(b))} == Some{1} : Mu()}:
  Equal.cong(Bool, Mu(), c => Some{Me.Bit(Bool.not(c))}, b, False{}, k)

# the code is that of Goto, and the value is not the one of the collector
def sure(+xs: Vs(), +v: Mm.Buffers, +xh: U32, +hc: S.Vars.has(xs, Ma.Code(), 66), +hx: S.Vars.has(xs, Ma.XHi(), xh), +no: {U32.is_eq(xh, 1920) == False{} : Bool}) -> R.Is(N.Sure(), xs, v, 1):
  R.bin(Sh.Bin.or{}, Ma.And(G.Op.is(Ma.Op.goto_one{}), Ma.Ne(Ma.XH(), Ma.K(1920))), Ma.And(Ma.Shr(Ma.V(Ma.Code()), 7), Ma.Join(Ma.Eq(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.K(Ma.Op.number(Ma.Op.jump_one{}))), Ma.Eq(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.K(Ma.Op.number(Ma.Op.jump_two{}))))), xs, v, 1, 0, 1,
    R.bin(Sh.Bin.and{}, G.Op.is(Ma.Op.goto_one{}), Ma.Ne(Ma.XH(), Ma.K(1920)), xs, v, 1, 1, 1, R.bin(Sh.Bin.eq{}, Ma.V(Ma.Code()), Ma.K(66), xs, v, 66, 66, 1, hc, {==}, {==}), R.bin(Sh.Bin.ne{}, Ma.XH(), Ma.K(1920), xs, v, xh, 1920, 1, hx, {==}, ne.some(U32.is_eq(xh, 1920), no)), {==}),
    R.bin(Sh.Bin.and{}, Ma.Shr(Ma.V(Ma.Code()), 7), Ma.Join(Ma.Eq(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.K(63)), Ma.Eq(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.K(64))), xs, v, 0, 0, 0, R.bin(Sh.Bin.shr{}, Ma.V(Ma.Code()), Ma.K(7), xs, v, 66, 7, 0, hc, {==}, {==}),
      R.bin(Sh.Bin.or{}, Ma.Eq(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.K(63)), Ma.Eq(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.K(64)), xs, v, 0, 0, 0,
        R.bin(Sh.Bin.eq{}, Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.K(63), xs, v, 66, 63, 0, R.bin(Sh.Bin.and{}, Ma.V(Ma.Code()), Ma.K(127), xs, v, 66, 127, 66, hc, {==}, {==}), {==}, {==}),
        R.bin(Sh.Bin.eq{}, Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.K(64), xs, v, 66, 64, 0, R.bin(Sh.Bin.and{}, Ma.V(Ma.Code()), Ma.K(127), xs, v, 66, 127, 66, hc, {==}, {==}), {==}, {==}), {==}), {==}), {==})

# a variable of the machine, from those of the lane
def front(+xs: Vs(), +more: Vs(), +i: U32, +x: U32, +full: Gt.Full(xs), +o: Ts.Yes(Gt.Has(Gt.First(), i, 0)), h: S.Vars.has(Gt.Lane.vars(xs, more), i, x)) -> S.Vars.has(xs, i, x):
  Blk.front.at.of(xs, more, i, x, h, Ts.some(xs, i, 0, (%Equal.sym(Vs(), Gt.Shape(xs), Gt.First(), full) : Ts.Yes(Gt.Has(_, i, 0)); o)))

# the depth is 1 before the head too
def depth(+vm: Vs(), +v: Mm.Buffers, +xs: Vs(), +full: Gt.Full(vm), +hd: Gt.Runs(Ks.Turn.head(), 0, 0, vm, v, xs, v), +h: S.Vars.has(xs, Ma.Sp(), 1), s: Sigma<&2, &2, U32, y => {Me.At(U32, vm, Ma.Sp(), 0) == Some{y} : Mu()}>) -> S.Vars.has(vm, Ma.Sp(), 1):
  (+y, +a) = s
  %K.some.inj(U32, y, 1, Equal.trans(Mu(), Some{y}, Me.At(U32, xs, Ma.Sp(), 0), Some{1}, Equal.sym(Mu(), Me.At(U32, xs, Ma.Sp(), 0), Some{y}, La.stays(Ks.Turn.head(), 0, 0, Ma.Sp(), y, vm, v, xs, v, {==}, hd, a)), h)) : S.Vars.has(vm, Ma.Sp(), _)
  a

def heads.of(+kd: Nat, +n: U32, +vm: Vs(), +more: Vs(), +v: Mm.Buffers, +xs: Vs(), +b1: Mm.Buffers, +full: Gt.Full(vm), +hd: Gt.Runs(Ks.Turn.head(), 0, 0, vm, v, xs, v), +fx: Gt.Full(xs), +l: Tl.Long(Me.St{Gt.Lane.vars(xs, more), b1}), h: Vd.Value(kd, n, Me.St{Gt.Lane.vars(xs, more), b1})) -> Ld.Heads(v, vm, xs, 1):
  match h:
    case Tuple{Tuple{+hc, Tuple{_, Tuple{_, Tuple{_, Tuple{+no, _}}}}}, Tuple{_, Tuple{_, Tuple{+sa, _}}}}:
      +us = Gt.Lane.vars(xs, more)
      +r = {T.room(us, l) : Le.Room(us)}
      (hd, (sure(xs, v, T.D(us, Ma.XHi()), front(xs, more, Ma.Code(), 66, fx, {==}, (%hc : S.Vars.has(us, Ma.Code(), _); T.held(us, Ma.Code(), r, {==}))), front(xs, more, Ma.XHi(), T.D(us, Ma.XHi()), fx, {==}, T.held(us, Ma.XHi(), r, {==})), no),
        ({==}, depth(vm, v, xs, full, hd, front(xs, more, Ma.Sp(), 1, fx, {==}, Vm.safe(n, Me.St{us, b1}, l, sa)), Ts.some(vm, Ma.Sp(), 0, (%Equal.sym(Vs(), Gt.Shape(vm), Gt.First(), full) : Ts.Yes(Gt.Has(_, Ma.Sp(), 0)); {==}))))))

def heads.at(+kd: Nat, +n: U32, +vm: Vs(), +more: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +xs: Vs(), +full: Gt.Full(vm), +l: Tl.Long(Me.St{Gt.Lane.vars(vm, more), bs}), +hd: Gt.Runs(Ks.Turn.head(), 0, 0, vm, v, xs, v), e: V.Ended(L.Fetch.code(), n, Gt.Lane.vars(vm, more), bs, Gt.Lane.vars(xs, more), v, start, size), h: Vd.Value(kd, n, Kd.Fetched(n, Me.St{Gt.Lane.vars(vm, more), bs}))) -> Ld.Heads(v, vm, xs, 1):
  match e:
    case Tuple{+b1, Tuple{+e, _}}:
      +x = {Me.St{Gt.Lane.vars(vm, more), bs} : Me.St}
      +y = {Me.St{Gt.Lane.vars(xs, more), b1} : Me.St}
      +q = {V.from(L.Fetch.code(), n, x, y, x, e) : {L.From(L.Does(L.Fetch.code(), n, x), x) == y : Me.St}}
      heads.of(kd, n, vm, more, v, xs, b1, full, hd, Gt.wide.full(Ks.Turn.head(), 0, 0, vm, v, xs, v, {==}, full, hd), (%q : Tl.Long(_); Tl.len(L.Fetch.code(), n, x, l)), (%q : Vd.Value(kd, n, _); h))

# LEMMA
def heads(+kd: Nat, +n: U32, +vm: Vs(), +more: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +xs: Vs(), +full: Gt.Full(vm), +l: Tl.Long(Me.St{Gt.Lane.vars(vm, more), bs}), +se: V.Sees(Gt.Lane.vars(vm, more), v, bs, start, size), +hd: Gt.Runs(Ks.Turn.head(), 0, 0, vm, v, xs, v), h: Vd.Deeds(kd, n, Me.St{Gt.Lane.vars(vm, more), bs})) -> Ld.Heads(v, vm, xs, 1):
  (_, h) = h
  heads.at(kd, n, vm, more, v, bs, start, size, xs, full, l, hd, V.does(L.Fetch.code(), n, Gt.Lane.vars(vm, more), v, bs, Gt.Lane.vars(xs, more), v, start, size, {==}, se, Gt.wide.run(Ks.Turn.head(), 0, 0, vm, more, v, xs, v, {==}, full, hd)), h)
