# No helper gives up in a turn of a lane that goes on
# ===================================================
#
# N.Poor of ./lanes_now.bend, which each turn of a walk says for a helper: its instruction is no flat_set, and no flat_get of a word that it does not have. The pass of the lane does not fail (Goes of ./lanes_inside_quit.bend), so this is so.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/turn_same.bend as Ts
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_own_rule.bend as Os
import ./lanes_block.bend as Bl
import ./lanes_track.bend as Tr
import ./lanes_inside_mute.bend as Mu
import ./lanes_inside_head.bend as Hd
import ./lanes_inside_quit.bend as Qu
import ./lanes_inside_headed.bend as Hx
import ./lanes_inside_ended.bend as En
import ./lanes_lane.bend as L
import ../../Machine/proofs/lane_same.bend as La
import ./lanes_sprung.bend as Spr
import ./lanes_over_run.bend as Ov
import ../../../../Shared/proofs/half.bend as Hf
import ../../../../Shared/proofs/u32.bend as U32p


def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# The word that flat_get reads is one of the first ones
# -----------------------------------------------------

def ge.lt(c: Cmp, h: Yes(Cmp.is_ge(c))) -> {Cmp.is_lt(c) == False{} : Bool}:
  match c h:
    case LT{} h:
      K.ff({True{} == False{} : Bool}, h)
    case EQ{} _:
      {==}
    case GT{} _:
      {==}

def Near() -> Sh.Exp:
  Ma.Lt(Ma.X(), Ma.K(64))

def Real() -> Sh.Exp:
  Ma.Ne(Ma.X(), Ma.K(8))

def zero.no(-X: Type, +y: U32, +n: Yes(U32.is_ne(y, 0)), +e: {y == 0 : U32}) -> X:
  K.ff(X, (%e : Yes(U32.is_ne(_, 0)); n))

# one side is 0, so the test is 0
def both.zero(+a: U32, +b: U32, +vs: Vs(), +m: Mm.Buffers, +y: U32, +ha: R.Is(Near(), vs, m, a), +hb: R.Is(Real(), vs, m, b), +z: {U32.and(a, b) == 0 : U32}, +h: R.Is(Gt.Arrays.test(), vs, m, y), +n: Yes(U32.is_ne(y, 0))) -> Empty:
  zero.no(Empty, y, n, Spr.and.right(Ma.Ne(G.Lent(), Ma.K(0)), Ma.And(Near(), Real()), vs, m, y, R.bin(Sh.Bin.and{}, Near(), Real(), vs, m, a, b, 0, ha, hb, (%Equal.sym(U32, U32.and(a, b), 0, z) : {Some{_} == Some{0} : Mu()}; {==})), h))

def below(b: Bool, +vs: Vs(), +m: Mm.Buffers, +z: U32, +y: U32, +hz: R.Is(Ma.X(), vs, m, z), +h: R.Is(Gt.Arrays.test(), vs, m, y), +n: Yes(U32.is_ne(y, 0)), +e: {U32.is_ge(z, 64) == b : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      +l = {ge.lt(U32.cmp(z, 64), e) : {U32.is_lt(z, 64) == False{} : Bool}}
      +ha = {R.bin(Sh.Bin.lt{}, Ma.X(), Ma.K(64), vs, m, z, 64, 0, hz, {==}, (%Equal.sym(Bool, U32.is_lt(z, 64), False{}, l) : {Some{Me.Bit(_)} == Some{0} : Mu()}; {==})) : R.Is(Near(), vs, m, 0)}
      Empty.absurd({True{} == False{} : Bool}, both.zero(0, Me.Bit(U32.is_ne(z, 8)), vs, m, y, ha, R.bin(Sh.Bin.ne{}, Ma.X(), Ma.K(8), vs, m, z, 8, Me.Bit(U32.is_ne(z, 8)), hz, {==}, {==}), Spr.zero.and(Me.Bit(U32.is_ne(z, 8))), h, n))

def eight(b: Bool, +vs: Vs(), +m: Mm.Buffers, +z: U32, +y: U32, +hz: R.Is(Ma.X(), vs, m, z), +h: R.Is(Gt.Arrays.test(), vs, m, y), +n: Yes(U32.is_ne(y, 0)), +e: {U32.is_eq(z, 8) == b : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      +a = {Me.Bit(U32.is_lt(z, 64)) : U32}
      +hb = {R.bin(Sh.Bin.ne{}, Ma.X(), Ma.K(8), vs, m, z, 8, 0, hz, {==}, (%Equal.sym(U32, z, 8, U32p.u32.eq(z, 8, e)) : {Some{Me.Bit(U32.is_ne(_, 8))} == Some{0} : Mu()}; {==})) : R.Is(Real(), vs, m, 0)}
      Empty.absurd({True{} == False{} : Bool}, both.zero(a, 0, vs, m, y, R.bin(Sh.Bin.lt{}, Ma.X(), Ma.K(64), vs, m, z, 64, a, hz, {==}, {==}), hb, Hf.u32.and.zero(a), h, n))

# The test of N.Gives.out
# -----------------------

def or.zero(+a: U32, +b: U32, +e: {a == 0 : U32}, +f: {b == 0 : U32}) -> {U32.or(a, b) == 0 : U32}:
  %Equal.sym(U32, a, 0, e) : {U32.or(_, b) == 0 : U32}
  %Equal.sym(U32, b, 0, f) : {U32.or(0, _) == 0 : U32}
  {==}

def bit.zero(+b: Bool, +e: {b == False{} : Bool}) -> {Me.Bit(b) == 0 : U32}:
  %Equal.sym(Bool, b, False{}, e) : {Me.Bit(_) == 0 : U32}
  {==}

def get.zero(+c: U32, +z: U32, h: Gc.Alt({U32.is_eq(c, 43) == False{} : Bool}, Gc.And({U32.is_ge(z, 64) == False{} : Bool}, {U32.is_eq(z, 8) == False{} : Bool}))) -> {U32.and(Me.Bit(U32.is_eq(c, 43)), U32.or(Me.Bit(U32.is_ge(z, 64)), Me.Bit(U32.is_eq(z, 8)))) == 0 : U32}:
  match h:
    case Inl{+e}:
      %Equal.sym(Bool, U32.is_eq(c, 43), False{}, e) : {U32.and(Me.Bit(_), U32.or(Me.Bit(U32.is_ge(z, 64)), Me.Bit(U32.is_eq(z, 8)))) == 0 : U32}
      Spr.zero.and(U32.or(Me.Bit(U32.is_ge(z, 64)), Me.Bit(U32.is_eq(z, 8))))
    case Inr{Tuple{+e, +f}}:
      %Equal.sym(U32, U32.or(Me.Bit(U32.is_ge(z, 64)), Me.Bit(U32.is_eq(z, 8))), 0, or.zero(Me.Bit(U32.is_ge(z, 64)), Me.Bit(U32.is_eq(z, 8)), bit.zero(U32.is_ge(z, 64), e), bit.zero(U32.is_eq(z, 8), f))) : {U32.and(Me.Bit(U32.is_eq(c, 43)), _) == 0 : U32}
      Hf.u32.and.zero(Me.Bit(U32.is_eq(c, 43)))

# the code is not 57; and it is not 43, or the word z is one of the first
def out(+ws: Vs(), +u: Mm.Buffers, +c: U32, +z: U32, +hc: R.Is(Ma.V(Ma.Code()), ws, u, c), +hz: R.Is(Ma.X(), ws, u, z), +n: {U32.is_eq(c, 57) == False{} : Bool}, h: Gc.Alt({U32.is_eq(c, 43) == False{} : Bool}, Gc.And({U32.is_ge(z, 64) == False{} : Bool}, {U32.is_eq(z, 8) == False{} : Bool}))) -> R.Is(N.Gives.out(), ws, u, 0):
  +a = {Me.Bit(U32.is_eq(c, 57)) : U32}
  +b = {Me.Bit(U32.is_eq(c, 43)) : U32}
  +i = {Me.Bit(U32.is_ge(z, 64)) : U32}
  +j = {Me.Bit(U32.is_eq(z, 8)) : U32}
  +t = {R.bin(Sh.Bin.or{}, Ma.Ge(Ma.X(), Ma.K(64)), Ma.Eq(Ma.X(), Ma.K(8)), ws, u, i, j, U32.or(i, j), R.bin(Sh.Bin.ge{}, Ma.X(), Ma.K(64), ws, u, z, 64, i, hz, {==}, {==}), R.bin(Sh.Bin.eq{}, Ma.X(), Ma.K(8), ws, u, z, 8, j, hz, {==}, {==}), {==}) : R.Is(Ma.Join(Ma.Ge(Ma.X(), Ma.K(64)), Ma.Eq(Ma.X(), Ma.K(8))), ws, u, U32.or(i, j))}
  +r = {R.bin(Sh.Bin.and{}, G.Op.is(Ma.Op.flat_get{}), Ma.Join(Ma.Ge(Ma.X(), Ma.K(64)), Ma.Eq(Ma.X(), Ma.K(8))), ws, u, b, U32.or(i, j), U32.and(b, U32.or(i, j)), R.bin(Sh.Bin.eq{}, Ma.V(Ma.Code()), Ma.K(43), ws, u, c, 43, b, hc, {==}, {==}), t, {==}) : R.Is(Ma.And(G.Op.is(Ma.Op.flat_get{}), Ma.Join(Ma.Ge(Ma.X(), Ma.K(64)), Ma.Eq(Ma.X(), Ma.K(8)))), ws, u, U32.and(b, U32.or(i, j)))}
  +y = {U32.or(a, U32.and(b, U32.or(i, j))) : U32}
  +o = {R.bin(Sh.Bin.or{}, G.Op.is(Ma.Op.flat_set{}), Ma.And(G.Op.is(Ma.Op.flat_get{}), Ma.Join(Ma.Ge(Ma.X(), Ma.K(64)), Ma.Eq(Ma.X(), Ma.K(8)))), ws, u, a, U32.and(b, U32.or(i, j)), y, R.bin(Sh.Bin.eq{}, Ma.V(Ma.Code()), Ma.K(57), ws, u, c, 57, a, hc, {==}, {==}), r, {==}) : R.Is(N.Gives.out(), ws, u, y)}
  %(or.zero(a, U32.and(b, U32.or(i, j)), bit.zero(U32.is_eq(c, 57), n), get.zero(c, z, h)) : {y == 0 : U32}) : R.Is(N.Gives.out(), ws, u, _)
  o

# At flat_get the turn leaves the word X
# --------------------------------------

def Get() -> U32:
  Ma.Op.number(Ma.Op.flat_get{})

def mid.get(+ys: Vs(), +z: Mm.Buffers, +a: R.Is(Ks.Tested.e1(), ys, z, 0), +b: R.Is(Ks.Tested.e2(), ys, z, 1)) -> {R.Run(Ma.Tested(Ks.Turn.tail()), 0, 0, ys, z) == R.Then(R.Run(Ma.Given(), 0, 0, ys, z), Ks.Turn.tail(), 0, 0) : R.End()}:
  +Q = R.Then(R.Run(Ma.Given(), 0, 0, ys, z), Ks.Turn.tail(), 0, 0)
  +two = {Sh.Code.if{Ks.Tested.e2(), Ma.End(), Ma.Floats(), Ma.Given()} : Sh.Code}
  R.if.no(r => {r == Q : R.End()}, Ks.Tested.e1(), Ks.Tested.b1(), two, Ks.Turn.tail(), 0, 0, ys, z, 0, a, {==}, 
    R.if.yes(r => {R.Then(r, Ks.Turn.tail(), 0, 0) == Q : R.End()}, Ks.Tested.e2(), Ma.End(), Ma.Floats(), Ma.Given(), 0, 0, ys, z, 1, b, {==}, {==}))

def tail.x(+ys: Vs(), +z: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +x: U32, +hn: R.Is(Mu.Num(), ys, z, Get()), +hx: La.V(ys, Ma.XL(), x), run: Gt.Runs(Ma.Tested(Ks.Turn.tail()), 0, 0, ys, z, ws, u)) -> La.V(ws, Ma.XL(), x):
  +a = {R.bin(Sh.Bin.lt{}, Mu.Num(), Ma.K(6), ys, z, Get(), 6, 0, hn, {==}, {==}) : R.Is(Ks.Tested.e1(), ys, z, 0)}
  +b = {R.bin(Sh.Bin.lt{}, Mu.Num(), Ma.K(71), ys, z, Get(), 71, 1, hn, {==}, {==}) : R.Is(Ks.Tested.e2(), ys, z, 1)}
  C.ran(La.V(ws, Ma.XL(), x), R.Run(Ma.Given(), 0, 0, ys, z), xs => ds => R.Run(Ks.Turn.tail(), 0, 0, xs, ds), Me.St{ws, u},
    Equal.trans(R.End(), R.Then(R.Run(Ma.Given(), 0, 0, ys, z), Ks.Turn.tail(), 0, 0), R.Run(Ma.Tested(Ks.Turn.tail()), 0, 0, ys, z), Some{Me.St{ws, u}}, Equal.sym(R.End(), R.Run(Ma.Tested(Ks.Turn.tail()), 0, 0, ys, z), R.Then(R.Run(Ma.Given(), 0, 0, ys, z), Ks.Turn.tail(), 0, 0), mid.get(ys, z, a, b)), run),
    +xs => +ds => +p => +q => La.stays(Ks.Turn.tail(), 0, 0, Ma.XL(), x, xs, ds, ws, u, {==}, q, La.stays(Ma.Given(), 0, 0, Ma.XL(), x, ys, z, xs, ds, {==}, p, hx)))

# the word X after the turn of flat_get is the word X before the operation
def get.x(+xs: Vs(), +y: Mm.Buffers, +ys: Vs(), +z: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +x: U32, +c: U32, +k: U32, +ek: {k == Get() : U32}, +hc: La.V(xs, Ma.Code(), c), +hk: {U32.and(c, 127) == k : U32}, +hx: La.V(xs, Ma.XL(), x), +ca: {R.Run(Ma.Ops.cases(Ma.Ops.all()), k, 0, xs, y) == Some{Me.St{ys, z}} : R.End()}, +run: Gt.Runs(Ma.Tested(Ks.Turn.tail()), 0, 0, ys, z, ws, u)) -> La.V(ws, Ma.XL(), x):
  +ca1 = {(%ek : {R.Run(Ma.Ops.cases(Ma.Ops.all()), _, 0, xs, y) == Some{Me.St{ys, z}} : R.End()}; ca) : Gt.Runs(Ma.Op.code(Ma.Op.flat_get{}), 43, 43, xs, y, ys, z)}
  +hc1 = {La.stays(Ma.Op.code(Ma.Op.flat_get{}), 43, 43, Ma.Code(), c, xs, y, ys, z, {==}, ca1, hc) : La.V(ys, Ma.Code(), c)}
  +hn = {Ov.code.is(ys, z, c, hc1) : R.Is(Mu.Num(), ys, z, U32.and(c, 127))}
  tail.x(ys, z, ws, u, x, (%Equal.trans(U32, U32.and(c, 127), k, Get(), hk, ek) : R.Is(Mu.Num(), ys, z, _); hn), La.stays(Ma.Op.code(Ma.Op.flat_get{}), 43, 43, Ma.XL(), x, xs, y, ys, z, {==}, ca1, hx), run)

# The parts of a turn
# -------------------

def sw.run(+vs: Vs(), +w: Mm.Buffers, +xs: Vs(), +y: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +h: Gt.Runs(Ks.Turn.head(), 0, 0, vs, w, xs, y), +run: Gt.Runs(Ma.Turn(), 0, 0, vs, w, ws, u)) -> Gt.Runs(Ks.Turn.sw(), 0, 0, xs, y, ws, u):
  +Q = R.Run(Ks.Turn.sw(), 0, 0, xs, y)
  Equal.trans(R.End(), Q, R.Run(Ma.Turn(), 0, 0, vs, w), Some{Me.St{ws, u}}, 
    (%Equal.sym(R.End(), R.Run(Ma.Turn(), 0, 0, vs, w), R.Then(R.Run(Ks.Turn.head(), 0, 0, vs, w), Ks.Turn.sw(), 0, 0), Ts.turn.split(vs, w)) : {Q == _ : R.End()}; R.then(r => {Q == r : R.End()}, R.Run(Ks.Turn.head(), 0, 0, vs, w), Ks.Turn.sw(), 0, 0, xs, y, h, {==})), run)

def tail.run(+xs: Vs(), +y: Mm.Buffers, +k: U32, +ys: Vs(), +z: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +a: R.Is(Mu.Num(), xs, y, k), +ca: {R.Run(Ma.Ops.cases(Ma.Ops.all()), k, 0, xs, y) == Some{Me.St{ys, z}} : R.End()}, +run: Gt.Runs(Ks.Turn.sw(), 0, 0, xs, y, ws, u)) -> Gt.Runs(Ma.Tested(Ks.Turn.tail()), 0, 0, ys, z, ws, u):
  +Q = R.Run(Ma.Tested(Ks.Turn.tail()), 0, 0, ys, z)
  Equal.trans(R.End(), Q, R.Run(Ks.Turn.sw(), 0, 0, xs, y), Some{Me.St{ws, u}}, 
    R.switch(r => {Q == r : R.End()}, Mu.Num(), Ma.Ops.cases(Ma.Ops.all()), Ma.Tested(Ks.Turn.tail()), 0, 0, xs, y, k, a, R.then(r => {Q == r : R.End()}, R.Run(Ma.Ops.cases(Ma.Ops.all()), k, 0, xs, y), Ma.Tested(Ks.Turn.tail()), 0, 0, ys, z, ca, {==})), run)

# The lane is a helper
# --------------------

def num.of(+c: U32, +k: U32, +n: U32, +e: {U32.is_eq(c, n) == True{} : Bool}, +hk: {U32.and(c, 127) == k : U32}, +sm: {U32.and(n, 127) == n : U32}) -> {k == n : U32}:
  Equal.trans(U32, k, U32.and(c, 127), n, Equal.sym(U32, U32.and(c, 127), k, hk), (%Equal.sym(U32, c, n, U32p.u32.eq(c, n, e)) : {U32.and(_, 127) == n : U32}; sm))

def not.set(b: Bool, +c: U32, +k: U32, +n: U32, +vm: Vs(), +more: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +wd: U32, +me: U32, +us: Vs(), +la: Qu.Lane(vm, more, v, bs, start, size, wd, me), +ne: Qu.Help.er(me), +mu: Qu.Goes(L.Deed.of(n, Me.St{Gt.Lane.vars(vm, more), bs})), +h: Gt.Runs(Ks.Turn.head(), 0, 0, vm, v, us, v), +a: R.Is(Mu.Num(), us, v, k), +hk: {U32.and(c, 127) == k : U32}, +e: {U32.is_eq(c, 57) == b : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, Qu.set(n, vm, more, v, bs, start, size, wd, me, us, v, la, ne, mu, h, (%num.of(c, k, 57, e, hk, {==}) : R.Is(Mu.Num(), us, v, _); a)))

def near.of(+us: Vs(), +more: Vs(), +v: Mm.Buffers, +z: U32, +hz: R.Is(Ma.X(), us, v, z), h: Mu.Header(Gt.Lane.vars(us, more), v)) -> Gc.And({U32.is_ge(z, 64) == False{} : Bool}, {U32.is_eq(z, 8) == False{} : Bool}):
  (+y, h1) = h
  (+hy, +ny) = h1
  +hw = {Gt.wide.exp(Ma.X(), us, more, v, z, hz) : R.Is(Ma.X(), Gt.Lane.vars(us, more), v, z)}
  (below(U32.is_ge(z, 64), Gt.Lane.vars(us, more), v, z, y, hw, hy, ny, {==}), eight(U32.is_eq(z, 8), Gt.Lane.vars(us, more), v, z, y, hw, hy, ny, {==}))

def not.far(b: Bool, +c: U32, +k: U32, +x: U32, +z: U32, +n: U32, +vm: Vs(), +more: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +wd: U32, +me: U32, +us: Vs(), +xs: Vs(), +w: Mm.Buffers, +ys: Vs(), +zb: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +la: Qu.Lane(vm, more, v, bs, start, size, wd, me), +ne: Qu.Help.er(me), +mu: Qu.Goes(L.Deed.of(n, Me.St{Gt.Lane.vars(vm, more), bs})), +h: Gt.Runs(Ks.Turn.head(), 0, 0, vm, v, us, v), +a: R.Is(Mu.Num(), us, v, k),
  +hk: {U32.and(c, 127) == k : U32}, +hc: La.V(xs, Ma.Code(), c), +hx: La.V(xs, Ma.XL(), x), +hu: R.Is(Ma.X(), us, v, x), +hz: La.V(ws, Ma.XL(), z), +ca: {R.Run(Ma.Ops.cases(Ma.Ops.all()), k, 0, xs, w) == Some{Me.St{ys, zb}} : R.End()}, +run: Gt.Runs(Ma.Tested(Ks.Turn.tail()), 0, 0, ys, zb, ws, u), +e: {U32.is_eq(c, 43) == b : Bool}) -> Gc.Alt({b == False{} : Bool}, Gc.And({U32.is_ge(z, 64) == False{} : Bool}, {U32.is_eq(z, 8) == False{} : Bool})):
  match b:
    case False{}:
      Inl{{==}}
    case True{}:
      +ek = {num.of(c, k, 43, e, hk, {==}) : {k == Get() : U32}}
      +xz = {Tr.at.one(x, z, Me.At(U32, ws, Ma.XL(), 0), get.x(xs, w, ys, zb, ws, u, x, c, k, ek, hc, hk, hx, ca, run), hz) : {x == z : U32}}
      Inr{(%xz : Gc.And({U32.is_ge(_, 64) == False{} : Bool}, {U32.is_eq(_, 8) == False{} : Bool}); near.of(us, more, v, x, hu, Qu.get(n, vm, more, v, bs, start, size, wd, me, us, v, la, ne, mu, h, (%ek : R.Is(Mu.Num(), us, v, _); a))))}

def poor.vals(+vs: Vs(), +vm: Vs(), +w: Mm.Buffers, +v: Mm.Buffers, +k: U32, +xs: Vs(), +us: Vs(), +ys: Vs(), +zb: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +n: U32, +more: Vs(), +bs: Mm.Buffers, +start: U32, +size: Nat, +wd: U32, +me: U32, +la: Qu.Lane(vm, more, v, bs, start, size, wd, me), +ne: Qu.Help.er(me), +mu: Qu.Goes(L.Deed.of(n, Me.St{Gt.Lane.vars(vm, more), bs})),
  +r: Gt.Runs(Ks.Turn.head(), 0, 0, vm, v, us, v), +a: R.Is(Mu.Num(), xs, w, k), +a2: R.Is(Mu.Num(), us, v, k), +q: {Ts.Only(xs, Ts.Seen()) == Ts.Only(us, Ts.Seen()) : Vs()}, +ca: {R.Run(Ma.Ops.cases(Ma.Ops.all()), k, 0, xs, w) == Some{Me.St{ys, zb}} : R.End()}, +sr: Gt.Runs(Ks.Turn.sw(), 0, 0, xs, w, ws, u),
  c: Sigma<&2, &2, U32, c => R.Is(Ma.V(Ma.Code()), xs, w, c)>, x: Sigma<&2, &2, U32, x => R.Is(Ma.X(), xs, w, x)>, z: Sigma<&2, &2, U32, z => R.Is(Ma.X(), ws, u, z)>) -> R.Is(N.Gives.out(), ws, u, 0):
  (+c0, +hc) = c
  (+x0, +hx) = x
  (+z0, +hz) = z
  +hk = {Tr.at.one(U32.and(c0, 127), k, Me.Exp.eval(Mu.Num(), 0, xs, w), Ov.code.is(xs, w, c0, hc), a) : {U32.and(c0, 127) == k : U32}}
  out(ws, u, c0, z0, La.stays(Ks.Turn.sw(), 0, 0, Ma.Code(), c0, xs, w, ws, u, {==}, sr, hc), hz, not.set(U32.is_eq(c0, 57), c0, k, n, vm, more, v, bs, start, size, wd, me, us, la, ne, mu, r, a2, hk, {==}),
    not.far(U32.is_eq(c0, 43), c0, k, x0, z0, n, vm, more, v, bs, start, size, wd, me, us, xs, w, ys, zb, ws, u, la, ne, mu, r, a2, hk, hc, hx, Ts.value(Ma.X(), Ts.Seen(), xs, us, v, x0, {==}, q, hx), hz, ca, tail.run(xs, w, k, ys, zb, ws, u, a, ca, sr), {==}))

def poor.head(+vs: Vs(), +vm: Vs(), +w: Mm.Buffers, +v: Mm.Buffers, +k: U32, +xs: Vs(), +ys: Vs(), +zb: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +n: U32, +more: Vs(), +bs: Mm.Buffers, +start: U32, +size: Nat, +wd: U32, +me: U32, +la: Qu.Lane(vm, more, v, bs, start, size, wd, me), +ne: Qu.Help.er(me), +mu: Qu.Goes(L.Deed.of(n, Me.St{Gt.Lane.vars(vm, more), bs})),
  +ca: {R.Run(Ma.Ops.cases(Ma.Ops.all()), k, 0, xs, w) == Some{Me.St{ys, zb}} : R.End()}, +run: Gt.Runs(Ma.Turn(), 0, 0, vs, w, ws, u), h: Hp.Ex(Vs(), us => Hx.Head(vs, vm, w, v, k, xs, us))) -> R.Is(N.Gives.out(), ws, u, 0):
  (+us, h1) = h
  ((+h, +r), ((+a, +a2), (+q, (+fx, +fu)))) = h1
  +sr = {sw.run(vs, w, xs, w, ws, u, h, run) : Gt.Runs(Ks.Turn.sw(), 0, 0, xs, w, ws, u)}
  +fw = {Gt.wide.full(Ks.Turn.sw(), 0, 0, xs, w, ws, u, {==}, fx, sr) : Gt.Full(ws)}
  poor.vals(vs, vm, w, v, k, xs, us, ys, zb, ws, u, n, more, bs, start, size, wd, me, la, ne, mu, r, a, a2, q, ca, sr, La.total(Ma.V(Ma.Code()), xs, w, {==}, Ov.fits.full(xs, fx)), La.total(Ma.X(), xs, w, {==}, Ov.fits.full(xs, fx)), La.total(Ma.X(), ws, u, {==}, Ov.fits.full(ws, fw)))

def poor.mid(+n9: Nat, +g: N.Prog, +x: Ss.Fix, +l: Nat, +cs: S.Cells, +m: Os.Words(), +ks: Os.Spots(), +s: S.Space, +p: Bl.Where, +ys: N.Halfs(), +n: Nat, +last: Bool, +zh: S.Cpu, +vs: Vs(), +vm: Vs(), +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +n1: U32, +more: Vs(), +bs: Mm.Buffers, +start: U32, +size: Nat, +wd: U32, +me: U32, +ws: Vs(), +u1: Mm.Buffers, +run: Gt.Runs(Ma.Turn(), 0, 0, vs, w, ws, u1), +f: Hx.Facts(n9, g, x, l, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v), +la: Qu.Lane(vm, more, v, bs, start, size, wd, me), +go: Qu.Goes(L.Deed.of(n1, Me.St{Gt.Lane.vars(vm, more), bs})), +ne: Qu.Help.er(me), h: Sigma<&2, &2, Gt.Mid, m0 => Gt.Mid.is(vs, w, m0)>) -> R.Is(N.Gives.out(), ws, u1, 0):
  match h:
    case Tuple{Gt.Mid{+k, +xs, +y, +ys1, +z}, Tuple{+h, Tuple{+a, +ca}}}:
      +e = Hd.still(vs, w, xs, y, h)
      poor.head(vs, vm, w, v, k, xs, ys1, z, ws, u1, n1, more, bs, start, size, wd, me, la, ne, go, (%e : {R.Run(Ma.Ops.cases(Ma.Ops.all()), k, 0, xs, _) == Some{Me.St{ys1, z}} : R.End()}; ca), run,
        Hx.head(n9, g, x, l, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v, k, xs, (%e : Gt.Runs(Ks.Turn.head(), 0, 0, vs, w, xs, _); h), (%e : R.Is(Mu.Num(), xs, _, k); a), f))

# LEMMA
def poor(+n9: Nat, +g: N.Prog, +x: Ss.Fix, +l: Nat, +cs: S.Cells, +m: Os.Words(), +ks: Os.Spots(), +s: S.Space, +p: Bl.Where, +ys: N.Halfs(), +n: Nat, +last: Bool, +zh: S.Cpu, +vs: Vs(), +vm: Vs(), +w: Mm.Buffers, +t: Mm.Buffers, +v: Mm.Buffers, +n1: U32, +more: Vs(), +bs: Mm.Buffers, +start: U32, +size: Nat, +wd: U32, +me: U32, +ws: Vs(), +u1: Mm.Buffers, +run: Gt.Runs(Ma.Turn(), 0, 0, vs, w, ws, u1), +f: Hx.Facts(n9, g, x, l, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v), +la: Qu.Lane(vm, more, v, bs, start, size, wd, me), +go: Qu.Goes(L.Deed.of(n1, Me.St{Gt.Lane.vars(vm, more), bs})), +ne: En.Num.of(l, me)) -> N.Poor(l, ws, u1):
  match l:
    case 0n:
      Unit{}
    case 1n+_:
      poor.mid(n9, g, x, l, cs, m, ks, s, p, ys, n, last, zh, vs, vm, w, t, v, n1, more, bs, start, size, wd, me, ws, u1, run, f, la, go, ne, Gt.mid(vs, w, Me.St{ws, u1}, run))
