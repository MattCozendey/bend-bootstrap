# A turn that is a jump that is sure
# ==================================
#
# From its head alone: the code and the word XH say that the jump is sure (N.Sure), and no operation changes them. LEMMA jumped: behind the whole turn the jump is still sure, the machine is at the same depth, and the status is there: it is 6, when the function takes another number of words, or not.

import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/lane_same.bend as La
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/turn_same.bend as Ts
import ../../Machine/proofs/writes.bend as W
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_behind_lane.bend as Bl
import ./lanes_behind_sure.bend as Su
import ./lanes_boots_act.bend as Ba
import ./lanes_now.bend as N
import ./lanes_sprung.bend as Sp
import ./lanes_state.bend as S

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

# The question of N.Sure, from the two words
# ------------------------------------------

def Ev(o: Sh.Bin, a: Mu(), +b: Mu()) -> Mu():
  Maybe.bind(&2, U32, U32, a, +x => Maybe.bind(&2, U32, U32, b, y => Me.Bin.eval(o, x, y)))

def Asks(+c: Mu(), +h: Mu()) -> Mu():
  Ev(Sh.Bin.or{}, Ev(Sh.Bin.and{}, Ev(Sh.Bin.eq{}, c, Some{66}), Ev(Sh.Bin.ne{}, h, Some{1920})),
    Ev(Sh.Bin.and{}, Ev(Sh.Bin.shr{}, c, Some{7}), Ev(Sh.Bin.or{}, Ev(Sh.Bin.eq{}, Ev(Sh.Bin.and{}, c, Some{127}), Some{63}), Ev(Sh.Bin.eq{}, Ev(Sh.Bin.and{}, c, Some{127}), Some{64}))))

def asks(+vs: Vs(), +m: Mm.Buffers) -> {Me.Exp.eval(N.Sure(), 0, vs, m) == Asks(Me.At(U32, vs, Ma.Code(), 0), Me.At(U32, vs, Ma.XHi(), 0)) : Mu()}:
  {==}

def word(+i: U32, +xs: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +ok: Ts.Yes(Ts.Code.keeps(Ks.Turn.sw(), i)), run: Gt.Runs(Ks.Turn.sw(), 0, 0, xs, v, ws, u)) -> {Me.At(U32, ws, i, 0) == Me.At(U32, xs, i, 0) : Mu()}:
  Ts.stays(Ks.Turn.sw(), 0, 0, i, xs, v, Me.St{ws, u}, ok, run)

def sure.at(+a: Mu(), +b: Mu(), +c: Mu(), +d: Mu(), +x: U32, e: {a == c : Mu()}, f: {b == d : Mu()}, h: {Asks(c, d) == Some{x} : Mu()}) -> {Asks(a, b) == Some{x} : Mu()}:
  %Equal.sym(Mu(), a, c, e) : {Asks(_, b) == Some{x} : Mu()}
  %Equal.sym(Mu(), b, d, f) : {Asks(c, _) == Some{x} : Mu()}
  h

# What a jump leaves
# ------------------

def Tail() -> Sh.Code:
  Ma.Tested(Ks.Turn.tail())

def Num() -> Sh.Exp:
  Ma.And(Ma.V(Ma.Code()), Ma.K(127))

def Middle() -> Sh.Code:
  Sh.Code.if{Ks.Tested.e2(), Ma.End(), Ma.Floats(), Ma.Given()}

def low(+xs: Vs(), +v: Mm.Buffers, +c: U32, +n: U32, +hc: La.V(xs, Ma.Code(), c), +e: {U32.and(c, 127) == n : U32}) -> R.Is(Num(), xs, v, n):
  %e : R.Is(Num(), xs, v, _)
  R.bin(Sh.Bin.and{}, Ma.V(Ma.Code()), Ma.K(127), xs, v, c, 127, U32.and(c, 127), hc, {==}, {==})

# the numbers between the tests and the floats
def Between(+n: U32) -> Data:
  Gc.And({U32.is_lt(n, 6) == False{} : Bool}, {U32.is_lt(n, 71) == True{} : Bool})

def bit(+b: Bool, +d: Bool, e: {b == d : Bool}) -> {Some{Me.Bit(b)} == Some{Me.Bit(d)} : Mu()}:
  %e : {Some{Me.Bit(b)} == Some{Me.Bit(_)} : Mu()}
  {==}

def middle(+ys: Vs(), +z: Mm.Buffers, +n: U32, +hn: R.Is(Num(), ys, z, n), +e: {U32.is_lt(n, 71) == True{} : Bool}) -> {R.Run(Middle(), 0, 0, ys, z) == R.Run(Ma.Given(), 0, 0, ys, z) : R.End()}:
  R.if.yes(q => {q == R.Run(Ma.Given(), 0, 0, ys, z) : R.End()}, Ks.Tested.e2(), Ma.End(), Ma.Floats(), Ma.Given(), 0, 0, ys, z, 1, R.bin(Sh.Bin.lt{}, Num(), Ma.K(71), ys, z, n, 71, 1, hn, {==}, bit(U32.is_lt(n, 71), True{}, e)), {==}, {==})

def tail(+ys: Vs(), +z: Mm.Buffers, +n: U32, +hn: R.Is(Num(), ys, z, n), b: Between(n)) -> {R.Run(Tail(), 0, 0, ys, z) == R.Then(R.Run(Ma.Given(), 0, 0, ys, z), Ks.Turn.tail(), 0, 0) : R.End()}:
  (+b1, +b2) = b
  +fin = {R.Then(R.Run(Ma.Given(), 0, 0, ys, z), Ks.Turn.tail(), 0, 0) : R.End()}
  R.if.no(q => {q == fin : R.End()}, Ks.Tested.e1(), Ks.Tested.b1(), Middle(), Ks.Turn.tail(), 0, 0, ys, z, 0, R.bin(Sh.Bin.lt{}, Num(), Ma.K(6), ys, z, n, 6, 0, hn, {==}, bit(U32.is_lt(n, 6), False{}, b1)), {==},
    (%Equal.sym(R.End(), R.Run(Middle(), 0, 0, ys, z), R.Run(Ma.Given(), 0, 0, ys, z), middle(ys, z, n, hn, b2)) : {R.Then(_, Ks.Turn.tail(), 0, 0) == fin : R.End()}; {==}))

def tail.stays(+i: U32, +x: U32, +ys: Vs(), +z: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +n: U32, +k1: Ts.Yes(Ts.Code.keeps(Ma.Given(), i)), +k2: Ts.Yes(Ts.Code.keeps(Ks.Turn.tail(), i)), +h: La.V(ys, i, x), +hn: R.Is(Num(), ys, z, n), b: Between(n), run: Gt.Runs(Tail(), 0, 0, ys, z, ws, u)) -> La.V(ws, i, x):
  C.ran(La.V(ws, i, x), R.Run(Ma.Given(), 0, 0, ys, z), as => ds => R.Run(Ks.Turn.tail(), 0, 0, as, ds), Me.St{ws, u}, (%tail(ys, z, n, hn, b) : {_ == Some{Me.St{ws, u}} : R.End()}; run),
    +as => +ds => +p => +r => La.stays(Ks.Turn.tail(), 0, 0, i, x, as, ds, ws, u, k2, r, La.stays(Ma.Given(), 0, 0, i, x, ys, z, as, ds, k1, p, h)))

def then(+d: Sh.Code, +i: U32, +n: U32, +xs: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +c: U32, +x: U32, +k: Ts.Yes(Ts.Code.keeps(d, i)), +kc: Ts.Yes(Ts.Code.keeps(d, Ma.Code())), +k1: Ts.Yes(Ts.Code.keeps(Ma.Given(), i)), +k2: Ts.Yes(Ts.Code.keeps(Ks.Turn.tail(), i)), +h: La.V(xs, i, x), +hc: La.V(xs, Ma.Code(), c), +e: {U32.and(c, 127) == n : U32}, +b: Between(n),
  +run: {R.Then(R.Run(d, n, n, xs, v), Tail(), 0, 0) == Some{Me.St{ws, u}} : R.End()}) -> La.V(ws, i, x):
  C.ran(La.V(ws, i, x), R.Run(d, n, n, xs, v), ys => ds => R.Run(Tail(), 0, 0, ys, ds), Me.St{ws, u}, run,
    +ys => +ds => +p => +r => tail.stays(i, x, ys, ds, ws, u, n, k1, k2, La.stays(d, n, n, i, x, xs, v, ys, ds, k, p, h), low(ys, ds, c, n, La.stays(d, n, n, Ma.Code(), c, xs, v, ys, ds, kc, p, hc), e), b, r))

def at.goto(+xs: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +c: U32, +i: U32, +x: U32, +k: Ts.Yes(Ts.Code.keeps(Ma.Op.code(Ma.Op.goto_one{}), i)), +k1: Ts.Yes(Ts.Code.keeps(Ma.Given(), i)), +k2: Ts.Yes(Ts.Code.keeps(Ks.Turn.tail(), i)), +h: La.V(xs, i, x), +hc: La.V(xs, Ma.Code(), c), +e: {U32.and(c, 127) == 66 : U32}, +run: Gt.Runs(Ks.Turn.sw(), 0, 0, xs, v, ws, u)) -> La.V(ws, i, x):
  then(Ma.Op.code(Ma.Op.goto_one{}), i, 66, xs, v, ws, u, c, x, k, {==}, k1, k2, h, hc, e, ({==}, {==}),
    Equal.trans(R.End(), R.Then(R.Run(Ma.Op.code(Ma.Op.goto_one{}), 66, 66, xs, v), Tail(), 0, 0), R.Run(Ks.Turn.sw(), 0, 0, xs, v), Some{Me.St{ws, u}},
      R.switch(q => {R.Then(R.Run(Ma.Op.code(Ma.Op.goto_one{}), 66, 66, xs, v), Tail(), 0, 0) == q : R.End()}, Num(), Ma.Ops.cases(Ma.Ops.all()), Tail(), 0, 0, xs, v, 66, low(xs, v, c, 66, hc, e), {==}), run))

def at.one(+xs: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +c: U32, +i: U32, +x: U32, +k: Ts.Yes(Ts.Code.keeps(Ma.Op.code(Ma.Op.jump_one{}), i)), +k1: Ts.Yes(Ts.Code.keeps(Ma.Given(), i)), +k2: Ts.Yes(Ts.Code.keeps(Ks.Turn.tail(), i)), +h: La.V(xs, i, x), +hc: La.V(xs, Ma.Code(), c), +e: {U32.and(c, 127) == 63 : U32}, +run: Gt.Runs(Ks.Turn.sw(), 0, 0, xs, v, ws, u)) -> La.V(ws, i, x):
  then(Ma.Op.code(Ma.Op.jump_one{}), i, 63, xs, v, ws, u, c, x, k, {==}, k1, k2, h, hc, e, ({==}, {==}),
    Equal.trans(R.End(), R.Then(R.Run(Ma.Op.code(Ma.Op.jump_one{}), 63, 63, xs, v), Tail(), 0, 0), R.Run(Ks.Turn.sw(), 0, 0, xs, v), Some{Me.St{ws, u}},
      R.switch(q => {R.Then(R.Run(Ma.Op.code(Ma.Op.jump_one{}), 63, 63, xs, v), Tail(), 0, 0) == q : R.End()}, Num(), Ma.Ops.cases(Ma.Ops.all()), Tail(), 0, 0, xs, v, 63, low(xs, v, c, 63, hc, e), {==}), run))

def at.two(+xs: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +c: U32, +i: U32, +x: U32, +k: Ts.Yes(Ts.Code.keeps(Ma.Op.code(Ma.Op.jump_two{}), i)), +k1: Ts.Yes(Ts.Code.keeps(Ma.Given(), i)), +k2: Ts.Yes(Ts.Code.keeps(Ks.Turn.tail(), i)), +h: La.V(xs, i, x), +hc: La.V(xs, Ma.Code(), c), +e: {U32.and(c, 127) == 64 : U32}, +run: Gt.Runs(Ks.Turn.sw(), 0, 0, xs, v, ws, u)) -> La.V(ws, i, x):
  then(Ma.Op.code(Ma.Op.jump_two{}), i, 64, xs, v, ws, u, c, x, k, {==}, k1, k2, h, hc, e, ({==}, {==}),
    Equal.trans(R.End(), R.Then(R.Run(Ma.Op.code(Ma.Op.jump_two{}), 64, 64, xs, v), Tail(), 0, 0), R.Run(Ks.Turn.sw(), 0, 0, xs, v), Some{Me.St{ws, u}},
      R.switch(q => {R.Then(R.Run(Ma.Op.code(Ma.Op.jump_two{}), 64, 64, xs, v), Tail(), 0, 0) == q : R.End()}, Num(), Ma.Ops.cases(Ma.Ops.all()), Tail(), 0, 0, xs, v, 64, low(xs, v, c, 64, hc, e), {==}), run))

def by.goto(+c: U32, e: {U32.is_eq(c, 66) == True{} : Bool}) -> {U32.and(c, 127) == 66 : U32}:
  %Equal.sym(U32, c, 66, Q.eq.of(c, 66, e)) : {U32.and(_, 127) == 66 : U32}
  {==}

def stays(+xs: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +c: U32, +i: U32, +x: U32, +k0: Ts.Yes(Ts.Code.keeps(Ma.Op.code(Ma.Op.goto_one{}), i)), +k3: Ts.Yes(Ts.Code.keeps(Ma.Op.code(Ma.Op.jump_one{}), i)), +k4: Ts.Yes(Ts.Code.keeps(Ma.Op.code(Ma.Op.jump_two{}), i)), +k1: Ts.Yes(Ts.Code.keeps(Ma.Given(), i)), +k2: Ts.Yes(Ts.Code.keeps(Ks.Turn.tail(), i)), +h: La.V(xs, i, x), +hc: La.V(xs, Ma.Code(), c), s: Sp.Springs(c), +run: Gt.Runs(Ks.Turn.sw(), 0, 0, xs, v, ws, u)) -> La.V(ws, i, x):
  match s:
    case Inl{+e}:
      at.goto(xs, v, ws, u, c, i, x, k0, k1, k2, h, hc, by.goto(c, e), run)
    case Inr{Inl{+e}}:
      at.one(xs, v, ws, u, c, i, x, k3, k1, k2, h, hc, Q.eq.of(U32.and(c, 127), 63, e), run)
    case Inr{Inr{+e}}:
      at.two(xs, v, ws, u, c, i, x, k4, k1, k2, h, hc, Q.eq.of(U32.and(c, 127), 64, e), run)

# The jump is still sure
# ----------------------

def sure.on(+xs: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +x: U32, +c: U32, +sp: Sp.Springs(c), +hc: La.V(xs, Ma.Code(), c), +h: Sigma<&2, &2, U32, z => R.Is(Ma.XH(), xs, v, z)>, +run: Gt.Runs(Ks.Turn.sw(), 0, 0, xs, v, ws, u), a: R.Is(N.Sure(), xs, v, x)) -> R.Is(N.Sure(), ws, u, x):
  (+z, +hz) = h
  Equal.trans(Mu(), Me.Exp.eval(N.Sure(), 0, ws, u), Asks(Me.At(U32, ws, Ma.Code(), 0), Me.At(U32, ws, Ma.XHi(), 0)), Some{x}, asks(ws, u),
    sure.at(Me.At(U32, ws, Ma.Code(), 0), Me.At(U32, ws, Ma.XHi(), 0), Me.At(U32, xs, Ma.Code(), 0), Me.At(U32, xs, Ma.XHi(), 0), x, word(Ma.Code(), xs, v, ws, u, {==}, run),
      Equal.trans(Mu(), Me.At(U32, ws, Ma.XHi(), 0), Some{z}, Me.At(U32, xs, Ma.XHi(), 0), stays(xs, v, ws, u, c, Ma.XHi(), z, {==}, {==}, {==}, {==}, {==}, hz, hc, sp, run), Equal.sym(Mu(), Me.At(U32, xs, Ma.XHi(), 0), Some{z}, hz)),
      Equal.trans(Mu(), Asks(Me.At(U32, xs, Ma.Code(), 0), Me.At(U32, xs, Ma.XHi(), 0)), Me.Exp.eval(N.Sure(), 0, xs, v), Some{x}, Equal.sym(Mu(), Me.Exp.eval(N.Sure(), 0, xs, v), Asks(Me.At(U32, xs, Ma.Code(), 0), Me.At(U32, xs, Ma.XHi(), 0)), asks(xs, v)), a)))

# The status
# ----------

def Traps(+u: Mm.Buffers) -> Data:
  {Me.Read(u, 0, 0) == Some{6} : Mu()}

def steady.if(b: Bool, +u: Mm.Buffers, +k: U32, +r: {Me.Read(u, 0, 0) == Some{k} : Mu()}, +e: {U32.is_eq(Bl.Go(), k) == b : Bool}) -> Gc.Alt(Bl.Steady(u), Traps(u)):
  match b:
    case True{}:
      Inr{(%Equal.sym(U32, 6, k, Q.eq.of(6, k, e)) : {Me.Read(u, 0, 0) == Some{_} : Mu()}; r)}
    case False{}:
      Inl{(k, (r, e))}

def status.of(+u: Mm.Buffers, h: Sigma<&2, &2, U32, k => {Me.Read(u, 0, 0) == Some{k} : Mu()}>) -> Gc.Alt(Bl.Steady(u), Traps(u)):
  (+k, +r) = h
  steady.if(U32.is_eq(Bl.Go(), k), u, k, r, {==})

def status(+v: Mm.Buffers, +u: Mm.Buffers, +x: U32, +e: {W.Size(v, 0) == W.Size(u, 0) : Mu()}, +r: {Me.Read(v, 0, 0) == Some{x} : Mu()}) -> Gc.Alt(Bl.Steady(u), Traps(u)):
  status.of(u, Ba.some.in(Mm.Buffers.at(u, 0), 0, (%e : Sigma<&2, &2, U32, n => K.P2({_ == Some{n} : Mu()}, {Bool.and(U32.is_lt(0, 1073741824), U32.is_lt(0, n)) == True{} : Bool})>; Ba.in.some(Mm.Buffers.at(v, 0), 0, x, r))))

# Together
# --------

# what is known behind the turn
def Jumped(+ws: Vs(), +u: Mm.Buffers) -> Data:
  Gc.And(Su.Leaps(ws, u), Gc.And(S.Vars.has(ws, Ma.Sp(), 1), Gc.Alt(Bl.Steady(u), Traps(u))))

def jumped.of(+two: Nat, +vs: Vs(), +v: Mm.Buffers, +xs: Vs(), +ws: Vs(), +u: Mm.Buffers, +x: U32, +full: La.Fits(xs), +su: R.Is(N.Sure(), xs, v, x), +nz: {U32.is_ne(x, 0) == True{} : Bool}, +sp: S.Vars.has(vs, Ma.Sp(), 1), +cv: S.Control.is(v, 0, 0), +sz: {W.Size(v, 0) == W.Size(u, 0) : Mu()}, +hd: Gt.Runs(Ks.Turn.head(), 0, 0, vs, v, xs, v),
  +run: Gt.Runs(Ks.Turn.sw(), 0, 0, xs, v, ws, u), h: Sigma<&2, &2, U32, c => R.Is(Ma.V(Ma.Code()), xs, v, c)>) -> Jumped(ws, u):
  (+c, +hc) = h
  +s = {Sp.springs(xs, v, c, x, hc, su, nz) : Sp.Springs(c)}
  ((x, (sure.on(xs, v, ws, u, x, c, s, hc, La.total(Ma.XH(), xs, v, {==}, full), run, su), nz)), (stays(xs, v, ws, u, c, Ma.Sp(), 1, {==}, {==}, {==}, {==}, {==}, La.stays(Ks.Turn.head(), 0, 0, Ma.Sp(), 1, vs, v, xs, v, {==}, hd, sp), hc, s, run), status(v, u, 0, sz, cv)))

# the rest of the turn, after its head
def rest(+vs: Vs(), +v: Mm.Buffers, +xs: Vs(), +ws: Vs(), +u: Mm.Buffers, +hd: Gt.Runs(Ks.Turn.head(), 0, 0, vs, v, xs, v), +run: {R.Run(Ma.Turn(), 0, 0, vs, v) == Some{Me.St{ws, u}} : R.End()}) -> Gt.Runs(Ks.Turn.sw(), 0, 0, xs, v, ws, u):
  %hd : {R.Then(_, Ks.Turn.sw(), 0, 0) == Some{Me.St{ws, u}} : R.End()}
  Equal.trans(R.End(), R.Then(R.Run(Ks.Turn.head(), 0, 0, vs, v), Ks.Turn.sw(), 0, 0), R.Run(Ma.Turn(), 0, 0, vs, v), Some{Me.St{ws, u}}, Equal.sym(R.End(), R.Run(Ma.Turn(), 0, 0, vs, v), R.Then(R.Run(Ks.Turn.head(), 0, 0, vs, v), Ks.Turn.sw(), 0, 0), Ts.turn.split(vs, v)), run)

# LEMMA
def jumped(+two: Nat, +vs: Vs(), +v: Mm.Buffers, +xs: Vs(), +ws: Vs(), +u: Mm.Buffers, +x: U32, +full: La.Fits(xs), +su: R.Is(N.Sure(), xs, v, x), +nz: {U32.is_ne(x, 0) == True{} : Bool}, +sp: S.Vars.has(vs, Ma.Sp(), 1), +cv: S.Control.is(v, 0, 0), +sz: {W.Size(v, 0) == W.Size(u, 0) : Mu()}, +hd: Gt.Runs(Ks.Turn.head(), 0, 0, vs, v, xs, v),
  +run: {R.Run(Ma.Turn(), 0, 0, vs, v) == Some{Me.St{ws, u}} : R.End()}) -> Jumped(ws, u):
  jumped.of(two, vs, v, xs, ws, u, x, full, su, nz, sp, cv, sz, hd, rest(vs, v, xs, ws, u, hd, run), Sp.code.some(xs, v, full))
