# A helper that asks for pages goes on
# ====================================
#
# A lane that works for an offer gets no more pages: when the operation is `host` with the status 4 (Asked of ../group.bend), it writes 0 into the words 4 and 5, where the answer of the host would be, and goes on. Nobody is asked.
# LEMMA lane: so this turn of the lane is a pass of its loop. LEMMA machine: the machine of one lane would write its request, and stop. Both end at the same place of the program (Last): only Run differs, and the words 0, 3, 4 and 5.
# ../../Build/proofs/lanes_asks_walk.bend makes the two steps of a walk of it: the turn, and the answer.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/exp.bend as X
import ../impl.bend as Ma
import ../group.bend as G
import ./ks.bend as Ks
import ./run.bend as R
import ./slice.bend as Sc
import ./group_turn.bend as Gt
import ./turn_same.bend as Ts
import ./lets.bend as Le

def Mu() -> Data:
  Maybe<&2, U32>

def Writes(+v: Mm.Buffers, +i: U32, +x: U32, +u: Mm.Buffers) -> Data:
  {Me.Write(v, 0, i, x) == Some{u} : Maybe<&2, Mm.Buffers>}

def Code.is(+xs: Gt.Vars(), +v: Mm.Buffers) -> Data:
  R.Is(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), xs, v, 70)

# The head of a turn says that the operation gives nothing
# -------------------------------------------------------

# c without its first n assignments
def Past(n: Nat, c: Sh.Code) -> Sh.Code:
  match n c:
    case 1n+p Sh.Code.set{_, _, d}:
      Past(p, d)
    case _ c0:
      c0

def From(+c: Sh.Code, +v: Mm.Buffers, +s: Me.St) -> Data:
  Sigma<&2, &2, Gt.Vars(), us => K.P2(Gt.Full(us), {R.Run(c, 0, 0, us, v) == Some{s} : R.End()})>

def past(n: Nat, c: Sh.Code, +vs: Gt.Vars(), +v: Mm.Buffers, +s: Me.St, +full: Gt.Full(vs), +run: {R.Run(c, 0, 0, vs, v) == Some{s} : R.End()}) -> From(Past(n, c), v, s):
  match n c:
    case 0n +c0:
      (vs, (full, run))
    case 1n++p Sh.Code.set{+x, +e, +d}:
      X.given(U32, Me.St, From(Past(p, d), v, s), Me.Exp.eval(e, 0, vs, v), y => R.Run(d, 0, 0, Me.With(U32, vs, x, 0, y), v), s, run, y => q => z => past(p, d, Me.With(U32, vs, x, 0, y), v, s, Ts.full.with(vs, x, y, full), z))
    case 1n++p Sh.Code.end{}:
      (vs, (full, run))
    case 1n++p Sh.Code.put{+b, +a, +e, +d}:
      (vs, (full, run))
    case 1n++p Sh.Code.if{+t, +a, +b, +d}:
      (vs, (full, run))
    case 1n++p Sh.Code.switch{+e, +cs, +d}:
      (vs, (full, run))
    case 1n++p Sh.Code.case{+a, +rest}:
      (vs, (full, run))

def Rest() -> Sh.Code:
  Past(8n, Ks.Turn.head())

def is.some(+x: Mu(), +a: U32, h: {x == Some{a} : Mu()}) -> {Maybe.is_some(&2, U32, x) == True{} : Bool}:
  %Equal.sym(Mu(), x, Some{a}, h) : {Maybe.is_some(&2, U32, _) == True{} : Bool}
  {==}

def there.of(+us: Gt.Vars(), +i: U32, h: Sigma<&2, &2, U32, x => {Me.At(U32, us, i, 0) == Some{x} : Mu()}>) -> {Maybe.is_some(&2, U32, Me.At(U32, us, i, 0)) == True{} : Bool}:
  (+x, e) = h
  is.some(Me.At(U32, us, i, 0), x, e)

def there(+us: Gt.Vars(), +i: U32, +full: Gt.Full(us), +h: {Gt.Has(Gt.First(), i, 0) == True{} : Bool}) -> {Maybe.is_some(&2, U32, Me.At(U32, us, i, 0)) == True{} : Bool}:
  there.of(us, i, Ts.some(us, i, 0, (%Equal.sym(Gt.Vars(), Gt.Shape(us), Gt.First(), full) : {Gt.Has(_, i, 0) == True{} : Bool}; h)))

def many.of(+xs: Gt.Vars(), +v: Mm.Buffers, h: From(Past(7n, Ks.Turn.head()), v, Me.St{xs, v})) -> R.Is(Ma.V(Ma.Many.var()), xs, v, 0):
  (+us, z) = h
  (+full, +run) = z
  Equal.trans(Mu(), Me.At(U32, xs, Ma.Many.var(), 0), Me.At(U32, Me.With(U32, us, Ma.Many.var(), 0, 0), Ma.Many.var(), 0), Some{0},
    Ts.stays(Rest(), 0, 0, Ma.Many.var(), Me.With(U32, us, Ma.Many.var(), 0, 0), v, Me.St{xs, v}, {==}, run), Le.with.same(us, Ma.Many.var(), 0, 0, there(us, Ma.Many.var(), full, {==})))

def many(+vs: Gt.Vars(), +v: Mm.Buffers, +xs: Gt.Vars(), +full: Gt.Full(vs), +h: Gt.Runs(Ks.Turn.head(), 0, 0, vs, v, xs, v)) -> R.Is(Ma.V(Ma.Many.var()), xs, v, 0):
  many.of(xs, v, past(7n, Ks.Turn.head(), vs, v, Me.St{xs, v}, full, h))

# The end of the turn
# -------------------

# from the variables ys. nx: the next instruction, le: how many turns are left
def Last(+ys: Gt.Vars(), +nx: U32, +le: U32) -> Gt.Vars():
  +zs = Me.With(U32, ys, Ma.Pc(), 0, nx)
  Bool.pick(Gt.Vars(), U32.is_ne(le, 0), Me.With(U32, zs, Ma.Left(), 0, U32.sub(le, 1)), Me.With(U32, zs, Ma.Run(), 0, 0))

def left.if(b: Bool, +zs: Gt.Vars(), +v: Mm.Buffers, +le: U32, +e: {U32.is_ne(le, 0) == b : Bool}, +l: R.Is(Ma.V(Ma.Left()), zs, v, le)) ->
  Gt.Runs(Sh.Code.if{Ma.V(Ma.Left()), Ma.Let(Ma.Left(), Ma.Sub(Ma.V(Ma.Left()), Ma.K(1)), Ma.End()), Ma.Let(Ma.Run(), Ma.K(0), Ma.End()), Ma.End()}, 0, 0, zs, v, Bool.pick(Gt.Vars(), b, Me.With(U32, zs, Ma.Left(), 0, U32.sub(le, 1)), Me.With(U32, zs, Ma.Run(), 0, 0)), v):
  match b:
    case True{}:
      +o = Me.With(U32, zs, Ma.Left(), 0, U32.sub(le, 1))
      R.if.yes(q => {q == Some{Me.St{o, v}} : R.End()}, Ma.V(Ma.Left()), Ma.Let(Ma.Left(), Ma.Sub(Ma.V(Ma.Left()), Ma.K(1)), Ma.End()), Ma.Let(Ma.Run(), Ma.K(0), Ma.End()), Ma.End(), 0, 0, zs, v, le, l, e,
        R.then(q => {q == Some{Me.St{o, v}} : R.End()}, R.Run(Ma.Let(Ma.Left(), Ma.Sub(Ma.V(Ma.Left()), Ma.K(1)), Ma.End()), 0, 0, zs, v), Ma.End(), 0, 0, o, v,
          R.set(q => {q == Some{Me.St{o, v}} : R.End()}, Ma.Left(), Ma.Sub(Ma.V(Ma.Left()), Ma.K(1)), Ma.End(), 0, 0, zs, v, U32.sub(le, 1), R.bin(Sh.Bin.sub{}, Ma.V(Ma.Left()), Ma.K(1), zs, v, le, 1, U32.sub(le, 1), l, {==}, {==}), {==}), {==}))
    case False{}:
      +o = Me.With(U32, zs, Ma.Run(), 0, 0)
      R.if.no(q => {q == Some{Me.St{o, v}} : R.End()}, Ma.V(Ma.Left()), Ma.Let(Ma.Left(), Ma.Sub(Ma.V(Ma.Left()), Ma.K(1)), Ma.End()), Ma.Let(Ma.Run(), Ma.K(0), Ma.End()), Ma.End(), 0, 0, zs, v, le, l, e,
        R.then(q => {q == Some{Me.St{o, v}} : R.End()}, R.Run(Ma.Let(Ma.Run(), Ma.K(0), Ma.End()), 0, 0, zs, v), Ma.End(), 0, 0, o, v, {==}, {==}))

def last(+ys: Gt.Vars(), +v: Mm.Buffers, +nx: U32, +le: U32, +a: Code.is(ys, v), +m: R.Is(Ma.V(Ma.Many.var()), ys, v, 0), +n: R.Is(Ma.V(Ma.Next()), ys, v, nx), +l: R.Is(Ma.V(Ma.Left()), ys, v, le)) -> Gt.Runs(Ma.Tested(Ks.Turn.tail()), 0, 0, ys, v, Last(ys, nx, le), v):
  +zs = Me.With(U32, ys, Ma.Pc(), 0, nx)
  +l2 = {Equal.trans(Mu(), Me.At(U32, zs, Ma.Left(), 0), Me.At(U32, ys, Ma.Left(), 0), Some{le}, Le.with.other(ys, Ma.Pc(), Ma.Left(), 0, nx, {==}), l) : R.Is(Ma.V(Ma.Left()), zs, v, le)}
  Equal.trans(R.End(), R.Run(Ma.Tested(Ks.Turn.tail()), 0, 0, ys, v), R.Run(Ts.No(), 0, 0, ys, v), Some{Me.St{Last(ys, nx, le), v}}, Ts.tested.no(ys, v, 70, a, {==}),
    R.if.no(q => {q == Some{Me.St{Last(ys, nx, le), v}} : R.End()}, Ma.K(0), Ma.End(), Sh.Code.if{Ma.Lt(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.K(71)), Ma.End(), Ma.Floats(), Ma.Given()}, Ks.Turn.tail(), 0, 0, ys, v, 0, {==}, {==},
      R.then(q => {q == Some{Me.St{Last(ys, nx, le), v}} : R.End()}, R.Run(Sh.Code.if{Ma.Lt(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.K(71)), Ma.End(), Ma.Floats(), Ma.Given()}, 0, 0, ys, v), Ks.Turn.tail(), 0, 0, ys, v,
        R.if.yes(q => {q == Some{Me.St{ys, v}} : R.End()}, Ma.Lt(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.K(71)), Ma.End(), Ma.Floats(), Ma.Given(), 0, 0, ys, v, 1,
          R.bin(Sh.Bin.lt{}, Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.K(71), ys, v, 70, 71, 1, a, {==}, {==}), {==},
          R.if.no(q => {q == Some{Me.St{ys, v}} : R.End()}, Ma.V(Ma.Many.var()), Ma.Let(Ma.U(), Ma.Shl(Ma.Add(Ma.V(Ma.To()), Ma.V(Ma.PD())), 1), Ma.Put(0, Ma.V(Ma.U()), Ma.V(Ma.RL()), Ma.Put(0, Ma.Add(Ma.V(Ma.U()), Ma.K(1)), Ma.V(Ma.RH()), Sh.Code.if{Ma.Eq(Ma.V(Ma.Many.var()), Ma.K(2)), Ma.Put(0, Ma.Add(Ma.V(Ma.U()), Ma.K(2)), Ma.Y(), Ma.Put(0, Ma.Add(Ma.V(Ma.U()), Ma.K(3)), Ma.YH(), Ma.End())), Ma.End(), Ma.End()}))), Ma.End(), Ma.End(), 0, 0, ys, v, 0, m, {==}, {==})),
        R.set(q => {q == Some{Me.St{Last(ys, nx, le), v}} : R.End()}, Ma.Pc(), Ma.V(Ma.Next()), Sh.Code.if{Ma.V(Ma.Left()), Ma.Let(Ma.Left(), Ma.Sub(Ma.V(Ma.Left()), Ma.K(1)), Ma.End()), Ma.Let(Ma.Run(), Ma.K(0), Ma.End()), Ma.End()}, 0, 0, ys, v, nx, n,
          left.if(U32.is_ne(le, 0), zs, v, le, {==}, l2)))))

# where the turn ends
def other.if(b: Bool, +zs: Gt.Vars(), +a: U32, +j: U32, +m: {U32.is_eq(Ma.Left(), j) == False{} : Bool}, +r: {U32.is_eq(Ma.Run(), j) == False{} : Bool}) ->
  {Me.At(U32, Bool.pick(Gt.Vars(), b, Me.With(U32, zs, Ma.Left(), 0, a), Me.With(U32, zs, Ma.Run(), 0, 0)), j, 0) == Me.At(U32, zs, j, 0) : Mu()}:
  match b:
    case True{}:
      Le.with.other(zs, Ma.Left(), j, 0, a, m)
    case False{}:
      Le.with.other(zs, Ma.Run(), j, 0, 0, r)

# LEMMA stays: the variable j has the value that it had, when it is none of these three
def stays(+ys: Gt.Vars(), +nx: U32, +le: U32, +j: U32, +p: {U32.is_eq(Ma.Pc(), j) == False{} : Bool}, +m: {U32.is_eq(Ma.Left(), j) == False{} : Bool}, +r: {U32.is_eq(Ma.Run(), j) == False{} : Bool}) -> {Me.At(U32, Last(ys, nx, le), j, 0) == Me.At(U32, ys, j, 0) : Mu()}:
  +zs = Me.With(U32, ys, Ma.Pc(), 0, nx)
  Equal.trans(Mu(), Me.At(U32, Last(ys, nx, le), j, 0), Me.At(U32, zs, j, 0), Me.At(U32, ys, j, 0), other.if(U32.is_ne(le, 0), zs, U32.sub(le, 1), j, m, r), Le.with.other(ys, Ma.Pc(), j, 0, nx, p))

# LEMMA next: and the machine is at the next instruction. pc: where it was
def next(+ys: Gt.Vars(), +nx: U32, +le: U32, +pc: U32, h: {Me.At(U32, ys, Ma.Pc(), 0) == Some{pc} : Mu()}) -> {Me.At(U32, Last(ys, nx, le), Ma.Pc(), 0) == Some{nx} : Mu()}:
  +zs = Me.With(U32, ys, Ma.Pc(), 0, nx)
  Equal.trans(Mu(), Me.At(U32, Last(ys, nx, le), Ma.Pc(), 0), Me.At(U32, zs, Ma.Pc(), 0), Some{nx}, other.if(U32.is_ne(le, 0), zs, U32.sub(le, 1), Ma.Pc(), {==}, {==}), Le.with.same(ys, Ma.Pc(), 0, nx, is.some(Me.At(U32, ys, Ma.Pc(), 0), pc, h)))

# The lane
# --------

def Zeros() -> Sh.Code:
  Ma.Put(0, Ma.K(4), Ma.K(0), Ma.Put(0, Ma.K(5), Ma.K(0), Ma.End()))

def Owner() -> Sh.Code:
  Sh.Code.if{Gt.Asked.test(), G.Back.go(), G.Seq(G.When(Gt.Pages.test(), G.Hold(Ma.K(G.At.asks()), Ma.X(), Ma.End())), Ma.Op.code(Ma.Op.host{})), Ma.End()}

def zeros(+k: U32, +i: U32, +us: Gt.Vars(), +v: Mm.Buffers, +v1: Mm.Buffers, +u: Mm.Buffers, +w4: Writes(v, 4, 0, v1), +w5: Writes(v1, 5, 0, u)) -> Gt.Runs(Zeros(), k, i, us, v, us, u):
  R.put(q => {q == Some{Me.St{us, u}} : R.End()}, 0, Ma.K(4), Ma.K(0), Ma.Put(0, Ma.K(5), Ma.K(0), Ma.End()), k, i, us, v, 4, 0, v1, {==}, {==}, w4,
    R.put(q => {q == Some{Me.St{us, u}} : R.End()}, 0, Ma.K(5), Ma.K(0), Ma.End(), k, i, us, v1, 5, 0, u, {==}, {==}, w5, {==}))

def op(+us: Gt.Vars(), +v: Mm.Buffers, +v1: Mm.Buffers, +u: Mm.Buffers, +l: U32, +me: R.Is(Ma.V(G.Me()), us, v, l), +n: {U32.is_ne(l, 0) == True{} : Bool}, +d: R.Is(Ma.V(Ma.PD()), us, v, 4), +w4: Writes(v, 4, 0, v1), +w5: Writes(v1, 5, 0, u)) ->
  Gt.Runs(G.Group.op(Ma.Op.host{}), 70, 70, us, v, us, u):
  +t = Ma.Eq(Ma.V(Ma.PD()), Ma.K(4))
  R.if.yes(q => {q == Some{Me.St{us, u}} : R.End()}, Ma.V(G.Me()), Sh.Code.if{t, Zeros(), G.GiveUp(), Ma.End()}, Owner(), Ma.End(), 70, 70, us, v, l, me, n,
    R.then(q => {q == Some{Me.St{us, u}} : R.End()}, R.Run(Sh.Code.if{t, Zeros(), G.GiveUp(), Ma.End()}, 70, 70, us, v), Ma.End(), 70, 70, us, u,
      R.if.yes(q => {q == Some{Me.St{us, u}} : R.End()}, t, Zeros(), G.GiveUp(), Ma.End(), 70, 70, us, v, 1, R.bin(Sh.Bin.eq{}, Ma.V(Ma.PD()), Ma.K(4), us, v, 4, 4, 1, d, {==}, {==}), {==},
        R.then(q => {q == Some{Me.St{us, u}} : R.End()}, R.Run(Zeros(), 70, 70, us, v), Ma.End(), 70, 70, us, u, zeros(70, 70, us, v, v1, u, w4, w5), {==})), {==}))

# LEMMA. The lane l > 0 has the variables vs and more; xs: those of the machine after the head of the turn
def lane(+vs: Gt.Vars(), +more: Gt.Vars(), +v: Mm.Buffers, +xs: Gt.Vars(), +v1: Mm.Buffers, +u: Mm.Buffers, +l: U32, +nx: U32, +le: U32, +full: Gt.Full(vs), +goes: Gt.Own(more, G.Goes(), 0), +again: Gt.Own(more, G.Again(), 0), +stage: Gt.Own(more, G.Stage(), 0),
  +me: Gt.Own(more, G.Me(), l), +nz: {U32.is_ne(l, 0) == True{} : Bool}, +h: Gt.Runs(Ks.Turn.head(), 0, 0, vs, v, xs, v), +a: Code.is(xs, v), +d: R.Is(Ma.V(Ma.PD()), xs, v, 4), +n: R.Is(Ma.V(Ma.Next()), xs, v, nx), +e: R.Is(Ma.V(Ma.Left()), xs, v, le),
  +w4: Writes(v, 4, 0, v1), +w5: Writes(v1, 5, 0, u)) -> Gt.Runs(G.Group.pass(), 0, 0, Gt.Lane.vars(vs, more), v, Gt.Lane.vars(Last(xs, nx, le), more), u):
  +fx = Gt.wide.full(Ks.Turn.head(), 0, 0, vs, v, xs, v, {==}, full, h)
  +us = Gt.Lane.vars(xs, more)
  Gt.skip(Ma.V(G.Stage()), Gt.Group.boards(), G.Group.turn(), 0, 0, Gt.Lane.vars(vs, more), v, Gt.Lane.vars(Last(xs, nx, le), more), u, Gt.own(vs, more, G.Stage(), 0, full, {==}, stage),
    Gt.turn.by(70, vs, more, v, xs, v, xs, more, u, Last(xs, nx, le), u, full, fx, goes, again, h, a,
      op(us, v, v1, u, l, Gt.own(xs, more, G.Me(), l, fx, {==}, me), nz, Gt.wide.exp(Ma.V(Ma.PD()), xs, more, v, 4, d), w4, w5), last(xs, u, nx, le, a, many(vs, v, xs, full, h), n, e)))

# The machine
# -----------

def Stopped(+xs: Gt.Vars()) -> Gt.Vars():
  Me.With(U32, xs, Ma.Run(), 0, 0)

# x and y: the request
def asks(+xs: Gt.Vars(), +v: Mm.Buffers, +x: U32, +y: U32, +a3: Mm.Buffers, +a4: Mm.Buffers, +w: Mm.Buffers, +hx: R.Is(Ma.X(), xs, v, x), +hy: R.Is(Ma.Y(), xs, v, y), +d: R.Is(Ma.V(Ma.PD()), xs, v, 4), +w3: Writes(v, 3, x, a3), +w4: Writes(a3, 4, y, a4), +w0: Writes(a4, 0, 4, w)) ->
  Gt.Runs(Ma.Op.code(Ma.Op.host{}), 70, 70, xs, v, Stopped(xs), w):
  R.put(q => {q == Some{Me.St{Stopped(xs), w}} : R.End()}, 0, Ma.K(3), Ma.X(), Ma.Put(0, Ma.K(4), Ma.Y(), Ma.Stop(Ma.V(Ma.PD()))), 70, 70, xs, v, 3, x, a3, {==}, hx, w3,
    R.put(q => {q == Some{Me.St{Stopped(xs), w}} : R.End()}, 0, Ma.K(4), Ma.Y(), Ma.Stop(Ma.V(Ma.PD())), 70, 70, xs, a3, 4, y, a4, {==}, hy, w4,
      R.put(q => {q == Some{Me.St{Stopped(xs), w}} : R.End()}, 0, Ma.K(0), Ma.V(Ma.PD()), Ma.Let(Ma.Run(), Ma.K(0), Ma.End()), 70, 70, xs, a4, 0, 4, w, {==}, d, w0, {==})))

# LEMMA. The same turn of the machine
def machine(+vs: Gt.Vars(), +v: Mm.Buffers, +xs: Gt.Vars(), +x: U32, +y: U32, +a3: Mm.Buffers, +a4: Mm.Buffers, +w: Mm.Buffers, +nx: U32, +le: U32, +full: Gt.Full(vs), +h: Gt.Runs(Ks.Turn.head(), 0, 0, vs, v, xs, v), +a: Code.is(xs, v), +d: R.Is(Ma.V(Ma.PD()), xs, v, 4),
  +n: R.Is(Ma.V(Ma.Next()), xs, v, nx), +e: R.Is(Ma.V(Ma.Left()), xs, v, le), +hx: R.Is(Ma.X(), xs, v, x), +hy: R.Is(Ma.Y(), xs, v, y), +w3: Writes(v, 3, x, a3), +w4: Writes(a3, 4, y, a4), +w0: Writes(a4, 0, 4, w)) ->
  Gt.Runs(Ma.Turn(), 0, 0, vs, v, Last(Stopped(xs), nx, le), w):
  +ys = Stopped(xs)
  +a2 = {Equal.trans(Mu(), Me.Exp.eval(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), 0, ys, w), Me.Exp.eval(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), 0, xs, v), Some{70},
    Equal.cong(Mu(), Mu(), z => Maybe.bind(&2, U32, U32, z, q => Some{U32.and(q, 127)}), Me.At(U32, ys, Ma.Code(), 0), Me.At(U32, xs, Ma.Code(), 0), Le.with.other(xs, Ma.Run(), Ma.Code(), 0, 0, {==})), a) : Code.is(ys, w)}
  Equal.trans(R.End(), R.Run(Ma.Turn(), 0, 0, vs, v), R.Run(Ma.Tested(Ks.Turn.tail()), 0, 0, ys, w), Some{Me.St{Last(ys, nx, le), w}}, Gt.turn.last(70, vs, v, xs, v, ys, w, h, a, asks(xs, v, x, y, a3, a4, w, hx, hy, d, w3, w4, w0)),
    last(ys, w, nx, le, a2, Equal.trans(Mu(), Me.At(U32, ys, Ma.Many.var(), 0), Me.At(U32, xs, Ma.Many.var(), 0), Some{0}, Le.with.other(xs, Ma.Run(), Ma.Many.var(), 0, 0, {==}), many(vs, v, xs, full, h)), Equal.trans(Mu(), Me.At(U32, ys, Ma.Next(), 0), Me.At(U32, xs, Ma.Next(), 0), Some{nx}, Le.with.other(xs, Ma.Run(), Ma.Next(), 0, 0, {==}), n),
      Equal.trans(Mu(), Me.At(U32, ys, Ma.Left(), 0), Me.At(U32, xs, Ma.Left(), 0), Some{le}, Le.with.other(xs, Ma.Run(), Ma.Left(), 0, 0, {==}), e)))
