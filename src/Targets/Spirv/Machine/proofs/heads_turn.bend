# A helper that reads the first words of the arrays goes on as the machine does
# ===============================================================================
#
# A lane that works for an offer sees no array: flat_get gives it 0 for each word of the arrays below the word 16, and reads nothing (Arrays of ../group.bend).
# LEMMA heads: on buffers where these words are 0, such a turn of the lane is one of the machine. Only the variable U differs, which the machine uses in this turn alone.
# LEMMA pass: and it is one pass of the loop.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../impl.bend as Ma
import ../group.bend as G
import ./ks.bend as Ks
import ./run.bend as R
import ./slice.bend as Sc
import ./group_turn.bend as Gt
import ./turn_same.bend as Ts

# the number of flat_get
def Get() -> U32:
  43

def get.is() -> {Ma.Op.number(Ma.Op.flat_get{}) == Get() : U32}:
  {==}

def Tail() -> Sh.Code:
  Ma.Tested(Ks.Turn.tail())

def Zeros() -> Sh.Code:
  Ma.Both(Ma.K(0), Ma.K(0))

# what both have the same after the head: all but U
def Most() -> Ts.Mask():
  Ts.Mask.with(Ts.Seen(), Ma.U(), 0, False{})

def After() -> Ts.Mask():
  Ts.Ends(Ts.Code.flow(Zeros(), Most()))

def Last() -> Ts.Mask():
  Ts.Ends(Ts.Code.flow(Ts.No(), After()))

# the end of the lane's turn, with the values in the variables that the machine keeps in control
def Turned(+vs: Gt.Vars(), +more: Gt.Vars(), +v: Mm.Buffers, +ws: Gt.Vars(), +u: Mm.Buffers) -> Data:
  Sigma<&2, &2, Gt.Vars(), xs => K.P2(Gt.Runs(G.Group.turn(), 0, 0, Gt.Lane.vars(vs, more), v, Gt.Lane.vars(xs, more), u), K.P2({Ts.Only(ws, Ts.Kept()) == Ts.Only(xs, Ts.Kept()) : Gt.Vars()}, Gt.Full(xs)))>

# the lane's operation
def op(+xs: Gt.Vars(), +more: Gt.Vars(), +y: Mm.Buffers, +ws: Gt.Vars(), +x: U32, +full: Gt.Full(xs), +t: R.Is(Gt.Arrays.test(), Gt.Lane.vars(xs, more), y, x), +n: {U32.is_ne(x, 0) == True{} : Bool}, +r: Gt.Runs(Zeros(), Get(), Get(), xs, y, ws, y)) ->
  Gt.Runs(G.Group.cases(Ma.Ops.all()), Get(), 0, Gt.Lane.vars(xs, more), y, Gt.Lane.vars(ws, more), y):
  +us = Gt.Lane.vars(xs, more)
  +zs = Gt.Lane.vars(ws, more)
  R.if.yes(q => {q == Some{Me.St{zs, y}} : R.End()}, Gt.Arrays.test(), Zeros(), G.Alone(Ma.Op.code(Ma.Op.flat_get{})), Ma.End(), Get(), Get(), us, y, x, t, n,
    R.then(q => {q == Some{Me.St{zs, y}} : R.End()}, R.Run(Zeros(), Get(), Get(), us, y), Ma.End(), Get(), Get(), zs, y, Gt.wide.run(Zeros(), Get(), Get(), xs, more, y, ws, y, {==}, full, r), {==}))

# after the operations, zs of the machine and ws of the lane
def tail(+zs: Gt.Vars(), +ws: Gt.Vars(), +y: Mm.Buffers, +s: Me.St, +a: R.Is(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), zs, y, Get()), +q: {Ts.Only(zs, After()) == Ts.Only(ws, After()) : Gt.Vars()}, +fz: Gt.Full(zs), +fw: Gt.Full(ws),
  +run: {R.Run(Tail(), 0, 0, zs, y) == Some{s} : R.End()}) -> Ts.Same(Ts.Kept(), R.Run(Tail(), 0, 0, ws, y), s):
  %Equal.sym(R.End(), R.Run(Tail(), 0, 0, ws, y), R.Run(Ts.No(), 0, 0, ws, y), Ts.tested.no(ws, y, Get(), Ts.value(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), After(), zs, ws, y, Get(), {==}, q, a), {==})) : Ts.Same(Ts.Kept(), _, s)
  Ts.kept(Last(), R.Run(Ts.No(), 0, 0, ws, y), s, {==}, Ts.same(Ts.No(), 0, 0, After(), Last(), zs, ws, y, s, {==}, q, fz, fw,
    Equal.trans(R.End(), R.Run(Ts.No(), 0, 0, zs, y), R.Run(Tail(), 0, 0, zs, y), Some{s}, Equal.sym(R.End(), R.Run(Tail(), 0, 0, zs, y), R.Run(Ts.No(), 0, 0, zs, y), Ts.tested.no(zs, y, Get(), a, {==})), run)))

def code.stays(+xs: Gt.Vars(), +y: Mm.Buffers, +zs: Gt.Vars(), +a: R.Is(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), xs, y, Get()), +c: Gt.Runs(Ma.Ops.cases(Ma.Ops.all()), Get(), 0, xs, y, zs, y)) -> R.Is(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), zs, y, Get()):
  Equal.trans(Maybe<&2, U32>, Me.Exp.eval(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), 0, zs, y), Me.Exp.eval(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), 0, xs, y), Some{Get()},
    Equal.cong(Maybe<&2, U32>, Maybe<&2, U32>, z => Maybe.bind(&2, U32, U32, z, x => Some{U32.and(x, 127)}), Me.At(U32, zs, Ma.Code(), 0), Me.At(U32, xs, Ma.Code(), 0), Ts.stays(Ma.Ops.cases(Ma.Ops.all()), Get(), 0, Ma.Code(), xs, y, Me.St{zs, y}, {==}, c)), a)

def ended(+vs: Gt.Vars(), +more: Gt.Vars(), +v: Mm.Buffers, +xs: Gt.Vars(), +y: Mm.Buffers, +ws: Gt.Vars(), +os: Gt.Vars(), +u: Mm.Buffers, +full: Gt.Full(vs), +fw: Gt.Full(ws), +goes: Gt.Own(more, G.Goes(), 0), +again: Gt.Own(more, G.Again(), 0),
  +h: Gt.Runs(Ks.Turn.head(), 0, 0, vs, v, xs, y), +a: R.Is(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), xs, y, Get()), +c: Gt.Runs(G.Group.cases(Ma.Ops.all()), Get(), 0, Gt.Lane.vars(xs, more), y, Gt.Lane.vars(ws, more), y), e: Ts.Same(Ts.Kept(), R.Run(Tail(), 0, 0, ws, y), Me.St{os, u})) ->
  Turned(vs, more, v, os, u):
  (+ls, e1) = e
  (+r, e2) = e1
  (+q, e3) = e2
  (_, +fl) = e3
  (ls, (Gt.turn.by(Get(), vs, more, v, xs, y, ws, more, y, ls, u, full, fw, goes, again, h, a, c, r), (q, fl)))

def heads.of(+vs: Gt.Vars(), +more: Gt.Vars(), +v: Mm.Buffers, +xs: Gt.Vars(), +y: Mm.Buffers, +zs: Gt.Vars(), +os: Gt.Vars(), +u: Mm.Buffers, +x: U32, +full: Gt.Full(vs), +goes: Gt.Own(more, G.Goes(), 0), +again: Gt.Own(more, G.Again(), 0),
  +h: Gt.Runs(Ks.Turn.head(), 0, 0, vs, v, xs, y), +fx: Gt.Full(xs), +a: R.Is(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), xs, y, Get()), +t: R.Is(Gt.Arrays.test(), Gt.Lane.vars(xs, more), y, x), +n: {U32.is_ne(x, 0) == True{} : Bool},
  +c: Gt.Runs(Ma.Ops.cases(Ma.Ops.all()), Get(), 0, xs, y, zs, y), +run: {R.Run(Ma.Turn(), 0, 0, vs, v) == Some{Me.St{os, u}} : R.End()}, z: Ts.Same(After(), R.Run(Zeros(), Get(), Get(), xs, y), Me.St{zs, y})) -> Turned(vs, more, v, os, u):
  (+ws, z1) = z
  (+r, z2) = z1
  (+q, z3) = z2
  (+fz, +fw) = z3
  ended(vs, more, v, xs, y, ws, os, u, full, fw, goes, again, h, a, op(xs, more, y, ws, x, fx, t, n, r),
    tail(zs, ws, y, Me.St{os, u}, code.stays(xs, y, zs, a, c), q, fz, fw,
      Equal.trans(R.End(), R.Run(Tail(), 0, 0, zs, y), R.Run(Ma.Turn(), 0, 0, vs, v), Some{Me.St{os, u}}, Equal.sym(R.End(), R.Run(Ma.Turn(), 0, 0, vs, v), R.Run(Tail(), 0, 0, zs, y), Gt.turn.last(Get(), vs, v, xs, y, zs, y, h, a, c)), run)))

# LEMMA. xs, y: after the head of the turn, whose operation is flat_get. x: the lane takes 0. at: the word that the machine reads, and the next one, are 0
def heads(+vs: Gt.Vars(), +more: Gt.Vars(), +v: Mm.Buffers, +xs: Gt.Vars(), +y: Mm.Buffers, +os: Gt.Vars(), +u: Mm.Buffers, +x: U32, +at: U32, +full: Gt.Full(vs), +goes: Gt.Own(more, G.Goes(), 0), +again: Gt.Own(more, G.Again(), 0),
  +h: Gt.Runs(Ks.Turn.head(), 0, 0, vs, v, xs, y), +a: R.Is(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), xs, y, Get()), +t: R.Is(Gt.Arrays.test(), Gt.Lane.vars(xs, more), y, x), +n: {U32.is_ne(x, 0) == True{} : Bool},
  +b: R.Is(Ma.Shr(Ma.X(), 2), xs, y, at), +j: R.Is(Ma.V(Ma.U()), Me.With(U32, xs, Ma.U(), 0, at), y, at), +l: {Me.Read(y, 2, at) == Some{0} : Maybe<&2, U32>}, +l2: {Me.Read(y, 2, U32.add(at, 1)) == Some{0} : Maybe<&2, U32>},
  +run: {R.Run(Ma.Turn(), 0, 0, vs, v) == Some{Me.St{os, u}} : R.End()}) -> Turned(vs, more, v, os, u):
  +fx = Gt.wide.full(Ks.Turn.head(), 0, 0, vs, v, xs, y, {==}, full, h)
  +us = Me.With(U32, xs, Ma.U(), 0, at)
  +zs = Gt.Heads.none(us)
  heads.of(vs, more, v, xs, y, zs, os, u, x, full, goes, again, h, fx, a, t, n, Gt.heads.zero(Get(), Get(), xs, y, at, b, j, l, l2), run,
    Ts.same(Zeros(), Get(), Get(), Most(), After(), us, xs, y, Me.St{zs, y}, {==}, Ts.clear(xs, Ts.Seen(), Ma.U(), 0, at), Ts.full.with(xs, Ma.U(), at, fx), fx, {==}))

# what a pass of the loop does at each stage but 0
def Stages(c: Sh.Code) -> Sh.Code:
  match c:
    case Sh.Code.if{_, a, _, _}:
      a
    case _:
      Ma.End()

def pass.of(+vs: Gt.Vars(), +more: Gt.Vars(), +v: Mm.Buffers, +ls: Gt.Vars(), +u: Mm.Buffers, +full: Gt.Full(vs), +stage: Gt.Own(more, G.Stage(), 0), +r: Gt.Runs(G.Group.turn(), 0, 0, Gt.Lane.vars(vs, more), v, ls, u)) -> Gt.Runs(G.Group.pass(), 0, 0, Gt.Lane.vars(vs, more), v, ls, u):
  Gt.skip(Ma.V(G.Stage()), Stages(G.Group.pass()), G.Group.turn(), 0, 0, Gt.Lane.vars(vs, more), v, ls, u, Gt.own(vs, more, G.Stage(), 0, full, {==}, stage), r)

# as Turned, for a pass of the loop
def Passed(+vs: Gt.Vars(), +more: Gt.Vars(), +v: Mm.Buffers, +ws: Gt.Vars(), +u: Mm.Buffers) -> Data:
  Sigma<&2, &2, Gt.Vars(), xs => K.P2(Gt.Runs(G.Group.pass(), 0, 0, Gt.Lane.vars(vs, more), v, Gt.Lane.vars(xs, more), u), K.P2({Ts.Only(ws, Ts.Kept()) == Ts.Only(xs, Ts.Kept()) : Gt.Vars()}, Gt.Full(xs)))>

# LEMMA. No board is read in this pass
def pass(+vs: Gt.Vars(), +more: Gt.Vars(), +v: Mm.Buffers, +os: Gt.Vars(), +u: Mm.Buffers, +full: Gt.Full(vs), +stage: Gt.Own(more, G.Stage(), 0), g: Turned(vs, more, v, os, u)) -> Passed(vs, more, v, os, u):
  (+xs, g1) = g
  (+r, g2) = g1
  (xs, (pass.of(vs, more, v, Gt.Lane.vars(xs, more), u, full, stage, r), g2))
