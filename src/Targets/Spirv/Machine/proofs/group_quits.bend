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

# A lane that works for an offer gives up
# =======================================
#
# When the call of the offer returns to nobody, it has no result, or there is no more memory. FACT lent: then the turn of ../group.bend says that the lane has
# failed (Fail), and stops it. The machine would go on at the start of the program, where only the first lane was. It writes one word, the one that says whether
# the piece is full, so the host gets no question from this lane.

# the variables of the lane after it gave up
def Given.up(us: Gt.Vars()) -> Gt.Vars():
  Me.With(U32, Me.With(U32, us, G.Fail(), 0, 1), Ma.Run(), 0, 0)

# the word that says whether the piece is full: j is its place, and x is 1 for each lane but the first one
def Full.said(+us: Gt.Vars(), +v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Sigma<&2, &2, U32, j => K.P2(R.Is(Ma.Add(Ma.V(G.Rel()), Ma.K(G.At.full())), us, v, j), Sigma<&2, &2, U32, x => K.P2(R.Is(Ma.Ne(Ma.V(G.Me()), Ma.K(0)), us, v, x), {Me.Write(v, 0, j, x) == Some{u} : Maybe<&2, Mm.Buffers>})>)>

# the operation. t: the lane is in the program, and works for an offer
def lent.op(+k: U32, +i: U32, +us: Gt.Vars(), +v: Mm.Buffers, +u: Mm.Buffers, +y: U32, t: R.Is(Gt.Return.test(), us, v, y), n: {U32.is_ne(y, 0) == True{} : Bool}, s: Full.said(us, v, u)) ->
  Gt.Runs(G.Group.op(Ma.Op.return{}), k, i, us, v, Given.up(us), u):
  (+j, (+hj, (+x, (+hx, +w)))) = s
  R.if.yes(q => {q == Some{Me.St{Given.up(us), u}} : R.End()}, Gt.Return.test(), G.Hold(Ma.K(G.At.full()), Ma.Ne(Ma.V(G.Me()), Ma.K(0)), G.GiveUp()), Ma.Op.code(Ma.Op.return{}), Ma.End(), k, i, us, v, y, t, n,
    R.put(q => {R.Then(q, Ma.End(), k, i) == Some{Me.St{Given.up(us), u}} : R.End()}, 0, Ma.Add(Ma.V(G.Rel()), Ma.K(G.At.full())), Ma.Ne(Ma.V(G.Me()), Ma.K(0)), G.GiveUp(), k, i, us, v, j, x, u, hj, hx, w, {==}))

# The end of a turn whose operation is no test
# --------------------------------------------

# nx: the next instruction; l: how many turns the lane had left
def Tail.vars(+us: Gt.Vars(), +nx: U32, +l: U32) -> Gt.Vars():
  +zs = {Me.With(U32, us, Ma.Pc(), 0, nx) : Gt.Vars()}
  Bool.pick(Gt.Vars(), U32.is_ne(l, 0), Me.With(U32, zs, Ma.Left(), 0, U32.sub(l, 1)), Me.With(U32, zs, Ma.Run(), 0, 0))

def tail.if(b: Bool, +us: Gt.Vars(), +v: Mm.Buffers, +nx: U32, +l: U32, +hn: R.Is(Ma.V(Ma.Next()), us, v, nx), +hl: R.Is(Ma.V(Ma.Left()), us, v, l), +e: {U32.is_ne(l, 0) == b : Bool}) -> Gt.Runs(Ks.Turn.tail(), 0, 0, us, v, Tail.vars(us, nx, l), v):
  match b:
    case True{}:
      +zs = {Me.With(U32, us, Ma.Pc(), 0, nx) : Gt.Vars()}
      +hz = {Equal.trans(Maybe<&2, U32>, Me.At(U32, zs, Ma.Left(), 0), Me.At(U32, us, Ma.Left(), 0), Some{l}, Sc.with.other(us, Ma.Pc(), 0, nx, Ma.Left(), {==}), hl) : R.Is(Ma.V(Ma.Left()), Me.With(U32, us, Ma.Pc(), 0, nx), v, l)}
      +less = Ma.Let(Ma.Left(), Ma.Sub(Ma.V(Ma.Left()), Ma.K(1)), Ma.End())
      +stop = Ma.Let(Ma.Run(), Ma.K(0), Ma.End())
      %Equal.sym(Bool, U32.is_ne(l, 0), True{}, e) : {R.Run(Ks.Turn.tail(), 0, 0, us, v) == Some{Me.St{Bool.pick(Gt.Vars(), _, Me.With(U32, Me.With(U32, us, Ma.Pc(), 0, nx), Ma.Left(), 0, U32.sub(l, 1)), Me.With(U32, Me.With(U32, us, Ma.Pc(), 0, nx), Ma.Run(), 0, 0)), v}} : R.End()}
      +ws = {Me.With(U32, Me.With(U32, us, Ma.Pc(), 0, nx), Ma.Left(), 0, U32.sub(l, 1)) : Gt.Vars()}
      R.set(q => {q == Some{Me.St{ws, v}} : R.End()}, Ma.Pc(), Ma.V(Ma.Next()), Sh.Code.if{Ma.V(Ma.Left()), less, stop, Ma.End()}, 0, 0, us, v, nx, hn,
        R.if.yes(q => {q == Some{Me.St{ws, v}} : R.End()}, Ma.V(Ma.Left()), less, stop, Ma.End(), 0, 0, zs, v, l, hz, e,
          R.set(q => {R.Then(q, Ma.End(), 0, 0) == Some{Me.St{ws, v}} : R.End()}, Ma.Left(), Ma.Sub(Ma.V(Ma.Left()), Ma.K(1)), Ma.End(), 0, 0, zs, v, U32.sub(l, 1), R.bin(Sh.Bin.sub{}, Ma.V(Ma.Left()), Ma.K(1), zs, v, l, 1, U32.sub(l, 1), hz, {==}, {==}), {==})))
    case False{}:
      +zs = {Me.With(U32, us, Ma.Pc(), 0, nx) : Gt.Vars()}
      +hz = {Equal.trans(Maybe<&2, U32>, Me.At(U32, zs, Ma.Left(), 0), Me.At(U32, us, Ma.Left(), 0), Some{l}, Sc.with.other(us, Ma.Pc(), 0, nx, Ma.Left(), {==}), hl) : R.Is(Ma.V(Ma.Left()), Me.With(U32, us, Ma.Pc(), 0, nx), v, l)}
      +less = Ma.Let(Ma.Left(), Ma.Sub(Ma.V(Ma.Left()), Ma.K(1)), Ma.End())
      +stop = Ma.Let(Ma.Run(), Ma.K(0), Ma.End())
      %Equal.sym(Bool, U32.is_ne(l, 0), False{}, e) : {R.Run(Ks.Turn.tail(), 0, 0, us, v) == Some{Me.St{Bool.pick(Gt.Vars(), _, Me.With(U32, Me.With(U32, us, Ma.Pc(), 0, nx), Ma.Left(), 0, U32.sub(l, 1)), Me.With(U32, Me.With(U32, us, Ma.Pc(), 0, nx), Ma.Run(), 0, 0)), v}} : R.End()}
      +ws = {Me.With(U32, Me.With(U32, us, Ma.Pc(), 0, nx), Ma.Run(), 0, 0) : Gt.Vars()}
      R.set(q => {q == Some{Me.St{ws, v}} : R.End()}, Ma.Pc(), Ma.V(Ma.Next()), Sh.Code.if{Ma.V(Ma.Left()), less, stop, Ma.End()}, 0, 0, us, v, nx, hn,
        R.if.no(q => {q == Some{Me.St{ws, v}} : R.End()}, Ma.V(Ma.Left()), less, stop, Ma.End(), 0, 0, zs, v, l, hz, e, {==}))

def tail(+us: Gt.Vars(), +v: Mm.Buffers, +nx: U32, +l: U32, +hn: R.Is(Ma.V(Ma.Next()), us, v, nx), +hl: R.Is(Ma.V(Ma.Left()), us, v, l)) -> Gt.Runs(Ks.Turn.tail(), 0, 0, us, v, Tail.vars(us, nx, l), v):
  tail.if(U32.is_ne(l, 0), us, v, nx, l, hn, hl, {==})

# there is nothing to put in a local
def given.none(+us: Gt.Vars(), +v: Mm.Buffers, hm: R.Is(Ma.V(Ma.Many.var()), us, v, 0)) -> Gt.Runs(Ma.Given(), 0, 0, us, v, us, v):
  +puts = {Sh.Code.set{Ma.U(), Ma.Shl(Ma.Add(Ma.V(Ma.To()), Ma.V(Ma.PD())), 1), Sh.Code.put{0, Ma.V(Ma.U()), Ma.V(Ma.RL()), Sh.Code.put{0, Ma.Add(Ma.V(Ma.U()), Ma.K(1)), Ma.V(Ma.RH()),
    Sh.Code.if{Ma.Eq(Ma.V(Ma.Many.var()), Ma.K(2)), Ma.Put(0, Ma.Add(Ma.V(Ma.U()), Ma.K(2)), Ma.Y(), Ma.Put(0, Ma.Add(Ma.V(Ma.U()), Ma.K(3)), Ma.YH(), Ma.End())), Ma.End(), Ma.End()}}}} : Sh.Code}
  R.if.no(q => {q == Some{Me.St{us, v}} : R.End()}, Ma.V(Ma.Many.var()), puts, Ma.End(), Ma.End(), 0, 0, us, v, 0, hm, {==}, {==})

# after the return, which has the number 69
def tested(+us: Gt.Vars(), +v: Mm.Buffers, +nx: U32, +l: U32, +a: R.Is(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), us, v, 69), +hn: R.Is(Ma.V(Ma.Next()), us, v, nx), +hl: R.Is(Ma.V(Ma.Left()), us, v, l), hm: R.Is(Ma.V(Ma.Many.var()), us, v, 0)) ->
  Gt.Runs(Ma.Tested(Ks.Turn.tail()), 0, 0, us, v, Tail.vars(us, nx, l), v):
  +ws = Tail.vars(us, nx, l)
  +more = {Sh.Code.if{Ma.Lt(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.K(71)), Ma.End(), Ma.Floats(), Ma.Given()} : Sh.Code}
  Equal.trans(R.End(), R.Run(Ma.Tested(Ks.Turn.tail()), 0, 0, us, v), R.Run(Ts.No(), 0, 0, us, v), Some{Me.St{ws, v}}, Ts.tested.no(us, v, 69, a, {==}),
    R.if.no(q => {q == Some{Me.St{ws, v}} : R.End()}, Ma.K(0), Ma.End(), more, Ks.Turn.tail(), 0, 0, us, v, 0, {==}, {==},
      R.if.yes(q => {R.Then(q, Ks.Turn.tail(), 0, 0) == Some{Me.St{ws, v}} : R.End()}, Ma.Lt(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.K(71)), Ma.End(), Ma.Floats(), Ma.Given(), 0, 0, us, v, 1,
        R.bin(Sh.Bin.lt{}, Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.K(71), us, v, 69, 71, 1, a, {==}, {==}), {==},
          R.then(q => {R.Then(q, Ks.Turn.tail(), 0, 0) == Some{Me.St{ws, v}} : R.End()}, Some{Me.St{us, v}}, Ma.Given(), 0, 0, us, v, {==},
            R.then(q => {q == Some{Me.St{ws, v}} : R.End()}, R.Run(Ma.Given(), 0, 0, us, v), Ks.Turn.tail(), 0, 0, us, v, given.none(us, v, hm), tail(us, v, nx, l, hn, hl))))))

# THE TURN
# --------

# the lane has failed
def Own.up(+more: Gt.Vars()) -> Gt.Vars():
  Me.With(U32, more, G.Fail(), Ma.Vars.count(), 1)

def own.stays(+more: Gt.Vars(), +i: U32, +x: U32, n: {U32.is_eq(G.Fail(), i) == False{} : Bool}, o: Gt.Own(more, i, x)) -> Gt.Own(Own.up(more), i, x):
  Equal.trans(Maybe<&2, U32>, Me.At(U32, Own.up(more), i, Ma.Vars.count()), Me.At(U32, more, i, Ma.Vars.count()), Some{x}, Sc.with.other(more, G.Fail(), Ma.Vars.count(), 1, i, n), o)

def has.run(+vs: Gt.Vars(), full: Gt.Full(vs)) -> Sc.Yes(Gt.Has(Gt.Shape(vs), Ma.Run(), 0)):
  %Equal.sym(Gt.Vars(), Gt.Shape(vs), Gt.First(), full) : Sc.Yes(Gt.Has(_, Ma.Run(), 0))
  {==}

def up.own(+xs: Gt.Vars(), +more: Gt.Vars(), +full: Gt.Full(xs)) -> {Given.up(Gt.Lane.vars(xs, more)) == Gt.Lane.vars(Me.With(U32, xs, Ma.Run(), 0, 0), Own.up(more)) : Gt.Vars()}:
  %Equal.sym(Gt.Vars(), Me.With(U32, Gt.Lane.vars(xs, more), G.Fail(), 0, 1), Gt.Lane.vars(xs, Own.up(more)), Gt.own.with(xs, more, G.Fail(), 1, full, {==})) : {Me.With(U32, _, Ma.Run(), 0, 0) == Gt.Lane.vars(Me.With(U32, xs, Ma.Run(), 0, 0), Own.up(more)) : Gt.Vars()}
  Gt.with.app(xs, Own.up(more), Ma.Run(), 0, 0, has.run(xs, full))

def full.run(+xs: Gt.Vars(), full: Gt.Full(xs)) -> Gt.Full(Me.With(U32, xs, Ma.Run(), 0, 0)):
  Equal.trans(Gt.Vars(), Gt.Shape(Me.With(U32, xs, Ma.Run(), 0, 0)), Gt.Shape(xs), Gt.First(), Gt.shape.with(xs, Ma.Run(), 0, 0), full)

# FACT lent: the lane is before a return in the program (xs, y: after the head of the turn) and works for an offer. Then this turn stops it, and it has failed. u: the buffers with the one word
def lent(+vs: Gt.Vars(), +more: Gt.Vars(), +v: Mm.Buffers, +xs: Gt.Vars(), +y: Mm.Buffers, +u: Mm.Buffers, +nx: U32, +l: U32, +t: U32, +full: Gt.Full(vs), +goes: Gt.Own(more, G.Goes(), 0), +again: Gt.Own(more, G.Again(), 0),
  +h: Gt.Runs(Ks.Turn.head(), 0, 0, vs, v, xs, y), +a: R.Is(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), xs, y, 69), +hn: R.Is(Ma.V(Ma.Next()), xs, y, nx), +hl: R.Is(Ma.V(Ma.Left()), xs, y, l), +hm: R.Is(Ma.V(Ma.Many.var()), xs, y, 0),
  +ht: R.Is(Gt.Return.test(), Gt.Lane.vars(xs, more), y, t), +n: {U32.is_ne(t, 0) == True{} : Bool}, s: Full.said(Gt.Lane.vars(xs, more), y, u)) ->
  Gt.Runs(G.Group.turn(), 0, 0, Gt.Lane.vars(vs, more), v, Gt.Lane.vars(Tail.vars(Me.With(U32, xs, Ma.Run(), 0, 0), nx, l), Own.up(more)), u):
  +ys = {Me.With(U32, xs, Ma.Run(), 0, 0) : Gt.Vars()}
  +f1 = Gt.wide.full(Ks.Turn.head(), 0, 0, vs, v, xs, y, {==}, full, h)
  +ac = {Equal.trans(Maybe<&2, U32>, Me.At(U32, ys, Ma.Code(), 0), Me.At(U32, xs, Ma.Code(), 0), Me.At(U32, xs, Ma.Code(), 0), Sc.with.other(xs, Ma.Run(), 0, 0, Ma.Code(), {==}), {==}) : {Me.At(U32, Me.With(U32, xs, Ma.Run(), 0, 0), Ma.Code(), 0) == Me.At(U32, xs, Ma.Code(), 0) : Maybe<&2, U32>}}
  Gt.turn.by(69, vs, more, v, xs, y, ys, Own.up(more), u, Tail.vars(ys, nx, l), u, full, full.run(xs, f1), own.stays(more, G.Goes(), 0, {==}, goes), own.stays(more, G.Again(), 0, {==}, again), h, a,
    (%up.own(xs, more, f1) : Gt.Runs(G.Group.cases(Ma.Ops.all()), 69, 0, Gt.Lane.vars(xs, more), y, _, u); lent.op(69, 69, Gt.Lane.vars(xs, more), y, u, t, ht, n, s)),
    tested(ys, u, nx, l,
      (%Equal.sym(Maybe<&2, U32>, Me.At(U32, ys, Ma.Code(), 0), Me.At(U32, xs, Ma.Code(), 0), ac) : {Maybe.bind(&2, U32, U32, _, c => Me.Bin.eval(Sh.Bin.and{}, c, 127)) == Some{69} : Maybe<&2, U32>}; a),
      Equal.trans(Maybe<&2, U32>, Me.At(U32, ys, Ma.Next(), 0), Me.At(U32, xs, Ma.Next(), 0), Some{nx}, Sc.with.other(xs, Ma.Run(), 0, 0, Ma.Next(), {==}), hn),
      Equal.trans(Maybe<&2, U32>, Me.At(U32, ys, Ma.Left(), 0), Me.At(U32, xs, Ma.Left(), 0), Some{l}, Sc.with.other(xs, Ma.Run(), 0, 0, Ma.Left(), {==}), hl),
      Equal.trans(Maybe<&2, U32>, Me.At(U32, ys, Ma.Many.var(), 0), Me.At(U32, xs, Ma.Many.var(), 0), Some{0}, Sc.with.other(xs, Ma.Run(), 0, 0, Ma.Many.var(), {==}), hm)))
