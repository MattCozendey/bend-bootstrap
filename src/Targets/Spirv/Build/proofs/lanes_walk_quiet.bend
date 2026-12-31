# A turn that is no push makes a walk one turn longer, with the same forks
# =======================================================================
#
# LEMMA quiet: from one run of the plain machine to its place d2, with any variables, the premise More of lanes_walk_more.bend, when the operation is not `new`.
# LEMMA heads: a helper that takes 0 for the first words of the arrays: the lane's pass, and More for its walk. With this the turn is one like each other turn.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/floats/common.bend as Fc
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/turn_same.bend as Ts
import ../../Machine/proofs/heads_turn.bend as Ht
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_walk_more.bend as W

def Mu() -> Data:
  Maybe<&2, U32>

def Code.exp() -> Sh.Exp:
  Ma.And(Ma.V(Ma.Code()), Ma.K(127))

def New() -> U32:
  Ma.Op.number(Ma.Op.new{})

# No fork
# -------

# what Turn.forks says, from the code c and the value of its other half
def Forks(c: Mu(), +z: Mu()) -> Mu():
  Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, c, x => Some{Me.Bit(U32.is_eq(x, New()))}), +a => Maybe.bind(&2, U32, U32, z, b => Some{U32.and(a, b)}))

def zero.fork(z: Mu()) -> {N.Turn.is_fork(Maybe.bind(&2, U32, U32, z, b => Some{U32.and(0, b)})) == False{} : Bool}:
  match z:
    case None{}:
      {==}
    case Some{+b}:
      %Equal.sym(U32, U32.and(0, b), 0, Fc.zero.and(b)) : {U32.is_eq(U32.and(_, 1), 1) == False{} : Bool}
      {==}

def bit.fork(b: Bool, +x: U32, +k: U32, +z: Mu(), +e: {U32.is_eq(x, New()) == b : Bool}, +a: {U32.and(x, 127) == k : U32}, +n: {U32.is_eq(k, New()) == False{} : Bool}) -> {N.Turn.is_fork(Maybe.bind(&2, U32, U32, z, y => Some{U32.and(Me.Bit(b), y)})) == False{} : Bool}:
  match b:
    case False{}:
      zero.fork(z)
    case True{}:
      K.ft({N.Turn.is_fork(Maybe.bind(&2, U32, U32, z, y => Some{U32.and(Me.Bit(True{}), y)})) == False{} : Bool},
        (%Q.eq.of(x, New(), e) : {U32.is_eq(U32.and(_, 127), New()) == False{} : Bool}; %Equal.sym(U32, U32.and(x, 127), k, a) : {U32.is_eq(_, New()) == False{} : Bool}; n))

def code.fork(c: Mu(), +k: U32, +z: Mu(), +a: {Maybe.bind(&2, U32, U32, c, x => Some{U32.and(x, 127)}) == Some{k} : Mu()}, +n: {U32.is_eq(k, New()) == False{} : Bool}) -> {N.Turn.is_fork(Forks(c, z)) == False{} : Bool}:
  match c a:
    case None{} a:
      K.none.some(U32, {N.Turn.is_fork(Forks(None{}, z)) == False{} : Bool}, k, a)
    case Some{+x} a:
      bit.fork(U32.is_eq(x, New()), x, k, z, {==}, K.some.inj(U32, U32.and(x, 127), k, a), n)

def half.none(+ws: W.Vars(), +u: Mm.Buffers, +k: U32, +a: R.Is(Code.exp(), ws, u, k), +n: {U32.is_eq(k, New()) == False{} : Bool}) -> {N.Turn.half(ws, u) == Nil{} : N.Halfs()}:
  Equal.cong(Bool, N.Halfs(), b => N.Half.if(b, ws), N.Turn.is_fork(Me.Exp.eval(N.Turn.forks(), 0, ws, u)), False{},
    code.fork(Me.At(U32, ws, Ma.Code(), 0), k, Me.Exp.eval(Ma.And(G.IsFrame(Ma.V(Ma.RH())), G.Flags(Ma.V(Ma.RL()))), 0, ws, u), a, n))

# the code of the operation is still there after the turn
def code.after(+us: W.Vars(), +w: Mm.Buffers, +xs: W.Vars(), +y: Mm.Buffers, +ws: W.Vars(), +u: Mm.Buffers, +k: U32, +h: Gt.Runs(Ks.Turn.head(), 0, 0, us, w, xs, y), +a: R.Is(Code.exp(), xs, y, k), +run: W.Turns.to(us, w, ws, u)) -> R.Is(Code.exp(), ws, u, k):
  +rest = Equal.trans(R.End(), R.Run(Ks.Turn.sw(), 0, 0, xs, y), R.Run(Ma.Turn(), 0, 0, us, w), Some{Me.St{ws, u}},
    Equal.sym(R.End(), R.Run(Ma.Turn(), 0, 0, us, w), R.Run(Ks.Turn.sw(), 0, 0, xs, y),
      (%Equal.sym(Sh.Code, Ma.Turn(), Ks.Seq(Ks.Turn.head(), Ks.Turn.sw()), Ks.turn.split()) : {R.Run(_, 0, 0, us, w) == R.Run(Ks.Turn.sw(), 0, 0, xs, y) : R.End()}; Gt.after(Ks.Turn.sw(), us, w, xs, y, h))), run)
  Equal.trans(Mu(), Me.Exp.eval(Code.exp(), 0, ws, u), Me.Exp.eval(Code.exp(), 0, xs, y), Some{k},
    Equal.cong(Mu(), Mu(), z => Maybe.bind(&2, U32, U32, z, x => Some{U32.and(x, 127)}), Me.At(U32, ws, Ma.Code(), 0), Me.At(U32, xs, Ma.Code(), 0), Ts.stays(Ks.Turn.sw(), 0, 0, Ma.Code(), xs, y, Me.St{ws, u}, {==}, rest)), a)

# The premise of a longer walk
# ----------------------------

def Next(+us: W.Vars(), +w: Mm.Buffers, +d2: S.Cpu, +w2: Mm.Buffers) -> Data:
  Hp.Ex(W.Vars(), ws => Gc.And(W.Turns.to(us, w, ws, w2), Gc.And(S.Vars.cpu(ws, d2), {N.Turn.half(ws, w2) == Nil{} : N.Halfs()})))

def next(+xs: W.Vars(), +us: W.Vars(), +w: Mm.Buffers, +y: Mm.Buffers, +d2: S.Cpu, +w2: Mm.Buffers, +k: U32, +a: R.Is(Code.exp(), xs, y, k), +n: {U32.is_eq(k, New()) == False{} : Bool},
  h: Ts.Same(Ts.Seen(), R.Run(Ks.Turn.head(), 0, 0, us, w), Me.St{xs, y}), e: Hp.Ex(W.Vars(), ws => Gc.And(W.Turns.to(us, w, ws, w2), S.Vars.cpu(ws, d2)))) -> Next(us, w, d2, w2):
  (+ps, h1) = h
  (+r, h2) = h1
  (+q, _) = h2
  (+ws, e1) = e
  (+run, c) = e1
  (ws, (run, (c, half.none(ws, w2, k, code.after(us, w, ps, y, ws, w2, k, r, Ts.value(Code.exp(), Ts.Seen(), xs, ps, y, k, {==}, q, a), run), n))))

# LEMMA. vs, ws: the variables of one run; xs, y: after its head; k: the operation
def quiet(+vs: W.Vars(), +w: Mm.Buffers, +ws: W.Vars(), +w2: Mm.Buffers, +xs: W.Vars(), +y: Mm.Buffers, +k: U32, +d: S.Cpu, +d2: S.Cpu, +two: U32, +full: Gt.Full(vs), +c: S.Vars.cpu(vs, d), +t: W.Two.is(vs, two),
  +h: Gt.Runs(Ks.Turn.head(), 0, 0, vs, w, xs, y), +a: R.Is(Code.exp(), xs, y, k), +n: {U32.is_eq(k, New()) == False{} : Bool}, +run: W.Turns.to(vs, w, ws, w2), +c2: S.Vars.cpu(ws, d2)) -> W.More(two, d, w, d2, w2, Nil{}):
  +us => +fu => +b => +tu =>
    next(xs, us, w, y, d2, w2, k, a, n, Ts.same(Ks.Turn.head(), 0, 0, Ts.Kept(), Ts.Seen(), vs, us, w, Me.St{xs, y}, Ts.flow.head(), W.agree(vs, us, d, two, full, fu, c, b, t, tu), full, fu, h),
      W.any(vs, us, w, ws, w2, d, d2, two, full, fu, c, b, t, tu, run, c2))

# LEMMA. The walk with this turn
def walk(+j: Nat, +a: Bool, +la: Bool, +tw: Nat, +two: U32, +vs: W.Vars(), +v: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), +d2: S.Cpu, +w2: Mm.Buffers, +full: Gt.Full(vs), +t: W.Two.is(vs, two), +q: S.Control.is(w, 0, 0), h: N.Walk.go(j, a, la, tw, vs, v, d, w, hs), f: W.More(two, d, w, d2, w2, Nil{})) ->
  N.Walk.go(1n+j, a, False{}, tw, vs, v, d2, w2, hs):
  %Equal.sym(N.Halfs(), hs, List.append(&2, N.Half, hs, Nil{}), W.app.nil(hs)) : N.Walk.go(1n+j, a, False{}, tw, vs, v, d2, w2, _)
  W.more(j, a, la, tw, two, vs, v, d, w, hs, d2, w2, Nil{}, full, t, q, h, f)

# LEMMA. The lane l > 0 at d on the buffers w, whose variables are vs and more: it reads one of the first words of the arrays (Ht.heads), and its pass of the loop goes where the machine goes
def heads(+vs: W.Vars(), +more: W.Vars(), +w: Mm.Buffers, +xs: W.Vars(), +y: Mm.Buffers, +ws: W.Vars(), +w2: Mm.Buffers, +x: U32, +at: U32, +d: S.Cpu, +d2: S.Cpu, +two: U32, +full: Gt.Full(vs), +c: S.Vars.cpu(vs, d), +t: W.Two.is(vs, two),
  +goes: Gt.Own(more, G.Goes(), 0), +again: Gt.Own(more, G.Again(), 0), +stage: Gt.Own(more, G.Stage(), 0), +h: Gt.Runs(Ks.Turn.head(), 0, 0, vs, w, xs, y), +a: R.Is(Code.exp(), xs, y, Ht.Get()), +ok: R.Is(Gt.Arrays.test(), Gt.Lane.vars(xs, more), y, x),
  +n: {U32.is_ne(x, 0) == True{} : Bool}, +b: R.Is(Ma.Shr(Ma.X(), 2), xs, y, at), +j: R.Is(Ma.V(Ma.U()), Me.With(U32, xs, Ma.U(), 0, at), y, at), +l: {Me.Read(y, 2, at) == Some{0} : Mu()}, +l2: {Me.Read(y, 2, U32.add(at, 1)) == Some{0} : Mu()},
  +run: W.Turns.to(vs, w, ws, w2), +c2: S.Vars.cpu(ws, d2)) -> Ht.Passed(vs, more, w, ws, w2) & W.More(two, d, w, d2, w2, Nil{}):
  (Ht.pass(vs, more, w, ws, w2, full, stage, Ht.heads(vs, more, w, xs, y, ws, w2, x, at, full, goes, again, h, a, ok, n, b, j, l, l2, run)), quiet(vs, w, ws, w2, xs, y, Ht.Get(), d, d2, two, full, c, t, h, a, {==}, run, c2))
