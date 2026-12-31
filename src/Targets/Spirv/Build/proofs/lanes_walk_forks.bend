# A turn makes a walk one turn longer, with the fork that it pushes
# ================================================================
#
# LEMMA forks: as quiet of lanes_walk_quiet.bend, for each operation that is no test, `new` among them: from one run of the plain machine, with any variables, the premise More of lanes_walk_more.bend.
# The walk then has the halves that this one run gives. LEMMA walk: the walk.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/turn_same.bend as Ts
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_walk_more.bend as W

def Mu() -> Data:
  Maybe<&2, U32>

def Code.exp() -> Sh.Exp:
  Ma.And(Ma.V(Ma.Code()), Ma.K(127))

# the variables that two runs of a turn have the same at its end
def Last() -> Ts.Mask():
  Ts.Ends(Ts.Code.flow(Ts.No(), Ts.Seen()))

def Alike(+vs: W.Vars(), +us: W.Vars()) -> Data:
  {Ts.Only(vs, Last()) == Ts.Only(us, Last()) : W.Vars()}

# What they say of the forks and of the place
# -------------------------------------------

def var.same(+vs: W.Vars(), +us: W.Vars(), +i: U32, +q: Alike(vs, us), +h: Ts.Yes(Ts.Mask.has(Last(), i, 0))) -> {Me.At(U32, vs, i, 0) == Me.At(U32, us, i, 0) : Mu()}:
  K.trans3(Mu(), Me.At(U32, vs, i, 0), Me.At(U32, Ts.Only(vs, Last()), i, 0), Me.At(U32, Ts.Only(us, Last()), i, 0), Me.At(U32, us, i, 0), Equal.sym(Mu(), Me.At(U32, Ts.Only(vs, Last()), i, 0), Me.At(U32, vs, i, 0), Ts.at(vs, Last(), i, 0, h)),
    Equal.cong(W.Vars(), Mu(), l => Me.At(U32, l, i, 0), Ts.Only(vs, Last()), Ts.Only(us, Last()), q), Ts.at(us, Last(), i, 0, h))

def var.to(+vs: W.Vars(), +us: W.Vars(), +i: U32, +x: U32, +q: Alike(vs, us), +h: Ts.Yes(Ts.Mask.has(Last(), i, 0)), a: S.Vars.has(vs, i, x)) -> S.Vars.has(us, i, x):
  Equal.trans(Mu(), Me.At(U32, us, i, 0), Me.At(U32, vs, i, 0), Some{x}, Equal.sym(Mu(), Me.At(U32, vs, i, 0), Me.At(U32, us, i, 0), var.same(vs, us, i, q, h)), a)

def cpu.to(+vs: W.Vars(), +us: W.Vars(), d: S.Cpu, +q: Alike(vs, us), c: S.Vars.cpu(vs, d)) -> S.Vars.cpu(us, d):
  match d c:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc} Tuple{a, Tuple{b, Tuple{e, Tuple{f, g}}}}:
      (var.to(vs, us, Ma.Pc(), pc, q, {==}, a), (var.to(vs, us, Ma.Fp(), fp, q, {==}, b), (var.to(vs, us, Ma.Alt(), alt, q, {==}, e), (var.to(vs, us, Ma.Sp(), sp, q, {==}, f), var.to(vs, us, Ma.Acc(), acc, q, {==}, g)))))

def If(b: Bool, x: Mu(), y: Mu()) -> N.Halfs():
  match b:
    case True{}:
      N.Half.of(x, y)
    case False{}:
      Nil{}

def if.is(b: Bool, +vs: W.Vars()) -> {N.Half.if(b, vs) == If(b, Me.At(U32, vs, Ma.RL(), 0), Me.At(U32, vs, Ma.RH(), 0)) : N.Halfs()}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def half.same(+vs: W.Vars(), +us: W.Vars(), +u: Mm.Buffers, +q: Alike(vs, us)) -> {N.Turn.half(us, u) == N.Turn.half(vs, u) : N.Halfs()}:
  +a = N.Turn.is_fork(Me.Exp.eval(N.Turn.forks(), 0, vs, u))
  +b = N.Turn.is_fork(Me.Exp.eval(N.Turn.forks(), 0, us, u))
  +e = Equal.cong(Mu(), Bool, z => N.Turn.is_fork(z), Me.Exp.eval(N.Turn.forks(), 0, vs, u), Me.Exp.eval(N.Turn.forks(), 0, us, u), Ts.exp(N.Turn.forks(), Last(), vs, us, u, {==}, q))
  %Equal.sym(N.Halfs(), N.Half.if(b, us), If(b, Me.At(U32, us, Ma.RL(), 0), Me.At(U32, us, Ma.RH(), 0)), if.is(b, us)) : {_ == N.Half.if(a, vs) : N.Halfs()}
  %Equal.sym(N.Halfs(), N.Half.if(a, vs), If(a, Me.At(U32, vs, Ma.RL(), 0), Me.At(U32, vs, Ma.RH(), 0)), if.is(a, vs)) : {If(b, Me.At(U32, us, Ma.RL(), 0), Me.At(U32, us, Ma.RH(), 0)) == _ : N.Halfs()}
  %e : {If(_, Me.At(U32, us, Ma.RL(), 0), Me.At(U32, us, Ma.RH(), 0)) == If(a, Me.At(U32, vs, Ma.RL(), 0), Me.At(U32, vs, Ma.RH(), 0)) : N.Halfs()}
  %var.same(vs, us, Ma.RL(), q, {==}) : {If(a, _, Me.At(U32, us, Ma.RH(), 0)) == If(a, Me.At(U32, vs, Ma.RL(), 0), Me.At(U32, vs, Ma.RH(), 0)) : N.Halfs()}
  %var.same(vs, us, Ma.RH(), q, {==}) : {If(a, Me.At(U32, vs, Ma.RL(), 0), _) == If(a, Me.At(U32, vs, Ma.RL(), 0), Me.At(U32, vs, Ma.RH(), 0)) : N.Halfs()}
  {==}

# A second run
# ------------

def Next(+us: W.Vars(), +w: Mm.Buffers, +d2: S.Cpu, +w2: Mm.Buffers, +gs: N.Halfs()) -> Data:
  Hp.Ex(W.Vars(), ws => Gc.And(W.Turns.to(us, w, ws, w2), Gc.And(S.Vars.cpu(ws, d2), {N.Turn.half(ws, w2) == gs : N.Halfs()})))

def Tail() -> Sh.Code:
  Ma.Tested(Ks.Turn.tail())

def code.stays(+xs: W.Vars(), +y: Mm.Buffers, +ys: W.Vars(), +z: Mm.Buffers, +k: U32, +a: R.Is(Code.exp(), xs, y, k), +c: Gt.Runs(Ma.Ops.cases(Ma.Ops.all()), k, 0, xs, y, ys, z)) -> R.Is(Code.exp(), ys, z, k):
  Equal.trans(Mu(), Me.Exp.eval(Code.exp(), 0, ys, z), Me.Exp.eval(Code.exp(), 0, xs, y), Some{k},
    Equal.cong(Mu(), Mu(), q => Maybe.bind(&2, U32, U32, q, x => Some{U32.and(x, 127)}), Me.At(U32, ys, Ma.Code(), 0), Me.At(U32, xs, Ma.Code(), 0), Ts.stays(Ma.Ops.cases(Ma.Ops.all()), k, 0, Ma.Code(), xs, y, Me.St{ys, z}, {==}, c)), a)

def ended(+ws: W.Vars(), +w2: Mm.Buffers, +us: W.Vars(), +w: Mm.Buffers, +zs: W.Vars(), +z: Mm.Buffers, +d2: S.Cpu, +c2: S.Vars.cpu(ws, d2), +run: {R.Run(Ma.Turn(), 0, 0, us, w) == R.Run(Ts.No(), 0, 0, zs, z) : R.End()}, h: Ts.Same(Last(), R.Run(Ts.No(), 0, 0, zs, z), Me.St{ws, w2})) ->
  Next(us, w, d2, w2, N.Turn.half(ws, w2)):
  (+ls, h1) = h
  (r, h2) = h1
  (+q, _) = h2
  (ls, (Equal.trans(R.End(), R.Run(Ma.Turn(), 0, 0, us, w), R.Run(Ts.No(), 0, 0, zs, z), Some{Me.St{ls, w2}}, run, r), (cpu.to(ws, ls, d2, q, c2), half.same(ws, ls, w2, q))))

def second(+vs: W.Vars(), +us: W.Vars(), +w: Mm.Buffers, +ws: W.Vars(), +w2: Mm.Buffers, +xs: W.Vars(), +y: Mm.Buffers, +ys: W.Vars(), +z: Mm.Buffers, +ps: W.Vars(), +k: U32, +d2: S.Cpu, +c2: S.Vars.cpu(ws, d2), +l: {U32.is_lt(k, 6) == False{} : Bool},
  +h: Gt.Runs(Ks.Turn.head(), 0, 0, vs, w, xs, y), +a: R.Is(Code.exp(), xs, y, k), +c: Gt.Runs(Ma.Ops.cases(Ma.Ops.all()), k, 0, xs, y, ys, z), +run: W.Turns.to(vs, w, ws, w2),
  +hu: Gt.Runs(Ks.Turn.head(), 0, 0, us, w, ps, y), +au: R.Is(Code.exp(), ps, y, k), e: Ts.Same(Ts.Seen(), R.Run(Ma.Ops.cases(Ma.Ops.all()), k, 0, ps, y), Me.St{ys, z})) -> Next(us, w, d2, w2, N.Turn.half(ws, w2)):
  (+zs, e1) = e
  (+cu, e2) = e1
  (+q, e3) = e2
  (+fy, +fz) = e3
  +ay = code.stays(xs, y, ys, z, k, a, c)
  +az = code.stays(ps, y, zs, z, k, au, cu)
  ended(ws, w2, us, w, zs, z, d2, c2, Equal.trans(R.End(), R.Run(Ma.Turn(), 0, 0, us, w), R.Run(Tail(), 0, 0, zs, z), R.Run(Ts.No(), 0, 0, zs, z), Gt.turn.last(k, us, w, ps, y, zs, z, hu, au, cu), Ts.tested.no(zs, z, k, az, l)),
    Ts.same(Ts.No(), 0, 0, Ts.Seen(), Last(), ys, zs, z, Me.St{ws, w2}, Ts.flow.no(), q, fy, fz,
      K.trans3(R.End(), R.Run(Ts.No(), 0, 0, ys, z), R.Run(Tail(), 0, 0, ys, z), R.Run(Ma.Turn(), 0, 0, vs, w), Some{Me.St{ws, w2}}, Equal.sym(R.End(), R.Run(Tail(), 0, 0, ys, z), R.Run(Ts.No(), 0, 0, ys, z), Ts.tested.no(ys, z, k, ay, l)),
        Equal.sym(R.End(), R.Run(Ma.Turn(), 0, 0, vs, w), R.Run(Tail(), 0, 0, ys, z), Gt.turn.last(k, vs, w, xs, y, ys, z, h, a, c)), run)))

def first(+vs: W.Vars(), +us: W.Vars(), +w: Mm.Buffers, +ws: W.Vars(), +w2: Mm.Buffers, +xs: W.Vars(), +y: Mm.Buffers, +ys: W.Vars(), +z: Mm.Buffers, +k: U32, +d2: S.Cpu, +c2: S.Vars.cpu(ws, d2), +l: {U32.is_lt(k, 6) == False{} : Bool},
  +h: Gt.Runs(Ks.Turn.head(), 0, 0, vs, w, xs, y), +a: R.Is(Code.exp(), xs, y, k), +c: Gt.Runs(Ma.Ops.cases(Ma.Ops.all()), k, 0, xs, y, ys, z), +run: W.Turns.to(vs, w, ws, w2),
  e: Ts.Same(Ts.Seen(), R.Run(Ks.Turn.head(), 0, 0, us, w), Me.St{xs, y})) -> Next(us, w, d2, w2, N.Turn.half(ws, w2)):
  (+ps, e1) = e
  (+hu, e2) = e1
  (+q, e3) = e2
  (+fx, +fp) = e3
  second(vs, us, w, ws, w2, xs, y, ys, z, ps, k, d2, c2, l, h, a, c, run, hu, Ts.value(Code.exp(), Ts.Seen(), xs, ps, y, k, {==}, q, a),
    Ts.same(Ma.Ops.cases(Ma.Ops.all()), k, 0, Ts.Seen(), Ts.Seen(), xs, ps, y, Me.St{ys, z}, Ts.flow.ops(), q, fx, fp, c))

# LEMMA. m: the state before and after the operation of the run (mid of ../../Machine/proofs/group_turn.bend gives it)
def forks(+vs: W.Vars(), +w: Mm.Buffers, +ws: W.Vars(), +w2: Mm.Buffers, +xs: W.Vars(), +y: Mm.Buffers, +ys: W.Vars(), +z: Mm.Buffers, +k: U32, +d: S.Cpu, +d2: S.Cpu, +two: U32, +full: Gt.Full(vs), +c: S.Vars.cpu(vs, d), +t: W.Two.is(vs, two),
  +m: Gt.Mid.is(vs, w, Gt.Mid{k, xs, y, ys, z}), +l: {U32.is_lt(k, 6) == False{} : Bool}, +run: W.Turns.to(vs, w, ws, w2), +c2: S.Vars.cpu(ws, d2)) -> W.More(two, d, w, d2, w2, N.Turn.half(ws, w2)):
  (+h, m1) = m
  (+a, +o) = m1
  +us => +fu => +b => +tu =>
    first(vs, us, w, ws, w2, xs, y, ys, z, k, d2, c2, l, h, a, o, run, Ts.same(Ks.Turn.head(), 0, 0, Ts.Kept(), Ts.Seen(), vs, us, w, Me.St{xs, y}, Ts.flow.head(), W.agree(vs, us, d, two, full, fu, c, b, t, tu), full, fu, h))

# LEMMA
def walk(+j: Nat, +a: Bool, +la: Bool, +tw: Nat, +two: U32, +vs: W.Vars(), +v: Mm.Buffers, +d: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), +ls: W.Vars(), +ws: W.Vars(), +w2: Mm.Buffers, +xs: W.Vars(), +y: Mm.Buffers, +ys: W.Vars(), +z: Mm.Buffers, +k: U32, +d2: S.Cpu,
  +fv: Gt.Full(vs), +tv: W.Two.is(vs, two), +full: Gt.Full(ls), +c: S.Vars.cpu(ls, d), +t: W.Two.is(ls, two), +q: S.Control.is(w, 0, 0), h: N.Walk.go(j, a, la, tw, vs, v, d, w, hs), +m: Gt.Mid.is(ls, w, Gt.Mid{k, xs, y, ys, z}), +l: {U32.is_lt(k, 6) == False{} : Bool}, +run: W.Turns.to(ls, w, ws, w2),
  +c2: S.Vars.cpu(ws, d2)) -> N.Walk.go(1n+j, a, False{}, tw, vs, v, d2, w2, List.append(&2, N.Half, hs, N.Turn.half(ws, w2))):
  W.more(j, a, la, tw, two, vs, v, d, w, hs, d2, w2, N.Turn.half(ws, w2), fv, tv, q, h, forks(ls, w, ws, w2, xs, y, ys, z, k, d, d2, two, full, c, t, m, l, run, c2))
