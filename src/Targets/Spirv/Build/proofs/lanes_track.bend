# The way of a lane, step by step
# ===============================
#
# A schedule is what the machine of a lane does at each step (Act). What a turn leaves is known from where it starts. What a turn with a mark leaves, and the host, is not: so the act says it. A way (Track) goes from machine to machine:
# the other variables may be any. So a way can be cut anywhere, and goes on from there.
#
# LEMMA same: the same acts from the same place come to the same machine, the same buffers and the same forks. LEMMA cut. LEMMA of.since: the turns that the state speaks of (N.Since) are a way, and once it has a fork it is at no
# start of a function.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nat.bend as Nt
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/exp.bend as X
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/turn_same.bend as Ts
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_walk_more.bend as Wm

# A turn from other variables
# ---------------------------
#
# As turn of ../../Machine/proofs/turn_same.bend, and the instruction, its operands and the result are the same too: the head of the turn sets them

def More() -> Ts.Mask():
  [False{}, False{}, True{}, False{}, True{}, True{}, True{}, True{}, True{}, True{}, False{}, False{}, False{}, False{}, True{}, True{}, True{}, True{}, True{}, True{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}]

def more.no() -> {Ts.Mask.meet(More(), Ts.Ends(Ts.Code.flow(Ts.No(), Ts.Seen()))) == More() : Ts.Mask()}:
  {==}

def more.test() -> {Ts.Mask.meet(More(), Ts.Ends(Ts.Code.flow(Ma.Tested(Ks.Turn.tail()), Ts.Seen.test()))) == More() : Ts.Mask()}:
  {==}

def kept(+n: Ts.Mask(), +r: R.End(), +s: Me.St, e: {Ts.Mask.meet(More(), n) == More() : Ts.Mask()}, h: Ts.Same(n, r, s)) -> Ts.Same(More(), r, s):
  %e : Ts.Same(_, r, s)
  Ts.less(Ts.Mask.meet(More(), n), n, r, s, h, vs => Ts.meet.r(vs, More(), n), vs => Ts.meet.r(vs, More(), n))

def after.if(b: Bool, +k: U32, +xs: Gt.Vars(), +us: Gt.Vars(), +v: Mm.Buffers, +ws: Gt.Vars(), +u: Mm.Buffers, +s: Me.St, +l: {U32.is_lt(k, 6) == b : Bool}, +a: R.Is(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), xs, v, k), +q: {Ts.Only(xs, Ts.Seen()) == Ts.Only(us, Ts.Seen()) : Gt.Vars()}, +fx: Gt.Full(xs), +fu: Gt.Full(us),
  +run: Gt.Runs(Ma.Ops.cases(Ma.Ops.all()), k, 0, xs, v, ws, u), +last: {R.Run(Ma.Tested(Ks.Turn.tail()), 0, 0, ws, u) == Some{s} : R.End()}) -> Ts.Same(More(), R.Then(R.Run(Ma.Ops.cases(Ma.Ops.all()), k, 0, us, v), Ma.Tested(Ks.Turn.tail()), 0, 0), s):
  match b:
    case True{}:
      Ts.then(Ts.Seen.test(), More(), Ma.Tested(Ks.Turn.tail()), 0, 0, R.Run(Ma.Ops.cases(Ma.Ops.all()), k, 0, us, v), ws, u, s, Ts.test(U32.to_nat(k), k, xs, us, v, Me.St{ws, u}, U321.back(k), Nt.to.fits(k), l, q, fx, fu, run), zs => q2 => fw => fz =>
        kept(Ts.Ends(Ts.Code.flow(Ma.Tested(Ks.Turn.tail()), Ts.Seen.test())), R.Run(Ma.Tested(Ks.Turn.tail()), 0, 0, zs, u), s, more.test(), Ts.same(Ma.Tested(Ks.Turn.tail()), 0, 0, Ts.Seen.test(), Ts.Ends(Ts.Code.flow(Ma.Tested(Ks.Turn.tail()), Ts.Seen.test())), ws, zs, u, s, Ts.flow.test(), q2, fw, fz, last)))
    case False{}:
      Ts.then(Ts.Seen(), More(), Ma.Tested(Ks.Turn.tail()), 0, 0, R.Run(Ma.Ops.cases(Ma.Ops.all()), k, 0, us, v), ws, u, s, Ts.same(Ma.Ops.cases(Ma.Ops.all()), k, 0, Ts.Seen(), Ts.Seen(), xs, us, v, Me.St{ws, u}, Ts.flow.ops(), q, fx, fu, run), zs => q2 => fw => fz =>
        (+a1 = Equal.trans(Maybe<&2, U32>, Me.Exp.eval(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), 0, ws, u), Me.Exp.eval(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), 0, xs, v), Some{k},
            Equal.cong(Maybe<&2, U32>, Maybe<&2, U32>, z => Maybe.bind(&2, U32, U32, z, x => Some{U32.and(x, 127)}), Me.At(U32, ws, Ma.Code(), 0), Me.At(U32, xs, Ma.Code(), 0), Ts.stays(Ma.Ops.cases(Ma.Ops.all()), k, 0, Ma.Code(), xs, v, Me.St{ws, u}, {==}, run)), a);
          %Equal.sym(R.End(), R.Run(Ma.Tested(Ks.Turn.tail()), 0, 0, zs, u), R.Run(Ts.No(), 0, 0, zs, u), Ts.tested.no(zs, u, k, Ts.value(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ts.Seen(), ws, zs, u, k, {==}, q2, a1), l)) : Ts.Same(More(), _, s);
          kept(Ts.Ends(Ts.Code.flow(Ts.No(), Ts.Seen())), R.Run(Ts.No(), 0, 0, zs, u), s, more.no(), Ts.same(Ts.No(), 0, 0, Ts.Seen(), Ts.Ends(Ts.Code.flow(Ts.No(), Ts.Seen())), ws, zs, u, s, Ts.flow.no(), q2, fw, fz,
            Equal.trans(R.End(), R.Run(Ts.No(), 0, 0, ws, u), R.Run(Ma.Tested(Ks.Turn.tail()), 0, 0, ws, u), Some{s}, Equal.sym(R.End(), R.Run(Ma.Tested(Ks.Turn.tail()), 0, 0, ws, u), R.Run(Ts.No(), 0, 0, ws, u), Ts.tested.no(ws, u, k, a1, l)), last)))))

def turn.all(+vs: Gt.Vars(), +us: Gt.Vars(), +v: Mm.Buffers, +s: Me.St, +q: {Ts.Only(vs, Ts.Kept()) == Ts.Only(us, Ts.Kept()) : Gt.Vars()}, +fv: Gt.Full(vs), +fu: Gt.Full(us), +run: {R.Run(Ma.Turn(), 0, 0, vs, v) == Some{s} : R.End()}) -> Ts.Same(More(), R.Run(Ma.Turn(), 0, 0, us, v), s):
  %Equal.sym(R.End(), R.Run(Ma.Turn(), 0, 0, us, v), R.Then(R.Run(Ks.Turn.head(), 0, 0, us, v), Ks.Turn.sw(), 0, 0), Ts.turn.split(us, v)) : Ts.Same(More(), _, s)
  C.ran(Ts.Same(More(), R.Then(R.Run(Ks.Turn.head(), 0, 0, us, v), Ks.Turn.sw(), 0, 0), s), R.Run(Ks.Turn.head(), 0, 0, vs, v), ws => ds => R.Run(Ks.Turn.sw(), 0, 0, ws, ds), s,
    Equal.trans(R.End(), R.Then(R.Run(Ks.Turn.head(), 0, 0, vs, v), Ks.Turn.sw(), 0, 0), R.Run(Ma.Turn(), 0, 0, vs, v), Some{s}, Equal.sym(R.End(), R.Run(Ma.Turn(), 0, 0, vs, v), R.Then(R.Run(Ks.Turn.head(), 0, 0, vs, v), Ks.Turn.sw(), 0, 0), Ts.turn.split(vs, v)), run),
    xs => y => h => r => Ts.then(Ts.Seen(), More(), Ks.Turn.sw(), 0, 0, R.Run(Ks.Turn.head(), 0, 0, us, v), xs, y, s, Ts.same(Ks.Turn.head(), 0, 0, Ts.Kept(), Ts.Seen(), vs, us, v, Me.St{xs, y}, Ts.flow.head(), q, fv, fu, h), zs => q2 => fx => fz =>
      X.given(U32, Me.St, Ts.Same(More(), R.Run(Ks.Turn.sw(), 0, 0, zs, y), s), Me.Exp.eval(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), 0, xs, y), k => R.Then(R.Run(Ma.Ops.cases(Ma.Ops.all()), k, 0, xs, y), Ma.Tested(Ks.Turn.tail()), 0, 0), s, r, k => a => r2 =>
        R.switch(o => Ts.Same(More(), o, s), Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.Ops.cases(Ma.Ops.all()), Ma.Tested(Ks.Turn.tail()), 0, 0, zs, y, k, Ts.value(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ts.Seen(), xs, zs, y, k, {==}, q2, a),
          C.ran(Ts.Same(More(), R.Then(R.Run(Ma.Ops.cases(Ma.Ops.all()), k, 0, zs, y), Ma.Tested(Ks.Turn.tail()), 0, 0), s), R.Run(Ma.Ops.cases(Ma.Ops.all()), k, 0, xs, y), ws => ds => R.Run(Ma.Tested(Ks.Turn.tail()), 0, 0, ws, ds), s, r2, ws => u => c => r3 =>
            after.if(U32.is_lt(k, 6), k, xs, zs, y, ws, u, s, {==}, a, q2, fx, fz, c, r3))))))

# One machine
# -----------

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def at.one(+x: U32, +y: U32, m: Mu(), +a: {m == Some{x} : Mu()}, +b: {m == Some{y} : Mu()}) -> {x == y : U32}:
  K.some.inj(U32, x, y, Equal.trans(Mu(), Some{x}, m, Some{y}, Equal.sym(Mu(), m, Some{x}, a), b))

def cpu.of(+a: U32, +b: U32, +c: U32, +e: U32, +f: U32, +a2: U32, +b2: U32, +c2: U32, +e2: U32, +f2: U32, p: {a == a2 : U32}, q: {b == b2 : U32}, r: {c == c2 : U32}, s: {e == e2 : U32}, t: {f == f2 : U32}) -> {S.Cpu{a, b, c, e, f} == S.Cpu{a2, b2, c2, e2, f2} : S.Cpu}:
  %p : {S.Cpu{a, b, c, e, f} == S.Cpu{_, b2, c2, e2, f2} : S.Cpu}
  %q : {S.Cpu{a, b, c, e, f} == S.Cpu{a, _, c2, e2, f2} : S.Cpu}
  %r : {S.Cpu{a, b, c, e, f} == S.Cpu{a, b, _, e2, f2} : S.Cpu}
  %s : {S.Cpu{a, b, c, e, f} == S.Cpu{a, b, c, _, f2} : S.Cpu}
  %t : {S.Cpu{a, b, c, e, f} == S.Cpu{a, b, c, e, _} : S.Cpu}
  {==}

# the variables say where the machine is, in one way
def cpu.one(+vs: Vs(), d: S.Cpu, d2: S.Cpu, a: S.Vars.cpu(vs, d), b: S.Vars.cpu(vs, d2)) -> {d == d2 : S.Cpu}:
  match d d2 a b:
    case S.Cpu{+p, +q, +r, +s, +t} S.Cpu{+p2, +q2, +r2, +s2, +t2} Tuple{+a1, Tuple{+a2, Tuple{+a3, Tuple{+a4, +a5}}}} Tuple{+b1, Tuple{+b2, Tuple{+b3, Tuple{+b4, +b5}}}}:
      cpu.of(p, q, r, s, t, p2, q2, r2, s2, t2, at.one(p, p2, Me.At(U32, vs, Ma.Pc(), 0), a1, b1), at.one(q, q2, Me.At(U32, vs, Ma.Fp(), 0), a2, b2), at.one(r, r2, Me.At(U32, vs, Ma.Alt(), 0), a3, b3), at.one(s, s2, Me.At(U32, vs, Ma.Sp(), 0), a4, b4), at.one(t, t2, Me.At(U32, vs, Ma.Acc(), 0), a5, b5))

def cpu.some(+vs: Vs(), +v: Mm.Buffers, a: Sigma<&2, &2, U32, x => R.Is(Ma.V(Ma.Pc()), vs, v, x)>, b: Sigma<&2, &2, U32, x => R.Is(Ma.V(Ma.Fp()), vs, v, x)>, c: Sigma<&2, &2, U32, x => R.Is(Ma.V(Ma.Alt()), vs, v, x)>, e: Sigma<&2, &2, U32, x => R.Is(Ma.V(Ma.Sp()), vs, v, x)>, f: Sigma<&2, &2, U32, x => R.Is(Ma.V(Ma.Acc()), vs, v, x)>) ->
  Hp.Ex(S.Cpu, d => S.Vars.cpu(vs, d)):
  match a b c e f:
    case Tuple{+a, ha} Tuple{+b, hb} Tuple{+c, hc} Tuple{+e, he} Tuple{+f, hf}:
      (S.Cpu{a, b, c, e, f}, (ha, (hb, (hc, (he, hf)))))

# and they say it when there are all of them
def cpu.there(+vs: Vs(), +v: Mm.Buffers, +full: Gt.Full(vs)) -> Hp.Ex(S.Cpu, d => S.Vars.cpu(vs, d)):
  cpu.some(vs, v, Ts.total(Ma.V(Ma.Pc()), vs, v, {==}, full), Ts.total(Ma.V(Ma.Fp()), vs, v, {==}, full), Ts.total(Ma.V(Ma.Alt()), vs, v, {==}, full), Ts.total(Ma.V(Ma.Sp()), vs, v, {==}, full), Ts.total(Ma.V(Ma.Acc()), vs, v, {==}, full))

# Steps
# -----

# d, u: where the machine is after a turn with a mark. w: the buffers after the answer of the host
type Act is Data:
  Act.turn{}
  Act.bulk{d: S.Cpu, u: Mm.Buffers}
  Act.host{w: Mm.Buffers}

def Acts() -> Data:
  List<&2, Act>

# variables with which the machine is at d
def From(+two: Nat, +vs: Vs(), +d: S.Cpu) -> Data:
  Gc.And(Gt.Full(vs), Gc.And(S.Vars.cpu(vs, d), Wm.Two.is(vs, Gr.U(two))))

# gs: the forks that this step pushed
def Step(a: Act, +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +u: Mm.Buffers, +gs: N.Halfs()) -> Data:
  match a:
    case Act.turn{}:
      Hp.Ex(Vs(), vs => Hp.Ex(Vs(), ws => Gc.And(From(two, vs, d), Gc.And(N.Turned(two, vs, v, ws, u), Gc.And(S.Vars.cpu(ws, d2), {gs == N.Turn.half(ws, u) : N.Halfs()})))))
    case Act.bulk{+d3, +w}:
      Gc.And(Gc.And({d2 == d3 : S.Cpu}, Gc.And({u == w : Mm.Buffers}, {gs == Nil{} : N.Halfs()})), Hp.Ex(Vs(), vs => Hp.Ex(Vs(), ws => Gc.And(From(two, vs, d), Gc.And(N.Bulk(two, vs, v, ws, u), S.Vars.cpu(ws, d2))))))
    case Act.host{+w}:
      Gc.And(Gc.And({d2 == d : S.Cpu}, Gc.And({u == w : Mm.Buffers}, {gs == Nil{} : N.Halfs()})), N.Break.puts(v, u, two))

# from the machine d and the buffers v to d2 and w. hs: the forks, from the first one on
def Track(as: Acts(), +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs()) -> Data:
  match as:
    case Nil{}:
      Gc.And({d2 == d : S.Cpu}, Gc.And({w == v : Mm.Buffers}, {hs == Nil{} : N.Halfs()}))
    case Con{+a, rest}:
      Hp.Ex(S.Cpu, d1 => Hp.Ex(Mm.Buffers, u => Hp.Ex(N.Halfs(), gs => Hp.Ex(N.Halfs(), ks => Gc.And(Step(a, two, d, v, d1, u, gs), Gc.And({hs == List.append(&2, N.Half, gs, ks) : N.Halfs()}, Track(rest, two, d1, u, d2, w, ks)))))))

# The same acts give the same
# ---------------------------

# both ends are one
def One(+d: S.Cpu, +u: Mm.Buffers, +hs: N.Halfs(), +d2: S.Cpu, +w: Mm.Buffers, +ks: N.Halfs()) -> Data:
  Gc.And({d == d2 : S.Cpu}, Gc.And({u == w : Mm.Buffers}, {hs == ks : N.Halfs()}))

def St.vars(s: Me.St) -> Vs():
  match s:
    case Me.St{vs, _}:
      vs

def St.bufs(s: Me.St) -> Mm.Buffers:
  match s:
    case Me.St{_, v}:
      v

def half.if(+b: Bool, +vs: Vs(), +us: Vs(), l: {Me.At(U32, vs, Ma.RL(), 0) == Me.At(U32, us, Ma.RL(), 0) : Mu()}, h: {Me.At(U32, vs, Ma.RH(), 0) == Me.At(U32, us, Ma.RH(), 0) : Mu()}) -> {N.Half.if(b, vs) == N.Half.if(b, us) : N.Halfs()}:
  match b:
    case True{}:
      %l : {N.Half.of(Me.At(U32, vs, Ma.RL(), 0), Me.At(U32, vs, Ma.RH(), 0)) == N.Half.of(_, Me.At(U32, us, Ma.RH(), 0)) : N.Halfs()}
      %h : {N.Half.of(Me.At(U32, vs, Ma.RL(), 0), Me.At(U32, vs, Ma.RH(), 0)) == N.Half.of(Me.At(U32, vs, Ma.RL(), 0), _) : N.Halfs()}
      {==}
    case False{}:
      {==}

# variables that agree on the mask say the same fork
def half.same(+vs: Vs(), +us: Vs(), +u: Mm.Buffers, +q: {Ts.Only(vs, More()) == Ts.Only(us, More()) : Vs()}) -> {N.Turn.half(vs, u) == N.Turn.half(us, u) : N.Halfs()}:
  %Ts.exp(N.Turn.forks(), More(), vs, us, u, {==}, q) : {N.Turn.half(vs, u) == N.Half.if(N.Turn.is_fork(_), us) : N.Halfs()}
  half.if(N.Turn.is_fork(Me.Exp.eval(N.Turn.forks(), 0, vs, u)), vs, us, Ts.exp(Ma.V(Ma.RL()), More(), vs, us, u, {==}, q), Ts.exp(Ma.V(Ma.RH()), More(), vs, us, u, {==}, q))

def at.move(+vs: Vs(), +us: Vs(), +i: U32, +x: U32, +u: Mm.Buffers, +q: {Ts.Only(vs, More()) == Ts.Only(us, More()) : Vs()}, +h: Ts.Yes(Ts.Mask.has(More(), i, 0)), a: S.Vars.has(vs, i, x)) -> S.Vars.has(us, i, x):
  Ts.value(Ma.V(i), More(), vs, us, u, x, h, q, a)

def cpu.move(+vs: Vs(), +us: Vs(), d: S.Cpu, +u: Mm.Buffers, +q: {Ts.Only(vs, More()) == Ts.Only(us, More()) : Vs()}, c: S.Vars.cpu(vs, d)) -> S.Vars.cpu(us, d):
  match d c:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc} Tuple{a, Tuple{b, Tuple{e, Tuple{f, g}}}}:
      (at.move(vs, us, Ma.Pc(), pc, u, q, {==}, a), (at.move(vs, us, Ma.Fp(), fp, u, q, {==}, b), (at.move(vs, us, Ma.Alt(), alt, u, q, {==}, e), (at.move(vs, us, Ma.Sp(), sp, u, q, {==}, f), at.move(vs, us, Ma.Acc(), acc, u, q, {==}, g)))))

def turn.of(+us: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +xs: Vs(), +w: Mm.Buffers, +d: S.Cpu, +d2: S.Cpu, +a: S.Vars.cpu(ws, d), +b: S.Vars.cpu(xs, d2), +run: {R.Run(Ma.Turn(), 0, 0, us, v) == Some{Me.St{xs, w}} : R.End()}, h: Ts.Same(More(), R.Run(Ma.Turn(), 0, 0, us, v), Me.St{ws, u})) -> One(d, u, N.Turn.half(ws, u), d2, w, N.Turn.half(xs, w)):
  match h:
    case Tuple{+ys, Tuple{+r, Tuple{+q, _}}}:
      +e = {K.some.inj(Me.St, Me.St{ys, u}, Me.St{xs, w}, Equal.trans(R.End(), Some{Me.St{ys, u}}, R.Run(Ma.Turn(), 0, 0, us, v), Some{Me.St{xs, w}}, Equal.sym(R.End(), R.Run(Ma.Turn(), 0, 0, us, v), Some{Me.St{ys, u}}, r), run)) : {Me.St{ys, u} == Me.St{xs, w} : Me.St}}
      +ey = {Equal.cong(Me.St, Vs(), s => St.vars(s), Me.St{ys, u}, Me.St{xs, w}, e) : {ys == xs : Vs()}}
      +eu = {Equal.cong(Me.St, Mm.Buffers, s => St.bufs(s), Me.St{ys, u}, Me.St{xs, w}, e) : {u == w : Mm.Buffers}}
      +q2 = {(%ey : {Ts.Only(ws, More()) == Ts.Only(_, More()) : Vs()}; q) : {Ts.Only(ws, More()) == Ts.Only(xs, More()) : Vs()}}
      (cpu.one(xs, d, d2, cpu.move(ws, xs, d, u, q2, a), b), (eu, (%eu : {N.Turn.half(ws, u) == N.Turn.half(xs, _) : N.Halfs()}; half.same(ws, xs, u, q2))))

def one.halfs(+d: S.Cpu, +u: Mm.Buffers, +hs: N.Halfs(), +d2: S.Cpu, +w: Mm.Buffers, +ks: N.Halfs(), +gs: N.Halfs(), +js: N.Halfs(), +a: {gs == hs : N.Halfs()}, +b: {js == ks : N.Halfs()}, h: One(d, u, hs, d2, w, ks)) -> One(d, u, gs, d2, w, js):
  match h:
    case Tuple{x, Tuple{y, z}}:
      (x, (y, Equal.trans(N.Halfs(), gs, hs, js, a, Equal.trans(N.Halfs(), hs, ks, js, z, Equal.sym(N.Halfs(), js, ks, b)))))

# LEMMA: a turn leaves one thing
def turn.one(+two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +gs: N.Halfs(), +d2: S.Cpu, +w: Mm.Buffers, +js: N.Halfs(), h: Step(Act.turn{}, two, d, v, d1, u, gs), k: Step(Act.turn{}, two, d, v, d2, w, js)) -> One(d1, u, gs, d2, w, js):
  match h k:
    case Tuple{+vs, Tuple{+ws, Tuple{Tuple{+f1, Tuple{+c1, +t1}}, Tuple{Tuple{_, +r1}, Tuple{+e1, +g1}}}}} Tuple{+us, Tuple{+xs, Tuple{Tuple{+f2, Tuple{+c2, +t2}}, Tuple{Tuple{_, +r2}, Tuple{+e2, +g2}}}}}:
      one.halfs(d1, u, N.Turn.half(ws, u), d2, w, N.Turn.half(xs, w), gs, js, g1, g2, turn.of(us, v, ws, u, xs, w, d1, d2, e1, e2, r2, turn.all(vs, us, v, Me.St{ws, u}, Wm.agree(vs, us, d, Gr.U(two), f1, f2, c1, c2, t1, t2), f1, f2, r1)))

def one.known(+d: S.Cpu, +u: Mm.Buffers, +hs: N.Halfs(), +d2: S.Cpu, +w: Mm.Buffers, +ks: N.Halfs(), +e: S.Cpu, +y: Mm.Buffers, a: Gc.And({d == e : S.Cpu}, Gc.And({u == y : Mm.Buffers}, {hs == Nil{} : N.Halfs()})), b: Gc.And({d2 == e : S.Cpu}, Gc.And({w == y : Mm.Buffers}, {ks == Nil{} : N.Halfs()}))) -> One(d, u, hs, d2, w, ks):
  match a b:
    case Tuple{a1, Tuple{a2, a3}} Tuple{b1, Tuple{b2, b3}}:
      (Equal.trans(S.Cpu, d, e, d2, a1, Equal.sym(S.Cpu, d2, e, b1)), (Equal.trans(Mm.Buffers, u, y, w, a2, Equal.sym(Mm.Buffers, w, y, b2)), Equal.trans(N.Halfs(), hs, Nil{}, ks, a3, Equal.sym(N.Halfs(), ks, Nil{}, b3))))

def step.one(a: Act, +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +gs: N.Halfs(), +d2: S.Cpu, +w: Mm.Buffers, +js: N.Halfs(), h: Step(a, two, d, v, d1, u, gs), k: Step(a, two, d, v, d2, w, js)) -> One(d1, u, gs, d2, w, js):
  match a h k:
    case Act.turn{} h k:
      turn.one(two, d, v, d1, u, gs, d2, w, js, h, k)
    case Act.bulk{+e, +y} Tuple{h, _} Tuple{k, _}:
      one.known(d1, u, gs, d2, w, js, e, y, h, k)
    case Act.host{+y} Tuple{h, _} Tuple{k, _}:
      one.known(d1, u, gs, d2, w, js, d, y, h, k)

def Cat(+gs: N.Halfs(), +ks: N.Halfs()) -> N.Halfs():
  List.append(&2, N.Half, gs, ks)

def one.app(+d: S.Cpu, +u: Mm.Buffers, +hs: N.Halfs(), +d2: S.Cpu, +w: Mm.Buffers, +ks: N.Halfs(), +g1: N.Halfs(), +l1: N.Halfs(), +g2: N.Halfs(), +l2: N.Halfs(), +q1: {hs == Cat(g1, l1) : N.Halfs()}, +q2: {ks == Cat(g2, l2) : N.Halfs()}, +r: {g1 == g2 : N.Halfs()}, h: One(d, u, l1, d2, w, l2)) -> One(d, u, hs, d2, w, ks):
  match h:
    case Tuple{x, Tuple{y, +z}}:
      (x, (y, Equal.trans(N.Halfs(), hs, Cat(g1, l1), ks, q1, Equal.trans(N.Halfs(), Cat(g1, l1), Cat(g2, l2), ks, (%r : {Cat(g1, l1) == Cat(_, l2) : N.Halfs()}; (%z : {Cat(g1, l1) == Cat(g1, _) : N.Halfs()}; {==})), Equal.sym(N.Halfs(), ks, Cat(g2, l2), q2)))))

def same.con(+rest: Acts(), +two: Nat, +d1: S.Cpu, +u: Mm.Buffers, +hs: N.Halfs(), +d2: S.Cpu, +w: Mm.Buffers, +ks: N.Halfs(), +e1: S.Cpu, +y1: Mm.Buffers, +g1: N.Halfs(), +l1: N.Halfs(), +e2: S.Cpu, +y2: Mm.Buffers, +g2: N.Halfs(), +l2: N.Halfs(), +q1: {hs == Cat(g1, l1) : N.Halfs()}, +q2: {ks == Cat(g2, l2) : N.Halfs()},
  r2: Track(rest, two, e2, y2, d2, w, l2), s: One(e1, y1, g1, e2, y2, g2), f: Track(rest, two, e1, y1, d2, w, l2) -> One(d1, u, l1, d2, w, l2)) -> One(d1, u, hs, d2, w, ks):
  match s:
    case Tuple{+p, Tuple{+q, +r}}:
      one.app(d1, u, hs, d2, w, ks, g1, l1, g2, l2, q1, q2, r, f((%Equal.sym(S.Cpu, e1, e2, p) : Track(rest, two, _, y1, d2, w, l2); (%Equal.sym(Mm.Buffers, y1, y2, q) : Track(rest, two, e2, _, d2, w, l2); r2))))

# LEMMA
def same(as: Acts(), +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +hs: N.Halfs(), +d2: S.Cpu, +w: Mm.Buffers, +ks: N.Halfs(), h: Track(as, two, d, v, d1, u, hs), k: Track(as, two, d, v, d2, w, ks)) -> One(d1, u, hs, d2, w, ks):
  match as h k:
    case Nil{} h k:
      one.known(d1, u, hs, d2, w, ks, d, v, h, k)
    case Con{+a, +rest} Tuple{+e1, Tuple{+y1, Tuple{+g1, Tuple{+l1, Tuple{s1, Tuple{+q1, r1}}}}}} Tuple{+e2, Tuple{+y2, Tuple{+g2, Tuple{+l2, Tuple{s2, Tuple{+q2, r2}}}}}}:
      same.con(rest, two, d1, u, hs, d2, w, ks, e1, y1, g1, l1, e2, y2, g2, l2, q1, q2, r2, step.one(a, two, d, v, e1, y1, g1, e2, y2, g2, s1, s2), r3 => same(rest, two, e1, y1, d1, u, l1, d2, w, l2, r1, r3))

# A jump that is sure
# -------------------
#
# N.Sure: these are the jumps where Before of ../../Machine/group.bend leaves Goes

# the turn from the machine d is a jump that is sure (b), or not
def Jumps(+b: Bool, +two: Nat, +d: S.Cpu, +v: Mm.Buffers) -> Data:
  Hp.Ex(Vs(), vs => Hp.Ex(Vs(), ws => Hp.Ex(Mm.Buffers, u => Hp.Ex(U32, x => Gc.And(From(two, vs, d), Gc.And(N.Turned(two, vs, v, ws, u), Gc.And(R.Is(N.Sure(), ws, u, x), {U32.is_ne(x, 0) == b : Bool})))))))

def jumps.of(-X: Type, +us: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +xs: Vs(), +w: Mm.Buffers, +x: U32, +y: U32, +a: R.Is(N.Sure(), ws, u, x), +b: R.Is(N.Sure(), xs, w, y), +p: {U32.is_ne(x, 0) == True{} : Bool}, +q: {U32.is_ne(y, 0) == False{} : Bool}, +run: {R.Run(Ma.Turn(), 0, 0, us, v) == Some{Me.St{xs, w}} : R.End()}, h: Ts.Same(More(), R.Run(Ma.Turn(), 0, 0, us, v), Me.St{ws, u})) -> X:
  match h:
    case Tuple{+ys, Tuple{+r, Tuple{+q1, _}}}:
      +e = {K.some.inj(Me.St, Me.St{ys, u}, Me.St{xs, w}, Equal.trans(R.End(), Some{Me.St{ys, u}}, R.Run(Ma.Turn(), 0, 0, us, v), Some{Me.St{xs, w}}, Equal.sym(R.End(), R.Run(Ma.Turn(), 0, 0, us, v), Some{Me.St{ys, u}}, r), run)) : {Me.St{ys, u} == Me.St{xs, w} : Me.St}}
      +ey = {Equal.cong(Me.St, Vs(), s => St.vars(s), Me.St{ys, u}, Me.St{xs, w}, e) : {ys == xs : Vs()}}
      +eu = {Equal.cong(Me.St, Mm.Buffers, s => St.bufs(s), Me.St{ys, u}, Me.St{xs, w}, e) : {u == w : Mm.Buffers}}
      +a2 = {(%eu : R.Is(N.Sure(), xs, _, x); (%ey : R.Is(N.Sure(), _, u, x); Ts.value(N.Sure(), More(), ws, ys, u, x, {==}, q1, a))) : R.Is(N.Sure(), xs, w, x)}
      K.ft(X, Equal.trans(Bool, True{}, U32.is_ne(x, 0), False{}, Equal.sym(Bool, U32.is_ne(x, 0), True{}, p), (%Equal.sym(U32, x, y, at.one(x, y, Me.Exp.eval(N.Sure(), 0, xs, w), a2, b)) : {U32.is_ne(_, 0) == False{} : Bool}; q)))

# LEMMA: not both
def jumps.not(-X: Type, +two: Nat, +d: S.Cpu, +v: Mm.Buffers, h: Jumps(True{}, two, d, v), k: Jumps(False{}, two, d, v)) -> X:
  match h k:
    case Tuple{+vs, Tuple{+ws, Tuple{+u, Tuple{+x, Tuple{Tuple{+f1, Tuple{+c1, +t1}}, Tuple{Tuple{_, +r1}, Tuple{+a, +p}}}}}}} Tuple{+us, Tuple{+xs, Tuple{+w, Tuple{+y, Tuple{Tuple{+f2, Tuple{+c2, +t2}}, Tuple{Tuple{_, +r2}, Tuple{+b, +q}}}}}}}:
      jumps.of(X, us, v, ws, u, xs, w, x, y, a, b, p, q, r2, turn.all(vs, us, v, Me.St{ws, u}, Wm.agree(vs, us, d, Gr.U(two), f1, f2, c1, c2, t1, t2), f1, f2, r1))

# and it goes back from a collection (b), or not
def Backs(+b: Bool, +two: Nat, +d: S.Cpu, +v: Mm.Buffers) -> Data:
  Hp.Ex(Vs(), vs => Hp.Ex(Vs(), ws => Hp.Ex(Mm.Buffers, u => Hp.Ex(U32, x => Gc.And(From(two, vs, d), Gc.And(N.Turned(two, vs, v, ws, u), Gc.And(R.Is(N.Back(), ws, u, x), {U32.is_ne(x, 0) == b : Bool})))))))

def backs.of(-X: Type, +us: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +xs: Vs(), +w: Mm.Buffers, +x: U32, +y: U32, +a: R.Is(N.Back(), ws, u, x), +b: R.Is(N.Back(), xs, w, y), +p: {U32.is_ne(x, 0) == True{} : Bool}, +q: {U32.is_ne(y, 0) == False{} : Bool}, +run: {R.Run(Ma.Turn(), 0, 0, us, v) == Some{Me.St{xs, w}} : R.End()}, h: Ts.Same(More(), R.Run(Ma.Turn(), 0, 0, us, v), Me.St{ws, u})) -> X:
  match h:
    case Tuple{+ys, Tuple{+r, Tuple{+q1, _}}}:
      +e = {K.some.inj(Me.St, Me.St{ys, u}, Me.St{xs, w}, Equal.trans(R.End(), Some{Me.St{ys, u}}, R.Run(Ma.Turn(), 0, 0, us, v), Some{Me.St{xs, w}}, Equal.sym(R.End(), R.Run(Ma.Turn(), 0, 0, us, v), Some{Me.St{ys, u}}, r), run)) : {Me.St{ys, u} == Me.St{xs, w} : Me.St}}
      +ey = {Equal.cong(Me.St, Vs(), s => St.vars(s), Me.St{ys, u}, Me.St{xs, w}, e) : {ys == xs : Vs()}}
      +eu = {Equal.cong(Me.St, Mm.Buffers, s => St.bufs(s), Me.St{ys, u}, Me.St{xs, w}, e) : {u == w : Mm.Buffers}}
      +a2 = {(%eu : R.Is(N.Back(), xs, _, x); (%ey : R.Is(N.Back(), _, u, x); Ts.value(N.Back(), More(), ws, ys, u, x, {==}, q1, a))) : R.Is(N.Back(), xs, w, x)}
      K.ft(X, Equal.trans(Bool, True{}, U32.is_ne(x, 0), False{}, Equal.sym(Bool, U32.is_ne(x, 0), True{}, p), (%Equal.sym(U32, x, y, at.one(x, y, Me.Exp.eval(N.Back(), 0, xs, w), a2, b)) : {U32.is_ne(_, 0) == False{} : Bool}; q)))

def backs.not(-X: Type, +two: Nat, +d: S.Cpu, +v: Mm.Buffers, h: Backs(True{}, two, d, v), k: Backs(False{}, two, d, v)) -> X:
  match h k:
    case Tuple{+vs, Tuple{+ws, Tuple{+u, Tuple{+x, Tuple{Tuple{+f1, Tuple{+c1, +t1}}, Tuple{Tuple{_, +r1}, Tuple{+a, +p}}}}}}} Tuple{+us, Tuple{+xs, Tuple{+w, Tuple{+y, Tuple{Tuple{+f2, Tuple{+c2, +t2}}, Tuple{Tuple{_, +r2}, Tuple{+b, +q}}}}}}}:
      backs.of(X, us, v, ws, u, xs, w, x, y, a, b, p, q, r2, turn.all(vs, us, v, Me.St{ws, u}, Wm.agree(vs, us, d, Gr.U(two), f1, f2, c1, c2, t1, t2), f1, f2, r1))

# the turn from the machine d is none at which a helper, the lane l, gives up
def Poor(l: Nat, +two: Nat, +d: S.Cpu, +v: Mm.Buffers) -> Data:
  match l:
    case 0n:
      Unit
    case 1n+_:
      Hp.Ex(Vs(), vs => Hp.Ex(Vs(), ws => Hp.Ex(Mm.Buffers, u => Gc.And(From(two, vs, d), Gc.And(N.Turned(two, vs, v, ws, u), R.Is(N.Gives.out(), ws, u, 0))))))

def poor.of(l: Nat, +two: Nat, +vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +d: S.Cpu, +f: From(two, vs, d), +r: N.Turned(two, vs, v, ws, u), h: N.Poor(l, ws, u)) -> Poor(l, two, d, v):
  match l h:
    case 0n _:
      Unit{}
    case 1n+_ h:
      (vs, (ws, (u, (f, (r, h)))))

def poor.free(+l: Nat, +g: N.Prog, +ws: Vs(), +u: Mm.Buffers, h: Gc.Alt(N.Inside(l, g, ws, u), N.Passes(l, ws, u))) -> N.Poor(l, ws, u):
  match h:
    case Inl{Tuple{p, _}}:
      p
    case Inr{Tuple{p, _}}:
      p

# The turns that the state speaks of
# ----------------------------------

# after a turn, the machine is at no start of a function
def Out(a: Act, +g: N.Prog, +d: S.Cpu, +u: Mm.Buffers) -> Data:
  match a:
    case Act.turn{}:
      N.Rests(g, d, u)
    case _:
      Unit

# as N.Within
def In(as: Acts(), +g: N.Prog, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs()) -> Data:
  match as:
    case Nil{}:
      Gc.And({d2 == d : S.Cpu}, Gc.And({w == v : Mm.Buffers}, {hs == Nil{} : N.Halfs()}))
    case Con{+a, rest}:
      Hp.Ex(S.Cpu, d1 => Hp.Ex(Mm.Buffers, u => Hp.Ex(N.Halfs(), gs => Hp.Ex(N.Halfs(), ks => Gc.And(Gc.And(Step(a, N.Prog.two(g), d, v, d1, u, gs), Out(a, g, d1, u)), Gc.And({hs == Cat(gs, ks) : N.Halfs()}, In(rest, g, d1, u, d2, w, ks)))))))

# after a turn with no fork before it, the machine is at no start of a function, or the turn was no jump that is sure
def Calm(a: Act, +g: N.Prog, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers) -> Data:
  match a:
    case Act.turn{}:
      Gc.Alt(N.Rests(g, d1, u), Gc.And(N.Within.call(d1, u), Gc.And(Jumps(False{}, N.Prog.two(g), d, v), Backs(False{}, N.Prog.two(g), d, v))))
    case _:
      Unit

# as N.Since: before the first fork the lane may come to any function, but by no jump that is sure
def On(as: Acts(), +g: N.Prog, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs()) -> Data:
  match as:
    case Nil{}:
      In(Nil{}, g, d, v, d2, w, hs)
    case Con{+a, +rest}:
      Gc.Alt(In(Con{a, rest}, g, d, v, d2, w, hs), Hp.Ex(S.Cpu, d1 => Hp.Ex(Mm.Buffers, u => Gc.And(Gc.And(Step(a, N.Prog.two(g), d, v, d1, u, Nil{}), Calm(a, g, d, v, d1, u)), On(rest, g, d1, u, d2, w, hs)))))

def in.on(as: Acts(), +g: N.Prog, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), h: In(as, g, d, v, d2, w, hs)) -> On(as, g, d, v, d2, w, hs):
  match as h:
    case Nil{} h:
      h
    case Con{_, _} h:
      Inl{h}

def in.track(as: Acts(), +g: N.Prog, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), h: In(as, g, d, v, d2, w, hs)) -> Track(as, N.Prog.two(g), d, v, d2, w, hs):
  match as h:
    case Nil{} h:
      h
    case Con{+a, +rest} Tuple{+d1, Tuple{+u, Tuple{+gs, Tuple{+ks, Tuple{Tuple{s, _}, Tuple{e, r}}}}}}:
      (d1, (u, (gs, (ks, (s, (e, in.track(rest, g, d1, u, d2, w, ks, r)))))))

# LEMMA
def on.track(as: Acts(), +g: N.Prog, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), h: On(as, g, d, v, d2, w, hs)) -> Track(as, N.Prog.two(g), d, v, d2, w, hs):
  match as h:
    case Nil{} h:
      h
    case Con{+a, +rest} Inl{h}:
      in.track(Con{a, rest}, g, d, v, d2, w, hs, h)
    case Con{+a, +rest} Inr{Tuple{+d1, Tuple{+u, Tuple{Tuple{s, _}, r}}}}:
      (d1, (u, (Nil{}, (hs, (s, ({==}, on.track(rest, g, d1, u, d2, w, hs, r)))))))

# From the variables of the walk
# ------------------------------

def zero(+g: N.Prog, +vs: Vs(), +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), c: S.Vars.cpu(vs, d), a: {hs == Nil{} : N.Halfs()}, b: {w == v : Mm.Buffers}, e: S.Vars.cpu(vs, d2)) -> In(Nil{}, g, d, v, d2, w, hs):
  (cpu.one(vs, d2, d, e, c), (b, a))

def in.con(+a: Act, +g: N.Prog, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +gs: N.Halfs(), +ks: N.Halfs(), +d2: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), s: Step(a, N.Prog.two(g), d, v, d1, u, gs), o: Out(a, g, d1, u), e: {hs == Cat(gs, ks) : N.Halfs()}, r: Hp.Ex(Acts(), as => In(as, g, d1, u, d2, w, ks))) ->
  Hp.Ex(Acts(), as => In(as, g, d, v, d2, w, hs)):
  match r:
    case Tuple{+as, h}:
      (Con{a, as}, (d1, (u, (gs, (ks, ((s, o), (e, h)))))))

def on.con(+a: Act, +g: N.Prog, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), s: Step(a, N.Prog.two(g), d, v, d1, u, Nil{}), k: Calm(a, g, d, v, d1, u), r: Hp.Ex(Acts(), as => On(as, g, d1, u, d2, w, hs))) -> Hp.Ex(Acts(), as => On(as, g, d, v, d2, w, hs)):
  match r:
    case Tuple{+as, h}:
      (Con{a, as}, Inr{(d1, (u, ((s, k), h)))})

def on.of.in(+g: N.Prog, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), r: Hp.Ex(Acts(), as => In(as, g, d, v, d2, w, hs))) -> Hp.Ex(Acts(), as => On(as, g, d, v, d2, w, hs)):
  match r:
    case Tuple{+as, h}:
      (as, in.on(as, g, d, v, d2, w, hs, h))

# what stays of the variables
def from.turn(+two: Nat, +vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +d: S.Cpu, +d1: S.Cpu, +c: S.Vars.cpu(ws, d1), f: From(two, vs, d), +r: Wm.Turns.to(vs, v, ws, u)) -> From(two, ws, d1):
  match f:
    case Tuple{+a, Tuple{_, +t}}:
      (Gt.turn.full(vs, v, ws, u, a, r), (c, Wm.two.turn(vs, v, ws, u, Gr.U(two), t, r)))

def from.bulk(+two: Nat, +vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +d: S.Cpu, +d1: S.Cpu, +c: S.Vars.cpu(ws, d1), f: From(two, vs, d), +b: N.Bulk(two, vs, v, ws, u)) -> From(two, ws, d1):
  match f:
    case Tuple{+a, Tuple{_, +t}}:
      +fw = Wm.full.bulk(two, vs, v, ws, u, a, b)
      (fw, (c, Wm.two.marked(two, vs, v, ws, u, Gr.U(two), t, fw, b)))

def bulk.full(+two: Nat, +vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +d: S.Cpu, f: From(two, vs, d), +b: N.Bulk(two, vs, v, ws, u)) -> Gt.Full(ws):
  match f:
    case Tuple{+a, _}:
      Wm.full.bulk(two, vs, v, ws, u, a, b)

def turn.full(+two: Nat, +vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +d: S.Cpu, f: From(two, vs, d), +r: Wm.Turns.to(vs, v, ws, u)) -> Gt.Full(ws):
  match f:
    case Tuple{+a, _}:
      Gt.turn.full(vs, v, ws, u, a, r)

def from.cpu(+two: Nat, +vs: Vs(), +d: S.Cpu, f: From(two, vs, d)) -> S.Vars.cpu(vs, d):
  match f:
    case Tuple{_, Tuple{c, _}}:
      c

# with the machine that the new variables say
def there.of(-G: Data, +ws: Vs(), h: Hp.Ex(S.Cpu, d => S.Vars.cpu(ws, d)), f: @+d: S.Cpu -> @+c: S.Vars.cpu(ws, d) -> G) -> G:
  match h:
    case Tuple{+d, +c}:
      f(d)(c)

def there(-G: Data, +ws: Vs(), +v: Mm.Buffers, +full: Gt.Full(ws), f: @+d: S.Cpu -> @+c: S.Vars.cpu(ws, d) -> G) -> G:
  there.of(G, ws, cpu.there(ws, v, full), f)

def within(j: Nat, +a: Bool, +la: Bool, +l: Nat, +g: N.Prog, +vs: Vs(), +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), +f: From(N.Prog.two(g), vs, d), h: N.Within.go(j, a, la, l, g, vs, v, d2, w, hs)) -> Hp.Ex(Acts(), as => In(as, g, d, v, d2, w, hs)):
  match j h:
    case 0n Tuple{e, Tuple{e2, Tuple{c, _}}}:
      (Nil{}, zero(g, vs, d, v, d2, w, hs, from.cpu(N.Prog.two(g), vs, d, f), e, e2, c))
    case 1n+(+k) Inl{Tuple{+ws, Tuple{+u, Tuple{+gs, Tuple{Tuple{Tuple{+y, +r}, Tuple{_, Tuple{+d1, Tuple{+c, o}}}}, Tuple{+e, rest}}}}}}:
      in.con(Act.turn{}, g, d, v, d1, u, N.Turn.half(ws, u), gs, d2, w, hs, (vs, (ws, (f, ((y, r), (c, {==}))))), o, e, within(k, False{}, la, l, g, ws, d1, u, d2, w, gs, from.turn(N.Prog.two(g), vs, v, ws, u, d, d1, c, f, r), rest))
    case 1n+(+k) Inr{Inl{Tuple{+ws, Tuple{+u, Tuple{Tuple{+b, _}, rest}}}}}:
      there(Hp.Ex(Acts(), as => In(as, g, d, v, d2, w, hs)), ws, u, bulk.full(N.Prog.two(g), vs, v, ws, u, d, f, b), +d1 => +c =>
        in.con(Act.bulk{d1, u}, g, d, v, d1, u, Nil{}, hs, d2, w, hs, (({==}, ({==}, {==})), (vs, (ws, (f, (b, c))))), Unit{}, {==}, within(k, False{}, la, l, g, ws, d1, u, d2, w, hs, from.bulk(N.Prog.two(g), vs, v, ws, u, d, d1, c, f, b), rest)))
    case 1n+(+k) Inr{Inr{Tuple{+u, Tuple{+a2, Tuple{Tuple{b, _}, rest}}}}}:
      in.con(Act.host{u}, g, d, v, d, u, Nil{}, hs, d2, w, hs, (({==}, ({==}, {==})), b), Unit{}, {==}, within(k, a2, la, l, g, vs, d, u, d2, w, hs, f, rest))

def calm.of(+l: Nat, +g: N.Prog, +vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +d: S.Cpu, +d1: S.Cpu, +c: S.Vars.cpu(ws, d1), +f: From(N.Prog.two(g), vs, d), +r: N.Turned(N.Prog.two(g), vs, v, ws, u), h: Gc.Alt(N.Inside(l, g, ws, u), N.Passes(l, ws, u))) -> Calm(Act.turn{}, g, d, v, d1, u):
  match h:
    case Inl{Tuple{_, Tuple{+e, Tuple{+x, o}}}}:
      Inl{(%cpu.one(ws, e, d1, x, c) : N.Rests(g, _, u); o)}
    case Inr{Tuple{_, Tuple{Tuple{+e, Tuple{+b, o}}, Tuple{+x, +y}}}}:
      Inr{((%cpu.one(ws, e, d1, b, c) : N.Within.call(_, u); o), ((vs, (ws, (u, (0, (f, (r, (x, {==}))))))), (vs, (ws, (u, (0, (f, (r, (y, {==})))))))))}

# LEMMA
def since.go(j: Nat, +a: Bool, +la: Bool, +l: Nat, +g: N.Prog, +vs: Vs(), +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), +f: From(N.Prog.two(g), vs, d), h: N.Since.go(j, a, la, l, g, vs, v, d2, w, hs)) -> Hp.Ex(Acts(), as => On(as, g, d, v, d2, w, hs)):
  match j h:
    case 0n h:
      on.of.in(g, d, v, d2, w, hs, within(0n, a, la, l, g, vs, d, v, d2, w, hs, f, h))
    case 1n+(+k) Inl{h}:
      on.of.in(g, d, v, d2, w, hs, within(1n+k, a, la, l, g, vs, d, v, d2, w, hs, f, h))
    case 1n+(+k) Inr{Inl{Tuple{+ws, Tuple{+u, Tuple{Tuple{Tuple{+y, +r}, Tuple{+e, q}}, rest}}}}}:
      there(Hp.Ex(Acts(), as => On(as, g, d, v, d2, w, hs)), ws, u, turn.full(N.Prog.two(g), vs, v, ws, u, d, f, r), +d1 => +c =>
        on.con(Act.turn{}, g, d, v, d1, u, d2, w, hs, (vs, (ws, (f, ((y, r), (c, Equal.sym(N.Halfs(), N.Turn.half(ws, u), Nil{}, e)))))), calm.of(l, g, vs, v, ws, u, d, d1, c, f, (y, r), q), since.go(k, False{}, la, l, g, ws, d1, u, d2, w, hs, from.turn(N.Prog.two(g), vs, v, ws, u, d, d1, c, f, r), rest)))
    case 1n+(+k) Inr{Inr{Inl{Tuple{+ws, Tuple{+u, Tuple{Tuple{+b, _}, rest}}}}}}:
      there(Hp.Ex(Acts(), as => On(as, g, d, v, d2, w, hs)), ws, u, bulk.full(N.Prog.two(g), vs, v, ws, u, d, f, b), +d1 => +c =>
        on.con(Act.bulk{d1, u}, g, d, v, d1, u, d2, w, hs, (({==}, ({==}, {==})), (vs, (ws, (f, (b, c))))), Unit{}, since.go(k, False{}, la, l, g, ws, d1, u, d2, w, hs, from.bulk(N.Prog.two(g), vs, v, ws, u, d, d1, c, f, b), rest)))
    case 1n+(+k) Inr{Inr{Inr{Tuple{+u, Tuple{+a2, Tuple{Tuple{b, _}, rest}}}}}}:
      on.con(Act.host{u}, g, d, v, d, u, d2, w, hs, (({==}, ({==}, {==})), b), Unit{}, since.go(k, a2, la, l, g, vs, d, u, d2, w, hs, f, rest))

def from.start(+two: Nat, d: S.Cpu) -> From(two, S.Cpu.vars(d, Gr.U(two)), d):
  match d:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc}:
      ({==}, (({==}, ({==}, ({==}, ({==}, {==})))), {==}))

# LEMMA
def of.since(+j: Nat, +l: Nat, +g: N.Prog, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +la: Bool, +hs: N.Halfs(), h: N.Since(j, l, g, d, v, d2, w, la, hs)) -> Hp.Ex(Acts(), as => On(as, g, d, v, d2, w, hs)):
  since.go(j, False{}, la, l, g, S.Cpu.vars(d, Gr.U(N.Prog.two(g))), d, v, d2, w, hs, from.start(N.Prog.two(g), d), h)

# A cut
# -----

# the last act is a turn
def Ends.turn(as: Acts()) -> Bool:
  match as:
    case Nil{}:
      False{}
    case Con{Act.turn{}, Nil{}}:
      True{}
    case Con{Act.turn{}, Con{b, rest}}:
      Ends.turn(Con{b, rest})
    case Con{Act.bulk{_, _}, rest}:
      Ends.turn(rest)
    case Con{Act.host{_}, rest}:
      Ends.turn(rest)

def Join(+bs: Acts(), +r: Acts()) -> Acts():
  List.append(&2, Act, bs, r)

# the way goes through d1 and u. ps: the forks up to there, qs: those after it
def Cut.in(+bs: Acts(), +r: Acts(), +g: N.Prog, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs()) -> Data:
  Hp.Ex(S.Cpu, d1 => Hp.Ex(Mm.Buffers, u => Hp.Ex(N.Halfs(), ps => Hp.Ex(N.Halfs(), qs => Gc.And(Track(bs, N.Prog.two(g), d, v, d1, u, ps), Gc.And(In(r, g, d1, u, d2, w, qs), Gc.And({hs == Cat(ps, qs) : N.Halfs()}, {N.Enters(g, d1) == False{} : Bool})))))))

def Cut.on(+bs: Acts(), +r: Acts(), +g: N.Prog, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs()) -> Data:
  Hp.Ex(S.Cpu, d1 => Hp.Ex(Mm.Buffers, u => Hp.Ex(N.Halfs(), ps => Hp.Ex(N.Halfs(), qs => Gc.And(Track(bs, N.Prog.two(g), d, v, d1, u, ps), Gc.And(On(r, g, d1, u, d2, w, qs), Gc.And({hs == Cat(ps, qs) : N.Halfs()}, Gc.Alt({ps == Nil{} : N.Halfs()}, {N.Enters(g, d1) == False{} : Bool}))))))))

def halfs.more(+hs: N.Halfs(), +gs: N.Halfs(), +ks: N.Halfs(), +ps: N.Halfs(), +qs: N.Halfs(), +e: {hs == Cat(gs, ks) : N.Halfs()}, +q: {ks == Cat(ps, qs) : N.Halfs()}) -> {hs == Cat(Cat(gs, ps), qs) : N.Halfs()}:
  Equal.trans(N.Halfs(), hs, Cat(gs, ks), Cat(Cat(gs, ps), qs), e, (%Equal.sym(N.Halfs(), ks, Cat(ps, qs), q) : {Cat(gs, _) == Cat(Cat(gs, ps), qs) : N.Halfs()}; Equal.sym(N.Halfs(), Cat(Cat(gs, ps), qs), Cat(gs, Cat(ps, qs)), Wm.app.app(gs, ps, qs))))

def cut.in.more(+a: Act, +bs: Acts(), +r: Acts(), +g: N.Prog, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +gs: N.Halfs(), +ks: N.Halfs(), +d2: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), s: Step(a, N.Prog.two(g), d, v, d1, u, gs), +e: {hs == Cat(gs, ks) : N.Halfs()}, h: Cut.in(bs, r, g, d1, u, d2, w, ks)) -> Cut.in(Con{a, bs}, r, g, d, v, d2, w, hs):
  match h:
    case Tuple{+c, Tuple{+y, Tuple{+ps, Tuple{+qs, Tuple{t, Tuple{i, Tuple{+q, o}}}}}}}:
      (c, (y, (Cat(gs, ps), (qs, ((d1, (u, (gs, (ps, (s, ({==}, t)))))), (i, (halfs.more(hs, gs, ks, ps, qs, e, q), o)))))))

def cut.on.more(+a: Act, +bs: Acts(), +r: Acts(), +g: N.Prog, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), s: Step(a, N.Prog.two(g), d, v, d1, u, Nil{}), h: Cut.on(bs, r, g, d1, u, d2, w, hs)) -> Cut.on(Con{a, bs}, r, g, d, v, d2, w, hs):
  match h:
    case Tuple{+c, Tuple{+y, Tuple{+ps, Tuple{+qs, Tuple{t, Tuple{i, Tuple{q, o}}}}}}}:
      (c, (y, (ps, (qs, ((d1, (u, (Nil{}, (ps, (s, ({==}, t)))))), (i, (q, o)))))))

def cut.in.on(+bs: Acts(), +r: Acts(), +g: N.Prog, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), h: Cut.in(bs, r, g, d, v, d2, w, hs)) -> Cut.on(bs, r, g, d, v, d2, w, hs):
  match h:
    case Tuple{+c, Tuple{+y, Tuple{+ps, Tuple{+qs, Tuple{t, Tuple{i, Tuple{q, o}}}}}}}:
      (c, (y, (ps, (qs, (t, (in.on(r, g, c, y, d2, w, qs, i), (q, Inr{o})))))))

def rests.in(+g: N.Prog, +d: S.Cpu, +u: Mm.Buffers, h: N.Rests(g, d, u)) -> {N.Enters(g, d) == False{} : Bool}:
  (o, _) = h
  o

def last.in(+r: Acts(), +g: N.Prog, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), h: In(Con{Act.turn{}, r}, g, d, v, d2, w, hs)) -> Cut.in([Act.turn{}], r, g, d, v, d2, w, hs):
  match h:
    case Tuple{+d1, Tuple{+u, Tuple{+gs, Tuple{+ks, Tuple{Tuple{s, o}, Tuple{e, i}}}}}}:
      (d1, (u, (gs, (ks, ((d1, (u, (gs, (Nil{}, (s, (Wm.app.nil(gs), ({==}, ({==}, {==})))))))), (i, (e, rests.in(g, d1, u, o))))))))

def in.rest(+a: Act, +rest: Acts(), +bs: Acts(), +r: Acts(), +g: N.Prog, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), h: In(Con{a, rest}, g, d, v, d2, w, hs), f: @+d1: S.Cpu -> @+u: Mm.Buffers -> @+ks: N.Halfs() -> In(rest, g, d1, u, d2, w, ks) -> Cut.in(bs, r, g, d1, u, d2, w, ks)) -> Cut.in(Con{a, bs}, r, g, d, v, d2, w, hs):
  match h:
    case Tuple{+d1, Tuple{+u, Tuple{+gs, Tuple{+ks, Tuple{Tuple{s, _}, Tuple{+e, i}}}}}}:
      cut.in.more(a, bs, r, g, d, v, d1, u, gs, ks, d2, w, hs, s, e, f(d1)(u)(ks)(i))

def cut.in(bs: Acts(), +r: Acts(), +g: N.Prog, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), +l: {Ends.turn(bs) == True{} : Bool}, h: In(Join(bs, r), g, d, v, d2, w, hs)) -> Cut.in(bs, r, g, d, v, d2, w, hs):
  match bs:
    case Nil{}:
      K.ff(Cut.in(Nil{}, r, g, d, v, d2, w, hs), l)
    case Con{Act.turn{}, Nil{}}:
      last.in(r, g, d, v, d2, w, hs, h)
    case Con{Act.turn{}, Con{+b, +rest}}:
      in.rest(Act.turn{}, Join(Con{b, rest}, r), Con{b, rest}, r, g, d, v, d2, w, hs, h, +d1 => +u => +ks => i => cut.in(Con{b, rest}, r, g, d1, u, d2, w, ks, l, i))
    case Con{Act.bulk{+c, +y}, +rest}:
      in.rest(Act.bulk{c, y}, Join(rest, r), rest, r, g, d, v, d2, w, hs, h, +d1 => +u => +ks => i => cut.in(rest, r, g, d1, u, d2, w, ks, l, i))
    case Con{Act.host{+y}, +rest}:
      in.rest(Act.host{y}, Join(rest, r), rest, r, g, d, v, d2, w, hs, h, +d1 => +u => +ks => i => cut.in(rest, r, g, d1, u, d2, w, ks, l, i))

def on.rest(+a: Act, +rest: Acts(), +bs: Acts(), +r: Acts(), +g: N.Prog, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), +j: {Join(Con{a, bs}, r) == Con{a, rest} : Acts()}, +l: {Ends.turn(Con{a, bs}) == True{} : Bool}, h: On(Con{a, rest}, g, d, v, d2, w, hs), f: @+d1: S.Cpu -> @+u: Mm.Buffers -> On(rest, g, d1, u, d2, w, hs) -> Cut.on(bs, r, g, d1, u, d2, w, hs)) ->
  Cut.on(Con{a, bs}, r, g, d, v, d2, w, hs):
  match h:
    case Inl{i}:
      cut.in.on(Con{a, bs}, r, g, d, v, d2, w, hs, cut.in(Con{a, bs}, r, g, d, v, d2, w, hs, l, (%Equal.sym(Acts(), Join(Con{a, bs}, r), Con{a, rest}, j) : In(_, g, d, v, d2, w, hs); i)))
    case Inr{Tuple{+d1, Tuple{+u, Tuple{Tuple{s, _}, i}}}}:
      cut.on.more(a, bs, r, g, d, v, d1, u, d2, w, hs, s, f(d1)(u)(i))

def last.on(+r: Acts(), +g: N.Prog, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), h: On(Con{Act.turn{}, r}, g, d, v, d2, w, hs)) -> Cut.on([Act.turn{}], r, g, d, v, d2, w, hs):
  match h:
    case Inl{i}:
      cut.in.on([Act.turn{}], r, g, d, v, d2, w, hs, last.in(r, g, d, v, d2, w, hs, i))
    case Inr{Tuple{+d1, Tuple{+u, Tuple{Tuple{s, _}, i}}}}:
      (d1, (u, (Nil{}, (hs, ((d1, (u, (Nil{}, (Nil{}, (s, ({==}, ({==}, ({==}, {==})))))))), (i, ({==}, Inl{{==}})))))))

# LEMMA: a way of the state, cut after a turn. There the lane has no fork yet, or it is at no start of a function
def cut(bs: Acts(), +r: Acts(), +g: N.Prog, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), +l: {Ends.turn(bs) == True{} : Bool}, h: On(Join(bs, r), g, d, v, d2, w, hs)) -> Cut.on(bs, r, g, d, v, d2, w, hs):
  match bs:
    case Nil{}:
      K.ff(Cut.on(Nil{}, r, g, d, v, d2, w, hs), l)
    case Con{Act.turn{}, Nil{}}:
      last.on(r, g, d, v, d2, w, hs, h)
    case Con{Act.turn{}, Con{+b, +rest}}:
      on.rest(Act.turn{}, Join(Con{b, rest}, r), Con{b, rest}, r, g, d, v, d2, w, hs, {==}, l, h, +d1 => +u => i => cut(Con{b, rest}, r, g, d1, u, d2, w, hs, l, i))
    case Con{Act.bulk{+c, +y}, +rest}:
      on.rest(Act.bulk{c, y}, Join(rest, r), rest, r, g, d, v, d2, w, hs, {==}, l, h, +d1 => +u => i => cut(rest, r, g, d1, u, d2, w, hs, l, i))
    case Con{Act.host{+y}, +rest}:
      on.rest(Act.host{y}, Join(rest, r), rest, r, g, d, v, d2, w, hs, {==}, l, h, +d1 => +u => i => cut(rest, r, g, d1, u, d2, w, hs, l, i))
