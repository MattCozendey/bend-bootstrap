# No turn goes on behind the end of a run
# =======================================
#
# For First.law of ./lanes_meets.bend. At the end of a run (Quits of ./lanes_quits.bend) the machine is before the return at the depth 1, or it trapped. Behind this return it is at the depth 0, which is no depth of a call (N.Above),
# or it is on its way to say the status to the host (N.Exits), and no instruction there calls a function. A machine that trapped makes no turn.
# LEMMA over: so no turn of the walk of the state comes from there to the start of a function.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/exp.bend as X
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/turn_same.bend as Ts
import ../../Machine/proofs/lane_same.bend as La
import ../../Machine/proofs/back.bend as Bk
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/cells.bend as Ce
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_quits.bend as Qt
import ./lanes_track.bend as Tr

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

# The number of the instruction
# -----------------------------

def end.code(+vs: Vs(), +v: Mm.Buffers, +k: U32, +ws: Vs(), +u: Mm.Buffers, +c: La.V(vs, Ma.Code(), k), run: Gt.Runs(La.Head.end(), 0, 0, vs, v, ws, u)) -> La.V(ws, Ma.Code(), U32.and(k, 255)):
  +ws2 = Me.With(U32, vs, Ma.Code(), 0, U32.and(k, 255))
  +e = Equal.trans(R.End(), Some{Me.St{ws2, v}}, R.Run(La.Head.end(), 0, 0, vs, v), Some{Me.St{ws, u}},
    Equal.sym(R.End(), R.Run(La.Head.end(), 0, 0, vs, v), Some{Me.St{ws2, v}}, R.set(o => {o == Some{Me.St{ws2, v}} : R.End()}, Ma.Code(), Ma.And(Ma.V(Ma.Code()), Ma.K(255)), Ma.End(), 0, 0, vs, v, U32.and(k, 255), R.bin(Sh.Bin.and{}, Ma.V(Ma.Code()), Ma.K(255), vs, v, k, 255, U32.and(k, 255), c, {==}, {==}), {==})), run)
  %K.some.inj(Me.St, Me.St{ws2, v}, Me.St{ws, u}, e) : La.V(Ts.St.vs(_), Ma.Code(), U32.and(k, 255))
  Le.with.same(vs, Ma.Code(), 0, U32.and(k, 255), (%Equal.sym(Mu(), Me.At(U32, vs, Ma.Code(), 0), Some{k}, c) : Ts.Yes(Maybe.is_some(&2, U32, _)); {==}))

def mid.code(+vs: Vs(), +v: Mm.Buffers, +k: U32, +ws: Vs(), +u: Mm.Buffers, +c: La.V(vs, Ma.Code(), k), run: {R.Run(Ks.Seq(La.Head.mid(), La.Head.end()), 0, 0, vs, v) == Some{Me.St{ws, u}} : R.End()}) -> La.V(ws, Ma.Code(), U32.and(k, 255)):
  C.ran(La.V(ws, Ma.Code(), U32.and(k, 255)), R.Run(La.Head.mid(), 0, 0, vs, v), xs => ds => R.Run(La.Head.end(), 0, 0, xs, ds), Me.St{ws, u},
    Equal.trans(R.End(), R.Then(R.Run(La.Head.mid(), 0, 0, vs, v), La.Head.end(), 0, 0), R.Run(Ks.Seq(La.Head.mid(), La.Head.end()), 0, 0, vs, v), Some{Me.St{ws, u}},
      Equal.sym(R.End(), R.Run(Ks.Seq(La.Head.mid(), La.Head.end()), 0, 0, vs, v), R.Then(R.Run(La.Head.mid(), 0, 0, vs, v), La.Head.end(), 0, 0), Gt.seq(La.Head.mid(), La.Head.end(), 0, 0, vs, v, {==})), run),
    +xs => +y => +p => +q => end.code(xs, y, k, ws, u, La.stays(La.Head.mid(), 0, 0, Ma.Code(), k, vs, v, xs, y, {==}, p, c), q))

# after the head of a turn, the code is the low byte of the word at pc
def head.code(+vs: Vs(), +v: Mm.Buffers, +pc: U32, +k: U32, +ws: Vs(), +u: Mm.Buffers, +full: La.Fits(vs), +hp: La.V(vs, Ma.Pc(), pc), +c: {Me.Read(v, 3, pc) == Some{k} : Mu()}, run: Gt.Runs(Ks.Turn.head(), 0, 0, vs, v, ws, u)) -> La.V(ws, Ma.Code(), U32.and(k, 255)):
  +vs1 = Me.With(U32, vs, Ma.Code(), 0, k)
  +rest = Ks.Seq(La.Head.mid(), La.Head.end())
  +one = R.set(o => {o == Some{Me.St{vs1, v}} : R.End()}, Ma.Code(), Sh.Exp.at{3, Ma.V(Ma.Pc())}, Ma.End(), 0, 0, vs, v, k, R.at(3, Ma.V(Ma.Pc()), vs, v, pc, k, hp, c), {==})
  mid.code(vs1, v, k, ws, u, Le.with.same(vs, Ma.Code(), 0, k, La.fits.some(vs, Ma.Code(), full, {==})),
    Equal.trans(R.End(), R.Run(rest, 0, 0, vs1, v), R.Run(Ks.Turn.head(), 0, 0, vs, v), Some{Me.St{ws, u}},
      Equal.sym(R.End(), R.Run(Ks.Turn.head(), 0, 0, vs, v), R.Run(rest, 0, 0, vs1, v), Equal.trans(R.End(), R.Run(Ks.Turn.head(), 0, 0, vs, v), R.Then(R.Run(La.Head.one(), 0, 0, vs, v), rest, 0, 0), R.Run(rest, 0, 0, vs1, v), La.head.is(vs, v),
        R.then(o => {o == R.Run(rest, 0, 0, vs1, v) : R.End()}, R.Run(La.Head.one(), 0, 0, vs, v), rest, 0, 0, vs1, v, one, {==}))), run))

def code.is(+xs: Vs(), +y: Mm.Buffers, +c: U32, h: La.V(xs, Ma.Code(), c)) -> R.Is(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), xs, y, U32.and(c, 127)):
  R.bin(Sh.Bin.and{}, Ma.V(Ma.Code()), Ma.K(127), xs, y, c, 127, U32.and(c, 127), h, {==}, {==})

def fits.full(+vs: Vs(), e: Gt.Full(vs)) -> La.Fits(vs):
  (Nil{}, Equal.trans(Gt.Vars(), Gt.Shape(vs), Gt.First(), List.append(&2, U32, Gt.First(), Nil{}), e, {==}))

# The return at the depth 1
# -------------------------

# the word at pc is that of a return, and the machine is at the depth 1
def Ret(z: S.Cpu, +u: Mm.Buffers) -> Data:
  match z:
    case S.Cpu{+pc, _, _, +sp, _}:
      Gc.And({sp == 1 : U32}, Hp.Ex(U32, k => Gc.And({Me.Read(u, 3, pc) == Some{k} : Mu()}, {U32.and(U32.and(k, 255), 127) == 69 : U32})))

def ret.of(+pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +two: U32, +u: Mm.Buffers, +xs: Vs(), +k: U32, +e: {sp == 1 : U32}, +run: Gt.Runs(Ks.Turn.head(), 0, 0, S.Cpu.vars(S.Cpu{pc, fp, alt, sp, acc}, two), u, xs, u), +a: R.Is(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), xs, u, 69), +r: {Me.Read(u, 3, pc) == Some{k} : Mu()}) -> Ret(S.Cpu{pc, fp, alt, sp, acc}, u):
  (e, (k, (r, K.some.inj(U32, U32.and(U32.and(k, 255), 127), 69, Equal.trans(Mu(), Some{U32.and(U32.and(k, 255), 127)}, Me.Exp.eval(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), 0, xs, u), Some{69},
    Equal.sym(Mu(), Me.Exp.eval(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), 0, xs, u), Some{U32.and(U32.and(k, 255), 127)}, code.is(xs, u, U32.and(k, 255), head.code(S.Cpu.vars(S.Cpu{pc, fp, alt, sp, acc}, two), u, pc, k, xs, u, (Nil{}, {==}), {==}, r, run))), a)))))

def of.returns(+n: Lr.Nums, +two: Nat, z: S.Cpu, +u: Mm.Buffers, +w: Nt.Wd, h: Gc.And(S.Control.is(u, 0, 0), Qt.Returns(n, two, z, u, w))) -> Ret(z, u):
  match z h:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc} Tuple{_, Tuple{+xs, Tuple{_, Tuple{_, Tuple{+e, Tuple{+run, Tuple{+a, _}}}}}}}:
      +vs = S.Cpu.vars(S.Cpu{pc, fp, alt, sp, acc}, Gr.U(two))
      X.given(U32, Me.St, Ret(S.Cpu{pc, fp, alt, sp, acc}, u), Me.Read(u, 3, pc), k => R.Run(Ks.Seq(La.Head.mid(), La.Head.end()), 0, 0, Me.With(U32, vs, Ma.Code(), 0, k), u), Me.St{xs, u}, run, +k => +r => _ => ret.of(pc, fp, alt, sp, acc, Gr.U(two), u, xs, k, e, run, a, r))

# A turn from there
# -----------------

def Back.rest() -> Sh.Code:
  Ma.Let(Ma.U(), Ma.Add(Ma.Shl(Ma.V(Ma.Sp()), 1), Ma.K(64)), Ma.Let(Ma.Next(), Sh.Exp.at{0, Ma.V(Ma.U())}, Ma.Let(Ma.Fp(), Sh.Exp.at{0, Ma.Add(Ma.V(Ma.U()), Ma.K(1))},
    Ma.Let(Ma.Alt(), Ma.Sub(Ma.Add(Ma.Shl(Ma.Deep(Ma.V(Ma.Sp())), 1), Ma.Shr(Ma.V(Ma.Two()), 1)), Ma.V(Ma.Fp())), Ma.Let(Ma.To(), Ma.V(Ma.Fp()), Ma.Let(Ma.PD(), Sh.Exp.at{3, Ma.Add(Ma.V(Ma.Next()), Ma.K(3))},
      Ma.Let(Ma.Next(), Ma.Add(Ma.V(Ma.Next()), Ma.K(4)), Ma.Give())))))))

def cases.back(+xs: Vs(), +y: Mm.Buffers) -> {R.Run(Ma.Ops.cases(Ma.Ops.all()), 69, 0, xs, y) == R.Run(Ma.Let(Ma.Sp(), Ma.Sub(Ma.V(Ma.Sp()), Ma.K(1)), Back.rest()), 69, 69, xs, y) : R.End()}:
  {==}

def op.sp(+xs: Vs(), +y: Mm.Buffers, +zs: Vs(), +m: Mm.Buffers, +a: La.V(xs, Ma.Sp(), 1), run: {R.Run(Ma.Ops.cases(Ma.Ops.all()), 69, 0, xs, y) == Some{Me.St{zs, m}} : R.End()}) -> La.V(zs, Ma.Sp(), 0):
  +one = R.set(o => {o == R.Run(Back.rest(), 69, 69, Me.With(U32, xs, Ma.Sp(), 0, 0), y) : R.End()}, Ma.Sp(), Ma.Sub(Ma.V(Ma.Sp()), Ma.K(1)), Back.rest(), 69, 69, xs, y, 0, R.bin(Sh.Bin.sub{}, Ma.V(Ma.Sp()), Ma.K(1), xs, y, 1, 1, 0, a, {==}, {==}), {==})
  La.stays(Back.rest(), 69, 69, Ma.Sp(), 0, Me.With(U32, xs, Ma.Sp(), 0, 0), y, zs, m, {==},
    Equal.trans(R.End(), R.Run(Back.rest(), 69, 69, Me.With(U32, xs, Ma.Sp(), 0, 0), y), R.Run(Ma.Ops.cases(Ma.Ops.all()), 69, 0, xs, y), Some{Me.St{zs, m}},
      Equal.sym(R.End(), R.Run(Ma.Ops.cases(Ma.Ops.all()), 69, 0, xs, y), R.Run(Back.rest(), 69, 69, Me.With(U32, xs, Ma.Sp(), 0, 0), y), Equal.trans(R.End(), R.Run(Ma.Ops.cases(Ma.Ops.all()), 69, 0, xs, y), R.Run(Ma.Let(Ma.Sp(), Ma.Sub(Ma.V(Ma.Sp()), Ma.K(1)), Back.rest()), 69, 69, xs, y), R.Run(Back.rest(), 69, 69, Me.With(U32, xs, Ma.Sp(), 0, 0), y), cases.back(xs, y), one)), run),
    Le.with.same(xs, Ma.Sp(), 0, 0, (%Equal.sym(Mu(), Me.At(U32, xs, Ma.Sp(), 0), Some{1}, a) : Ts.Yes(Maybe.is_some(&2, U32, _)); {==})))

def sw.sp(+xs: Vs(), +y: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +a: La.V(xs, Ma.Sp(), 1), +c: R.Is(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), xs, y, 69), run: {R.Run(Ks.Turn.sw(), 0, 0, xs, y) == Some{Me.St{ws, u}} : R.End()}) -> La.V(ws, Ma.Sp(), 0):
  X.given(U32, Me.St, La.V(ws, Ma.Sp(), 0), Me.Exp.eval(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), 0, xs, y), k => R.Then(R.Run(Ma.Ops.cases(Ma.Ops.all()), k, 0, xs, y), Ma.Tested(Ks.Turn.tail()), 0, 0), Me.St{ws, u}, run, +k => +b => r2 =>
    C.ran(La.V(ws, Ma.Sp(), 0), R.Run(Ma.Ops.cases(Ma.Ops.all()), k, 0, xs, y), zs => ds => R.Run(Ma.Tested(Ks.Turn.tail()), 0, 0, zs, ds), Me.St{ws, u}, r2, +zs => +m => +p => +r3 =>
      La.stays(Ma.Tested(Ks.Turn.tail()), 0, 0, Ma.Sp(), 0, zs, m, ws, u, {==}, r3, op.sp(xs, y, zs, m, a,
        (%K.some.inj(U32, k, 69, Equal.trans(Mu(), Some{k}, Me.Exp.eval(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), 0, xs, y), Some{69}, Equal.sym(Mu(), Me.Exp.eval(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), 0, xs, y), Some{k}, b), c)) : {R.Run(Ma.Ops.cases(Ma.Ops.all()), _, 0, xs, y) == Some{Me.St{zs, m}} : R.End()}; p)))))

def turn.sp(+vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +pc: U32, +k: U32, +full: Gt.Full(vs), +hp: La.V(vs, Ma.Pc(), pc), +hs: La.V(vs, Ma.Sp(), 1), +r: {Me.Read(v, 3, pc) == Some{k} : Mu()}, +e: {U32.and(U32.and(k, 255), 127) == 69 : U32}, run: {R.Run(Ma.Turn(), 0, 0, vs, v) == Some{Me.St{ws, u}} : R.End()}) -> La.V(ws, Ma.Sp(), 0):
  C.ran(La.V(ws, Ma.Sp(), 0), R.Run(Ks.Turn.head(), 0, 0, vs, v), xs => ds => R.Run(Ks.Turn.sw(), 0, 0, xs, ds), Me.St{ws, u},
    Equal.trans(R.End(), R.Then(R.Run(Ks.Turn.head(), 0, 0, vs, v), Ks.Turn.sw(), 0, 0), R.Run(Ma.Turn(), 0, 0, vs, v), Some{Me.St{ws, u}}, Equal.sym(R.End(), R.Run(Ma.Turn(), 0, 0, vs, v), R.Then(R.Run(Ks.Turn.head(), 0, 0, vs, v), Ks.Turn.sw(), 0, 0), Ts.turn.split(vs, v)), run),
    +xs => +y => +h => +q => sw.sp(xs, y, ws, u, La.stays(Ks.Turn.head(), 0, 0, Ma.Sp(), 1, vs, v, xs, y, {==}, h, hs), (%e : R.Is(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), xs, y, _); code.is(xs, y, U32.and(k, 255), head.code(vs, v, pc, k, xs, y, fits.full(vs, full), hp, r, h))), q))

# the machine is at the depth 0
def Below(z: S.Cpu) -> Data:
  match z:
    case S.Cpu{_, _, _, +sp, _}:
      {sp == 0 : U32}

def ret.turn(+two: Nat, d: S.Cpu, +v: Mm.Buffers, d2: S.Cpu, +u: Mm.Buffers, +gs: N.Halfs(), h: Ret(d, v), s: Tr.Step(Tr.Act.turn{}, two, d, v, d2, u, gs)) -> Below(d2):
  match d d2 h s:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc} S.Cpu{+p2, +f2, +a2, +s2, +c2} Tuple{+e1, Tuple{+k, Tuple{+r, +e}}} Tuple{+vs, Tuple{+ws, Tuple{Tuple{+full, Tuple{Tuple{+a, Tuple{_, Tuple{_, Tuple{+b, _}}}}, _}}, Tuple{Tuple{_, +run}, Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{+c, _}}}}, _}}}}}:
      Tr.at.one(s2, 0, Me.At(U32, ws, Ma.Sp(), 0), c, turn.sp(vs, v, ws, u, pc, k, full, a, (%e1 : La.V(vs, Ma.Sp(), _); b), r, e, run))

# A turn with a mark does not start there
# ---------------------------------------

def marked.not(-X: Type, +k: U32, +e: {U32.and(U32.and(k, 255), 127) == 69 : U32}, +m: {U32.and(k, 127) == Ma.Op.number(Ma.Op.go{}) : U32}) -> X:
  K.ft(X, Equal.cong(U32, Bool, x => U32.is_eq(x, 69), 69, Ma.Op.number(Ma.Op.go{}), Equal.trans(U32, 69, U32.and(U32.and(k, 255), 127), Ma.Op.number(Ma.Op.go{}), Equal.sym(U32, U32.and(U32.and(k, 255), 127), 69, e), Equal.trans(U32, U32.and(U32.and(k, 255), 127), U32.and(k, 127), Ma.Op.number(Ma.Op.go{}), Ce.u32.and.assoc(k, 255, 127), m))))

def ret.bulk(-X: Type, +two: Nat, d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +u: Mm.Buffers, +gs: N.Halfs(), +d3: S.Cpu, +w: Mm.Buffers, h: Ret(d, v), s: Tr.Step(Tr.Act.bulk{d3, w}, two, d, v, d2, u, gs)) -> X:
  match d h s:
    case S.Cpu{+pc, +fp, +alt, +sp, +acc} Tuple{_, Tuple{+k, Tuple{+r, +e}}} Tuple{_, Tuple{+vs, Tuple{+ws, Tuple{Tuple{_, Tuple{Tuple{+a, _}, _}}, Tuple{Tuple{_, Tuple{_, Tuple{Tuple{_, Tuple{+p2, Tuple{+k2, Tuple{+a2, Tuple{+r2, Tuple{+m, _}}}}}}, _}}}, _}}}}}:
      +ep = {Tr.at.one(p2, pc, Me.At(U32, vs, Ma.Pc(), 0), a2, a) : {p2 == pc : U32}}
      +ek = {Tr.at.one(k2, k, Me.Read(v, 3, pc), (%ep : {Me.Read(v, 3, _) == Some{k2} : Mu()}; r2), r) : {k2 == k : U32}}
      marked.not(X, k, e, (%ek : {U32.and(_, 127) == Ma.Op.number(Ma.Op.go{}) : U32}; m))

# A turn from an instruction behind the run
# ----------------------------------------

def Nums(+n: U32) -> Data:
  Gc.Alt({n == 41 : U32}, Gc.Alt({n == 0 : U32}, {n == 70 : U32}))

def op.keeps(+n: U32, +xs: Vs(), +y: Mm.Buffers, +zs: Vs(), +m: Mm.Buffers, +a: La.V(xs, Ma.Sp(), 0), e: Nums(n), run: {R.Run(Ma.Ops.cases(Ma.Ops.all()), n, 0, xs, y) == Some{Me.St{zs, m}} : R.End()}) -> La.V(zs, Ma.Sp(), 0):
  match e:
    case Inl{+e}:
      La.stays(Ma.Op.code(Ma.Op.load{}), 41, 41, Ma.Sp(), 0, xs, y, zs, m, {==}, (%e : {R.Run(Ma.Ops.cases(Ma.Ops.all()), _, 0, xs, y) == Some{Me.St{zs, m}} : R.End()}; run), a)
    case Inr{Inl{+e}}:
      La.stays(Ma.Op.code(Ma.Op.eq{}), 0, 0, Ma.Sp(), 0, xs, y, zs, m, {==}, (%e : {R.Run(Ma.Ops.cases(Ma.Ops.all()), _, 0, xs, y) == Some{Me.St{zs, m}} : R.End()}; run), a)
    case Inr{Inr{+e}}:
      La.stays(Ma.Op.code(Ma.Op.host{}), 70, 70, Ma.Sp(), 0, xs, y, zs, m, {==}, (%e : {R.Run(Ma.Ops.cases(Ma.Ops.all()), _, 0, xs, y) == Some{Me.St{zs, m}} : R.End()}; run), a)

def sw.keeps(+xs: Vs(), +y: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +n: U32, +e: Nums(n), +a: La.V(xs, Ma.Sp(), 0), +c: R.Is(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), xs, y, n), run: {R.Run(Ks.Turn.sw(), 0, 0, xs, y) == Some{Me.St{ws, u}} : R.End()}) -> La.V(ws, Ma.Sp(), 0):
  X.given(U32, Me.St, La.V(ws, Ma.Sp(), 0), Me.Exp.eval(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), 0, xs, y), k => R.Then(R.Run(Ma.Ops.cases(Ma.Ops.all()), k, 0, xs, y), Ma.Tested(Ks.Turn.tail()), 0, 0), Me.St{ws, u}, run, +k => +b => r2 =>
    C.ran(La.V(ws, Ma.Sp(), 0), R.Run(Ma.Ops.cases(Ma.Ops.all()), k, 0, xs, y), zs => ds => R.Run(Ma.Tested(Ks.Turn.tail()), 0, 0, zs, ds), Me.St{ws, u}, r2, +zs => +m => +p => +r3 =>
      La.stays(Ma.Tested(Ks.Turn.tail()), 0, 0, Ma.Sp(), 0, zs, m, ws, u, {==}, r3, op.keeps(n, xs, y, zs, m, a, e,
        (%K.some.inj(U32, k, n, Equal.trans(Mu(), Some{k}, Me.Exp.eval(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), 0, xs, y), Some{n}, Equal.sym(Mu(), Me.Exp.eval(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), 0, xs, y), Some{k}, b), c)) : {R.Run(Ma.Ops.cases(Ma.Ops.all()), _, 0, xs, y) == Some{Me.St{zs, m}} : R.End()}; p)))))

def turn.keeps(+vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +pc: U32, +k: U32, +full: Gt.Full(vs), +hp: La.V(vs, Ma.Pc(), pc), +hs: La.V(vs, Ma.Sp(), 0), +r: {Me.Read(v, 3, pc) == Some{k} : Mu()}, +e: N.Exits.op(k), run: {R.Run(Ma.Turn(), 0, 0, vs, v) == Some{Me.St{ws, u}} : R.End()}) -> La.V(ws, Ma.Sp(), 0):
  +n = U32.and(U32.and(k, 255), 127)
  C.ran(La.V(ws, Ma.Sp(), 0), R.Run(Ks.Turn.head(), 0, 0, vs, v), xs => ds => R.Run(Ks.Turn.sw(), 0, 0, xs, ds), Me.St{ws, u},
    Equal.trans(R.End(), R.Then(R.Run(Ks.Turn.head(), 0, 0, vs, v), Ks.Turn.sw(), 0, 0), R.Run(Ma.Turn(), 0, 0, vs, v), Some{Me.St{ws, u}}, Equal.sym(R.End(), R.Run(Ma.Turn(), 0, 0, vs, v), R.Then(R.Run(Ks.Turn.head(), 0, 0, vs, v), Ks.Turn.sw(), 0, 0), Ts.turn.split(vs, v)), run),
    +xs => +y => +h => +q => sw.keeps(xs, y, ws, u, n, (%Equal.sym(U32, n, U32.and(k, 127), Ce.u32.and.assoc(k, 255, 127)) : Nums(_); e), La.stays(Ks.Turn.head(), 0, 0, Ma.Sp(), 0, vs, v, xs, y, {==}, h, hs), code.is(xs, y, U32.and(k, 255), head.code(vs, v, pc, k, xs, y, fits.full(vs, full), hp, r, h)), q))

# no status is two
def five.not(-X: Type, +v: Mm.Buffers, +q: U32, +n: {U32.is_eq(5, q) == False{} : Bool}, +a: S.Control.is(v, 0, 5), +b: S.Control.is(v, 0, q)) -> X:
  K.ft(X, (%Equal.sym(U32, 5, q, K.some.inj(U32, 5, q, Equal.trans(Mu(), Some{5}, Me.Read(v, 0, 0), Some{q}, Equal.sym(Mu(), Me.Read(v, 0, 0), Some{5}, a), b))) : {U32.is_eq(5, _) == False{} : Bool}; n))

def five.open(-X: Type, +v: Mm.Buffers, +a: S.Control.is(v, 0, 5), h: N.Status.open(v)) -> X:
  match h:
    case Inl{+b}:
      five.not(X, v, 0, {==}, a, b)
    case Inr{+b}:
      five.not(X, v, 4, {==}, a, b)

def exit.turn(+two: Nat, d: S.Cpu, +v: Mm.Buffers, d2: S.Cpu, +u: Mm.Buffers, +gs: N.Halfs(), h: N.Exits(d, v), s: Tr.Step(Tr.Act.turn{}, two, d, v, d2, u, gs)) -> Below(d2):
  match d d2 h s:
    case S.Cpu{_, _, _, _, _} S.Cpu{+p2, +f2, +a2, +s2, +c2} Tuple{_, Inl{+o}} Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{Tuple{+z, _}, _}, _}}}}:
      five.not(Below(S.Cpu{p2, f2, a2, s2, c2}), v, 0, {==}, o, z)
    case S.Cpu{+pc, +fp, +alt, +sp, +acc} S.Cpu{+p2, +f2, +a2, +s2, +c2} Tuple{+e1, Inr{Tuple{+k, Tuple{+r, +e}}}} Tuple{+vs, Tuple{+ws, Tuple{Tuple{+full, Tuple{Tuple{+a, Tuple{_, Tuple{_, Tuple{+b, _}}}}, _}}, Tuple{Tuple{_, +run}, Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{+c, _}}}}, _}}}}}:
      Tr.at.one(s2, 0, Me.At(U32, ws, Ma.Sp(), 0), c, turn.keeps(vs, v, ws, u, pc, k, full, a, (%e1 : La.V(vs, Ma.Sp(), _); b), r, e, run))

def exit.far(-X: Type, +k: U32, +n: U32, +ne: {U32.is_eq(Ma.Op.number(Ma.Op.go{}), n) == False{} : Bool}, +nn: {U32.is_eq(n, n) == True{} : Bool}, +e: {U32.and(k, 127) == n : U32}, +m: {U32.and(k, 127) == Ma.Op.number(Ma.Op.go{}) : U32}) -> X:
  K.ft(X, Equal.trans(Bool, True{}, U32.is_eq(n, n), False{}, Equal.sym(Bool, U32.is_eq(n, n), True{}, nn), Equal.trans(Bool, U32.is_eq(n, n), U32.is_eq(Ma.Op.number(Ma.Op.go{}), n), False{}, Equal.cong(U32, Bool, x => U32.is_eq(x, n), n, Ma.Op.number(Ma.Op.go{}), Equal.trans(U32, n, U32.and(k, 127), Ma.Op.number(Ma.Op.go{}), Equal.sym(U32, U32.and(k, 127), n, e), m)), ne)))

def exit.marked(-X: Type, +k: U32, e: N.Exits.op(k), +m: {U32.and(k, 127) == Ma.Op.number(Ma.Op.go{}) : U32}) -> X:
  match e:
    case Inl{+e}:
      exit.far(X, k, 41, {==}, {==}, e, m)
    case Inr{Inl{+e}}:
      exit.far(X, k, 0, {==}, {==}, e, m)
    case Inr{Inr{+e}}:
      exit.far(X, k, 70, {==}, {==}, e, m)

def exit.bulk(-X: Type, +two: Nat, d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +u: Mm.Buffers, +gs: N.Halfs(), +d3: S.Cpu, +w: Mm.Buffers, h: N.Exits(d, v), s: Tr.Step(Tr.Act.bulk{d3, w}, two, d, v, d2, u, gs)) -> X:
  match d h s:
    case S.Cpu{_, _, _, _, _} Tuple{_, Inl{+o}} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{_, Tuple{_, Tuple{Tuple{+z, _}, _}}}, _}}}}}:
      five.not(X, v, 0, {==}, o, z)
    case S.Cpu{+pc, +fp, +alt, +sp, +acc} Tuple{_, Inr{Tuple{+k, Tuple{+r, +e}}}} Tuple{_, Tuple{+vs, Tuple{+ws, Tuple{Tuple{_, Tuple{Tuple{+a, _}, _}}, Tuple{Tuple{_, Tuple{_, Tuple{Tuple{_, Tuple{+p2, Tuple{+k2, Tuple{+a2, Tuple{+r2, Tuple{+m, _}}}}}}, _}}}, _}}}}}:
      +ep = {Tr.at.one(p2, pc, Me.At(U32, vs, Ma.Pc(), 0), a2, a) : {p2 == pc : U32}}
      +ek = {Tr.at.one(k2, k, Me.Read(v, 3, pc), (%ep : {Me.Read(v, 3, _) == Some{k2} : Mu()}; r2), r) : {k2 == k : U32}}
      exit.marked(X, k, e, (%ek : {U32.and(_, 127) == Ma.Op.number(Ma.Op.go{}) : U32}; m))

# The host does not write the program
# -----------------------------------

def ret.host(d: S.Cpu, +v: Mm.Buffers, +w: Mm.Buffers, +e3: {Mm.Buffers.at(w, 3) == Mm.Buffers.at(v, 3) : Maybe<&2, Mm.Buffer>}, h: Ret(d, v)) -> Ret(d, w):
  match d h:
    case S.Cpu{+pc, _, _, _, _} Tuple{e1, Tuple{+k, Tuple{+r, e}}}:
      (e1, (k, (Bk.told(w, v, pc, k, e3, r), e)))

def exit.host(d: S.Cpu, +v: Mm.Buffers, +w: Mm.Buffers, +e3: {Mm.Buffers.at(w, 3) == Mm.Buffers.at(v, 3) : Maybe<&2, Mm.Buffer>}, +op: N.Status.open(v), h: N.Exits(d, v)) -> N.Exits(d, w):
  match d h:
    case S.Cpu{+pc, _, _, +sp, _} Tuple{+e1, Inl{+o}}:
      five.open(Gc.And({sp == 0 : U32}, Gc.Alt(S.Control.is(w, 0, 5), Hp.Ex(U32, k => Gc.And({Me.Read(w, 3, pc) == Some{k} : Mu()}, N.Exits.op(k))))), v, o, op)
    case S.Cpu{+pc, _, _, _, _} Tuple{e1, Inr{Tuple{+k, Tuple{+r, e}}}}:
      (e1, Inr{(k, (Bk.told(w, v, pc, k, e3, r), e))})

def host.code(+v: Mm.Buffers, +w: Mm.Buffers, +two: Nat, h: N.Break.puts(v, w, two)) -> {Mm.Buffers.at(w, 3) == Mm.Buffers.at(v, 3) : Maybe<&2, Mm.Buffer>}:
  match h:
    case Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, e}}}}}}}}}}, _}:
      e

def host.open(+v: Mm.Buffers, +w: Mm.Buffers, +two: Nat, h: N.Break.puts(v, w, two)) -> N.Status.open(v):
  match h:
    case Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{o, _}}}}, _}:
      o

# No way goes on
# --------------

# The walk q of the state: behind each of its turns the machine is not at the depth 0
def Up.at(a: Tr.Act, +d: S.Cpu, +u: Mm.Buffers) -> Data:
  match a:
    case Tr.Act.turn{}:
      N.Within.call(d, u)
    case Tr.Act.bulk{_, _}:
      Unit
    case Tr.Act.host{_}:
      Unit

def Ups(as: Tr.Acts(), +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers) -> Data:
  match as:
    case Nil{}:
      Gc.And({d2 == d : S.Cpu}, {w == v : Mm.Buffers})
    case Con{+a, +rest}:
      Hp.Ex(S.Cpu, d1 => Hp.Ex(Mm.Buffers, u => Hp.Ex(N.Halfs(), gs => Gc.And(Tr.Step(a, two, d, v, d1, u, gs), Gc.And(Up.at(a, d1, u), Ups(rest, two, d1, u, d2, w))))))

def up.out(a: Tr.Act, +g: N.Prog, +d: S.Cpu, +u: Mm.Buffers, h: Tr.Out(a, g, d, u)) -> Up.at(a, d, u):
  match a h:
    case Tr.Act.turn{} Tuple{_, o}:
      o
    case Tr.Act.bulk{_, _} _:
      Unit{}
    case Tr.Act.host{_} _:
      Unit{}

def up.calm(a: Tr.Act, +g: N.Prog, +d0: S.Cpu, +v: Mm.Buffers, +d: S.Cpu, +u: Mm.Buffers, h: Tr.Calm(a, g, d0, v, d, u)) -> Up.at(a, d, u):
  match a h:
    case Tr.Act.turn{} Inl{Tuple{_, o}}:
      o
    case Tr.Act.turn{} Inr{Tuple{o, _}}:
      o
    case Tr.Act.bulk{_, _} _:
      Unit{}
    case Tr.Act.host{_} _:
      Unit{}

def ups.in(as: Tr.Acts(), +g: N.Prog, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), h: Tr.In(as, g, d, v, d2, w, hs)) -> Ups(as, N.Prog.two(g), d, v, d2, w):
  match as h:
    case Nil{} Tuple{a, Tuple{b, _}}:
      (a, b)
    case Con{+a, +rest} Tuple{+d1, Tuple{+u, Tuple{+gs, Tuple{+ks, Tuple{Tuple{s, o}, Tuple{_, i}}}}}}:
      (d1, (u, (gs, (s, (up.out(a, g, d1, u, o), ups.in(rest, g, d1, u, d2, w, ks, i))))))

def ups.on(as: Tr.Acts(), +g: N.Prog, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs(), h: Tr.On(as, g, d, v, d2, w, hs)) -> Ups(as, N.Prog.two(g), d, v, d2, w):
  match as h:
    case Nil{} h:
      ups.in(Nil{}, g, d, v, d2, w, hs, h)
    case Con{+a, +rest} Inl{h}:
      ups.in(Con{a, rest}, g, d, v, d2, w, hs, h)
    case Con{+a, +rest} Inr{Tuple{+d1, Tuple{+u, Tuple{Tuple{s, o}, i}}}}:
      (d1, (u, (Nil{}, (s, (up.calm(a, g, d, v, d1, u, o), ups.on(rest, g, d1, u, d2, w, hs, i))))))

def ups.one(+q: Tr.Acts(), +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +gs: N.Halfs(), +d1: S.Cpu, +u: Mm.Buffers, +ks: N.Halfs(), +d2: S.Cpu, +w: Mm.Buffers, o: Tr.One(d, v, gs, d1, u, ks), h: Ups(q, two, d, v, d2, w)) -> Ups(q, two, d1, u, d2, w):
  match o:
    case Tuple{+a, Tuple{+b, _}}:
      %a : Ups(q, two, _, u, d2, w)
      %b : Ups(q, two, d, _, d2, w)
      h

# the rest of the walk, from where its first steps bs end
def ups.cut(bs: Tr.Acts(), +q: Tr.Acts(), +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +hs: N.Halfs(), +d2: S.Cpu, +w: Mm.Buffers, t: Tr.Track(bs, two, d, v, d1, u, hs), h: Ups(Tr.Join(bs, q), two, d, v, d2, w)) -> Ups(q, two, d1, u, d2, w):
  match bs t h:
    case Nil{} Tuple{+a, Tuple{+b, _}} h:
      %Equal.sym(S.Cpu, d1, d, a) : Ups(q, two, _, u, d2, w)
      %Equal.sym(Mm.Buffers, u, v, b) : Ups(q, two, d, _, d2, w)
      h
    case Con{+a, +rest} Tuple{+e1, Tuple{+y, Tuple{+gs, Tuple{+ks, Tuple{s, Tuple{_, t}}}}}} Tuple{+e2, Tuple{+y2, Tuple{+gs2, Tuple{s2, Tuple{_, h}}}}}:
      ups.cut(rest, q, two, e1, y, d1, u, ks, d2, w, t, ups.one(Tr.Join(rest, q), two, e2, y2, gs2, e1, y, gs, d2, w, Tr.step.one(a, two, d, v, e2, y2, gs2, e1, y, gs, s2, s), h))

def below.not(-X: Type, d: S.Cpu, b: Below(d), h: N.Above(d)) -> X:
  match d b h:
    case S.Cpu{_, _, _, +sp, _} +b +h:
      K.ft(X, (%b : {U32.is_eq(_, 0) == False{} : Bool}; h))

def enters.not(-X: Type, g: N.Prog, d: S.Cpu, b: Below(d), h: {N.Enters(g, d) == True{} : Bool}) -> X:
  match g d b h:
    case N.Prog{+bs, +n, _, _, _, _} S.Cpu{+pc, _, _, +sp, _} +b +h:
      K.ff(X, K.and.l(U32.is_eq(0, 1), N.Starts.nums(n, N.Fns(bs), pc), (%b : {(U32.is_eq(_, 1) && N.Starts.nums(n, N.Fns(bs), pc)) == True{} : Bool}; h)))

# LEMMA: from an instruction behind the run no walk goes to the start of a function
def exit.not(q: Tr.Acts(), -X: Type, +g: N.Prog, +d: S.Cpu, +v: Mm.Buffers, +zh: S.Cpu, +vh: Mm.Buffers, +z2: S.Cpu, +u: Mm.Buffers, x: N.Exits(d, v), h: Ups(q, N.Prog.two(g), d, v, zh, vh), +st: Tr.Step(Tr.Act.turn{}, N.Prog.two(g), zh, vh, z2, u, Nil{}), +en: {N.Enters(g, z2) == True{} : Bool}) -> X:
  match q h:
    case Nil{} Tuple{+a, +b}:
      enters.not(X, g, z2, exit.turn(N.Prog.two(g), d, v, z2, u, Nil{}, x, (%a : Tr.Step(Tr.Act.turn{}, N.Prog.two(g), _, v, z2, u, Nil{}); (%b : Tr.Step(Tr.Act.turn{}, N.Prog.two(g), zh, _, z2, u, Nil{}); st))), en)
    case Con{Tr.Act.turn{}, +rest} Tuple{+d1, Tuple{+y, Tuple{+gs, Tuple{s, Tuple{Inl{o}, _}}}}}:
      below.not(X, d1, exit.turn(N.Prog.two(g), d, v, d1, y, gs, x, s), o)
    case Con{Tr.Act.turn{}, +rest} Tuple{+d1, Tuple{+y, Tuple{+gs, Tuple{_, Tuple{Inr{o}, h}}}}}:
      exit.not(rest, X, g, d1, y, zh, vh, z2, u, o, h, st, en)
    case Con{Tr.Act.bulk{+d3, +w}, +rest} Tuple{+d1, Tuple{+y, Tuple{+gs, Tuple{s, _}}}}:
      exit.bulk(X, N.Prog.two(g), d, v, d1, y, gs, d3, w, x, s)
    case Con{Tr.Act.host{+w}, +rest} Tuple{+d1, Tuple{+y, Tuple{+gs, Tuple{Tuple{Tuple{+a, _}, +s}, Tuple{_, h}}}}}:
      exit.not(rest, X, g, d1, y, zh, vh, z2, u, exit.host(d1, v, y, host.code(v, y, N.Prog.two(g), s), host.open(v, y, N.Prog.two(g), s), (%Equal.sym(S.Cpu, d1, d, a) : N.Exits(_, v); x)), h, st, en)

def ret.not(q: Tr.Acts(), -X: Type, +g: N.Prog, +d: S.Cpu, +v: Mm.Buffers, +zh: S.Cpu, +vh: Mm.Buffers, +z2: S.Cpu, +u: Mm.Buffers, r: Ret(d, v), h: Ups(q, N.Prog.two(g), d, v, zh, vh), +st: Tr.Step(Tr.Act.turn{}, N.Prog.two(g), zh, vh, z2, u, Nil{}), +en: {N.Enters(g, z2) == True{} : Bool}) -> X:
  match q h:
    case Nil{} Tuple{+a, +b}:
      enters.not(X, g, z2, ret.turn(N.Prog.two(g), d, v, z2, u, Nil{}, r, (%a : Tr.Step(Tr.Act.turn{}, N.Prog.two(g), _, v, z2, u, Nil{}); (%b : Tr.Step(Tr.Act.turn{}, N.Prog.two(g), zh, _, z2, u, Nil{}); st))), en)
    case Con{Tr.Act.turn{}, +rest} Tuple{+d1, Tuple{+y, Tuple{+gs, Tuple{s, Tuple{Inl{o}, _}}}}}:
      below.not(X, d1, ret.turn(N.Prog.two(g), d, v, d1, y, gs, r, s), o)
    case Con{Tr.Act.turn{}, +rest} Tuple{+d1, Tuple{+y, Tuple{+gs, Tuple{_, Tuple{Inr{o}, h}}}}}:
      exit.not(rest, X, g, d1, y, zh, vh, z2, u, o, h, st, en)
    case Con{Tr.Act.bulk{+d3, +w}, +rest} Tuple{+d1, Tuple{+y, Tuple{+gs, Tuple{s, _}}}}:
      ret.bulk(X, N.Prog.two(g), d, v, d1, y, gs, d3, w, r, s)
    case Con{Tr.Act.host{+w}, +rest} Tuple{+d1, Tuple{+y, Tuple{+gs, Tuple{Tuple{Tuple{+a, _}, s}, Tuple{_, h}}}}}:
      ret.not(rest, X, g, d1, y, zh, vh, z2, u, ret.host(d1, v, y, host.code(v, y, N.Prog.two(g), s), (%Equal.sym(S.Cpu, d1, d, a) : Ret(_, v); r)), h, st, en)

def six.not(-X: Type, +v: Mm.Buffers, +x: U32, +n: {U32.is_eq(6, x) == False{} : Bool}, +a: {Me.Read(v, 0, 0) == Some{6} : Mu()}, +b: {Me.Read(v, 0, 0) == Some{x} : Mu()}) -> X:
  K.ft(X, (%Tr.at.one(x, 6, Me.Read(v, 0, 0), b, a) : {U32.is_eq(6, _) == False{} : Bool}; n))

def six.turn(-X: Type, +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +u: Mm.Buffers, +gs: N.Halfs(), +a: {Me.Read(v, 0, 0) == Some{6} : Mu()}, s: Tr.Step(Tr.Act.turn{}, two, d, v, d2, u, gs)) -> X:
  match s:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{Tuple{b, _}, _}, _}}}}:
      six.not(X, v, 0, {==}, a, b)

def six.bulk(-X: Type, +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +u: Mm.Buffers, +gs: N.Halfs(), +d3: S.Cpu, +w: Mm.Buffers, +a: {Me.Read(v, 0, 0) == Some{6} : Mu()}, s: Tr.Step(Tr.Act.bulk{d3, w}, two, d, v, d2, u, gs)) -> X:
  match s:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{_, Tuple{_, Tuple{Tuple{b, _}, _}}}, _}}}}}:
      six.not(X, v, 0, {==}, a, b)

def six.open(-X: Type, +v: Mm.Buffers, +a: {Me.Read(v, 0, 0) == Some{6} : Mu()}, s: N.Status.open(v)) -> X:
  match s:
    case Inl{b}:
      six.not(X, v, 0, {==}, a, b)
    case Inr{b}:
      six.not(X, v, 4, {==}, a, b)

def trap.not(q: Tr.Acts(), -X: Type, +g: N.Prog, +d: S.Cpu, +v: Mm.Buffers, +zh: S.Cpu, +vh: Mm.Buffers, +z2: S.Cpu, +u: Mm.Buffers, +r: {Me.Read(v, 0, 0) == Some{6} : Mu()}, h: Ups(q, N.Prog.two(g), d, v, zh, vh), +st: Tr.Step(Tr.Act.turn{}, N.Prog.two(g), zh, vh, z2, u, Nil{})) -> X:
  match q h:
    case Nil{} Tuple{+a, +b}:
      six.turn(X, N.Prog.two(g), d, v, z2, u, Nil{}, r, (%a : Tr.Step(Tr.Act.turn{}, N.Prog.two(g), _, v, z2, u, Nil{}); (%b : Tr.Step(Tr.Act.turn{}, N.Prog.two(g), zh, _, z2, u, Nil{}); st)))
    case Con{Tr.Act.turn{}, +rest} Tuple{+d1, Tuple{+y, Tuple{+gs, Tuple{s, _}}}}:
      six.turn(X, N.Prog.two(g), d, v, d1, y, gs, r, s)
    case Con{Tr.Act.bulk{+d3, +w}, +rest} Tuple{+d1, Tuple{+y, Tuple{+gs, Tuple{s, _}}}}:
      six.bulk(X, N.Prog.two(g), d, v, d1, y, gs, d3, w, r, s)
    case Con{Tr.Act.host{+w}, +rest} Tuple{+d1, Tuple{+y, Tuple{+gs, Tuple{Tuple{_, s}, _}}}}:
      six.open(X, v, r, host.open(v, y, N.Prog.two(g), s))

# LEMMA: from the end of a run the walk q, and then one more turn to the start of a function: there is no such way
def over(+q: Tr.Acts(), -X: Type, +g: N.Prog, +d: S.Cpu, +v: Mm.Buffers, r: Nt.Res, e: Qt.Quits(N.Prog.nums(g), N.Prog.two(g), d, v, r), +zh: S.Cpu, +vh: Mm.Buffers, +z2: S.Cpu, +u: Mm.Buffers, h: Ups(q, N.Prog.two(g), d, v, zh, vh), +st: Tr.Step(Tr.Act.turn{}, N.Prog.two(g), zh, vh, z2, u, Nil{}), +en: {N.Enters(g, z2) == True{} : Bool}) -> X:
  match r e:
    case Nt.Res.ret{+w, _} e:
      ret.not(q, X, g, d, v, zh, vh, z2, u, of.returns(N.Prog.nums(g), N.Prog.two(g), d, v, w, e), h, st, en)
    case Nt.Res.trap{} +e:
      trap.not(q, X, g, d, v, zh, vh, z2, u, e, h, st)
    case Nt.Res.wrong{} e:
      Empty.absurd(X, e)
    case Nt.Res.more{} e:
      Empty.absurd(X, e)
