# The place of the value of a jump
# =================================
#
# A jump that is sure puts its value into the words of the function that it enters. LAW Aims.law says it of the word of the instruction; LEMMA slot gives Slot of ./lanes_lane_call.bend from it, for each kind of jump. LAW Runs.law: a lane that may take a late value can do it.

import Base
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Link/proofs/frames.bend as Fr
import ../../Machine/group.bend as G
import ../../../../Shared/proofs/numop.bend as Nq
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/floats/numbers.bend as Fn
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/lane_same.bend as La
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/turn_same.bend as Ts
import ../../Machine/proofs/words.bend as Wo
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/exp.bend as X
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_aims.bend as Ai
import ./lanes_areas.bend as As
import ./lanes_bulk_touches.bend as Bu
import ./lanes_echo_touched.bend as En2
import ./lanes_enter_places.bend as Ep
import ./lanes_lane.bend as L
import ./lanes_sprung.bend as Sp
import ./lanes_lane_call.bend as Lc
import ./lanes_links.bend as Ln
import ./lanes_main.bend as M
import ./lanes_meets.bend as Mt
import ./lanes_now.bend as N
import ./lanes_state.bend as S
import ./lanes_track.bend as Tr
import ./lanes_turn_last.bend as Tl

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

# LAW, open (./lanes_turns.bend): each jump that is sure, on the way from one call of the program to the next one, aims
def Aims.law() -> Type:
  @+g: N.Prog -> @+x: Ss.Fix -> @+l: Nat -> @+c: Mt.Pose -> @+z: S.Cpu -> @+v: Mm.Buffers -> @+cs: S.Cells -> @+as: Tr.Acts() -> @+d: S.Cpu -> @+w: Mm.Buffers -> @+hs: N.Halfs() -> @+e: Mt.Pose -> @+z2: S.Cpu -> @+u: Mm.Buffers -> @+gs: N.Halfs() ->
    Mt.Here(g, x, l, c, z, v, cs) -> Tr.Track(as, N.Prog.two(g), z, v, d, w, hs) -> Tr.Step(Tr.Act.turn{}, N.Prog.two(g), d, w, z2, u, gs) -> {N.Enters(g, z2) == True{} : Bool} -> Mt.Next(1n, g, x, l, c, cs, e, z2, u, List.append(&2, N.Half, hs, gs)) -> Ai.Aimed(g, d, w)

# The head of the turn
# --------------------

# one variable is set, and the rest goes on
def Puts.one(+i: U32, +e: Sh.Exp, +c: Sh.Code, +vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers) -> Data:
  Hp.Ex(U32, x => Gc.And(R.Is(e, vs, v, x), Gt.Runs(c, 0, 0, Me.With(U32, vs, i, 0, x), v, ws, u)))

def setx(+i: U32, +e: Sh.Exp, +c: Sh.Code, +vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +run: Gt.Runs(Ma.Let(i, e, c), 0, 0, vs, v, ws, u)) -> Puts.one(i, e, c, vs, v, ws, u):
  X.given(U32, Me.St, Puts.one(i, e, c, vs, v, ws, u), Me.Exp.eval(e, 0, vs, v), x => R.Run(c, 0, 0, Me.With(U32, vs, i, 0, x), v), Me.St{ws, u}, run, +x => +p => +q => (x, (p, q)))

def other(+vs: Vs(), +i: U32, +j: U32, +x: U32, +y: U32, +ne: {U32.is_eq(j, i) == False{} : Bool}, +h: La.V(vs, i, x)) -> La.V(Me.With(U32, vs, j, 0, y), i, x):
  Equal.trans(Mu(), Me.At(U32, Me.With(U32, vs, j, 0, y), i, 0), Me.At(U32, vs, i, 0), Some{x}, Le.with.other(vs, j, i, 0, y, ne), h)

def some(+vs: Vs(), +i: U32, +j: U32, +y: U32, +ne: {U32.is_eq(j, i) == False{} : Bool}, +h: Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, vs, i, 0)))) -> Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, Me.With(U32, vs, j, 0, y), i, 0))):
  %Equal.sym(Mu(), Me.At(U32, Me.With(U32, vs, j, 0, y), i, 0), Me.At(U32, vs, i, 0), Le.with.other(vs, j, i, 0, y, ne)) : Ts.Yes(Maybe.is_some(&2, U32, _))
  h

def E1() -> Sh.Exp:
  Sh.Exp.at{3, Ma.V(Ma.Pc())}

def Ek(+n: U32) -> Sh.Exp:
  Sh.Exp.at{3, Ma.Add(Ma.V(Ma.Pc()), Ma.K(n))}

# the head, from the word PE on, from Next on
def H5() -> Sh.Code:
  Ma.Let(Ma.Next(), Ma.Add(Ma.V(Ma.Pc()), Ma.K(4)), Ma.Let(Ma.To(), Ma.V(Ma.Fp()), Ma.Let(Ma.Many.var(), Ma.K(0),
    Ma.Operand(Ma.Shr(Ma.V(Ma.Code()), 8), Ma.PA(), Ma.XL(), Ma.XHi(), Ma.Operand(Ma.Shr(Ma.V(Ma.Code()), 10), Ma.PB(), Ma.YL(), Ma.YHi(),
      Ma.Let(Ma.RL(), Ma.X(), Ma.Let(Ma.RH(), Ma.XH(), Ma.Let(Ma.Code(), Ma.And(Ma.V(Ma.Code()), Ma.K(255)), Ma.End()))))))))

def H4() -> Sh.Code:
  Ma.Let(Ma.PE(), Ma.Shr(Ma.V(Ma.Code()), 12), H5())

def H3() -> Sh.Code:
  Ma.Let(Ma.PD(), Ek(3), H4())

def H2() -> Sh.Code:
  Ma.Let(Ma.PB(), Ek(2), H3())

def H1() -> Sh.Code:
  Ma.Let(Ma.PA(), Ek(1), H2())

def head.is() -> {Ks.Turn.head() == Ma.Let(Ma.Code(), E1(), H1()) : Sh.Code}:
  {==}

# what the head takes from the word k at pc and from the word p of its function
def Words(+pc: U32, +v: Mm.Buffers, +xs: Vs(), +k: U32, +p: U32) -> Data:
  Gc.And({Me.Read(v, 3, pc) == Some{k} : Mu()}, Gc.And({Me.Read(v, 3, U32.add(pc, 3)) == Some{p} : Mu()}, Gc.And(La.V(xs, Ma.PE(), Ai.First(k)), La.V(xs, Ma.PD(), p))))

def Worded(+pc: U32, +v: Mm.Buffers, +xs: Vs()) -> Data:
  Hp.Ex(U32, k => Hp.Ex(U32, p => Words(pc, v, xs, k, p)))

def read(+e: Sh.Exp, +vs: Vs(), +v: Mm.Buffers, +j: U32, +x: U32, +g: R.Is(e, vs, v, j), +h: R.Is(Sh.Exp.at{3, e}, vs, v, x)) -> {Me.Read(v, 3, j) == Some{x} : Mu()}:
  %g : {Maybe.bind(&2, U32, U32, _, i => Me.Read(v, 3, i)) == Some{x} : Mu()}
  h

def same(+e: Sh.Exp, +vs: Vs(), +v: Mm.Buffers, +x: U32, +y: U32, +a: R.Is(e, vs, v, x), +b: R.Is(e, vs, v, y)) -> {x == y : U32}:
  K.some.inj(U32, x, y, Equal.trans(Mu(), Some{x}, Me.Exp.eval(e, 0, vs, v), Some{y}, Equal.sym(Mu(), Me.Exp.eval(e, 0, vs, v), Some{x}, a), b))

def shr.is(x: U32) -> {O.Right(x, 12n) == U32.shrn(x, 12n) : U32}:
  match x:
    case U32{_}:
      {==}

def shr(+x: U32) -> {Me.Bin.eval(Sh.Bin.shr{}, x, 12) == Some{Ai.First(x)} : Mu()}:
  %shr.is(x) : {Me.Bin.eval(Sh.Bin.shr{}, x, 12) == Some{_} : Mu()}
  Wo.shr(x, 12)

def worded5(+pc: U32, +v: Mm.Buffers, +xs: Vs(), +u: Mm.Buffers, +k: U32, +p: U32, +vs: Vs(), +hk: {Me.Read(v, 3, pc) == Some{k} : Mu()}, +hp: {Me.Read(v, 3, U32.add(pc, 3)) == Some{p} : Mu()}, +c: La.V(vs, Ma.Code(), k), +d: La.V(vs, Ma.PD(), p), +s: Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, vs, Ma.PE(), 0))), h: Puts.one(Ma.PE(), Ma.Shr(Ma.V(Ma.Code()), 12), H5(), vs, v, xs, u)) -> Worded(pc, v, xs):
  match h:
    case Tuple{+x, Tuple{+a, +q}}:
      +e = {same(Ma.Shr(Ma.V(Ma.Code()), 12), vs, v, Ai.First(k), x, R.bin(Sh.Bin.shr{}, Ma.V(Ma.Code()), Ma.K(12), vs, v, k, 12, Ai.First(k), c, {==}, shr(k)), a) : {Ai.First(k) == x : U32}}
      +ws = Me.With(U32, vs, Ma.PE(), 0, x)
      (k, (p, (hk, (hp, (La.stays(H5(), 0, 0, Ma.PE(), Ai.First(k), ws, v, xs, u, {==}, q, (%Equal.sym(U32, Ai.First(k), x, e) : La.V(ws, Ma.PE(), _); Le.with.same(vs, Ma.PE(), 0, x, s))), La.stays(H5(), 0, 0, Ma.PD(), p, ws, v, xs, u, {==}, q, other(vs, Ma.PD(), Ma.PE(), p, x, {==}, d)))))))

def worded4(+pc: U32, +v: Mm.Buffers, +xs: Vs(), +u: Mm.Buffers, +k: U32, +vs: Vs(), +hk: {Me.Read(v, 3, pc) == Some{k} : Mu()}, +hv: La.V(vs, Ma.Pc(), pc), +c: La.V(vs, Ma.Code(), k), +s1: Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, vs, Ma.PD(), 0))), +s: Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, vs, Ma.PE(), 0))), h: Puts.one(Ma.PD(), Ek(3), H4(), vs, v, xs, u)) -> Worded(pc, v, xs):
  match h:
    case Tuple{+x, Tuple{+a, +q}}:
      +ws = Me.With(U32, vs, Ma.PD(), 0, x)
      worded5(pc, v, xs, u, k, x, ws, hk, read(Ma.Add(Ma.V(Ma.Pc()), Ma.K(3)), vs, v, U32.add(pc, 3), x, R.bin(Sh.Bin.add{}, Ma.V(Ma.Pc()), Ma.K(3), vs, v, pc, 3, U32.add(pc, 3), hv, {==}, {==}), a), other(vs, Ma.Code(), Ma.PD(), k, x, {==}, c), Le.with.same(vs, Ma.PD(), 0, x, s1),
        some(vs, Ma.PE(), Ma.PD(), x, {==}, s), setx(Ma.PE(), Ma.Shr(Ma.V(Ma.Code()), 12), H5(), ws, v, xs, u, q))

def worded3(+pc: U32, +v: Mm.Buffers, +xs: Vs(), +u: Mm.Buffers, +k: U32, +vs: Vs(), +hk: {Me.Read(v, 3, pc) == Some{k} : Mu()}, +hv: La.V(vs, Ma.Pc(), pc), +c: La.V(vs, Ma.Code(), k), +s1: Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, vs, Ma.PD(), 0))), +s: Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, vs, Ma.PE(), 0))), h: Puts.one(Ma.PB(), Ek(2), H3(), vs, v, xs, u)) -> Worded(pc, v, xs):
  match h:
    case Tuple{+x, Tuple{+a, +q}}:
      worded4(pc, v, xs, u, k, Me.With(U32, vs, Ma.PB(), 0, x), hk, other(vs, Ma.Pc(), Ma.PB(), pc, x, {==}, hv), other(vs, Ma.Code(), Ma.PB(), k, x, {==}, c), some(vs, Ma.PD(), Ma.PB(), x, {==}, s1), some(vs, Ma.PE(), Ma.PB(), x, {==}, s), setx(Ma.PD(), Ek(3), H4(), Me.With(U32, vs, Ma.PB(), 0, x), v, xs, u, q))

def worded2(+pc: U32, +v: Mm.Buffers, +xs: Vs(), +u: Mm.Buffers, +k: U32, +vs: Vs(), +hk: {Me.Read(v, 3, pc) == Some{k} : Mu()}, +hv: La.V(vs, Ma.Pc(), pc), +c: La.V(vs, Ma.Code(), k), +s1: Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, vs, Ma.PD(), 0))), +s: Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, vs, Ma.PE(), 0))), h: Puts.one(Ma.PA(), Ek(1), H2(), vs, v, xs, u)) -> Worded(pc, v, xs):
  match h:
    case Tuple{+x, Tuple{+a, +q}}:
      worded3(pc, v, xs, u, k, Me.With(U32, vs, Ma.PA(), 0, x), hk, other(vs, Ma.Pc(), Ma.PA(), pc, x, {==}, hv), other(vs, Ma.Code(), Ma.PA(), k, x, {==}, c), some(vs, Ma.PD(), Ma.PA(), x, {==}, s1), some(vs, Ma.PE(), Ma.PA(), x, {==}, s), setx(Ma.PB(), Ek(2), H3(), Me.With(U32, vs, Ma.PA(), 0, x), v, xs, u, q))

def worded1(+pc: U32, +v: Mm.Buffers, +xs: Vs(), +u: Mm.Buffers, +vs: Vs(), +full: La.Fits(vs), +hv: La.V(vs, Ma.Pc(), pc), h: Puts.one(Ma.Code(), E1(), H1(), vs, v, xs, u)) -> Worded(pc, v, xs):
  match h:
    case Tuple{+x, Tuple{+a, +q}}:
      worded2(pc, v, xs, u, x, Me.With(U32, vs, Ma.Code(), 0, x), read(Ma.V(Ma.Pc()), vs, v, pc, x, hv, a), other(vs, Ma.Pc(), Ma.Code(), pc, x, {==}, hv), Le.with.same(vs, Ma.Code(), 0, x, La.fits.some(vs, Ma.Code(), full, {==})), some(vs, Ma.PD(), Ma.Code(), x, {==}, La.fits.some(vs, Ma.PD(), full, {==})),
        some(vs, Ma.PE(), Ma.Code(), x, {==}, La.fits.some(vs, Ma.PE(), full, {==})), setx(Ma.PA(), Ek(1), H2(), Me.With(U32, vs, Ma.Code(), 0, x), v, xs, u, q))

# LEMMA
def worded(+pc: U32, +v: Mm.Buffers, +vs: Vs(), +xs: Vs(), +u: Mm.Buffers, +full: La.Fits(vs), +hv: La.V(vs, Ma.Pc(), pc), +run: Gt.Runs(Ks.Turn.head(), 0, 0, vs, v, xs, u)) -> Worded(pc, v, xs):
  worded1(pc, v, xs, u, vs, full, hv, setx(Ma.Code(), E1(), H1(), vs, v, xs, u, run))

# The value of the jump
# ---------------------

# y values from the word b on, in a function at f that takes n words
def Given(+top: Nat, +v: Mm.Buffers, +f: U32, +b: U32, +y: U32) -> Data:
  Hp.Ex(U32, n => Gc.And({Me.Read(v, 3, f) == Some{n} : Mu()}, Gc.And(Gc.Le(Nat.add(U32.to_nat(y), U32.to_nat(b)), U32.to_nat(n)), Gc.Le(U32.to_nat(n), top))))

def word.eq(+v: Mm.Buffers, +j: U32, +x: U32, +y: U32, +a: {Me.Read(v, 3, j) == Some{x} : Mu()}, +b: {Me.Read(v, 3, j) == Some{y} : Mu()}) -> {x == y : U32}:
  K.some.inj(U32, x, y, Equal.trans(Mu(), Some{x}, Me.Read(v, 3, j), Some{y}, Equal.sym(Mu(), Me.Read(v, 3, j), Some{x}, a), b))

# a goto_one, which found p at its function f
def goto.at(+top: Nat, +v: Mm.Buffers, +f: U32, +k: U32, +p: U32, +n: U32, +ek: {U32.is_eq(U32.and(k, 255), 66) == True{} : Bool}, +em: {Ai.Many(k) == 1n : Nat}, +r: {Me.Read(v, 3, f) == Some{p} : Mu()}, t: Ai.Takes(v, k, p, n), +a: Gc.Le(Nat.add(Ai.Many(k), U32.to_nat(Ai.First(k))), U32.to_nat(n)), +b: Gc.Le(U32.to_nat(n), top)) -> Given(top, v, f, Ai.First(k), 1):
  match t:
    case Inl{Tuple{_, +e}}:
      (n, ((%Equal.sym(U32, n, p, e) : {Me.Read(v, 3, f) == Some{_} : Mu()}; r), ((%em : Gc.Le(Nat.add(_, U32.to_nat(Ai.First(k))), U32.to_nat(n)); a), b)))
    case Inr{Tuple{+no, _}}:
      K.ff(Given(top, v, f, Ai.First(k), 1), Equal.trans(Bool, False{}, U32.is_eq(U32.and(k, 255), 66), True{}, Equal.sym(Bool, U32.is_eq(U32.and(k, 255), 66), False{}, no), ek))

# one that names its function p
def jump.at(+top: Nat, +v: Mm.Buffers, +k: U32, +p: U32, +n: U32, +y: U32, +ek: {U32.is_eq(U32.and(k, 255), 66) == False{} : Bool}, +em: {Ai.Many(k) == U32.to_nat(y) : Nat}, t: Ai.Takes(v, k, p, n), +a: Gc.Le(Nat.add(Ai.Many(k), U32.to_nat(Ai.First(k))), U32.to_nat(n)), +b: Gc.Le(U32.to_nat(n), top)) -> Given(top, v, p, Ai.First(k), y):
  match t:
    case Inl{Tuple{+no, _}}:
      K.ff(Given(top, v, p, Ai.First(k), y), Equal.trans(Bool, False{}, U32.is_eq(U32.and(k, 255), 66), True{}, Equal.sym(Bool, U32.is_eq(U32.and(k, 255), 66), False{}, ek), no))
    case Inr{Tuple{_, +r}}:
      (n, (r, ((%em : Gc.Le(Nat.add(_, U32.to_nat(Ai.First(k))), U32.to_nat(n)); a), b)))

# Numbers
# -------

def twice(+y: Nat, +b: Nat, +n: Nat, +f: Nat, +h0: Li.Le(Nat.add(y, b), n)) -> Li.Le(Nat.add(Nat.double(y), Nat.double(Nat.add(f, b))), Nat.double(Nat.add(f, n))):
  %Li.ev.ex(Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.d{Li.E.a{Li.E.v{3n}, Li.E.v{1n}}}}, [y, b, n, f]) : Li.Le(_, Nat.double(Nat.add(f, n)))
  %Li.ev.ex(Li.E.d{Li.E.a{Li.E.v{3n}, Li.E.v{2n}}}, [y, b, n, f]) : Li.Le(Li.ev(Li.E.ex(Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.d{Li.E.a{Li.E.v{3n}, Li.E.v{1n}}}}), [y, b, n, f]), _)
  Li.lin([y, b, n, f], [Li.Hy{2n, Li.E.ex(Li.E.a{Li.E.v{0n}, Li.E.v{1n}}), Li.E.ex(Li.E.v{2n})}], Li.E.ex(Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.d{Li.E.a{Li.E.v{3n}, Li.E.v{1n}}}}), Li.E.ex(Li.E.d{Li.E.a{Li.E.v{3n}, Li.E.v{2n}}}), {==}, ((%Equal.sym(Nat, Li.ev(Li.E.ex(Li.E.a{Li.E.v{0n}, Li.E.v{1n}}), [y, b, n, f]), Nat.add(y, b), Li.ev.ex(Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, [y, b, n, f])) : Li.Le(_, Li.ev(Li.E.ex(Li.E.v{2n}), [y, b, n, f])); %Equal.sym(Nat, Li.ev(Li.E.ex(Li.E.v{2n}), [y, b, n, f]), n, Li.ev.ex(Li.E.v{2n}, [y, b, n, f])) : Li.Le(Nat.add(y, b), _); h0), {==}))

def over(+y: Nat, +b: Nat, +n: Nat, +t: Nat, +f: Nat, +h: Nat, +h0: Li.Le(Nat.add(y, b), n), +h1: Li.Le(n, t), +h2: Li.Le(Nat.add(t, f), h)) -> Li.Le(Nat.add(Nat.double(y), Nat.double(Nat.add(f, b))), Nat.double(h)):
  %Li.ev.ex(Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.d{Li.E.a{Li.E.v{4n}, Li.E.v{1n}}}}, [y, b, n, t, f, h]) : Li.Le(_, Nat.double(h))
  %Li.ev.ex(Li.E.d{Li.E.v{5n}}, [y, b, n, t, f, h]) : Li.Le(Li.ev(Li.E.ex(Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.d{Li.E.a{Li.E.v{4n}, Li.E.v{1n}}}}), [y, b, n, t, f, h]), _)
  Li.lin([y, b, n, t, f, h], [Li.Hy{2n, Li.E.ex(Li.E.a{Li.E.v{0n}, Li.E.v{1n}}), Li.E.ex(Li.E.v{2n})}, Li.Hy{2n, Li.E.ex(Li.E.v{2n}), Li.E.ex(Li.E.v{3n})}, Li.Hy{2n, Li.E.ex(Li.E.a{Li.E.v{3n}, Li.E.v{4n}}), Li.E.ex(Li.E.v{5n})}], Li.E.ex(Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.d{Li.E.a{Li.E.v{4n}, Li.E.v{1n}}}}), Li.E.ex(Li.E.d{Li.E.v{5n}}), {==}, ((%Equal.sym(Nat, Li.ev(Li.E.ex(Li.E.a{Li.E.v{0n}, Li.E.v{1n}}), [y, b, n, t, f, h]), Nat.add(y, b), Li.ev.ex(Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, [y, b, n, t, f, h])) : Li.Le(_, Li.ev(Li.E.ex(Li.E.v{2n}), [y, b, n, t, f, h])); %Equal.sym(Nat, Li.ev(Li.E.ex(Li.E.v{2n}), [y, b, n, t, f, h]), n, Li.ev.ex(Li.E.v{2n}, [y, b, n, t, f, h])) : Li.Le(Nat.add(y, b), _); h0), ((%Equal.sym(Nat, Li.ev(Li.E.ex(Li.E.v{2n}), [y, b, n, t, f, h]), n, Li.ev.ex(Li.E.v{2n}, [y, b, n, t, f, h])) : Li.Le(_, Li.ev(Li.E.ex(Li.E.v{3n}), [y, b, n, t, f, h])); %Equal.sym(Nat, Li.ev(Li.E.ex(Li.E.v{3n}), [y, b, n, t, f, h]), t, Li.ev.ex(Li.E.v{3n}, [y, b, n, t, f, h])) : Li.Le(n, _); h1), ((%Equal.sym(Nat, Li.ev(Li.E.ex(Li.E.a{Li.E.v{3n}, Li.E.v{4n}}), [y, b, n, t, f, h]), Nat.add(t, f), Li.ev.ex(Li.E.a{Li.E.v{3n}, Li.E.v{4n}}, [y, b, n, t, f, h])) : Li.Le(_, Li.ev(Li.E.ex(Li.E.v{5n}), [y, b, n, t, f, h])); %Equal.sym(Nat, Li.ev(Li.E.ex(Li.E.v{5n}), [y, b, n, t, f, h]), h, Li.ev.ex(Li.E.v{5n}, [y, b, n, t, f, h])) : Li.Le(Nat.add(t, f), _); h2), {==}))))

def low(+f: Nat, +b: Nat, +h0: Li.Le(64n, f)) -> Li.Le(64n, Nat.double(Nat.add(f, b))):
  %Li.ev.ex(Li.E.k{64n}, [f, b]) : Li.Le(_, Nat.double(Nat.add(f, b)))
  %Li.ev.ex(Li.E.d{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, [f, b]) : Li.Le(Li.ev(Li.E.ex(Li.E.k{64n}), [f, b]), _)
  Li.lin([f, b], [Li.Hy{1n, Li.E.ex(Li.E.k{64n}), Li.E.ex(Li.E.v{0n})}], Li.E.ex(Li.E.k{64n}), Li.E.ex(Li.E.d{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}), {==}, ((%Equal.sym(Nat, Li.ev(Li.E.ex(Li.E.k{64n}), [f, b]), 64n, Li.ev.ex(Li.E.k{64n}, [f, b])) : Li.Le(_, Li.ev(Li.E.ex(Li.E.v{0n}), [f, b])); %Equal.sym(Nat, Li.ev(Li.E.ex(Li.E.v{0n}), [f, b]), f, Li.ev.ex(Li.E.v{0n}, [f, b])) : Li.Le(64n, _); h0), {==}))

def fle(+t: Nat, +f: Nat, +h: Nat, +h0: Li.Le(Nat.add(t, f), h)) -> Li.Le(f, Nat.add(128n, Nat.double(h))):
  %Li.ev.ex(Li.E.v{1n}, [t, f, h]) : Li.Le(_, Nat.add(128n, Nat.double(h)))
  %Li.ev.ex(Li.E.a{Li.E.k{128n}, Li.E.d{Li.E.v{2n}}}, [t, f, h]) : Li.Le(Li.ev(Li.E.ex(Li.E.v{1n}), [t, f, h]), _)
  Li.lin([t, f, h], [Li.Hy{1n, Li.E.ex(Li.E.a{Li.E.v{0n}, Li.E.v{1n}}), Li.E.ex(Li.E.v{2n})}], Li.E.ex(Li.E.v{1n}), Li.E.ex(Li.E.a{Li.E.k{128n}, Li.E.d{Li.E.v{2n}}}), {==}, ((%Equal.sym(Nat, Li.ev(Li.E.ex(Li.E.a{Li.E.v{0n}, Li.E.v{1n}}), [t, f, h]), Nat.add(t, f), Li.ev.ex(Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, [t, f, h])) : Li.Le(_, Li.ev(Li.E.ex(Li.E.v{2n}), [t, f, h])); %Equal.sym(Nat, Li.ev(Li.E.ex(Li.E.v{2n}), [t, f, h]), h, Li.ev.ex(Li.E.v{2n}, [t, f, h])) : Li.Le(Nat.add(t, f), _); h0), {==}))

# where the value goes
def spot(+f: Nat, +a: U32, +b: U32, +e: {a == Gr.U(f) : U32}) -> {Me.Bin.eval(Sh.Bin.shl{}, U32.add(a, b), 1) == Some{Gr.U(Nat.double(Nat.add(f, U32.to_nat(b))))} : Mu()}:
  %Equal.sym(U32, a, Gr.U(f), e) : {Me.Bin.eval(Sh.Bin.shl{}, U32.add(_, b), 1) == Some{Gr.U(Nat.double(Nat.add(f, U32.to_nat(b))))} : Mu()}
  Equal.cong(U32, Mu(), x => Some{x}, O.Left(U32.add(Gr.U(f), b), 1n), Gr.U(Nat.double(Nat.add(f, U32.to_nat(b)))), Equal.trans(U32, O.Left(U32.add(Gr.U(f), b), 1n), O.Left(Gr.U(Nat.add(f, U32.to_nat(b))), 1n), Gr.U(Nat.double(Nat.add(f, U32.to_nat(b)))),
    Equal.cong(U32, U32, x => O.Left(x, 1n), U32.add(Gr.U(f), b), Gr.U(Nat.add(f, U32.to_nat(b))), Equal.trans(U32, U32.add(Gr.U(f), b), U32.add(Gr.U(f), Gr.U(U32.to_nat(b))), Gr.U(Nat.add(f, U32.to_nat(b))), Equal.cong(U32, U32, x => U32.add(Gr.U(f), x), b, Gr.U(U32.to_nat(b)), Bu.to.u(b)), Ep.link(f, U32.to_nat(b)))),
    Fn.left(1n, Nat.add(f, U32.to_nat(b)))))

# the frame of a call at the depth 1
def frame(+two: Nat, +top: Nat, +bank: Bool, +e: {two == Nat.double(top) : Nat}) -> Gc.And(Gc.Le(64n, Fr.Fp(1n, top, bank)), Gc.Le(Nat.add(top, Fr.Fp(1n, top, bank)), Ln.Halves(two))):
  As.framed(bank, top, two, top, e, K.le.refl(top))

def links(+two: Nat, +a: Nat, +h: Gc.Le(a, Nat.double(Ln.Halves(two)))) -> Gc.Le(a, Sl.Slice.links(two)):
  %Ln.halves(two) : Gc.Le(a, _)
  h

def number(+two: Nat, +top: Nat, +f: Nat, +sm: Sw.Small(two), +h: Gc.Le(Nat.add(top, f), Ln.Halves(two))) -> {U32.to_nat(Gr.U(f)) == f : Nat}:
  En2.number(f, Nm.fits.le(Nu.n32(), f, Sl.Slice.size(two), (%Ln.halves(two) : Gc.Le(f, Nat.add(128n, _)); fle(top, f, Ln.Halves(two), h)), Ln.fits(two, sm)))

def one.two(+two: Nat, +z: Me.St, +i: Nat, +y: U32, +hm: L.Var(z, Ma.Many.var(), y), +l: Gc.Le(Nat.add(Nat.double(U32.to_nat(y)), i), Sl.Slice.links(two)), h: Gc.Alt({y == 1 : U32}, {y == 2 : U32})) ->
  Gc.Alt(Gc.And(L.Var(z, Ma.Many.var(), 1), Gc.Le(2n+i, Sl.Slice.links(two))), Gc.And(L.Var(z, Ma.Many.var(), 2), Gc.Le(4n+i, Sl.Slice.links(two)))):
  match h:
    case Inl{+e}:
      Inl{((%e : L.Var(z, Ma.Many.var(), _); hm), (%e : Gc.Le(Nat.add(Nat.double(U32.to_nat(_)), i), Sl.Slice.links(two)); l))}
    case Inr{+e}:
      Inr{((%e : L.Var(z, Ma.Many.var(), _); hm), (%e : Gc.Le(Nat.add(Nat.double(U32.to_nat(_)), i), Sl.Slice.links(two)); l))}

def jumped.if(+x: U32, +n: U32, +e: {U32.is_eq(x, n) == True{} : Bool}, +f: {U32.is_lt(n, 6) == False{} : Bool}) -> {U32.is_lt(x, 6) == False{} : Bool}:
  %Equal.sym(U32, x, n, Nq.eq.of(x, n, e)) : {U32.is_lt(_, 6) == False{} : Bool}
  f

# one of the three jumps is no test
def springs.far(+c: U32, h: Sp.Springs(c)) -> {U32.is_lt(U32.and(c, 127), 6) == False{} : Bool}:
  match h:
    case Inl{+e}:
      %Equal.sym(U32, c, 66, Nq.eq.of(c, 66, e)) : {U32.is_lt(U32.and(_, 127), 6) == False{} : Bool}
      {==}
    case Inr{Inl{+e}}:
      jumped.if(U32.and(c, 127), 63, e, {==})
    case Inr{Inr{+e}}:
      jumped.if(U32.and(c, 127), 64, e, {==})

def untested(+z: Me.St, +c: U32, +hc: L.Var(z, Ma.Code(), c), h: Sp.Springs(c)) -> Lc.Untested(z):
  (c, (hc, springs.far(c, h)))

# LEMMA. z: behind the operation of the jump, which is none of the tests. Its value goes to the frame a, which is now that of the lane (To and Fp)
def slot(+two: Nat, +top: Nat, +bank: Bool, +z: Me.St, +a: U32, +b: U32, +y: U32, +f: U32, +e: {two == Nat.double(top) : Nat}, +sm: Sw.Small(two), +ea: {a == Gr.U(Fr.Fp(1n, top, bank)) : U32}, +ht: L.Var(z, Ma.To(), a), +hf: L.Var(z, Ma.Fp(), a), +hb: L.Var(z, Ma.PD(), b), +hy: L.Var(z, Ma.Many.var(), y), +hk: L.Var(z, G.KF(), f),
  +h12: Gc.Alt({y == 1 : U32}, {y == 2 : U32}), +jd: Lc.Untested(z), g: Given(top, C.St.bs(z), f, b, y)) -> Lc.Slot(two, z):
  match g:
    case Tuple{+n, Tuple{+r, Tuple{+l1, +l2}}}:
      +fn = Fr.Fp(1n, top, bank)
      +w = {frame(two, top, bank, e) : Gc.And(Gc.Le(64n, fn), Gc.Le(Nat.add(top, fn), Ln.Halves(two)))}
      +w1 = {K.p2.fst(Gc.Le(64n, fn), Gc.Le(Nat.add(top, fn), Ln.Halves(two)), w) : Gc.Le(64n, fn)}
      +w2 = {K.p2.snd(Gc.Le(64n, fn), Gc.Le(Nat.add(top, fn), Ln.Halves(two)), w) : Gc.Le(Nat.add(top, fn), Ln.Halves(two))}
      +i = Nat.double(Nat.add(fn, U32.to_nat(b)))
      +en = {%Equal.sym(U32, a, Gr.U(fn), ea) : {U32.to_nat(_) == fn : Nat}; number(two, top, fn, sm, w2) : {U32.to_nat(a) == fn : Nat}}
      (jd, (a, (b, (i, ((ht, hb), (spot(fn, a, b, ea), (low(fn, U32.to_nat(b), w1), (one.two(two, z, i, y, hy, links(two, Nat.add(Nat.double(U32.to_nat(y)), i), over(U32.to_nat(y), U32.to_nat(b), U32.to_nat(n), top, fn, Ln.Halves(two), l1, l2, w2)), h12),
        (f, (a, (n, (y, ((hk, hf), ((r, hy), (%Equal.sym(Nat, U32.to_nat(a), fn, en) : Gc.Le(Nat.add(Nat.double(U32.to_nat(y)), i), Nat.double(Nat.add(_, U32.to_nat(n)))); twice(U32.to_nat(y), U32.to_nat(b), U32.to_nat(n), fn, l1))))))))))))))))

# A late value
# ------------

# what Late of ../../Machine/group.bend reads, and no step between the head of the turn and it sets
def Reads() -> Vs():
  [G.Rel(), G.Base(), G.Fc(), G.Ready(), G.Phase(), Ma.Fp()]

def Same(js: Vs(), +y: Me.St, +x: Me.St) -> Data:
  match js:
    case Nil{}:
      Unit
    case Con{+i, +rest}:
      Gc.And({Me.At(U32, C.St.vs(y), i, 0) == Me.At(U32, C.St.vs(x), i, 0) : Mu()}, Same(rest, y, x))

# LAW, open, of the owner of the kind lates: when a late value may be there (1), the search for it comes to its end, from each state y of the turn that has the memory of x
def Runs.law() -> Type:
  @+h: L.Here -> @+x: Me.St -> @+y: Me.St -> M.Right(L.Here.t(h)) -> Lc.Bound(h) -> L.Works(h, x) -> L.Var(x, G.Late.var(), 1) -> Tl.Long(y) -> {C.St.bs(y) == C.St.bs(x) : Mm.Buffers} -> Same(Reads(), y, x) -> Hp.Ex(Me.St, z => {L.Does(G.Late(), L.Here.n(h), y) == Some{z} : Maybe<&2, Me.St>})
