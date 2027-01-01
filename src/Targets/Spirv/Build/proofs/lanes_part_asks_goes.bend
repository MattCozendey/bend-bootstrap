# LAW Asks.law
# ============
#
# Of ./lanes_done_parts.bend: the way up to the question for an input. At the start of Turn.out the next turn is that question. Behind the question 3 there is a jump to that start before it.

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nms
import ../../Link/proofs/block.bend as Bb
import ../../Link/proofs/buffers.bend as Bf
import ../../Link/proofs/rel.bend as Lr
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/host/low.bend as Lof
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ./lanes_boots.bend as B
import ./lanes_done_input.bend as Di
import ./lanes_done_parts.bend as Dp
import ./lanes_done_way.bend as Dw
import ./lanes_now.bend as N
import ./lanes_part_ask.bend as Pa
import ./lanes_part_asks.bend as Pq
import ./lanes_part_calm.bend as Cm
import ./lanes_part_grow.bend as Pg
import ./lanes_part_host.bend as Ph
import ./lanes_part_step.bend as Ps
import ./lanes_state.bend as S
import ./lanes_turn_reads.bend as Re
import ./lanes_x2.bend as X

def MB() -> Data:
  Maybe<&2, Mm.Buffer>

def MS() -> Data:
  Maybe<&2, Mm.Buffers>

def Bs() -> Data:
  List<&2, Word(8n)>

def Goal(+z: X.Fixed, +f: Maybe<&2, Fl.Val>, +b: Bool, +e: S.Cpu, +u: Mm.Buffers) -> Type:
  Dp.Asks.goal(z, f, e, u)

# The answer
# ----------

def buffer.of(+v: Mm.Buffers, +n: U32, h: Sigma<&2, &2, Mm.Buffer, c => K.P2({Mm.Buffers.at(v, 1) == Some{c} : MB()}, {n == Mm.Buffer.size(c) : U32})>) -> Hp.Ex(Mm.Buffer, b => {Mm.Buffers.at(v, 1) == Some{b} : MB()}):
  (+c, (e, _)) = h
  (c, e)

def buffer(+v: Mm.Buffers, h: Ps.Exact(v)) -> Hp.Ex(Mm.Buffer, b => {Mm.Buffers.at(v, 1) == Some{b} : MB()}):
  ((+p, (_, (_, s))), _) = h
  +n = U32.mul(p, 16384)
  buffer.of(v, n, Di.buffer.of(Mm.Buffers.at(v, 1), v, n, {==}, s))

def put(+v: Mm.Buffers, +x: Bs(), +fx: {Sv.Spirv.input.fits(Dp.Len(x)) == True{} : Bool}, +l: Lof.Lows(Pa.Three(), v, Pa.Ask(v)), +k: Lof.Lows([Lof.Low{4, U32.from_nat(Dp.Len(x))}], Pa.Ask(v), Ph.asks(Pa.Ask(v), x)), b: Hp.Ex(Mm.Buffer, b => {Mm.Buffers.at(v, 1) == Some{b} : MB()})) -> {Sv.Spirv.put(Pa.Ask(v), 0, 0, x) == Some{Ph.asks(Pa.Ask(v), x)} : MS()}:
  (+c, +e) = b
  +u = Pa.Ask(v)
  +w = Ph.asks(u, x)
  Ph.put.at(U32.is_lt(0, U32.from_nat(Dp.Len(x))), u, x, c, Equal.trans(MB(), Mm.Buffers.at(w, 1), Mm.Buffers.at(u, 1), Some{c}, Bf.low([Lof.Low{4, U32.from_nat(Dp.Len(x))}], u, w, 1, {==}, k), Equal.trans(MB(), Mm.Buffers.at(u, 1), Mm.Buffers.at(v, 1), Some{c}, Bf.low(Pa.Three(), v, u, 1, {==}, l), e)), fx, {==})

def four(+v: Mm.Buffers, +x: Bs(), q: Gc.And(Lof.Lows(Pa.Three(), v, Pa.Ask(v)), Lof.Big(Pa.Ask(v)))) -> Lof.Lows([Lof.Low{4, U32.from_nat(Dp.Len(x))}], Pa.Ask(v), Ph.asks(Pa.Ask(v), x)):
  (_, +b) = q
  (Ph.asks(Pa.Ask(v), x), ({==}, (Lof.wrote(Pa.Ask(v), 4, U32.from_nat(Dp.Len(x)), b, {==}), {==})))

def told.at(+z: X.Fixed, +f: Maybe<&2, Fl.Val>, +d: S.Cpu, +v: Mm.Buffers, +x: Bs(), +fx: {Sv.Spirv.input.fits(Dp.Len(x)) == True{} : Bool}, +r: Dp.Rests(z, f, 1n, d, v), m: Gc.And(Pg.Move(N.Prog.two(X.Fixed.g(z)), v, Pa.Given(v, U32.from_nat(Dp.Len(x)))), S.Control.is(Pa.Given(v, U32.from_nat(Dp.Len(x))), 4, U32.from_nat(Dp.Len(x))))) ->
  Dp.Told(z, f, x, d, Pa.Given(v, U32.from_nat(Dp.Len(x)))):
  (a, c) = m
  ((fx, c), Cm.rests(z, f, 1n, d, v, Pa.Given(v, U32.from_nat(Dp.Len(x))), a, r))

def told(+z: X.Fixed, +f: Maybe<&2, Fl.Val>, +d: S.Cpu, +v: Mm.Buffers, +x: Bs(), +fx: {Sv.Spirv.input.fits(Dp.Len(x)) == True{} : Bool}, +r: Dp.Rests(z, f, 1n, d, v), +q: Gc.And(Lof.Lows(Pa.Three(), v, Pa.Ask(v)), Lof.Big(Pa.Ask(v))), s: Pq.Still(N.Prog.two(X.Fixed.g(z)), v)) ->
  Hp.Ex(Mm.Buffers, w => Gc.And({Sv.Spirv.put(Pa.Ask(v), 0, 0, x) == Some{w} : MS()}, Dp.Told(z, f, x, d, B.Served(w)))):
  ((o, h), ((a, c), +b)) = s
  (Ph.asks(Pa.Ask(v), x), (put(v, x, fx, K.p2.fst(Lof.Lows(Pa.Three(), v, Pa.Ask(v)), Lof.Big(Pa.Ask(v)), q), four(v, x, q), buffer(v, b)),
    told.at(z, f, d, v, x, fx, r, Pa.move(N.Prog.two(X.Fixed.g(z)), v, U32.from_nat(Dp.Len(x)), h, Ps.exact(v, b), o, a, c, q))))

def goal(+z: X.Fixed, +f: Maybe<&2, Fl.Val>, +d: S.Cpu, +v: Mm.Buffers, +r: Dp.Rests(z, f, 1n, d, v), +q: Gc.And(Lof.Lows(Pa.Three(), v, Pa.Ask(v)), Lof.Big(Pa.Ask(v))), +s: Pq.Still(N.Prog.two(X.Fixed.g(z)), v), a: Gc.And(S.Control.is(Pa.Ask(v), 0, 1), B.Asked(Pa.Ask(v), 0, 0))) -> Dp.Asks.goal(z, f, d, Pa.Ask(v)):
  (a, +x => +fx => told(z, f, d, v, x, fx, r, q, s))

# The turn
# --------

def two.fits(+two: Nat, +v: Mm.Buffers, o: Pg.One(two, v)) -> Re.Fits(two):
  (_, +f) = o
  +m = Nat.mul(31n, two)
  Nm.fits.le(Nms.n32(), two, Sl.Slice.size(two), K.le.trans(two, Nat.add(two, m), Nat.add(256n, Nat.add(two, m)), K.le.add(two, m), K.le.right(256n, Nat.add(two, m))), Nm.fits.more(Nms.n30(), 2n, Sl.Slice.size(two), f))

def goes.on(+z: X.Fixed, +f: Maybe<&2, Fl.Val>, +d: S.Cpu, +v: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +c: {d == S.Cpu{pc, fp, alt, 0, 4294967295} : S.Cpu}, +b: Ps.Exact(v), +a: Gc.And(S.Control.is(Pa.Ask(v), 0, 1), B.Asked(Pa.Ask(v), 0, 0)), +r: Dp.Rests(z, f, 1n, Pq.Next(d), v), +q: Gc.And(Lof.Lows(Pa.Three(), v, Pa.Ask(v)), Lof.Big(Pa.Ask(v))), +s: Pq.Still(N.Prog.two(X.Fixed.g(z)), v),
  t: Gc.And(Ps.Turn(Dw.Part.of(z, False{}, False{}), False{}, S.Cpu{pc, fp, alt, 0, 4294967295}, v, S.Cpu{U32.add(pc, 4), fp, alt, 0, 4294967295}, Pa.Ask(v)), Ps.Bare.at(S.Cpu{pc, fp, alt, 0, 4294967295}, v))) ->
  Ps.Goes(+y => +e => +u => Goal(z, f, y, e, u), Dw.Part.of(z, False{}, False{}), False{}, d, v):
  (+t1, +ba) = t
  +e = Equal.sym(S.Cpu, d, S.Cpu{pc, fp, alt, 0, 4294967295}, c)
  (Pq.Next(d), (Pa.Ask(v), (((%e : Ps.Turn(Dw.Part.of(z, False{}, False{}), False{}, _, v, Pq.Next(_), Pa.Ask(v)); t1), (b, (%e : Ps.Bare.at(_, v); ba))), goal(z, f, Pq.Next(d), v, r, q, s, a))))

def goes.two(+z: X.Fixed, +f: Maybe<&2, Fl.Val>, +d: S.Cpu, +v: Mm.Buffers, +r: Dp.Rests(z, f, 1n, Pq.Next(d), v), +n: Lr.Nums, +pc: U32, +fp: U32, +alt: U32, +kc: U32, +c: {d == S.Cpu{pc, fp, alt, 0, 4294967295} : S.Cpu}, +bl: Bb.Block(Con{Pq.Put(), Dp.Turn.code(1n)}, n, v, pc, kc), +s: Pq.Still(N.Prog.two(X.Fixed.g(z)), v), s0: Pq.Still(N.Prog.two(X.Fixed.g(z)), v)) ->
  Ps.Goes(+y => +e => +u => Goal(z, f, y, e, u), Dw.Part.of(z, False{}, False{}), False{}, d, v):
  ((+o, +h), ((+a, _), +b)) = s0
  +q = {Pa.three(v, h) : Gc.And(Lof.Lows(Pa.Three(), v, Pa.Ask(v)), Lof.Big(Pa.Ask(v)))}
  +as = {Pa.asked(v, h) : Gc.And(S.Control.is(Pa.Ask(v), 0, 1), B.Asked(Pa.Ask(v), 0, 0))}
  goes.on(z, f, d, v, pc, fp, alt, c, b, as, r, q, s, Pq.host(Dw.Part.of(z, False{}, False{}), False{}, n, pc, fp, alt, 4294967295, kc, v, two.fits(N.Prog.two(X.Fixed.g(z)), v, o), a, h, bl, Unit{}, K.p2.fst(S.Control.is(Pa.Ask(v), 0, 1), B.Asked(Pa.Ask(v), 0, 0), as), q, Unit{}))

def goes.at(+z: X.Fixed, +f: Maybe<&2, Fl.Val>, +d: S.Cpu, +v: Mm.Buffers, +r: Dp.Rests(z, f, 1n, Pq.Next(d), v), fr: Pq.Front(d, v), +s: Pq.Still(N.Prog.two(X.Fixed.g(z)), v)) -> Ps.Goes(+y => +e => +u => Goal(z, f, y, e, u), Dw.Part.of(z, False{}, False{}), False{}, d, v):
  (+n, (+pc, (+fp, (+alt, (+kc, (+c, +b)))))) = fr
  goes.two(z, f, d, v, r, n, pc, fp, alt, kc, c, b, s, s)

# LEMMA
def goes(+z: X.Fixed, +f: Maybe<&2, Fl.Val>, +d: S.Cpu, +v: Mm.Buffers, +r: Dp.Rests(z, f, 0n, d, v)) -> Ps.Goes(+y => +e => +u => Goal(z, f, y, e, u), Dw.Part.of(z, False{}, False{}), False{}, d, v):
  goes.at(z, f, d, v, Pq.rests.next(z, f, d, v, r), Pq.rests.front(z, f, d, v, r), Pq.rests.still(z, f, 0n, d, v, r))
