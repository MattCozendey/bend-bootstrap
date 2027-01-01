# The lane on its way, between two steps
# ======================================
#
# For Done.law. m: the buffers of the way, u: the real ones. Inv is what holds of both before each dispatch: Bond of ./lanes_done_near.bend, and what the way needs for the next step (Ground, Stage). LEMMA turned: a turn on the way is one of the real lane, and all of it holds again.

import Base
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nat.bend as Ng
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../tuning.bend as Tun
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/host/low.bend as Lo
import ../../Machine/proofs/host/rule.bend as Ru
import ../../Machine/proofs/like_same.bend as Sa
import ../../Machine/proofs/may_first.bend as Fi
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_boots.bend as B
import ./lanes_boots_act.bend as Ac
import ./lanes_block.bend as Bl
import ./lanes_track.bend as Tr
import ./lanes_says.bend as Sy
import ./lanes_ways.bend as Wy
import ./lane_group.bend as Lg
import ./lanes_solo.bend as So
import ./lanes_solo_turn.bend as Ot
import ./lanes_sees.bend as Se
import ./lanes_done_like.bend as Dl
import ./lanes_done_near.bend as Ne
import ./lanes_done_turn.bend as Du
import ./lanes_done_turned.bend as Td
import ./lanes_done_parts.bend as Dp

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

# What holds of the way alone
# ---------------------------

def Ground(+m: Mm.Buffers) -> Data:
  Gc.And(Lo.Big(m), Gc.And(Hp.Ex(U32, p => N.Pages.are(m, 1, p)), Gc.And(Hp.Ex(U32, p => N.Pages.are(m, 2, p)), Gc.And(W.In(m, 2, 0), {Me.Read(m, 1, 128) == Some{0} : Mu()}))))

def ground.big(+m: Mm.Buffers, h: Ground(m)) -> Lo.Big(m):
  (b, _) = h
  b

# the way asks for pages of the memory or of the arrays
def Question(+m: Mm.Buffers) -> Data:
  Hp.Ex(U32, a => Gc.And(S.Control.is(m, 3, a), Gc.Alt({a == 1 : U32}, {a == 2 : U32})))

def Grows(+q: U32, +m: Mm.Buffers) -> Data:
  Gc.Alt({U32.is_eq(q, 4) == False{} : Bool}, Question(m))

# the status and the counts. keep, last: as in Bond
def Stage(keep: Bool, last: Bool, +m: Mm.Buffers) -> Data:
  match keep last:
    case True{} False{}:
      Gc.And(Dp.Both(m), Hp.Ex(U32, q => Gc.And(S.Control.is(m, 0, q), Grows(q, m))))
    case True{} True{}:
      S.Control.is(m, 0, 0)
    case False{} True{}:
      Empty
    case False{} False{}:
      Gc.And(Dp.Both(m), S.Control.is(m, 0, 0))

def Inv(+two: Nat, +b: U32, +keep: Bool, +last: Bool, +m: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Ground(m), Stage(keep, last, m)), Ne.Bond(two, b, keep, last, m, u))

# The two words of the start
# --------------------------

def lacks.no(+m: Mm.Buffers, +i: U32, h: W.In(m, 1, i), l: Sy.Lacks(W.Size(m, 1), U32.to_nat(i))) -> Empty:
  (+n, g) = h
  (+e, +a) = g
  +lt = {(%Ng.lt.to(i, n) : Yes(_); K.and.r(U32.is_lt(i, 1073741824), U32.is_lt(i, n), a)) : Yes(Nat.is_lt(U32.to_nat(i), U32.to_nat(n)))}
  K.ft(Empty, Equal.trans(Bool, True{}, Nat.is_eq(U32.to_nat(i), U32.to_nat(i)), False{}, Equal.sym(Bool, Nat.is_eq(U32.to_nat(i), U32.to_nat(i)), True{}, K.eq.refl(U32.to_nat(i))),
    K.lt.ne(U32.to_nat(i), U32.to_nat(i), K.lt.le.lt(U32.to_nat(i), U32.to_nat(n), U32.to_nat(i), lt, (%e : Sy.Lacks(_, U32.to_nat(i)); l)))))

def half.at(+m: Mm.Buffers, +m2: Mm.Buffers, +i: U32, h: W.In(m, 1, i), a: Gc.Alt(Sy.Lacks(W.Size(m, 1), U32.to_nat(i)), {Me.Read(m2, 1, i) == Me.Read(m, 1, i) : Mu()})) -> {Me.Read(m2, 1, i) == Me.Read(m, 1, i) : Mu()}:
  match a:
    case Inl{l}:
      Empty.absurd({Me.Read(m2, 1, i) == Me.Read(m, 1, i) : Mu()}, lacks.no(m, i, h, l))
    case Inr{e}:
      e

def watch.same(+m: Mm.Buffers, +m2: Mm.Buffers, h: W.In(m, 1, 128), p: Sy.Places.same(Dp.Two(Tun.layout()), m, m2)) -> {Me.Read(m2, 1, 128) == Me.Read(m, 1, 128) : Mu()}:
  ((_, (a, _)), _) = p
  half.at(m, m2, 128, h, a)

def spare.same(+m: Mm.Buffers, +m2: Mm.Buffers, h: W.In(m, 1, 2046), p: Sy.Places.same(Dp.Two(Tun.layout()), m, m2)) -> {Me.Read(m2, 1, 2046) == Me.Read(m, 1, 2046) : Mu()}:
  (_, ((_, (a, _)), _)) = p
  half.at(m, m2, 2046, h, a)

def Base() -> U32:
  G.Start.bytes()

def Runs(+vs: B.Vars(), +v: Mm.Buffers, +ws: B.Vars(), +w: Mm.Buffers) -> Data:
  Td.Runs(vs, v, ws, w)

def ground.turn(+m: Mm.Buffers, +m2: Mm.Buffers, sz: Du.Sizes(m, m2), p: Sy.Places.same(Dp.Two(Tun.layout()), m, m2), h: Ground(m)) -> Ground(m2):
  (+s0, (+s1, +s2)) = sz
  ((+n, (+en, +ln)), ((+p1, (+l1, +e1)), ((+p2, (+l2, +e2)), (+a, +w)))) = h
  ((n, (Equal.trans(Mu(), W.Size(m2, 0), W.Size(m, 0), Some{n}, s0, en), ln)), ((p1, (l1, Equal.trans(Mu(), W.Size(m2, 1), W.Size(m, 1), Some{U32.mul(p1, 16384)}, s1, e1))), ((p2, (l2, Equal.trans(Mu(), W.Size(m2, 2), W.Size(m, 2), Some{U32.mul(p2, 16384)}, s2, e2))),
    (Du.in.move(m2, m, 2, 0, Equal.sym(Mu(), W.Size(m2, 2), W.Size(m, 2), s2), a), Equal.trans(Mu(), Me.Read(m2, 1, 128), Me.Read(m, 1, 128), Some{0}, watch.same(m, m2, Dl.in.some(m, 1, 128, (0, w)), p), w)))))

# the spare word is there
def spare.in(+two: Nat, +m: Mm.Buffers, +u: Mm.Buffers, +s: B.Same.size(m, u, 1), h: Ne.Capped(two, Base(), u)) -> W.In(m, 1, 2046):
  (+o, (_, +e)) = h
  Du.in.move(m, u, 1, 2046, s, Dl.in.some(u, 1, 2046, (U32.from_nat(Se.Cap.of(o)), e)))

def spares(+two: Nat, +keep: Bool, +last: Bool, +m: Mm.Buffers, +u: Mm.Buffers, +m2: Mm.Buffers, +p: Sy.Places.same(Dp.Two(Tun.layout()), m, m2), h: Ne.Bond(two, Base(), keep, last, m, u)) -> Du.Spares(Base(), m, m2):
  (_, ((_, +sz), (_, +ow))) = h
  +i = {spare.in(two, m, u, sz, Ne.own.cap(two, Base(), keep, last, u, ow)) : W.In(m, 1, 2046)}
  (i, spare.same(m, m2, i, p))

# the real lane finds both words that the start of a dispatch writes
def zero.with(+m: Mm.Buffers, +u: Mm.Buffers, +eb: S.Control.is(u, G.Reg.base(), Base()), +e1: {Me.Read(u, 1, 128) == Some{0} : Mu()}, +w2: Dl.Whole(m, u, 2), g: Sigma<&2, &2, U32, x => {Me.Read(m, 2, 0) == Some{x} : Mu()}>) -> B.Count.zero(u):
  (+x, +ex) = g
  Inr{(eb, (e1, (x, (%w2 : {W.Read.at(_, 0) == Some{x} : Mu()}; ex))))}

def zero.of(+two: Nat, +keep: Bool, +last: Bool, +m: Mm.Buffers, +u: Mm.Buffers, g: Ground(m), h: Ne.Bond(two, Base(), keep, last, m, u)) -> B.Count.zero(u):
  (_, (_, (_, (a, +w)))) = g
  (_, (((+lo, (+w2, _)), _), (_, +ow))) = h
  zero.with(m, u, Ne.own.base(two, Base(), keep, last, u, ow), Equal.trans(Mu(), Me.Read(u, 1, 128), Me.Read(m, 1, 128), Some{0}, Equal.sym(Mu(), Me.Read(m, 1, 128), Me.Read(u, 1, 128), Ne.longer.at(m, u, 128, lo, Dl.in.some(m, 1, 128, (0, w)))), w), w2, Sa.in.some(m, 2, 0, a))

# A turn
# ------

def none.status(more: Bool, +asks: Bool) -> {Sy.Status.of(None{}, more, asks) == False{} : Bool}:
  match more:
    case True{}:
      {==}
    case False{}:
      {==}

def status.some(x: Mu(), more: Bool, +asks: Bool, +v: Mu(), +ex: {v == x : Mu()}, h: Yes(Sy.Status.of(x, more, asks))) -> Sigma<&2, &2, U32, q => {v == Some{q} : Mu()}>:
  match x:
    case None{}:
      K.ff(Sigma<&2, &2, U32, q => {v == Some{q} : Mu()}>, (%none.status(more, asks) : Yes(_); h))
    case Some{+q}:
      (q, ex)

# the status is the same in both
def zero.at(last: Bool, +two: Nat, +m: Mm.Buffers, +u: Mm.Buffers, h: Ne.Alls(Ne.Kept(two, last), m, u)) -> {Me.Read(m, 0, 0) == Me.Read(u, 0, 0) : Mu()}:
  match last h:
    case True{} h0:
      Ne.alls.at(Ne.Kept(two, True{}), m, u, 0, {==}, h0)
    case False{} h0:
      Ne.alls.at(Ne.Kept(two, False{}), m, u, 0, {==}, h0)

def zero.same(+two: Nat, +keep: Bool, +last: Bool, +b: U32, +m: Mm.Buffers, +u: Mm.Buffers, h: Ne.Bond(two, b, keep, last, m, u)) -> {Me.Read(m, 0, 0) == Me.Read(u, 0, 0) : Mu()}:
  ((+al, _), _) = h
  zero.at(last, two, m, u, al)

def status.same(+two: Nat, +keep: Bool, +last: Bool, +b: U32, +m: Mm.Buffers, +u: Mm.Buffers, +q: U32, +e: S.Control.is(m, 0, q), h: Ne.Bond(two, b, keep, last, m, u)) -> S.Control.is(u, 0, q):
  Equal.trans(Mu(), Me.Read(u, 0, 0), Me.Read(m, 0, 0), Some{q}, Equal.sym(Mu(), Me.Read(m, 0, 0), Me.Read(u, 0, 0), zero.same(two, keep, last, b, m, u, h)), e)

# what a turn gives on both sides. q: the status that it leaves
def Turned(+two: Nat, +i: U32, +q: U32, +vs: B.Vars(), +d1: S.Cpu, +u: Mm.Buffers, +m2: Mm.Buffers) -> Data:
  Sigma<&2, &2, B.Vars(), ws => Sigma<&2, &2, Mm.Buffers, u2 => K.P2(K.P2(Runs(vs, u, ws, u2), Yes(Fi.Touches.may(Gr.U(two), Td.T0(vs, u)))), K.P2(K.P2(B.Ran(ws, two, d1, i, q), S.Placed(d1)),
    K.P2(K.P2(Ground(m2), K.P2(K.P2(Dp.Both(m2), Grows(q, m2)), S.Control.is(m2, 0, q))), K.P2(K.P2(So.Five(u, u2), S.Control.is(u2, 0, q)), K.P2(B.Count.zero(u2), Ne.Bond(two, Base(), Du.Keep(q), False{}, m2, u2))))))>>

def grows.of(+q: U32, +m: Mm.Buffers, h: Gc.Alt({U32.is_eq(q, 4) == False{} : Bool}, Gc.And(S.Control.is(m, 5, 0), Question(m)))) -> Grows(q, m):
  match h:
    case Inl{e}:
      Inl{e}
    case Inr{Tuple{_, x}}:
      Inr{x}

def grows(+q: U32, +more: Bool, +d1: S.Cpu, +m2: Mm.Buffers, +e: S.Control.is(m2, 0, q), h: Sy.Status(d1, m2, more)) -> Grows(q, m2):
  grows.of(q, m2, Ot.grows(U32.is_eq(q, 4), q, more, Sy.Cpu.fp(d1), m2, {==}, (%e : Yes(Sy.Status.of(_, more, Ru.Asks.of(_, Some{Sy.Cpu.fp(d1)}, Me.Read(m2, 0, 3), Me.Read(m2, 0, 5)))); h)))

def turned.of(+two: Nat, +i: U32, +q: U32, +vs: B.Vars(), +d1: S.Cpu, +u: Mm.Buffers, +m2: Mm.Buffers, +g: Ground(m2), +c: Dp.Both(m2), +e: S.Control.is(m2, 0, q), +gr: Grows(q, m2), h: Td.Out(two, Base(), i, q, vs, d1, u, m2)) -> Turned(two, i, q, vs, d1, u, m2):
  (+ws, (+u2, (+run, (+may, (+rn, (+pl, +bd)))))) = h
  (ws, (u2, ((run, may), ((rn, pl), ((g, ((c, gr), e)), ((Ot.kept(Gr.U(two), vs, u, ws, u2, run, may, 5, {==}), status.same(two, Du.Keep(q), False{}, Base(), m2, u2, q, e, bd)),
    (zero.of(two, Du.Keep(q), False{}, m2, u2, g, bd), bd)))))))

def makes.sizes(+vs: B.Vars(), +m: Mm.Buffers, +d1: S.Cpu, +m2: Mm.Buffers, h: Lg.Makes(vs, m, d1, m2)) -> Du.Sizes(m, m2):
  (+ws, (+run, _)) = h
  Td.sizes(vs, m, ws, m2, run)

def turn.zero(+two: Nat, +d: S.Cpu, +m: Mm.Buffers, +d1: S.Cpu, +m2: Mm.Buffers, +gs: N.Halfs(), st: Tr.Step(Tr.Act.turn{}, two, d, m, d1, m2, gs)) -> S.Control.is(m, 0, 0):
  (_, (_, (_, (((z, _), _), _)))) = st
  z

def turned.at(+two: Nat, +keep: Bool, +last: Bool, +more: Bool, +r: Ck.Rule, +i: U32, +vs: B.Vars(), +d: S.Cpu, +m: Mm.Buffers, +d1: S.Cpu, +m2: Mm.Buffers, +gs: N.Halfs(), +u: Mm.Buffers, qe: Sigma<&2, &2, U32, q => S.Control.is(m2, 0, q)>, +f: Ac.Fits(two), +rn: B.Runs(vs, two, d, i), +pl: S.Placed(d),
  +st: Tr.Step(Tr.Act.turn{}, two, d, m, d1, m2, gs), +says: Sy.Step.says(Tr.Act.turn{}, False{}, more, last, r, two, d, m, d1, m2), +pt: Sy.Places.same(Dp.Two(Tun.layout()), m, m2), +lk: Wy.Looks(Tr.Act.turn{}, two, d, m), +c: Dp.Both(m2), +g: Ground(m), +h: Ne.Bond(two, Base(), keep, last, m, u)) -> Hp.Ex(U32, q => Turned(two, i, q, vs, d1, u, m2)):
  (+q, +e) = qe
  (q, turned.of(two, i, q, vs, d1, u, m2, ground.turn(m, m2, makes.sizes(vs, m, d1, m2, Lg.step(two, i, vs, d, m, d1, m2, gs, rn, st)), pt, g), c, e, grows(q, more, d1, m2, e, Td.says.status(more, last, r, two, d, m, d1, m2, says)),
    Td.step(two, Base(), keep, last, more, r, i, q, vs, d, m, d1, m2, gs, u, f, rn, pl, turn.zero(two, d, m, d1, m2, gs, st), st, says, lk, e, spares(two, keep, last, m, u, m2, pt, h), h)))

# LEMMA
def turned(+two: Nat, +keep: Bool, +last: Bool, +more: Bool, +r: Ck.Rule, +i: U32, +vs: B.Vars(), +d: S.Cpu, +m: Mm.Buffers, +d1: S.Cpu, +m2: Mm.Buffers, +gs: N.Halfs(), +u: Mm.Buffers, +f: Ac.Fits(two), +rn: B.Runs(vs, two, d, i), +pl: S.Placed(d),
  +st: Tr.Step(Tr.Act.turn{}, two, d, m, d1, m2, gs), +says: Sy.Step.says(Tr.Act.turn{}, False{}, more, last, r, two, d, m, d1, m2), +pt: Sy.Places.same(Dp.Two(Tun.layout()), m, m2), +lk: Wy.Looks(Tr.Act.turn{}, two, d, m), +c: Dp.Both(m2), h: Inv(two, Base(), keep, last, m, u)) -> Hp.Ex(U32, q => Turned(two, i, q, vs, d1, u, m2)):
  ((+g, _), +bd) = h
  turned.at(two, keep, last, more, r, i, vs, d, m, d1, m2, gs, u, status.some(Me.Read(m2, 0, 0), more, Ru.Asks.of(Me.Read(m2, 0, 0), Some{Sy.Cpu.fp(d1)}, Me.Read(m2, 0, 3), Me.Read(m2, 0, 5)), Me.Read(m2, 0, 0), {==}, Td.says.status(more, last, r, two, d, m, d1, m2, says)), f, rn, pl, st, says, pt, lk, c, g, bd)
