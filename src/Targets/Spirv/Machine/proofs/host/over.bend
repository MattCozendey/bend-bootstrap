import Base
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Shared/proofs/numop.bend as Q
import ../../../Model/impl.bend as Sv
import ../../../Model/shared/memory.bend as Mm
import ../../../Shader/proofs/meaning.bend as Me
import ../../impl.bend as Ma
import ../checks.bend as Ck
import ../tail.bend as T
import ../writes.bend as W
import ./model.bend as Md
import ./rest.bend as Re
import ./live.bend as Li
import ./low.bend as Lo

# From one dispatch to the next one
# =================================

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Reads(-m: Mm.Buffers, -b: U32, -i: U32, -x: U32) -> Data:
  {Me.Read(m, b, i) == Some{x} : Maybe<&2, U32>}

# the machine's variables are in the words 6 to 10 of control
def Kept(-m: Mm.Buffers, -pc: U32, -fp: U32, -alt: U32, -sp: U32, -acc: U32) -> Data:
  K.P2(Reads(m, 0, 6, pc), K.P2(Reads(m, 0, 7, fp), K.P2(Reads(m, 0, 8, alt), K.P2(Reads(m, 0, 9, sp), Reads(m, 0, 10, acc)))))

# The end of a dispatch
# ---------------------

# what the machine writes then
def Keeps(pc: U32, fp: U32, alt: U32, sp: U32, acc: U32) -> List<&2, Lo.Low>:
  [Lo.Low{6, pc}, Lo.Low{7, fp}, Lo.Low{8, alt}, Lo.Low{9, sp}, Lo.Low{10, acc}]

# the buffers after it: only the variables are new
def Ends(+m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32) -> Data:
  Sigma<&2, &2, Mm.Buffers, m5 => K.P2(Re.Saved(m, pc, fp, alt, sp, acc, m5), Lo.Lows(Keeps(pc, fp, alt, sp, acc), m, m5))>

def ends(+m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +g: Lo.Big(m)) -> Ends(m, pc, fp, alt, sp, acc):
  +m1 = Sv.Spirv.with_control(m, 6, pc)
  +w1 = Lo.wrote(m, 6, pc, g, {==})
  +g1 = Lo.big.move(m, m1, g, W.size(m, 0, 6, pc, m1, 0, w1))
  +m2 = Sv.Spirv.with_control(m1, 7, fp)
  +w2 = Lo.wrote(m1, 7, fp, g1, {==})
  +g2 = Lo.big.move(m1, m2, g1, W.size(m1, 0, 7, fp, m2, 0, w2))
  +m3 = Sv.Spirv.with_control(m2, 8, alt)
  +w3 = Lo.wrote(m2, 8, alt, g2, {==})
  +g3 = Lo.big.move(m2, m3, g2, W.size(m2, 0, 8, alt, m3, 0, w3))
  +m4 = Sv.Spirv.with_control(m3, 9, sp)
  +w4 = Lo.wrote(m3, 9, sp, g3, {==})
  +g4 = Lo.big.move(m3, m4, g3, W.size(m3, 0, 9, sp, m4, 0, w4))
  +m5 = Sv.Spirv.with_control(m4, 10, acc)
  +w5 = Lo.wrote(m4, 10, acc, g4, {==})
  (m5, ((m1, (m2, (m3, (m4, (w1, (w2, (w3, (w4, w5)))))))),
    (m1, ({==}, (w1, (m2, ({==}, (w2, (m3, ({==}, (w3, (m4, ({==}, (w4, (m5, ({==}, (w5, {==})))))))))))))))))

# a word that a write leaves as it was
def stays(+m: Mm.Buffers, +i: U32, +x: U32, +m2: Mm.Buffers, +j: U32, +y: U32, w: Re.Wrote(m, i, x, m2), a: Yes(W.Apart(0, i, 0, j)), r: Reads(m, 0, j, y)) -> Reads(m2, 0, j, y):
  Equal.trans(Maybe<&2, U32>, Me.Read(m2, 0, j), Me.Read(m, 0, j), Some{y}, W.other(m, 0, i, x, m2, 0, j, w, a), r)

def under(+i: U32, +k: U32, g: Yes(U32.is_lt(i, 6)), h: Yes(U32.is_le(6, k))) -> Yes(W.Apart(0, k, 0, i)):
  %Equal.sym(Bool, U32.is_eq(i, k), False{}, Q.lt.ne(i, k, Q.lt.le.trans(i, 6, k, g, h))) : Yes(Bool.or(Bool.not(True{}), Bool.not(_)))
  {==}

# a word below the variables
def low(+m: Mm.Buffers, +m5: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +i: U32, +x: U32, l: Lo.Lows(Keeps(pc, fp, alt, sp, acc), m, m5), +g: Yes(U32.is_lt(i, 6)), r: Reads(m, 0, i, x)) -> Reads(m5, 0, i, x):
  (+m1, h1) = l
  (_, h2) = h1
  (w1, h3) = h2
  (+m2, h4) = h3
  (_, h5) = h4
  (w2, h6) = h5
  (+m3, h7) = h6
  (_, h8) = h7
  (w3, h9) = h8
  (+m4, i1) = h9
  (_, i2) = i1
  (w4, i3) = i2
  (+m6, i4) = i3
  (_, i5) = i4
  (w5, e) = i5
  %e : Reads(_, 0, i, x)
  stays(m4, 10, acc, m6, i, x, w5, under(i, 10, g, {==}), stays(m3, 9, sp, m4, i, x, w4, under(i, 9, g, {==}), stays(m2, 8, alt, m3, i, x, w3, under(i, 8, g, {==}), stays(m1, 7, fp, m2, i, x, w2, under(i, 7, g, {==}), stays(m, 6, pc, m1, i, x, w1, under(i, 6, g, {==}), r)))))

def saved.of(+m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m5: Mm.Buffers, +m1: Mm.Buffers, +m2: Mm.Buffers, +m3: Mm.Buffers, +m4: Mm.Buffers, +w1: Re.Wrote(m, 6, pc, m1), +w2: Re.Wrote(m1, 7, fp, m2), +w3: Re.Wrote(m2, 8, alt, m3), +w4: Re.Wrote(m3, 9, sp, m4),
  +w5: Re.Wrote(m4, 10, acc, m5)) -> Kept(m5, pc, fp, alt, sp, acc):
  (stays(m4, 10, acc, m5, 6, pc, w5, {==}, stays(m3, 9, sp, m4, 6, pc, w4, {==}, stays(m2, 8, alt, m3, 6, pc, w3, {==}, stays(m1, 7, fp, m2, 6, pc, w2, {==}, W.there(m, 0, 6, pc, m1, w1))))),
    (stays(m4, 10, acc, m5, 7, fp, w5, {==}, stays(m3, 9, sp, m4, 7, fp, w4, {==}, stays(m2, 8, alt, m3, 7, fp, w3, {==}, W.there(m1, 0, 7, fp, m2, w2)))),
      (stays(m4, 10, acc, m5, 8, alt, w5, {==}, stays(m3, 9, sp, m4, 8, alt, w4, {==}, W.there(m2, 0, 8, alt, m3, w3))),
        (stays(m4, 10, acc, m5, 9, sp, w5, {==}, W.there(m3, 0, 9, sp, m4, w4)), W.there(m4, 0, 10, acc, m5, w5)))))

def saved(+m: Mm.Buffers, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m5: Mm.Buffers, h: Re.Saved(m, pc, fp, alt, sp, acc, m5)) -> Kept(m5, pc, fp, alt, sp, acc):
  (+m1, h1) = h
  (+m2, h2) = h1
  (+m3, h3) = h2
  (+m4, h4) = h3
  (w1, h5) = h4
  (w2, h6) = h5
  (w3, h7) = h6
  (w4, w5) = h7
  saved.of(m, pc, fp, alt, sp, acc, m5, m1, m2, m3, m4, w1, w2, w3, w4, w5)

# The start of the next one
# -------------------------

# the machine runs again, with its variables as they were, and may take 1 + t turns
def Again(+m: Mm.Buffers, +t: Nat, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32) -> T.Kept:
  T.Kept{1, U32.from_nat(t), pc, fp, alt, sp, two, acc, Md.Ready(m, t)}

# what the host writes before a dispatch
def Given(t: Nat) -> List<&2, Lo.Low>:
  [Lo.Low{0, 0}, Lo.Low{2, U32.from_nat(t)}]

def ready(+m: Mm.Buffers, +t: Nat, +g: Lo.Big(m)) -> Lo.Lows(Given(t), m, Md.Ready(m, t)):
  +m1 = Sv.Spirv.with_control(m, 0, 0)
  +w1 = Lo.wrote(m, 0, 0, g, {==})
  +g1 = Lo.big.move(m, m1, g, W.size(m, 0, 0, 0, m1, 0, w1))
  (m1, ({==}, (w1, (Md.Ready(m, t), ({==}, (Lo.wrote(m1, 2, U32.from_nat(t), g1, {==}), {==}))))))

# the turns that the host gives
def turns(+m: Mm.Buffers, +t: Nat, +g: Lo.Big(m)) -> Reads(Md.Ready(m, t), 0, 2, U32.from_nat(t)):
  +m1 = Sv.Spirv.with_control(m, 0, 0)
  W.there(m1, 0, 2, U32.from_nat(t), Md.Ready(m, t), Lo.wrote(m1, 2, U32.from_nat(t), Lo.big.move(m, m1, g, W.size(m, 0, 0, 0, m1, 0, Lo.wrote(m, 0, 0, g, {==}))), {==}))

# a word of control that the host leaves as it was
def after(+m: Mm.Buffers, +t: Nat, +j: U32, +y: U32, +g: Lo.Big(m), a: Yes(W.Apart(0, 0, 0, j)), b: Yes(W.Apart(0, 2, 0, j)), r: Reads(m, 0, j, y)) -> Reads(Md.Ready(m, t), 0, j, y):
  +m1 = Sv.Spirv.with_control(m, 0, 0)
  +w1 = Lo.wrote(m, 0, 0, g, {==})
  stays(m1, 2, U32.from_nat(t), Md.Ready(m, t), j, y, Lo.wrote(m1, 2, U32.from_nat(t), Lo.big.move(m, m1, g, W.size(m, 0, 0, 0, m1, 0, w1)), {==}), b, stays(m, 0, 0, m1, j, y, w1, a, r))

# what is left when the driver has given the turns of a dispatch
def Later(ts: List<&2, Sv.Spirv.Round>, gs: List<&2, Maybe<&2, Nat>>, xs: Md.Bytes(), qs: Md.Bytes()) -> Md.Rest:
  Md.Rest{Sv.Spirv.rest(Sv.Spirv.Round, ts), gs, xs, qs}

# LAW: the next dispatch goes on where the last one stopped, and no turn was taken yet
def next.fresh(+m: Mm.Buffers, +ts: List<&2, Sv.Spirv.Round>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +g: Lo.Big(m), nz: Yes(U32.is_ne(fp, 0)), one: Reads(m, 0, 1, 0),
  r4: Reads(m, 3, 4, two), k: Kept(m, pc, fp, alt, sp, acc)) ->
  Li.Fresh(Md.Next(m, Md.Rest{ts, gs, xs, qs}), Again(m, Sv.Spirv.turn(ts), pc, fp, alt, sp, two, acc), 1n+Sv.Spirv.turn(ts), Later(ts, gs, xs, qs)):
  (k6, k1) = k
  (k7, k2) = k1
  (k8, k3) = k2
  (k9, k10) = k3
  +t = Sv.Spirv.turn(ts)
  +r = Later(ts, gs, xs, qs)
  +l = ready(m, t, g)
  %Equal.sym(U32, Sv.Spirv.control(m, 1), 0, Lo.control(m, 1, 0, one)) :
    Li.Fresh(Bool.pick(Md.Cfg, U32.is_eq(_, 0), Md.On(Md.Load(Md.Ready(m, t)), 1n+t, r), Md.Cfg.bad{}), Again(m, t, pc, fp, alt, sp, two, acc), 1n+t, r)
  %Equal.sym(Maybe<&2, Me.St>, Md.Load(Md.Ready(m, t)), Some{Me.St{Re.Woken(U32.from_nat(t), pc, fp, alt, sp, two, acc), Md.Ready(m, t)}},
    Re.wakes(Md.Ready(m, t), U32.from_nat(t), pc, fp, alt, sp, two, acc, nz, turns(m, t, g), Equal.trans(Maybe<&2, U32>, Me.Read(Md.Ready(m, t), 3, 4), Me.Read(m, 3, 4), Some{two}, Lo.other(Given(t), m, Md.Ready(m, t), 3, 4, l, {==}), r4),
      after(m, t, 6, pc, g, {==}, {==}, k6), after(m, t, 7, fp, g, {==}, {==}, k7), after(m, t, 8, alt, g, {==}, {==}, k8), after(m, t, 9, sp, g, {==}, {==}, k9), after(m, t, 10, acc, g, {==}, {==}, k10))) :
    Li.Fresh(Md.On(_, 1n+t, r), Again(m, t, pc, fp, alt, sp, two, acc), 1n+t, r)
  (Li.Other{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, fp, 0, 0, 0, 0}, ({==}, {==}))

def next(+m: Mm.Buffers, +ts: List<&2, Sv.Spirv.Round>, +gs: List<&2, Maybe<&2, Nat>>, +xs: Md.Bytes(), +qs: Md.Bytes(), +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +g: Lo.Big(m), nz: Yes(U32.is_ne(fp, 0)), one: Reads(m, 0, 1, 0),
  r4: Reads(m, 3, 4, two), k: Kept(m, pc, fp, alt, sp, acc)) ->
  Li.Live(Md.Next(m, Md.Rest{ts, gs, xs, qs}), Again(m, Sv.Spirv.turn(ts), pc, fp, alt, sp, two, acc), 1n+Sv.Spirv.turn(ts), Later(ts, gs, xs, qs)):
  +t = Sv.Spirv.turn(ts)
  Li.fresh.live(Md.Next(m, Md.Rest{ts, gs, xs, qs}), Again(m, t, pc, fp, alt, sp, two, acc), 1n+t, Later(ts, gs, xs, qs), next.fresh(m, ts, gs, xs, qs, pc, fp, alt, sp, two, acc, g, nz, one, r4, k))
