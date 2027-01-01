# The question for an input: its turn, and the answer
# ===================================================
#
# For Asks.law of ./lanes_done_parts.bend. The instruction 0 of Turn.out asks the host for an input, and the answer says how many bytes there are. LEMMA goes: the lane in front of it makes this turn, and then the goal of the law holds.

import Base
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Code/impl.bend as Cd
import ../../Link/proofs/block.bend as Bb
import ../../Link/proofs/buffers.bend as Bf
import ../../Link/proofs/rel.bend as Lr
import ../../Machine/proofs/host/low.bend as Lof
import ../../Machine/proofs/host/rest.bend as Hr
import ../../Machine/proofs/writes.bend as W
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_boots.bend as B
import ./lanes_done_parts.bend as Dp
import ./lanes_follow_same.bend as Fs
import ./lanes_part_grow.bend as Pg
import ./lanes_part_host.bend as Ph
import ./lanes_part_step.bend as Ps
import ./lanes_state.bend as S

def Mu() -> Data:
  Maybe<&2, U32>

def MB() -> Data:
  Maybe<&2, Mm.Buffer>

def MS() -> Data:
  Maybe<&2, Mm.Buffers>

def Bs() -> Data:
  List<&2, Word(8n)>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# The code goes on behind an instruction
# --------------------------------------

def block.next(x: Cd.Instr, +rest: List<&2, Cd.Instr>, +n: Lr.Nums, +v: Mm.Buffers, +pc: U32, +kc: U32, h: Bb.Block(Con{x, rest}, n, v, pc, kc)) -> Hp.Ex(U32, k => Bb.Block(rest, n, v, U32.add(pc, 4), k)):
  match x h:
    case Cd.Instr{+o, +a, +b, +e, +d} Tuple{_, Tuple{_, t}}:
      +at = U32.sub(kc, pc)
      +mx = Cd.Ref.mode(a, at)
      (U32.add(kc, Bb.Mode.consts(mx, Cd.Ref.mode(b, U32.add(at, Cd.Mode.size(mx))))), t)

# The writes
# ----------

# what the program does, and what the host does then
def Ask(+v: Mm.Buffers) -> Mm.Buffers:
  Sv.Spirv.with_control(Sv.Spirv.with_control(Sv.Spirv.with_control(v, 3, 0), 4, 0), 0, 1)

def Given(+v: Mm.Buffers, +k: U32) -> Mm.Buffers:
  B.Served(Sv.Spirv.with_control(Ask(v), 4, k))

def Three() -> List<&2, Lof.Low>:
  [Lof.Low{3, 0}, Lof.Low{4, 0}, Lof.Low{0, 1}]

def Five(+k: U32) -> List<&2, Lof.Low>:
  [Lof.Low{3, 0}, Lof.Low{4, 0}, Lof.Low{0, 1}, Lof.Low{4, k}, Lof.Low{0, 0}]

def big.on(+v: Mm.Buffers, +i: U32, +x: U32, +l: Yes(U32.is_lt(i, 127)), +h: Lof.Big(v)) -> Lof.Big(Sv.Spirv.with_control(v, i, x)):
  +w = {Lof.wrote(v, i, x, h, l) : Hr.Wrote(v, i, x, Sv.Spirv.with_control(v, i, x))}
  Lof.big.move(v, Sv.Spirv.with_control(v, i, x), h, W.size(v, 0, i, x, Sv.Spirv.with_control(v, i, x), 0, w))

def three(+v: Mm.Buffers, +h: Lof.Big(v)) -> Gc.And(Lof.Lows(Three(), v, Ask(v)), Lof.Big(Ask(v))):
  +v1 = Sv.Spirv.with_control(v, 3, 0)
  +v2 = Sv.Spirv.with_control(v1, 4, 0)
  +b1 = {big.on(v, 3, 0, {==}, h) : Lof.Big(v1)}
  +b2 = {big.on(v1, 4, 0, {==}, b1) : Lof.Big(v2)}
  ((v1, ({==}, (Lof.wrote(v, 3, 0, h, {==}), (v2, ({==}, (Lof.wrote(v1, 4, 0, b1, {==}), (Ask(v), ({==}, (Lof.wrote(v2, 0, 1, b2, {==}), {==}))))))))), big.on(v2, 0, 1, {==}, b2))

def two.more(+u: Mm.Buffers, +k: U32, +h: Lof.Big(u)) -> Lof.Lows([Lof.Low{4, k}, Lof.Low{0, 0}], u, B.Served(Sv.Spirv.with_control(u, 4, k))):
  +v1 = Sv.Spirv.with_control(u, 4, k)
  +b1 = {big.on(u, 4, k, {==}, h) : Lof.Big(v1)}
  (v1, ({==}, (Lof.wrote(u, 4, k, h, {==}), (B.Served(v1), ({==}, (Lof.wrote(v1, 0, 0, b1, {==}), {==}))))))

def five(+v: Mm.Buffers, +k: U32, h: Gc.And(Lof.Lows(Three(), v, Ask(v)), Lof.Big(Ask(v)))) -> Lof.Lows(Five(k), v, Given(v, k)):
  (a, b) = h
  Lof.join(Three(), [Lof.Low{4, k}, Lof.Low{0, 0}], v, Ask(v), Given(v, k), a, two.more(Ask(v), k, b))

# the last words
def last(+v: Mm.Buffers, +i: U32, +x: U32, +l: Yes(U32.is_lt(i, 127)), +h: Lof.Big(v)) -> S.Control.is(Sv.Spirv.with_control(v, i, x), i, x):
  W.there(v, 0, i, x, Sv.Spirv.with_control(v, i, x), Lof.wrote(v, i, x, h, l))

def keeps(+v: Mm.Buffers, +i: U32, +x: U32, +j: U32, +y: U32, +l: Yes(U32.is_lt(i, 127)), +a: Yes(W.Apart(0, i, 0, j)), +h: Lof.Big(v), +r: S.Control.is(v, j, y)) -> S.Control.is(Sv.Spirv.with_control(v, i, x), j, y):
  Equal.trans(Mu(), Me.Read(Sv.Spirv.with_control(v, i, x), 0, j), Me.Read(v, 0, j), Some{y}, W.other(v, 0, i, x, Sv.Spirv.with_control(v, i, x), 0, j, Lof.wrote(v, i, x, h, l), a), r)

def asked(+v: Mm.Buffers, +h: Lof.Big(v)) -> Gc.And(S.Control.is(Ask(v), 0, 1), B.Asked(Ask(v), 0, 0)):
  +v1 = Sv.Spirv.with_control(v, 3, 0)
  +v2 = Sv.Spirv.with_control(v1, 4, 0)
  +b1 = {big.on(v, 3, 0, {==}, h) : Lof.Big(v1)}
  +b2 = {big.on(v1, 4, 0, {==}, b1) : Lof.Big(v2)}
  (last(v2, 0, 1, {==}, b2), (keeps(v2, 0, 1, 3, 0, {==}, {==}, b2, keeps(v1, 4, 0, 3, 0, {==}, {==}, b1, last(v, 3, 0, {==}, h))), keeps(v2, 0, 1, 4, 0, {==}, {==}, b2, last(v1, 4, 0, {==}, b1))))

def given(+u: Mm.Buffers, +k: U32, +h: Lof.Big(u)) -> Gc.And(S.Control.is(B.Served(Sv.Spirv.with_control(u, 4, k)), 0, 0), S.Control.is(B.Served(Sv.Spirv.with_control(u, 4, k)), 4, k)):
  +v1 = Sv.Spirv.with_control(u, 4, k)
  +b1 = {big.on(u, 4, k, {==}, h) : Lof.Big(v1)}
  (last(v1, 0, 0, {==}, b1), keeps(v1, 0, 0, 4, k, {==}, {==}, b1, last(u, 4, k, {==}, h)))

def mild(+v: Mm.Buffers, +h: Lof.Lows(Three(), v, Ask(v))) -> Ps.Mild(v, Ask(v)):
  ((Bf.low(Three(), v, Ask(v), 1, {==}, h), Bf.low(Three(), v, Ask(v), 2, {==}, h)), (Fs.lows.off(Three(), v, Ask(v), 34, h, ({==}, ({==}, ({==}, Unit{})))), Fs.lows.off(Three(), v, Ask(v), 38, h, ({==}, ({==}, ({==}, Unit{}))))))

def move.at(+two: Nat, +v: Mm.Buffers, +k: U32, +b: Dp.Both(v), +o: Pg.One(two, v), +z: S.Control.is(v, 0, 0), +c5: S.Control.is(v, 5, 0), +f: Lof.Lows(Five(k), v, Given(v, k)), t: Gc.And(S.Control.is(Given(v, k), 0, 0), S.Control.is(Given(v, k), 4, k))) -> Gc.And(Pg.Move(two, v, Given(v, k)), S.Control.is(Given(v, k), 4, k)):
  (+t0, t4) = t
  +ok = {({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))) : Fs.Off(Five(k), 5)}
  (Ph.move.of(two, Five(k), v, Given(v, k), b, o, z, t0, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))), ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))), ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))), ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))),
    Equal.trans(Mu(), Me.Read(Given(v, k), 0, 5), Me.Read(v, 0, 5), Some{0}, Fs.lows.off(Five(k), v, Given(v, k), 5, f, ok), c5), f), t4)

# FACT. the host gives an input, and the memory is that of before
def move(+two: Nat, +v: Mm.Buffers, +k: U32, +h: Lof.Big(v), +b: Dp.Both(v), +o: Pg.One(two, v), +z: S.Control.is(v, 0, 0), +c5: S.Control.is(v, 5, 0), q: Gc.And(Lof.Lows(Three(), v, Ask(v)), Lof.Big(Ask(v)))) -> Gc.And(Pg.Move(two, v, Given(v, k)), S.Control.is(Given(v, k), 4, k)):
  (+l, +b3) = q
  +f = {five(v, k, (l, b3)) : Lof.Lows(Five(k), v, Given(v, k))}
  +t = {given(Ask(v), k, b3) : Gc.And(S.Control.is(Given(v, k), 0, 0), S.Control.is(Given(v, k), 4, k))}
  move.at(two, v, k, b, o, z, c5, f, t)
