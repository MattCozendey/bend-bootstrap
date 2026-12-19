import Base
import ../../../Wasm/impl.bend as W
import ../../../Shared/shared.bend as Sd
import ../../Cir/simulation_memory_bytes.bend as Y
import ../../Cir/simulation_numbers.bend as Z
import ../../Cir/simulation_relation.bend as Q
import ../../Cir/module_round_trip.bend as Trip
import ../../need_big.bend as N
import ../Lookup/compare.bend as C

import ../../Cir/simulation_steps.bend as S
import ../../Cir/simulation_write_frame.bend as F
import ./output.bend as O
import ./output_word.bend as A

def ticks(xs: List<&2, Word(8n)>) -> Nat:
  match xs:
    case Nil{}: 0n
    case Con{_, Con{_, Con{_, Con{_, tail}}}}: 3n+ticks(tail)
    case Con{_, tail}: 3n+ticks(tail)

def seq(xs: List<&2, Word(8n)>, j: Nat, k: List<&2, W.Wasm.Instr>) -> List<&2, W.Wasm.Instr>:
  List.append(&2, W.Wasm.Instr, O.write(xs, j), k)

def state(k: List<&2, W.Wasm.Instr>, labels: List<&2, W.Wasm.Label>, x: U32, loc: List<&2, U32>,
  pg: U32, lm: U32, gs: List<&2, Bool>, m: W.Wasm.Bytes) -> S.MStep:
  Q.Cfg(k, labels, 1n, [], x <> loc, [], W.Wasm.Memory{pg, lm, gs, m})

def room(+pg: U32, +x: U32, +w: Nat) -> Data:
  S.P2(N.Le(Nat.add(U32.to_nat(x), 154n), Q.PB(pg)), N.Le(Q.PB(pg), w))

def execute(+xs: List<&2, Word(8n)>, +j: Nat, +ts: List<&2, W.Wasm.Type>, +fs: List<&2, W.Wasm.Func>,
  +k: List<&2, W.Wasm.Instr>, +ls: List<&2, W.Wasm.Label>, +x: U32, +loc: List<&2, U32>,
  +pg: U32, +lm: U32, +gs: List<&2, Bool>, +m: W.Wasm.Bytes, +w: Nat, +hw: {w == Z.H.W(32n) : Nat},
  +ok: N.Le(Nat.add(U32.to_nat(x), 154n), Q.PB(pg)), +cap: N.Le(Q.PB(pg), w), +fit: N.Le(Nat.add(List.length(&2, Word(8n), xs), j), 154n)) ->
  {S.msteps(ticks(xs), ts, fs, state(seq(xs, j, k), ls, x, loc, pg, lm, gs, m)) ==
    state(k, ls, x, loc, pg, lm, gs, W.Wasm.write.bytes(xs, A.cursor(j, x), m)) : S.MStep}:
  match xs:
    case Nil{}: {==}
    case Con{+a, Con{+b, Con{+c, Con{+d, +tail}}}}:

      +len = List.length(&2, Word(8n), tail)
      +pc = A.cursor(j, x)
      +pos : Nat = 4n+j
      +next = seq(tail, pos, k)
      +valid = A.inside(pg, x, j, 4, w, hw, Unit{},
        N.le_trans(4n+j, 4n+Nat.add(len, j), 154n, N.le_add_l(len, j), fit), ok, cap)
      +v = Y.V4(a, b, c, d)
      +written = W.Wasm.write32(m, pc, v)
      +st = state(next, ls, x, loc, pg, lm, gs, written)
      +end = state(k, ls, x, loc, pg, lm, gs, W.Wasm.write.bytes(tail, A.cursor(pos, x), written))
      +rem = N.le_rw_l(4n+Nat.add(len, j), Nat.add(len, pos), 154n, N.add_swap(4n, len, j), fit)
      %A.advance(4n, j, x) : {S.msteps(3n+ticks(tail), ts, fs, state(seq(a <> b <> c <> d <> tail, j, k), ls, x, loc, pg, lm, gs, m)) ==
        state(k, ls, x, loc, pg, lm, gs, W.Wasm.write.bytes(tail, _, W.Wasm.write.bytes([a, b, c, d], pc, m))) : S.MStep}
      %A.pack(m, pc, a, b, c, d) : {S.msteps(3n+ticks(tail), ts, fs, state(seq(a <> b <> c <> d <> tail, j, k), ls, x, loc, pg, lm, gs, m)) ==
        state(k, ls, x, loc, pg, lm, gs, W.Wasm.write.bytes(tail, A.cursor(pos, x), _)) : S.MStep}
      S.steps.then(3n, ticks(tail), ts, fs, state(seq(a <> b <> c <> d <> tail, j, k), ls, x, loc, pg, lm, gs, m), st, end,
        F.store.step(ts, fs, U32.from_nat(j), x, v, next, ls, 1n, [], x <> loc, [], pg, lm, gs, m, valid),
        execute(tail, pos, ts, fs, k, ls, x, loc, pg, lm, gs, written, w, hw, ok, cap, rem))
    case Con{+a, Nil{}}:
      +tail : List<&2, Word(8n)> = []

      +len = List.length(&2, Word(8n), tail)
      +pc = A.cursor(j, x)
      +pos : Nat = 1n+j
      +next = seq(tail, pos, k)
      +valid = A.inside(pg, x, j, 1, w, hw, Unit{},
        N.le_trans(1n+j, 1n+Nat.add(len, j), 154n, N.le_add_l(len, j), fit), ok, cap)
      +v = Sd.Byte.to_u32(a)
      +written = W.Wasm.write8(m, pc, Sd.Byte.from_u32(v))
      +st = state(next, ls, x, loc, pg, lm, gs, written)
      +end = state(k, ls, x, loc, pg, lm, gs, W.Wasm.write.bytes(tail, A.cursor(pos, x), written))
      +rem = N.le_rw_l(1n+Nat.add(len, j), Nat.add(len, pos), 154n, N.add_swap(1n, len, j), fit)
      %A.advance(1n, j, x) : {S.msteps(3n+ticks(tail), ts, fs, state(seq(a <> tail, j, k), ls, x, loc, pg, lm, gs, m)) ==
        state(k, ls, x, loc, pg, lm, gs, W.Wasm.write.bytes(tail, _, W.Wasm.write8(m, pc, a))) : S.MStep}
      %Equal.cong(Word(8n), W.Wasm.Bytes, z => W.Wasm.write8(m, pc, z), Sd.Byte.from_u32(v), a, C.low(a)) : {S.msteps(3n+ticks(tail), ts, fs, state(seq(a <> tail, j, k), ls, x, loc, pg, lm, gs, m)) ==
        state(k, ls, x, loc, pg, lm, gs, W.Wasm.write.bytes(tail, A.cursor(pos, x), _)) : S.MStep}
      S.steps.then(3n, ticks(tail), ts, fs, state(seq(a <> tail, j, k), ls, x, loc, pg, lm, gs, m), st, end,
        F.store8.step(ts, fs, U32.from_nat(j), x, v, next, ls, 1n, [], x <> loc, [], pg, lm, gs, m, valid),
        execute(tail, pos, ts, fs, k, ls, x, loc, pg, lm, gs, written, w, hw, ok, cap, rem))
    case Con{+a, Con{+b, Nil{}}}:
      +tail : List<&2, Word(8n)> = [b]

      +len = List.length(&2, Word(8n), tail)
      +pc = A.cursor(j, x)
      +pos : Nat = 1n+j
      +next = seq(tail, pos, k)
      +valid = A.inside(pg, x, j, 1, w, hw, Unit{},
        N.le_trans(1n+j, 1n+Nat.add(len, j), 154n, N.le_add_l(len, j), fit), ok, cap)
      +v = Sd.Byte.to_u32(a)
      +written = W.Wasm.write8(m, pc, Sd.Byte.from_u32(v))
      +st = state(next, ls, x, loc, pg, lm, gs, written)
      +end = state(k, ls, x, loc, pg, lm, gs, W.Wasm.write.bytes(tail, A.cursor(pos, x), written))
      +rem = N.le_rw_l(1n+Nat.add(len, j), Nat.add(len, pos), 154n, N.add_swap(1n, len, j), fit)
      %A.advance(1n, j, x) : {S.msteps(3n+ticks(tail), ts, fs, state(seq(a <> tail, j, k), ls, x, loc, pg, lm, gs, m)) ==
        state(k, ls, x, loc, pg, lm, gs, W.Wasm.write.bytes(tail, _, W.Wasm.write8(m, pc, a))) : S.MStep}
      %Equal.cong(Word(8n), W.Wasm.Bytes, z => W.Wasm.write8(m, pc, z), Sd.Byte.from_u32(v), a, C.low(a)) : {S.msteps(3n+ticks(tail), ts, fs, state(seq(a <> tail, j, k), ls, x, loc, pg, lm, gs, m)) ==
        state(k, ls, x, loc, pg, lm, gs, W.Wasm.write.bytes(tail, A.cursor(pos, x), _)) : S.MStep}
      S.steps.then(3n, ticks(tail), ts, fs, state(seq(a <> tail, j, k), ls, x, loc, pg, lm, gs, m), st, end,
        F.store8.step(ts, fs, U32.from_nat(j), x, v, next, ls, 1n, [], x <> loc, [], pg, lm, gs, m, valid),
        execute(tail, pos, ts, fs, k, ls, x, loc, pg, lm, gs, written, w, hw, ok, cap, rem))
    case Con{+a, Con{+b, Con{+c, Nil{}}}}:
      +tail : List<&2, Word(8n)> = [b, c]

      +len = List.length(&2, Word(8n), tail)
      +pc = A.cursor(j, x)
      +pos : Nat = 1n+j
      +next = seq(tail, pos, k)
      +valid = A.inside(pg, x, j, 1, w, hw, Unit{},
        N.le_trans(1n+j, 1n+Nat.add(len, j), 154n, N.le_add_l(len, j), fit), ok, cap)
      +v = Sd.Byte.to_u32(a)
      +written = W.Wasm.write8(m, pc, Sd.Byte.from_u32(v))
      +st = state(next, ls, x, loc, pg, lm, gs, written)
      +end = state(k, ls, x, loc, pg, lm, gs, W.Wasm.write.bytes(tail, A.cursor(pos, x), written))
      +rem = N.le_rw_l(1n+Nat.add(len, j), Nat.add(len, pos), 154n, N.add_swap(1n, len, j), fit)
      %A.advance(1n, j, x) : {S.msteps(3n+ticks(tail), ts, fs, state(seq(a <> tail, j, k), ls, x, loc, pg, lm, gs, m)) ==
        state(k, ls, x, loc, pg, lm, gs, W.Wasm.write.bytes(tail, _, W.Wasm.write8(m, pc, a))) : S.MStep}
      %Equal.cong(Word(8n), W.Wasm.Bytes, z => W.Wasm.write8(m, pc, z), Sd.Byte.from_u32(v), a, C.low(a)) : {S.msteps(3n+ticks(tail), ts, fs, state(seq(a <> tail, j, k), ls, x, loc, pg, lm, gs, m)) ==
        state(k, ls, x, loc, pg, lm, gs, W.Wasm.write.bytes(tail, A.cursor(pos, x), _)) : S.MStep}
      S.steps.then(3n, ticks(tail), ts, fs, state(seq(a <> tail, j, k), ls, x, loc, pg, lm, gs, m), st, end,
        F.store8.step(ts, fs, U32.from_nat(j), x, v, next, ls, 1n, [], x <> loc, [], pg, lm, gs, m, valid),
        execute(tail, pos, ts, fs, k, ls, x, loc, pg, lm, gs, written, w, hw, ok, cap, rem))
