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

import ../../Cir/simulation_start_memory.bend as B
import ./output_steps.bend as T
import ../Nil/emit.bend as E

def publish(+x: U32, m: W.Wasm.Bytes) -> W.Wasm.Bytes:
  W.Wasm.write32(W.Wasm.write32(m, 0, x), 4, 154)

def result(+x: U32, pg: U32, lm: U32, gs: List<&2, Bool>, m: W.Wasm.Bytes) -> W.Wasm.Memory:
  W.Wasm.Memory{pg, lm, gs, publish(x, W.Wasm.write.bytes(E.bytes(), x, m))}

def header(+x: U32, +pg: U32, +ok: N.Le(Nat.add(U32.to_nat(x), 154n), Q.PB(pg))) -> N.Le(8n, Q.PB(pg)):
  N.le_trans(8n, 154n, Q.PB(pg), Unit{},
    N.le_trans(154n, Nat.add(U32.to_nat(x), 154n), Q.PB(pg), N.le_add_l(U32.to_nat(x), 154n), ok))

def preserved(+x: U32, +m: W.Wasm.Bytes, +w: Nat, +hw: {w == Z.H.W(32n) : Nat},
  +lo: N.Le(16n, U32.to_nat(x)), +hi: N.Le(155n+U32.to_nat(x), w)) ->
  {W.Wasm.read.bytes(154n, publish(x, m), x) == Q.RB(154n, m, x) : List<&2, Word(8n)>}:
  +a = U32.to_nat(x)
  +u = W.Wasm.write32(m, 0, x)
  +v = publish(x, m)
  +bound = N.weaken(154n+a, w, hi)
  +fit = F.w16(w, hw)
  +h4 = N.le_trans(4n, 16n, w, Unit{}, fit)
  +h8 = N.le_trans(8n, 16n, w, Unit{}, fit)
  +s4 = N.le_trans(4n, 16n, a, Unit{}, lo)
  +s8 = N.le_trans(8n, 16n, a, Unit{}, lo)
  Equal.trans(List<&2, Word(8n)>, W.Wasm.read.bytes(154n, v, x), Q.RB(154n, v, x), Q.RB(154n, m, x),
    F.rb.read(154n, v, x), Equal.trans(List<&2, Word(8n)>, Q.RB(154n, v, x), Q.RB(154n, u, x), Q.RB(154n, m, x),
      F.RB.w32(154n, u, 4, 154, x, a, {==}, w, hw, h8, bound, Inr{s8}),
      F.RB.w32(154n, m, 0, x, x, a, {==}, w, hw, h4, bound, Inr{s4})))

def output(+x: U32, +pg: U32, +lm: U32, +gs: List<&2, Bool>, +m: W.Wasm.Bytes, +w: Nat, +hw: {w == Z.H.W(32n) : Nat},
  +lo: N.Le(16n, U32.to_nat(x)), +hi: N.Le(155n+U32.to_nat(x), w),
  +ok: N.Le(Nat.add(U32.to_nat(x), 154n), Q.PB(pg)), +cap: N.Le(Q.PB(pg), w)) ->
  {W.Wasm.run.output(result(x, pg, lm, gs, m)) == W.Wasm.Outcome.result{E.bytes()} : W.Wasm.Outcome}:
  +b = W.Wasm.write.bytes(E.bytes(), x, m)
  +u = W.Wasm.write32(b, 0, x)
  +v = publish(x, b)
  +f8 = F.fits.ok(pg, 0, 8, w, hw, Unit{}, header(x, pg, ok), cap)
  +fx = F.fits.ok(pg, x, 154, w, hw, Unit{}, ok, cap)
  +vx = Equal.trans(U32, Y.V32(v, 0), Y.V32(u, 0), x, Y.V32.out32(u, 4, 154, 0, F.d04()), Y.V32.same(b, 0, x))
  Equal.trans(W.Wasm.Outcome, W.Wasm.run.output(result(x, pg, lm, gs, m)),
    W.Wasm.Outcome.result{W.Wasm.read.bytes(154n, v, x)}, W.Wasm.Outcome.result{E.bytes()},
    F.out.ok(pg, lm, gs, v, x, 154, f8, vx, Y.V32.same(u, 4, 154), fx),
    Equal.cong(List<&2, Word(8n)>, W.Wasm.Outcome, z => W.Wasm.Outcome.result{z}, W.Wasm.read.bytes(154n, v, x), E.bytes(),
      Equal.trans(List<&2, Word(8n)>, W.Wasm.read.bytes(154n, v, x), Q.RB(154n, b, x), E.bytes(),
        preserved(x, b, w, hw, lo, hi), B.rb.wb(E.bytes(), x, m, U32.to_nat(x), {==}, w, hw, hi))))

def exit(+ts: List<&2, W.Wasm.Type>, +fs: List<&2, W.Wasm.Func>, +rest: List<&2, W.Wasm.Instr>,
  +after: List<&2, W.Wasm.Instr>, +x: U32, +loc: List<&2, U32>, +pg: U32, +lm: U32, +gs: List<&2, Bool>,
  +m: W.Wasm.Bytes, +w: Nat, +hw: {w == Z.H.W(32n) : Nat},
  +ok: N.Le(Nat.add(U32.to_nat(x), 154n), Q.PB(pg)), +cap: N.Le(Q.PB(pg), w)) ->
  {S.msteps(8n, ts, fs, T.state(List.append(&2, W.Wasm.Instr, O.finish(), rest), [W.Wasm.Label{0n, None{}, after, 0n}],
    x, loc, pg, lm, gs, m)) == S.MStep.done{[0], W.Wasm.Memory{pg, lm, gs, publish(x, m)}} : S.MStep}:
  +ls : List<&2, W.Wasm.Label> = [W.Wasm.Label{0n, None{}, after, 0n}]
  +u = W.Wasm.write32(m, 0, x)
  +k : List<&2, W.Wasm.Instr> = W.Wasm.Instr.const{0} <> W.Wasm.Instr.br{1} <> rest
  +k1 : List<&2, W.Wasm.Instr> = W.Wasm.Instr.const{0} <> W.Wasm.Instr.const{154} <> W.Wasm.Instr.store{4} <> k
  +start = T.state(List.append(&2, W.Wasm.Instr, O.finish(), rest), ls, x, loc, pg, lm, gs, m)
  +mid = T.state(k1, ls, x, loc, pg, lm, gs, u)
  +last = T.state(k, ls, x, loc, pg, lm, gs, publish(x, m))
  +done : S.MStep = S.MStep.done{[0], W.Wasm.Memory{pg, lm, gs, publish(x, m)}}
  +h8 = header(x, pg, ok)
  +h4 = N.le_trans(4n, 8n, Q.PB(pg), Unit{}, h8)
  S.steps.then(3n, 5n, ts, fs, start, mid, done,
    F.store.step(ts, fs, 0, 0, x, k1, ls, 1n, [], x <> loc, [], pg, lm, gs, m,
      Z.inside.le(pg, 0, 0, 4, w, hw, Unit{}, h4, cap)),
    S.steps.then(3n, 2n, ts, fs, mid, last, done,
      F.store.step(ts, fs, 4, 0, 154, k, ls, 1n, [], x <> loc, [], pg, lm, gs, u,
        Z.inside.le(pg, 0, 4, 4, w, hw, Unit{}, h8, cap)), {==}))

def hit(+ts: List<&2, W.Wasm.Type>, +fs: List<&2, W.Wasm.Func>, +rest: List<&2, W.Wasm.Instr>,
  +after: List<&2, W.Wasm.Instr>, +x: U32, +loc: List<&2, U32>, +pg: U32, +lm: U32, +gs: List<&2, Bool>,
  +m: W.Wasm.Bytes, +w: Nat, +hw: {w == Z.H.W(32n) : Nat},
  +lo: N.Le(16n, U32.to_nat(x)), +hi: N.Le(155n+U32.to_nat(x), w),
  +ok: N.Le(Nat.add(U32.to_nat(x), 154n), Q.PB(pg)), +cap: N.Le(Q.PB(pg), w)) ->
  S.P2({S.msteps(128n, ts, fs, Q.Cfg(List.append(&2, W.Wasm.Instr, O.code(), rest), [W.Wasm.Label{0n, None{}, after, 0n}],
    1n, [], x <> loc, [], W.Wasm.Memory{pg, lm, gs, m})) == S.MStep.done{[0], result(x, pg, lm, gs, m)} : S.MStep},
    {W.Wasm.run.output(result(x, pg, lm, gs, m)) == W.Wasm.Outcome.result{E.bytes()} : W.Wasm.Outcome}):
  +ls : List<&2, W.Wasm.Label> = [W.Wasm.Label{0n, None{}, after, 0n}]
  +k = List.append(&2, W.Wasm.Instr, O.finish(), rest)
  +start = T.state(T.seq(E.bytes(), 0n, k), ls, x, loc, pg, lm, gs, m)
  +b = W.Wasm.write.bytes(E.bytes(), x, m)
  +mid = T.state(k, ls, x, loc, pg, lm, gs, b)
  +done : S.MStep = S.MStep.done{[0], result(x, pg, lm, gs, m)}
  (S.steps.then(120n, 8n, ts, fs, start, mid, done,
    (%Y.U32.add_zero(x) : {S.msteps(120n, ts, fs, start) ==
      T.state(k, ls, x, loc, pg, lm, gs, W.Wasm.write.bytes(E.bytes(), _, m)) : S.MStep}
     T.execute(E.bytes(), 0n, ts, fs, k, ls, x, loc, pg, lm, gs, m, w, hw, ok, cap, Unit{})),
    exit(ts, fs, rest, after, x, loc, pg, lm, gs, b, w, hw, ok, cap)),
    output(x, pg, lm, gs, m, w, hw, lo, hi, ok, cap))
