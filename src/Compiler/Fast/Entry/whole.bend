import Base
import ./budget.bend as Budget
import ../../../Wasm/impl.bend as W
import ./request.bend as Request
import ../../Cir/simulation_numbers.bend as Z
import ../../Cir/simulation_relation.bend as Q
import ../../need_big.bend as N
import ./check.bend as T
import ./words.bend as Words
import ./proof.bend as P
import ./install.bend as L
import ./output_proof.bend as Out
import ./fallback.bend as F
import ./isolated.bend as Iso

import ./choice.bend as Choice
import ./installed.bend as I
import ./schema.bend as ABI
import ./correct.bend as R
import ./host.bend as H

# Observable run after the host writes the Book into its allocated span.
def run(+input: List<&2, Word(8n)>, +template: List<&2, Word(8n)>, +tests: List<&2, T.Check>,
  +a: U32, +m: W.Wasm.Bytes, +n: U32, +len: U32, +w: Nat, +hw: {w == Z.H.W(32n) : Nat},
  +made: {Words.plan(template) == Some{tests} : Maybe<List<&2, T.Check>>},
  +sized: {W.Wasm.length32(input) == Some{n} : Maybe<&2, U32>},
  +templated: {W.Wasm.length32(template) == Some{len} : Maybe<&2, U32>},
  +upper: N.Le(1n+Nat.add(U32.to_nat(n), U32.to_nat(a)), w),
  +ready: {L.eligible(template) == True{} : Bool},
  +fuel: Nat, +ts: List<&2, W.Wasm.Type>, +alloc: W.Wasm.Func, +count: Nat,
  +body: List<&2, W.Wasm.Instr>, +rest: List<&2, W.Wasm.Func>,
  +pg: U32, +lim: U32, +gs: List<&2, Bool>, +fit: {W.Wasm.fits(pg, a, n) == True{} : Bool},
  +lo: N.Le(16n, U32.to_nat(a)), +cap: N.Le(Q.PB(pg), w),
  +large: {U32.is_lt(len, 154) == False{} : Bool},
  +limits: Maybe<&2, W.Wasm.Limits>, +seg: Maybe<&2, W.Wasm.Segment>,
  +guard: F.ok(Iso.funcs(alloc <> W.Wasm.Func{1, count, body} <> rest))) ->
  H.result(Budget.bound(template), fuel, H.run(fuel, ts, alloc, count, L.prefix(template, body), rest, limits, seg, a, n,
      W.Wasm.Memory{pg, lim, gs, W.Wasm.write.bytes(input, a, m)}),
    k => H.run(k, ts, alloc, count, body, rest, limits, seg, a, n,
      W.Wasm.Memory{pg, lim, gs, W.Wasm.write.bytes(input, a, m)}), Request.dispatch(input)):
  +image = W.Wasm.write.bytes(input, a, m)
  H.written(Budget.bound(template), fuel, ts, alloc, count, body, L.prefix(template, body), rest, limits, seg, a, n,
    W.Wasm.Memory{pg, lim, gs, image}, Out.result(a, pg, lim, gs, image), Request.dispatch(input),
    R.run(input, template, tests, a, m, n, len, w, hw, made, sized, templated, upper, ready,
      fuel, H.types(ts), alloc, 1, count, body, rest, pg, lim, gs, fit, lo, cap, large, guard))

def enabled(+input: List<&2, Word(8n)>, +template: List<&2, Word(8n)>,
  +a: U32, +m: W.Wasm.Bytes, +n: U32, +w: Nat, +hw: {w == Z.H.W(32n) : Nat},
  +sized: {W.Wasm.length32(input) == Some{n} : Maybe<&2, U32>},
  +upper: N.Le(1n+Nat.add(U32.to_nat(n), U32.to_nat(a)), w),
  +fuel: Nat, +ts: List<&2, W.Wasm.Type>, +alloc: W.Wasm.Func, +count: Nat,
  +body: List<&2, W.Wasm.Instr>, +rest: List<&2, W.Wasm.Func>,
  +pg: U32, +lim: U32, +gs: List<&2, Bool>, +fit: {W.Wasm.fits(pg, a, n) == True{} : Bool},
  +lo: N.Le(16n, U32.to_nat(a)), +cap: N.Le(Q.PB(pg), w),
  +limits: Maybe<&2, W.Wasm.Limits>, +seg: Maybe<&2, W.Wasm.Segment>,
  +guard: F.ok(Iso.funcs(alloc <> W.Wasm.Func{1, count, body} <> rest))) ->
  H.result(Budget.bound(template), fuel, H.run(fuel, ts, alloc, count, L.prefix(template, body), rest, limits, seg, a, n,
      W.Wasm.Memory{pg, lim, gs, W.Wasm.write.bytes(input, a, m)}),
    k => H.run(k, ts, alloc, count, body, rest, limits, seg, a, n,
      W.Wasm.Memory{pg, lim, gs, W.Wasm.write.bytes(input, a, m)}), Request.dispatch(input)):
  +mem : W.Wasm.Memory = W.Wasm.Memory{pg, lim, gs, W.Wasm.write.bytes(input, a, m)}
  -old : Nat -> W.Wasm.Outcome = k => H.run(k, ts, alloc, count, body, rest, limits, seg, a, n, mem)
  Choice.select(L.eligible(template), W.Wasm.length32(template), Words.plan(template), body,
    code => H.result(Budget.bound(template), fuel, H.run(fuel, ts, alloc, count, code, rest, limits, seg, a, n, mem), old, Request.dispatch(input)),
    (0n, (N.le_zero(Budget.bound(template)), Inl{Equal.cong(Nat, W.Wasm.Outcome, old, fuel, Nat.sub(fuel, 0n), Equal.sym(Nat, Nat.sub(fuel, 0n), fuel, P.sub_zero(fuel)))})),
    +len => +tests => ready => templated => made => large =>
      run(input, template, tests, a, m, n, len, w, hw, made, sized, templated, upper, ready,
        fuel, ts, alloc, count, body, rest, pg, lim, gs, fit, lo, cap, large, limits, seg, guard))

def installed(+input: List<&2, Word(8n)>,
  +a: U32, +m: W.Wasm.Bytes, +n: U32, +w: Nat, +hw: {w == Z.H.W(32n) : Nat},
  +sized: {W.Wasm.length32(input) == Some{n} : Maybe<&2, U32>},
  +upper: N.Le(1n+Nat.add(U32.to_nat(n), U32.to_nat(a)), w),
  +fuel: Nat, +ts: List<&2, W.Wasm.Type>, +alloc: W.Wasm.Func, +count: Nat,
  +body: List<&2, W.Wasm.Instr>, +rest: List<&2, W.Wasm.Func>,
  +pg: U32, +lim: U32, +gs: List<&2, Bool>, +fit: {W.Wasm.fits(pg, a, n) == True{} : Bool},
  +lo: N.Le(16n, U32.to_nat(a)), +cap: N.Le(Q.PB(pg), w),
  +limits: Maybe<&2, W.Wasm.Limits>, +seg: Maybe<&2, W.Wasm.Segment>) ->
  H.result(Budget.bound(ABI.empty()), fuel, W.Wasm.run.written(True{}, fuel,
    W.Wasm.Instance{L.install(H.module(ts, alloc, count, body, rest, limits, seg)),
      W.Wasm.Memory{pg, lim, gs, W.Wasm.write.bytes(input, a, m)}}, a, n),
    k => H.run(k, ts, alloc, count, body, rest, limits, seg, a, n,
      W.Wasm.Memory{pg, lim, gs, W.Wasm.write.bytes(input, a, m)}), Request.dispatch(input)):
  +mem : W.Wasm.Memory = W.Wasm.Memory{pg, lim, gs, W.Wasm.write.bytes(input, a, m)}
  -old : Nat -> W.Wasm.Outcome = k => H.run(k, ts, alloc, count, body, rest, limits, seg, a, n, mem)
  +base = H.module(ts, alloc, count, body, rest, limits, seg)
  -goal : W.Wasm.Module -> Data = x => H.result(Budget.bound(ABI.empty()), fuel,
    W.Wasm.run.written(True{}, fuel, W.Wasm.Instance{x, mem}, a, n), old, Request.dispatch(input))
  Choice.branch(Iso.funcs(H.table(alloc, count, body, rest)), goal(L.install(base)),
    +yes =>
      (%Equal.sym(W.Wasm.Module, L.install(base), H.module(ts, alloc, count, L.prefix(ABI.empty(), body), rest, limits, seg),
        I.installed(ts, alloc, count, body, rest, limits, seg, yes)) : goal(_)
      enabled(input, ABI.empty(), a, m, n, w, hw, sized, upper, fuel, ts, alloc, count, body, rest,
        pg, lim, gs, fit, lo, cap, limits, seg, yes)),
    no =>
      (%Equal.sym(W.Wasm.Module, L.install(base), base, I.unchanged(ts, alloc, count, body, rest, limits, seg, no)) : goal(_)
      (0n, (N.le_zero(Budget.bound(ABI.empty())), Inl{Equal.cong(Nat, W.Wasm.Outcome, old, fuel, Nat.sub(fuel, 0n), Equal.sym(Nat, Nat.sub(fuel, 0n), fuel, P.sub_zero(fuel)))}))))
