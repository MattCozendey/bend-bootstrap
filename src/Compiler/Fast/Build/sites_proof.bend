import Base
import ../../../Wasm/impl.bend as W
import ../Native/impl.bend as N
import ../Native/spec.bend as V
import ../Native/proof.bend as VP
import ../Packed/impl.bend as P
import ../../Cir/simulation_relation.bend as Q
import ../../Cir/simulation_steps.bend as S
import ../Writer/spec.bend as L
import ../Writer/proof.bend as J
import ./spec.bend as T
import ./sites.bend as U

def unchanged(+xs: List<&2, L.Batch>, +addr: U32, +m: W.Wasm.Bytes, h: U.clear(xs, addr)) ->
  {P.load(T.apply(xs, m), addr) == P.load(m, addr) : U32}:
  match xs:
    case Nil{}: {==}
    case Con{L.Batch{_, +ws}, +rest}:
      (apart, later) = h
      +u = L.flush(m, ws)
      Equal.trans(U32, P.load(T.apply(rest, u), addr), P.load(u, addr), P.load(m, addr),
        unchanged(rest, addr, u, later), J.untouched(ws, m, addr, apart))

def U.read(xs, n, d, end, m, h):
  match xs n:
    case Nil{} +k:
      Empty.absurd({L.load(d, m, 9, U.offset(k, end)) == U.handle(k, []) : U32}, h)
    case Con{T.Round{+id, _, _, _, +names, +rows}, +rest} 0n:
      +at = U32.sub(end, 4)
      +addr = L.addr(d, 9, at)
      +u = L.flush(m, List.append(&2, L.Store, rows, names))
      +w = W.Wasm.write32(u, addr, id)
      +later = T.batches(rest, d, at)
      Equal.trans(U32, P.load(T.apply(later, w), addr), P.load(w, addr), id,
        unchanged(later, addr, w, h), J.written(u, addr, id, addr, id, ({==}, {==})))
    case Con{T.Round{+id, _, _, _, +names, +rows}, +rest} 1n+k:
      +at = U32.sub(end, 4)
      U.read(rest, k, d, at, L.flush(m, T.stores(d, at, id, names, rows)), h)

def bound(+xs: List<&2, T.Round>, +n: Nat, +d: U32, +full: Bool, +pg: U32, +end: U32, +prev: U32,
  +m: W.Wasm.Bytes, h: U.safe(xs, n, d, end), calls: T.valid(d, full, pg, end, prev, m, xs)) ->
  {W.Wasm.inside(pg, U.offset(n, end), N.col(d, 9), 4) == True{} : Bool}:
  match xs n:
    case Nil{} +k:
      Empty.absurd({W.Wasm.inside(pg, U.offset(k, end), N.col(d, 9), 4) == True{} : Bool}, h)
    case Con{T.Round{_, _, _, _, _, _}, _} 0n:
      (_, (((_, (_, ok)), _), _)) = calls
      ok
    case Con{T.Round{+id, _, _, _, +names, +rows}, +rest} 1n+k:
      (_, (_, later)) = calls
      +at = U32.sub(end, 4)
      bound(rest, k, d, full, pg, at, id, L.flush(m, T.stores(d, at, id, names, rows)), h, later)

def U.resolve(xs, n, d, full, pg, end, m, h, calls, fits, k, ls, r, stk, loc, cs):
  +at = U.offset(n, end)
  +w = U.image(xs, d, end, m)
  +id = L.load(d, w, 9, at)
  +eq = U.read(xs, n, d, end, m, h)
  +ids = N.col(d, 9)
  +rows = N.col(d, 4)
  +input = bound(xs, n, d, full, pg, end, 0, m, h, calls)
  +ok = Equal.trans(Bool, W.Wasm.inside(pg, id, rows, 4), W.Wasm.inside(pg, U.handle(n, xs), rows, 4), True{},
    Equal.cong(U32, Bool, i => W.Wasm.inside(pg, i, rows, 4), id, U.handle(n, xs), eq), fits)
  %eq : {T.steps(d, full, 2n, Q.Cfg(N.resolve(ids, rows, k), ls, r, at <> stk, loc, cs, T.mem(pg, w))) ==
    Q.Cfg(k, ls, r, L.load(d, w, 4, _) <> stk, loc, cs, T.mem(pg, w)) : S.MStep}
  V.resolve(T.types(), T.funcs(d, full), ids, rows, at, k, ls, r, stk, loc, cs, pg, pg, [], w, input, ok)
