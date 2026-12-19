import Base
import ../../../Wasm/impl.bend as W
import ../../Cir/module_round_trip.bend as R
import ./module_valid.bend as V
import ./host.bend as H
import ./encoded.bend as E
import ./install.bend as L
import ./link.bend as Link

# Memory and segment initialization use exactly the core's parameters.
def load(+bytes: List<&2, Word(8n)>, +ts: List<&2, W.Wasm.Type>, +alloc: W.Wasm.Func, +count: Nat,
  +body: List<&2, W.Wasm.Instr>, +fs: List<&2, W.Wasm.Func>, +p: U32, +data: List<&2, Word(8n)>,
  +m: U32, +w: U32, +ew: {w == 50000 : U32},
  +read: {W.Wasm.decode.module(bytes) ==
    Some{H.module(ts, alloc, count, body, fs, Some{W.Wasm.Limits{p}}, Some{W.Wasm.Segment{16, data}})} : Maybe<&2, W.Wasm.Module>},
  +ht: E.fits(E.types(H.types(ts)), m), +hf: E.fits(E.indices(H.table(alloc, count, body, fs)), m),
  +hc: E.fits(E.codes(E.functions(H.table(alloc, count, body, fs))), m), +hd: E.fits(E.segment(data), m),
  hl: R.all.locals(H.table(alloc, count, body, fs), w),
  +zero: {U32.is_lt(0, U32.from_nat(Nat.add(2n, count))) == True{} : Bool},
  one: {U32.is_lt(1, U32.from_nat(Nat.add(2n, count))) == True{} : Bool},
  +pages: U32, +gs: List<&2, Bool>,
  valid: {W.Wasm.valid.module(H.module(ts, alloc, count, body, fs, Some{W.Wasm.Limits{p}}, Some{W.Wasm.Segment{16, data}})) == True{} : Bool}) ->
  {W.Wasm.instantiate(Link.main(bytes), pages, gs) ==
    W.Wasm.instantiate.sized(W.Wasm.memory.of(Some{W.Wasm.Limits{p}}, pages, gs), Some{W.Wasm.Segment{16, data}},
      L.install(H.module(ts, alloc, count, body, fs, Some{W.Wasm.Limits{p}}, Some{W.Wasm.Segment{16, data}}))) : W.Wasm.Made}:
  +seg : Maybe<&2, W.Wasm.Segment> = Some{W.Wasm.Segment{16, data}}
  +lim : W.Wasm.Limits = W.Wasm.Limits{p}
  +base = H.module(ts, alloc, count, body, fs, Some{lim}, seg)
  +new = L.install(base)
  +ok = Equal.trans(Bool, W.Wasm.valid.module(new), W.Wasm.valid.module(base), True{},
    V.module(ts, alloc, count, body, fs, lim, seg, zero, one), valid)
  %Equal.sym(Maybe<&2, W.Wasm.Module>, W.Wasm.decode.module(Link.main(bytes)), Some{new},
    E.encoded(bytes, ts, alloc, count, body, fs, p, data, m, w, ew, read, ht, hf, hc, hd, hl)) :
    {W.Wasm.instantiate.decoded(_, pages, gs) == W.Wasm.instantiate.valid(True{}, new, pages, gs) : W.Wasm.Made}
  Equal.cong(Bool, W.Wasm.Made, b => W.Wasm.instantiate.valid(b, new, pages, gs), W.Wasm.valid.module(new), True{}, ok)
