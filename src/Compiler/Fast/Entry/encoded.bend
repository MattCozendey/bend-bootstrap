import Base
import ../../../Shared/shared.bend as Sd
import ../../../Wasm/impl.bend as W
import ../../Cir/impl.bend as C
import ../../Cir/module_round_trip.bend as R
import ../../need_big.bend as N
import ./host.bend as H
import ./isolated.bend as Iso
import ./install.bend as L
import ./link.bend as Link

def types(+ts: List<&2, W.Wasm.Type>) -> List<&2, Word(8n)>:
  C.Wasm.encode.vec(C.Wasm.encode.len(W.Wasm.Type, ts), C.Wasm.encode.functypes(ts))

def indices(+fs: List<&2, W.Wasm.Func>) -> List<&2, Word(8n)>:
  C.Wasm.encode.vec(C.Wasm.encode.len(W.Wasm.Func, fs), C.Wasm.encode.indices(fs))

def codes(+fs: List<&2, W.Wasm.Func>) -> List<&2, Word(8n)>:
  C.Wasm.encode.vec(C.Wasm.encode.len(W.Wasm.Func, fs), C.Wasm.encode.codes(fs))

def segment(data: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Sd.Byte.from_u32(1) <> Sd.Byte.from_u32(0) <> Sd.Byte.from_u32(65) <>
    List.append(&2, Word(8n), C.Wasm.encode.sleb(16), Sd.Byte.from_u32(11) <> C.Wasm.encode.sized(data))

def fits(bytes: List<&2, Word(8n)>, m: U32) -> Data:
  N.Le(List.length(&2, Word(8n), bytes), U32.to_nat(m))

def functions(+fs: List<&2, W.Wasm.Func>) -> List<&2, W.Wasm.Func>:
  L.functions(Iso.funcs(fs), fs)

def memory(+p: U32) ->
  {R.fits.bytes(Sd.Byte.from_u32(1) <> Sd.Byte.from_u32(0) <> C.Wasm.encode.uleb(p)) == True{} : Bool}:
  +n = List.length(&2, Word(8n), C.Wasm.encode.uleb(p))
  R.fits.of_le(Sd.Byte.from_u32(1) <> Sd.Byte.from_u32(0) <> C.Wasm.encode.uleb(p), 255,
    N.le_trans(2n+n, 7n, U32.to_nat(255), R.ulen(5n, p), Unit{}))

def payload(+data: List<&2, Word(8n)>, +m: U32, h: fits(segment(data), m)) ->
  {R.fits.bytes(data) == True{} : Bool}:
  +prefix = C.Wasm.encode.uleb(C.Wasm.encode.len(Word(8n), data))
  +n = List.length(&2, Word(8n), C.Wasm.encode.sized(data))
  R.fits.of_le(data, m, N.le_trans(List.length(&2, Word(8n), data), n, U32.to_nat(m), R.le.tail(prefix, data),
    N.le_trans(n, 5n+n, U32.to_nat(m), N.le_add_l(5n, n), h)))

def locals(flag: Bool, +alloc: W.Wasm.Func, +count: Nat, +body: List<&2, W.Wasm.Instr>, +fs: List<&2, W.Wasm.Func>,
  +w: U32, h: R.all.locals(H.table(alloc, count, body, fs), w)) ->
  R.all.locals(L.functions(flag, H.table(alloc, count, body, fs)), w):
  match flag alloc:
    case False{} W.Wasm.Func{_, _, _}: h
    case True{} W.Wasm.Func{_, _, _}: h

# The vector length encoder consumes eight functions per iteration.
def preserved(flag: Bool, +alloc: W.Wasm.Func, +count: Nat, +body: List<&2, W.Wasm.Instr>, +fs: List<&2, W.Wasm.Func>) ->
  {indices(L.functions(flag, H.table(alloc, count, body, fs))) == indices(H.table(alloc, count, body, fs)) : List<&2, Word(8n)>}:
  match flag alloc fs:
    case False{} W.Wasm.Func{_, _, _} _: {==}
    case True{} W.Wasm.Func{_, _, _} Nil{}: {==}
    case True{} W.Wasm.Func{_, _, _} Con{_, Nil{}}: {==}
    case True{} W.Wasm.Func{_, _, _} Con{_, Con{_, Nil{}}}: {==}
    case True{} W.Wasm.Func{_, _, _} Con{_, Con{_, Con{_, Nil{}}}}: {==}
    case True{} W.Wasm.Func{_, _, _} Con{_, Con{_, Con{_, Con{_, Nil{}}}}}: {==}
    case True{} W.Wasm.Func{_, _, _} Con{_, Con{_, Con{_, Con{_, Con{_, Nil{}}}}}}: {==}
    case True{} W.Wasm.Func{_, _, _} Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, _}}}}}}: {==}

# The guard may enlarge the code section. All other section bounds and
# the local-count bound belong to the original compiler.
def encoded(+bytes: List<&2, Word(8n)>, +ts: List<&2, W.Wasm.Type>, +alloc: W.Wasm.Func, +count: Nat,
  +body: List<&2, W.Wasm.Instr>, +fs: List<&2, W.Wasm.Func>, +p: U32, +data: List<&2, Word(8n)>,
  +m: U32, +w: U32, +ew: {w == 50000 : U32},
  +read: {W.Wasm.decode.module(bytes) ==
    Some{H.module(ts, alloc, count, body, fs, Some{W.Wasm.Limits{p}}, Some{W.Wasm.Segment{16, data}})} : Maybe<&2, W.Wasm.Module>},
  +ht: fits(types(H.types(ts)), m), +hf: fits(indices(H.table(alloc, count, body, fs)), m),
  +hc: fits(codes(functions(H.table(alloc, count, body, fs))), m), +hd: fits(segment(data), m),
  hl: R.all.locals(H.table(alloc, count, body, fs), w)) ->
  {W.Wasm.decode.module(Link.main(bytes)) ==
    Some{L.install(H.module(ts, alloc, count, body, fs, Some{W.Wasm.Limits{p}}, Some{W.Wasm.Segment{16, data}}))} : Maybe<&2, W.Wasm.Module>}:
  +source = H.module(ts, alloc, count, body, fs, Some{W.Wasm.Limits{p}}, Some{W.Wasm.Segment{16, data}})
  +old = H.table(alloc, count, body, fs)
  +new = functions(old)
  +flag = Iso.funcs(old)
  +idx = preserved(flag, alloc, count, body, fs)
  %Equal.sym(Maybe<&2, W.Wasm.Module>, W.Wasm.decode.module(bytes), Some{source}, read) :
    {W.Wasm.decode.module(Link.encode(_)) == Some{L.install(source)} : Maybe<&2, W.Wasm.Module>}
  R.round.with.of(H.types(ts), new, p, data, m, w, ew, ht,
    (%Equal.sym(List<&2, Word(8n)>, indices(new), indices(old), idx) : fits(_, m)
     hf), memory(p), hc, R.fits.of_le(segment(data), m, hd), payload(data, m, hd),
    locals(flag, alloc, count, body, fs, w, hl))
