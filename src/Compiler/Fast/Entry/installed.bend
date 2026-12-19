import Base
import ../../../Wasm/impl.bend as W
import ./host.bend as H
import ./install.bend as L
import ./isolated.bend as Iso
import ./schema.bend as ABI

# The guard changes only the body of run. Both branches keep its
# type and locals, every other function, and the entire memory image.
def choose(ok: Bool, ts: List<&2, W.Wasm.Type>, alloc: W.Wasm.Func, count: Nat, body: List<&2, W.Wasm.Instr>,
  fs: List<&2, W.Wasm.Func>, lim: Maybe<&2, W.Wasm.Limits>, seg: Maybe<&2, W.Wasm.Segment>) -> W.Wasm.Module:
  W.Wasm.Module{H.types(ts), L.functions(ok, H.table(alloc, count, body, fs)), lim,
    [W.Wasm.Export.memory{W.Wasm.name.memory()}, W.Wasm.Export.func{W.Wasm.name.alloc(), 0},
     W.Wasm.Export.func{W.Wasm.name.run(), 1}], seg}

def installed(+ts: List<&2, W.Wasm.Type>, +alloc: W.Wasm.Func, +count: Nat, +body: List<&2, W.Wasm.Instr>,
  +fs: List<&2, W.Wasm.Func>, +lim: Maybe<&2, W.Wasm.Limits>, +seg: Maybe<&2, W.Wasm.Segment>,
  h: {Iso.funcs(H.table(alloc, count, body, fs)) == True{} : Bool}) ->
  {L.install(H.module(ts, alloc, count, body, fs, lim, seg)) ==
    H.module(ts, alloc, count, L.prefix(ABI.empty(), body), fs, lim, seg) : W.Wasm.Module}:
  Equal.cong(Bool, W.Wasm.Module, ok => choose(ok, ts, alloc, count, body, fs, lim, seg),
    Iso.funcs(H.table(alloc, count, body, fs)), True{}, h)

def unchanged(+ts: List<&2, W.Wasm.Type>, +alloc: W.Wasm.Func, +count: Nat, +body: List<&2, W.Wasm.Instr>,
  +fs: List<&2, W.Wasm.Func>, +lim: Maybe<&2, W.Wasm.Limits>, +seg: Maybe<&2, W.Wasm.Segment>,
  h: {Iso.funcs(H.table(alloc, count, body, fs)) == False{} : Bool}) ->
  {L.install(H.module(ts, alloc, count, body, fs, lim, seg)) ==
    H.module(ts, alloc, count, body, fs, lim, seg) : W.Wasm.Module}:
  Equal.cong(Bool, W.Wasm.Module, ok => choose(ok, ts, alloc, count, body, fs, lim, seg),
    Iso.funcs(H.table(alloc, count, body, fs)), False{}, h)
