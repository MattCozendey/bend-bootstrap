# A guard that forbids nothing, on the resident WASM machine
# ==========================================================
#
# The machine looks at the ranges and the views of the pair only with Live.safe. So with a guard that forbids nothing it does what it
# does in a pair without ranges.
# LEMMA drive.same: so with Free of the guard, for each machine, input and fuel.
# LEMMA drive.is_free: so with the premise of raw_loop.bend.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../Pair/Model/host.bend as H
import ../../../Pair/Model/proofs/free.bend as Fr
import ../../../shared/target.bend as T
import ../../../shared/outcome.bend as Oc
import ../shared/shared/syntax.bend as Sx
import ../shared/shared/memory.bend as Mm
import ../shared/exec.bend as Ex
import ../impl.bend as W
import ../host.bend as Wh
import ./calls.bend as Ca


# An access
# ---------

def allows.same(+k: Nat, +t: H.Regions(), +ps: H.Ports(), +h: Fr.Free(k, t, ps), +x: U32, +w: Bool, +lo: Nat, +hi: Nat, +m: U32, +a: Nat, +n: Nat) -> {Wh.Wasm.allows(Wh.Wasm.Window{x, w, lo, hi, H.Live{k, t, ps}}, m, a, n) == Wh.Wasm.allows(Wh.Wasm.Window{x, w, lo, hi, H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}}}, m, a, n) : Bool}:
  Equal.cong(Bool, Bool, z => Bool.not(U32.is_eq(x, m)) || (z && (Nat.is_eq(n, 0n) || Nat.is_le(Nat.add(a, n), lo) || Nat.is_le(hi, a))), H.Live.safe(H.Live{k, t, ps}, a, n), H.Live.safe(H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}}, a, n), Fr.live.same(k, t, ps, h, a, n))

def offset.same(+k: Nat, +t: H.Regions(), +ps: H.Ports(), +h: Fr.Free(k, t, ps), +x: U32, w: Bool, +lo: Nat, +hi: Nat, v: Sx.Wasm.Value, j: Nat, +o: Word(64n)) -> {Wh.Wasm.offset(Wh.Wasm.Window{x, w, lo, hi, H.Live{k, t, ps}}, v, j, o) == Wh.Wasm.offset(Wh.Wasm.Window{x, w, lo, hi, H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}}}, v, j, o) : Nat}:
  match w v j:
    case True{} Sx.Wasm.Value.i32{_} 0n: {==}
    case True{} Sx.Wasm.Value.i32{_} 1n+_: {==}
    case True{} Sx.Wasm.Value.i64{_} 0n: {==}
    case True{} Sx.Wasm.Value.i64{_} 1n+_: {==}
    case True{} Sx.Wasm.Value.f32{_} 0n: {==}
    case True{} Sx.Wasm.Value.f32{_} 1n+_: {==}
    case True{} Sx.Wasm.Value.f64{_} 0n: {==}
    case True{} Sx.Wasm.Value.f64{_} 1n+_: {==}
    case True{} Sx.Wasm.Value.v128{_} 0n: {==}
    case True{} Sx.Wasm.Value.v128{_} 1n+_: {==}
    case True{} Sx.Wasm.Value.null{_} 0n: {==}
    case True{} Sx.Wasm.Value.null{_} 1n+_: {==}
    case True{} Sx.Wasm.Value.func{_} 0n: {==}
    case True{} Sx.Wasm.Value.func{_} 1n+_: {==}
    case True{} Sx.Wasm.Value.exn{_} 0n: {==}
    case True{} Sx.Wasm.Value.exn{_} 1n+_: {==}
    case True{} Sx.Wasm.Value.extern{_} 0n: {==}
    case True{} Sx.Wasm.Value.extern{_} 1n+_: {==}
    case False{} Sx.Wasm.Value.i32{_} 0n: {==}
    case False{} Sx.Wasm.Value.i32{_} 1n+_: {==}
    case False{} Sx.Wasm.Value.i64{_} 0n: {==}
    case False{} Sx.Wasm.Value.i64{_} 1n+_: {==}
    case False{} Sx.Wasm.Value.f32{_} 0n: {==}
    case False{} Sx.Wasm.Value.f32{_} 1n+_: {==}
    case False{} Sx.Wasm.Value.f64{_} 0n: {==}
    case False{} Sx.Wasm.Value.f64{_} 1n+_: {==}
    case False{} Sx.Wasm.Value.v128{_} 0n: {==}
    case False{} Sx.Wasm.Value.v128{_} 1n+_: {==}
    case False{} Sx.Wasm.Value.null{_} 0n: {==}
    case False{} Sx.Wasm.Value.null{_} 1n+_: {==}
    case False{} Sx.Wasm.Value.func{_} 0n: {==}
    case False{} Sx.Wasm.Value.func{_} 1n+_: {==}
    case False{} Sx.Wasm.Value.exn{_} 0n: {==}
    case False{} Sx.Wasm.Value.exn{_} 1n+_: {==}
    case False{} Sx.Wasm.Value.extern{_} 0n: {==}
    case False{} Sx.Wasm.Value.extern{_} 1n+_: {==}

def store.same(+k: Nat, +t: H.Regions(), +ps: H.Ports(), +h: Fr.Free(k, t, ps), +x: U32, +w: Bool, +lo: Nat, +hi: Nat, ma: Sx.Wasm.Memarg, +bits: Maybe<&2, Nat>, stack: List<&2, Sx.Wasm.Value>) -> {Wh.Wasm.store(Wh.Wasm.Window{x, w, lo, hi, H.Live{k, t, ps}}, ma, bits, stack) == Wh.Wasm.store(Wh.Wasm.Window{x, w, lo, hi, H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}}}, ma, bits, stack) : Bool}:
  match ma stack:
    case Sx.Wasm.Memarg{+m, _, +o} Con{+v, Con{+y, _}}:
      +a = Word.to_nat(64n, Ex.Wasm.addr(y))
      +j = Ex.Wasm.store.kind(bits, v)
      Equal.trans(Bool, Wh.Wasm.allows(Wh.Wasm.Window{x, w, lo, hi, H.Live{k, t, ps}}, m, Nat.add(a, Wh.Wasm.offset(Wh.Wasm.Window{x, w, lo, hi, H.Live{k, t, ps}}, y, j, o)), Wh.Wasm.width(bits, v)), Wh.Wasm.allows(Wh.Wasm.Window{x, w, lo, hi, H.Live{k, t, ps}}, m, Nat.add(a, Wh.Wasm.offset(Wh.Wasm.Window{x, w, lo, hi, H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}}}, y, j, o)), Wh.Wasm.width(bits, v)), Wh.Wasm.allows(Wh.Wasm.Window{x, w, lo, hi, H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}}}, m, Nat.add(a, Wh.Wasm.offset(Wh.Wasm.Window{x, w, lo, hi, H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}}}, y, j, o)), Wh.Wasm.width(bits, v)),
        Equal.cong(Nat, Bool, z => Wh.Wasm.allows(Wh.Wasm.Window{x, w, lo, hi, H.Live{k, t, ps}}, m, Nat.add(a, z), Wh.Wasm.width(bits, v)), Wh.Wasm.offset(Wh.Wasm.Window{x, w, lo, hi, H.Live{k, t, ps}}, y, j, o), Wh.Wasm.offset(Wh.Wasm.Window{x, w, lo, hi, H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}}}, y, j, o), offset.same(k, t, ps, h, x, w, lo, hi, y, j, o)),
        allows.same(k, t, ps, h, x, w, lo, hi, m, Nat.add(a, Wh.Wasm.offset(Wh.Wasm.Window{x, w, lo, hi, H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}}}, y, j, o)), Wh.Wasm.width(bits, v)))
    case Sx.Wasm.Memarg{_, _, _} Nil{}: {==}
    case Sx.Wasm.Memarg{_, _, _} Con{_, Nil{}}: {==}

def bulk.same(+k: Nat, +t: H.Regions(), +ps: H.Ports(), +h: Fr.Free(k, t, ps), +x: U32, +w: Bool, +lo: Nat, +hi: Nat, +m: U32, stack: List<&2, Sx.Wasm.Value>) -> {Wh.Wasm.bulk(Wh.Wasm.Window{x, w, lo, hi, H.Live{k, t, ps}}, m, stack) == Wh.Wasm.bulk(Wh.Wasm.Window{x, w, lo, hi, H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}}}, m, stack) : Bool}:
  match stack:
    case Con{+n, Con{_, Con{+d, _}}}: allows.same(k, t, ps, h, x, w, lo, hi, m, Word.to_nat(64n, Ex.Wasm.addr(d)), Word.to_nat(64n, Ex.Wasm.addr(n)))
    case Nil{}: {==}
    case Con{_, Nil{}}: {==}
    case Con{_, Con{_, Nil{}}}: {==}

def access.same(+k: Nat, +t: H.Regions(), +ps: H.Ports(), +h: Fr.Free(k, t, ps), +x: U32, +w: Bool, +lo: Nat, +hi: Nat, f: Ex.Wasm.Frame) -> {Wh.Wasm.access(Wh.Wasm.Window{x, w, lo, hi, H.Live{k, t, ps}}, f) == Wh.Wasm.access(Wh.Wasm.Window{x, w, lo, hi, H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}}}, f) : Bool}:
  match f:
    case Ex.Wasm.Frame{Nil{}, _, _, _, _}: {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.const{_}, _}, _, _, _, _}: {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.unop{_, _}, _}, _, _, _, _}: {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.binop{_, _}, _}, _, _, _, _}: {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.eqz{_}, _}, _, _, _, _}: {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.relop{_, _}, _}, _, _, _, _}: {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.cvtop{_, _, _}, _}, _, _, _, _}: {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.vec{_}, _}, _, _, _, _}: {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.ref_null{_}, _}, _, _, _, _}: {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.ref_is_null{}, _}, _, _, _, _}: {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.ref_as_non_null{}, _}, _, _, _, _}: {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.ref_func{_}, _}, _, _, _, _}: {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.nop{}, _}, _, _, _, _}: {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.unreachable{}, _}, _, _, _, _}: {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.drop{}, _}, _, _, _, _}: {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.select{_}, _}, _, _, _, _}: {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.local_get{_}, _}, _, _, _, _}: {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.local_set{_}, _}, _, _, _, _}: {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.local_tee{_}, _}, _, _, _, _}: {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.global_get{_}, _}, _, _, _, _}: {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.global_set{_}, _}, _, _, _, _}: {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.table_get{_}, _}, _, _, _, _}: {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.table_set{_}, _}, _, _, _, _}: {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.table_size{_}, _}, _, _, _, _}: {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.table_grow{_}, _}, _, _, _, _}: {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.table_fill{_}, _}, _, _, _, _}: {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.elem_drop{_}, _}, _, _, _, _}: {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.table_copy{_, _}, _}, _, _, _, _}: {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.table_init{_, _}, _}, _, _, _, _}: {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.load{_, _, _}, _}, _, _, _, _}: {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.store{_, +bits, +ma}, _}, _, _, +stack, _}: store.same(k, t, ps, h, x, w, lo, hi, ma, bits, stack)
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.vload{_, _}, _}, _, _, _, _}: {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.vload_lane{_, _, _}, _}, _, _, _, _}: {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.vstore{+ma}, _}, _, _, +stack, _}: store.same(k, t, ps, h, x, w, lo, hi, ma, None{}, stack)
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.vstore_lane{+j, +ma, _}, _}, _, _, +stack, _}: store.same(k, t, ps, h, x, w, lo, hi, ma, Some{j}, stack)
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.memory_size{_}, _}, _, _, _, _}: {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.memory_grow{_}, _}, _, _, _, _}: {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.memory_fill{+m}, _}, _, _, +stack, _}: bulk.same(k, t, ps, h, x, w, lo, hi, m, stack)
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.memory_copy{+m, _}, _}, _, _, +stack, _}: bulk.same(k, t, ps, h, x, w, lo, hi, m, stack)
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.memory_init{+m, _}, _}, _, _, +stack, _}: bulk.same(k, t, ps, h, x, w, lo, hi, m, stack)
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.data_drop{_}, _}, _, _, _, _}: {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.block{_, _}, _}, _, _, _, _}: {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.loop{_, _}, _}, _, _, _, _}: {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.if{_, _, _}, _}, _, _, _, _}: {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.try_table{_, _, _}, _}, _, _, _, _}: {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.br{_}, _}, _, _, _, _}: {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.br_if{_}, _}, _, _, _, _}: {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.br_table{_, _}, _}, _, _, _, _}: {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.br_on_null{_}, _}, _, _, _, _}: {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.br_on_non_null{_}, _}, _, _, _, _}: {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.return{}, _}, _, _, _, _}: {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.call{_}, _}, _, _, _, _}: {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.call_ref{_}, _}, _, _, _, _}: {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.call_indirect{_, _}, _}, _, _, _, _}: {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.return_call{_}, _}, _, _, _, _}: {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.return_call_ref{_}, _}, _, _, _, _}: {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.return_call_indirect{_, _}, _}, _, _, _, _}: {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.throw{_}, _}, _, _, _, _}: {==}
    case Ex.Wasm.Frame{Con{Sx.Wasm.Instr.throw_ref{}, _}, _, _, _, _}: {==}

# A call
# ------

def SameAll(-u: Ca.Continue(), -v: Ca.Continue()) -> Type:
  @+fs: Ca.Fs() -> @+s: Ex.Wasm.Store -> @+cs: Ca.Cs() -> {u(fs, s, cs) == v(fs, s, cs) : W.Wasm.Call}

def pushed(ok: Bool, +fs: Ca.Fs(), +s: Ex.Wasm.Store, +cs: Ca.Cs(), -u: Ca.Continue(), -v: Ca.Continue(), j: SameAll(u, v)) -> {W.Wasm.call.pushed(ok, fs, s, cs, u) == W.Wasm.call.pushed(ok, fs, s, cs, v) : W.Wasm.Call}:
  match ok:
    case True{}: j(fs)(s)(cs)
    case False{}: {==}

def stepped(st: Ex.Wasm.Step, callers: Ca.Fs(), +cs: Ca.Cs(), +n: Nat, -u: Ca.Continue(), -v: Ca.Continue(), j: SameAll(u, v)) -> {W.Wasm.call.stepped(st, callers, cs, 1n+n, u) == W.Wasm.call.stepped(st, callers, cs, 1n+n, v) : W.Wasm.Call}:
  match st callers:
    case Ex.Wasm.Step.next{+f, +s} +fs: j(Con{f, fs})(s)(cs)
    case Ex.Wasm.Step.call{+callee, +caller, +s} +fs:
      pushed(W.Wasm.grants.call(cs, 2n+List.length(&2, Ex.Wasm.Frame, fs)), Con{callee, Con{caller, fs}}, s, List.drop(&2, Nat, cs, 1n), u, v, j)
    case Ex.Wasm.Step.tail{+callee, +s} +fs: j(Con{callee, fs})(s)(cs)
    case Ex.Wasm.Step.done{+rs, +s} Nil{}: {==}
    case Ex.Wasm.Step.done{+rs, +s} Con{Ex.Wasm.Frame{+code, +labels, +results, +stack, +locals}, +rest}:
      j(Con{Ex.Wasm.Frame{code, labels, results, List.append(&2, Sx.Wasm.Value, List.reverse(&2, Sx.Wasm.Value, rs), stack), locals}, rest})(s)(cs)
    case Ex.Wasm.Step.trap{_} _: {==}
    case Ex.Wasm.Step.throw{_, _} Nil{}: {==}
    case Ex.Wasm.Step.throw{+a, +s} Con{Ex.Wasm.Frame{+code, +labels, +results, +stack, +locals}, +rest}:
      j(Con{Ex.Wasm.Frame{Con{Sx.Wasm.Instr.throw_ref{}, code}, labels, results, Con{Sx.Wasm.Value.exn{a}, stack}, locals}, rest})(s)(cs)

def guarded(ok: Bool, +st: Ex.Wasm.Step, +callers: Ca.Fs(), +s: Ex.Wasm.Store, +cs: Ca.Cs(), +n: Nat, -u: Ca.Continue(), -v: Ca.Continue(), j: SameAll(u, v)) ->
  {Wh.Wasm.guarded(ok, s, st, y => W.Wasm.call.stepped(y, callers, cs, 1n+n, u)) == Wh.Wasm.guarded(ok, s, st, y => W.Wasm.call.stepped(y, callers, cs, 1n+n, v)) : W.Wasm.Call}:
  match ok:
    case True{}: stepped(st, callers, cs, n, u, v, j)
    case False{}: {==}

def walk.same(fuel: Nat, frames: Ca.Fs(), +k: Nat, +t: H.Regions(), +ps: H.Ports(), +h: Fr.Free(k, t, ps), +x: U32, +w: Bool, +lo: Nat, +hi: Nat, +n: Nat, +fx: Ex.Wasm.Fixed, +s: Ex.Wasm.Store, +cs: Ca.Cs()) ->
  {W.Wasm.call.walk(~Wh.Wasm.Window, ~Wh.Wasm.monitor, Wh.Wasm.Window{x, w, lo, hi, H.Live{k, t, ps}}, fuel, n, fx, frames, s, cs) == W.Wasm.call.walk(~Wh.Wasm.Window, ~Wh.Wasm.monitor, Wh.Wasm.Window{x, w, lo, hi, H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}}}, fuel, n, fx, frames, s, cs) : W.Wasm.Call}:
  match fuel frames:
    case 0n _: {==}
    case 1n+_ Nil{}: {==}
    case 1n+(+q) Con{+f, +callers}:
      %access.same(k, t, ps, h, x, w, lo, hi, f) : {W.Wasm.call.walk(~Wh.Wasm.Window, ~Wh.Wasm.monitor, Wh.Wasm.Window{x, w, lo, hi, H.Live{k, t, ps}}, 1n+q, n, fx, Con{f, callers}, s, cs) == Wh.Wasm.guarded(_, s, Ex.Wasm.step(fx, f, s), y => W.Wasm.call.stepped(y, callers, cs, 1n+n, fs => s2 => c => W.Wasm.call.walk(~Wh.Wasm.Window, ~Wh.Wasm.monitor, Wh.Wasm.Window{x, w, lo, hi, H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}}}, q, 1n+n, fx, fs, s2, c))) : W.Wasm.Call}
      guarded(Wh.Wasm.access(Wh.Wasm.Window{x, w, lo, hi, H.Live{k, t, ps}}, f), Ex.Wasm.step(fx, f, s), callers, s, cs, n,
        fs => s2 => c => W.Wasm.call.walk(~Wh.Wasm.Window, ~Wh.Wasm.monitor, Wh.Wasm.Window{x, w, lo, hi, H.Live{k, t, ps}}, q, 1n+n, fx, fs, s2, c), fs => s2 => c => W.Wasm.call.walk(~Wh.Wasm.Window, ~Wh.Wasm.monitor, Wh.Wasm.Window{x, w, lo, hi, H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}}}, q, 1n+n, fx, fs, s2, c),
        +fs => +s2 => +c => walk.same(q, fs, k, t, ps, h, x, w, lo, hi, 1n+n, fx, s2, c))


def function.same(func: Maybe<&2, Sx.Wasm.Func>, +k: Nat, +t: H.Regions(), +ps: H.Ports(), +h: Fr.Free(k, t, ps), +x: U32, +w: Bool, +lo: Nat, +hi: Nat, +fuel: Nat, +fx: Ex.Wasm.Fixed, +args: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store, +cs: Ca.Cs()) -> {Wh.Wasm.function(Wh.Wasm.Window{x, w, lo, hi, H.Live{k, t, ps}}, func, fuel, fx, args, s, cs) == Wh.Wasm.function(Wh.Wasm.Window{x, w, lo, hi, H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}}}, func, fuel, fx, args, s, cs) : Maybe<&2, W.Wasm.Invoked>}:
  match func:
    case None{}: {==}
    case Some{Sx.Wasm.Func{+ty, +ls, +body}}:
      Equal.cong(W.Wasm.Call, Maybe<&2, W.Wasm.Invoked>, c => Wh.Wasm.ran(W.Wasm.invoked(c, fx)),
        W.Wasm.call.with(~Wh.Wasm.Window, ~Wh.Wasm.monitor, Wh.Wasm.Window{x, w, lo, hi, H.Live{k, t, ps}}, fuel, fx, 1n, Sx.Wasm.Func{ty, ls, body}, args, s, cs), W.Wasm.call.with(~Wh.Wasm.Window, ~Wh.Wasm.monitor, Wh.Wasm.Window{x, w, lo, hi, H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}}}, fuel, fx, 1n, Sx.Wasm.Func{ty, ls, body}, args, s, cs),
        pushed(W.Wasm.grants.call(cs, 1n), [Ex.Wasm.Frame{body, Nil{}, 1n, Nil{}, List.append(&2, Sx.Wasm.Value, args, Ex.Wasm.defaults(ls))}], s, List.drop(&2, Nat, cs, 1n),
          fs => s2 => c => W.Wasm.call.walk(~Wh.Wasm.Window, ~Wh.Wasm.monitor, Wh.Wasm.Window{x, w, lo, hi, H.Live{k, t, ps}}, fuel, 0n, fx, fs, s2, c), fs => s2 => c => W.Wasm.call.walk(~Wh.Wasm.Window, ~Wh.Wasm.monitor, Wh.Wasm.Window{x, w, lo, hi, H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}}}, fuel, 0n, fx, fs, s2, c),
          +fs => +s2 => +c => walk.same(fuel, fs, k, t, ps, h, x, w, lo, hi, 0n, fx, s2, c)))

# with the window of an input
def window.same(m: Mm.Wasm.Mem, func: Maybe<&2, Sx.Wasm.Func>, +k: Nat, +t: H.Regions(), +ps: H.Ports(), +h: Fr.Free(k, t, ps), +x: U32, +a: U32, +n: U32, +fuel: Nat, +fx: Ex.Wasm.Fixed, +args: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store, +cs: Ca.Cs()) ->
  {Wh.Wasm.function(Wh.Wasm.window(H.Live{k, t, ps}, x, a, n, m), func, fuel, fx, args, s, cs) == Wh.Wasm.function(Wh.Wasm.window(H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}}, x, a, n, m), func, fuel, fx, args, s, cs) : Maybe<&2, W.Wasm.Invoked>}:
  match m:
    case Mm.Wasm.Mem{+w, _, _, _}: function.same(func, k, t, ps, h, x, w, U32.to_nat(a), Nat.add(U32.to_nat(a), U32.to_nat(n)), fuel, fx, args, s, cs)

# A slice
# -------

def alloc.at(m: Maybe<&2, Mm.Wasm.Mem>, func: Maybe<&2, Sx.Wasm.Func>, +k: Nat, +t: H.Regions(), +ps: H.Ports(), +h: Fr.Free(k, t, ps), +x: U32, +fuel: Nat, +fx: Ex.Wasm.Fixed, +args: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store, +cs: Ca.Cs()) ->
  {Wh.Wasm.function(Maybe.default(&2, Wh.Wasm.Window, Maybe.map(&2, Mm.Wasm.Mem, Wh.Wasm.Window, mem => Wh.Wasm.window(H.Live{k, t, ps}, x, 0, 0, mem), m), Wh.Wasm.Window{x, False{}, 0n, 0n, H.Live{k, t, ps}}), func, fuel, fx, args, s, cs)
    == Wh.Wasm.function(Maybe.default(&2, Wh.Wasm.Window, Maybe.map(&2, Mm.Wasm.Mem, Wh.Wasm.Window, mem => Wh.Wasm.window(H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}}, x, 0, 0, mem), m), Wh.Wasm.Window{x, False{}, 0n, 0n, H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}}}), func, fuel, fx, args, s, cs) : Maybe<&2, W.Wasm.Invoked>}:
  match m:
    case None{}: function.same(func, k, t, ps, h, x, False{}, 0n, 0n, fuel, fx, args, s, cs)
    case Some{+mem}: window.same(mem, func, k, t, ps, h, x, 0, 0, fuel, fx, args, s, cs)

def alloc.same(export: Maybe<&2, Sx.Wasm.Externidx>, inst: W.Wasm.Instance, +k: Nat, +t: H.Regions(), +ps: H.Ports(), +h: Fr.Free(k, t, ps), +fuel: Nat, +n: U32) -> {Wh.Wasm.alloc(H.Live{k, t, ps}, export, fuel, inst, n) == Wh.Wasm.alloc(H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}}, export, fuel, inst, n) : Maybe<&2, W.Wasm.Invoked>}:
  match export inst:
    case Some{Sx.Wasm.Externidx.func{+i}} W.Wasm.Instance{+fx, +s, +cs}:
      alloc.at(W.Wasm.run.mem(W.Wasm.Instance{fx, s, cs}), Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), i), k, t, ps, h, Maybe.default(&2, U32, W.Wasm.host.index(fx), 0), fuel, fx, [Sx.Wasm.Value.i32{n}], s, cs)
    case None{} W.Wasm.Instance{_, _, _}: {==}
    case Some{Sx.Wasm.Externidx.table{_}} W.Wasm.Instance{_, _, _}: {==}
    case Some{Sx.Wasm.Externidx.memory{_}} W.Wasm.Instance{_, _, _}: {==}
    case Some{Sx.Wasm.Externidx.global{_}} W.Wasm.Instance{_, _, _}: {==}
    case Some{Sx.Wasm.Externidx.tag{_}} W.Wasm.Instance{_, _, _}: {==}

def written.at(mapped: Bool, +mem: Mm.Wasm.Mem, func: Maybe<&2, Sx.Wasm.Func>, +k: Nat, +t: H.Regions(), +ps: H.Ports(), +h: Fr.Free(k, t, ps), +x: U32, +a: U32, +n: U32, +fuel: Nat, +fx: Ex.Wasm.Fixed, +args: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store, +cs: Ca.Cs()) ->
  {Wh.Wasm.function(Bool.pick(Wh.Wasm.Window, mapped, Wh.Wasm.window(H.Live{k, t, ps}, x, a, n, mem), Wh.Wasm.window(H.Live{k, t, ps}, x, 0, 0, mem)), func, fuel, fx, args, s, cs)
    == Wh.Wasm.function(Bool.pick(Wh.Wasm.Window, mapped, Wh.Wasm.window(H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}}, x, a, n, mem), Wh.Wasm.window(H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}}, x, 0, 0, mem)), func, fuel, fx, args, s, cs) : Maybe<&2, W.Wasm.Invoked>}:
  match mapped:
    case True{}: window.same(mem, func, k, t, ps, h, x, a, n, fuel, fx, args, s, cs)
    case False{}: window.same(mem, func, k, t, ps, h, x, 0, 0, fuel, fx, args, s, cs)

def written.same(m: Maybe<&2, Mm.Wasm.Mem>, export: Maybe<&2, Sx.Wasm.Externidx>, inst: W.Wasm.Instance, +k: Nat, +t: H.Regions(), +ps: H.Ports(), +h: Fr.Free(k, t, ps), +fuel: Nat, +a: U32, +n: U32, +mapped: Bool) ->
  {Wh.Wasm.written(H.Live{k, t, ps}, m, export, fuel, inst, a, n, mapped) == Wh.Wasm.written(H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}}, m, export, fuel, inst, a, n, mapped) : Maybe<&2, W.Wasm.Turn>}:
  match m export inst:
    case Some{+mem} Some{Sx.Wasm.Externidx.func{+i}} W.Wasm.Instance{+fx, +s, +cs}:
      +x = Maybe.default(&2, U32, W.Wasm.host.index(fx), 0)
      +func = Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), i)
      Equal.cong(Maybe<&2, W.Wasm.Invoked>, Maybe<&2, W.Wasm.Turn>, z => Maybe.map(&2, W.Wasm.Invoked, W.Wasm.Turn, r => W.Wasm.turn.ran(r, fuel), z),
        Wh.Wasm.function(Bool.pick(Wh.Wasm.Window, mapped, Wh.Wasm.window(H.Live{k, t, ps}, x, a, n, mem), Wh.Wasm.window(H.Live{k, t, ps}, x, 0, 0, mem)), func, fuel, fx, [Sx.Wasm.Value.i32{a}, Sx.Wasm.Value.i32{n}], Ex.Wasm.Store.with_mem(s, x, mem), cs),
        Wh.Wasm.function(Bool.pick(Wh.Wasm.Window, mapped, Wh.Wasm.window(H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}}, x, a, n, mem), Wh.Wasm.window(H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}}, x, 0, 0, mem)), func, fuel, fx, [Sx.Wasm.Value.i32{a}, Sx.Wasm.Value.i32{n}], Ex.Wasm.Store.with_mem(s, x, mem), cs),
        written.at(mapped, mem, func, k, t, ps, h, x, a, n, fuel, fx, [Sx.Wasm.Value.i32{a}, Sx.Wasm.Value.i32{n}], Ex.Wasm.Store.with_mem(s, x, mem), cs))
    case None{} None{} W.Wasm.Instance{_, _, _}: {==}
    case None{} Some{_} W.Wasm.Instance{_, _, _}: {==}
    case Some{_} None{} W.Wasm.Instance{_, _, _}: {==}
    case Some{_} Some{Sx.Wasm.Externidx.table{_}} W.Wasm.Instance{_, _, _}: {==}
    case Some{_} Some{Sx.Wasm.Externidx.memory{_}} W.Wasm.Instance{_, _, _}: {==}
    case Some{_} Some{Sx.Wasm.Externidx.global{_}} W.Wasm.Instance{_, _, _}: {==}
    case Some{_} Some{Sx.Wasm.Externidx.tag{_}} W.Wasm.Instance{_, _, _}: {==}

def watch.same(full: Bool, inst: W.Wasm.Instance, +k: Nat, +t: H.Regions(), +ps: H.Ports(), +h: Fr.Free(k, t, ps), +mapped: Bool, +f: Nat, +a: U32, +n: U32, +i: List<&2, Word(8n)>) -> {Wh.Wasm.watch(H.Live{k, t, ps}, mapped, full, inst, f, a, n, i) == Wh.Wasm.watch(H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}}, mapped, full, inst, f, a, n, i) : Maybe<&2, W.Wasm.Turn>}:
  match full inst:
    case True{} W.Wasm.Instance{_, _, _}: {==}
    case False{} W.Wasm.Instance{+fx, +s, +cs}:
      +m = Wh.Wasm.project(W.Wasm.run.mem(W.Wasm.Instance{fx, s, cs}), a, n, i)
      +e = W.Wasm.export(W.Wasm.fixed.exports(fx), W.Wasm.name.run())
      +at = U32.to_nat(a)
      +size = U32.to_nat(n)
      Equal.trans(Maybe<&2, W.Wasm.Turn>, Bool.pick(Maybe<&2, W.Wasm.Turn>, H.Live.safe(H.Live{k, t, ps}, at, size), Wh.Wasm.written(H.Live{k, t, ps}, m, e, f, W.Wasm.Instance{fx, s, cs}, a, n, mapped), None{}), Bool.pick(Maybe<&2, W.Wasm.Turn>, H.Live.safe(H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}}, at, size), Wh.Wasm.written(H.Live{k, t, ps}, m, e, f, W.Wasm.Instance{fx, s, cs}, a, n, mapped), None{}),
        Bool.pick(Maybe<&2, W.Wasm.Turn>, H.Live.safe(H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}}, at, size), Wh.Wasm.written(H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}}, m, e, f, W.Wasm.Instance{fx, s, cs}, a, n, mapped), None{}),
        Equal.cong(Bool, Maybe<&2, W.Wasm.Turn>, z => Bool.pick(Maybe<&2, W.Wasm.Turn>, z, Wh.Wasm.written(H.Live{k, t, ps}, m, e, f, W.Wasm.Instance{fx, s, cs}, a, n, mapped), None{}), H.Live.safe(H.Live{k, t, ps}, at, size), H.Live.safe(H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}}, at, size), Fr.live.same(k, t, ps, h, at, size)),
        Equal.cong(Maybe<&2, W.Wasm.Turn>, Maybe<&2, W.Wasm.Turn>, z => Bool.pick(Maybe<&2, W.Wasm.Turn>, H.Live.safe(H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}}, at, size), z, None{}), Wh.Wasm.written(H.Live{k, t, ps}, m, e, f, W.Wasm.Instance{fx, s, cs}, a, n, mapped), Wh.Wasm.written(H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}}, m, e, f, W.Wasm.Instance{fx, s, cs}, a, n, mapped),
          written.same(m, e, W.Wasm.Instance{fx, s, cs}, k, t, ps, h, f, a, n, mapped)))

def mapped.same(r: Maybe<&2, W.Wasm.Invoked>, +k: Nat, +t: H.Regions(), +ps: H.Ports(), +h: Fr.Free(k, t, ps), +mapped: Bool, +f: Nat, +n: U32, +bs: List<&2, Word(8n)>) -> {Wh.Wasm.mapped(H.Live{k, t, ps}, mapped, r, f, n, bs) == Wh.Wasm.mapped(H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}}, mapped, r, f, n, bs) : Maybe<&2, H.Pulse<Wh.Wasm.Resident>>}:
  match r:
    case Some{W.Wasm.Invoked.values{Con{Sx.Wasm.Value.i32{+a}, _}, +inst, +used}}:
      Equal.cong(Maybe<&2, W.Wasm.Turn>, Maybe<&2, H.Pulse<Wh.Wasm.Resident>>, z => Wh.Wasm.finish(mapped, z, a, bs), Wh.Wasm.watch(H.Live{k, t, ps}, mapped, U32.is_eq(a, 4294967295), inst, Nat.sub(f, used), a, n, bs), Wh.Wasm.watch(H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}}, mapped, U32.is_eq(a, 4294967295), inst, Nat.sub(f, used), a, n, bs),
        watch.same(U32.is_eq(a, 4294967295), inst, k, t, ps, h, mapped, Nat.sub(f, used), a, n, bs))
    case None{}: {==}
    case Some{W.Wasm.Invoked.values{Nil{}, _, _}}: {==}
    case Some{W.Wasm.Invoked.values{Con{Sx.Wasm.Value.i64{_}, _}, _, _}}: {==}
    case Some{W.Wasm.Invoked.values{Con{Sx.Wasm.Value.f32{_}, _}, _, _}}: {==}
    case Some{W.Wasm.Invoked.values{Con{Sx.Wasm.Value.f64{_}, _}, _, _}}: {==}
    case Some{W.Wasm.Invoked.values{Con{Sx.Wasm.Value.v128{_}, _}, _, _}}: {==}
    case Some{W.Wasm.Invoked.values{Con{Sx.Wasm.Value.null{_}, _}, _, _}}: {==}
    case Some{W.Wasm.Invoked.values{Con{Sx.Wasm.Value.func{_}, _}, _, _}}: {==}
    case Some{W.Wasm.Invoked.values{Con{Sx.Wasm.Value.exn{_}, _}, _, _}}: {==}
    case Some{W.Wasm.Invoked.values{Con{Sx.Wasm.Value.extern{_}, _}, _, _}}: {==}
    case Some{W.Wasm.Invoked.trap{_}}: {==}
    case Some{W.Wasm.Invoked.exception{_}}: {==}
    case Some{W.Wasm.Invoked.out_of_stack{_}}: {==}
    case Some{W.Wasm.Invoked.not_done{}}: {==}
    case Some{W.Wasm.Invoked.unsupported{}}: {==}

def borrow.same(len: Maybe<&2, U32>, inst: W.Wasm.Instance, +k: Nat, +t: H.Regions(), +ps: H.Ports(), +h: Fr.Free(k, t, ps), +mapped: Bool, +f: Nat, +bs: List<&2, Word(8n)>) -> {Wh.Wasm.borrow(H.Live{k, t, ps}, mapped, len, f, inst, bs) == Wh.Wasm.borrow(H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}}, mapped, len, f, inst, bs) : Maybe<&2, H.Pulse<Wh.Wasm.Resident>>}:
  match len inst:
    case None{} W.Wasm.Instance{_, _, _}: {==}
    case Some{+n} W.Wasm.Instance{+fx, +s, +cs}:
      +e = W.Wasm.export(W.Wasm.fixed.exports(fx), W.Wasm.name.alloc())
      Equal.trans(Maybe<&2, H.Pulse<Wh.Wasm.Resident>>, Wh.Wasm.mapped(H.Live{k, t, ps}, mapped, Wh.Wasm.alloc(H.Live{k, t, ps}, e, f, W.Wasm.Instance{fx, s, cs}, n), f, n, bs), Wh.Wasm.mapped(H.Live{k, t, ps}, mapped, Wh.Wasm.alloc(H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}}, e, f, W.Wasm.Instance{fx, s, cs}, n), f, n, bs), Wh.Wasm.mapped(H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}}, mapped, Wh.Wasm.alloc(H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}}, e, f, W.Wasm.Instance{fx, s, cs}, n), f, n, bs),
        Equal.cong(Maybe<&2, W.Wasm.Invoked>, Maybe<&2, H.Pulse<Wh.Wasm.Resident>>, z => Wh.Wasm.mapped(H.Live{k, t, ps}, mapped, z, f, n, bs), Wh.Wasm.alloc(H.Live{k, t, ps}, e, f, W.Wasm.Instance{fx, s, cs}, n), Wh.Wasm.alloc(H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}}, e, f, W.Wasm.Instance{fx, s, cs}, n), alloc.same(e, W.Wasm.Instance{fx, s, cs}, k, t, ps, h, f, n)),
        mapped.same(Wh.Wasm.alloc(H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}}, e, f, W.Wasm.Instance{fx, s, cs}, n), k, t, ps, h, mapped, f, n, bs))

def enter.same(ok: Bool, +k: Nat, +t: H.Regions(), +ps: H.Ports(), +h: Fr.Free(k, t, ps), +mapped: Bool, +inst: W.Wasm.Instance, +f: Nat, +bs: List<&2, Word(8n)>) -> {Wh.Wasm.enter(H.Live{k, t, ps}, mapped, ok, inst, f, bs) == Wh.Wasm.enter(H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}}, mapped, ok, inst, f, bs) : Maybe<&2, H.Pulse<Wh.Wasm.Resident>>}:
  match ok:
    case True{}: borrow.same(W.Wasm.length32(bs), inst, k, t, ps, h, mapped, f, bs)
    case False{}: {==}

def open.same(made: W.Wasm.Made, +k: Nat, +t: H.Regions(), +ps: H.Ports(), +h: Fr.Free(k, t, ps), +mapped: Bool, +f: Nat, +bs: List<&2, Word(8n)>) -> {Wh.Wasm.open(H.Live{k, t, ps}, mapped, made, f, bs) == Wh.Wasm.open(H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}}, mapped, made, f, bs) : Maybe<&2, H.Pulse<Wh.Wasm.Resident>>}:
  match made:
    case W.Wasm.Made.instance{+inst, +used}: enter.same(W.Wasm.run.is_host(inst), k, t, ps, h, mapped, inst, Nat.sub(f, used), bs)
    case W.Wasm.Made.unsupported{}: {==}
    case W.Wasm.Made.refused{}: {==}
    case W.Wasm.Made.out_of_memory{}: {==}
    case W.Wasm.Made.trap{}: {==}
    case W.Wasm.Made.exception{}: {==}
    case W.Wasm.Made.out_of_stack{}: {==}
    case W.Wasm.Made.not_done{}: {==}

# LEMMA
def drive.same(+k: Nat, +t: H.Regions(), +ps: H.Ports(), +h: Fr.Free(k, t, ps), +mapped: Bool, +f: Nat, m: Wh.Wasm.Resident, +bs: List<&2, Word(8n)>) -> {Wh.Wasm.drive(H.Live{k, t, ps}, mapped, f, m, bs) == Wh.Wasm.drive(H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}}, mapped, f, m, bs) : Maybe<&2, H.Pulse<Wh.Wasm.Resident>>}:
  match m:
    case Wh.Wasm.Resident.new{+w, +d}: open.same(W.Wasm.instantiate(f, w, d), k, t, ps, h, mapped, f, bs)
    case Wh.Wasm.Resident.live{+inst}: borrow.same(W.Wasm.length32(bs), inst, k, t, ps, h, mapped, f, bs)
    case Wh.Wasm.Resident.closed{_}: {==}

# LEMMA
def drive.is_free(+k: Nat, +t: H.Regions(), +ps: H.Ports(), +mapped: Bool, +f: Nat, +m: Wh.Wasm.Resident, +bs: List<&2, Word(8n)>, h: @+a: Nat -> @+n: Nat -> {H.Live.safe(H.Live{k, t, ps}, a, n) == True{} : Bool}) ->
  {Wh.Wasm.drive(H.Live{k, t, ps}, mapped, f, m, bs) == Wh.Wasm.drive(H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}}, mapped, f, m, bs) : Maybe<&2, H.Pulse<Wh.Wasm.Resident>>}:
  drive.same(k, t, ps, Fr.free.of(k, t, ps, h), mapped, f, m, bs)
