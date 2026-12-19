import Base
import ./budget.bend as Budget
import ../../../Wasm/impl.bend as W
import ../../Cir/simulation_steps.bend as S
import ../../need_big.bend as N
import ./dispatch.bend as D

# Only the first two types and functions are part of this ABI.
def types(ts: List<&2, W.Wasm.Type>) -> List<&2, W.Wasm.Type>:
  W.Wasm.Type{1n, 1n} <> W.Wasm.Type{2n, 1n} <> ts

def table(alloc: W.Wasm.Func, count: Nat, body: List<&2, W.Wasm.Instr>, fs: List<&2, W.Wasm.Func>) -> List<&2, W.Wasm.Func>:
  alloc <> W.Wasm.Func{1, count, body} <> fs

def module(ts: List<&2, W.Wasm.Type>, alloc: W.Wasm.Func, count: Nat, body: List<&2, W.Wasm.Instr>, fs: List<&2, W.Wasm.Func>, lim: Maybe<&2, W.Wasm.Limits>, seg: Maybe<&2, W.Wasm.Segment>) -> W.Wasm.Module:
  W.Wasm.Module{types(ts), table(alloc, count, body, fs), lim,
    [W.Wasm.Export.memory{W.Wasm.name.memory()}, W.Wasm.Export.func{W.Wasm.name.alloc(), 0},
     W.Wasm.Export.func{W.Wasm.name.run(), 1}], seg}

def call(fuel: Nat, ts: List<&2, W.Wasm.Type>, alloc: W.Wasm.Func, +count: Nat, +body: List<&2, W.Wasm.Instr>, fs: List<&2, W.Wasm.Func>, a: U32, n: U32, mem: W.Wasm.Memory) -> W.Wasm.Call:
  W.Wasm.call(fuel, types(ts), table(alloc, count, body, fs), 1n, W.Wasm.Func{1, count, body}, [a, n], mem)

def observed(c: W.Wasm.Call, m: W.Wasm.Module) -> W.Wasm.Outcome:
  W.Wasm.run.ran(W.Wasm.invoked(c, m))

def run(fuel: Nat, ts: List<&2, W.Wasm.Type>, alloc: W.Wasm.Func, count: Nat, body: List<&2, W.Wasm.Instr>, fs: List<&2, W.Wasm.Func>, lim: Maybe<&2, W.Wasm.Limits>, seg: Maybe<&2, W.Wasm.Segment>, a: U32, n: U32, mem: W.Wasm.Memory) -> W.Wasm.Outcome:
  W.Wasm.run.written(True{}, fuel, W.Wasm.Instance{module(ts, alloc, count, body, fs, lim, seg), mem}, a, n)

def invoke(+fuel: Nat, +ts: List<&2, W.Wasm.Type>, +alloc: W.Wasm.Func, +count: Nat, +body: List<&2, W.Wasm.Instr>, +fs: List<&2, W.Wasm.Func>, +lim: Maybe<&2, W.Wasm.Limits>, +seg: Maybe<&2, W.Wasm.Segment>, +a: U32, +n: U32, +mem: W.Wasm.Memory) ->
  {run(fuel, ts, alloc, count, body, fs, lim, seg, a, n, mem) ==
    observed(call(fuel, ts, alloc, count, body, fs, a, n, mem), module(ts, alloc, count, body, fs, lim, seg)) : W.Wasm.Outcome}:
  {==}

# The host consumes status and memory but does not observe the run
# module or step counter. The allocator's counter is handled separately.
def change(c: W.Wasm.Call, +m: W.Wasm.Module, +base: W.Wasm.Module) -> {observed(c, m) == observed(c, base) : W.Wasm.Outcome}:
  match c:
    case W.Wasm.Call.not_done{}: {==}
    case W.Wasm.Call.trap{_}: {==}
    case W.Wasm.Call.done{Nil{}, _, _}: {==}
    case W.Wasm.Call.done{Con{_, _}, _, _}: {==}

def plus(c: W.Wasm.Call, +m: W.Wasm.Module) -> {observed(W.Wasm.call.plus(c), m) == observed(c, m) : W.Wasm.Outcome}:
  match c:
    case W.Wasm.Call.not_done{}: {==}
    case W.Wasm.Call.trap{_}: {==}
    case W.Wasm.Call.done{Nil{}, _, _}: {==}
    case W.Wasm.Call.done{Con{_, _}, _, _}: {==}

def miss(j: Nat, +c: W.Wasm.Call, +m: W.Wasm.Module, +base: W.Wasm.Module) -> {observed(D.spend(j, c), m) == observed(c, base) : W.Wasm.Outcome}:
  match j:
    case 0n: change(c, m, base)
    case 1n++k:
      Equal.trans(W.Wasm.Outcome, observed(D.spend(1n+k, c), m), observed(D.spend(k, c), m), observed(c, base),
        plus(D.spend(k, c), m), miss(k, c, m, base))

def hit(+fuel: Nat, +k: Nat, +actual: W.Wasm.Outcome, +bytes: List<&2, Word(8n)>) -> Data:
  S.OR(S.P2(N.Le(1n+fuel, k), {actual == W.Wasm.Outcome.not_done{} : W.Wasm.Outcome}), {actual == W.Wasm.Outcome.result{bytes} : W.Wasm.Outcome})

def finish(+fuel: Nat, +k: Nat, +c: W.Wasm.Call, +m: W.Wasm.Module, +out: W.Wasm.Memory, +bytes: List<&2, Word(8n)>,
  output: {W.Wasm.run.output(out) == W.Wasm.Outcome.result{bytes} : W.Wasm.Outcome}, done: D.returns(fuel, k, c, out)) ->
  hit(fuel, k, observed(c, m), bytes):
  match done:
    case Inl{short}:
      (lt, eq) = short
      Inl{(lt, Equal.cong(W.Wasm.Call, W.Wasm.Outcome, x => observed(x, m), c, W.Wasm.Call.not_done{}, eq))}
    case Inr{end}:
      (+j, (eq, _)) = end
      Inr{Equal.trans(W.Wasm.Outcome, observed(c, m), W.Wasm.run.output(out), W.Wasm.Outcome.result{bytes},
        Equal.cong(W.Wasm.Call, W.Wasm.Outcome, x => observed(x, m), c, W.Wasm.Call.done{[0], out, j}, eq), output)}

def result(+limit: Nat, +fuel: Nat, +actual: W.Wasm.Outcome, -old: Nat -> W.Wasm.Outcome, +bytes: List<&2, Word(8n)>) -> Data:
  Budget.bounded(limit, j => S.OR({actual == old(Nat.sub(fuel, j)) : W.Wasm.Outcome}, hit(fuel, Nat.add(j, 128n), actual, bytes)))

def answer(+limit: Nat, +fuel: Nat, +actual: W.Wasm.Call, -old: Nat -> W.Wasm.Call, +out: W.Wasm.Memory, +bytes: List<&2, Word(8n)>) -> Data:
  Budget.bounded(limit, j => S.OR({actual == D.spend(j, old(Nat.sub(fuel, j))) : W.Wasm.Call},
    S.P2({W.Wasm.run.output(out) == W.Wasm.Outcome.result{bytes} : W.Wasm.Outcome}, D.returns(fuel, Nat.add(j, 128n), actual, out))))

def transfer(+limit: Nat, +fuel: Nat, +actual: W.Wasm.Call, +ts: List<&2, W.Wasm.Type>, +alloc: W.Wasm.Func, +count: Nat, +old: List<&2, W.Wasm.Instr>, +fs: List<&2, W.Wasm.Func>,
  +a: U32, +n: U32, +mem: W.Wasm.Memory, +out: W.Wasm.Memory, +bytes: List<&2, Word(8n)>, +m: W.Wasm.Module, +base: W.Wasm.Module,
  h: answer(limit, fuel, actual, k => call(k, ts, alloc, count, old, fs, a, n, mem), out, bytes)) ->
  result(limit, fuel, observed(actual, m), k => observed(call(k, ts, alloc, count, old, fs, a, n, mem), base), bytes):
  (+j, (le, branch)) = h
  match branch:
    case Inl{eq}:
      +c = call(Nat.sub(fuel, j), ts, alloc, count, old, fs, a, n, mem)
      (j, (le, Inl{Equal.trans(W.Wasm.Outcome, observed(actual, m), observed(D.spend(j, c), m), observed(c, base),
        Equal.cong(W.Wasm.Call, W.Wasm.Outcome, x => observed(x, m), actual, D.spend(j, c), eq), miss(j, c, m, base))}))
    case Inr{ok}:
      (output, done) = ok
      (j, (le, Inr{finish(fuel, Nat.add(j, 128n), actual, m, out, bytes, output, done)}))

def written(+limit: Nat, +fuel: Nat, +ts: List<&2, W.Wasm.Type>, +alloc: W.Wasm.Func, +count: Nat, +old: List<&2, W.Wasm.Instr>, +new: List<&2, W.Wasm.Instr>, +fs: List<&2, W.Wasm.Func>, +lim: Maybe<&2, W.Wasm.Limits>, +seg: Maybe<&2, W.Wasm.Segment>,
  +a: U32, +n: U32, +mem: W.Wasm.Memory, +out: W.Wasm.Memory, +bytes: List<&2, Word(8n)>,
  h: answer(limit, fuel, call(fuel, ts, alloc, count, new, fs, a, n, mem),
    k => call(k, ts, alloc, count, old, fs, a, n, mem), out, bytes)) ->
  result(limit, fuel, run(fuel, ts, alloc, count, new, fs, lim, seg, a, n, mem),
    k => run(k, ts, alloc, count, old, fs, lim, seg, a, n, mem), bytes):
  transfer(limit, fuel, call(fuel, ts, alloc, count, new, fs, a, n, mem),
    ts, alloc, count, old, fs, a, n, mem, out, bytes,
    module(ts, alloc, count, new, fs, lim, seg), module(ts, alloc, count, old, fs, lim, seg), h)
