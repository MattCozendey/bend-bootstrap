import Base
import ../../../Wasm/impl.bend as W
import ../../impl.bend as Compiler
import ../../Cir/simulation_numbers.bend as Z
import ./host.bend as H
import ./allocated.bend as A
import ./fallback.bend as F
import ./isolated.bend as Iso
import ./choice.bend as Choice
import ./install.bend as L
import ./link.bend as Link
import ./schema.bend as ABI
import ./installed.bend as I

def call(fuel: Nat, ts: List<&2, W.Wasm.Type>, +alloc: W.Wasm.Func, count: Nat,
  body: List<&2, W.Wasm.Instr>, rest: List<&2, W.Wasm.Func>, n: U32, mem: W.Wasm.Memory) -> W.Wasm.Call:
  W.Wasm.call(fuel, H.types(ts), H.table(alloc, count, body, rest), 1n, alloc, [n], mem)

def made(fuel: Nat, base: W.Wasm.Module, mem: W.Wasm.Memory, input: List<&2, Word(8n)>) -> W.Wasm.Outcome:
  W.Wasm.run.made(fuel, W.Wasm.Made.instance{W.Wasm.Instance{base, mem}}, input)

def start(+input: List<&2, Word(8n)>, +n: U32, +sized: {W.Wasm.length32(input) == Some{n} : Maybe<&2, U32>},
  +fuel: Nat, +ts: List<&2, W.Wasm.Type>, +ac: Nat, +ab: List<&2, W.Wasm.Instr>, +count: Nat,
  +body: List<&2, W.Wasm.Instr>, +rest: List<&2, W.Wasm.Func>,
  +limits: Maybe<&2, W.Wasm.Limits>, +seg: Maybe<&2, W.Wasm.Segment>, +mem: W.Wasm.Memory) ->
  {made(fuel, H.module(ts, W.Wasm.Func{0, ac, ab}, count, body, rest, limits, seg), mem, input) ==
   A.alloced(fuel, call(fuel, ts, W.Wasm.Func{0, ac, ab}, count, body, rest, n, mem),
     H.module(ts, W.Wasm.Func{0, ac, ab}, count, body, rest, limits, seg), n, input) : W.Wasm.Outcome}:
  +alloc : W.Wasm.Func = W.Wasm.Func{0, ac, ab}
  +base = H.module(ts, alloc, count, body, rest, limits, seg)
  %Equal.sym(Maybe<&2, U32>, W.Wasm.length32(input), Some{n}, sized) :
    {W.Wasm.run.sized(_, fuel, W.Wasm.Instance{base, mem}, input) ==
      A.alloced(fuel, call(fuel, ts, alloc, count, body, rest, n, mem), base, n, input) : W.Wasm.Outcome}
  {==}

def begin(+input: List<&2, Word(8n)>, +n: U32, +sized: {W.Wasm.length32(input) == Some{n} : Maybe<&2, U32>},
  +fuel: Nat, +ts: List<&2, W.Wasm.Type>, +ac: Nat, +ab: List<&2, W.Wasm.Instr>, +count: Nat,
  +body: List<&2, W.Wasm.Instr>, +rest: List<&2, W.Wasm.Func>,
  +limits: Maybe<&2, W.Wasm.Limits>, +seg: Maybe<&2, W.Wasm.Segment>, +mem: W.Wasm.Memory) ->
  {made(fuel, L.install(H.module(ts, W.Wasm.Func{0, ac, ab}, count, body, rest, limits, seg)), mem, input) ==
   A.alloced(fuel, call(fuel, ts, W.Wasm.Func{0, ac, ab}, count, body, rest, n, mem),
     L.install(H.module(ts, W.Wasm.Func{0, ac, ab}, count, body, rest, limits, seg)), n, input) : W.Wasm.Outcome}:
  +alloc : W.Wasm.Func = W.Wasm.Func{0, ac, ab}
  +base = H.module(ts, alloc, count, body, rest, limits, seg)
  +new = L.prefix(ABI.empty(), body)
  +c = call(fuel, ts, alloc, count, body, rest, n, mem)
  -goal : W.Wasm.Module -> Data = x => {made(fuel, x, mem, input) == A.alloced(fuel, c, x, n, input) : W.Wasm.Outcome}
  Choice.branch(Iso.funcs(H.table(alloc, count, body, rest)), goal(L.install(base)),
    +yes =>
      (%Equal.sym(W.Wasm.Module, L.install(base), H.module(ts, alloc, count, new, rest, limits, seg),
        I.installed(ts, alloc, count, body, rest, limits, seg, yes)) : goal(_)
       %Equal.sym(W.Wasm.Call, c, call(fuel, ts, alloc, count, new, rest, n, mem),
         F.alloc(fuel, H.types(ts), alloc, W.Wasm.Func{1, count, body}, W.Wasm.Func{1, count, new}, rest, 1n, [n], mem, yes)) :
         {made(fuel, H.module(ts, alloc, count, new, rest, limits, seg), mem, input) ==
           A.alloced(fuel, _, H.module(ts, alloc, count, new, rest, limits, seg), n, input) : W.Wasm.Outcome}
       start(input, n, sized, fuel, ts, ac, ab, count, new, rest, limits, seg, mem)),
    no =>
      (%Equal.sym(W.Wasm.Module, L.install(base), base, I.unchanged(ts, alloc, count, body, rest, limits, seg, no)) : goal(_)
       start(input, n, sized, fuel, ts, ac, ab, count, body, rest, limits, seg, mem)))

# Keep the actual allocator call fixed when charging the extra dispatch
# work. This compares the two continuations at the remaining step budget.
def run(+input: List<&2, Word(8n)>, +n: U32, +sized: {W.Wasm.length32(input) == Some{n} : Maybe<&2, U32>},
  +fuel: Nat, +ts: List<&2, W.Wasm.Type>, +ac: Nat, +ab: List<&2, W.Wasm.Instr>, +count: Nat,
  +body: List<&2, W.Wasm.Instr>, +rest: List<&2, W.Wasm.Func>,
  +limits: Maybe<&2, W.Wasm.Limits>, +seg: Maybe<&2, W.Wasm.Segment>, +mem: W.Wasm.Memory,
  +bytes: List<&2, Word(8n)>, +pages: U32, +gs: List<&2, Bool>,
  +w: Nat, +hw: {w == Z.H.W(32n) : Nat},
  loaded: {W.Wasm.instantiate(Link.main(bytes), pages, gs) ==
    W.Wasm.Made.instance{W.Wasm.Instance{L.install(H.module(ts, W.Wasm.Func{0, ac, ab}, count, body, rest, limits, seg)), mem}} : W.Wasm.Made},
  safe: A.geometry(call(fuel, ts, W.Wasm.Func{0, ac, ab}, count, body, rest, n, mem), n, w)) ->
  A.result(fuel, A.used(call(fuel, ts, W.Wasm.Func{0, ac, ab}, count, body, rest, n, mem)),
    W.Wasm.run(fuel, Link.main(bytes), input, W.Wasm.Engine{pages, gs}),
    k => A.alloced(k, call(fuel, ts, W.Wasm.Func{0, ac, ab}, count, body, rest, n, mem),
      H.module(ts, W.Wasm.Func{0, ac, ab}, count, body, rest, limits, seg), n, input), Compiler.Compiler.compile(input)):
  +alloc : W.Wasm.Func = W.Wasm.Func{0, ac, ab}
  +base = H.module(ts, alloc, count, body, rest, limits, seg)
  +c = call(fuel, ts, alloc, count, body, rest, n, mem)
  -goal : W.Wasm.Outcome -> Data = x => A.result(fuel, A.used(c), x, k => A.alloced(k, c, base, n, input), Compiler.Compiler.compile(input))
  %Equal.sym(W.Wasm.Made, W.Wasm.instantiate(Link.main(bytes), pages, gs),
    W.Wasm.Made.instance{W.Wasm.Instance{L.install(base), mem}}, loaded) :
    goal(W.Wasm.run.made(fuel, _, input))
  %Equal.sym(W.Wasm.Outcome, made(fuel, L.install(base), mem, input), A.alloced(fuel, c, L.install(base), n, input),
     begin(input, n, sized, fuel, ts, ac, ab, count, body, rest, limits, seg, mem)) : goal(_)
  A.all(input, n, w, hw, sized, fuel, ts, alloc, count, body, rest, limits, seg, c, safe)
