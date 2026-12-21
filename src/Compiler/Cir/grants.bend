# Granting engines
# ================
#
# Layer A of Compiler/proof.bend runs on this copy of Wasm/impl.bend's defs
# as they were before the engine chose whether it accepts a module and how
# it answers calls: a run on an engine that accepts each module and grants
# each call. Each def is the one of the same name in Wasm/impl.bend, less the
# engine's answers to calls. refusals.bend proves that Wasm.run, on any
# engine, gives what Wasm.run here gives, runs out of stack, or is refused.

import Base
import ../../Wasm/i32/impl.bend as Wa

type Wasm.Call is Data:
  Wasm.Call.done{results: List<&2, U32>, mem: Wa.Wasm.Memory, steps: Nat}
  Wasm.Call.trap{mem: Wa.Wasm.Memory}
  Wasm.Call.not_done{}

def Wasm.call.plus(c: Wasm.Call) -> Wasm.Call:
  match c:
    case Wasm.Call.done{rs, m, n}:
      Wasm.Call.done{rs, m, 1n+n}
    case Wasm.Call.trap{m}:
      Wasm.Call.trap{m}
    case Wasm.Call.not_done{}:
      Wasm.Call.not_done{}

def Wasm.call.return(
  rs: List<&2, U32>, callers: List<&2, Wa.Wasm.Frame>, mem: Wa.Wasm.Memory,
  more: List<&2, Wa.Wasm.Frame> -> Wa.Wasm.Memory -> Wasm.Call
) -> Wasm.Call:
  match callers:
    case Nil{}:
      Wasm.Call.done{rs, mem, 1n}
    case Con{Wa.Wasm.Frame{code, labels, results, stack, locals}, rest}:
      Wasm.call.plus(more(Con{Wa.Wasm.Frame{code, labels, results, List.append(&2, U32, List.reverse(&2, U32, rs), stack), locals}, rest}, mem))

def Wasm.call.stepped(
  s: Wa.Wasm.Step, callers: List<&2, Wa.Wasm.Frame>,
  more: List<&2, Wa.Wasm.Frame> -> Wa.Wasm.Memory -> Wasm.Call
) -> Wasm.Call:
  match s:
    case Wa.Wasm.Step.next{f, m}:
      Wasm.call.plus(more(Con{f, callers}, m))
    case Wa.Wasm.Step.call{callee, caller, m}:
      Wasm.call.plus(more(Con{callee, Con{caller, callers}}, m))
    case Wa.Wasm.Step.done{rs, m}:
      Wasm.call.return(rs, callers, m, more)
    case Wa.Wasm.Step.trap{m}:
      Wasm.Call.trap{m}

def Wasm.call.go(fuel: Nat, +types: List<&2, Wa.Wasm.Type>, +funcs: List<&2, Wa.Wasm.Func>, frames: List<&2, Wa.Wasm.Frame>, mem: Wa.Wasm.Memory) -> Wasm.Call:
  match fuel frames:
    case 0n _:
      Wasm.Call.not_done{}
    case 1n+k Nil{}:
      Wasm.Call.trap{mem}
    case 1n+k Con{f, callers}:
      Wasm.call.stepped(Wa.Wasm.step(types, funcs, f, mem), callers, fs => m => Wasm.call.go(k, types, funcs, fs, m))

def Wasm.call(
  fuel: Nat, types: List<&2, Wa.Wasm.Type>, funcs: List<&2, Wa.Wasm.Func>, q: Nat, func: Wa.Wasm.Func, args: List<&2, U32>, mem: Wa.Wasm.Memory
) -> Wasm.Call:
  match func:
    case Wa.Wasm.Func{_, n, body}:
      Wasm.call.go(fuel, types, funcs, [Wa.Wasm.Frame{body, Nil{}, q, Nil{}, List.append(&2, U32, args, List.replicate(U32, n, 0))}], mem)

type Wasm.Instance is Data:
  Wasm.Instance{module: Wa.Wasm.Module, mem: Wa.Wasm.Memory}

type Wasm.Made is Data:
  Wasm.Made.instance{i: Wasm.Instance}
  Wasm.Made.unsupported{}
  Wasm.Made.out_of_memory{}
  Wasm.Made.trap{}

def Wasm.instantiate.made(m: Maybe<&2, Wa.Wasm.Memory>, module: Wa.Wasm.Module) -> Wasm.Made:
  match m:
    case None{}:
      Wasm.Made.trap{}
    case Some{mem}:
      Wasm.Made.instance{Wasm.Instance{module, mem}}

def Wasm.instantiate.sized(m: Maybe<&2, Wa.Wasm.Memory>, seg: Maybe<&2, Wa.Wasm.Segment>, module: Wa.Wasm.Module) -> Wasm.Made:
  match m:
    case None{}:
      Wasm.Made.out_of_memory{}
    case Some{mem}:
      Wasm.instantiate.made(Wa.Wasm.memory.init(seg, mem), module)

def Wasm.instantiate.valid(ok: Bool, module: Wa.Wasm.Module, +m: U32, gs: List<&2, Bool>) -> Wasm.Made:
  match ok:
    case False{}:
      Wasm.Made.unsupported{}
    case True{}:
      match module:
        case Wa.Wasm.Module{ts, fs, +memory, es, +seg}:
          Wasm.instantiate.sized(Wa.Wasm.memory.of(memory, m, gs), seg, Wa.Wasm.Module{ts, fs, memory, es, seg})

def Wasm.instantiate.decoded(m: Maybe<&2, Wa.Wasm.Module>, +lim: U32, gs: List<&2, Bool>) -> Wasm.Made:
  match m:
    case None{}:
      Wasm.Made.unsupported{}
    case Some{+module}:
      Wasm.instantiate.valid(Wa.Wasm.valid.module(module), module, lim, gs)

def Wasm.instantiate(w: List<&2, Word(8n)>, m: U32, gs: List<&2, Bool>) -> Wasm.Made:
  Wasm.instantiate.decoded(Wa.Wasm.decode.module(w), m, gs)

type Wasm.Invoked is Data:
  Wasm.Invoked.values{vs: List<&2, U32>, i: Wasm.Instance, steps: Nat}
  Wasm.Invoked.trap{i: Wasm.Instance}
  Wasm.Invoked.not_done{}
  Wasm.Invoked.unsupported{}

def Wasm.invoked(c: Wasm.Call, module: Wa.Wasm.Module) -> Wasm.Invoked:
  match c:
    case Wasm.Call.done{vs, mem, n}:
      Wasm.Invoked.values{vs, Wasm.Instance{module, mem}, n}
    case Wasm.Call.trap{mem}:
      Wasm.Invoked.trap{Wasm.Instance{module, mem}}
    case Wasm.Call.not_done{}:
      Wasm.Invoked.not_done{}

def Wasm.invoke.arity(
  ok: Bool, types: List<&2, Wa.Wasm.Type>, funcs: List<&2, Wa.Wasm.Func>, q: Nat, f: Wa.Wasm.Func, fuel: Nat, args: List<&2, U32>, mem: Wa.Wasm.Memory,
  module: Wa.Wasm.Module
) -> Wasm.Invoked:
  match ok:
    case True{}:
      Wasm.invoked(Wasm.call(fuel, types, funcs, q, f, args, mem), module)
    case False{}:
      Wasm.Invoked.unsupported{}

def Wasm.invoke.typed(
  t: Maybe<&2, Wa.Wasm.Type>, types: List<&2, Wa.Wasm.Type>, funcs: List<&2, Wa.Wasm.Func>, f: Wa.Wasm.Func, fuel: Nat, +args: List<&2, U32>,
  mem: Wa.Wasm.Memory, module: Wa.Wasm.Module
) -> Wasm.Invoked:
  match t:
    case None{}:
      Wasm.Invoked.unsupported{}
    case Some{Wa.Wasm.Type{p, q}}:
      Wasm.invoke.arity(Nat.is_eq(p, List.length(&2, U32, args)), types, funcs, q, f, fuel, args, mem, module)

def Wasm.invoke.found(
  f: Maybe<&2, Wa.Wasm.Func>, +types: List<&2, Wa.Wasm.Type>, funcs: List<&2, Wa.Wasm.Func>, fuel: Nat, args: List<&2, U32>, mem: Wa.Wasm.Memory,
  module: Wa.Wasm.Module
) -> Wasm.Invoked:
  match f:
    case None{}:
      Wasm.Invoked.unsupported{}
    case Some{Wa.Wasm.Func{+x, n, body}}:
      Wasm.invoke.typed(Wa.Wasm.type.at(types, x), types, funcs, Wa.Wasm.Func{x, n, body}, fuel, args, mem, module)

def Wasm.invoke(fuel: Nat, inst: Wasm.Instance, name: List<&2, Word(8n)>, args: List<&2, U32>) -> Wasm.Invoked:
  match inst:
    case Wasm.Instance{module, mem}:
      match module:
        case Wa.Wasm.Module{+ts, +fs, memory, +es, seg}:
          Wasm.invoke.found(Wa.Wasm.export.func(fs, es, name), ts, fs, fuel, args, mem, Wa.Wasm.Module{ts, fs, memory, es, seg})

def Wasm.run.ran(r: Wasm.Invoked) -> Wa.Wasm.Outcome:
  match r:
    case Wasm.Invoked.values{Con{+s, _}, Wasm.Instance{_, mem}, _}:
      Wa.Wasm.run.status(U32.is_eq(s, 0), U32.is_eq(s, 1), U32.is_eq(s, 2), mem)
    case Wasm.Invoked.trap{_}:
      Wa.Wasm.Outcome.trap{}
    case Wasm.Invoked.not_done{}:
      Wa.Wasm.Outcome.not_done{}
    case Wasm.Invoked.unsupported{}:
      Wa.Wasm.Outcome.unsupported{}
    case _:
      Wa.Wasm.Outcome.trap{}

def Wasm.run.written(ok: Bool, f: Nat, inst: Wasm.Instance, a: U32, n: U32) -> Wa.Wasm.Outcome:
  match ok:
    case True{}:
      Wasm.run.ran(Wasm.invoke(f, inst, Wa.Wasm.name.run(), [a, n]))
    case False{}:
      Wa.Wasm.Outcome.trap{}

def Wasm.run.input(f: Nat, inst: Wasm.Instance, +a: U32, +n: U32, i: List<&2, Word(8n)>) -> Wa.Wasm.Outcome:
  match inst:
    case Wasm.Instance{module, mem}:
      match mem:
        case Wa.Wasm.Memory{+p, lim, gs, bytes}:
          Wasm.run.written(Wa.Wasm.fits(p, a, n), f,
            Wasm.Instance{module, Wa.Wasm.Memory{p, lim, gs, Wa.Wasm.write.bytes(i, a, bytes)}}, a, n)

def Wasm.run.alloced.if(full: Bool, f: Nat, inst: Wasm.Instance, a: U32, n: U32, i: List<&2, Word(8n)>) -> Wa.Wasm.Outcome:
  match full:
    case True{}:
      Wa.Wasm.Outcome.out_of_memory{}
    case False{}:
      Wasm.run.input(f, inst, a, n, i)

def Wasm.run.alloced(r: Wasm.Invoked, f: Nat, n: U32, i: List<&2, Word(8n)>) -> Wa.Wasm.Outcome:
  match r:
    case Wasm.Invoked.values{Con{+a, _}, inst, used}:
      Wasm.run.alloced.if(U32.is_eq(a, 4294967295), Nat.sub(f, used), inst, a, n, i)
    case Wasm.Invoked.trap{_}:
      Wa.Wasm.Outcome.trap{}
    case Wasm.Invoked.not_done{}:
      Wa.Wasm.Outcome.not_done{}
    case Wasm.Invoked.unsupported{}:
      Wa.Wasm.Outcome.unsupported{}
    case _:
      Wa.Wasm.Outcome.trap{}

def Wasm.run.sized(n: Maybe<&2, U32>, +f: Nat, inst: Wasm.Instance, i: List<&2, Word(8n)>) -> Wa.Wasm.Outcome:
  match n:
    case None{}:
      Wa.Wasm.Outcome.out_of_memory{}
    case Some{+k}:
      Wasm.run.alloced(Wasm.invoke(f, inst, Wa.Wasm.name.alloc(), [k]), f, k, i)

def Wasm.run.is_host(inst: Wasm.Instance) -> Bool:
  match inst:
    case Wasm.Instance{Wa.Wasm.Module{+ts, +fs, _, +es, _}, _}:
      Wa.Wasm.export.has_memory(es, Wa.Wasm.name.memory()) &&
        Wa.Wasm.func.is_type(ts, Wa.Wasm.export.func(fs, es, Wa.Wasm.name.alloc()), 1n, 1n) &&
        Wa.Wasm.func.is_type(ts, Wa.Wasm.export.func(fs, es, Wa.Wasm.name.run()), 2n, 1n)

def Wasm.run.instance(ok: Bool, f: Nat, inst: Wasm.Instance, +i: List<&2, Word(8n)>) -> Wa.Wasm.Outcome:
  match ok:
    case True{}:
      Wasm.run.sized(Wa.Wasm.length32(i), f, inst, i)
    case False{}:
      Wa.Wasm.Outcome.unsupported{}

def Wasm.run.made(f: Nat, made: Wasm.Made, i: List<&2, Word(8n)>) -> Wa.Wasm.Outcome:
  match made:
    case Wasm.Made.instance{+inst}:
      Wasm.run.instance(Wasm.run.is_host(inst), f, inst, i)
    case Wasm.Made.unsupported{}:
      Wa.Wasm.Outcome.unsupported{}
    case Wasm.Made.out_of_memory{}:
      Wa.Wasm.Outcome.out_of_memory{}
    case Wasm.Made.trap{}:
      Wa.Wasm.Outcome.trap{}

type Wasm.Engine is Data:
  Wasm.Engine{pages: U32, grows: List<&2, Bool>}

def Wasm.run(f: Nat, w: List<&2, Word(8n)>, i: List<&2, Word(8n)>, e: Wasm.Engine) -> Wa.Wasm.Outcome:
  match e:
    case Wasm.Engine{m, gs}:
      Wasm.run.made(f, Wasm.instantiate(w, m, gs), i)
