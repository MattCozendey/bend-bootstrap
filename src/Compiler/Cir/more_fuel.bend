# compiler: more fuel keeps an outcome
# ===================================
#
# A run that ends (anything but not_done) with the fuel f ends the same with
# the fuel f + g. A call that ends with some fuel ends the same with more
# fuel, in the same steps, which are at most its fuel; the host gives run the
# steps that alloc left, Nat.sub(f, used), and with f + g it gives
# Nat.sub(f, used) + g, as used <= f.

import Base
import ../../Wasm/i32/impl.bend as Wa
import ./grants.bend as Gr
import ../need_big.bend as PN

# the outcome ends: anything but not_done
def done(x: Wa.Wasm.Outcome) -> Bool:
  match x:
    case Wa.Wasm.Outcome.not_done{}:
      False{}
    case _:
      True{}

# Monotony relations: a ends gives b == a
# ---------------------------------------

def CM(a: Gr.Wasm.Call, b: Gr.Wasm.Call) -> Type:
  match a:
    case Gr.Wasm.Call.done{rs, m, n}:
      {Gr.Wasm.Call.done{rs, m, n} == b : Gr.Wasm.Call}
    case Gr.Wasm.Call.trap{m}:
      {Gr.Wasm.Call.trap{m} == b : Gr.Wasm.Call}
    case Gr.Wasm.Call.not_done{}:
      Unit

# a done call took at most k steps
def CB(k: Nat, a: Gr.Wasm.Call) -> Type:
  match a:
    case Gr.Wasm.Call.done{_, _, n}:
      PN.Le(n, k)
    case Gr.Wasm.Call.trap{_}:
      Unit
    case Gr.Wasm.Call.not_done{}:
      Unit

def IM(a: Gr.Wasm.Invoked, b: Gr.Wasm.Invoked) -> Type:
  match a:
    case Gr.Wasm.Invoked.values{vs, i, n}:
      {Gr.Wasm.Invoked.values{vs, i, n} == b : Gr.Wasm.Invoked}
    case Gr.Wasm.Invoked.trap{i}:
      {Gr.Wasm.Invoked.trap{i} == b : Gr.Wasm.Invoked}
    case Gr.Wasm.Invoked.not_done{}:
      Unit
    case Gr.Wasm.Invoked.unsupported{}:
      {Gr.Wasm.Invoked.unsupported{} == b : Gr.Wasm.Invoked}

def IB(k: Nat, a: Gr.Wasm.Invoked) -> Type:
  match a:
    case Gr.Wasm.Invoked.values{_, _, n}:
      PN.Le(n, k)
    case Gr.Wasm.Invoked.trap{_}:
      Unit
    case Gr.Wasm.Invoked.not_done{}:
      Unit
    case Gr.Wasm.Invoked.unsupported{}:
      Unit

def OM(a: Wa.Wasm.Outcome, b: Wa.Wasm.Outcome) -> Type:
  match a:
    case Wa.Wasm.Outcome.result{bs}:
      {Wa.Wasm.Outcome.result{bs} == b : Wa.Wasm.Outcome}
    case Wa.Wasm.Outcome.out_of_memory{}:
      {Wa.Wasm.Outcome.out_of_memory{} == b : Wa.Wasm.Outcome}
    case Wa.Wasm.Outcome.out_of_stack{}:
      {Wa.Wasm.Outcome.out_of_stack{} == b : Wa.Wasm.Outcome}
    case Wa.Wasm.Outcome.refused{}:
      {Wa.Wasm.Outcome.refused{} == b : Wa.Wasm.Outcome}
    case Wa.Wasm.Outcome.no_result{}:
      {Wa.Wasm.Outcome.no_result{} == b : Wa.Wasm.Outcome}
    case Wa.Wasm.Outcome.unsupported{}:
      {Wa.Wasm.Outcome.unsupported{} == b : Wa.Wasm.Outcome}
    case Wa.Wasm.Outcome.trap{}:
      {Wa.Wasm.Outcome.trap{} == b : Wa.Wasm.Outcome}
    case Wa.Wasm.Outcome.not_done{}:
      Unit

def OM.refl(x: Wa.Wasm.Outcome) -> OM(x, x):
  match x:
    case Wa.Wasm.Outcome.result{bs}:
      {==}
    case Wa.Wasm.Outcome.out_of_memory{}:
      {==}
    case Wa.Wasm.Outcome.out_of_stack{}:
      {==}
    case Wa.Wasm.Outcome.refused{}:
      {==}
    case Wa.Wasm.Outcome.no_result{}:
      {==}
    case Wa.Wasm.Outcome.unsupported{}:
      {==}
    case Wa.Wasm.Outcome.trap{}:
      {==}
    case Wa.Wasm.Outcome.not_done{}:
      Unit{}

# Nat
# ---

# (f - u) + g = (f + g) - u, when u <= f
def sub_add(+f: Nat, +u: Nat, h: PN.Le(u, f), +g: Nat) -> {Nat.add(Nat.sub(f, u), g) == Nat.sub(Nat.add(f, g), u) : Nat}:
  match f:
    case 0n:
      match u:
        case 0n:
          match g:
            case 0n:
              {==}
            case 1n+q:
              {==}
        case 1n+v:
          Empty.absurd({Nat.add(Nat.sub(0n, 1n+v), g) == Nat.sub(Nat.add(0n, g), 1n+v) : Nat}, h)
    case 1n+p:
      match u:
        case 0n:
          {==}
        case 1n+v:
          sub_add(p, v, h, g)

# Calls
# -----

def CM.plus(c: Gr.Wasm.Call, -d: Gr.Wasm.Call, h: CM(c, d)) -> CM(Gr.Wasm.call.plus(c), Gr.Wasm.call.plus(d)):
  match c:
    case Gr.Wasm.Call.done{+rs, +m, +n}:
      %h : {Gr.Wasm.Call.done{rs, m, 1n+n} == Gr.Wasm.call.plus(_) : Gr.Wasm.Call}
      {==}
    case Gr.Wasm.Call.trap{+m}:
      %h : {Gr.Wasm.Call.trap{m} == Gr.Wasm.call.plus(_) : Gr.Wasm.Call}
      {==}
    case Gr.Wasm.Call.not_done{}:
      Unit{}

def CB.plus(+k: Nat, c: Gr.Wasm.Call, h: CB(k, c)) -> CB(1n+k, Gr.Wasm.call.plus(c)):
  match c:
    case Gr.Wasm.Call.done{rs, m, n}:
      h
    case Gr.Wasm.Call.trap{m}:
      h
    case Gr.Wasm.Call.not_done{}:
      h

# the return after done, with the fuel k and k + g
def return.more(+k: Nat, +g: Nat, +ts: List<&2, Wa.Wasm.Type>, +fs: List<&2, Wa.Wasm.Func>, +rs: List<&2, U32>,
  callers: List<&2, Wa.Wasm.Frame>, +m: Wa.Wasm.Memory,
  ih: @frs: List<&2, Wa.Wasm.Frame> -> @mm: Wa.Wasm.Memory -> CM(Gr.Wasm.call.go(k, ts, fs, frs, mm), Gr.Wasm.call.go(Nat.add(k, g), ts, fs, frs, mm))
) -> CM(Gr.Wasm.call.return(rs, callers, m, frs => mm => Gr.Wasm.call.go(k, ts, fs, frs, mm)),
        Gr.Wasm.call.return(rs, callers, m, frs => mm => Gr.Wasm.call.go(Nat.add(k, g), ts, fs, frs, mm))):
  match callers:
    case Nil{}:
      {==}
    case Con{Wa.Wasm.Frame{+code, +labels, +results, +stack, +locals}, +rest}:
      +frs = {Con{Wa.Wasm.Frame{code, labels, results, List.append(&2, U32, List.reverse(&2, U32, rs), stack), locals}, rest} : List<&2, Wa.Wasm.Frame>}
      CM.plus(Gr.Wasm.call.go(k, ts, fs, frs, m), Gr.Wasm.call.go(Nat.add(k, g), ts, fs, frs, m), ih(frs, m))

# the steps after st, with the fuel k and k + g
def stepped.more(+k: Nat, +g: Nat, +ts: List<&2, Wa.Wasm.Type>, +fs: List<&2, Wa.Wasm.Func>, st: Wa.Wasm.Step,
  +callers: List<&2, Wa.Wasm.Frame>,
  ih: @frs: List<&2, Wa.Wasm.Frame> -> @mm: Wa.Wasm.Memory -> CM(Gr.Wasm.call.go(k, ts, fs, frs, mm), Gr.Wasm.call.go(Nat.add(k, g), ts, fs, frs, mm))
) -> CM(Gr.Wasm.call.stepped(st, callers, frs => mm => Gr.Wasm.call.go(k, ts, fs, frs, mm)),
        Gr.Wasm.call.stepped(st, callers, frs => mm => Gr.Wasm.call.go(Nat.add(k, g), ts, fs, frs, mm))):
  match st:
    case Wa.Wasm.Step.next{+fr, +m}:
      CM.plus(Gr.Wasm.call.go(k, ts, fs, Con{fr, callers}, m), Gr.Wasm.call.go(Nat.add(k, g), ts, fs, Con{fr, callers}, m), ih(Con{fr, callers}, m))
    case Wa.Wasm.Step.call{+callee, +caller, +m}:
      +frs = {Con{callee, Con{caller, callers}} : List<&2, Wa.Wasm.Frame>}
      CM.plus(Gr.Wasm.call.go(k, ts, fs, frs, m), Gr.Wasm.call.go(Nat.add(k, g), ts, fs, frs, m), ih(frs, m))
    case Wa.Wasm.Step.done{+rs, +m}:
      return.more(k, g, ts, fs, rs, callers, m, ih)
    case Wa.Wasm.Step.trap{+m}:
      {==}

def go.more(k: Nat, +g: Nat, +ts: List<&2, Wa.Wasm.Type>, +fs: List<&2, Wa.Wasm.Func>, frames: List<&2, Wa.Wasm.Frame>, +mem: Wa.Wasm.Memory) ->
  CM(Gr.Wasm.call.go(k, ts, fs, frames, mem), Gr.Wasm.call.go(Nat.add(k, g), ts, fs, frames, mem)):
  match k frames:
    case 0n _:
      Unit{}
    case 1n+p Nil{}:
      {==}
    case 1n+(+p) Con{f, +callers}:
      stepped.more(p, g, ts, fs, Wa.Wasm.step(ts, fs, f, mem), callers, frs => mm => go.more(p, g, ts, fs, frs, mm))

def return.bound(+k: Nat, +ts: List<&2, Wa.Wasm.Type>, +fs: List<&2, Wa.Wasm.Func>, +rs: List<&2, U32>,
  callers: List<&2, Wa.Wasm.Frame>, +m: Wa.Wasm.Memory,
  ih: @frs: List<&2, Wa.Wasm.Frame> -> @mm: Wa.Wasm.Memory -> CB(k, Gr.Wasm.call.go(k, ts, fs, frs, mm))
) -> CB(1n+k, Gr.Wasm.call.return(rs, callers, m, frs => mm => Gr.Wasm.call.go(k, ts, fs, frs, mm))):
  match callers:
    case Nil{}:
      PN.le_zero(k)
    case Con{Wa.Wasm.Frame{+code, +labels, +results, +stack, +locals}, +rest}:
      +frs = {Con{Wa.Wasm.Frame{code, labels, results, List.append(&2, U32, List.reverse(&2, U32, rs), stack), locals}, rest} : List<&2, Wa.Wasm.Frame>}
      CB.plus(k, Gr.Wasm.call.go(k, ts, fs, frs, m), ih(frs, m))

def stepped.bound(+k: Nat, +ts: List<&2, Wa.Wasm.Type>, +fs: List<&2, Wa.Wasm.Func>, st: Wa.Wasm.Step,
  +callers: List<&2, Wa.Wasm.Frame>,
  ih: @frs: List<&2, Wa.Wasm.Frame> -> @mm: Wa.Wasm.Memory -> CB(k, Gr.Wasm.call.go(k, ts, fs, frs, mm))
) -> CB(1n+k, Gr.Wasm.call.stepped(st, callers, frs => mm => Gr.Wasm.call.go(k, ts, fs, frs, mm))):
  match st:
    case Wa.Wasm.Step.next{+fr, +m}:
      CB.plus(k, Gr.Wasm.call.go(k, ts, fs, Con{fr, callers}, m), ih(Con{fr, callers}, m))
    case Wa.Wasm.Step.call{+callee, +caller, +m}:
      +frs = {Con{callee, Con{caller, callers}} : List<&2, Wa.Wasm.Frame>}
      CB.plus(k, Gr.Wasm.call.go(k, ts, fs, frs, m), ih(frs, m))
    case Wa.Wasm.Step.done{+rs, +m}:
      return.bound(k, ts, fs, rs, callers, m, ih)
    case Wa.Wasm.Step.trap{+m}:
      Unit{}

def go.bound(k: Nat, +ts: List<&2, Wa.Wasm.Type>, +fs: List<&2, Wa.Wasm.Func>, frames: List<&2, Wa.Wasm.Frame>, +mem: Wa.Wasm.Memory) ->
  CB(k, Gr.Wasm.call.go(k, ts, fs, frames, mem)):
  match k frames:
    case 0n _:
      Unit{}
    case 1n+p Nil{}:
      Unit{}
    case 1n+(+p) Con{f, +callers}:
      stepped.bound(p, ts, fs, Wa.Wasm.step(ts, fs, f, mem), callers, frs => mm => go.bound(p, ts, fs, frs, mm))

def call.more(+k: Nat, +g: Nat, +ts: List<&2, Wa.Wasm.Type>, +fs: List<&2, Wa.Wasm.Func>, +q: Nat, func: Wa.Wasm.Func, +args: List<&2, U32>, +mem: Wa.Wasm.Memory) ->
  CM(Gr.Wasm.call(k, ts, fs, q, func, args, mem), Gr.Wasm.call(Nat.add(k, g), ts, fs, q, func, args, mem)):
  match func:
    case Wa.Wasm.Func{a, +n, +body}:
      go.more(k, g, ts, fs, [Wa.Wasm.Frame{body, Nil{}, q, Nil{}, List.append(&2, U32, args, List.replicate(U32, n, 0))}], mem)

def call.bound(+k: Nat, +ts: List<&2, Wa.Wasm.Type>, +fs: List<&2, Wa.Wasm.Func>, +q: Nat, func: Wa.Wasm.Func, +args: List<&2, U32>, +mem: Wa.Wasm.Memory) ->
  CB(k, Gr.Wasm.call(k, ts, fs, q, func, args, mem)):
  match func:
    case Wa.Wasm.Func{a, +n, +body}:
      go.bound(k, ts, fs, [Wa.Wasm.Frame{body, Nil{}, q, Nil{}, List.append(&2, U32, args, List.replicate(U32, n, 0))}], mem)

# Invocations
# -----------

def invoked.more(c: Gr.Wasm.Call, -d: Gr.Wasm.Call, h: CM(c, d), +module: Wa.Wasm.Module) ->
  IM(Gr.Wasm.invoked(c, module), Gr.Wasm.invoked(d, module)):
  match c:
    case Gr.Wasm.Call.done{+rs, +m, +n}:
      %h : IM(Gr.Wasm.invoked(Gr.Wasm.Call.done{rs, m, n}, module), Gr.Wasm.invoked(_, module))
      {==}
    case Gr.Wasm.Call.trap{+m}:
      %h : IM(Gr.Wasm.invoked(Gr.Wasm.Call.trap{m}, module), Gr.Wasm.invoked(_, module))
      {==}
    case Gr.Wasm.Call.not_done{}:
      Unit{}

def invoked.bound(-k: Nat, c: Gr.Wasm.Call, h: CB(k, c), -module: Wa.Wasm.Module) ->
  IB(k, Gr.Wasm.invoked(c, module)):
  match c:
    case Gr.Wasm.Call.done{rs, m, n}:
      h
    case Gr.Wasm.Call.trap{m}:
      h
    case Gr.Wasm.Call.not_done{}:
      h

def arity.more(ok: Bool, +ts: List<&2, Wa.Wasm.Type>, +fs: List<&2, Wa.Wasm.Func>, +q: Nat, +fn: Wa.Wasm.Func, +k: Nat, +g: Nat, +args: List<&2, U32>, +mem: Wa.Wasm.Memory, +module: Wa.Wasm.Module) ->
  IM(Gr.Wasm.invoke.arity(ok, ts, fs, q, fn, k, args, mem, module), Gr.Wasm.invoke.arity(ok, ts, fs, q, fn, Nat.add(k, g), args, mem, module)):
  match ok:
    case True{}:
      invoked.more(Gr.Wasm.call(k, ts, fs, q, fn, args, mem), Gr.Wasm.call(Nat.add(k, g), ts, fs, q, fn, args, mem), call.more(k, g, ts, fs, q, fn, args, mem), module)
    case False{}:
      {==}

def arity.bound(ok: Bool, +ts: List<&2, Wa.Wasm.Type>, +fs: List<&2, Wa.Wasm.Func>, +q: Nat, +fn: Wa.Wasm.Func, +k: Nat, +args: List<&2, U32>, +mem: Wa.Wasm.Memory, +module: Wa.Wasm.Module) ->
  IB(k, Gr.Wasm.invoke.arity(ok, ts, fs, q, fn, k, args, mem, module)):
  match ok:
    case True{}:
      invoked.bound(k, Gr.Wasm.call(k, ts, fs, q, fn, args, mem), call.bound(k, ts, fs, q, fn, args, mem), module)
    case False{}:
      Unit{}

def typed.more(t: Maybe<&2, Wa.Wasm.Type>, +ts: List<&2, Wa.Wasm.Type>, +fs: List<&2, Wa.Wasm.Func>, +fn: Wa.Wasm.Func, +k: Nat, +g: Nat, +args: List<&2, U32>, +mem: Wa.Wasm.Memory, +module: Wa.Wasm.Module) ->
  IM(Gr.Wasm.invoke.typed(t, ts, fs, fn, k, args, mem, module), Gr.Wasm.invoke.typed(t, ts, fs, fn, Nat.add(k, g), args, mem, module)):
  match t:
    case None{}:
      {==}
    case Some{Wa.Wasm.Type{+p, +q}}:
      arity.more(Nat.is_eq(p, List.length(&2, U32, args)), ts, fs, q, fn, k, g, args, mem, module)

def found.more(fm: Maybe<&2, Wa.Wasm.Func>, +ts: List<&2, Wa.Wasm.Type>, +fs: List<&2, Wa.Wasm.Func>, +k: Nat, +g: Nat, +args: List<&2, U32>, +mem: Wa.Wasm.Memory, +module: Wa.Wasm.Module) ->
  IM(Gr.Wasm.invoke.found(fm, ts, fs, k, args, mem, module), Gr.Wasm.invoke.found(fm, ts, fs, Nat.add(k, g), args, mem, module)):
  match fm:
    case None{}:
      {==}
    case Some{fn}:
      match fn:
        case Wa.Wasm.Func{+x, +n, +body}:
          typed.more(Wa.Wasm.type.at(ts, x), ts, fs, Wa.Wasm.Func{x, n, body}, k, g, args, mem, module)

def typed.bound(t: Maybe<&2, Wa.Wasm.Type>, +ts: List<&2, Wa.Wasm.Type>, +fs: List<&2, Wa.Wasm.Func>, +fn: Wa.Wasm.Func, +k: Nat, +args: List<&2, U32>, +mem: Wa.Wasm.Memory, +module: Wa.Wasm.Module) ->
  IB(k, Gr.Wasm.invoke.typed(t, ts, fs, fn, k, args, mem, module)):
  match t:
    case None{}:
      Unit{}
    case Some{Wa.Wasm.Type{+p, +q}}:
      arity.bound(Nat.is_eq(p, List.length(&2, U32, args)), ts, fs, q, fn, k, args, mem, module)

def found.bound(fm: Maybe<&2, Wa.Wasm.Func>, +ts: List<&2, Wa.Wasm.Type>, +fs: List<&2, Wa.Wasm.Func>, +k: Nat, +args: List<&2, U32>, +mem: Wa.Wasm.Memory, +module: Wa.Wasm.Module) ->
  IB(k, Gr.Wasm.invoke.found(fm, ts, fs, k, args, mem, module)):
  match fm:
    case None{}:
      Unit{}
    case Some{fn}:
      match fn:
        case Wa.Wasm.Func{+x, +n, +body}:
          typed.bound(Wa.Wasm.type.at(ts, x), ts, fs, Wa.Wasm.Func{x, n, body}, k, args, mem, module)

def invoke.more(+k: Nat, +g: Nat, inst: Gr.Wasm.Instance, +name: List<&2, Word(8n)>, +args: List<&2, U32>) ->
  IM(Gr.Wasm.invoke(k, inst, name, args), Gr.Wasm.invoke(Nat.add(k, g), inst, name, args)):
  match inst:
    case Gr.Wasm.Instance{module, +mem}:
      match module:
        case Wa.Wasm.Module{+ts, +fs, +memory, +es, +seg}:
          found.more(Wa.Wasm.export.func(fs, es, name), ts, fs, k, g, args, mem, Wa.Wasm.Module{ts, fs, memory, es, seg})

def invoke.bound(+k: Nat, inst: Gr.Wasm.Instance, +name: List<&2, Word(8n)>, +args: List<&2, U32>) ->
  IB(k, Gr.Wasm.invoke(k, inst, name, args)):
  match inst:
    case Gr.Wasm.Instance{module, +mem}:
      match module:
        case Wa.Wasm.Module{+ts, +fs, +memory, +es, +seg}:
          found.bound(Wa.Wasm.export.func(fs, es, name), ts, fs, k, args, mem, Wa.Wasm.Module{ts, fs, memory, es, seg})

# The host
# --------

def ran.more(a: Gr.Wasm.Invoked, -b: Gr.Wasm.Invoked, h: IM(a, b)) -> OM(Gr.Wasm.run.ran(a), Gr.Wasm.run.ran(b)):
  match a:
    case Gr.Wasm.Invoked.values{+vs, +inst, +n}:
      %h : OM(Gr.Wasm.run.ran(Gr.Wasm.Invoked.values{vs, inst, n}), Gr.Wasm.run.ran(_))
      OM.refl(Gr.Wasm.run.ran(Gr.Wasm.Invoked.values{vs, inst, n}))
    case Gr.Wasm.Invoked.trap{+inst}:
      %h : OM(Gr.Wasm.run.ran(Gr.Wasm.Invoked.trap{inst}), Gr.Wasm.run.ran(_))
      {==}
    case Gr.Wasm.Invoked.not_done{}:
      Unit{}
    case Gr.Wasm.Invoked.unsupported{}:
      %h : OM(Gr.Wasm.run.ran(Gr.Wasm.Invoked.unsupported{}), Gr.Wasm.run.ran(_))
      {==}

def written.more(ok: Bool, +f: Nat, +g: Nat, +inst: Gr.Wasm.Instance, +a: U32, +n: U32) ->
  OM(Gr.Wasm.run.written(ok, f, inst, a, n), Gr.Wasm.run.written(ok, Nat.add(f, g), inst, a, n)):
  match ok:
    case True{}:
      ran.more(Gr.Wasm.invoke(f, inst, Wa.Wasm.name.run(), [a, n]), Gr.Wasm.invoke(Nat.add(f, g), inst, Wa.Wasm.name.run(), [a, n]),
        invoke.more(f, g, inst, Wa.Wasm.name.run(), [a, n]))
    case False{}:
      {==}

def input.more(+f: Nat, +g: Nat, inst: Gr.Wasm.Instance, +a: U32, +n: U32, +i: List<&2, Word(8n)>) ->
  OM(Gr.Wasm.run.input(f, inst, a, n, i), Gr.Wasm.run.input(Nat.add(f, g), inst, a, n, i)):
  match inst:
    case Gr.Wasm.Instance{+module, mem}:
      match mem:
        case Wa.Wasm.Memory{+p, +lim, +gs, +bytes}:
          written.more(Wa.Wasm.fits(p, a, n), f, g,
            Gr.Wasm.Instance{module, Wa.Wasm.Memory{p, lim, gs, Wa.Wasm.write.bytes(i, a, bytes)}}, a, n)

def alloced.if.more(full: Bool, +f: Nat, +g: Nat, +inst: Gr.Wasm.Instance, +a: U32, +n: U32, +i: List<&2, Word(8n)>) ->
  OM(Gr.Wasm.run.alloced.if(full, f, inst, a, n, i), Gr.Wasm.run.alloced.if(full, Nat.add(f, g), inst, a, n, i)):
  match full:
    case True{}:
      {==}
    case False{}:
      input.more(f, g, inst, a, n, i)

def alloced.more(+f: Nat, +g: Nat, r: Gr.Wasm.Invoked, -s: Gr.Wasm.Invoked, h: IM(r, s), hb: IB(f, r), +k: U32, +i: List<&2, Word(8n)>) ->
  OM(Gr.Wasm.run.alloced(r, f, k, i), Gr.Wasm.run.alloced(s, Nat.add(f, g), k, i)):
  match r:
    case Gr.Wasm.Invoked.values{vs, +inst, +used}:
      match vs:
        case Nil{}:
          %h : OM(Gr.Wasm.run.alloced(Gr.Wasm.Invoked.values{Nil{}, inst, used}, f, k, i), Gr.Wasm.run.alloced(_, Nat.add(f, g), k, i))
          {==}
        case Con{+a, +rest}:
          %h : OM(Gr.Wasm.run.alloced(Gr.Wasm.Invoked.values{Con{a, rest}, inst, used}, f, k, i), Gr.Wasm.run.alloced(_, Nat.add(f, g), k, i))
          %sub_add(f, used, hb, g) : OM(Gr.Wasm.run.alloced.if(U32.is_eq(a, 4294967295), Nat.sub(f, used), inst, a, k, i),
            Gr.Wasm.run.alloced.if(U32.is_eq(a, 4294967295), _, inst, a, k, i))
          alloced.if.more(U32.is_eq(a, 4294967295), Nat.sub(f, used), g, inst, a, k, i)
    case Gr.Wasm.Invoked.trap{+inst}:
      %h : OM(Gr.Wasm.run.alloced(Gr.Wasm.Invoked.trap{inst}, f, k, i), Gr.Wasm.run.alloced(_, Nat.add(f, g), k, i))
      {==}
    case Gr.Wasm.Invoked.not_done{}:
      Unit{}
    case Gr.Wasm.Invoked.unsupported{}:
      %h : OM(Gr.Wasm.run.alloced(Gr.Wasm.Invoked.unsupported{}, f, k, i), Gr.Wasm.run.alloced(_, Nat.add(f, g), k, i))
      {==}

def sized.more(n: Maybe<&2, U32>, +f: Nat, +g: Nat, +inst: Gr.Wasm.Instance, +i: List<&2, Word(8n)>) ->
  OM(Gr.Wasm.run.sized(n, f, inst, i), Gr.Wasm.run.sized(n, Nat.add(f, g), inst, i)):
  match n:
    case None{}:
      {==}
    case Some{+k}:
      alloced.more(f, g, Gr.Wasm.invoke(f, inst, Wa.Wasm.name.alloc(), [k]), Gr.Wasm.invoke(Nat.add(f, g), inst, Wa.Wasm.name.alloc(), [k]),
        invoke.more(f, g, inst, Wa.Wasm.name.alloc(), [k]), invoke.bound(f, inst, Wa.Wasm.name.alloc(), [k]), k, i)

def instance.more(ok: Bool, +f: Nat, +g: Nat, +inst: Gr.Wasm.Instance, +i: List<&2, Word(8n)>) ->
  OM(Gr.Wasm.run.instance(ok, f, inst, i), Gr.Wasm.run.instance(ok, Nat.add(f, g), inst, i)):
  match ok:
    case True{}:
      sized.more(Wa.Wasm.length32(i), f, g, inst, i)
    case False{}:
      {==}

def made.more(+f: Nat, +g: Nat, made: Gr.Wasm.Made, +i: List<&2, Word(8n)>) ->
  OM(Gr.Wasm.run.made(f, made, i), Gr.Wasm.run.made(Nat.add(f, g), made, i)):
  match made:
    case Gr.Wasm.Made.instance{+inst}:
      instance.more(Gr.Wasm.run.is_host(inst), f, g, inst, i)
    case Gr.Wasm.Made.unsupported{}:
      {==}
    case Gr.Wasm.Made.out_of_memory{}:
      {==}
    case Gr.Wasm.Made.trap{}:
      {==}

def run.om(+f: Nat, +g: Nat, +w: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, eng: Gr.Wasm.Engine) ->
  OM(Gr.Wasm.run(f, w, i, eng), Gr.Wasm.run(Nat.add(f, g), w, i, eng)):
  match eng:
    case Gr.Wasm.Engine{+m, +gs}:
      made.more(f, g, Gr.Wasm.instantiate(w, m, gs), i)

# The lemma
# ---------

def OM.rw(-a: Wa.Wasm.Outcome, -x: Wa.Wasm.Outcome, -b: Wa.Wasm.Outcome, e: {a == x : Wa.Wasm.Outcome}, h: OM(a, b)) -> OM(x, b):
  %e : OM(_, b)
  h

def OM.use(x: Wa.Wasm.Outcome, -b: Wa.Wasm.Outcome, nd: {done(x) == True{} : Bool}, h: OM(x, b)) -> {b == x : Wa.Wasm.Outcome}:
  match x:
    case Wa.Wasm.Outcome.result{+bs}:
      Equal.sym(Wa.Wasm.Outcome, Wa.Wasm.Outcome.result{bs}, b, h)
    case Wa.Wasm.Outcome.out_of_memory{}:
      Equal.sym(Wa.Wasm.Outcome, Wa.Wasm.Outcome.out_of_memory{}, b, h)
    case Wa.Wasm.Outcome.out_of_stack{}:
      Equal.sym(Wa.Wasm.Outcome, Wa.Wasm.Outcome.out_of_stack{}, b, h)
    case Wa.Wasm.Outcome.refused{}:
      Equal.sym(Wa.Wasm.Outcome, Wa.Wasm.Outcome.refused{}, b, h)
    case Wa.Wasm.Outcome.no_result{}:
      Equal.sym(Wa.Wasm.Outcome, Wa.Wasm.Outcome.no_result{}, b, h)
    case Wa.Wasm.Outcome.unsupported{}:
      Equal.sym(Wa.Wasm.Outcome, Wa.Wasm.Outcome.unsupported{}, b, h)
    case Wa.Wasm.Outcome.trap{}:
      Equal.sym(Wa.Wasm.Outcome, Wa.Wasm.Outcome.trap{}, b, h)
    case Wa.Wasm.Outcome.not_done{}:
      Empty.absurd({b == Wa.Wasm.Outcome.not_done{} : Wa.Wasm.Outcome}, PN.false_ne_true(nd))

# more fuel never changes an outcome that is not not_done
def run.more(+f: Nat, +g: Nat, +w: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +eng: Gr.Wasm.Engine, +x: Wa.Wasm.Outcome,
  nd: {done(x) == True{} : Bool},
  e: {Gr.Wasm.run(f, w, i, eng) == x : Wa.Wasm.Outcome}
) -> {Gr.Wasm.run(Nat.add(f, g), w, i, eng) == x : Wa.Wasm.Outcome}:
  OM.use(x, Gr.Wasm.run(Nat.add(f, g), w, i, eng), nd,
    OM.rw(Gr.Wasm.run(f, w, i, eng), x, Gr.Wasm.run(Nat.add(f, g), w, i, eng), e, run.om(f, g, w, i, eng)))
