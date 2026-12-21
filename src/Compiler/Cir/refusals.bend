# Refusals
# ========
#
# Wasm.run, on any engine, gives what the granting run of grants.bend gives
# on the engine's pages and answers to grows, runs out of stack, or is
# refused: an engine's refusal of a call or of the module only ends a run
# early. Each relation below pairs a value of Wasm/impl.bend with one of
# grants.bend, by the erasure of the engine's answers to calls.

import Base
import ../../Wasm/i32/impl.bend as Wa
import ./grants.bend as Gr

# Relations
# ---------

# a call, less the engine's answers that it leaves; a refusal of a call
# erases to no end, as the granting call never refuses
def rc.erase(c: Wa.Wasm.Call) -> Gr.Wasm.Call:
  match c:
    case Wa.Wasm.Call.done{rs, m, _, n}:
      Gr.Wasm.Call.done{rs, m, n}
    case Wa.Wasm.Call.trap{m, _}:
      Gr.Wasm.Call.trap{m}
    case Wa.Wasm.Call.out_of_stack{}:
      Gr.Wasm.Call.not_done{}
    case Wa.Wasm.Call.not_done{}:
      Gr.Wasm.Call.not_done{}

# the call c refuses a call, or ends as d
def RC(c: Wa.Wasm.Call, d: Gr.Wasm.Call) -> Type:
  Or({c == Wa.Wasm.Call.out_of_stack{} : Wa.Wasm.Call}, {rc.erase(c) == d : Gr.Wasm.Call})

# an invocation, less the engine's answers that it leaves
def ri.erase(r: Wa.Wasm.Invoked) -> Gr.Wasm.Invoked:
  match r:
    case Wa.Wasm.Invoked.values{vs, Wa.Wasm.Instance{mod, mem, _}, n}:
      Gr.Wasm.Invoked.values{vs, Gr.Wasm.Instance{mod, mem}, n}
    case Wa.Wasm.Invoked.trap{Wa.Wasm.Instance{mod, mem, _}}:
      Gr.Wasm.Invoked.trap{Gr.Wasm.Instance{mod, mem}}
    case Wa.Wasm.Invoked.out_of_stack{}:
      Gr.Wasm.Invoked.not_done{}
    case Wa.Wasm.Invoked.not_done{}:
      Gr.Wasm.Invoked.not_done{}
    case Wa.Wasm.Invoked.unsupported{}:
      Gr.Wasm.Invoked.unsupported{}

# the invocation r refuses a call, or ends as s
def RI(r: Wa.Wasm.Invoked, s: Gr.Wasm.Invoked) -> Type:
  Or({r == Wa.Wasm.Invoked.out_of_stack{} : Wa.Wasm.Invoked}, {ri.erase(r) == s : Gr.Wasm.Invoked})

# the outcome x is y, or out of stack
def RO(x: Wa.Wasm.Outcome, y: Wa.Wasm.Outcome) -> Type:
  Or({x == y : Wa.Wasm.Outcome}, {x == Wa.Wasm.Outcome.out_of_stack{} : Wa.Wasm.Outcome})

# the outcome x is y, out of stack, or refused
def RF(x: Wa.Wasm.Outcome, y: Wa.Wasm.Outcome) -> Type:
  Or({x == y : Wa.Wasm.Outcome},
    Or({x == Wa.Wasm.Outcome.out_of_stack{} : Wa.Wasm.Outcome}, {x == Wa.Wasm.Outcome.refused{} : Wa.Wasm.Outcome}))

# Calls
# -----

def rc.erase.plus(c: Wa.Wasm.Call) -> {rc.erase(Wa.Wasm.call.plus(c)) == Gr.Wasm.call.plus(rc.erase(c)) : Gr.Wasm.Call}:
  match c:
    case Wa.Wasm.Call.done{rs, m, cs, n}:
      {==}
    case Wa.Wasm.Call.trap{m, cs}:
      {==}
    case Wa.Wasm.Call.out_of_stack{}:
      {==}
    case Wa.Wasm.Call.not_done{}:
      {==}

def rc.plus(+c: Wa.Wasm.Call, +d: Gr.Wasm.Call, r: RC(c, d)) -> RC(Wa.Wasm.call.plus(c), Gr.Wasm.call.plus(d)):
  match r:
    case Inl{e}:
      Inl{Equal.cong(Wa.Wasm.Call, Wa.Wasm.Call, z => Wa.Wasm.call.plus(z), c, Wa.Wasm.Call.out_of_stack{}, e)}
    case Inr{e}:
      Inr{Equal.trans(Gr.Wasm.Call, rc.erase(Wa.Wasm.call.plus(c)), Gr.Wasm.call.plus(rc.erase(c)), Gr.Wasm.call.plus(d),
        rc.erase.plus(c), Equal.cong(Gr.Wasm.Call, Gr.Wasm.Call, z => Gr.Wasm.call.plus(z), rc.erase(c), d, e))}

# a pushed call: granted, it goes on as the granting call; refused, it ends
def rc.pushed(ok: Bool, +F: Nat, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +fs: List<&2, Wa.Wasm.Frame>,
  +m: Wa.Wasm.Memory, +cs: List<&2, Nat>,
  r: RC(Wa.Wasm.call.go(F, ts, fns, fs, m, cs), Gr.Wasm.call.go(F, ts, fns, fs, m))) ->
  RC(Wa.Wasm.call.pushed(ok, fs, m, cs, fs2 => m2 => c2 => Wa.Wasm.call.go(F, ts, fns, fs2, m2, c2)), Gr.Wasm.call.go(F, ts, fns, fs, m)):
  match ok:
    case True{}:
      r
    case False{}:
      Inl{{==}}

def rc.ret(+F: Nat, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +rs: List<&2, U32>, callers: List<&2, Wa.Wasm.Frame>,
  +m: Wa.Wasm.Memory, +cs: List<&2, Nat>,
  ih: @fs2: List<&2, Wa.Wasm.Frame> -> @m2: Wa.Wasm.Memory -> @c2: List<&2, Nat> ->
    RC(Wa.Wasm.call.go(F, ts, fns, fs2, m2, c2), Gr.Wasm.call.go(F, ts, fns, fs2, m2))) ->
  RC(Wa.Wasm.call.return(rs, callers, m, cs, fs2 => m2 => c2 => Wa.Wasm.call.go(F, ts, fns, fs2, m2, c2)),
    Gr.Wasm.call.return(rs, callers, m, fs2 => m2 => Gr.Wasm.call.go(F, ts, fns, fs2, m2))):
  match callers:
    case Nil{}:
      Inr{{==}}
    case Con{Wa.Wasm.Frame{+code, +ls, +res, +stk, +loc}, +rest}:
      rc.plus(Wa.Wasm.call.go(F, ts, fns, Con{Wa.Wasm.Frame{code, ls, res, List.append(&2, U32, List.reverse(&2, U32, rs), stk), loc}, rest}, m, cs),
        Gr.Wasm.call.go(F, ts, fns, Con{Wa.Wasm.Frame{code, ls, res, List.append(&2, U32, List.reverse(&2, U32, rs), stk), loc}, rest}, m),
        ih(Con{Wa.Wasm.Frame{code, ls, res, List.append(&2, U32, List.reverse(&2, U32, rs), stk), loc}, rest}, m, cs))

def rc.stepped(+F: Nat, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, s: Wa.Wasm.Step, +callers: List<&2, Wa.Wasm.Frame>,
  +cs: List<&2, Nat>,
  ih: @fs2: List<&2, Wa.Wasm.Frame> -> @m2: Wa.Wasm.Memory -> @c2: List<&2, Nat> ->
    RC(Wa.Wasm.call.go(F, ts, fns, fs2, m2, c2), Gr.Wasm.call.go(F, ts, fns, fs2, m2))) ->
  RC(Wa.Wasm.call.stepped(s, callers, cs, fs2 => m2 => c2 => Wa.Wasm.call.go(F, ts, fns, fs2, m2, c2)),
    Gr.Wasm.call.stepped(s, callers, fs2 => m2 => Gr.Wasm.call.go(F, ts, fns, fs2, m2))):
  match s:
    case Wa.Wasm.Step.next{+g, +m}:
      rc.plus(Wa.Wasm.call.go(F, ts, fns, Con{g, callers}, m, cs), Gr.Wasm.call.go(F, ts, fns, Con{g, callers}, m),
        ih(Con{g, callers}, m, cs))
    case Wa.Wasm.Step.call{+callee, +caller, +m}:
      rc.plus(
        Wa.Wasm.call.pushed(Wa.Wasm.grants.call(cs, 2n+List.length(&2, Wa.Wasm.Frame, callers)), Con{callee, Con{caller, callers}}, m,
          List.drop(&2, Nat, cs, 1n), fs2 => m2 => c2 => Wa.Wasm.call.go(F, ts, fns, fs2, m2, c2)),
        Gr.Wasm.call.go(F, ts, fns, Con{callee, Con{caller, callers}}, m),
        rc.pushed(Wa.Wasm.grants.call(cs, 2n+List.length(&2, Wa.Wasm.Frame, callers)), F, ts, fns, Con{callee, Con{caller, callers}}, m,
          List.drop(&2, Nat, cs, 1n), ih(Con{callee, Con{caller, callers}}, m, List.drop(&2, Nat, cs, 1n))))
    case Wa.Wasm.Step.done{+rs, +m}:
      rc.ret(F, ts, fns, rs, callers, m, cs, ih)
    case Wa.Wasm.Step.trap{m}:
      Inr{{==}}

# a running call stack, with any answers to calls, refuses a call or ends
# as the granting one
def rc.go(+F: Nat, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, fs: List<&2, Wa.Wasm.Frame>, +m: Wa.Wasm.Memory,
  +cs: List<&2, Nat>) ->
  RC(Wa.Wasm.call.go(F, ts, fns, fs, m, cs), Gr.Wasm.call.go(F, ts, fns, fs, m)):
  match F:
    case 0n:
      Inr{{==}}
    case 1n+k:
      match fs:
        case Nil{}:
          Inr{{==}}
        case Con{+f, +callers}:
          rc.stepped(k, ts, fns, Wa.Wasm.step(ts, fns, f, m), callers, cs,
            fs2 => m2 => c2 => rc.go(k, ts, fns, fs2, m2, c2))

def rc.call(+F: Nat, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +q: Nat, func: Wa.Wasm.Func, +args: List<&2, U32>,
  +m: Wa.Wasm.Memory, +cs: List<&2, Nat>) ->
  RC(Wa.Wasm.call(F, ts, fns, q, func, args, m, cs), Gr.Wasm.call(F, ts, fns, q, func, args, m)):
  match func:
    case Wa.Wasm.Func{x, +n, +body}:
      rc.pushed(Wa.Wasm.grants.call(cs, 1n), F, ts, fns,
        [Wa.Wasm.Frame{body, Nil{}, q, Nil{}, List.append(&2, U32, args, List.replicate(U32, n, 0))}], m, List.drop(&2, Nat, cs, 1n),
        rc.go(F, ts, fns, [Wa.Wasm.Frame{body, Nil{}, q, Nil{}, List.append(&2, U32, args, List.replicate(U32, n, 0))}], m,
          List.drop(&2, Nat, cs, 1n)))

# Invocations
# -----------

def ri.erase.invoked(c: Wa.Wasm.Call, +mod: Wa.Wasm.Module) ->
  {ri.erase(Wa.Wasm.invoked(c, mod)) == Gr.Wasm.invoked(rc.erase(c), mod) : Gr.Wasm.Invoked}:
  match c:
    case Wa.Wasm.Call.done{rs, m, cs, n}:
      {==}
    case Wa.Wasm.Call.trap{m, cs}:
      {==}
    case Wa.Wasm.Call.out_of_stack{}:
      {==}
    case Wa.Wasm.Call.not_done{}:
      {==}

def ri.invoked(+c: Wa.Wasm.Call, +d: Gr.Wasm.Call, +mod: Wa.Wasm.Module, r: RC(c, d)) ->
  RI(Wa.Wasm.invoked(c, mod), Gr.Wasm.invoked(d, mod)):
  match r:
    case Inl{e}:
      Inl{Equal.cong(Wa.Wasm.Call, Wa.Wasm.Invoked, z => Wa.Wasm.invoked(z, mod), c, Wa.Wasm.Call.out_of_stack{}, e)}
    case Inr{e}:
      Inr{Equal.trans(Gr.Wasm.Invoked, ri.erase(Wa.Wasm.invoked(c, mod)), Gr.Wasm.invoked(rc.erase(c), mod), Gr.Wasm.invoked(d, mod),
        ri.erase.invoked(c, mod), Equal.cong(Gr.Wasm.Call, Gr.Wasm.Invoked, z => Gr.Wasm.invoked(z, mod), rc.erase(c), d, e))}

def ri.arity(ok: Bool, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +q: Nat, +f: Wa.Wasm.Func, +F: Nat,
  +args: List<&2, U32>, +m: Wa.Wasm.Memory, +cs: List<&2, Nat>, +mod: Wa.Wasm.Module) ->
  RI(Wa.Wasm.invoke.arity(ok, ts, fns, q, f, F, args, m, cs, mod), Gr.Wasm.invoke.arity(ok, ts, fns, q, f, F, args, m, mod)):
  match ok:
    case True{}:
      ri.invoked(Wa.Wasm.call(F, ts, fns, q, f, args, m, cs), Gr.Wasm.call(F, ts, fns, q, f, args, m), mod,
        rc.call(F, ts, fns, q, f, args, m, cs))
    case False{}:
      Inr{{==}}

def ri.typed(t: Maybe<&2, Wa.Wasm.Type>, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +f: Wa.Wasm.Func, +F: Nat,
  +args: List<&2, U32>, +m: Wa.Wasm.Memory, +cs: List<&2, Nat>, +mod: Wa.Wasm.Module) ->
  RI(Wa.Wasm.invoke.typed(t, ts, fns, f, F, args, m, cs, mod), Gr.Wasm.invoke.typed(t, ts, fns, f, F, args, m, mod)):
  match t:
    case None{}:
      Inr{{==}}
    case Some{Wa.Wasm.Type{+p, +q}}:
      ri.arity(Nat.is_eq(p, List.length(&2, U32, args)), ts, fns, q, f, F, args, m, cs, mod)

def ri.found(f: Maybe<&2, Wa.Wasm.Func>, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +F: Nat,
  +args: List<&2, U32>, +m: Wa.Wasm.Memory, +cs: List<&2, Nat>, +mod: Wa.Wasm.Module) ->
  RI(Wa.Wasm.invoke.found(f, ts, fns, F, args, m, cs, mod), Gr.Wasm.invoke.found(f, ts, fns, F, args, m, mod)):
  match f:
    case None{}:
      Inr{{==}}
    case Some{Wa.Wasm.Func{+x, +n, +body}}:
      ri.typed(Wa.Wasm.type.at(ts, x), ts, fns, Wa.Wasm.Func{x, n, body}, F, args, m, cs, mod)

# an invocation, with any answers to calls, refuses a call or ends as the
# granting one
def ri.invoke(+F: Nat, mod: Wa.Wasm.Module, +m: Wa.Wasm.Memory, +cs: List<&2, Nat>, +name: List<&2, Word(8n)>,
  +args: List<&2, U32>) ->
  RI(Wa.Wasm.invoke(F, Wa.Wasm.Instance{mod, m, cs}, name, args), Gr.Wasm.invoke(F, Gr.Wasm.Instance{mod, m}, name, args)):
  match mod:
    case Wa.Wasm.Module{+ts, +fns, +memory, +es, +seg}:
      ri.found(Wa.Wasm.export.func(fns, es, name), ts, fns, F, args, m, cs, Wa.Wasm.Module{ts, fns, memory, es, seg})

# Host
# ----

# what run gives, from an invocation that does not refuse a call
def ro.ran.erase(r: Wa.Wasm.Invoked) -> RO(Wa.Wasm.run.ran(r), Gr.Wasm.run.ran(ri.erase(r))):
  match r:
    case Wa.Wasm.Invoked.values{Con{s, rest}, Wa.Wasm.Instance{mod, mem, cs}, n}:
      Inl{{==}}
    case Wa.Wasm.Invoked.values{Nil{}, Wa.Wasm.Instance{mod, mem, cs}, n}:
      Inl{{==}}
    case Wa.Wasm.Invoked.trap{Wa.Wasm.Instance{mod, mem, cs}}:
      Inl{{==}}
    case Wa.Wasm.Invoked.out_of_stack{}:
      Inr{{==}}
    case Wa.Wasm.Invoked.not_done{}:
      Inl{{==}}
    case Wa.Wasm.Invoked.unsupported{}:
      Inl{{==}}

def ro.ran(+r: Wa.Wasm.Invoked, +s: Gr.Wasm.Invoked, q: RI(r, s)) -> RO(Wa.Wasm.run.ran(r), Gr.Wasm.run.ran(s)):
  match q:
    case Inl{e}:
      Inr{Equal.cong(Wa.Wasm.Invoked, Wa.Wasm.Outcome, z => Wa.Wasm.run.ran(z), r, Wa.Wasm.Invoked.out_of_stack{}, e)}
    case Inr{e}:
      %e : RO(Wa.Wasm.run.ran(r), Gr.Wasm.run.ran(_))
      ro.ran.erase(r)

def ro.written(ok: Bool, +F: Nat, +mod: Wa.Wasm.Module, +m: Wa.Wasm.Memory, +cs: List<&2, Nat>, +a: U32, +n: U32) ->
  RO(Wa.Wasm.run.written(ok, F, Wa.Wasm.Instance{mod, m, cs}, a, n), Gr.Wasm.run.written(ok, F, Gr.Wasm.Instance{mod, m}, a, n)):
  match ok:
    case True{}:
      ro.ran(Wa.Wasm.invoke(F, Wa.Wasm.Instance{mod, m, cs}, Wa.Wasm.name.run(), [a, n]),
        Gr.Wasm.invoke(F, Gr.Wasm.Instance{mod, m}, Wa.Wasm.name.run(), [a, n]),
        ri.invoke(F, mod, m, cs, Wa.Wasm.name.run(), [a, n]))
    case False{}:
      Inl{{==}}

def ro.input(+F: Nat, +mod: Wa.Wasm.Module, m: Wa.Wasm.Memory, +cs: List<&2, Nat>, +a: U32, +n: U32, +i: List<&2, Word(8n)>) ->
  RO(Wa.Wasm.run.input(F, Wa.Wasm.Instance{mod, m, cs}, a, n, i), Gr.Wasm.run.input(F, Gr.Wasm.Instance{mod, m}, a, n, i)):
  match m:
    case Wa.Wasm.Memory{+p, +lim, +gs, +bytes}:
      ro.written(Wa.Wasm.fits(p, a, n), F, mod, Wa.Wasm.Memory{p, lim, gs, Wa.Wasm.write.bytes(i, a, bytes)}, cs, a, n)

def ro.alloced.if(full: Bool, +F: Nat, +mod: Wa.Wasm.Module, +m: Wa.Wasm.Memory, +cs: List<&2, Nat>, +a: U32, +n: U32,
  +i: List<&2, Word(8n)>) ->
  RO(Wa.Wasm.run.alloced.if(full, F, Wa.Wasm.Instance{mod, m, cs}, a, n, i), Gr.Wasm.run.alloced.if(full, F, Gr.Wasm.Instance{mod, m}, a, n, i)):
  match full:
    case True{}:
      Inl{{==}}
    case False{}:
      ro.input(F, mod, m, cs, a, n, i)

def ro.alloced.erase(r: Wa.Wasm.Invoked, +F: Nat, +n: U32, +i: List<&2, Word(8n)>) ->
  RO(Wa.Wasm.run.alloced(r, F, n, i), Gr.Wasm.run.alloced(ri.erase(r), F, n, i)):
  match r:
    case Wa.Wasm.Invoked.values{Con{+a, rest}, Wa.Wasm.Instance{+mod, +mem, +cs}, +used}:
      ro.alloced.if(U32.is_eq(a, 4294967295), Nat.sub(F, used), mod, mem, cs, a, n, i)
    case Wa.Wasm.Invoked.values{Nil{}, Wa.Wasm.Instance{mod, mem, cs}, used}:
      Inl{{==}}
    case Wa.Wasm.Invoked.trap{Wa.Wasm.Instance{mod, mem, cs}}:
      Inl{{==}}
    case Wa.Wasm.Invoked.out_of_stack{}:
      Inr{{==}}
    case Wa.Wasm.Invoked.not_done{}:
      Inl{{==}}
    case Wa.Wasm.Invoked.unsupported{}:
      Inl{{==}}

def ro.alloced(+r: Wa.Wasm.Invoked, +s: Gr.Wasm.Invoked, +F: Nat, +n: U32, +i: List<&2, Word(8n)>, q: RI(r, s)) ->
  RO(Wa.Wasm.run.alloced(r, F, n, i), Gr.Wasm.run.alloced(s, F, n, i)):
  match q:
    case Inl{e}:
      Inr{Equal.cong(Wa.Wasm.Invoked, Wa.Wasm.Outcome, z => Wa.Wasm.run.alloced(z, F, n, i), r, Wa.Wasm.Invoked.out_of_stack{}, e)}
    case Inr{e}:
      %e : RO(Wa.Wasm.run.alloced(r, F, n, i), Gr.Wasm.run.alloced(_, F, n, i))
      ro.alloced.erase(r, F, n, i)

def ro.sized(k: Maybe<&2, U32>, +F: Nat, +mod: Wa.Wasm.Module, +m: Wa.Wasm.Memory, +cs: List<&2, Nat>, +i: List<&2, Word(8n)>) ->
  RO(Wa.Wasm.run.sized(k, F, Wa.Wasm.Instance{mod, m, cs}, i), Gr.Wasm.run.sized(k, F, Gr.Wasm.Instance{mod, m}, i)):
  match k:
    case None{}:
      Inl{{==}}
    case Some{+n}:
      ro.alloced(Wa.Wasm.invoke(F, Wa.Wasm.Instance{mod, m, cs}, Wa.Wasm.name.alloc(), [n]),
        Gr.Wasm.invoke(F, Gr.Wasm.Instance{mod, m}, Wa.Wasm.name.alloc(), [n]), F, n, i,
        ri.invoke(F, mod, m, cs, Wa.Wasm.name.alloc(), [n]))

def ro.instance(ok: Bool, +F: Nat, +mod: Wa.Wasm.Module, +m: Wa.Wasm.Memory, +cs: List<&2, Nat>, +i: List<&2, Word(8n)>) ->
  RO(Wa.Wasm.run.instance(ok, F, Wa.Wasm.Instance{mod, m, cs}, i), Gr.Wasm.run.instance(ok, F, Gr.Wasm.Instance{mod, m}, i)):
  match ok:
    case True{}:
      ro.sized(Wa.Wasm.length32(i), F, mod, m, cs, i)
    case False{}:
      Inl{{==}}

def ro.is_host(mod: Wa.Wasm.Module, -m: Wa.Wasm.Memory, -cs: List<&2, Nat>) ->
  {Gr.Wasm.run.is_host(Gr.Wasm.Instance{mod, m}) == Wa.Wasm.run.is_host(Wa.Wasm.Instance{mod, m, cs}) : Bool}:
  match mod:
    case Wa.Wasm.Module{ts, fns, memory, es, seg}:
      {==}

def ro.made(+F: Nat, +mod: Wa.Wasm.Module, +m: Wa.Wasm.Memory, +cs: List<&2, Nat>, +i: List<&2, Word(8n)>) ->
  RO(Wa.Wasm.run.made(F, Wa.Wasm.Made.instance{Wa.Wasm.Instance{mod, m, cs}}, i),
    Gr.Wasm.run.made(F, Gr.Wasm.Made.instance{Gr.Wasm.Instance{mod, m}}, i)):
  %Equal.sym(Bool, Gr.Wasm.run.is_host(Gr.Wasm.Instance{mod, m}), Wa.Wasm.run.is_host(Wa.Wasm.Instance{mod, m, cs}), ro.is_host(mod, m, cs)) :
    RO(Wa.Wasm.run.instance(Wa.Wasm.run.is_host(Wa.Wasm.Instance{mod, m, cs}), F, Wa.Wasm.Instance{mod, m, cs}, i),
      Gr.Wasm.run.instance(_, F, Gr.Wasm.Instance{mod, m}, i))
  ro.instance(Wa.Wasm.run.is_host(Wa.Wasm.Instance{mod, m, cs}), F, mod, m, cs, i)

# Instantiation
# -------------

def rf.of(+x: Wa.Wasm.Outcome, +y: Wa.Wasm.Outcome, q: RO(x, y)) -> RF(x, y):
  match q:
    case Inl{e}:
      Inl{e}
    case Inr{e}:
      Inr{Inl{e}}

def rf.init(mm: Maybe<&2, Wa.Wasm.Memory>, +mod: Wa.Wasm.Module, +cs: List<&2, Nat>, +F: Nat, +i: List<&2, Word(8n)>) ->
  RF(Wa.Wasm.run.made(F, Wa.Wasm.instantiate.made(mm, mod, cs), i), Gr.Wasm.run.made(F, Gr.Wasm.instantiate.made(mm, mod), i)):
  match mm:
    case None{}:
      Inl{{==}}
    case Some{+m}:
      rf.of(Wa.Wasm.run.made(F, Wa.Wasm.Made.instance{Wa.Wasm.Instance{mod, m, cs}}, i),
        Gr.Wasm.run.made(F, Gr.Wasm.Made.instance{Gr.Wasm.Instance{mod, m}}, i), ro.made(F, mod, m, cs, i))

def rf.sized(mm: Maybe<&2, Wa.Wasm.Memory>, +seg: Maybe<&2, Wa.Wasm.Segment>, +mod: Wa.Wasm.Module, +cs: List<&2, Nat>, +F: Nat,
  +i: List<&2, Word(8n)>) ->
  RF(Wa.Wasm.run.made(F, Wa.Wasm.instantiate.sized(mm, seg, mod, cs), i), Gr.Wasm.run.made(F, Gr.Wasm.instantiate.sized(mm, seg, mod), i)):
  match mm:
    case None{}:
      Inl{{==}}
    case Some{+m}:
      rf.init(Wa.Wasm.memory.init(seg, m), mod, cs, F, i)

def rf.accepted(a: Bool, mod: Wa.Wasm.Module, +m: U32, +gs: List<&2, Bool>, +cs: List<&2, Nat>, +F: Nat, +i: List<&2, Word(8n)>) ->
  RF(Wa.Wasm.run.made(F, Wa.Wasm.instantiate.accepted(a, mod, m, gs, cs), i),
    Gr.Wasm.run.made(F, Gr.Wasm.instantiate.valid(True{}, mod, m, gs), i)):
  match a:
    case True{}:
      match mod:
        case Wa.Wasm.Module{+ts, +fns, +memory, +es, +seg}:
          rf.sized(Wa.Wasm.memory.of(memory, m, gs), seg, Wa.Wasm.Module{ts, fns, memory, es, seg}, cs, F, i)
    case False{}:
      Inr{Inr{{==}}}

def rf.valid(ok: Bool, +mod: Wa.Wasm.Module, +m: U32, +gs: List<&2, Bool>, +a: Bool, +cs: List<&2, Nat>, +F: Nat,
  +i: List<&2, Word(8n)>) ->
  RF(Wa.Wasm.run.made(F, Wa.Wasm.instantiate.valid(ok, mod, Wa.Wasm.Engine{m, gs, a, cs}), i),
    Gr.Wasm.run.made(F, Gr.Wasm.instantiate.valid(ok, mod, m, gs), i)):
  match ok:
    case True{}:
      rf.accepted(a, mod, m, gs, cs, F, i)
    case False{}:
      Inl{{==}}

def rf.decoded(dm: Maybe<&2, Wa.Wasm.Module>, +m: U32, +gs: List<&2, Bool>, +a: Bool, +cs: List<&2, Nat>, +F: Nat,
  +i: List<&2, Word(8n)>) ->
  RF(Wa.Wasm.run.made(F, Wa.Wasm.instantiate.decoded(dm, Wa.Wasm.Engine{m, gs, a, cs}), i),
    Gr.Wasm.run.made(F, Gr.Wasm.instantiate.decoded(dm, m, gs), i)):
  match dm:
    case None{}:
      Inl{{==}}
    case Some{+mod}:
      rf.valid(Wa.Wasm.valid.module(mod), mod, m, gs, a, cs, F, i)

# a run on any engine gives what the granting run gives on its pages and
# answers to grows, runs out of stack, or is refused
def run.refusals(+F: Nat, +w: List<&2, Word(8n)>, +i: List<&2, Word(8n)>, +m: U32, +gs: List<&2, Bool>, +a: Bool, +cs: List<&2, Nat>) ->
  RF(Wa.Wasm.run(F, w, i, Wa.Wasm.Engine{m, gs, a, cs}), Gr.Wasm.run(F, w, i, Gr.Wasm.Engine{m, gs})):
  rf.decoded(Wa.Wasm.decode.module(w), m, gs, a, cs, F, i)
