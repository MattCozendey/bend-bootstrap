import Base
import ./schema.bend as ABI
import ./budget.bend as Budget
import ../../../Wasm/impl.bend as W
import ./request.bend as Request
import ../../Cir/simulation_numbers.bend as Z
import ../../Cir/simulation_relation.bend as Q
import ../../Cir/simulation_steps.bend as S
import ../../need_big.bend as N
import ./proof.bend as P
import ./install.bend as L
import ./host.bend as H
import ./whole.bend as Whole

# Allocation and dispatch consume the same fuel pool. A miss can
# charge dispatch before or after allocation, even when fuel runs out.
def charge(+f: Nat, +x: Nat, +y: Nat) ->
  {Nat.sub(Nat.sub(f, x), y) == Nat.sub(f, Nat.add(x, y)) : Nat}:
  match f x:
    case 0n _: {==}
    case 1n+_ 0n: {==}
    case 1n++g 1n++k: charge(g, k, y)

def swap(+f: Nat, +x: Nat, +y: Nat) ->
  {Nat.sub(Nat.sub(f, x), y) == Nat.sub(Nat.sub(f, y), x) : Nat}:
  %Equal.sym(Nat, Nat.sub(Nat.sub(f, y), x), Nat.sub(f, Nat.add(y, x)), charge(f, y, x)) :
    {Nat.sub(Nat.sub(f, x), y) == _ : Nat}
  %N.add_zero(x) : {Nat.sub(Nat.sub(f, x), y) == Nat.sub(f, Nat.add(y, _)) : Nat}
  %N.add_swap(x, y, 0n) : {Nat.sub(Nat.sub(f, x), y) == Nat.sub(f, _) : Nat}
  %Equal.sym(Nat, Nat.add(y, 0n), y, N.add_zero(y)) :
    {Nat.sub(Nat.sub(f, x), y) == Nat.sub(f, Nat.add(x, _)) : Nat}
  charge(f, x, y)

def result(+fuel: Nat, +used: Nat, +actual: W.Wasm.Outcome, -old: Nat -> W.Wasm.Outcome, +bytes: List<&2, Word(8n)>) -> Data:
  Budget.bounded(Budget.bound(ABI.empty()), j => S.OR({actual == old(Nat.sub(fuel, j)) : W.Wasm.Outcome},
    H.hit(Nat.sub(fuel, used), Nat.add(j, 128n), actual, bytes)))

def debit(+fuel: Nat, +used: Nat, +actual: W.Wasm.Outcome, -old: Nat -> W.Wasm.Outcome, +bytes: List<&2, Word(8n)>,
  h: H.result(Budget.bound(ABI.empty()), Nat.sub(fuel, used), actual, old, bytes)) ->
  result(fuel, used, actual, f => old(Nat.sub(f, used)), bytes):
  (+j, (le, branch)) = h
  match branch:
    case Inl{eq}:
      (j, (le, Inl{(%swap(fuel, used, j) : {actual == old(_) : W.Wasm.Outcome}; eq)}))
    case Inr{hit}: (j, (le, Inr{hit}))

def both(+full: Bool, +fuel: Nat, +used: Nat, +base: W.Wasm.Module, +a: U32, +n: U32, +mem: W.Wasm.Memory, +input: List<&2, Word(8n)>) -> Data:
  result(fuel, used, W.Wasm.run.alloced.if(full, Nat.sub(fuel, used), W.Wasm.Instance{L.install(base), mem}, a, n, input),
    k => W.Wasm.run.alloced.if(full, Nat.sub(k, used), W.Wasm.Instance{base, mem}, a, n, input), Request.dispatch(input))

def copied(+fits: Bool, +fuel: Nat, +used: Nat, +base: W.Wasm.Module, +a: U32, +n: U32, +mem: W.Wasm.Memory, +bytes: List<&2, Word(8n)>) -> Data:
  result(fuel, used, W.Wasm.run.written(fits, Nat.sub(fuel, used), W.Wasm.Instance{L.install(base), mem}, a, n),
    k => W.Wasm.run.written(fits, Nat.sub(k, used), W.Wasm.Instance{base, mem}, a, n), bytes)

def alloced(fuel: Nat, c: W.Wasm.Call, base: W.Wasm.Module, n: U32, input: List<&2, Word(8n)>) -> W.Wasm.Outcome:
  W.Wasm.run.alloced(W.Wasm.invoked(c, base), fuel, n, input)

def outcome(+fuel: Nat, +used: Nat, +c: W.Wasm.Call, +base: W.Wasm.Module, +n: U32, +input: List<&2, Word(8n)>) -> Data:
  result(fuel, used, alloced(fuel, c, L.install(base), n, input),
    k => alloced(k, c, base, n, input), Request.dispatch(input))

def installed(+input: List<&2, Word(8n)>, +a: U32, +m: W.Wasm.Bytes, +n: U32, +w: Nat, +hw: {w == Z.H.W(32n) : Nat},
  +sized: {W.Wasm.length32(input) == Some{n} : Maybe<&2, U32>},
  +upper: N.Le(1n+Nat.add(U32.to_nat(n), U32.to_nat(a)), w),
  +fuel: Nat, +used: Nat, +ts: List<&2, W.Wasm.Type>, +alloc: W.Wasm.Func, +count: Nat,
  +body: List<&2, W.Wasm.Instr>, +rest: List<&2, W.Wasm.Func>,
  +pg: U32, +lim: U32, +gs: List<&2, Bool>, +fit: {W.Wasm.fits(pg, a, n) == True{} : Bool},
  +fresh: {U32.is_eq(a, 4294967295) == False{} : Bool},
  +lo: N.Le(16n, U32.to_nat(a)), +cap: N.Le(Q.PB(pg), w),
  +limits: Maybe<&2, W.Wasm.Limits>, +seg: Maybe<&2, W.Wasm.Segment>) ->
  outcome(fuel, used, W.Wasm.Call.done{[a], W.Wasm.Memory{pg, lim, gs, m}, used}, H.module(ts, alloc, count, body, rest, limits, seg), n, input):
  +base = H.module(ts, alloc, count, body, rest, limits, seg)
  +mem : W.Wasm.Memory = W.Wasm.Memory{pg, lim, gs, W.Wasm.write.bytes(input, a, m)}
  %Equal.sym(Bool, U32.is_eq(a, 4294967295), False{}, fresh) :
    both(_, fuel, used, base, a, n, W.Wasm.Memory{pg, lim, gs, m}, input)
  %Equal.sym(Bool, W.Wasm.fits(pg, a, n), True{}, fit) :
    copied(_, fuel, used, base, a, n, mem, Request.dispatch(input))
  debit(fuel, used, W.Wasm.run.written(True{}, Nat.sub(fuel, used), W.Wasm.Instance{L.install(base), mem}, a, n),
    k => W.Wasm.run.written(True{}, k, W.Wasm.Instance{base, mem}, a, n), Request.dispatch(input),
    Whole.installed(input, a, m, n, w, hw, sized, upper, Nat.sub(fuel, used), ts, alloc, count, body, rest,
      pg, lim, gs, fit, lo, cap, limits, seg))

# Only an address returned by alloc needs a writable span. Neither
# failure nor exhaustion requires an assumption about the memory.
def geometry(c: W.Wasm.Call, +n: U32, +w: Nat) -> Data:
  match c:
    case W.Wasm.Call.done{Con{+a, _}, W.Wasm.Memory{+pg, _, _, _}, _}:
      S.OR({U32.is_eq(a, 4294967295) == True{} : Bool},
        S.P2({U32.is_eq(a, 4294967295) == False{} : Bool},
          S.P2({W.Wasm.fits(pg, a, n) == True{} : Bool},
            S.P2(N.Le(1n+Nat.add(U32.to_nat(n), U32.to_nat(a)), w),
              S.P2(N.Le(16n, U32.to_nat(a)), N.Le(Q.PB(pg), w))))))
    case W.Wasm.Call.done{Nil{}, _, _}: Unit
    case W.Wasm.Call.trap{_}: Unit
    case W.Wasm.Call.not_done{}: Unit

def used(c: W.Wasm.Call) -> Nat:
  match c:
    case W.Wasm.Call.done{_, _, k}: k
    case W.Wasm.Call.trap{_}: 0n
    case W.Wasm.Call.not_done{}: 0n

def all(+input: List<&2, Word(8n)>, +n: U32, +w: Nat, +hw: {w == Z.H.W(32n) : Nat},
  +sized: {W.Wasm.length32(input) == Some{n} : Maybe<&2, U32>},
  +fuel: Nat, +ts: List<&2, W.Wasm.Type>, +alloc: W.Wasm.Func, +count: Nat,
  +body: List<&2, W.Wasm.Instr>, +rest: List<&2, W.Wasm.Func>,
  +limits: Maybe<&2, W.Wasm.Limits>, +seg: Maybe<&2, W.Wasm.Segment>,
  +c: W.Wasm.Call, h: geometry(c, n, w)) ->
  outcome(fuel, used(c), c, H.module(ts, alloc, count, body, rest, limits, seg), n, input):
  match c:
    case W.Wasm.Call.not_done{}: (0n, (N.le_zero(Budget.bound(ABI.empty())), Inl{{==}}))
    case W.Wasm.Call.trap{_}: (0n, (N.le_zero(Budget.bound(ABI.empty())), Inl{{==}}))
    case W.Wasm.Call.done{Nil{}, _, _}: (0n, (N.le_zero(Budget.bound(ABI.empty())), Inl{{==}}))
    case W.Wasm.Call.done{Con{+a, _}, W.Wasm.Memory{+pg, +lim, +gs, +m}, +k}:
      match h:
        case Inl{full}:
          +base = H.module(ts, alloc, count, body, rest, limits, seg)
          %Equal.sym(Bool, U32.is_eq(a, 4294967295), True{}, full) :
            both(_, fuel, k, base, a, n, W.Wasm.Memory{pg, lim, gs, m}, input)
          (0n, (N.le_zero(Budget.bound(ABI.empty())), Inl{{==}}))
        case Inr{span}:
          (fresh, (fit, (upper, (lo, cap)))) = span
          installed(input, a, m, n, w, hw, sized, upper, fuel, k, ts, alloc, count, body, rest,
            pg, lim, gs, fit, fresh, lo, cap, limits, seg)
