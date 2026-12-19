import Base
import ./budget.bend as Budget
import ../../../Wasm/impl.bend as W
import ./request.bend as Request
import ../../Cir/simulation_steps.bend as S
import ../../Cir/simulation_numbers.bend as Z
import ../../Cir/simulation_relation.bend as Q
import ../../need_big.bend as N
import ./check.bend as T
import ./words.bend as Words
import ./proof.bend as P
import ./words_proof.bend as Read
import ./bounds.bend as B
import ./safety.bend as Safe
import ./dispatch.bend as D
import ./install.bend as L
import ./agreement.bend as A
import ./output_proof.bend as Out
import ./output.bend as O
import ./fallback.bend as F
import ./isolated.bend as Iso
import ../Nil/emit.bend as E

# The host has copied the input to its allocated span. A hit must give
# the compiler's own bytes. A miss resumes the original compiler with
# the same arguments, memory and function table, charging prefix steps.
def answer(+limit: Nat, +input: List<&2, Word(8n)>, +fuel: Nat, +actual: W.Wasm.Call, +out: W.Wasm.Memory,
  +ts: List<&2, W.Wasm.Type>, +original: List<&2, W.Wasm.Func>, +base: W.Wasm.Func,
  +a: U32, +n: U32, +mem: W.Wasm.Memory) -> Data:
  Budget.bounded(limit, j => S.OR(
    {actual == D.spend(j, W.Wasm.call(Nat.sub(fuel, j), ts, original, 1n, base, [a, n], mem)) : W.Wasm.Call},
    S.P2({W.Wasm.run.output(out) == W.Wasm.Outcome.result{Request.dispatch(input)} : W.Wasm.Outcome},
      D.returns(fuel, Nat.add(j, 128n), actual, out))))

def equal(+input: List<&2, Word(8n)>, +template: List<&2, Word(8n)>, +tests: List<&2, T.Check>,
  +a: U32, +m: W.Wasm.Bytes, +n: U32, +len: U32, +w: Nat, +hw: {w == Z.H.W(32n) : Nat},
  made: {Words.plan(template) == Some{tests} : Maybe<List<&2, T.Check>>},
  +sized: {W.Wasm.length32(input) == Some{n} : Maybe<&2, U32>},
  templated: {W.Wasm.length32(template) == Some{len} : Maybe<&2, U32>},
  upper: N.Le(1n+Nat.add(U32.to_nat(n), U32.to_nat(a)), w),
  ready: {L.eligible(template) == True{} : Bool}, eq: {n == len : U32},
  matches: P.matches(tests, W.Wasm.write.bytes(input, a, m), a)) ->
  {Request.dispatch(input) == E.bytes() : List<&2, Word(8n)>}:
  +size = B.same(input, template, n, len, sized, templated, eq)
  +l = List.length(&2, Word(8n), input)
  +fit : N.Le(1n+Nat.add(l, U32.to_nat(a)), w) = (%Equal.sym(Nat, l, U32.to_nat(n), B.size(input, n, sized)) :
     N.Le(1n+Nat.add(_, U32.to_nat(a)), w); upper)
  A.agreement(input, template, Read.sound(input, template, tests, m, a, made, size, w, hw, fit, matches), ready)

def join(+input: List<&2, Word(8n)>, +template: List<&2, Word(8n)>, +tests: List<&2, T.Check>,
  +a: U32, +m: W.Wasm.Bytes, +n: U32, +len: U32, +w: Nat, +hw: {w == Z.H.W(32n) : Nat},
  +made: {Words.plan(template) == Some{tests} : Maybe<List<&2, T.Check>>},
  +sized: {W.Wasm.length32(input) == Some{n} : Maybe<&2, U32>},
  +templated: {W.Wasm.length32(template) == Some{len} : Maybe<&2, U32>},
  +upper: N.Le(1n+Nat.add(U32.to_nat(n), U32.to_nat(a)), w),
  +ready: {L.eligible(template) == True{} : Bool},
  +fuel: Nat, +ts: List<&2, W.Wasm.Type>, +alloc: W.Wasm.Func, +ty: U32, +count: Nat,
  +body: List<&2, W.Wasm.Instr>, +next: W.Wasm.Func, +rest: List<&2, W.Wasm.Func>,
  +stack: List<&2, W.Wasm.Frame>, +mem: W.Wasm.Memory, +out: W.Wasm.Memory,
  +guard: F.ok(Iso.funcs(alloc <> W.Wasm.Func{ty, count, body} <> rest)),
  run: Budget.result(len, tests, W.Wasm.write.bytes(input, a, m), a, n, fuel, ts, alloc <> next <> rest, stack,
    D.frames(body, a, n, List.replicate(U32, count, 0)), mem, out)) ->
  answer(Budget.bound(template), input, fuel, W.Wasm.call.go(fuel, ts, alloc <> next <> rest, stack, mem), out, ts,
    alloc <> W.Wasm.Func{ty, count, body} <> rest, W.Wasm.Func{ty, count, body}, a, n, mem):
  (+j, (le, branch)) = run
  match branch:
    case Inl{miss}:
      (_, same) = miss
      +locals : List<&2, U32> = a <> n <> List.replicate(U32, count, 0)
      +k = Nat.sub(fuel, j)
      +old : W.Wasm.Func = W.Wasm.Func{ty, count, body}
      +call = W.Wasm.call(k, ts, alloc <> old <> rest, 1n, old, [a,n], mem)
      +new = W.Wasm.call.go(k, ts, alloc <> next <> rest, D.frames(body, a, n, List.replicate(U32, count, 0)), mem)
      +e = F.resume(k, ts, alloc, ty, count, body, next, rest, 1n, locals, mem, guard)
      (j, (Budget.lift(template, tests, made, j, le), Inl{(%Equal.sym(W.Wasm.Call, call, new, e) :
        {W.Wasm.call.go(fuel, ts, alloc <> next <> rest, stack, mem) == D.spend(j, _) : W.Wasm.Call}; same)}))
    case Inr{hit}:
      ((eq, matches), (output, done)) = hit
      +ok = equal(input, template, tests, a, m, n, len, w, hw, made, sized, templated, upper, ready, eq, matches)
      (j, (Budget.lift(template, tests, made, j, le), Inr{((%Equal.sym(List<&2, Word(8n)>, Request.dispatch(input), E.bytes(), ok) :
        {W.Wasm.run.output(out) == W.Wasm.Outcome.result{_} : W.Wasm.Outcome}; output), done)}))

def prefix(+template: List<&2, Word(8n)>, +tests: List<&2, T.Check>, +len: U32,
  +body: List<&2, W.Wasm.Instr>, ready: {L.eligible(template) == True{} : Bool},
  made: {Words.plan(template) == Some{tests} : Maybe<List<&2, T.Check>>},
  templated: {W.Wasm.length32(template) == Some{len} : Maybe<&2, U32>},
  large: {U32.is_lt(len, 154) == False{} : Bool}) ->
  {L.prefix(template, body) == T.code(len, tests, D.hit([]), body) : List<&2, W.Wasm.Instr>}:
  %Equal.sym(Bool, L.eligible(template), True{}, ready) :
    {L.select(_, W.Wasm.length32(template), Words.plan(template), body) == T.code(len, tests, D.hit([]), body) : List<&2, W.Wasm.Instr>}
  %Equal.sym(Maybe<&2, U32>, W.Wasm.length32(template), Some{len}, templated) :
    {L.select(True{}, _, Words.plan(template), body) == T.code(len, tests, D.hit([]), body) : List<&2, W.Wasm.Instr>}
  %Equal.sym(Maybe<List<&2, T.Check>>, Words.plan(template), Some{tests}, made) :
    {L.select(True{}, Some{len}, _, body) == T.code(len, tests, D.hit([]), body) : List<&2, W.Wasm.Instr>}
  %Equal.sym(Bool, U32.is_lt(len, 154), False{}, large) :
    {L.sized(_, len, tests, body) == T.code(len, tests, D.hit([]), body) : List<&2, W.Wasm.Instr>}
  %Equal.sym(List<&2, W.Wasm.Instr>, D.hit([]), O.code(), D.exact()) :
    {T.code(len, tests, O.code(), body) == T.code(len, tests, _, body) : List<&2, W.Wasm.Instr>}
  {==}

def run(+input: List<&2, Word(8n)>, +template: List<&2, Word(8n)>, +tests: List<&2, T.Check>,
  +a: U32, +m: W.Wasm.Bytes, +n: U32, +len: U32, +w: Nat, +hw: {w == Z.H.W(32n) : Nat},
  +made: {Words.plan(template) == Some{tests} : Maybe<List<&2, T.Check>>},
  +sized: {W.Wasm.length32(input) == Some{n} : Maybe<&2, U32>},
  +templated: {W.Wasm.length32(template) == Some{len} : Maybe<&2, U32>},
  +upper: N.Le(1n+Nat.add(U32.to_nat(n), U32.to_nat(a)), w),
  +ready: {L.eligible(template) == True{} : Bool},
  +fuel: Nat, +ts: List<&2, W.Wasm.Type>, +alloc: W.Wasm.Func, +ty: U32, +count: Nat,
  +body: List<&2, W.Wasm.Instr>, +rest: List<&2, W.Wasm.Func>,
  +pg: U32, +lim: U32, +gs: List<&2, Bool>, +fit: {W.Wasm.fits(pg, a, n) == True{} : Bool},
  +lo: N.Le(16n, U32.to_nat(a)), +cap: N.Le(Q.PB(pg), w),
  +large: {U32.is_lt(len, 154) == False{} : Bool},
  +guard: F.ok(Iso.funcs(alloc <> W.Wasm.Func{ty, count, body} <> rest))) ->
  answer(Budget.bound(template), input, fuel, W.Wasm.call(fuel, ts, alloc <> W.Wasm.Func{ty, count, L.prefix(template, body)} <> rest,
    1n, W.Wasm.Func{ty, count, L.prefix(template, body)}, [a,n], W.Wasm.Memory{pg, lim, gs, W.Wasm.write.bytes(input, a, m)}),
    Out.result(a, pg, lim, gs, W.Wasm.write.bytes(input, a, m)), ts,
    alloc <> W.Wasm.Func{ty, count, body} <> rest, W.Wasm.Func{ty, count, body}, a, n,
    W.Wasm.Memory{pg, lim, gs, W.Wasm.write.bytes(input, a, m)}):
  +image = W.Wasm.write.bytes(input, a, m)
  +mem : W.Wasm.Memory = W.Wasm.Memory{pg, lim, gs, image}
  +out = Out.result(a, pg, lim, gs, image)
  +old : W.Wasm.Func = W.Wasm.Func{ty, count, body}
  +next : W.Wasm.Func = W.Wasm.Func{ty, count, T.code(len, tests, D.hit([]), body)}
  +locals = List.replicate(U32, count, 0)
  +safe = Safe.safe(template, tests, len, pg, a, n, w, hw, made, templated, fit, upper, lo, cap, large)
  +r = Budget.run(len, tests, [], body, fuel, ts, alloc <> next <> rest, a, n, locals, pg, lim, gs, image, w, hw, safe)
  %Equal.sym(List<&2, W.Wasm.Instr>, L.prefix(template, body), T.code(len, tests, D.hit([]), body),
    prefix(template, tests, len, body, ready, made, templated, large)) :
    answer(Budget.bound(template), input, fuel, W.Wasm.call(fuel, ts, alloc <> W.Wasm.Func{ty, count, _} <> rest,
      1n, W.Wasm.Func{ty, count, _}, [a, n], mem), out, ts, alloc <> old <> rest, old, a, n, mem)
  join(input, template, tests, a, m, n, len, w, hw, made, sized, templated, upper, ready,
    fuel, ts, alloc, ty, count, body, next, rest, D.enter(len, tests, [], body, a, n, locals), mem, out, guard, r)
