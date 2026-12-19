import Base
import ../../Cir/simulation_memory_bytes.bend as Y
import ../../../Wasm/impl.bend as W
import ../../Cir/simulation_steps.bend as S
import ../../Cir/simulation_numbers.bend as Z
import ../../Cir/simulation_relation.bend as Q
import ../../Cir/more_fuel.bend as More
import ../../need_big.bend as J
import ./check.bend as C
import ./proof.bend as P
import ./output.bend as O
import ./output_proof.bend as Out
import ../Nil/emit.bend as E

# Reinstating the cost of the prefix does not change a trap or a
# timeout. A completed call includes those steps in its reported cost.
def spend(count: Nat, c: W.Wasm.Call) -> W.Wasm.Call:
  match count:
    case 0n: c
    case 1n+j: W.Wasm.call.plus(spend(j, c))

def none(+k: Nat) -> {spend(k, W.Wasm.Call.not_done{}) == W.Wasm.Call.not_done{} : W.Wasm.Call}:
  match k:
    case 0n: {==}
    case 1n++j:
      Equal.cong(W.Wasm.Call, W.Wasm.Call, c => W.Wasm.call.plus(c), spend(j, W.Wasm.Call.not_done{}), W.Wasm.Call.not_done{}, none(j))

def done(+k: Nat, +rs: List<&2, U32>, +mem: W.Wasm.Memory, +n: Nat) ->
  {spend(k, W.Wasm.Call.done{rs, mem, n}) == W.Wasm.Call.done{rs, mem, Nat.add(k, n)} : W.Wasm.Call}:
  match k:
    case 0n: {==}
    case 1n++j:
      Equal.cong(W.Wasm.Call, W.Wasm.Call, c => W.Wasm.call.plus(c), spend(j, W.Wasm.Call.done{rs, mem, n}),
        W.Wasm.Call.done{rs, mem, Nat.add(j, n)}, done(j, rs, mem, n))

def trap(+k: Nat, +mem: W.Wasm.Memory) ->
  {spend(k, W.Wasm.Call.trap{mem}) == W.Wasm.Call.trap{mem} : W.Wasm.Call}:
  match k:
    case 0n: {==}
    case 1n++j:
      Equal.cong(W.Wasm.Call, W.Wasm.Call, c => W.Wasm.call.plus(c), spend(j, W.Wasm.Call.trap{mem}),
        W.Wasm.Call.trap{mem}, trap(j, mem))

def eval(fuel: Nat, ts: List<&2, W.Wasm.Type>, fs: List<&2, W.Wasm.Func>, st: S.MStep) -> W.Wasm.Call:
  match st:
    case S.MStep.next{frames, m}: W.Wasm.call.go(fuel, ts, fs, frames, m)
    case S.MStep.done{rs, m}: W.Wasm.Call.done{rs, m, 0n}
    case S.MStep.trap{m}: W.Wasm.Call.trap{m}

def returned(+fuel: Nat, +ts: List<&2, W.Wasm.Type>, +fs: List<&2, W.Wasm.Func>, +rs: List<&2, U32>, +cs: List<&2, W.Wasm.Frame>, +m: W.Wasm.Memory) ->
  {W.Wasm.call.return(rs, cs, m, frames => mem => W.Wasm.call.go(fuel, ts, fs, frames, mem)) ==
    W.Wasm.call.plus(eval(fuel, ts, fs, S.mstep.ret(rs, cs, m))) : W.Wasm.Call}:
  match cs:
    case Nil{}: {==}
    case Con{W.Wasm.Frame{_, _, _, _, _}, _}: {==}

def stepped(+fuel: Nat, +ts: List<&2, W.Wasm.Type>, +fs: List<&2, W.Wasm.Func>, +st: W.Wasm.Step, +cs: List<&2, W.Wasm.Frame>) ->
  {W.Wasm.call.stepped(st, cs, frames => mem => W.Wasm.call.go(fuel, ts, fs, frames, mem)) ==
    W.Wasm.call.plus(eval(fuel, ts, fs, S.mstep.of(st, cs))) : W.Wasm.Call}:
  match st:
    case W.Wasm.Step.next{_, _}: {==}
    case W.Wasm.Step.call{_, _, _}: {==}
    case W.Wasm.Step.done{+rs, +m}: returned(fuel, ts, fs, rs, cs, m)
    case W.Wasm.Step.trap{_}: {==}

def zero(+st: S.MStep, +ts: List<&2, W.Wasm.Type>, +fs: List<&2, W.Wasm.Func>, h: S.is.next(st)) ->
  {eval(0n, ts, fs, st) == W.Wasm.Call.not_done{} : W.Wasm.Call}:
  match st:
    case S.MStep.next{_, _}: {==}
    case S.MStep.done{+rs, +m}: Empty.absurd({W.Wasm.Call.done{rs, m, 0n} == W.Wasm.Call.not_done{} : W.Wasm.Call}, h)
    case S.MStep.trap{+m}: Empty.absurd({W.Wasm.Call.trap{m} == W.Wasm.Call.not_done{} : W.Wasm.Call}, h)

def shift(+count: Nat, +fuel: Nat, +ts: List<&2, W.Wasm.Type>, +fs: List<&2, W.Wasm.Func>, +st: S.MStep, +h: S.is.next(S.msteps(count, ts, fs, st))) ->
  {eval(fuel, ts, fs, st) == spend(count, eval(Nat.sub(fuel, count), ts, fs, S.msteps(count, ts, fs, st))) : W.Wasm.Call}:
  match count:
    case 0n:
      %Equal.sym(Nat, Nat.sub(fuel, 0n), fuel, P.sub_zero(fuel)) :
        {eval(fuel, ts, fs, st) == eval(_, ts, fs, st) : W.Wasm.Call}
      {==}
    case 1n++k:
      match fuel:
        case 0n:
          +end = S.msteps(1n+k, ts, fs, st)
          %Equal.sym(W.Wasm.Call, eval(0n, ts, fs, st), W.Wasm.Call.not_done{},
            zero(st, ts, fs, S.next.mono(1n+k, 0n, ts, fs, st, Unit{}, h))) :
            {_ == spend(1n+k, eval(0n, ts, fs, end)) : W.Wasm.Call}
          %Equal.sym(W.Wasm.Call, eval(0n, ts, fs, end), W.Wasm.Call.not_done{}, zero(end, ts, fs, h)) :
            {W.Wasm.Call.not_done{} == spend(1n+k, _) : W.Wasm.Call}
          Equal.sym(W.Wasm.Call, spend(1n+k, W.Wasm.Call.not_done{}), W.Wasm.Call.not_done{}, none(1n+k))
        case 1n++g:
          match st:
            case S.MStep.next{Nil{}, +m}:
              Empty.absurd({W.Wasm.Call.trap{m} == spend(1n+k, W.Wasm.Call.trap{m}) : W.Wasm.Call}, h)
            case S.MStep.next{Con{+f, +cs}, +m}:
              +a = W.Wasm.step(ts, fs, f, m)
              +to = S.mstep.of(a, cs)
              +out = spend(k, eval(Nat.sub(g, k), ts, fs, S.msteps(k, ts, fs, to)))
              Equal.trans(W.Wasm.Call, W.Wasm.call.go(1n+g, ts, fs, f <> cs, m),
                W.Wasm.call.plus(eval(g, ts, fs, to)), W.Wasm.call.plus(out),
                stepped(g, ts, fs, a, cs), Equal.cong(W.Wasm.Call, W.Wasm.Call, c => W.Wasm.call.plus(c),
                  eval(g, ts, fs, to), out, shift(k, g, ts, fs, to, h)))
            case S.MStep.done{+rs, +m}:
              Empty.absurd({W.Wasm.Call.done{rs, m, 0n} == spend(1n+k, W.Wasm.Call.done{rs, m, 0n}) : W.Wasm.Call}, h)
            case S.MStep.trap{+m}:
              Empty.absurd({W.Wasm.Call.trap{m} == spend(1n+k, W.Wasm.Call.trap{m}) : W.Wasm.Call}, h)

def resume(+count: Nat, +fuel: Nat, +ts: List<&2, W.Wasm.Type>, +fs: List<&2, W.Wasm.Func>, +stack: List<&2, W.Wasm.Frame>, +mem: W.Wasm.Memory,
  +tail: List<&2, W.Wasm.Frame>, +out: W.Wasm.Memory,
  +h: {S.msteps(count, ts, fs, S.MStep.next{stack, mem}) == S.MStep.next{tail, out} : S.MStep}) ->
  {W.Wasm.call.go(fuel, ts, fs, stack, mem) ==
    spend(count, W.Wasm.call.go(Nat.sub(fuel, count), ts, fs, tail, out)) : W.Wasm.Call}:
  +st : S.MStep = S.MStep.next{stack, mem}
  %h : {W.Wasm.call.go(fuel, ts, fs, stack, mem) == spend(count, eval(Nat.sub(fuel, count), ts, fs, _)) : W.Wasm.Call}
  shift(count, fuel, ts, fs, st,
    (%Equal.sym(S.MStep, S.msteps(count, ts, fs, st), S.MStep.next{tail, out}, h) : S.is.next(_); Unit{}))


def enough(+k: Nat, +fuel: Nat) -> S.OR(J.Le(1n+fuel, k), J.Le(k, fuel)):
  match k fuel:
    case 0n _: Inr{J.le_zero(fuel)}
    case 1n++j 0n: Inl{J.le_zero(j)}
    case 1n++j 1n++f: enough(j, f)

def completed(+k: Nat, +call: W.Wasm.Call, +out: W.Wasm.Memory) -> Data:
  S.EX(j => S.P2({call == W.Wasm.Call.done{[0], out, j} : W.Wasm.Call}, J.Le(j, k)))

def returns(+fuel: Nat, +k: Nat, +call: W.Wasm.Call, +out: W.Wasm.Memory) -> Data:
  S.OR(S.P2(J.Le(1n+fuel, k), {call == W.Wasm.Call.not_done{} : W.Wasm.Call}), completed(k, call, out))

def smaller(+fuel: Nat, +k: Nat, +call: W.Wasm.Call, +out: W.Wasm.Memory, +big: W.Wasm.Call,
  short: J.Le(1n+fuel, k), h: More.CM(call, big), end: completed(k, big, out)) ->
  returns(fuel, k, call, out):
  match call:
    case W.Wasm.Call.not_done{}: Inl{(short, {==})}
    case W.Wasm.Call.trap{+m}:
      (+j, (eq, le)) = end
      Inr{(j, (Equal.trans(W.Wasm.Call, W.Wasm.Call.trap{m}, big, W.Wasm.Call.done{[0], out, j}, h, eq), le))}
    case W.Wasm.Call.done{+rs, +m, +t}:
      (+j, (eq, le)) = end
      Inr{(j, (Equal.trans(W.Wasm.Call, W.Wasm.Call.done{rs, m, t}, big, W.Wasm.Call.done{[0], out, j}, h, eq), le))}

def classify(+fuel: Nat, +k: Nat, +ts: List<&2, W.Wasm.Type>, +fs: List<&2, W.Wasm.Func>, +frames: List<&2, W.Wasm.Frame>, +mem: W.Wasm.Memory, +out: W.Wasm.Memory,
  h: {S.msteps(k, ts, fs, S.MStep.next{frames, mem}) == S.MStep.done{[0], out} : S.MStep},
  cmp: S.OR(J.Le(1n+fuel, k), J.Le(k, fuel))) ->
  returns(fuel, k, W.Wasm.call.go(fuel, ts, fs, frames, mem), out):
  match cmp:
    case Inl{short}:
      smaller(fuel, k, W.Wasm.call.go(fuel, ts, fs, frames, mem), out, W.Wasm.call.go(Nat.add(fuel, k), ts, fs, frames, mem),
        short, More.go.more(fuel, k, ts, fs, frames, mem),
        S.run.call(k, Nat.add(fuel, k), ts, fs, frames, mem, [0], out, h, J.le_add_l(fuel, k)))
    case Inr{ok}: Inr{S.run.call(k, fuel, ts, fs, frames, mem, [0], out, h, ok)}

def finish(+fuel: Nat, +k: Nat, +call: W.Wasm.Call, +out: W.Wasm.Memory, ok: J.Le(k, fuel),
  r: returns(fuel, k, call, out)) -> completed(k, call, out):
  match r:
    case Inl{p}:
      (lt, _) = p
      Empty.absurd(completed(k, call, out), J.not_succ_le(fuel, J.le_trans(1n+fuel, k, fuel, lt, ok)))
    case Inr{end}: end

def frames(xs: List<&2, W.Wasm.Instr>, a: U32, n: U32, locals: List<&2, U32>) -> List<&2, W.Wasm.Frame>:
  [W.Wasm.Frame{xs, [], 1n, [], a <> n <> locals}]

def hit(suffix: List<&2, W.Wasm.Instr>) -> List<&2, W.Wasm.Instr>:
  List.append(&2, W.Wasm.Instr, O.code(), suffix)

def enter(len: U32, tests: List<&2, C.Check>, suffix: List<&2, W.Wasm.Instr>, rest: List<&2, W.Wasm.Instr>, a: U32, n: U32, locals: List<&2, U32>) -> List<&2, W.Wasm.Frame>:
  frames(C.code(len, tests, hit(suffix), rest), a, n, locals)

def room(+a: U32, +pg: U32, +w: Nat) -> Data:
  S.P2(J.Le(16n, U32.to_nat(a)), S.P2(J.Le(155n+U32.to_nat(a), w),
    S.P2(J.Le(Nat.add(U32.to_nat(a), 154n), Q.PB(pg)), J.Le(Q.PB(pg), w))))

def safe(+len: U32, tests: List<&2, C.Check>, +pg: U32, +a: U32, +n: U32, w: Nat) -> Data:
  S.OR({U32.is_ne(n, len) == True{} : Bool}, S.P2(P.bounds(tests, pg, a), room(a, pg, w)))

def readable(+len: U32, +tests: List<&2, C.Check>, +pg: U32, +a: U32, +n: U32, +w: Nat, h: safe(len, tests, pg, a, n, w)) ->
  P.safe(len, tests, pg, a, n):
  match h:
    case Inl{wrong}: Inl{wrong}
    case Inr{p}:
      (fit, _) = p
      Inr{fit}

def writable(+len: U32, +tests: List<&2, C.Check>, +pg: U32, +a: U32, +n: U32, +w: Nat, h: safe(len, tests, pg, a, n, w),
  eq: {n == len : U32}) -> room(a, pg, w):
  match h:
    case Inl{wrong}:
      +same = Equal.trans(Bool, U32.is_eq(n, len), U32.is_eq(n, n), True{},
        Equal.cong(U32, Bool, y => U32.is_eq(n, y), len, n, Equal.sym(U32, n, len, eq)), Y.U32.is_eq.refl(n))
      Empty.absurd(room(a, pg, w), J.false_ne_true((%same : {Bool.not(_) == True{} : Bool}; wrong)))
    case Inr{p}:
      (_, fit) = p
      fit



def success(+fuel: Nat, +j: Nat, +call: W.Wasm.Call, +out: W.Wasm.Memory) -> Data:
  S.P2({W.Wasm.run.output(out) == W.Wasm.Outcome.result{E.bytes()} : W.Wasm.Outcome},
    returns(fuel, Nat.add(j, 128n), call, out))

def result(+len: U32, +tests: List<&2, C.Check>, +m: W.Wasm.Bytes, +a: U32, +n: U32, +fuel: Nat,
  +ts: List<&2, W.Wasm.Type>, +fs: List<&2, W.Wasm.Func>, +stack: List<&2, W.Wasm.Frame>, +tail: List<&2, W.Wasm.Frame>, +mem: W.Wasm.Memory, +out: W.Wasm.Memory) -> Data:
  S.EX(j => S.OR(
    S.P2(S.OR({U32.is_ne(n, len) == True{} : Bool}, S.P2({n == len : U32}, P.mismatch(tests, m, a))),
      {W.Wasm.call.go(fuel, ts, fs, stack, mem) ==
        spend(j, W.Wasm.call.go(Nat.sub(fuel, j), ts, fs, tail, mem)) : W.Wasm.Call}),
    S.P2(S.P2({n == len : U32}, P.matches(tests, m, a)), success(fuel, j, W.Wasm.call.go(fuel, ts, fs, stack, mem), out))))

def join(+fuel: Nat, +j: Nat, +ts: List<&2, W.Wasm.Type>, +fs: List<&2, W.Wasm.Func>, +stack: List<&2, W.Wasm.Frame>, +mem: W.Wasm.Memory, +pass: S.MStep, +out: W.Wasm.Memory,
  h: {S.msteps(j, ts, fs, S.MStep.next{stack, mem}) == pass : S.MStep},
  g: S.P2({S.msteps(128n, ts, fs, pass) == S.MStep.done{[0], out} : S.MStep},
    {W.Wasm.run.output(out) == W.Wasm.Outcome.result{E.bytes()} : W.Wasm.Outcome})) ->
  success(fuel, j, W.Wasm.call.go(fuel, ts, fs, stack, mem), out):
  (steps, output) = g
  (output, classify(fuel, Nat.add(j, 128n), ts, fs, stack, mem, out,
    S.steps.then(j, 128n, ts, fs, S.MStep.next{stack, mem}, pass, S.MStep.done{[0], out}, h, steps),
    enough(Nat.add(j, 128n), fuel)))

def emit(+fuel: Nat, +j: Nat, +ts: List<&2, W.Wasm.Type>, +fs: List<&2, W.Wasm.Func>, +stack: List<&2, W.Wasm.Frame>, +suffix: List<&2, W.Wasm.Instr>, +rest: List<&2, W.Wasm.Instr>,
  +a: U32, +n: U32, +locals: List<&2, U32>, +pg: U32, +lim: U32, +gs: List<&2, Bool>, +m: W.Wasm.Bytes,
  +w: Nat, +hw: {w == Z.H.W(32n) : Nat}, fit: room(a, pg, w),
  h: {S.msteps(j, ts, fs, S.MStep.next{stack, W.Wasm.Memory{pg, lim, gs, m}}) ==
    P.inside(hit(suffix), rest, [], 1n, [], a, n, locals, [], pg, lim, gs, m) : S.MStep}) ->
  success(fuel, j, W.Wasm.call.go(fuel, ts, fs, stack, W.Wasm.Memory{pg, lim, gs, m}), Out.result(a, pg, lim, gs, m)):
  (lo, (hi, (ok, cap))) = fit
  join(fuel, j, ts, fs, stack, W.Wasm.Memory{pg, lim, gs, m}, P.inside(hit(suffix), rest, [], 1n, [], a, n, locals, [], pg, lim, gs, m),
    Out.result(a, pg, lim, gs, m), h, Out.hit(ts, fs, suffix, rest, a, n <> locals, pg, lim, gs, m, w, hw, lo, hi, ok, cap))



def dispatch(+len: U32, +tests: List<&2, C.Check>, +suffix: List<&2, W.Wasm.Instr>, +rest: List<&2, W.Wasm.Instr>, +fuel: Nat, +ts: List<&2, W.Wasm.Type>, +fs: List<&2, W.Wasm.Func>,
  +a: U32, +n: U32, +locals: List<&2, U32>, +pg: U32, +lim: U32, +gs: List<&2, Bool>, +m: W.Wasm.Bytes,
  +w: Nat, +hw: {w == Z.H.W(32n) : Nat}, +h: safe(len, tests, pg, a, n, w),
  +stack: List<&2, W.Wasm.Frame>,
  tested: P.result(len, tests, m, a, n, ts, fs, S.MStep.next{stack, W.Wasm.Memory{pg, lim, gs, m}},
    P.inside(hit(suffix), rest, [], 1n, [], a, n, locals, [], pg, lim, gs, m),
    S.MStep.next{frames(rest, a, n, locals), W.Wasm.Memory{pg, lim, gs, m}})) ->
  result(len, tests, m, a, n, fuel, ts, fs, stack, frames(rest, a, n, locals), W.Wasm.Memory{pg, lim, gs, m}, Out.result(a, pg, lim, gs, m)):
  (+j, branch) = tested
  match branch:
    case Inl{p}:
      (miss, steps) = p
      (j, Inl{(miss, resume(j, fuel, ts, fs, stack, W.Wasm.Memory{pg, lim, gs, m}, frames(rest, a, n, locals), W.Wasm.Memory{pg, lim, gs, m}, steps))})
    case Inr{p}:
      ((+eq, words), steps) = p
      (j, Inr{((eq, words), emit(fuel, j, ts, fs, stack, suffix, rest, a, n, locals, pg, lim, gs, m,
        w, hw, writable(len, tests, pg, a, n, w, h, eq), steps))})

def run(+len: U32, +tests: List<&2, C.Check>, +suffix: List<&2, W.Wasm.Instr>, +rest: List<&2, W.Wasm.Instr>, +fuel: Nat, +ts: List<&2, W.Wasm.Type>, +fs: List<&2, W.Wasm.Func>,
  +a: U32, +n: U32, +locals: List<&2, U32>, +pg: U32, +lim: U32, +gs: List<&2, Bool>, +m: W.Wasm.Bytes,
  +w: Nat, +hw: {w == Z.H.W(32n) : Nat}, +h: safe(len, tests, pg, a, n, w)) ->
  result(len, tests, m, a, n, fuel, ts, fs, enter(len, tests, suffix, rest, a, n, locals),
    frames(rest, a, n, locals), W.Wasm.Memory{pg, lim, gs, m}, Out.result(a, pg, lim, gs, m)):
  dispatch(len, tests, suffix, rest, fuel, ts, fs, a, n, locals, pg, lim, gs, m, w, hw, h,
    enter(len, tests, suffix, rest, a, n, locals), P.run(len, tests, hit(suffix), rest, ts, fs, [], 1n, [], a, n, locals,
      [], pg, lim, gs, m, readable(len, tests, pg, a, n, w, h)))

def exact() -> {hit([]) == O.code() : List<&2, W.Wasm.Instr>}:
  {==}

