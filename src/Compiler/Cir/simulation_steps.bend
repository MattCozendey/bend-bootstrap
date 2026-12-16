# compiler: steps of the model's calls
# ====================================
#
# Multi-frame execution of a WASM module (types ts, funcs fs): MStep holds
# active frames (top first), a finished result, or a trap; msteps(n, ts, fs,
# st) advances n steps in lockstep with Wasm.call.go. Composing runs uses
# steps.then; run.call, call.nd and call.dich lift msteps facts directly to
# Wasm.call.go.

import Base
import ../../Wasm/impl.bend as Wa
import ../need_big.bend as N

# Kit
# ---

# a pair of two Data types, itself Data
def P2(-A: Data, -B: Data) -> Data:
  Sigma<&2, &2, A, _ => B>

# a Nat with a property, as Data
def EX(-B: Nat -> Data) -> Data:
  Sigma<&2, &2, Nat, j => B(j)>

# a choice of two Data types, itself Data
def OR(-A: Data, -B: Data) -> Data:
  Either<&2, &2, A, B>

# the answers left after k grows within the limit
def Drop(+k: Nat, +gs: List<&2, Bool>) -> List<&2, Bool>:
  match k:
    case 0n:
      gs
    case 1n+p:
      Drop(p, List.drop(&2, Bool, gs, 1n))

# no answers are left from no answers
def drop.nil(+k: Nat) -> {Drop(k, []) == [] : List<&2, Bool>}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      drop.nil(p)

# dropping no answers gives the answers back
def drop.zero(+gs: List<&2, Bool>) -> {List.drop(&2, Bool, gs, 0n) == gs : List<&2, Bool>}:
  match gs:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

# dropping a + b answers is dropping a, then b
def drop.add(+a: Nat, +gs: List<&2, Bool>, +b: Nat) ->
  {Drop(Nat.add(a, b), gs) == Drop(b, Drop(a, gs)) : List<&2, Bool>}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      drop.add(p, List.drop(&2, Bool, gs, 1n), b)

# answer a + b is answer b after dropping a answers
def get.add(+a: Nat, +gs: List<&2, Bool>, +b: Nat) ->
  {List.get(&2, Bool, gs, Nat.add(a, b)) == List.get(&2, Bool, Drop(a, gs), b) : Maybe<&2, Bool>}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      match gs:
        case Nil{}:
          (%Equal.sym(List<&2, Bool>, Drop(p, []), [], drop.nil(p)) : {List.get(&2, Bool, [], Nat.add(1n+p, b)) == List.get(&2, Bool, _, b) : Maybe<&2, Bool>}; {==})
        case Con{_, r}:
          (%Equal.sym(List<&2, Bool>, List.drop(&2, Bool, r, 0n), r, drop.zero(r)) :
            {List.get(&2, Bool, r, Nat.add(p, b)) == List.get(&2, Bool, Drop(p, _), b) : Maybe<&2, Bool>}; get.add(p, r, b))

def is.someb(x: Maybe<&2, Bool>) -> Data:
  match x:
    case None{}:
      Empty
    case Some{_}:
      Unit

def none.someb(-y: Bool, e: {None{} == Some{y} : Maybe<&2, Bool>}) -> Empty:
  %Equal.sym(Maybe<&2, Bool>, None{}, Some{y}, e) : is.someb(_)
  Unit{}

# a refused grow is a false first answer
def grants.false(+gs: List<&2, Bool>, h: {Wa.Wasm.grants(gs) == False{} : Bool}) ->
  {List.get(&2, Bool, gs, 0n) == Some{False{}} : Maybe<&2, Bool>}:
  match gs:
    case Nil{}:
      Empty.absurd({List.get(&2, Bool, [], 0n) == Some{False{}} : Maybe<&2, Bool>}, N.true_ne_false(h))
    case Con{g, +rest}:
      match g:
        case False{}:
          {==}
        case True{}:
          Empty.absurd({List.get(&2, Bool, Con{True{}, rest}, 0n) == Some{False{}} : Maybe<&2, Bool>}, N.true_ne_false(h))

# Multi-frame step state
# ----------------------

type MStep is Data:
  MStep.next{fs: List<&2, Wa.Wasm.Frame>, m: Wa.Wasm.Memory}
  MStep.done{rs: List<&2, U32>, m: Wa.Wasm.Memory}
  MStep.trap{m: Wa.Wasm.Memory}

def mstep.ret(rs: List<&2, U32>, callers: List<&2, Wa.Wasm.Frame>, m: Wa.Wasm.Memory) -> MStep:
  match callers:
    case Nil{}:
      MStep.done{rs, m}
    case Con{Wa.Wasm.Frame{code, ls, res, stk, loc}, rest}:
      MStep.next{Con{Wa.Wasm.Frame{code, ls, res, List.append(&2, U32, List.reverse(&2, U32, rs), stk), loc}, rest}, m}

def mstep.of(s: Wa.Wasm.Step, callers: List<&2, Wa.Wasm.Frame>) -> MStep:
  match s:
    case Wa.Wasm.Step.next{f, m}:
      MStep.next{Con{f, callers}, m}
    case Wa.Wasm.Step.call{callee, caller, m}:
      MStep.next{Con{callee, Con{caller, callers}}, m}
    case Wa.Wasm.Step.done{rs, m}:
      mstep.ret(rs, callers, m)
    case Wa.Wasm.Step.trap{m}:
      MStep.trap{m}

def mstep(ts: List<&2, Wa.Wasm.Type>, fns: List<&2, Wa.Wasm.Func>, st: MStep) -> MStep:
  match st:
    case MStep.next{Nil{}, m}:
      MStep.trap{m}
    case MStep.next{Con{f, callers}, m}:
      mstep.of(Wa.Wasm.step(ts, fns, f, m), callers)
    case MStep.done{rs, m}:
      MStep.done{rs, m}
    case MStep.trap{m}:
      MStep.trap{m}

def msteps(n: Nat, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, st: MStep) -> MStep:
  match n:
    case 0n:
      st
    case 1n+p:
      match st:
        case MStep.next{Nil{}, m}:
          MStep.trap{m}
        case MStep.next{Con{f, callers}, m}:
          msteps(p, ts, fns, mstep.of(Wa.Wasm.step(ts, fns, f, m), callers))
        case MStep.done{rs, m}:
          MStep.done{rs, m}
        case MStep.trap{m}:
          MStep.trap{m}

# a step that is done
def is.done(st: MStep) -> Data:
  match st:
    case MStep.done{_, _}:
      Unit
    case MStep.next{_, _}:
      Empty
    case MStep.trap{_}:
      Empty

def done.rs(st: MStep) -> List<&2, U32>:
  match st:
    case MStep.done{rs, _}:
      rs
    case _:
      []

def done.mem(st: MStep) -> Wa.Wasm.Memory:
  match st:
    case MStep.done{_, m}:
      m
    case _:
      Wa.Wasm.Memory{0, 0, [], Wa.Wasm.Bytes.zero{}}

# a running call stack is not done
def next.not_done(-fs: List<&2, Wa.Wasm.Frame>, -m: Wa.Wasm.Memory, -rs: List<&2, U32>, -m2: Wa.Wasm.Memory,
  e: {MStep.next{fs, m} == MStep.done{rs, m2} : MStep}) -> Empty:
  %Equal.sym(MStep, MStep.next{fs, m}, MStep.done{rs, m2}, e) : is.done(_)
  Unit{}

# a trap is not done
def trap.not_done(-m: Wa.Wasm.Memory, -rs: List<&2, U32>, -m2: Wa.Wasm.Memory,
  e: {MStep.trap{m} == MStep.done{rs, m2} : MStep}) -> Empty:
  %Equal.sym(MStep, MStep.trap{m}, MStep.done{rs, m2}, e) : is.done(_)
  Unit{}

# Steps
# -----

# a function that ended stays ended
def steps.done(n: Nat, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, -rs: List<&2, U32>, -m: Wa.Wasm.Memory) ->
  {msteps(n, ts, fns, MStep.done{rs, m}) == MStep.done{rs, m} : MStep}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      {==}

def steps.trap(n: Nat, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, -m: Wa.Wasm.Memory) ->
  {msteps(n, ts, fns, MStep.trap{m}) == MStep.trap{m} : MStep}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      {==}

# a + b steps are a steps, then b steps
def steps.add(a: Nat, +b: Nat, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +st: MStep) ->
  {msteps(Nat.add(a, b), ts, fns, st) == msteps(b, ts, fns, msteps(a, ts, fns, st)) : MStep}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      match st:
        case MStep.next{Nil{}, +m}:
          Equal.sym(MStep, msteps(b, ts, fns, MStep.trap{m}), MStep.trap{m}, steps.trap(b, ts, fns, m))
        case MStep.next{Con{+f, +callers}, +m}:
          steps.add(p, b, ts, fns, mstep.of(Wa.Wasm.step(ts, fns, f, m), callers))
        case MStep.done{+rs, +m}:
          Equal.sym(MStep, msteps(b, ts, fns, MStep.done{rs, m}), MStep.done{rs, m}, steps.done(b, ts, fns, rs, m))
        case MStep.trap{+m}:
          Equal.sym(MStep, msteps(b, ts, fns, MStep.trap{m}), MStep.trap{m}, steps.trap(b, ts, fns, m))

# a steps from st reach st1, and b more reach st2
def steps.then(+a: Nat, +b: Nat, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +st: MStep, -st1: MStep, -st2: MStep,
  e1: {msteps(a, ts, fns, st) == st1 : MStep}, e2: {msteps(b, ts, fns, st1) == st2 : MStep}) ->
  {msteps(Nat.add(a, b), ts, fns, st) == st2 : MStep}:
  Equal.trans(MStep, msteps(Nat.add(a, b), ts, fns, st), msteps(b, ts, fns, msteps(a, ts, fns, st)), st2, steps.add(a, b, ts, fns, st),
    Equal.trans(MStep, msteps(b, ts, fns, msteps(a, ts, fns, st)), msteps(b, ts, fns, st1), st2,
      Equal.cong(MStep, MStep, x => msteps(b, ts, fns, x), msteps(a, ts, fns, st), st1, e1), e2))

# a run that reached a done step stays there
def steps.then_done(+a: Nat, +b: Nat, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +st: MStep, -rs: List<&2, U32>, -m: Wa.Wasm.Memory,
  e1: {msteps(a, ts, fns, st) == MStep.done{rs, m} : MStep}) ->
  {msteps(Nat.add(a, b), ts, fns, st) == MStep.done{rs, m} : MStep}:
  steps.then(a, b, ts, fns, st, MStep.done{rs, m}, MStep.done{rs, m}, e1, steps.done(b, ts, fns, rs, m))

# a step that goes on
def is.next(st: MStep) -> Data:
  match st:
    case MStep.next{_, _}:
      Unit
    case MStep.done{_, _}:
      Empty
    case MStep.trap{_}:
      Empty

# a run that goes on for N0 steps goes on for M <= N0 steps
def next.mono(+N0: Nat, +M: Nat, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +st: MStep,
  h: N.Le(M, N0), p: is.next(msteps(N0, ts, fns, st))) -> is.next(msteps(M, ts, fns, st)):
  match N0:
    case 0n:
      match M:
        case 0n:
          p
        case 1n+M1:
          Empty.absurd(is.next(msteps(1n+M1, ts, fns, st)), h)
    case 1n+N1:
      match M:
        case 0n:
          match st:
            case MStep.next{_, _}:
              Unit{}
            case MStep.done{+rs, +m}:
              Empty.absurd(is.next(MStep.done{rs, m}), p)
            case MStep.trap{+m}:
              Empty.absurd(is.next(MStep.trap{m}), p)
        case 1n+M1:
          match st:
            case MStep.next{Nil{}, +m}:
              Empty.absurd(is.next(MStep.trap{m}), p)
            case MStep.next{Con{+f, +callers}, +m}:
              next.mono(N1, M1, ts, fns, mstep.of(Wa.Wasm.step(ts, fns, f, m), callers), h, p)
            case MStep.done{+rs, +m}:
              Empty.absurd(is.next(msteps(1n+M1, ts, fns, MStep.done{rs, m})), p)
            case MStep.trap{+m}:
              Empty.absurd(is.next(msteps(1n+M1, ts, fns, MStep.trap{m})), p)

# a steps reach st1, and b more go on: a + b steps go on
def next.then(+a: Nat, +b: Nat, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +st: MStep, -st1: MStep,
  e: {msteps(a, ts, fns, st) == st1 : MStep}, p: is.next(msteps(b, ts, fns, st1))) -> is.next(msteps(Nat.add(a, b), ts, fns, st)):
  %Equal.sym(MStep, msteps(Nat.add(a, b), ts, fns, st), msteps(b, ts, fns, msteps(a, ts, fns, st)), steps.add(a, b, ts, fns, st)) : is.next(_)
  (%Equal.sym(MStep, msteps(a, ts, fns, st), st1, e) : is.next(msteps(b, ts, fns, _)); p)

# a run that goes on for fui steps after N0 steps goes on for fu <= N0 + fui steps
def next.wrap(+fu: Nat, +fui: Nat, +N0: Nat, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +st: MStep, -st1: MStep,
  hf: N.Le(fu, Nat.add(N0, fui)), e: {msteps(N0, ts, fns, st) == st1 : MStep}, p: is.next(msteps(fui, ts, fns, st1))) ->
  is.next(msteps(fu, ts, fns, st)):
  next.mono(Nat.add(N0, fui), fu, ts, fns, st, hf, next.then(N0, fui, ts, fns, st, st1, e, p))

# Calls
# -----

# what Wasm.call.go gives with fuel F when msteps from st ends after n steps with rs and m2
def GD(F: Nat, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, st: MStep, -rs: List<&2, U32>, -m2: Wa.Wasm.Memory, n: Nat) -> Data:
  match st:
    case MStep.next{fs, m}:
      EX(j => P2({Wa.Wasm.call.go(F, ts, fns, fs, m) == Wa.Wasm.Call.done{rs, m2, j} : Wa.Wasm.Call}, N.Le(j, n)))
    case MStep.done{rs1, m1}:
      P2({rs1 == rs : List<&2, U32>}, {m1 == m2 : Wa.Wasm.Memory})
    case MStep.trap{_}:
      Empty

def gd.ret(F1: Nat, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +rs0: List<&2, U32>, callers: List<&2, Wa.Wasm.Frame>,
  +m0: Wa.Wasm.Memory, -rs: List<&2, U32>, -m2: Wa.Wasm.Memory, +n: Nat, q: GD(F1, ts, fns, mstep.ret(rs0, callers, m0), rs, m2, n)) ->
  EX(j => P2({Wa.Wasm.call.return(rs0, callers, m0, fs2 => mm => Wa.Wasm.call.go(F1, ts, fns, fs2, mm)) == Wa.Wasm.Call.done{rs, m2, j} : Wa.Wasm.Call},
    N.Le(j, 1n+n))):
  match callers:
    case Nil{}:
      (e1, e2) = q
      +eq = {(%Equal.sym(List<&2, U32>, rs0, rs, e1) : {Wa.Wasm.Call.done{_, m0, 1n} == Wa.Wasm.Call.done{rs, m2, 1n} : Wa.Wasm.Call};
        %Equal.sym(Wa.Wasm.Memory, m0, m2, e2) : {Wa.Wasm.Call.done{rs, _, 1n} == Wa.Wasm.Call.done{rs, m2, 1n} : Wa.Wasm.Call};
        {==}) : {Wa.Wasm.Call.done{rs0, m0, 1n} == Wa.Wasm.Call.done{rs, m2, 1n} : Wa.Wasm.Call}}
      (1n, (eq, N.le_zero(n)))
    case Con{Wa.Wasm.Frame{code, ls, res, stk, loc}, rest}:
      (+j, r) = q
      (eq, le) = r
      (1n+j, (Equal.cong(Wa.Wasm.Call, Wa.Wasm.Call, c => Wa.Wasm.call.plus(c),
        Wa.Wasm.call.go(F1, ts, fns, Con{Wa.Wasm.Frame{code, ls, res, List.append(&2, U32, List.reverse(&2, U32, rs0), stk), loc}, rest}, m0),
        Wa.Wasm.Call.done{rs, m2, j}, eq), le))

def gd.stepped(F1: Nat, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, s: Wa.Wasm.Step, callers: List<&2, Wa.Wasm.Frame>,
  -rs: List<&2, U32>, -m2: Wa.Wasm.Memory, +n: Nat, q: GD(F1, ts, fns, mstep.of(s, callers), rs, m2, n)) ->
  EX(j => P2({Wa.Wasm.call.stepped(s, callers, fs2 => mm => Wa.Wasm.call.go(F1, ts, fns, fs2, mm)) == Wa.Wasm.Call.done{rs, m2, j} : Wa.Wasm.Call},
    N.Le(j, 1n+n))):
  match s:
    case Wa.Wasm.Step.next{g, mm}:
      (+j, r) = q
      (eq, le) = r
      (1n+j, (Equal.cong(Wa.Wasm.Call, Wa.Wasm.Call, c => Wa.Wasm.call.plus(c), Wa.Wasm.call.go(F1, ts, fns, Con{g, callers}, mm),
        Wa.Wasm.Call.done{rs, m2, j}, eq), le))
    case Wa.Wasm.Step.call{callee, caller, mm}:
      (+j, r) = q
      (eq, le) = r
      (1n+j, (Equal.cong(Wa.Wasm.Call, Wa.Wasm.Call, c => Wa.Wasm.call.plus(c), Wa.Wasm.call.go(F1, ts, fns, Con{callee, Con{caller, callers}}, mm),
        Wa.Wasm.Call.done{rs, m2, j}, eq), le))
    case Wa.Wasm.Step.done{rs0, m0}:
      gd.ret(F1, ts, fns, rs0, callers, m0, rs, m2, n, q)
    case Wa.Wasm.Step.trap{m}:
      Empty.absurd(EX(j => P2({Wa.Wasm.Call.trap{m} == Wa.Wasm.Call.done{rs, m2, j} : Wa.Wasm.Call}, N.Le(j, 1n+n))), q)

def gd.done(-rs1: List<&2, U32>, -m1: Wa.Wasm.Memory, -rs: List<&2, U32>, -m2: Wa.Wasm.Memory,
  +e: {MStep.done{rs1, m1} == MStep.done{rs, m2} : MStep}) ->
  P2({rs1 == rs : List<&2, U32>}, {m1 == m2 : Wa.Wasm.Memory}):
  (Equal.cong(MStep, List<&2, U32>, s => done.rs(s), MStep.done{rs1, m1}, MStep.done{rs, m2}, e),
   Equal.cong(MStep, Wa.Wasm.Memory, s => done.mem(s), MStep.done{rs1, m1}, MStep.done{rs, m2}, e))

# a run that ends after n steps gives its end with any fuel F >= n
def gd.ext(+n: Nat, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +st: MStep, +F: Nat, -rs: List<&2, U32>, -m2: Wa.Wasm.Memory,
  e: {msteps(n, ts, fns, st) == MStep.done{rs, m2} : MStep}, h: N.Le(n, F)) -> GD(F, ts, fns, st, rs, m2, n):
  match n:
    case 0n:
      match st:
        case MStep.next{fs, m}:
          Empty.absurd(GD(F, ts, fns, MStep.next{fs, m}, rs, m2, 0n), next.not_done(fs, m, rs, m2, e))
        case MStep.done{rs1, m1}:
          gd.done(rs1, m1, rs, m2, e)
        case MStep.trap{m}:
          Empty.absurd(GD(F, ts, fns, MStep.trap{m}, rs, m2, 0n), trap.not_done(m, rs, m2, e))
    case 1n+p:
      match st:
        case MStep.next{Nil{}, m}:
          Empty.absurd(GD(F, ts, fns, MStep.next{Nil{}, m}, rs, m2, 1n+p), trap.not_done(m, rs, m2, e))
        case MStep.next{Con{+f, +callers}, +m}:
          match F:
            case 0n:
              Empty.absurd(GD(0n, ts, fns, MStep.next{Con{f, callers}, m}, rs, m2, 1n+p), h)
            case 1n+F1:
              gd.stepped(F1, ts, fns, Wa.Wasm.step(ts, fns, f, m), callers, rs, m2, p,
                gd.ext(p, ts, fns, mstep.of(Wa.Wasm.step(ts, fns, f, m), callers), F1, rs, m2, e, h))
        case MStep.done{rs1, m1}:
          gd.done(rs1, m1, rs, m2, e)
        case MStep.trap{m}:
          Empty.absurd(GD(F, ts, fns, MStep.trap{m}, rs, m2, 1n+p), trap.not_done(m, rs, m2, e))

# a call of a running call stack that ends after n steps, with any fuel F >= n
def run.call(+n: Nat, +F: Nat, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +fs: List<&2, Wa.Wasm.Frame>, +m: Wa.Wasm.Memory,
  -rs: List<&2, U32>, -m2: Wa.Wasm.Memory,
  e: {msteps(n, ts, fns, MStep.next{fs, m}) == MStep.done{rs, m2} : MStep}, h: N.Le(n, F)) ->
  EX(j => P2({Wa.Wasm.call.go(F, ts, fns, fs, m) == Wa.Wasm.Call.done{rs, m2, j} : Wa.Wasm.Call}, N.Le(j, n))):
  gd.ext(n, ts, fns, MStep.next{fs, m}, F, rs, m2, e, h)

# a call of a call stack that goes on for N0 steps, in a fuel F <= N0, is not done
def call.nd.ret(+F: Nat, +N0: Nat, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +rs: List<&2, U32>, callers: List<&2, Wa.Wasm.Frame>,
  +m: Wa.Wasm.Memory, h: N.Le(F, N0), p: is.next(msteps(N0, ts, fns, mstep.ret(rs, callers, m))),
  ih: @fs2: List<&2, Wa.Wasm.Frame> -> @m2: Wa.Wasm.Memory -> N.Le(F, N0) -> is.next(msteps(N0, ts, fns, MStep.next{fs2, m2})) ->
    {Wa.Wasm.call.go(F, ts, fns, fs2, m2) == Wa.Wasm.Call.not_done{} : Wa.Wasm.Call}) ->
  {Wa.Wasm.call.return(rs, callers, m, fs2 => m2 => Wa.Wasm.call.go(F, ts, fns, fs2, m2)) == Wa.Wasm.Call.not_done{} : Wa.Wasm.Call}:
  match callers:
    case Nil{}:
      Empty.absurd({Wa.Wasm.Call.done{rs, m, 1n} == Wa.Wasm.Call.not_done{} : Wa.Wasm.Call},
        (%steps.done(N0, ts, fns, rs, m) : is.next(_); p))
    case Con{Wa.Wasm.Frame{code, ls, res, stk, loc}, rest}:
      Equal.cong(Wa.Wasm.Call, Wa.Wasm.Call, c => Wa.Wasm.call.plus(c),
        Wa.Wasm.call.go(F, ts, fns, Con{Wa.Wasm.Frame{code, ls, res, List.append(&2, U32, List.reverse(&2, U32, rs), stk), loc}, rest}, m),
        Wa.Wasm.Call.not_done{},
        ih(Con{Wa.Wasm.Frame{code, ls, res, List.append(&2, U32, List.reverse(&2, U32, rs), stk), loc}, rest}, m, h, p))

def call.nd.stepped(+F: Nat, +N0: Nat, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, s: Wa.Wasm.Step, callers: List<&2, Wa.Wasm.Frame>,
  h: N.Le(F, N0), p: is.next(msteps(N0, ts, fns, mstep.of(s, callers))),
  ih: @fs2: List<&2, Wa.Wasm.Frame> -> @m2: Wa.Wasm.Memory -> N.Le(F, N0) -> is.next(msteps(N0, ts, fns, MStep.next{fs2, m2})) ->
    {Wa.Wasm.call.go(F, ts, fns, fs2, m2) == Wa.Wasm.Call.not_done{} : Wa.Wasm.Call}) ->
  {Wa.Wasm.call.stepped(s, callers, fs2 => m2 => Wa.Wasm.call.go(F, ts, fns, fs2, m2)) == Wa.Wasm.Call.not_done{} : Wa.Wasm.Call}:
  match s:
    case Wa.Wasm.Step.next{g, mm}:
      Equal.cong(Wa.Wasm.Call, Wa.Wasm.Call, c => Wa.Wasm.call.plus(c), Wa.Wasm.call.go(F, ts, fns, Con{g, callers}, mm), Wa.Wasm.Call.not_done{},
        ih(Con{g, callers}, mm, h, p))
    case Wa.Wasm.Step.call{callee, caller, mm}:
      Equal.cong(Wa.Wasm.Call, Wa.Wasm.Call, c => Wa.Wasm.call.plus(c), Wa.Wasm.call.go(F, ts, fns, Con{callee, Con{caller, callers}}, mm), Wa.Wasm.Call.not_done{},
        ih(Con{callee, Con{caller, callers}}, mm, h, p))
    case Wa.Wasm.Step.done{rs, mm}:
      call.nd.ret(F, N0, ts, fns, rs, callers, mm, h, p, ih)
    case Wa.Wasm.Step.trap{mm}:
      Empty.absurd({Wa.Wasm.Call.trap{mm} == Wa.Wasm.Call.not_done{} : Wa.Wasm.Call},
        (%steps.trap(N0, ts, fns, mm) : is.next(_); p))

def call.nd(+F: Nat, +N0: Nat, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +fs: List<&2, Wa.Wasm.Frame>, +m: Wa.Wasm.Memory,
  h: N.Le(F, N0), p: is.next(msteps(N0, ts, fns, MStep.next{fs, m}))) ->
  {Wa.Wasm.call.go(F, ts, fns, fs, m) == Wa.Wasm.Call.not_done{} : Wa.Wasm.Call}:
  match F:
    case 0n:
      {==}
    case 1n+F1:
      match N0:
        case 0n:
          Empty.absurd({Wa.Wasm.call.go(1n+F1, ts, fns, fs, m) == Wa.Wasm.Call.not_done{} : Wa.Wasm.Call}, h)
        case 1n+N1:
          match fs:
            case Nil{}:
              Empty.absurd({Wa.Wasm.Call.trap{m} == Wa.Wasm.Call.not_done{} : Wa.Wasm.Call}, p)
            case Con{+f, +callers}:
              call.nd.stepped(F1, N1, ts, fns, Wa.Wasm.step(ts, fns, f, m), callers, h, p,
                fs2 => m2 => h2 => p2 => call.nd(F1, N1, ts, fns, fs2, m2, h2, p2))

# the call c of a run that reaches the status [1], in the memory mm: out of fuel, or ended with that status
def DICH(c: Wa.Wasm.Call, -mm: Wa.Wasm.Memory) -> Data:
  OR({c == Wa.Wasm.Call.not_done{} : Wa.Wasm.Call}, EX(j => {c == Wa.Wasm.Call.done{[1], mm, j} : Wa.Wasm.Call}))

# one more step of the call
def dich.plus(c: Wa.Wasm.Call, -mm: Wa.Wasm.Memory, q: DICH(c, mm)) -> DICH(Wa.Wasm.call.plus(c), mm):
  match q:
    case Inl{e}:
      Inl{Equal.cong(Wa.Wasm.Call, Wa.Wasm.Call, z => Wa.Wasm.call.plus(z), c, Wa.Wasm.Call.not_done{}, e)}
    case Inr{r}:
      (+j, ec) = r
      Inr{(1n+j, Equal.cong(Wa.Wasm.Call, Wa.Wasm.Call, z => Wa.Wasm.call.plus(z), c, Wa.Wasm.Call.done{[1], mm, j}, ec))}

def dich.done.of(-rs: List<&2, U32>, -m1: Wa.Wasm.Memory, -mm: Wa.Wasm.Memory, q: P2({rs == [1] : List<&2, U32>}, {m1 == mm : Wa.Wasm.Memory})) ->
  {Wa.Wasm.Call.done{rs, m1, 1n} == Wa.Wasm.Call.done{[1], mm, 1n} : Wa.Wasm.Call}:
  (er, em) = q
  (%Equal.sym(List<&2, U32>, rs, [1], er) : {Wa.Wasm.Call.done{_, m1, 1n} == Wa.Wasm.Call.done{[1], mm, 1n} : Wa.Wasm.Call};
    (%Equal.sym(Wa.Wasm.Memory, m1, mm, em) : {Wa.Wasm.Call.done{[1], _, 1n} == Wa.Wasm.Call.done{[1], mm, 1n} : Wa.Wasm.Call};
      {==}))

def dich.done(+N0: Nat, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, -rs: List<&2, U32>, -m1: Wa.Wasm.Memory, -mm: Wa.Wasm.Memory,
  e: {msteps(N0, ts, fns, MStep.done{rs, m1}) == MStep.done{[1], mm} : MStep}) ->
  {Wa.Wasm.Call.done{rs, m1, 1n} == Wa.Wasm.Call.done{[1], mm, 1n} : Wa.Wasm.Call}:
  dich.done.of(rs, m1, mm, gd.done(rs, m1, [1], mm, Equal.trans(MStep, MStep.done{rs, m1}, msteps(N0, ts, fns, MStep.done{rs, m1}), MStep.done{[1], mm},
    Equal.sym(MStep, msteps(N0, ts, fns, MStep.done{rs, m1}), MStep.done{rs, m1}, steps.done(N0, ts, fns, rs, m1)), e)))

def dich.trap(+N0: Nat, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, -m1: Wa.Wasm.Memory, -mm: Wa.Wasm.Memory,
  e: {msteps(N0, ts, fns, MStep.trap{m1}) == MStep.done{[1], mm} : MStep}) -> Empty:
  trap.not_done(m1, [1], mm, Equal.trans(MStep, MStep.trap{m1}, msteps(N0, ts, fns, MStep.trap{m1}), MStep.done{[1], mm},
    Equal.sym(MStep, msteps(N0, ts, fns, MStep.trap{m1}), MStep.trap{m1}, steps.trap(N0, ts, fns, m1)), e))

def dich.ret(+F1: Nat, +N1: Nat, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +rs: List<&2, U32>, callers: List<&2, Wa.Wasm.Frame>,
  +m1: Wa.Wasm.Memory, -mm: Wa.Wasm.Memory, e: {msteps(N1, ts, fns, mstep.ret(rs, callers, m1)) == MStep.done{[1], mm} : MStep},
  ih: @fs2: List<&2, Wa.Wasm.Frame> -> @m2: Wa.Wasm.Memory -> {msteps(N1, ts, fns, MStep.next{fs2, m2}) == MStep.done{[1], mm} : MStep} ->
    DICH(Wa.Wasm.call.go(F1, ts, fns, fs2, m2), mm)) ->
  DICH(Wa.Wasm.call.return(rs, callers, m1, fs2 => m2 => Wa.Wasm.call.go(F1, ts, fns, fs2, m2)), mm):
  match callers:
    case Nil{}:
      Inr{(1n, dich.done(N1, ts, fns, rs, m1, mm, e))}
    case Con{Wa.Wasm.Frame{+code, +ls, +res, +stk, +loc}, +rest}:
      dich.plus(Wa.Wasm.call.go(F1, ts, fns, Con{Wa.Wasm.Frame{code, ls, res, List.append(&2, U32, List.reverse(&2, U32, rs), stk), loc}, rest}, m1), mm,
        ih(Con{Wa.Wasm.Frame{code, ls, res, List.append(&2, U32, List.reverse(&2, U32, rs), stk), loc}, rest}, m1, e))

def dich.stepped(+F1: Nat, +N1: Nat, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, s: Wa.Wasm.Step, +callers: List<&2, Wa.Wasm.Frame>,
  -mm: Wa.Wasm.Memory, e: {msteps(N1, ts, fns, mstep.of(s, callers)) == MStep.done{[1], mm} : MStep},
  ih: @fs2: List<&2, Wa.Wasm.Frame> -> @m2: Wa.Wasm.Memory -> {msteps(N1, ts, fns, MStep.next{fs2, m2}) == MStep.done{[1], mm} : MStep} ->
    DICH(Wa.Wasm.call.go(F1, ts, fns, fs2, m2), mm)) ->
  DICH(Wa.Wasm.call.stepped(s, callers, fs2 => m2 => Wa.Wasm.call.go(F1, ts, fns, fs2, m2)), mm):
  match s:
    case Wa.Wasm.Step.next{+g, +m1}:
      dich.plus(Wa.Wasm.call.go(F1, ts, fns, Con{g, callers}, m1), mm, ih(Con{g, callers}, m1, e))
    case Wa.Wasm.Step.call{+callee, +caller, +m1}:
      dich.plus(Wa.Wasm.call.go(F1, ts, fns, Con{callee, Con{caller, callers}}, m1), mm, ih(Con{callee, Con{caller, callers}}, m1, e))
    case Wa.Wasm.Step.done{+rs, +m1}:
      dich.ret(F1, N1, ts, fns, rs, callers, m1, mm, e, ih)
    case Wa.Wasm.Step.trap{+m1}:
      Empty.absurd(DICH(Wa.Wasm.Call.trap{m1}, mm), dich.trap(N1, ts, fns, m1, mm, e))

# the call of a call stack whose run reaches [1] in memory mm after N0 steps: with any fuel F, it is out of fuel or ends with [1]
def call.dich(+F: Nat, +N0: Nat, +ts: List<&2, Wa.Wasm.Type>, +fns: List<&2, Wa.Wasm.Func>, +fs: List<&2, Wa.Wasm.Frame>, +m: Wa.Wasm.Memory,
  -mm: Wa.Wasm.Memory, e: {msteps(N0, ts, fns, MStep.next{fs, m}) == MStep.done{[1], mm} : MStep}) ->
  DICH(Wa.Wasm.call.go(F, ts, fns, fs, m), mm):
  match F:
    case 0n:
      Inl{{==}}
    case 1n+F1:
      match N0:
        case 0n:
          Empty.absurd(DICH(Wa.Wasm.call.go(1n+F1, ts, fns, fs, m), mm), next.not_done(fs, m, [1], mm, e))
        case 1n+N1:
          match fs:
            case Nil{}:
              Empty.absurd(DICH(Wa.Wasm.Call.trap{m}, mm), trap.not_done(m, [1], mm, e))
            case Con{+f, +callers}:
              dich.stepped(F1, N1, ts, fns, Wa.Wasm.step(ts, fns, f, m), callers, mm, e,
                fs2 => m2 => e2 => call.dich(F1, N1, ts, fns, fs2, m2, mm, e2))
