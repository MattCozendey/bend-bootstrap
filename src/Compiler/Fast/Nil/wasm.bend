import Base
import ../../../Wasm/impl.bend as W
import ../../Cir/impl.bend as C
import ../../Cir/simulation_alloc_run.bend as A
import ../../Cir/simulation_steps.bend as S
import ../../Cir/halt.bend as H
import ../../need_big.bend as N
import ../../Cir/simulation_memory_bytes.bend as Y
import ../../Cir/simulation_write_frame.bend as Frame
import ../../Cir/simulation_host.bend as Host
import ./emit.bend as E

def ts() -> List<&2, W.Wasm.Type>:
  [W.Wasm.Type{1n, 1n}, W.Wasm.Type{2n, 1n}]

def run() -> W.Wasm.Func:
  W.Wasm.Func{1, 0n, [
    W.Wasm.Instr.const{0}, W.Wasm.Instr.const{0}, W.Wasm.Instr.store{0},
    W.Wasm.Instr.const{0}, W.Wasm.Instr.const{0}, W.Wasm.Instr.store{4},
    W.Wasm.Instr.const{0}]}

def fs() -> List<&2, W.Wasm.Func>:
  [C.Cir.alloc(0), run()]

def mod() -> W.Wasm.Module:
  W.Wasm.Module{ts(), fs(), Some{W.Wasm.Limits{1}},
    [W.Wasm.Export.memory{W.Wasm.name.memory()}, W.Wasm.Export.func{W.Wasm.name.alloc(), 0},
     W.Wasm.Export.func{W.Wasm.name.run(), 1}], None{}}

def decoded() -> {W.Wasm.decode.module(E.bytes()) == Some{mod()} : Maybe<&2, W.Wasm.Module>}:
  {==}

def clean(+b: W.Wasm.Bytes) -> W.Wasm.Bytes:
  W.Wasm.write32(W.Wasm.write32(b, 0, 0), 4, 0)

def output(+p: U32, +b: W.Wasm.Bytes, hp: {U32.is_lt(0, p) == True{} : Bool}) ->
  {W.Wasm.run.output.at(U32.is_lt(0, p), p, clean(b)) == W.Wasm.Outcome.result{[]} : W.Wasm.Outcome}:
  +m = clean(b)
  +m1 = W.Wasm.write32(b, 0, 0)
  %Equal.sym(Bool, U32.is_lt(0, p), True{}, hp) :
    {W.Wasm.run.output.at(_, p, m) == W.Wasm.Outcome.result{[]} : W.Wasm.Outcome}
  %Equal.sym(W.Wasm.Peek<U32>, W.Wasm.read32(m, 0), W.Wasm.Peek{Y.V32(m, 0), m}, Y.read32.eq(m, 0)) :
    {W.Wasm.run.output.a(p, _) == W.Wasm.Outcome.result{[]} : W.Wasm.Outcome}
  %Equal.sym(U32, Y.V32(m, 0), 0, Equal.trans(U32, Y.V32(m, 0), Y.V32(m1, 0), 0,
    Y.V32.out32(m1, 4, 0, 0, Frame.d04()), Y.V32.same(b, 0, 0))) :
    {W.Wasm.run.output.n(p, _, W.Wasm.read32(m, 4)) == W.Wasm.Outcome.result{[]} : W.Wasm.Outcome}
  %Equal.sym(W.Wasm.Peek<U32>, W.Wasm.read32(m, 4), W.Wasm.Peek{Y.V32(m, 4), m}, Y.read32.eq(m, 4)) :
    {W.Wasm.run.output.n(p, 0, _) == W.Wasm.Outcome.result{[]} : W.Wasm.Outcome}
  %Equal.sym(U32, Y.V32(m, 4), 0, Y.V32.same(m1, 4, 0)) :
    {W.Wasm.run.output.if(W.Wasm.fits(p, 0, _), m, 0, _) == W.Wasm.Outcome.result{[]} : W.Wasm.Outcome}
  {==}

def frame(+k: U32) -> W.Wasm.Frame:
  W.Wasm.Frame{[W.Wasm.Instr.const{0}, W.Wasm.Instr.const{0}, W.Wasm.Instr.store{0},
    W.Wasm.Instr.const{0}, W.Wasm.Instr.const{0}, W.Wasm.Instr.store{4},
    W.Wasm.Instr.const{0}], [], 1n, [], [16, k]}

def store(ok: Bool, a: U32, rest: List<&2, W.Wasm.Instr>, k: U32, m: W.Wasm.Memory) -> S.MStep:
  S.mstep.of(W.Wasm.step.stored(ok, True{}, a, 0, rest, [], 1n, [], [16, k], m), [])

def steps(+k: U32, +p: U32, +l: U32, +gs: List<&2, Bool>, +b: W.Wasm.Bytes, +hp: {U32.is_lt(0, p) == True{} : Bool}) ->
  {S.msteps(8n, ts(), fs(), S.MStep.next{[frame(k)], W.Wasm.Memory{p, l, gs, b}}) ==
    S.MStep.done{[0], W.Wasm.Memory{p, l, gs, clean(b)}} : S.MStep}:
  +done = {S.MStep.done{[0], W.Wasm.Memory{p, l, gs, clean(b)}} : S.MStep}
  %Equal.sym(Bool, U32.is_lt(0, p), True{}, hp) :
    {S.msteps(5n, ts(), fs(), store(_, 0, [W.Wasm.Instr.const{0}, W.Wasm.Instr.const{0}, W.Wasm.Instr.store{4},
      W.Wasm.Instr.const{0}], k, W.Wasm.Memory{p, l, gs, b})) == done : S.MStep}
  %Equal.sym(Bool, U32.is_lt(0, p), True{}, hp) :
    {S.msteps(2n, ts(), fs(), store(_, 4, [W.Wasm.Instr.const{0}], k, W.Wasm.Memory{p, l, gs, W.Wasm.write32(b, 0, 0)})) == done : S.MStep}
  {==}

def written.done(+f: Nat, +k: U32, +p: U32, +l: U32, +gs: List<&2, Bool>, +b: W.Wasm.Bytes,
  +hp: {U32.is_lt(0, p) == True{} : Bool}, q0: S.EX(j => S.P2({W.Wasm.call(f, ts(), fs(), 1n, run(), [16, k], W.Wasm.Memory{p, l, gs, b}) == W.Wasm.Call.done{[0], W.Wasm.Memory{p, l, gs, clean(b)}, j} : W.Wasm.Call}, N.Le(j, 8n)))) ->
  {W.Wasm.run.written(True{}, f, W.Wasm.Instance{mod(), W.Wasm.Memory{p, l, gs, b}}, 16, k) ==
    W.Wasm.Outcome.result{[]} : W.Wasm.Outcome}:
  (+j, q) = q0
  (e, _) = q
  +mem = {W.Wasm.Memory{p, l, gs, b} : W.Wasm.Memory}
  +after = {W.Wasm.Memory{p, l, gs, clean(b)} : W.Wasm.Memory}
  %Equal.sym(W.Wasm.Call, W.Wasm.call(f, ts(), fs(), 1n, run(), [16, k], mem), W.Wasm.Call.done{[0], after, j}, e) :
    {W.Wasm.run.ran(W.Wasm.invoked(_, mod())) == W.Wasm.Outcome.result{[]} : W.Wasm.Outcome}
  output(p, b, hp)

def upper(z: U32, +p: U32, le: {U32.is_le(U32.add(U32.shr(z), 1), p) == True{} : Bool}) ->
  {U32.is_lt(U32.shr(z), p) == True{} : Bool}:
  match z:
    case U32{+w}:
      +x = U32.shr(U32{w})
      +a = U32.add(x, 1)
      +inc = {H.H.inc(32n, Word.shr(32n, w), H.H.shr_top(31n, w)) : {U32.to_nat(a) == 1n+U32.to_nat(x) : Nat}}
      H.H.rel_lt(U32.cmp(x, p), U32.to_nat(x), U32.to_nat(p), N.U32.rel(x, p),
        N.le_rw_l(U32.to_nat(a), 1n+U32.to_nat(x), U32.to_nat(p), inc,
          H.H.rel_le(U32.cmp(a, p), U32.to_nat(a), U32.to_nat(p), N.U32.rel(a, p), le)))

def input(+f: Nat, +i: List<&2, Word(8n)>, +k: U32, +p: U32, +l: U32, +gs: List<&2, Bool>,
  aff: A.AFF(0, k, p, l), hf: N.Le(8n, f)) ->
  {W.Wasm.run.input(f, W.Wasm.Instance{mod(), W.Wasm.Memory{p, l, gs, W.Wasm.Bytes.zero{}}}, 16, k, i) ==
    W.Wasm.Outcome.result{[]} : W.Wasm.Outcome}:
  (e1, r) = aff
  (_, q) = r
  (e3, _) = q
  +b = W.Wasm.write.bytes(i, 16, W.Wasm.Bytes.zero{})
  +mem = {W.Wasm.Memory{p, l, gs, b} : W.Wasm.Memory}
  +x = U32.shrn(U32.sub(U32.add(16, k), 1), 16n)
  +lt = upper(U32.shrn(U32.sub(U32.add(16, k), 1), 15n), p, e3)
  +hp = H.H.rel_lt(U32.cmp(0, p), U32.to_nat(0), U32.to_nat(p), N.U32.rel(0, p),
    N.le_trans(1n, 1n+U32.to_nat(x), U32.to_nat(p), N.le_zero(U32.to_nat(x)), N.rel_lt(U32.cmp(x, p), U32.to_nat(x), U32.to_nat(p), N.U32.rel(x, p), lt)))
  %Equal.sym(Bool, W.Wasm.fits(p, 16, k), True{}, H.H.fits(k, p, e1, lt)) :
    {W.Wasm.run.written(_, f, W.Wasm.Instance{mod(), mem}, 16, k) == W.Wasm.Outcome.result{[]} : W.Wasm.Outcome}
  written.done(f, k, p, l, gs, b, hp,
    S.run.call(8n, f, ts(), fs(), [frame(k)], mem, [0], W.Wasm.Memory{p, l, gs, clean(b)}, steps(k, p, l, gs, b, hp), hf))

def start(l: U32, gs: List<&2, Bool>) -> W.Wasm.Memory:
  W.Wasm.Memory{1, l, gs, W.Wasm.Bytes.zero{}}

def alloc(k: U32, l: U32, gs: List<&2, Bool>) -> W.Wasm.Call:
  W.Wasm.call(49n, ts(), fs(), 1n, C.Cir.alloc(0), [k], start(l, gs))

def host(c: W.Wasm.Call, k: U32, i: List<&2, Word(8n)>) -> W.Wasm.Outcome:
  W.Wasm.run.alloced(W.Wasm.invoked(c, mod()), 49n, k, i)

def done(+k: U32, +l: U32, +gs: List<&2, Bool>, +a: U32, +m: W.Wasm.Memory, +n: Nat,
  h: S.P2({S.msteps(n, ts(), fs(), S.MStep.next{[A.af.fr0(0, k)], start(l, gs)}) == S.MStep.done{[a], m} : S.MStep}, N.Le(n, 41n))) ->
  S.EX(j => S.P2({alloc(k, l, gs) == W.Wasm.Call.done{[a], m, j} : W.Wasm.Call}, N.Le(j, 41n))):
  A.af.done(ts(), fs(), 0, k, start(l, gs), a, m, 49n, Unit{}, n, h)

def failed(+k: U32, +l: U32, +gs: List<&2, Bool>, +i: List<&2, Word(8n)>, +m: W.Wasm.Memory,
  r: S.EX(j => S.P2({alloc(k, l, gs) == W.Wasm.Call.done{[4294967295], m, j} : W.Wasm.Call}, N.Le(j, 41n)))) ->
  {host(alloc(k, l, gs), k, i) == W.Wasm.Outcome.out_of_memory{} : W.Wasm.Outcome}:
  (+j, q) = r
  (e, _) = q
  %Equal.sym(W.Wasm.Call, alloc(k, l, gs), W.Wasm.Call.done{[4294967295], m, j}, e) :
    {host(_, k, i) == W.Wasm.Outcome.out_of_memory{} : W.Wasm.Outcome}
  {==}

def success(+k: U32, +l: U32, +gs: List<&2, Bool>, +i: List<&2, Word(8n)>, +p: U32, +rest: List<&2, Bool>,
  aff: A.AFF(0, k, p, l),
  r: S.EX(j => S.P2({alloc(k, l, gs) == W.Wasm.Call.done{[16], W.Wasm.Memory{p, l, rest, W.Wasm.Bytes.zero{}}, j} : W.Wasm.Call}, N.Le(j, 41n)))) ->
  {host(alloc(k, l, gs), k, i) == W.Wasm.Outcome.result{[]} : W.Wasm.Outcome}:
  (+j, q) = r
  (e, hj) = q
  %Equal.sym(W.Wasm.Call, alloc(k, l, gs), W.Wasm.Call.done{[16], W.Wasm.Memory{p, l, rest, W.Wasm.Bytes.zero{}}, j}, e) :
    {host(_, k, i) == W.Wasm.Outcome.result{[]} : W.Wasm.Outcome}
  input(Nat.sub(49n, j), i, k, p, l, rest, aff, Host.sub.ge(41n, 8n, j, hj))

def lift(-P: @+x:W.Wasm.Outcome -> Type, +x: W.Wasm.Outcome, +y: W.Wasm.Outcome,
  e: {x == y : W.Wasm.Outcome}, h: P(y)) -> P(x):
  %Equal.sym(W.Wasm.Outcome, x, y, e) : P(_)
  h

def exact(-P: @+x:W.Wasm.Outcome -> Type, +k: U32, +l: U32, +gs: List<&2, Bool>, +i: List<&2, Word(8n)>,
  r: Maybe<&2, U32>, ok: P(W.Wasm.Outcome.result{[]}),
  none: {r == None{} : Maybe<&2, U32>} -> P(W.Wasm.Outcome.out_of_memory{}),
  h: A.AFX(r, ts(), fs(), 0, k, 1, l, gs, W.Wasm.Bytes.zero{})) ->
  P(host(alloc(k, l, gs), k, i)):
  match r:
    case None{}:
      (+n, q) = h
      lift(P, host(alloc(k, l, gs), k, i), W.Wasm.Outcome.out_of_memory{},
        failed(k, l, gs, i, start(l, gs), done(k, l, gs, 4294967295, start(l, gs), n, q)), none({==}))
    case Some{+p}:
      (+n, u) = h
      (+j, v) = u
      (q, aff) = v
      +rest = S.Drop(j, gs)
      lift(P, host(alloc(k, l, gs), k, i), W.Wasm.Outcome.result{[]},
        success(k, l, gs, i, p, rest, aff,
          done(k, l, gs, 16, W.Wasm.Memory{p, l, rest, W.Wasm.Bytes.zero{}}, n, q)), ok)

def allocated(-P: @+x:W.Wasm.Outcome -> Type, +k: U32, +l: U32, +gs: List<&2, Bool>, +i: List<&2, Word(8n)>,
  +r: Maybe<&2, U32>, ok: P(W.Wasm.Outcome.result{[]}),
  none: {r == None{} : Maybe<&2, U32>} -> P(W.Wasm.Outcome.out_of_memory{}),
  refuse: @+j:Nat -> {List.get(&2, Bool, gs, j) == Some{False{}} : Maybe<&2, Bool>} -> P(W.Wasm.Outcome.out_of_memory{}),
  h: A.AFS(r, ts(), fs(), 0, k, 1, l, gs, W.Wasm.Bytes.zero{})) ->
  P(host(alloc(k, l, gs), k, i)):
  match h:
    case Inl{q}:
      exact(P, k, l, gs, i, r, ok, none, q)
    case Inr{q}:
      (+n, u) = q
      (+j, v) = u
      (e, w) = v
      +m = start(l, S.Drop(1n, gs))
      lift(P, host(alloc(k, l, gs), k, i), W.Wasm.Outcome.out_of_memory{},
        failed(k, l, gs, i, m, done(k, l, gs, 4294967295, m, n, w)), refuse(j, e))

def sized(n: Maybe<&2, U32>, m: U32, gs: List<&2, Bool>, i: List<&2, Word(8n)>) -> W.Wasm.Outcome:
  W.Wasm.run.sized(n, 49n, W.Wasm.Instance{mod(), start(W.Wasm.min(m, 65536), gs)}, i)

def initial(ok: Bool, m: U32, gs: List<&2, Bool>, i: List<&2, Word(8n)>) -> W.Wasm.Outcome:
  W.Wasm.run.made(49n, W.Wasm.instantiate.sized(W.Wasm.memory.of.if(ok, start(W.Wasm.min(m, 65536), gs)), None{}, mod()), i)

def valid() -> {W.Wasm.valid.module(mod()) == True{} : Bool}:
  {==}

def made(+m: U32, +gs: List<&2, Bool>, +i: List<&2, Word(8n)>) ->
  {W.Wasm.run.made(49n, W.Wasm.instantiate.decoded(W.Wasm.decode.module(E.bytes()), m, gs), i) ==
    initial(U32.is_le(1, m), m, gs, i) : W.Wasm.Outcome}:
  %Equal.sym(Maybe<&2, W.Wasm.Module>, W.Wasm.decode.module(E.bytes()), Some{mod()}, decoded()) :
    {W.Wasm.run.made(49n, W.Wasm.instantiate.decoded(_, m, gs), i) == initial(U32.is_le(1, m), m, gs, i) : W.Wasm.Outcome}
  %Equal.sym(W.Wasm.Made, W.Wasm.instantiate.decoded(Some{mod()}, m, gs), W.Wasm.instantiate.valid(W.Wasm.valid.module(mod()), mod(), m, gs), H.H.inst.dec(mod(), m, gs)) :
    {W.Wasm.run.made(49n, _, i) == initial(U32.is_le(1, m), m, gs, i) : W.Wasm.Outcome}
  %Equal.sym(Bool, W.Wasm.valid.module(mod()), True{}, valid()) :
    {W.Wasm.run.made(49n, W.Wasm.instantiate.valid(_, mod(), m, gs), i) == initial(U32.is_le(1, m), m, gs, i) : W.Wasm.Outcome}
  {==}

def run.eq(+m: U32, +gs: List<&2, Bool>, +i: List<&2, Word(8n)>) ->
  {W.Wasm.run(49n, E.bytes(), i, W.Wasm.Engine{m, gs}) == initial(U32.is_le(1, m), m, gs, i) : W.Wasm.Outcome}:
  Equal.trans(W.Wasm.Outcome, W.Wasm.run(49n, E.bytes(), i, W.Wasm.Engine{m, gs}),
    W.Wasm.run.made(49n, W.Wasm.instantiate.decoded(W.Wasm.decode.module(E.bytes()), m, gs), i),
    initial(U32.is_le(1, m), m, gs, i), H.H.run.eq(49n, E.bytes(), i, m, gs), made(m, gs, i))

def allowed(+x: W.Wasm.Outcome) -> Type:
  Or({x == W.Wasm.Outcome.result{[]} : W.Wasm.Outcome}, {x == W.Wasm.Outcome.out_of_memory{} : W.Wasm.Outcome})

def sized.all(n: Maybe<&2, U32>, +m: U32, +gs: List<&2, Bool>, +i: List<&2, Word(8n)>, h: {U32.is_le(1, m) == True{} : Bool}) ->
  allowed(sized(n, m, gs, i)):
  match n:
    case None{}:
      Inr{{==}}
    case Some{+k}:
      +l = W.Wasm.min(m, 65536)
      allocated(+x => allowed(x), k, l, gs, i, C.Cir.alloc.pages(0, k, 1, l),
        Inl{{==}}, _ => Inr{{==}}, +j => e => Inr{{==}},
        A.af.steps(ts(), fs(), 0, k, 1, l, gs, W.Wasm.Bytes.zero{}, {==}, Host.le.min(1, m, h, {==})))

def initial.all(ok: Bool, +m: U32, +gs: List<&2, Bool>, +i: List<&2, Word(8n)>) ->
  {U32.is_le(1, m) == ok : Bool} -> allowed(initial(ok, m, gs, i)):
  match ok:
    case False{}:
      h => Inr{{==}}
    case True{}:
      h => sized.all(W.Wasm.length32(i), m, gs, i, h)

def all(+i: List<&2, Word(8n)>, +m: U32, +gs: List<&2, Bool>) ->
  allowed(W.Wasm.run(49n, E.bytes(), i, W.Wasm.Engine{m, gs})):
  lift(+x => allowed(x), W.Wasm.run(49n, E.bytes(), i, W.Wasm.Engine{m, gs}), initial(U32.is_le(1, m), m, gs, i),
    run.eq(m, gs, i), initial.all(U32.is_le(1, m), m, gs, i, {==}))

def missing(r: Maybe<&2, U32>) -> Type:
  match r:
    case None{}: Empty
    case Some{_}: Unit

def granted(r: Maybe<&2, Bool>) -> Type:
  match r:
    case None{}: Unit
    case Some{_}: Empty

def grant(j: Nat) -> granted(List.get(&2, Bool, [], j)):
  match j:
    case 0n: Unit{}
    case 1n+_: Unit{}

def enough(+i: List<&2, Word(8n)>, +m: U32,
  h: {U32.is_le(1, m) == True{} : Bool} &
    (&k:U32 -> &pg:U32 -> {W.Wasm.length32(i) == Some{k} : Maybe<&2, U32>} &
      {C.Cir.alloc.pages(0, k, 1, W.Wasm.min(m, 65536)) == Some{pg} : Maybe<&2, U32>})) ->
  {W.Wasm.run(49n, E.bytes(), i, W.Wasm.Engine{m, []}) == W.Wasm.Outcome.result{[]} : W.Wasm.Outcome}:
  (+hm, u) = h
  (+k, v) = u
  (+pg, w) = v
  (len, pages) = w
  +l = W.Wasm.min(m, 65536)
  +r = C.Cir.alloc.pages(0, k, 1, l)
  %Equal.sym(W.Wasm.Outcome, W.Wasm.run(49n, E.bytes(), i, W.Wasm.Engine{m, []}), initial(U32.is_le(1, m), m, [], i), run.eq(m, [], i)) :
    {_ == W.Wasm.Outcome.result{[]} : W.Wasm.Outcome}
  %Equal.sym(Bool, U32.is_le(1, m), True{}, hm) :
    {initial(_, m, [], i) == W.Wasm.Outcome.result{[]} : W.Wasm.Outcome}
  %Equal.sym(Maybe<&2, U32>, W.Wasm.length32(i), Some{k}, len) :
    {sized(_, m, [], i) == W.Wasm.Outcome.result{[]} : W.Wasm.Outcome}
  allocated(+x => {x == W.Wasm.Outcome.result{[]} : W.Wasm.Outcome}, k, l, [], i, r, {==},
    e => Empty.absurd({W.Wasm.Outcome.out_of_memory{} == W.Wasm.Outcome.result{[]} : W.Wasm.Outcome},
      (%e : missing(_); %Equal.sym(Maybe<&2, U32>, r, Some{pg}, pages) : missing(_); Unit{})),
    +j => e => Empty.absurd({W.Wasm.Outcome.out_of_memory{} == W.Wasm.Outcome.result{[]} : W.Wasm.Outcome},
      (%e : granted(_); grant(j))),
    A.af.steps(ts(), fs(), 0, k, 1, l, [], W.Wasm.Bytes.zero{}, {==}, Host.le.min(1, m, hm, {==})))
