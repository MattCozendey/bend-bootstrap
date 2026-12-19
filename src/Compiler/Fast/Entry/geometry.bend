import Base
import ../../../Wasm/impl.bend as W
import ./request.bend as Request
import ../../Cir/impl.bend as C
import ../../Cir/more_fuel.bend as More
import ../../Cir/simulation_alloc_run.bend as AF
import ../../Cir/simulation_alloc_emit.bend as AE
import ../../Cir/simulation_host.bend as Host
import ../../Cir/simulation_numbers.bend as Z
import ../../Cir/simulation_steps.bend as S
import ../../Cir/simulation_relation.bend as Q
import ../../Cir/simulation_start_memory.bend as IN
import ../../Cir/simulation_write_frame.bend as F
import ../../Cir/module_round_trip.bend as R
import ../../Cir/module_valid.bend as V
import ../../need_big.bend as N
import ./allocated.bend as A
import ./binary.bend as B
import ./host.bend as H
import ./install.bend as L
import ./link.bend as Link
import ./resume.bend as Resume
import ./finish.bend as Finish
import ./installed.bend as I
import ./isolated.bend as Iso
import ./choice.bend as Choice
import ./schema.bend as ABI

def key(cells: List<&2, C.Cir.Cell>) -> U32:
  C.Wasm.encode.len(C.Cir.Cell, cells)

def pages(cells: List<&2, C.Cir.Cell>) -> U32:
  C.Cir.pages(C.Cir.input.at(key(cells)))

def initial(+cells: List<&2, C.Cir.Cell>, engine: U32, gs: List<&2, Bool>, m: W.Wasm.Bytes) -> W.Wasm.Memory:
  W.Wasm.Memory{pages(cells), W.Wasm.min(engine, 65536), gs, m}

# The original compiler's image bound leaves room for the header cell.
def image(+cells: List<&2, C.Cir.Cell>, +w: Nat, +hw: {w == Z.H.W(32n) : Nat}, +p: Nat, +hp: {N.D(4n, p) == w : Nat}, +size: {Nat.is_lt(List.length(&2, C.Cir.Cell, cells), U32.to_nat(67108864)) == True{} : Bool}) ->
  S.P2(N.Le(1n+List.length(&2, C.Cir.Cell, cells), p),
    {U32.to_nat(C.Cir.input.at(C.Wasm.encode.len(C.Cir.Cell, cells))) == N.D(4n, 1n+List.length(&2, C.Cir.Cell, cells)) : Nat}):
  +k = C.Wasm.encode.len(C.Cir.Cell, cells)
  +len = List.length(&2, C.Cir.Cell, cells)
  +lt = R.lt_le(len, U32.to_nat(67108864), size)
  +eq = Equal.trans(Nat, U32.to_nat(k), U32.to_nat(U32.from_nat(len)), len,
    Equal.cong(U32, Nat, z => U32.to_nat(z), k, U32.from_nat(len), Host.enc.from(C.Cir.Cell, cells)),
    R.tofrom(len, 67108864, N.weaken(len, U32.to_nat(67108864), lt)))
  +bound = Host.k.lt.p(len, 67108864, 268435456, p, lt, {==}, AE.lit.P(p, w, hw, hp))
  +inc = F.inc.eq(k, len, eq, w, hw, IN.le.P.W(2n+len, p, w, hp, bound))
  +fits = N.le_rw_l(2n+len, 1n+U32.to_nat(U32.inc(k)), p,
    Equal.cong(Nat, Nat, x => 1n+x, 1n+len, U32.to_nat(U32.inc(k)),
      Equal.sym(Nat, U32.to_nat(U32.inc(k)), 1n+len, inc)), bound)
  (N.weaken(1n+len, p, bound),
    Equal.trans(Nat, U32.to_nat(C.Cir.input.at(k)), N.D(4n, U32.to_nat(U32.inc(k))), N.D(4n, 1n+len),
      Q.at.nat(U32.inc(k), p, w, hw, hp, fits),
      Equal.cong(Nat, Nat, x => N.D(4n, x), U32.to_nat(U32.inc(k)), 1n+len, inc)))

# Successful allocation checks both overflow and the rounded-up page
# count. Recover an ordinary natural interval from these machine checks.
def span(+k: U32, +n: U32, +pg: U32, +engine: U32, +w: Nat, +hw: {w == Z.H.W(32n) : Nat},
  +low: N.Le(16n, U32.to_nat(AF.af.a(k))), h: AF.AFF(k, n, pg, W.Wasm.min(engine, 65536))) ->
  A.geometry(W.Wasm.Call.done{[AF.af.a(k)], W.Wasm.Memory{pg, 0, [], W.Wasm.Bytes.zero{}}, 0n}, n, w):
  (nowrap, (last, (enough, limit))) = h
  +a = AF.af.a(k)
  +e = AF.af.E(k, n)
  +x = U32.to_nat(a)
  +y = U32.to_nat(n)
  +z = U32.to_nat(e)
  +eq = Host.nowrap(a, n, w, hw, nowrap)
  +lo = N.le_trans(1n, 16n, x, Unit{}, low)
  +le = N.le_rw_r(x, Nat.add(x, y), z, Equal.sym(Nat, z, Nat.add(x, y), eq), N.le_add_r(x, y))
  +pos = N.le_trans(1n, x, z, lo, le)
  +need = AF.af.need(k, n)
  +v = U32.sub(e, 1)
  +u = U32.shrn(v, 16n)
  +hpp = N.le_rw_l(U32.to_nat(need), U32.to_nat(U32.inc(u)), U32.to_nat(pg),
    Equal.cong(U32, Nat, b => U32.to_nat(b), need, U32.inc(u), F.inc.add1(u)), Z.le.of(need, pg, enough))
  +end = N.le_rw_l(1n+U32.to_nat(v), z, Q.PB(pg), Z.dec.nat(e, pos),
    AE.room.of(v, pg, w, hw, F.w16(w, hw), hpp))
  +cap = AE.pb2.le(pg, W.Wasm.min(engine, 65536), N.D(16n, 1n), w, Host.gw(w, hw),
    Z.le.of(pg, W.Wasm.min(engine, 65536), limit), Host.lim.le(engine, N.D(16n, 1n), N.val_65536()))
  +fresh = Host.ne.max(a, 4294967280, Z.le.to(a, 4294967280,
    N.le_trans(x, z, U32.to_nat(4294967280), le, Host.ngt.to(e, 4294967280, last))), {==})
  +fit = Host.fits.gen(pg, a, n, w, hw, lo, N.le_rw_l(z, Nat.add(x, y), Q.PB(pg), eq, end), cap)
  +upper = N.le_rw_l(1n+z, 1n+Nat.add(y, x), w, Equal.cong(Nat, Nat, b => 1n+b, z, Nat.add(y, x),
    Equal.trans(Nat, z, Nat.add(x, y), Nat.add(y, x), eq, Z.add.comm(x, y))), Z.u32.w(e, w, hw))
  Inr{(fresh, (fit, (upper, (low, cap))))}

# A smaller budget either gives the same allocation or times out.
def smaller(c: W.Wasm.Call, +big: W.Wasm.Call, +n: U32, +w: Nat,
  h: More.CM(c, big), ok: A.geometry(big, n, w)) -> A.geometry(c, n, w):
  match c:
    case W.Wasm.Call.not_done{}: Unit{}
    case W.Wasm.Call.trap{_}: Unit{}
    case W.Wasm.Call.done{+rs, +m, +j}:
      %Equal.sym(W.Wasm.Call, W.Wasm.Call.done{rs, m, j}, big, h) : A.geometry(_, n, w)
      ok

def complete(+c: W.Wasm.Call, +a: U32, +pg: U32, +lim: U32, +gs: List<&2, Bool>, +m: W.Wasm.Bytes,
  +n: U32, +w: Nat, +steps: Nat,
  h: S.EX(j => S.P2({c == W.Wasm.Call.done{[a], W.Wasm.Memory{pg, lim, gs, m}, j} : W.Wasm.Call}, N.Le(j, steps))),
  ok: A.geometry(W.Wasm.Call.done{[a], W.Wasm.Memory{pg, lim, gs, m}, 0n}, n, w)) ->
  A.geometry(c, n, w):
  (+j, (eq, _)) = h
  %Equal.sym(W.Wasm.Call, c, W.Wasm.Call.done{[a], W.Wasm.Memory{pg, lim, gs, m}, j}, eq) : A.geometry(_, n, w)
  ok

def done(+fuel: Nat, +ts: List<&2, W.Wasm.Type>, +fs: List<&2, W.Wasm.Func>, +k: U32, +n: U32, +mem: W.Wasm.Memory,
  +a: U32, +pg: U32, +lim: U32, +gs: List<&2, Bool>, +m: W.Wasm.Bytes, +w: Nat, +steps: Nat,
  h: {S.msteps(steps, ts, fs, S.MStep.next{[AF.af.fr0(k, n)], mem}) ==
    S.MStep.done{[a], W.Wasm.Memory{pg, lim, gs, m}} : S.MStep},
  ok: A.geometry(W.Wasm.Call.done{[a], W.Wasm.Memory{pg, lim, gs, m}, 0n}, n, w)) ->
  A.geometry(W.Wasm.call(fuel, ts, fs, 1n, C.Cir.alloc(k), [n], mem), n, w):
  +f = Nat.add(fuel, steps)
  +out : W.Wasm.Memory = W.Wasm.Memory{pg, lim, gs, m}
  +big = W.Wasm.call(f, ts, fs, 1n, C.Cir.alloc(k), [n], mem)
  smaller(W.Wasm.call(fuel, ts, fs, 1n, C.Cir.alloc(k), [n], mem), big, n, w,
    More.go.more(fuel, steps, ts, fs, [AF.af.fr0(k, n)], mem),
    complete(big, a, pg, lim, gs, m, n, w, steps,
      S.run.call(steps, f, ts, fs, [AF.af.fr0(k, n)], mem, [a], out, h, N.le_add_l(fuel, steps)), ok))

def paths(r: Maybe<&2, U32>, +fuel: Nat, +ts: List<&2, W.Wasm.Type>, +fs: List<&2, W.Wasm.Func>,
  +k: U32, +n: U32, +pg: U32, +engine: U32, +gs: List<&2, Bool>, +m: W.Wasm.Bytes,
  +w: Nat, +hw: {w == Z.H.W(32n) : Nat}, low: N.Le(16n, U32.to_nat(AF.af.a(k))),
  h: AF.AFS(r, ts, fs, k, n, pg, W.Wasm.min(engine, 65536), gs, m)) ->
  A.geometry(W.Wasm.call(fuel, ts, fs, 1n, C.Cir.alloc(k), [n], W.Wasm.Memory{pg, W.Wasm.min(engine, 65536), gs, m}), n, w):
  match r h:
    case _ Inr{refused}:
      (+j, (_, (_, (eq, _)))) = refused
      +lim = W.Wasm.min(engine, 65536)
      +mem : W.Wasm.Memory = W.Wasm.Memory{pg, lim, gs, m}
      done(fuel, ts, fs, k, n, mem, 4294967295, pg, lim, S.Drop(1n, gs), m, w, j, eq, Inl{{==}})
    case None{} Inl{exact}:
      (+j, (eq, _)) = exact
      +lim = W.Wasm.min(engine, 65536)
      +mem : W.Wasm.Memory = W.Wasm.Memory{pg, lim, gs, m}
      done(fuel, ts, fs, k, n, mem, 4294967295, pg, lim, gs, m, w, j, eq, Inl{{==}})
    case Some{+after} Inl{exact}:
      (+j, (+d, ((eq, _), fit))) = exact
      +lim = W.Wasm.min(engine, 65536)
      +mem : W.Wasm.Memory = W.Wasm.Memory{pg, lim, gs, m}
      done(fuel, ts, fs, k, n, mem, AF.af.a(k), after, lim, S.Drop(d, gs), m, w, j, eq,
        span(k, n, after, engine, w, hw, low, fit))

def addr(+p: Nat, +cells: List<&2, C.Cir.Cell>,
  h: S.P2(N.Le(1n+List.length(&2, C.Cir.Cell, cells), p),
    {U32.to_nat(C.Cir.input.at(C.Wasm.encode.len(C.Cir.Cell, cells))) == N.D(4n, 1n+List.length(&2, C.Cir.Cell, cells)) : Nat})) ->
  {U32.to_nat(AF.af.a(key(cells))) == N.D(4n, 1n+List.length(&2, C.Cir.Cell, cells)) : Nat}:
  (_, eq) = h
  eq

def bounded(+p: Nat, +fuel: Nat, +ts: List<&2, W.Wasm.Type>, +fs: List<&2, W.Wasm.Func>, +cells: List<&2, C.Cir.Cell>,
  +n: U32, +engine: U32, +gs: List<&2, Bool>, +m: W.Wasm.Bytes, +w: Nat, +hw: {w == Z.H.W(32n) : Nat},
  +hp: {N.D(4n, p) == w : Nat}, +size: {Nat.is_lt(List.length(&2, C.Cir.Cell, cells), U32.to_nat(67108864)) == True{} : Bool}, +room: {U32.is_le(pages(cells), engine) == True{} : Bool}) ->
  A.geometry(W.Wasm.call(fuel, ts, fs, 1n, C.Cir.alloc(key(cells)), [n], initial(cells, engine, gs, m)), n, w):
  +k = key(cells)
  +a = AF.af.a(k)
  +pg = pages(cells)
  +lim = W.Wasm.min(engine, 65536)
  +len = List.length(&2, C.Cir.Cell, cells)
  +eq = addr(p, cells, image(cells, w, hw, p, hp, size))
  +low = N.le_rw_r(16n, N.D(4n, 1n+len), U32.to_nat(a),
    Equal.sym(Nat, U32.to_nat(a), N.D(4n, 1n+len), eq), R.D_mono(4n, 1n, 1n+len, N.le_zero(len)))
  +hle = V.pages.le(U32.sub(a, 1))
  paths(C.Cir.alloc.pages(k, n, pg, lim), fuel, ts, fs, k, n, pg, engine, gs, m, w, hw, low,
    AF.af.steps(ts, fs, k, n, pg, lim, gs, m, Host.ne.max(pg, 65536, hle, {==}), Host.le.min(pg, engine, room, hle)))

def safe(+fuel: Nat, +ts: List<&2, W.Wasm.Type>, +fs: List<&2, W.Wasm.Func>, +cells: List<&2, C.Cir.Cell>,
  +n: U32, +engine: U32, +gs: List<&2, Bool>, +m: W.Wasm.Bytes, +w: Nat, +hw: {w == Z.H.W(32n) : Nat},
  +size: {Nat.is_lt(List.length(&2, C.Cir.Cell, cells), U32.to_nat(67108864)) == True{} : Bool}, +room: {U32.is_le(pages(cells), engine) == True{} : Bool}) ->
  A.geometry(W.Wasm.call(fuel, ts, fs, 1n, C.Cir.alloc(key(cells)), [n], initial(cells, engine, gs, m)), n, w):
  bounded(N.D(28n, 1n), fuel, ts, fs, cells, n, engine, gs, m, w, hw, Host.pw(w, hw), size, room)

# Cg supplies the type and function tails and the original run body.
def limits(cells: List<&2, C.Cir.Cell>) -> Maybe<&2, W.Wasm.Limits>:
  Some{W.Wasm.Limits{pages(cells)}}

def segment(cells: List<&2, C.Cir.Cell>) -> Maybe<&2, W.Wasm.Segment>:
  Some{W.Wasm.Segment{16, C.Cir.bytes(cells)}}

def module(ts: List<&2, W.Wasm.Type>, count: Nat, body: List<&2, W.Wasm.Instr>, fs: List<&2, W.Wasm.Func>,
  +cells: List<&2, C.Cir.Cell>) -> W.Wasm.Module:
  H.module(ts, C.Cir.alloc(key(cells)), count, body, fs, limits(cells), segment(cells))

def outcome(bytes: List<&2, Word(8n)>, input: List<&2, Word(8n)>, fuel: Nat, engine: U32, gs: List<&2, Bool>) -> W.Wasm.Outcome:
  W.Wasm.run(fuel, bytes, input, W.Wasm.Engine{engine, gs})

def agrees(+old: W.Wasm.Outcome, +actual: W.Wasm.Outcome, +input: List<&2, Word(8n)>) -> Data:
  S.OR({old == actual : W.Wasm.Outcome},
    {actual == W.Wasm.Outcome.result{Request.dispatch(input)} : W.Wasm.Outcome})

def same(+bytes: List<&2, Word(8n)>, +input: List<&2, Word(8n)>, +fuel: Nat, +engine: U32, +gs: List<&2, Bool>) -> Data:
  agrees(outcome(bytes, input, fuel, engine, gs), outcome(Link.main(bytes), input, fuel, engine, gs), input)

def instance(+fuel: Nat, +bytes: List<&2, Word(8n)>, +input: List<&2, Word(8n)>, +engine: U32, +gs: List<&2, Bool>,
  +base: W.Wasm.Module, +mem: W.Wasm.Memory,
  h: {W.Wasm.instantiate(bytes, engine, gs) == W.Wasm.Made.instance{W.Wasm.Instance{base, mem}} : W.Wasm.Made}) ->
  {outcome(bytes, input, fuel, engine, gs) == B.made(fuel, base, mem, input) : W.Wasm.Outcome}:
  Equal.cong(W.Wasm.Made, W.Wasm.Outcome, x => W.Wasm.run.made(fuel, x, input),
    W.Wasm.instantiate(bytes, engine, gs), W.Wasm.Made.instance{W.Wasm.Instance{base, mem}}, h)

def sized(+input: List<&2, Word(8n)>, +n: U32, +size: {W.Wasm.length32(input) == Some{n} : Maybe<&2, U32>},
  +fuel: Nat, +ts: List<&2, W.Wasm.Type>, +count: Nat, +body: List<&2, W.Wasm.Instr>, +fs: List<&2, W.Wasm.Func>,
  +cells: List<&2, C.Cir.Cell>, +bytes: List<&2, Word(8n)>, +engine: U32, +gs: List<&2, Bool>, +m: W.Wasm.Bytes,
  +w: Nat, +hw: {w == Z.H.W(32n) : Nat},
  +small: {Nat.is_lt(List.length(&2, C.Cir.Cell, cells), U32.to_nat(67108864)) == True{} : Bool},
  +room: {U32.is_le(pages(cells), engine) == True{} : Bool},
  old: {W.Wasm.instantiate(bytes, engine, gs) ==
    W.Wasm.Made.instance{W.Wasm.Instance{module(ts, count, body, fs, cells), initial(cells, engine, gs, m)}} : W.Wasm.Made},
  loaded: {W.Wasm.instantiate(Link.main(bytes), engine, gs) ==
    W.Wasm.Made.instance{W.Wasm.Instance{L.install(module(ts, count, body, fs, cells)), initial(cells, engine, gs, m)}} : W.Wasm.Made},
  ended: {More.done(outcome(Link.main(bytes), input, fuel, engine, gs)) == True{} : Bool}) ->
  same(bytes, input, fuel, engine, gs):
  +ac = C.Cir.alloc(key(cells))
  +ab = R.body(ac)
  +base = module(ts, count, body, fs, cells)
  +mem = initial(cells, engine, gs, m)
  +c = B.call(fuel, ts, ac, count, body, fs, n, mem)
  +actual = outcome(Link.main(bytes), input, fuel, engine, gs)
  +orig = outcome(bytes, input, fuel, engine, gs)
  +eq = Equal.trans(W.Wasm.Outcome, orig, B.made(fuel, base, mem, input), A.alloced(fuel, c, base, n, input),
    instance(fuel, bytes, input, engine, gs, base, mem, old),
    B.start(input, n, size, fuel, ts, 3n, ab, count, body, fs, limits(cells), segment(cells), mem))
  %Equal.sym(W.Wasm.Outcome, orig, A.alloced(fuel, c, base, n, input), eq) : agrees(_, actual, input)
  Resume.same(fuel, A.used(c), c, base, n, input, actual, Request.dispatch(input),
    B.run(input, n, size, fuel, ts, 3n, ab, count, body, fs, limits(cells), segment(cells), mem,
      bytes, engine, gs, w, hw, loaded,
      safe(fuel, H.types(ts), H.table(ac, count, body, fs), cells, n, engine, gs, m, w, hw, small, room)), ended)

def installed.host(+ts: List<&2, W.Wasm.Type>, +count: Nat, +body: List<&2, W.Wasm.Instr>, +fs: List<&2, W.Wasm.Func>,
  +cells: List<&2, C.Cir.Cell>, +mem: W.Wasm.Memory) ->
  {W.Wasm.run.is_host(W.Wasm.Instance{L.install(module(ts, count, body, fs, cells)), mem}) == True{} : Bool}:
  +ac = C.Cir.alloc(key(cells))
  +base = module(ts, count, body, fs, cells)
  +next = module(ts, count, L.prefix(ABI.empty(), body), fs, cells)
  -goal : W.Wasm.Module -> Data = x => {W.Wasm.run.is_host(W.Wasm.Instance{x, mem}) == True{} : Bool}
  Choice.branch(Iso.funcs(H.table(ac, count, body, fs)), goal(L.install(base)),
    yes => (%Equal.sym(W.Wasm.Module, L.install(base), next,
      I.installed(ts, ac, count, body, fs, limits(cells), segment(cells), yes)) : goal(_); {==}),
    no => (%Equal.sym(W.Wasm.Module, L.install(base), base,
      I.unchanged(ts, ac, count, body, fs, limits(cells), segment(cells), no)) : goal(_); {==}))

def too_long(+fuel: Nat, +bytes: List<&2, Word(8n)>, +input: List<&2, Word(8n)>, +engine: U32, +gs: List<&2, Bool>,
  +base: W.Wasm.Module, +mem: W.Wasm.Memory, long: {W.Wasm.length32(input) == None{} : Maybe<&2, U32>},
  h: {W.Wasm.instantiate(bytes, engine, gs) == W.Wasm.Made.instance{W.Wasm.Instance{base, mem}} : W.Wasm.Made},
  host: {W.Wasm.run.is_host(W.Wasm.Instance{base, mem}) == True{} : Bool}) ->
  {outcome(bytes, input, fuel, engine, gs) == W.Wasm.Outcome.out_of_memory{} : W.Wasm.Outcome}:
  +inst : W.Wasm.Instance = W.Wasm.Instance{base, mem}
  %Equal.sym(W.Wasm.Outcome, outcome(bytes, input, fuel, engine, gs), B.made(fuel, base, mem, input),
    instance(fuel, bytes, input, engine, gs, base, mem, h)) : {_ == W.Wasm.Outcome.out_of_memory{} : W.Wasm.Outcome}
  %Equal.sym(Bool, W.Wasm.run.is_host(inst), True{}, host) :
    {W.Wasm.run.instance(_, fuel, inst, input) == W.Wasm.Outcome.out_of_memory{} : W.Wasm.Outcome}
  Equal.cong(Maybe<&2, U32>, W.Wasm.Outcome, u => W.Wasm.run.sized(u, fuel, inst, input),
    W.Wasm.length32(input), None{}, long)

# A host unable to instantiate the image, or given an oversized
# input, reaches the same outcome before either version enters run.
def stage(room: Bool, fit: Bool, +pg: U32, +engine: U32, +gs: List<&2, Bool>, m: W.Wasm.Bytes, base: W.Wasm.Module) -> W.Wasm.Made:
  match room:
    case False{}: W.Wasm.Made.out_of_memory{}
    case True{}: W.Wasm.instantiate.made(W.Wasm.memory.init.if(fit, pg, W.Wasm.min(engine, 65536), gs, m), base)

def memory(+cells: List<&2, C.Cir.Cell>, +engine: U32, +gs: List<&2, Bool>, +base: W.Wasm.Module) -> W.Wasm.Made:
  W.Wasm.instantiate.sized(W.Wasm.memory.of(limits(cells), engine, gs), segment(cells), base)

def stages(ok: Bool, +cells: List<&2, C.Cir.Cell>, +engine: U32, +gs: List<&2, Bool>, +base: W.Wasm.Module) ->
  {W.Wasm.instantiate.sized(W.Wasm.memory.of.if(ok, initial(cells, engine, gs, W.Wasm.Bytes.zero{})), segment(cells), base) ==
    stage(ok, W.Wasm.fits.len(pages(cells), 16, W.Wasm.length32(C.Cir.bytes(cells))),
      pages(cells), engine, gs, IN.B0(cells), base) : W.Wasm.Made}:
  match ok:
    case False{}: {==}
    case True{}: {==}

def compare(+bytes: List<&2, Word(8n)>, +input: List<&2, Word(8n)>, +fuel: Nat, +budget: Nat,
  +engine: U32, +gs: List<&2, Bool>) -> Data:
  agrees(outcome(bytes, input, fuel, engine, gs), outcome(Link.main(bytes), input, budget, engine, gs), input)

def early(+fuel: Nat, +budget: Nat, +bytes: List<&2, Word(8n)>, +input: List<&2, Word(8n)>, +engine: U32, +gs: List<&2, Bool>,
  +made: W.Wasm.Made, h: {W.Wasm.run.made(fuel, made, input) == W.Wasm.run.made(budget, made, input) : W.Wasm.Outcome},
  old: {W.Wasm.instantiate(bytes, engine, gs) == made : W.Wasm.Made},
  loaded: {W.Wasm.instantiate(Link.main(bytes), engine, gs) == made : W.Wasm.Made}) ->
  compare(bytes, input, fuel, budget, engine, gs):
  %Equal.sym(W.Wasm.Made, W.Wasm.instantiate(bytes, engine, gs), made, old) :
    agrees(W.Wasm.run.made(fuel, _, input), outcome(Link.main(bytes), input, budget, engine, gs), input)
  %Equal.sym(W.Wasm.Made, W.Wasm.instantiate(Link.main(bytes), engine, gs), made, loaded) :
    agrees(W.Wasm.run.made(fuel, made, input), W.Wasm.run.made(budget, _, input), input)
  Inl{h}

def cases(ok: Bool, fit: Bool, len: Maybe<&2, U32>, +bytes: List<&2, Word(8n)>, +input: List<&2, Word(8n)>,
  +fuel: Nat, +budget: Nat, +engine: U32, +gs: List<&2, Bool>,
  +ts: List<&2, W.Wasm.Type>, +count: Nat, +body: List<&2, W.Wasm.Instr>, +fs: List<&2, W.Wasm.Func>,
  +cells: List<&2, C.Cir.Cell>, +m: W.Wasm.Bytes,
  room: {U32.is_le(pages(cells), engine) == ok : Bool},
  +size: {W.Wasm.length32(input) == len : Maybe<&2, U32>},
  old: {W.Wasm.instantiate(bytes, engine, gs) ==
    stage(ok, fit, pages(cells), engine, gs, m, module(ts, count, body, fs, cells)) : W.Wasm.Made},
  loaded: {W.Wasm.instantiate(Link.main(bytes), engine, gs) ==
    stage(ok, fit, pages(cells), engine, gs, m, L.install(module(ts, count, body, fs, cells))) : W.Wasm.Made},
  next: @+n: U32 -> {W.Wasm.length32(input) == Some{n} : Maybe<&2, U32>} ->
    {U32.is_le(pages(cells), engine) == True{} : Bool} ->
    {W.Wasm.instantiate(bytes, engine, gs) ==
      W.Wasm.Made.instance{W.Wasm.Instance{module(ts, count, body, fs, cells), initial(cells, engine, gs, m)}} : W.Wasm.Made} ->
    {W.Wasm.instantiate(Link.main(bytes), engine, gs) ==
      W.Wasm.Made.instance{W.Wasm.Instance{L.install(module(ts, count, body, fs, cells)), initial(cells, engine, gs, m)}} : W.Wasm.Made} ->
    compare(bytes, input, fuel, budget, engine, gs)) ->
  compare(bytes, input, fuel, budget, engine, gs):
  match ok fit len:
    case False{} _ _: early(fuel, budget, bytes, input, engine, gs, W.Wasm.Made.out_of_memory{}, {==}, old, loaded)
    case True{} False{} _: early(fuel, budget, bytes, input, engine, gs, W.Wasm.Made.trap{}, {==}, old, loaded)
    case True{} True{} None{}:
      +mem = initial(cells, engine, gs, m)
      +base = module(ts, count, body, fs, cells)
      +actual = outcome(Link.main(bytes), input, budget, engine, gs)
      Inl{Equal.trans(W.Wasm.Outcome, outcome(bytes, input, fuel, engine, gs), W.Wasm.Outcome.out_of_memory{}, actual,
        too_long(fuel, bytes, input, engine, gs, base, mem, size, old, {==}),
        Equal.sym(W.Wasm.Outcome, actual, W.Wasm.Outcome.out_of_memory{},
          too_long(budget, Link.main(bytes), input, engine, gs, L.install(base), mem, size, loaded,
            installed.host(ts, count, body, fs, cells, mem))))}
    case True{} True{} Some{+n}:
      next(n, size, room, old, loaded)

def prepare(+bytes: List<&2, Word(8n)>, +engine: U32, +gs: List<&2, Bool>,
  +ts: List<&2, W.Wasm.Type>, +count: Nat, +body: List<&2, W.Wasm.Instr>, +fs: List<&2, W.Wasm.Func>,
  +cells: List<&2, C.Cir.Cell>,
  read: {W.Wasm.decode.module(bytes) == Some{module(ts, count, body, fs, cells)} : Maybe<&2, W.Wasm.Module>},
  valid: {W.Wasm.valid.module(module(ts, count, body, fs, cells)) == True{} : Bool}) ->
  {W.Wasm.instantiate(bytes, engine, gs) == memory(cells, engine, gs, module(ts, count, body, fs, cells)) : W.Wasm.Made}:
  +base = module(ts, count, body, fs, cells)
  %Equal.sym(Maybe<&2, W.Wasm.Module>, W.Wasm.decode.module(bytes), Some{base}, read) :
    {W.Wasm.instantiate.decoded(_, engine, gs) == memory(cells, engine, gs, base) : W.Wasm.Made}
  Equal.cong(Bool, W.Wasm.Made, b => W.Wasm.instantiate.valid(b, base, engine, gs),
    W.Wasm.valid.module(base), True{}, valid)

def shared(+bytes: List<&2, Word(8n)>, +input: List<&2, Word(8n)>, +fuel: Nat, +budget: Nat, +engine: U32, +gs: List<&2, Bool>,
  +ts: List<&2, W.Wasm.Type>, +count: Nat, +body: List<&2, W.Wasm.Instr>, +fs: List<&2, W.Wasm.Func>,
  +cells: List<&2, C.Cir.Cell>,
  read: {W.Wasm.decode.module(bytes) == Some{module(ts, count, body, fs, cells)} : Maybe<&2, W.Wasm.Module>},
  valid: {W.Wasm.valid.module(module(ts, count, body, fs, cells)) == True{} : Bool},
  loaded: {W.Wasm.instantiate(Link.main(bytes), engine, gs) ==
    memory(cells, engine, gs, L.install(module(ts, count, body, fs, cells))) : W.Wasm.Made},
  next: @+n: U32 -> {W.Wasm.length32(input) == Some{n} : Maybe<&2, U32>} ->
    {U32.is_le(pages(cells), engine) == True{} : Bool} ->
    {W.Wasm.instantiate(bytes, engine, gs) ==
      W.Wasm.Made.instance{W.Wasm.Instance{module(ts, count, body, fs, cells), initial(cells, engine, gs, IN.B0(cells))}} : W.Wasm.Made} ->
    {W.Wasm.instantiate(Link.main(bytes), engine, gs) ==
      W.Wasm.Made.instance{W.Wasm.Instance{L.install(module(ts, count, body, fs, cells)), initial(cells, engine, gs, IN.B0(cells))}} : W.Wasm.Made} ->
    compare(bytes, input, fuel, budget, engine, gs)) ->
  compare(bytes, input, fuel, budget, engine, gs):
  +base = module(ts, count, body, fs, cells)
  +ok = U32.is_le(pages(cells), engine)
  +fit = W.Wasm.fits.len(pages(cells), 16, W.Wasm.length32(C.Cir.bytes(cells)))
  +m = IN.B0(cells)
  cases(ok, fit, W.Wasm.length32(input), bytes, input, fuel, budget, engine, gs, ts, count, body, fs, cells, m,
    {==}, {==},
    Equal.trans(W.Wasm.Made, W.Wasm.instantiate(bytes, engine, gs), memory(cells, engine, gs, base),
      stage(ok, fit, pages(cells), engine, gs, m, base),
      prepare(bytes, engine, gs, ts, count, body, fs, cells, read, valid), stages(ok, cells, engine, gs, base)),
    Equal.trans(W.Wasm.Made, W.Wasm.instantiate(Link.main(bytes), engine, gs), memory(cells, engine, gs, L.install(base)),
      stage(ok, fit, pages(cells), engine, gs, m, L.install(base)), loaded, stages(ok, cells, engine, gs, L.install(base))),
    next)


def run(+bytes: List<&2, Word(8n)>, +input: List<&2, Word(8n)>, +fuel: Nat, +engine: U32, +gs: List<&2, Bool>,
  +ts: List<&2, W.Wasm.Type>, +count: Nat, +body: List<&2, W.Wasm.Instr>, +fs: List<&2, W.Wasm.Func>,
  +cells: List<&2, C.Cir.Cell>,
  +size: {Nat.is_lt(List.length(&2, C.Cir.Cell, cells), U32.to_nat(67108864)) == True{} : Bool},
  read: {W.Wasm.decode.module(bytes) == Some{module(ts, count, body, fs, cells)} : Maybe<&2, W.Wasm.Module>},
  valid: {W.Wasm.valid.module(module(ts, count, body, fs, cells)) == True{} : Bool},
  loaded: {W.Wasm.instantiate(Link.main(bytes), engine, gs) ==
    memory(cells, engine, gs, L.install(module(ts, count, body, fs, cells))) : W.Wasm.Made},
  ended: {More.done(outcome(Link.main(bytes), input, fuel, engine, gs)) == True{} : Bool}) ->
  same(bytes, input, fuel, engine, gs):
  shared(bytes, input, fuel, fuel, engine, gs, ts, count, body, fs, cells, read, valid, loaded,
    +n => len => room => old => linked =>
      sized(input, n, len, fuel, ts, count, body, fs, cells, bytes, engine, gs, IN.B0(cells),
        Z.H.W(32n), {==}, size, room, old, linked, ended))

# Completion from the original run needs only the fixed dispatch and
# output budget. Both runs see the same input and engine answers.
def sized.finish(+input: List<&2, Word(8n)>, +n: U32, +size: {W.Wasm.length32(input) == Some{n} : Maybe<&2, U32>},
  +fuel: Nat, +ts: List<&2, W.Wasm.Type>, +count: Nat, +body: List<&2, W.Wasm.Instr>, +fs: List<&2, W.Wasm.Func>,
  +cells: List<&2, C.Cir.Cell>, +bytes: List<&2, Word(8n)>, +engine: U32, +gs: List<&2, Bool>, +m: W.Wasm.Bytes,
  +w: Nat, +hw: {w == Z.H.W(32n) : Nat},
  +small: {Nat.is_lt(List.length(&2, C.Cir.Cell, cells), U32.to_nat(67108864)) == True{} : Bool},
  +room: {U32.is_le(pages(cells), engine) == True{} : Bool},
  +old: {W.Wasm.instantiate(bytes, engine, gs) ==
    W.Wasm.Made.instance{W.Wasm.Instance{module(ts, count, body, fs, cells), initial(cells, engine, gs, m)}} : W.Wasm.Made},
  loaded: {W.Wasm.instantiate(Link.main(bytes), engine, gs) ==
    W.Wasm.Made.instance{W.Wasm.Instance{L.install(module(ts, count, body, fs, cells)), initial(cells, engine, gs, m)}} : W.Wasm.Made},
  ended: {More.done(outcome(bytes, input, fuel, engine, gs)) == True{} : Bool}) ->
  compare(bytes, input, fuel, Finish.extra(fuel), engine, gs):
  +ac = C.Cir.alloc(key(cells))
  +ab = R.body(ac)
  +base = module(ts, count, body, fs, cells)
  +mem = initial(cells, engine, gs, m)
  +budget = Finish.extra(fuel)
  +orig = outcome(bytes, input, fuel, engine, gs)
  +actual = outcome(Link.main(bytes), input, budget, engine, gs)
  +first = B.made(fuel, base, mem, input)
  +next = B.made(budget, L.install(base), mem, input)
  +eq = instance(fuel, bytes, input, engine, gs, base, mem, old)
  %Equal.sym(W.Wasm.Outcome, orig, first, eq) : agrees(_, actual, input)
  %Equal.sym(W.Wasm.Outcome, actual, next,
    instance(budget, Link.main(bytes), input, engine, gs, L.install(base), mem, loaded)) : agrees(first, _, input)
  Finish.run(input, n, size, fuel, ts, 3n, ab, count, body, fs, limits(cells), segment(cells), mem,
    w, hw, safe(budget, H.types(ts), H.table(ac, count, body, fs), cells, n, engine, gs, m, w, hw, small, room),
    (%eq : {More.done(_) == True{} : Bool}; ended))

def finish(+bytes: List<&2, Word(8n)>, +input: List<&2, Word(8n)>, +fuel: Nat, +engine: U32, +gs: List<&2, Bool>,
  +ts: List<&2, W.Wasm.Type>, +count: Nat, +body: List<&2, W.Wasm.Instr>, +fs: List<&2, W.Wasm.Func>,
  +cells: List<&2, C.Cir.Cell>,
  +size: {Nat.is_lt(List.length(&2, C.Cir.Cell, cells), U32.to_nat(67108864)) == True{} : Bool},
  read: {W.Wasm.decode.module(bytes) == Some{module(ts, count, body, fs, cells)} : Maybe<&2, W.Wasm.Module>},
  valid: {W.Wasm.valid.module(module(ts, count, body, fs, cells)) == True{} : Bool},
  loaded: {W.Wasm.instantiate(Link.main(bytes), engine, gs) ==
    memory(cells, engine, gs, L.install(module(ts, count, body, fs, cells))) : W.Wasm.Made},
  ended: {More.done(outcome(bytes, input, fuel, engine, gs)) == True{} : Bool}) ->
  compare(bytes, input, fuel, Finish.extra(fuel), engine, gs):
  shared(bytes, input, fuel, Finish.extra(fuel), engine, gs, ts, count, body, fs, cells, read, valid, loaded,
    +n => len => room => old => linked =>
      sized.finish(input, n, len, fuel, ts, count, body, fs, cells, bytes, engine, gs, IN.B0(cells),
        Z.H.W(32n), {==}, size, room, old, linked, ended))
