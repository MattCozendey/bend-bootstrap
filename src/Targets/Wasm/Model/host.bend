import Base
import ./impl.bend as W
import ./shared/shared/syntax.bend as Wx
import ./shared/shared/memory.bend as Wm
import ./shared/exec.bend as Ex
import ../../Pair/Model/host.bend as P
import ../../shared/outcome.bend as Oc
import ../../shared/target.bend as T
import ../../../Shared/shared.bend as Sd

type Wasm.Resident is Data:
  Wasm.Resident.new{w: T.Bytes(), d: W.Wasm.Engine}
  Wasm.Resident.live{x: W.Wasm.Instance}
  Wasm.Resident.closed{o: Oc.Outcome}

def Wasm.resident(w: T.Bytes(), d: W.Wasm.Engine) -> Wasm.Resident:
  Wasm.Resident.new{w, d}

def Wasm.closed(+o: Oc.Outcome) -> P.Pulse<Wasm.Resident>:
  P.Pulse.end{Wasm.Resident.closed{o}, o}

def Wasm.answered(t: W.Wasm.Turn) -> P.Pulse<Wasm.Resident>:
  match t:
    case W.Wasm.Turn.effect{req, x, _}: P.Pulse.reply{Wasm.Resident.live{x}, req}
    case other: Wasm.closed(W.Wasm.run_session.turn(Nil{}, other))

def Wasm.unmapped(effect: T.Bytes(), fx: W.Wasm.Instance, m: Maybe<&2, Wm.Wasm.Mem>) -> P.Pulse<Wasm.Resident>:
  match fx m:
    case W.Wasm.Instance{+code, store, calls} Some{mem}:
      P.Pulse.reply{Wasm.Resident.live{W.Wasm.Instance{code,
        Ex.Wasm.Store.with_mem(store, Maybe.default(&2, U32, W.Wasm.host.index(code), 0), mem), calls}},
        effect}
    case _ _: Wasm.closed(Oc.Outcome.unsupported{})

def Wasm.unmap(t: W.Wasm.Turn, a: U32, zeros: T.Bytes()) -> P.Pulse<Wasm.Resident>:
  match t:
    case W.Wasm.Turn.effect{q, +x, _}:
      Wasm.unmapped(q, x, Maybe.bind(&2, Wm.Wasm.Mem, Wm.Wasm.Mem, W.Wasm.run.mem(x),
        m => Wm.Wasm.Mem.write(m, Ex.Wasm.w64(a), zeros)))
    case other: Wasm.answered(other)

# The whole direct input remains read-only, control bytes included.
type Wasm.Window is Data:
  Wasm.Window{memory: U32, wide: Bool, first: Nat, end: Nat, live: P.Live}

def Wasm.window(live: P.Live, index: U32, +a: U32, n: U32, m: Wm.Wasm.Mem) -> Wasm.Window:
  match m:
    case Wm.Wasm.Mem{wide, _, _, _}:
      Wasm.Window{index, wide, U32.to_nat(a), Nat.add(U32.to_nat(a), U32.to_nat(n)), live}

def Wasm.allows(w: Wasm.Window, m: U32, +a: Nat, +n: Nat) -> Bool:
  match w:
    case Wasm.Window{x, _, lo, hi, live}:
      Bool.not(U32.is_eq(x, m)) || (P.Live.safe(live, a, n) &&
        (Nat.is_eq(n, 0n) || Nat.is_le(Nat.add(a, n), lo) || Nat.is_le(hi, a)))

def Wasm.width(bits: Maybe<&2, Nat>, v: Wx.Wasm.Value) -> Nat:
  match bits v:
    case Some{8n} _: 1n
    case Some{16n} _: 2n
    case Some{32n} _: 4n
    case Some{_} _: 8n
    case None{} Wx.Wasm.Value.i32{_}: 4n
    case None{} Wx.Wasm.Value.f32{_}: 4n
    case None{} Wx.Wasm.Value.v128{_}: 16n
    case _ _: 8n

def Wasm.offset(w: Wasm.Window, a: Wx.Wasm.Value, kind: Nat, offset: Word(64n)) -> Nat:
  match w a kind:
    case Wasm.Window{_, False{}, _, _, _} Wx.Wasm.Value.i32{_} 1n+k: U32.to_nat(Ex.Wasm.u32(offset))
    case _ _ _: Word.to_nat(64n, offset)

def Wasm.store(+w: Wasm.Window, ma: Wx.Wasm.Memarg, +bits: Maybe<&2, Nat>, stack: List<&2, Wx.Wasm.Value>) -> Bool:
  match ma stack:
    case Wx.Wasm.Memarg{m, _, offset} Con{+v, Con{+x, _}}:
      Wasm.allows(w, m, Nat.add(Word.to_nat(64n, Ex.Wasm.addr(x)),
        Wasm.offset(w, x, Ex.Wasm.store.kind(bits, v), offset)), Wasm.width(bits, v))
    case _ _: False{}

def Wasm.bulk(w: Wasm.Window, m: U32, stack: List<&2, Wx.Wasm.Value>) -> Bool:
  match stack:
    case Con{n, Con{_, Con{d, _}}}:
      Wasm.allows(w, m, Word.to_nat(64n, Ex.Wasm.addr(d)), Word.to_nat(64n, Ex.Wasm.addr(n)))
    case _: False{}

def Wasm.access(w: Wasm.Window, frame: Ex.Wasm.Frame) -> Bool:
  match frame:
    case Ex.Wasm.Frame{Con{Wx.Wasm.Instr.store{_, bits, ma}, _}, _, _, stack, _}: Wasm.store(w, ma, bits, stack)
    case Ex.Wasm.Frame{Con{Wx.Wasm.Instr.vstore{ma}, _}, _, _, stack, _}: Wasm.store(w, ma, None{}, stack)
    case Ex.Wasm.Frame{Con{Wx.Wasm.Instr.vstore_lane{k, ma, _}, _}, _, _, stack, _}:
      Wasm.store(w, ma, Some{k}, stack)
    case Ex.Wasm.Frame{Con{Wx.Wasm.Instr.memory_fill{m}, _}, _, _, stack, _}: Wasm.bulk(w, m, stack)
    case Ex.Wasm.Frame{Con{Wx.Wasm.Instr.memory_copy{m, _}, _}, _, _, stack, _}: Wasm.bulk(w, m, stack)
    case Ex.Wasm.Frame{Con{Wx.Wasm.Instr.memory_init{m, _}, _}, _, _, stack, _}: Wasm.bulk(w, m, stack)
    case _: True{}

# A software failure must follow the engine denying one page on this
# exported memory. An artificial low module maximum is not driver refusal.
def Wasm.denied(m: Maybe<&2, Wm.Wasm.Mem>, lim: Word(64n), grows: List<&2, Bool>) -> Bool:
  match m:
    case Some{Wm.Wasm.Mem{wide, +pages, max, _}}:
      +next = Word.inc(80n, Wm.Wasm.Mem.wide(pages))
      Bool.not(Cmp.is_le(Word.cmp(80n, next, Wm.Wasm.Mem.wide(lim)))) ||
        Bool.not(Cmp.is_le(Word.cmp(80n, next, Wm.Wasm.Mem.grow.limit(wide)))) ||
        (Wm.Wasm.Mem.grow.max(next, max) && Bool.not(Ex.Wasm.grants(grows)))
    case None{}: False{}

def Wasm.last(window: Wasm.Window, fx: Ex.Wasm.Fixed, frame: Ex.Wasm.Frame, +s: Ex.Wasm.Store, prior: Bool) -> Bool:
  match window frame:
    case Wasm.Window{memory, _, _, _, _} Ex.Wasm.Frame{Con{Wx.Wasm.Instr.memory_grow{+m}, _}, _, _, Con{d, _}, _}:
      U32.is_eq(m, memory) && Nat.is_eq(Word.to_nat(64n, Ex.Wasm.addr(d)), 1n) &&
        Wasm.denied(Ex.Wasm.Store.mem(s, m), Ex.Wasm.Fixed.pages(fx), Ex.Wasm.Store.grows(s))
    case _ _: prior

def Wasm.result(+actual: Ex.Wasm.Step, callers: List<&2, Ex.Wasm.Frame>, full: U32, denied: Bool) -> Ex.Wasm.Step:
  match actual callers denied:
    case Ex.Wasm.Step.done{Con{Wx.Wasm.Value.i32{code}, _}, s} Nil{} False{}:
      Bool.pick(Ex.Wasm.Step, U32.is_eq(code, full), Ex.Wasm.Step.trap{s}, actual)
    case _ _ _: actual

type Wasm.Check is Data:
  Wasm.Check{window: Wasm.Window, fixed: Ex.Wasm.Fixed, full: U32}

def Wasm.monitor(ctx: Wasm.Check, prior: Bool, +f: Ex.Wasm.Frame,
  +s: Ex.Wasm.Store, callers: List<&2, Ex.Wasm.Frame>, actual: Ex.Wasm.Step, next: Bool -> Ex.Wasm.Step -> W.Wasm.Call) -> W.Wasm.Call:
  match ctx:
    case Wasm.Check{+w, fx, full}:
      +lost = Wasm.last(w, fx, f, s, prior)
      next(lost)(Bool.pick(Ex.Wasm.Step, Wasm.access(w, f), Wasm.result(actual, callers, full, lost), Ex.Wasm.Step.trap{s}))

def Wasm.function(+window: Wasm.Window, function: Maybe<&2, Wx.Wasm.Func>, fuel: Nat, +fx: Ex.Wasm.Fixed,
  args: List<&2, Wx.Wasm.Value>, +full: U32, store: Ex.Wasm.Store, calls: List<&2, Nat>) -> W.Wasm.Invoked:
  match function:
    case Some{func}:
      W.Wasm.invoked(W.Wasm.call.with(~Wasm.Check, ~Wasm.monitor, Wasm.Check{window, fx, full},
        fuel, fx, 1n, func, args, store, calls), fx)
    case None{}: W.Wasm.Invoked.unsupported{}

def Wasm.alloc(+live: P.Live, export: Maybe<&2, Wx.Wasm.Externidx>, fuel: Nat, +inst: W.Wasm.Instance, n: U32) -> W.Wasm.Invoked:
  match export inst:
    case Some{Wx.Wasm.Externidx.func{i}} W.Wasm.Instance{+fx, s, cs}:
      +index = Maybe.default(&2, U32, W.Wasm.host.index(fx), 0)
      Wasm.function(Maybe.default(&2, Wasm.Window, Maybe.map(&2, Wm.Wasm.Mem, Wasm.Window,
        mem => Wasm.window(live, index, 0, 0, mem), W.Wasm.run.mem(inst)), Wasm.Window{index, False{}, 0n, 0n, live}),
        Ex.Wasm.at(Wx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), i), fuel, fx, [Wx.Wasm.Value.i32{n}], 4294967295, s, cs)
    case _ _: W.Wasm.Invoked.unsupported{}

def Wasm.written(+live: P.Live, m: Maybe<&2, Wm.Wasm.Mem>, export: Maybe<&2, Wx.Wasm.Externidx>, +fuel: Nat,
  inst: W.Wasm.Instance, +a: U32, +n: U32, mapped: Bool) -> W.Wasm.Turn:
  match m export inst:
    case Some{+mem} Some{Wx.Wasm.Externidx.func{i}} W.Wasm.Instance{+fx, s, cs}:
      +index = Maybe.default(&2, U32, W.Wasm.host.index(fx), 0)
      W.Wasm.turn.ran(Wasm.function(Bool.pick(Wasm.Window, mapped, Wasm.window(live, index, a, n, mem),
        Wasm.window(live, index, 0, 0, mem)), Ex.Wasm.at(Wx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), i),
        fuel, fx, [Wx.Wasm.Value.i32{a}, Wx.Wasm.Value.i32{n}], 1, Ex.Wasm.Store.with_mem(s, index, mem), cs), fuel)
    case _ _ _: W.Wasm.Turn.trap{}

def Wasm.project(m: Maybe<&2, Wm.Wasm.Mem>, +a: U32, +n: U32, i: T.Bytes()) -> Maybe<&2, Wm.Wasm.Mem>:
  match m:
    case Some{Wm.Wasm.Mem{False{}, +pages, max, bytes}}:
      Bool.pick(Maybe<&2, Wm.Wasm.Mem>, Ex.Wasm.fits(Ex.Wasm.u32(pages), a, n),
        Some{Wm.Wasm.Mem{False{}, pages, max, Ex.Wasm.write.bytes(i, a, bytes)}}, None{})
    case Some{Wm.Wasm.Mem{True{}, pages, max, bytes}}:
      Wm.Wasm.Mem.write(Wm.Wasm.Mem{True{}, pages, max, bytes}, Ex.Wasm.w64(a), i)
    case None{}: None{}

def Wasm.watch(+live: P.Live, mapped: Bool, full: Bool, +inst: W.Wasm.Instance, f: Nat, +a: U32, +n: U32, i: T.Bytes()) -> W.Wasm.Turn:
  match full inst:
    case True{} _: W.Wasm.Turn.out_of_memory{}
    case False{} W.Wasm.Instance{fx, _, _}:
      Wasm.written(live, Bool.pick(Maybe<&2, Wm.Wasm.Mem>, P.Live.safe(live, U32.to_nat(a), U32.to_nat(n)),
        Wasm.project(W.Wasm.run.mem(inst), a, n, i), None{}), W.Wasm.export(W.Wasm.fixed.exports(fx), W.Wasm.name.run()),
        f, inst, a, n, mapped)

def Wasm.finish(mapped: Bool, t: W.Wasm.Turn, a: U32, bs: T.Bytes()) -> P.Pulse<Wasm.Resident>:
  match mapped:
    case True{}: Wasm.unmap(t, a, P.InputImage.clear(bs))
    case False{}: Wasm.answered(t)

def Wasm.mapped(live: P.Live, +mapped: Bool, +alloc: W.Wasm.Invoked, f: Nat, n: U32, +bs: T.Bytes()) -> P.Pulse<Wasm.Resident>:
  match alloc:
    case W.Wasm.Invoked.values{Con{Wx.Wasm.Value.i32{+a}, _}, inst, used}:
      Wasm.finish(mapped, Wasm.watch(live, mapped, U32.is_eq(a, 4294967295), inst, Nat.sub(f, used), a, n, bs), a, bs)
    case _: Wasm.answered(W.Wasm.turn.alloced(alloc, f, n, bs))

def Wasm.borrow(+live: P.Live, mapped: Bool, len: Maybe<&2, U32>, +f: Nat, +x: W.Wasm.Instance, bs: T.Bytes()) -> P.Pulse<Wasm.Resident>:
  match len x:
    case Some{+n} W.Wasm.Instance{fx, _, _}:
      Wasm.mapped(live, mapped, Wasm.alloc(live, W.Wasm.export(W.Wasm.fixed.exports(fx), W.Wasm.name.alloc()), f, x, n), f, n, bs)
    case None{} _: Wasm.closed(Oc.Outcome.out_of_memory{})

def Wasm.input(live: P.Live, mapped: Bool, f: Nat, x: W.Wasm.Instance, +bs: T.Bytes()) -> P.Pulse<Wasm.Resident>:
  Wasm.borrow(live, mapped, W.Wasm.length32(bs), f, x, bs)

def Wasm.enter(live: P.Live, mapped: Bool, ok: Bool, x: W.Wasm.Instance, f: Nat, bs: T.Bytes()) -> P.Pulse<Wasm.Resident>:
  match ok:
    case True{}: Wasm.input(live, mapped, f, x, bs)
    case False{}: Wasm.closed(Oc.Outcome.unsupported{})

def Wasm.open(live: P.Live, mapped: Bool, made: W.Wasm.Made, f: Nat, bs: T.Bytes()) -> P.Pulse<Wasm.Resident>:
  match made:
    case W.Wasm.Made.instance{+x, used}: Wasm.enter(live, mapped, W.Wasm.run.is_host(x), x, Nat.sub(f, used), bs)
    case other: Wasm.closed(W.Wasm.run_session.made(f, other, bs, Nil{}))

def Wasm.drive(live: P.Live, mapped: Bool, +f: Nat, x: Wasm.Resident, bs: T.Bytes()) -> P.Pulse<Wasm.Resident>:
  match x:
    case Wasm.Resident.new{w, d}: Wasm.open(live, mapped, W.Wasm.instantiate(f, w, d), f, bs)
    case Wasm.Resident.live{inst}: Wasm.input(live, mapped, f, inst, bs)
    case Wasm.Resident.closed{o}: Wasm.closed(o)

def Wasm.checked(ok: Bool, q: T.Bytes(), next: Unit -> Oc.Outcome) -> Oc.Outcome:
  match ok:
    case True{}: W.Wasm.session.cons(q, next(Unit{}))
    case False{}: Oc.Outcome.unsupported{}

# A cached answer is inaccessible before the preceding request matches.
def Wasm.replay(rs: List<&2, T.Bytes()>, saved: List<&2, T.Bytes()>, t: W.Wasm.Turn) -> Oc.Outcome:
  match rs saved t:
    case Con{r, rest} Con{old, more} W.Wasm.Turn.effect{+q, x, left}:
      Wasm.checked(P.Request.same(old, q), q, _ => Wasm.replay(rest, more, W.Wasm.turn(left, x, r)))
    case replies Nil{} other: W.Wasm.run_session.turn(replies, other)
    case replies keep other: P.Request.final(keep, W.Wasm.run_session.turn(replies, other))

def Wasm.retry(ok: Bool, f: Nat, x: W.Wasm.Instance, i: T.Bytes(), rs: List<&2, T.Bytes()>,
  saved: List<&2, T.Bytes()>) -> Oc.Outcome:
  match ok:
    case True{}: Wasm.replay(rs, saved, W.Wasm.turn(f, x, i))
    case False{}: Oc.Outcome.unsupported{}

def Wasm.remake(f: Nat, m: W.Wasm.Made, i: T.Bytes(), rs: List<&2, T.Bytes()>, saved: List<&2, T.Bytes()>) -> Oc.Outcome:
  match m:
    case W.Wasm.Made.instance{+x, used}: Wasm.retry(W.Wasm.run.is_host(x), Nat.sub(f, used), x, i, rs, saved)
    case other: W.Wasm.run_session.made(f, other, i, rs)

def Wasm.restore(+f: Nat, w: T.Bytes(), i: T.Bytes(), rs: List<&2, T.Bytes()>, d: W.Wasm.Engine, saved: List<&2, T.Bytes()>) -> Oc.Outcome:
  Wasm.remake(f, W.Wasm.instantiate(f, w, d), i, rs, saved)

def Wasm.slice(+a: Nat, +n: Nat, m: Wm.Wasm.Mem) -> Maybe<&2, T.Bytes()>:
  match m:
    case Wm.Wasm.Mem{+wide, pages, _, bytes}:
      bound = Nat.mul(65536n, Word.to_nat(80n, Wm.Wasm.Mem.grow.limit(wide)))
      limit = Nat.min(Word.to_nat(80n, Wm.Wasm.Mem.size_bytes(pages)), bound)
      Bool.pick(Unit -> Maybe<&2, T.Bytes()>, Nat.is_le(Nat.add(a, n), limit),
        _ => Some{W.Wasm.mem.read_bytes(n, wide, bytes, Sd.Word.from_nat(64n, a))}, _ => None{})(Unit{})

def Wasm.read(x: Wasm.Resident, a: Nat, n: Nat) -> Maybe<&2, T.Bytes()>:
  match x:
    case Wasm.Resident.live{inst}:
      Maybe.bind(&2, Wm.Wasm.Mem, T.Bytes(), W.Wasm.run.mem(inst), m => Wasm.slice(a, n, m))
    case _: None{}
