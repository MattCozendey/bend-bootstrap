# What a pair needs of its resident WASM machine
# ==============================================
#
# A machine that a run comes to has a shared memory of a size that it can have, and a slice that gives a reply changes no byte that is not safe to write.
# FACTS start.sized, drive.sized, drive.keeps: the forms are in Pair/Model/proofs/facts.bend.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../Pair/Model/host.bend as H
import ../../../Pair/Model/proofs/facts.bend as F
import ../../../Pair/Model/proofs/host.bend as S
import ../../../shared/target.bend as T
import ../../../shared/outcome.bend as Oc
import ../shared/shared/syntax.bend as Sx
import ../shared/shared/memory.bend as Mm
import ../shared/decode.bend as Dc
import ../shared/exec.bend as Ex
import ../shared/valid.bend as Vd
import ../impl.bend as W
import ../host.bend as Wh
import ./keep.bend as Kp
import ./still.bend as St
import ./stores.bend as So
import ./writes.bend as Wr
import ./calls.bend as Ca
import ./guard.bend as Gu
import ./drive.bend as Dr
import ./reads.bend as Re
import ./fresh.bend as Fr

def MU() -> Data:
  Maybe<&2, U32>

def Slice() -> Data:
  Maybe<&2, H.Pulse<Wh.Wasm.Resident>>

# The start function runs without the guard
# -----------------------------------------

# a guard that forbids nothing
def Open(+j: Nat) -> H.Live:
  H.Live{j, Tr.Tree.none{}, Tr.Tree.none{}}

def plain.of(c: W.Wasm.Call, +d: W.Wasm.Call, -ix: U32, -s: Ex.Wasm.Store, h: Gu.Agrees(c, d), n: Gu.Counts(c), g: Ca.Call.to(Open(0n), ix, s, c)) -> Ca.Call.to(Open(0n), ix, s, d):
  match c:
    case W.Wasm.Call.done{_, _, _, 0n}:
      Empty.absurd(Ca.Call.to(Open(0n), ix, s, d), n)
    case W.Wasm.Call.done{_, _, _, 1n+_}:
      %h : Ca.Call.to(Open(0n), ix, s, _)
      g
    case W.Wasm.Call.trap{_, _}:
      %h : Ca.Call.to(Open(0n), ix, s, _)
      Unit{}
    case W.Wasm.Call.exception{_, _}:
      %h : Ca.Call.to(Open(0n), ix, s, _)
      Unit{}
    case W.Wasm.Call.out_of_stack{_, _}:
      %h : Ca.Call.to(Open(0n), ix, s, _)
      Unit{}
    case W.Wasm.Call.not_done{}:
      %h : Ca.Call.to(Open(0n), ix, s, _)
      Unit{}

def plain.wide(+w: Bool, +ix: U32, +func: Sx.Wasm.Func, +fuel: Nat, +fx: Ex.Wasm.Fixed, +q: Nat, +args: Wr.Vs(), +s: Ex.Wasm.Store, +cs: Ca.Cs(), +z: Kp.Sized(Ex.Wasm.Store.mem(s, ix)), +wd: Wr.Wide(w, Ex.Wasm.Store.mem(s, ix))) ->
  Ca.Call.to(Open(0n), ix, s, W.Wasm.call(fuel, fx, q, func, args, s, cs)):
  plain.of(W.Wasm.call.with(~Wh.Wasm.Window, ~Wh.Wasm.monitor, Wh.Wasm.Window{ix, w, 0n, 0n, Open(0n)}, fuel, fx, q, func, args, s, cs), W.Wasm.call(fuel, fx, q, func, args, s, cs), ix, s,
    Gu.with.agrees(func, Wh.Wasm.Window{ix, w, 0n, 0n, Open(0n)}, fuel, fx, q, args, s, cs), Gu.with.counts(func, ix, w, 0n, fuel, fx, q, args, s, cs), Ca.with.keeps(func, fuel, fx, q, args, s, cs, Open(0n), ix, w, 0n, 0n, z, wd))

def plain.mem(m: So.MM(), +ix: U32, +func: Sx.Wasm.Func, +fuel: Nat, +fx: Ex.Wasm.Fixed, +q: Nat, +args: Wr.Vs(), +s: Ex.Wasm.Store, +cs: Ca.Cs(), +z: Kp.Sized(Ex.Wasm.Store.mem(s, ix)), +h: {Ex.Wasm.Store.mem(s, ix) == m : So.MM()}) ->
  Ca.Call.to(Open(0n), ix, s, W.Wasm.call(fuel, fx, q, func, args, s, cs)):
  match m:
    case None{}:
      plain.wide(False{}, ix, func, fuel, fx, q, args, s, cs, z, (%Equal.sym(So.MM(), Ex.Wasm.Store.mem(s, ix), None{}, h) : Wr.Wide(False{}, _); Unit{}))
    case Some{Mm.Wasm.Mem{+w, +p, +x, +b}}:
      plain.wide(w, ix, func, fuel, fx, q, args, s, cs, z, (%Equal.sym(So.MM(), Ex.Wasm.Store.mem(s, ix), Some{Mm.Wasm.Mem{w, p, x, b}}, h) : Wr.Wide(w, _); {==}))

# A new machine
# -------------

# the memory of the index ix, whatever ix is
def Made(+ix: U32, m: W.Wasm.Made) -> Data:
  match m:
    case W.Wasm.Made.instance{W.Wasm.Instance{_, s, _}, _}:
      Kp.Sized(Ex.Wasm.Store.mem(s, ix))
    case _:
      Unit

def made(c: W.Wasm.Call, +ix: U32, +s: Ex.Wasm.Store, +fx: Ex.Wasm.Fixed, h: Ca.Call.to(Open(0n), ix, s, c)) -> Made(ix, W.Wasm.made(c, fx)):
  match c:
    case W.Wasm.Call.done{_, +s2, _, _}:
      Kp.keeps.sized(Open(0n), Ex.Wasm.Store.mem(s, ix), Ex.Wasm.Store.mem(s2, ix), h)
    case W.Wasm.Call.trap{_, _}:
      Unit{}
    case W.Wasm.Call.exception{_, _}:
      Unit{}
    case W.Wasm.Call.out_of_stack{_, _}:
      Unit{}
    case W.Wasm.Call.not_done{}:
      Unit{}

def start.func(f: Maybe<&2, Sx.Wasm.Func>, +ix: U32, +fuel: Nat, +fx: Ex.Wasm.Fixed, +s: Ex.Wasm.Store, +cs: Ca.Cs(), +z: Kp.Sized(Ex.Wasm.Store.mem(s, ix))) -> Made(ix, W.Wasm.instantiate.start(f, fuel, fx, s, cs)):
  match f:
    case None{}:
      Unit{}
    case Some{+func}:
      made(W.Wasm.call(fuel, fx, 0n, func, Nil{}, s, cs), ix, s, fx, plain.mem(Ex.Wasm.Store.mem(s, ix), ix, func, fuel, fx, 0n, Nil{}, s, cs, z, {==}))

def started(st: MU(), +ix: U32, +fuel: Nat, +fx: Ex.Wasm.Fixed, +s: Ex.Wasm.Store, +cs: Ca.Cs(), +z: Kp.Sized(Ex.Wasm.Store.mem(s, ix))) -> Made(ix, W.Wasm.instantiate.started(st, fuel, fx, s, cs)):
  match st:
    case None{}:
      z
    case Some{+x}:
      start.func(Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), x), ix, fuel, fx, s, cs, z)

def stored(r: Fr.MO(), +ix: U32, +fuel: Nat, +fx: Ex.Wasm.Fixed, +st: MU(), +cs: Ca.Cs(), h: Fr.Fine(r)) -> Made(ix, W.Wasm.instantiate.stored(r, fuel, fx, st, cs)):
  match r:
    case None{}:
      Unit{}
    case Some{+s}:
      started(st, ix, fuel, fx, s, cs, Fr.all.at(Ex.Wasm.Store.mems(s), ix, h))

def relaxed(rb: Ex.Wasm.Relaxed & List<&2, Bool>, +ix: U32, +fuel: Nat, +m: Sx.Wasm.Module, +mems: St.MS(), +pages: Word(64n), +grows: List<&2, Bool>, +cs: Ca.Cs(), h: Fr.All(mems)) -> Made(ix, W.Wasm.instantiate.relaxed(rb, fuel, m, mems, pages, grows, cs)):
  (+r, +bits) = rb
  stored(W.Wasm.instantiate.store(m, mems, grows, bits), ix, fuel, Ex.Wasm.Fixed{m, Vd.Wasm.valid.canon(W.Wasm.module.types(m), W.Wasm.module.types(m), Nil{}, 0), pages, r}, W.Wasm.module.start(m), cs, Fr.store.fine(m, mems, grows, bits, h))

def sized.of(ms: Maybe<&2, St.MS()>, rb: Ex.Wasm.Relaxed & List<&2, Bool>, +ix: U32, +fuel: Nat, +m: Sx.Wasm.Module, +pages: Word(64n), +grows: List<&2, Bool>, +cs: Ca.Cs(), h: Fr.Mems(ms)) -> Made(ix, W.Wasm.instantiate.sized(ms, fuel, m, pages, grows, cs, rb)):
  match ms:
    case None{}:
      Unit{}
    case Some{+mems}:
      relaxed(rb, ix, fuel, m, mems, pages, grows, cs, h)

def MemsOf(m: Sx.Wasm.Module) -> List<&2, Sx.Wasm.Memtype>:
  match m:
    case Sx.Wasm.Module{_, _, _, mems, _, _, _, _, _, _}:
      mems

# the part of the validation that speaks of the memories
def valid.mems(m: Sx.Wasm.Module, h: {Vd.Wasm.valid.module(m) == True{} : Bool}) -> {Vd.Wasm.valid.is_mems(MemsOf(m)) == True{} : Bool}:
  match m:
    case Sx.Wasm.Module{+types, +funcs, +tables, +mems, +globals, +tags, +elems, +datas, +start, +exports}:
      +refs = Vd.Wasm.valid.refs.globals(globals, Vd.Wasm.valid.refs.tables(tables, Vd.Wasm.valid.refs.elems(elems, Vd.Wasm.valid.refs.exports(exports))))
      +c = {Vd.Wasm.Ctx{types, Vd.Wasm.valid.canon(types, types, [], 0), Vd.Wasm.valid.funcs(funcs), Vd.Wasm.valid.tables(tables), mems, Vd.Wasm.valid.globals(globals), tags, Vd.Wasm.valid.elems(elems), Vd.Wasm.valid.count(Sx.Wasm.Data, datas), refs, [], []} : Vd.Wasm.Ctx}
      +a0 = {Vd.Wasm.valid.is_types(types, 0) && Vd.Wasm.valid.is_tags(tags, c) && Vd.Wasm.valid.is_globals(globals, c, []) : Bool}
      +a1 = {a0 && Vd.Wasm.valid.is_mems(mems) : Bool}
      +a2 = {a1 && Vd.Wasm.valid.is_tables(tables, Vd.Wasm.Ctx.with_globals(c, [])) : Bool}
      +a3 = {a2 && Vd.Wasm.valid.is_funcs(funcs, c) : Bool}
      +a4 = {a3 && Vd.Wasm.valid.is_datas(datas, c) : Bool}
      +a5 = {a4 && Vd.Wasm.valid.is_elems(elems, c) : Bool}
      +a6 = {a5 && Vd.Wasm.valid.is_start(c, start) : Bool}
      K.and.r(a0, Vd.Wasm.valid.is_mems(mems), K.and.l(a1, Vd.Wasm.valid.is_tables(tables, Vd.Wasm.Ctx.with_globals(c, [])), K.and.l(a2, Vd.Wasm.valid.is_funcs(funcs, c), K.and.l(a3, Vd.Wasm.valid.is_datas(datas, c), K.and.l(a4, Vd.Wasm.valid.is_elems(elems, c), K.and.l(a5, Vd.Wasm.valid.is_start(c, start), K.and.l(a6, Vd.Wasm.valid.is_exports(exports, c), h)))))))

def accepted(ok: Bool, m: Sx.Wasm.Module, +ix: U32, +fuel: Nat, +pages: Word(64n), +grows: List<&2, Bool>, +cs: Ca.Cs(), +bits: List<&2, Bool>, +h: {Vd.Wasm.valid.is_mems(MemsOf(m)) == True{} : Bool}) -> Made(ix, W.Wasm.instantiate.accepted(ok, fuel, m, pages, grows, cs, bits)):
  match ok m:
    case False{} _:
      Unit{}
    case True{} Sx.Wasm.Module{+ts, +fs, +tables, +mems, +globals, +tags, +elems, +datas, +start, +exports}:
      sized.of(W.Wasm.mems(mems, pages), W.Wasm.relaxed(Ex.Wasm.bits(11n, bits)), ix, fuel, Sx.Wasm.Module{ts, fs, tables, mems, globals, tags, elems, datas, start, exports}, pages, grows, cs, Fr.mems(mems, pages, h))

def valid(ok: Bool, d: W.Wasm.Engine, +m: Sx.Wasm.Module, +ix: U32, +fuel: Nat, +h: {Vd.Wasm.valid.module(m) == ok : Bool}) -> Made(ix, W.Wasm.instantiate.valid(ok, fuel, m, d)):
  match ok d:
    case False{} _:
      Unit{}
    case True{} W.Wasm.Engine{+pages, +grows, +a, +cs, +bits}:
      accepted(a, m, ix, fuel, pages, grows, cs, bits, valid.mems(m, h))

def decoded(m: Maybe<&2, Sx.Wasm.Module>, +ix: U32, +fuel: Nat, +d: W.Wasm.Engine) -> Made(ix, W.Wasm.instantiate.decoded(fuel, m, d)):
  match m:
    case None{}:
      Unit{}
    case Some{+x}:
      valid(Vd.Wasm.valid.module(x), d, x, ix, fuel, {==})

# LEMMA
def instantiated(+ix: U32, +fuel: Nat, +w: T.Bytes(), +d: W.Wasm.Engine) -> Made(ix, W.Wasm.instantiate(fuel, w, d)):
  decoded(Dc.Wasm.decode.module(w), ix, fuel, d)

# The machine of a run
# --------------------

# the shared memory of a machine that runs: its index, and a size that it can have
def Resident.sized(x: Wh.Wasm.Resident) -> Data:
  match x:
    case Wh.Wasm.Resident.live{W.Wasm.Instance{+fx, +s, _}}:
      S.Ex(U32, ix => K.P2({W.Wasm.host.index(fx) == Some{ix} : MU()}, Kp.Sized(Ex.Wasm.Store.mem(s, ix))))
    case Wh.Wasm.Resident.new{_, _}:
      Unit
    case Wh.Wasm.Resident.closed{_}:
      Unit

# a reply says so of its machine
def Says(p: Slice()) -> Data:
  match p:
    case Some{H.Pulse.reply{y, _}}:
      Resident.sized(y)
    case _:
      Unit

def said(+live: H.Live, +ix: U32, +fx: Ex.Wasm.Fixed, +s: Ex.Wasm.Store, p: Slice(), +hx: {W.Wasm.host.index(fx) == Some{ix} : MU()}, h: Dr.Reply.to(live, ix, fx, s, p)) -> Says(p):
  match p:
    case None{}:
      Unit{}
    case Some{H.Pulse.end{_, _}}:
      Unit{}
    case Some{H.Pulse.reply{Wh.Wasm.Resident.new{_, _}, _}}:
      Unit{}
    case Some{H.Pulse.reply{Wh.Wasm.Resident.closed{_}, _}}:
      Unit{}
    case Some{H.Pulse.reply{Wh.Wasm.Resident.live{W.Wasm.Instance{+fx2, +s2, _}}, _}}:
      (e, k) = h
      (ix, ((%e : {W.Wasm.host.index(_) == Some{ix} : MU()}; hx), Kp.keeps.sized(live, Ex.Wasm.Store.mem(s, ix), Ex.Wasm.Store.mem(s2, ix), k)))

def index.of(r: MU(), h: {Maybe.is_some(&2, U32, r) == True{} : Bool}) -> S.Ex(U32, ix => {r == Some{ix} : MU()}):
  match r:
    case None{}:
      K.ff(S.Ex(U32, ix => {None{} == Some{ix} : MU()}), h)
    case Some{+x}:
      (x, {==})

# a machine that a host can use has the index of its memory
def index(+fx: Ex.Wasm.Fixed, +s: Ex.Wasm.Store, +cs: Ca.Cs(), h: {W.Wasm.run.is_host(W.Wasm.Instance{fx, s, cs}) == True{} : Bool}) -> S.Ex(U32, ix => {W.Wasm.host.index(fx) == Some{ix} : MU()}):
  +es = W.Wasm.fixed.exports(fx)
  +a = {Maybe.is_some(&2, U32, W.Wasm.host.index(fx)) : Bool}
  +b = {W.Wasm.host.func(fx, W.Wasm.export(es, W.Wasm.name.alloc()), 1n, 1n) : Bool}
  +c = {W.Wasm.host.func(fx, W.Wasm.export(es, W.Wasm.name.run()), 2n, 1n) : Bool}
  index.of(W.Wasm.host.index(fx), K.and.l(a, b, K.and.l(Bool.and(a, b), c, h)))

def entered.at(+live: H.Live, +mapped: Bool, +f: Nat, +i: T.Bytes(), +fx: Ex.Wasm.Fixed, +s: Ex.Wasm.Store, +cs: Ca.Cs(), z: @+ix: U32 -> Kp.Sized(Ex.Wasm.Store.mem(s, ix)), k: S.Ex(U32, ix => {W.Wasm.host.index(fx) == Some{ix} : MU()})) ->
  Says(Wh.Wasm.input(live, mapped, f, W.Wasm.Instance{fx, s, cs}, i)):
  (+ix, +hx) = k
  said(live, ix, fx, s, Wh.Wasm.input(live, mapped, f, W.Wasm.Instance{fx, s, cs}, i), hx, Dr.drive.live(live, ix, fx, s, cs, hx, mapped, f, i, z(ix)))

def entered(ok: Bool, +live: H.Live, +mapped: Bool, +f: Nat, +i: T.Bytes(), +fx: Ex.Wasm.Fixed, +s: Ex.Wasm.Store, +cs: Ca.Cs(), +e: {W.Wasm.run.is_host(W.Wasm.Instance{fx, s, cs}) == ok : Bool}, z: @+ix: U32 -> Kp.Sized(Ex.Wasm.Store.mem(s, ix))) ->
  Says(Wh.Wasm.enter(live, mapped, ok, W.Wasm.Instance{fx, s, cs}, f, i)):
  match ok:
    case True{}:
      entered.at(live, mapped, f, i, fx, s, cs, z, index(fx, s, cs, e))
    case False{}:
      Unit{}

def opened(m: W.Wasm.Made, +live: H.Live, +mapped: Bool, +f: Nat, +i: T.Bytes(), z: @+ix: U32 -> Made(ix, m)) -> Says(Wh.Wasm.open(live, mapped, m, f, i)):
  match m:
    case W.Wasm.Made.instance{W.Wasm.Instance{+fx, +s, +cs}, +used}:
      entered(W.Wasm.run.is_host(W.Wasm.Instance{fx, s, cs}), live, mapped, Nat.sub(f, used), i, fx, s, cs, {==}, z)
    case W.Wasm.Made.unsupported{}:
      Unit{}
    case W.Wasm.Made.refused{}:
      Unit{}
    case W.Wasm.Made.out_of_memory{}:
      Unit{}
    case W.Wasm.Made.trap{}:
      Unit{}
    case W.Wasm.Made.exception{}:
      Unit{}
    case W.Wasm.Made.out_of_stack{}:
      Unit{}
    case W.Wasm.Made.not_done{}:
      Unit{}

def sized.live(+live: H.Live, +mapped: Bool, +f: Nat, +i: T.Bytes(), +fx: Ex.Wasm.Fixed, +s: Ex.Wasm.Store, +cs: Ca.Cs(), hx: S.Ex(U32, ix => K.P2({W.Wasm.host.index(fx) == Some{ix} : MU()}, Kp.Sized(Ex.Wasm.Store.mem(s, ix))))) ->
  Says(Wh.Wasm.input(live, mapped, f, W.Wasm.Instance{fx, s, cs}, i)):
  (+ix, (+e, +z)) = hx
  said(live, ix, fx, s, Wh.Wasm.input(live, mapped, f, W.Wasm.Instance{fx, s, cs}, i), e, Dr.drive.live(live, ix, fx, s, cs, e, mapped, f, i, z))

# LEMMA: each reply comes from a machine that is Sized
def sized.at(x: Wh.Wasm.Resident, +live: H.Live, +mapped: Bool, +f: Nat, +i: T.Bytes(), hx: Resident.sized(x)) -> Says(Wh.Wasm.drive(live, mapped, f, x, i)):
  match x:
    case Wh.Wasm.Resident.new{+w, +d}:
      opened(W.Wasm.instantiate(f, w, d), live, mapped, f, i, +ix => instantiated(ix, f, w, d))
    case Wh.Wasm.Resident.closed{_}:
      Unit{}
    case Wh.Wasm.Resident.live{W.Wasm.Instance{+fx, +s, +cs}}:
      sized.live(live, mapped, f, i, fx, s, cs, hx)

# What a read gives after the slice
# ---------------------------------

def Read(m: So.MM(), +a: Nat, +n: Nat) -> Maybe<&2, T.Bytes()>:
  Maybe.bind(&2, Mm.Wasm.Mem, T.Bytes(), m, y => Wh.Wasm.slice(a, n, y))

def read.keeps(m: So.MM(), m2: So.MM(), +live: H.Live, +a: Nat, +n: Nat, +bs: T.Bytes(), h: Kp.Keeps(live, m, m2), no: Re.Fixed(live, a, n), +e: {Read(m, a, n) == Some{bs} : Maybe<&2, T.Bytes()>}) -> {Read(m2, a, n) == Some{bs} : Maybe<&2, T.Bytes()>}:
  match m m2:
    case None{} None{}:
      e
    case None{} Some{+d}:
      Empty.absurd({Wh.Wasm.slice(a, n, d) == Some{bs} : Maybe<&2, T.Bytes()>}, h)
    case Some{_} None{}:
      Empty.absurd({None{} == Some{bs} : Maybe<&2, T.Bytes()>}, h)
    case Some{+b} Some{+d}:
      Re.slice.keeps(live, b, d, a, n, bs, h, no, e)

def read.both(+live: H.Live, +ix: U32, +fx: Ex.Wasm.Fixed, +s: Ex.Wasm.Store, +cs: Ca.Cs(), +fx2: Ex.Wasm.Fixed, +s2: Ex.Wasm.Store, +cs2: Ca.Cs(), +a: Nat, +n: Nat, +bs: T.Bytes(), +hx: {W.Wasm.host.index(fx) == Some{ix} : MU()}, t: {fx == fx2 : Ex.Wasm.Fixed} & So.To(live, ix, s, s2), no: Re.Fixed(live, a, n),
  +e: {Wh.Wasm.read(Wh.Wasm.Resident.live{W.Wasm.Instance{fx, s, cs}}, a, n) == Some{bs} : Maybe<&2, T.Bytes()>}) -> {Wh.Wasm.read(Wh.Wasm.Resident.live{W.Wasm.Instance{fx2, s2, cs2}}, a, n) == Some{bs} : Maybe<&2, T.Bytes()>}:
  (+ef, k) = t
  %Equal.sym(MU(), W.Wasm.host.index(fx2), Some{ix}, (%ef : {W.Wasm.host.index(_) == Some{ix} : MU()}; hx)) : {Read(Maybe.bind(&2, U32, Mm.Wasm.Mem, _, x => Ex.Wasm.Store.mem(s2, x)), a, n) == Some{bs} : Maybe<&2, T.Bytes()>}
  read.keeps(Ex.Wasm.Store.mem(s, ix), Ex.Wasm.Store.mem(s2, ix), live, a, n, bs, k, no,
    (%hx : {Read(Maybe.bind(&2, U32, Mm.Wasm.Mem, _, x => Ex.Wasm.Store.mem(s, x)), a, n) == Some{bs} : Maybe<&2, T.Bytes()>}; e))

def read.reply(y: Wh.Wasm.Resident, -q: T.Bytes(), +live: H.Live, +ix: U32, +fx: Ex.Wasm.Fixed, +s: Ex.Wasm.Store, +cs: Ca.Cs(), +a: Nat, +n: Nat, +bs: T.Bytes(), +hx: {W.Wasm.host.index(fx) == Some{ix} : MU()}, t: Dr.Reply.to(live, ix, fx, s, Some{H.Pulse.reply{y, q}}), no: Re.Fixed(live, a, n),
  +e: {Wh.Wasm.read(Wh.Wasm.Resident.live{W.Wasm.Instance{fx, s, cs}}, a, n) == Some{bs} : Maybe<&2, T.Bytes()>}) -> {Wh.Wasm.read(y, a, n) == Some{bs} : Maybe<&2, T.Bytes()>}:
  match y:
    case Wh.Wasm.Resident.new{_, _}:
      Empty.absurd({None{} == Some{bs} : Maybe<&2, T.Bytes()>}, t)
    case Wh.Wasm.Resident.closed{_}:
      Empty.absurd({None{} == Some{bs} : Maybe<&2, T.Bytes()>}, t)
    case Wh.Wasm.Resident.live{W.Wasm.Instance{+fx2, +s2, +cs2}}:
      read.both(live, ix, fx, s, cs, fx2, s2, cs2, a, n, bs, hx, t, no, e)

def keeps.live(+live: H.Live, +mapped: Bool, +f: Nat, +i: T.Bytes(), +y: Wh.Wasm.Resident, +q: T.Bytes(), +fx: Ex.Wasm.Fixed, +s: Ex.Wasm.Store, +cs: Ca.Cs(), +a: Nat, +n: Nat, +bs: T.Bytes(), hx: S.Ex(U32, ix => K.P2({W.Wasm.host.index(fx) == Some{ix} : MU()}, Kp.Sized(Ex.Wasm.Store.mem(s, ix)))),
  +h: {Wh.Wasm.input(live, mapped, f, W.Wasm.Instance{fx, s, cs}, i) == Some{H.Pulse.reply{y, q}} : Slice()}, no: Re.Fixed(live, a, n), +e: {Wh.Wasm.read(Wh.Wasm.Resident.live{W.Wasm.Instance{fx, s, cs}}, a, n) == Some{bs} : Maybe<&2, T.Bytes()>}) ->
  {Wh.Wasm.read(y, a, n) == Some{bs} : Maybe<&2, T.Bytes()>}:
  (+ix, (+ei, +z)) = hx
  read.reply(y, q, live, ix, fx, s, cs, a, n, bs, ei, (%h : Dr.Reply.to(live, ix, fx, s, _); Dr.drive.live(live, ix, fx, s, cs, ei, mapped, f, i, z)), no, e)

# LEMMA
def keeps.at(x: Wh.Wasm.Resident, +live: H.Live, +mapped: Bool, +f: Nat, +i: T.Bytes(), +y: Wh.Wasm.Resident, +q: T.Bytes(), +a: Nat, +n: Nat, +bs: T.Bytes(), hx: Resident.sized(x), +h: {Wh.Wasm.drive(live, mapped, f, x, i) == Some{H.Pulse.reply{y, q}} : Slice()}, no: Re.Fixed(live, a, n),
  +e: {Wh.Wasm.read(x, a, n) == Some{bs} : Maybe<&2, T.Bytes()>}) -> {Wh.Wasm.read(y, a, n) == Some{bs} : Maybe<&2, T.Bytes()>}:
  match x:
    case Wh.Wasm.Resident.new{_, _}:
      K.none.some(T.Bytes(), {Wh.Wasm.read(y, a, n) == Some{bs} : Maybe<&2, T.Bytes()>}, bs, e)
    case Wh.Wasm.Resident.closed{_}:
      K.none.some(T.Bytes(), {Wh.Wasm.read(y, a, n) == Some{bs} : Maybe<&2, T.Bytes()>}, bs, e)
    case Wh.Wasm.Resident.live{W.Wasm.Instance{+fx, +s, +cs}}:
      keeps.live(live, mapped, f, i, y, q, fx, s, cs, a, n, bs, hx, h, no, e)

# The facts of the pair
# ---------------------

# what the pair starts a WASM machine from, and the steps of a slice
type Setup is Data:
  Setup{f: Nat, w: T.Bytes(), d: W.Wasm.Engine}

def start(e: Setup, _: Nat) -> Maybe<&2, Wh.Wasm.Resident>:
  match e:
    case Setup{_, w, d}:
      Some{Wh.Wasm.resident(w, d)}

# as the pair calls it (Pair/instances.bend)
def drive(e: Setup, _: Nat, live: H.Live, mapped: Bool, x: Wh.Wasm.Resident, i: T.Bytes()) -> Slice():
  match e:
    case Setup{f, _, _}:
      Wh.Wasm.drive(live, mapped, f, x, i)

def start.is(e: Setup, -k: Nat, +x: Wh.Wasm.Resident, h: {start(e, k) == Some{x} : Maybe<&2, Wh.Wasm.Resident>}) -> Resident.sized(x):
  match e:
    case Setup{_, +w, +d}:
      (%K.some.inj(Wh.Wasm.Resident, Wh.Wasm.Resident.new{w, d}, x, h) : Resident.sized(_); Unit{})

def reply.sized(+p: Slice(), -y: Wh.Wasm.Resident, -q: T.Bytes(), h: Says(p), e: {p == Some{H.Pulse.reply{y, q}} : Slice()}) -> Resident.sized(y):
  (%e : Says(_); h)

def sized.env(e: Setup, -k: Nat, +live: H.Live, +mapped: Bool, +x: Wh.Wasm.Resident, +i: T.Bytes(), hx: Resident.sized(x)) -> Says(drive(e, k, live, mapped, x, i)):
  match e:
    case Setup{+f, _, _}:
      sized.at(x, live, mapped, f, i, hx)

def keeps.env(e: Setup, -k: Nat, +live: H.Live, +mapped: Bool, +x: Wh.Wasm.Resident, +i: T.Bytes(), +y: Wh.Wasm.Resident, +q: T.Bytes(), +a: Nat, +n: Nat, +bs: T.Bytes(), hx: Resident.sized(x), +h: {drive(e, k, live, mapped, x, i) == Some{H.Pulse.reply{y, q}} : Slice()}, no: Re.Fixed(live, a, n),
  +r: {Wh.Wasm.read(x, a, n) == Some{bs} : Maybe<&2, T.Bytes()>}) -> {Wh.Wasm.read(y, a, n) == Some{bs} : Maybe<&2, T.Bytes()>}:
  match e:
    case Setup{+f, _, _}:
      keeps.at(x, live, mapped, f, i, y, q, a, n, bs, hx, h, no, r)

# FACT: the machine at the start is Sized
def start.sized() -> F.Start.sized(Setup, Wh.Wasm.Resident, start, Resident.sized, _ => Unit):
  +e => +k => +x => _ => h => start.is(e, k, x, h)

# FACT: a slice that gives a reply keeps Sized
def drive.sized() -> F.Drive.sized(Setup, Wh.Wasm.Resident, drive, Resident.sized):
  +e => +k => +t => +ps => +w => +x => +i => +y => +q => hx => h => reply.sized(drive(e, k, H.Live{k, t, ps}, w, x, i), y, q, sized.env(e, k, H.Live{k, t, ps}, w, x, i, hx), h)

# FACT: a slice that gives a reply changes no byte that is not safe to write
def drive.keeps() -> F.Drive.keeps(Setup, Wh.Wasm.Resident, Wh.Wasm.read, drive, Resident.sized):
  +e => +k => +t => +ps => +w => +x => +i => +y => +q => +a => +n => +bs => hx => +h => no => +r => keeps.env(e, k, H.Live{k, t, ps}, w, x, i, y, q, a, n, bs, hx, h, no, r)
