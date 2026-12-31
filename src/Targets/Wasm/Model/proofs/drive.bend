# A slice of a WASM machine keeps the bytes that are not safe to write
# ====================================================================
#
# LEMMA drive.live: a slice of a machine that runs, if it gives a reply, gives the machine of the same module, whose shared memory keeps them.
# The slice allocates, writes its input, runs, and with a mapped input writes zeros over it. Each part is a lemma here.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../Pair/Model/host.bend as H
import ../../../shared/outcome.bend as Oc
import ../shared/shared/syntax.bend as Sx
import ../shared/shared/memory.bend as Mm
import ../shared/exec.bend as Ex
import ../impl.bend as W
import ../host.bend as Wh
import ./keep.bend as Kp
import ./stores.bend as So
import ./writes.bend as Wr
import ./calls.bend as Ca
import ./input.bend as Ip

def MU() -> Data:
  Maybe<&2, U32>

# what a write leaves, and that its size is one that a memory can have
def keeps.both(-live: H.Live, m: So.MM(), m2: So.MM(), h: Kp.Keeps(live, m, m2)) -> Kp.Sized(m2) & Kp.Keeps(live, m, m2):
  match m m2:
    case None{} None{}:
      (Unit{}, Unit{})
    case Some{Mm.Wasm.Mem{+w, +p, _, +b}} Some{Mm.Wasm.Mem{+w2, +p2, _, +b2}}:
      ((+e, (+l, +c)), same) = h
      ((%e : Kp.Capped(Kp.Bits(_), p2); c), ((e, (l, c)), same))
    case None{} Some{+x}:
      Empty.absurd(Kp.Mem.sized(x) & Empty, h)
    case Some{_} None{}:
      (Unit{}, h)

# What a part of a slice gives
# ----------------------------

def Turn.to(+live: H.Live, +ix: U32, +fx: Ex.Wasm.Fixed, +s: Ex.Wasm.Store, t: Maybe<&2, W.Wasm.Turn>) -> Type:
  match t:
    case Some{W.Wasm.Turn.effect{_, W.Wasm.Instance{fx2, s2, _}, _}}:
      {fx == fx2 : Ex.Wasm.Fixed} & So.To(live, ix, s, s2)
    case _:
      Unit

# a reply comes from a machine that runs
def Reply.to(+live: H.Live, +ix: U32, +fx: Ex.Wasm.Fixed, +s: Ex.Wasm.Store, r: Maybe<&2, H.Pulse<Wh.Wasm.Resident>>) -> Type:
  match r:
    case Some{H.Pulse.reply{Wh.Wasm.Resident.live{W.Wasm.Instance{fx2, s2, _}}, _}}:
      {fx == fx2 : Ex.Wasm.Fixed} & So.To(live, ix, s, s2)
    case Some{H.Pulse.reply{Wh.Wasm.Resident.new{_, _}, _}}:
      Empty
    case Some{H.Pulse.reply{Wh.Wasm.Resident.closed{_}, _}}:
      Empty
    case _:
      Unit

def out.effect(r: W.Wasm.Outcome, -live: H.Live, -ix: U32, -fx: Ex.Wasm.Fixed, -s: Ex.Wasm.Store, +fx2: Ex.Wasm.Fixed, +s2: Ex.Wasm.Store, -cs: Ca.Cs(), -left: Nat, h: {fx == fx2 : Ex.Wasm.Fixed} & So.To(live, ix, s, s2)) ->
  Turn.to(live, ix, fx, s, Some{W.Wasm.turn.out_effect(r, W.Wasm.Instance{fx2, s2, cs}, left)}):
  match r:
    case W.Wasm.Outcome.result{_}:
      h
    case W.Wasm.Outcome.out_of_memory{}:
      Unit{}
    case W.Wasm.Outcome.out_of_stack{}:
      Unit{}
    case W.Wasm.Outcome.refused{}:
      Unit{}
    case W.Wasm.Outcome.no_result{}:
      Unit{}
    case W.Wasm.Outcome.unsupported{}:
      Unit{}
    case W.Wasm.Outcome.trap{}:
      Unit{}
    case W.Wasm.Outcome.not_done{}:
      Unit{}

def out.halt(r: W.Wasm.Outcome, -live: H.Live, -ix: U32, -fx: Ex.Wasm.Fixed, -s: Ex.Wasm.Store) -> Turn.to(live, ix, fx, s, Some{W.Wasm.turn.out_halt(r)}):
  match r:
    case W.Wasm.Outcome.result{_}:
      Unit{}
    case W.Wasm.Outcome.out_of_memory{}:
      Unit{}
    case W.Wasm.Outcome.out_of_stack{}:
      Unit{}
    case W.Wasm.Outcome.refused{}:
      Unit{}
    case W.Wasm.Outcome.no_result{}:
      Unit{}
    case W.Wasm.Outcome.unsupported{}:
      Unit{}
    case W.Wasm.Outcome.trap{}:
      Unit{}
    case W.Wasm.Outcome.not_done{}:
      Unit{}

def status(zero: Bool, one: Bool, two: Bool, three: Bool, -live: H.Live, -ix: U32, -fx: Ex.Wasm.Fixed, -s: Ex.Wasm.Store, +fx2: Ex.Wasm.Fixed, +s2: Ex.Wasm.Store, +cs: Ca.Cs(), -left: Nat, h: {fx == fx2 : Ex.Wasm.Fixed} & So.To(live, ix, s, s2)) ->
  Turn.to(live, ix, fx, s, Some{W.Wasm.turn.status(zero, one, two, three, W.Wasm.Instance{fx2, s2, cs}, left)}):
  match zero one two three:
    case True{} _ _ _:
      out.halt(W.Wasm.run.output(W.Wasm.run.mem(W.Wasm.Instance{fx2, s2, cs})), live, ix, fx, s)
    case False{} True{} _ _:
      Unit{}
    case False{} False{} True{} _:
      Unit{}
    case False{} False{} False{} True{}:
      out.effect(W.Wasm.run.output(W.Wasm.run.mem(W.Wasm.Instance{fx2, s2, cs})), live, ix, fx, s, fx2, s2, cs, left, h)
    case False{} False{} False{} False{}:
      Unit{}

# the end of run, as a turn
def turn.ran(r: Maybe<&2, W.Wasm.Invoked>, -live: H.Live, -ix: U32, -fx: Ex.Wasm.Fixed, -s: Ex.Wasm.Store, +fuel: Nat, h: Ca.Ran.to(live, ix, fx, s, r)) ->
  Turn.to(live, ix, fx, s, Maybe.map(&2, W.Wasm.Invoked, W.Wasm.Turn, x => W.Wasm.turn.ran(x, fuel), r)):
  match r:
    case None{}:
      Unit{}
    case Some{W.Wasm.Invoked.values{Con{Sx.Wasm.Value.i32{+v}, _}, W.Wasm.Instance{+fx2, +s2, +cs}, +used}}:
      status(U32.is_eq(v, 0), U32.is_eq(v, 1), U32.is_eq(v, 2), U32.is_eq(v, 3), live, ix, fx, s, fx2, s2, cs, Nat.sub(fuel, used), h)
    case Some{W.Wasm.Invoked.values{Nil{}, W.Wasm.Instance{_, _, _}, _}}:
      Unit{}
    case Some{W.Wasm.Invoked.values{Con{Sx.Wasm.Value.i64{_}, _}, W.Wasm.Instance{_, _, _}, _}}:
      Unit{}
    case Some{W.Wasm.Invoked.values{Con{Sx.Wasm.Value.f32{_}, _}, W.Wasm.Instance{_, _, _}, _}}:
      Unit{}
    case Some{W.Wasm.Invoked.values{Con{Sx.Wasm.Value.f64{_}, _}, W.Wasm.Instance{_, _, _}, _}}:
      Unit{}
    case Some{W.Wasm.Invoked.values{Con{Sx.Wasm.Value.v128{_}, _}, W.Wasm.Instance{_, _, _}, _}}:
      Unit{}
    case Some{W.Wasm.Invoked.values{Con{Sx.Wasm.Value.null{_}, _}, W.Wasm.Instance{_, _, _}, _}}:
      Unit{}
    case Some{W.Wasm.Invoked.values{Con{Sx.Wasm.Value.func{_}, _}, W.Wasm.Instance{_, _, _}, _}}:
      Unit{}
    case Some{W.Wasm.Invoked.values{Con{Sx.Wasm.Value.exn{_}, _}, W.Wasm.Instance{_, _, _}, _}}:
      Unit{}
    case Some{W.Wasm.Invoked.values{Con{Sx.Wasm.Value.extern{_}, _}, W.Wasm.Instance{_, _, _}, _}}:
      Unit{}
    case Some{W.Wasm.Invoked.trap{_}}:
      Unit{}
    case Some{W.Wasm.Invoked.exception{_}}:
      Unit{}
    case Some{W.Wasm.Invoked.out_of_stack{_}}:
      Unit{}
    case Some{W.Wasm.Invoked.not_done{}}:
      Unit{}
    case Some{W.Wasm.Invoked.unsupported{}}:
      Unit{}

# Alloc and run
# -------------

def ran.trans(r: Maybe<&2, W.Wasm.Invoked>, -live: H.Live, +ix: U32, -fx: Ex.Wasm.Fixed, +s: Ex.Wasm.Store, +s1: Ex.Wasm.Store, f: So.To(live, ix, s, s1), g: Ca.Ran.to(live, ix, fx, s1, r)) -> Ca.Ran.to(live, ix, fx, s, r):
  match r:
    case None{}:
      Unit{}
    case Some{W.Wasm.Invoked.values{_, W.Wasm.Instance{+fx2, +s2, _}, _}}:
      (e, h) = g
      (e, Kp.keeps.trans(live, Ex.Wasm.Store.mem(s, ix), Ex.Wasm.Store.mem(s1, ix), Ex.Wasm.Store.mem(s2, ix), f, h))
    case Some{W.Wasm.Invoked.trap{_}}:
      Unit{}
    case Some{W.Wasm.Invoked.exception{_}}:
      Unit{}
    case Some{W.Wasm.Invoked.out_of_stack{_}}:
      Unit{}
    case Some{W.Wasm.Invoked.not_done{}}:
      Unit{}
    case Some{W.Wasm.Invoked.unsupported{}}:
      Unit{}

def alloc.mem(m: So.MM(), +live: H.Live, +ix: U32, +fx: Ex.Wasm.Fixed, +s: Ex.Wasm.Store, +cs: Ca.Cs(), +i: U32, +fuel: Nat, +n: U32, +z: Kp.Sized(Ex.Wasm.Store.mem(s, ix)), +h: {Ex.Wasm.Store.mem(s, ix) == m : So.MM()}) ->
  Ca.Ran.to(live, ix, fx, s, Wh.Wasm.function(Maybe.default(&2, Wh.Wasm.Window, Maybe.map(&2, Mm.Wasm.Mem, Wh.Wasm.Window, y => Wh.Wasm.window(live, ix, 0, 0, y), m), Wh.Wasm.Window{ix, False{}, 0n, 0n, live}), Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), i), fuel, fx, [Sx.Wasm.Value.i32{n}], s, cs)):
  match m:
    case None{}:
      Ca.function.keeps(Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), i), fuel, fx, [Sx.Wasm.Value.i32{n}], s, cs, live, ix, False{}, 0n, 0n, z, (%Equal.sym(So.MM(), Ex.Wasm.Store.mem(s, ix), None{}, h) : Wr.Wide(False{}, _); Unit{}))
    case Some{Mm.Wasm.Mem{+w, +p, +x, +b}}:
      Ca.function.keeps(Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), i), fuel, fx, [Sx.Wasm.Value.i32{n}], s, cs, live, ix, w, U32.to_nat(0), Nat.add(U32.to_nat(0), U32.to_nat(0)), z,
        (%Equal.sym(So.MM(), Ex.Wasm.Store.mem(s, ix), Some{Mm.Wasm.Mem{w, p, x, b}}, h) : Wr.Wide(w, _); {==}))

def alloc(x: Maybe<&2, Sx.Wasm.Externidx>, +live: H.Live, +ix: U32, +fx: Ex.Wasm.Fixed, +hx: {W.Wasm.host.index(fx) == Some{ix} : MU()}, +s: Ex.Wasm.Store, +cs: Ca.Cs(), +fuel: Nat, +n: U32, +z: Kp.Sized(Ex.Wasm.Store.mem(s, ix))) ->
  Ca.Ran.to(live, ix, fx, s, Wh.Wasm.alloc(live, x, fuel, W.Wasm.Instance{fx, s, cs}, n)):
  match x:
    case Some{Sx.Wasm.Externidx.func{+i}}:
      %Equal.sym(MU(), W.Wasm.host.index(fx), Some{ix}, hx) : Ca.Ran.to(live, ix, fx, s, Wh.Wasm.function(Maybe.default(&2, Wh.Wasm.Window, Maybe.map(&2, Mm.Wasm.Mem, Wh.Wasm.Window, y => Wh.Wasm.window(live, Maybe.default(&2, U32, _, 0), 0, 0, y), Maybe.bind(&2, U32, Mm.Wasm.Mem, _, k => Ex.Wasm.Store.mem(s, k))), Wh.Wasm.Window{Maybe.default(&2, U32, _, 0), False{}, 0n, 0n, live}), Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), i), fuel, fx, [Sx.Wasm.Value.i32{n}], s, cs))
      alloc.mem(Ex.Wasm.Store.mem(s, ix), live, ix, fx, s, cs, i, fuel, n, z, {==})
    case None{}:
      Unit{}
    case Some{Sx.Wasm.Externidx.table{_}}:
      Unit{}
    case Some{Sx.Wasm.Externidx.memory{_}}:
      Unit{}
    case Some{Sx.Wasm.Externidx.global{_}}:
      Unit{}
    case Some{Sx.Wasm.Externidx.tag{_}}:
      Unit{}

# the store s1 has the memory with the input. mapped: the guard keeps the input, too
def run.mapped(mapped: Bool, +live: H.Live, +ix: U32, +fx: Ex.Wasm.Fixed, +s1: Ex.Wasm.Store, +cs: Ca.Cs(), +i: U32, +fuel: Nat, +a: U32, +n: U32, +w: Bool, +p: Word(64n), +x: Maybe<&2, Word(64n)>, +b: Mm.Wasm.Bytes(), +z: Kp.Sized(Ex.Wasm.Store.mem(s1, ix)), +wd: Wr.Wide(w, Ex.Wasm.Store.mem(s1, ix))) ->
  Ca.Ran.to(live, ix, fx, s1, Wh.Wasm.function(Bool.pick(Wh.Wasm.Window, mapped, Wh.Wasm.window(live, ix, a, n, Mm.Wasm.Mem{w, p, x, b}), Wh.Wasm.window(live, ix, 0, 0, Mm.Wasm.Mem{w, p, x, b})), Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), i), fuel, fx, [Sx.Wasm.Value.i32{a}, Sx.Wasm.Value.i32{n}], s1, cs)):
  match mapped:
    case True{}:
      Ca.function.keeps(Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), i), fuel, fx, [Sx.Wasm.Value.i32{a}, Sx.Wasm.Value.i32{n}], s1, cs, live, ix, w, U32.to_nat(a), Nat.add(U32.to_nat(a), U32.to_nat(n)), z, wd)
    case False{}:
      Ca.function.keeps(Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), i), fuel, fx, [Sx.Wasm.Value.i32{a}, Sx.Wasm.Value.i32{n}], s1, cs, live, ix, w, U32.to_nat(0), Nat.add(U32.to_nat(0), U32.to_nat(0)), z, wd)

def run.input(+live: H.Live, +ix: U32, +fx: Ex.Wasm.Fixed, +s: Ex.Wasm.Store, +cs: Ca.Cs(), +i: U32, +fuel: Nat, +a: U32, +n: U32, +mapped: Bool, +m0: Mm.Wasm.Mem, +w: Bool, +p: Word(64n), +x: Maybe<&2, Word(64n)>, +b: Mm.Wasm.Bytes(), +h0: {Ex.Wasm.Store.mem(s, ix) == Some{m0} : So.MM()},
  k: Kp.Sized(Ex.Wasm.Store.mem(Ex.Wasm.Store.with_mem(s, ix, Mm.Wasm.Mem{w, p, x, b}), ix)) & So.To(live, ix, s, Ex.Wasm.Store.with_mem(s, ix, Mm.Wasm.Mem{w, p, x, b}))) ->
  Ca.Ran.to(live, ix, fx, s, Wh.Wasm.function(Bool.pick(Wh.Wasm.Window, mapped, Wh.Wasm.window(live, ix, a, n, Mm.Wasm.Mem{w, p, x, b}), Wh.Wasm.window(live, ix, 0, 0, Mm.Wasm.Mem{w, p, x, b})), Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), i), fuel, fx, [Sx.Wasm.Value.i32{a}, Sx.Wasm.Value.i32{n}], Ex.Wasm.Store.with_mem(s, ix, Mm.Wasm.Mem{w, p, x, b}), cs)):
  (+z, h) = k
  ran.trans(Wh.Wasm.function(Bool.pick(Wh.Wasm.Window, mapped, Wh.Wasm.window(live, ix, a, n, Mm.Wasm.Mem{w, p, x, b}), Wh.Wasm.window(live, ix, 0, 0, Mm.Wasm.Mem{w, p, x, b})), Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), i), fuel, fx, [Sx.Wasm.Value.i32{a}, Sx.Wasm.Value.i32{n}], Ex.Wasm.Store.with_mem(s, ix, Mm.Wasm.Mem{w, p, x, b}), cs), live, ix, fx, s, Ex.Wasm.Store.with_mem(s, ix, Mm.Wasm.Mem{w, p, x, b}), h,
    run.mapped(mapped, live, ix, fx, Ex.Wasm.Store.with_mem(s, ix, Mm.Wasm.Mem{w, p, x, b}), cs, i, fuel, a, n, w, p, x, b, z, (%Equal.sym(So.MM(), Ex.Wasm.Store.mem(Ex.Wasm.Store.with_mem(s, ix, Mm.Wasm.Mem{w, p, x, b}), ix), Some{Mm.Wasm.Mem{w, p, x, b}}, So.mem.same(s, ix, m0, Mm.Wasm.Mem{w, p, x, b}, h0)) : Wr.Wide(w, _); {==})))

def written(m: So.MM(), x0: Maybe<&2, Sx.Wasm.Externidx>, +live: H.Live, +ix: U32, +fx: Ex.Wasm.Fixed, +hx: {W.Wasm.host.index(fx) == Some{ix} : MU()}, +s: Ex.Wasm.Store, +cs: Ca.Cs(), +fuel: Nat, +a: U32, +n: U32, +mapped: Bool, +m0: Mm.Wasm.Mem, +z: Kp.Sized(Ex.Wasm.Store.mem(s, ix)),
  +h0: {Ex.Wasm.Store.mem(s, ix) == Some{m0} : So.MM()}, h: Kp.Made(live, m0, m)) -> Turn.to(live, ix, fx, s, Wh.Wasm.written(live, m, x0, fuel, W.Wasm.Instance{fx, s, cs}, a, n, mapped)):
  match m x0:
    case None{} _:
      Unit{}
    case Some{Mm.Wasm.Mem{+w, +p, +x, +b}} Some{Sx.Wasm.Externidx.func{+i}}:
      %Equal.sym(MU(), W.Wasm.host.index(fx), Some{ix}, hx) : Turn.to(live, ix, fx, s, Maybe.map(&2, W.Wasm.Invoked, W.Wasm.Turn, r => W.Wasm.turn.ran(r, fuel), Wh.Wasm.function(Bool.pick(Wh.Wasm.Window, mapped, Wh.Wasm.window(live, Maybe.default(&2, U32, _, 0), a, n, Mm.Wasm.Mem{w, p, x, b}), Wh.Wasm.window(live, Maybe.default(&2, U32, _, 0), 0, 0, Mm.Wasm.Mem{w, p, x, b})), Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), i), fuel, fx, [Sx.Wasm.Value.i32{a}, Sx.Wasm.Value.i32{n}], Ex.Wasm.Store.with_mem(s, Maybe.default(&2, U32, _, 0), Mm.Wasm.Mem{w, p, x, b}), cs)))
      turn.ran(Wh.Wasm.function(Bool.pick(Wh.Wasm.Window, mapped, Wh.Wasm.window(live, ix, a, n, Mm.Wasm.Mem{w, p, x, b}), Wh.Wasm.window(live, ix, 0, 0, Mm.Wasm.Mem{w, p, x, b})), Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), i), fuel, fx, [Sx.Wasm.Value.i32{a}, Sx.Wasm.Value.i32{n}], Ex.Wasm.Store.with_mem(s, ix, Mm.Wasm.Mem{w, p, x, b}), cs), live, ix, fx, s, fuel,
        run.input(live, ix, fx, s, cs, i, fuel, a, n, mapped, m0, w, p, x, b, h0,
          keeps.both(live, Ex.Wasm.Store.mem(s, ix), Ex.Wasm.Store.mem(Ex.Wasm.Store.with_mem(s, ix, Mm.Wasm.Mem{w, p, x, b}), ix), So.with(live, ix, s, ix, m0, Mm.Wasm.Mem{w, p, x, b}, z, h0, _ => h))))
    case Some{Mm.Wasm.Mem{_, _, _, _}} None{}:
      Unit{}
    case Some{Mm.Wasm.Mem{_, _, _, _}} Some{Sx.Wasm.Externidx.table{_}}:
      Unit{}
    case Some{Mm.Wasm.Mem{_, _, _, _}} Some{Sx.Wasm.Externidx.memory{_}}:
      Unit{}
    case Some{Mm.Wasm.Mem{_, _, _, _}} Some{Sx.Wasm.Externidx.global{_}}:
      Unit{}
    case Some{Mm.Wasm.Mem{_, _, _, _}} Some{Sx.Wasm.Externidx.tag{_}}:
      Unit{}

# the memory of the machine, with its input
def input.mem(m: So.MM(), +live: H.Live, +ix: U32, +fx: Ex.Wasm.Fixed, +hx: {W.Wasm.host.index(fx) == Some{ix} : MU()}, +s: Ex.Wasm.Store, +cs: Ca.Cs(), +fuel: Nat, +a: U32, +n: U32, +mapped: Bool, +xs: Ip.Bs(), +z: Kp.Sized(Ex.Wasm.Store.mem(s, ix)), +h: {Ex.Wasm.Store.mem(s, ix) == m : So.MM()},
  +hn: {Ip.Len(xs) == U32.to_nat(n) : Nat}, +hs: {H.Live.safe(live, U32.to_nat(a), U32.to_nat(n)) == True{} : Bool}) -> Turn.to(live, ix, fx, s, Wh.Wasm.written(live, Wh.Wasm.project(m, a, n, xs), W.Wasm.export(W.Wasm.fixed.exports(fx), W.Wasm.name.run()), fuel, W.Wasm.Instance{fx, s, cs}, a, n, mapped)):
  match m:
    case None{}:
      Unit{}
    case Some{+m0}:
      written(Wh.Wasm.project(Some{m0}, a, n, xs), W.Wasm.export(W.Wasm.fixed.exports(fx), W.Wasm.name.run()), live, ix, fx, hx, s, cs, fuel, a, n, mapped, m0, z, h, Ip.project(live, m0, a, n, xs, (%h : Kp.Sized(_); z), hn, hs))

def watch.if(ok: Bool, +live: H.Live, +ix: U32, +fx: Ex.Wasm.Fixed, +hx: {W.Wasm.host.index(fx) == Some{ix} : MU()}, +s: Ex.Wasm.Store, +cs: Ca.Cs(), +fuel: Nat, +a: U32, +n: U32, +mapped: Bool, +xs: Ip.Bs(), +z: Kp.Sized(Ex.Wasm.Store.mem(s, ix)), +hn: {Ip.Len(xs) == U32.to_nat(n) : Nat},
  +hs: {H.Live.safe(live, U32.to_nat(a), U32.to_nat(n)) == ok : Bool}) ->
  Turn.to(live, ix, fx, s, Bool.pick(Maybe<&2, W.Wasm.Turn>, ok, Wh.Wasm.written(live, Wh.Wasm.project(W.Wasm.run.mem(W.Wasm.Instance{fx, s, cs}), a, n, xs), W.Wasm.export(W.Wasm.fixed.exports(fx), W.Wasm.name.run()), fuel, W.Wasm.Instance{fx, s, cs}, a, n, mapped), None{})):
  match ok:
    case True{}:
      %Equal.sym(MU(), W.Wasm.host.index(fx), Some{ix}, hx) : Turn.to(live, ix, fx, s, Wh.Wasm.written(live, Wh.Wasm.project(Maybe.bind(&2, U32, Mm.Wasm.Mem, _, k => Ex.Wasm.Store.mem(s, k)), a, n, xs), W.Wasm.export(W.Wasm.fixed.exports(fx), W.Wasm.name.run()), fuel, W.Wasm.Instance{fx, s, cs}, a, n, mapped))
      input.mem(Ex.Wasm.Store.mem(s, ix), live, ix, fx, hx, s, cs, fuel, a, n, mapped, xs, z, {==}, hn, hs)
    case False{}:
      Unit{}

def watch(full: Bool, +live: H.Live, +ix: U32, +fx: Ex.Wasm.Fixed, +hx: {W.Wasm.host.index(fx) == Some{ix} : MU()}, +s: Ex.Wasm.Store, +cs: Ca.Cs(), +fuel: Nat, +a: U32, +n: U32, +mapped: Bool, +xs: Ip.Bs(), +z: Kp.Sized(Ex.Wasm.Store.mem(s, ix)), +hn: {Ip.Len(xs) == U32.to_nat(n) : Nat}) ->
  Turn.to(live, ix, fx, s, Wh.Wasm.watch(live, mapped, full, W.Wasm.Instance{fx, s, cs}, fuel, a, n, xs)):
  match full:
    case True{}:
      Unit{}
    case False{}:
      watch.if(H.Live.safe(live, U32.to_nat(a), U32.to_nat(n)), live, ix, fx, hx, s, cs, fuel, a, n, mapped, xs, z, hn, {==})

# The zeros over a mapped input
# -----------------------------

def zero.done(r: So.MM(), +live: H.Live, +ix: U32, +fx: Ex.Wasm.Fixed, +s: Ex.Wasm.Store, +fx2: Ex.Wasm.Fixed, +s2: Ex.Wasm.Store, +cs: Ca.Cs(), +q: Ip.Bs(), +m0: Mm.Wasm.Mem, +e: {fx == fx2 : Ex.Wasm.Fixed}, +hx: {W.Wasm.host.index(fx2) == Some{ix} : MU()}, +z: Kp.Sized(Ex.Wasm.Store.mem(s2, ix)), t: So.To(live, ix, s, s2),
  +h: {Ex.Wasm.Store.mem(s2, ix) == Some{m0} : So.MM()}, k: Kp.Made(live, m0, r)) -> Reply.to(live, ix, fx, s, Some{Wh.Wasm.unmapped(q, W.Wasm.Instance{fx2, s2, cs}, r)}):
  match r:
    case None{}:
      Unit{}
    case Some{+y}:
      %Equal.sym(MU(), W.Wasm.host.index(fx2), Some{ix}, hx) : ({fx == fx2 : Ex.Wasm.Fixed} & So.To(live, ix, s, Ex.Wasm.Store.with_mem(s2, Maybe.default(&2, U32, _, 0), y)))
      (e, Kp.keeps.trans(live, Ex.Wasm.Store.mem(s, ix), Ex.Wasm.Store.mem(s2, ix), Ex.Wasm.Store.mem(Ex.Wasm.Store.with_mem(s2, ix, y), ix), t, So.with(live, ix, s2, ix, m0, y, z, h, _ => k)))

def zero.mem(m: So.MM(), +live: H.Live, +ix: U32, +fx: Ex.Wasm.Fixed, +s: Ex.Wasm.Store, +fx2: Ex.Wasm.Fixed, +s2: Ex.Wasm.Store, +cs: Ca.Cs(), +q: Ip.Bs(), +a: U32, +xs: Ip.Bs(), +e: {fx == fx2 : Ex.Wasm.Fixed}, +hx: {W.Wasm.host.index(fx2) == Some{ix} : MU()}, +z: Kp.Sized(Ex.Wasm.Store.mem(s2, ix)), t: So.To(live, ix, s, s2),
  +h: {Ex.Wasm.Store.mem(s2, ix) == m : So.MM()}, +hs: {H.Live.safe(live, U32.to_nat(a), Ip.Len(xs)) == True{} : Bool}) ->
  Reply.to(live, ix, fx, s, Some{Wh.Wasm.unmapped(q, W.Wasm.Instance{fx2, s2, cs}, Maybe.bind(&2, Mm.Wasm.Mem, Mm.Wasm.Mem, m, y => Mm.Wasm.Mem.write(y, Ex.Wasm.w64(a), H.InputImage.clear(xs))))}):
  match m:
    case None{}:
      Unit{}
    case Some{+m0}:
      zero.done(Mm.Wasm.Mem.write(m0, Ex.Wasm.w64(a), H.InputImage.clear(xs)), live, ix, fx, s, fx2, s2, cs, q, m0, e, hx, z, t, h, Ip.cleared(live, m0, a, xs, (%h : Kp.Sized(_); z), hs))

def zero.both(+live: H.Live, +ix: U32, +fx: Ex.Wasm.Fixed, +s: Ex.Wasm.Store, +fx2: Ex.Wasm.Fixed, +s2: Ex.Wasm.Store, +cs: Ca.Cs(), +q: Ip.Bs(), +a: U32, +xs: Ip.Bs(), +e: {fx == fx2 : Ex.Wasm.Fixed}, +hx: {W.Wasm.host.index(fx2) == Some{ix} : MU()}, +hs: {H.Live.safe(live, U32.to_nat(a), Ip.Len(xs)) == True{} : Bool},
  k: Kp.Sized(Ex.Wasm.Store.mem(s2, ix)) & So.To(live, ix, s, s2)) -> Reply.to(live, ix, fx, s, Some{Wh.Wasm.unmapped(q, W.Wasm.Instance{fx2, s2, cs}, Maybe.bind(&2, Mm.Wasm.Mem, Mm.Wasm.Mem, W.Wasm.run.mem(W.Wasm.Instance{fx2, s2, cs}), y => Mm.Wasm.Mem.write(y, Ex.Wasm.w64(a), H.InputImage.clear(xs))))}):
  (+z, t) = k
  %Equal.sym(MU(), W.Wasm.host.index(fx2), Some{ix}, hx) : Reply.to(live, ix, fx, s, Some{Wh.Wasm.unmapped(q, W.Wasm.Instance{fx2, s2, cs}, Maybe.bind(&2, Mm.Wasm.Mem, Mm.Wasm.Mem, Maybe.bind(&2, U32, Mm.Wasm.Mem, _, k => Ex.Wasm.Store.mem(s2, k)), y => Mm.Wasm.Mem.write(y, Ex.Wasm.w64(a), H.InputImage.clear(xs))))})
  zero.mem(Ex.Wasm.Store.mem(s2, ix), live, ix, fx, s, fx2, s2, cs, q, a, xs, e, hx, z, t, {==}, hs)

def zero(+live: H.Live, +ix: U32, +fx: Ex.Wasm.Fixed, +s: Ex.Wasm.Store, +hx: {W.Wasm.host.index(fx) == Some{ix} : MU()}, +fx2: Ex.Wasm.Fixed, +s2: Ex.Wasm.Store, +cs: Ca.Cs(), +q: Ip.Bs(), +a: U32, +xs: Ip.Bs(), +hs: {H.Live.safe(live, U32.to_nat(a), Ip.Len(xs)) == True{} : Bool}, h: {fx == fx2 : Ex.Wasm.Fixed} & So.To(live, ix, s, s2)) ->
  Reply.to(live, ix, fx, s, Some{Wh.Wasm.unmapped(q, W.Wasm.Instance{fx2, s2, cs}, Maybe.bind(&2, Mm.Wasm.Mem, Mm.Wasm.Mem, W.Wasm.run.mem(W.Wasm.Instance{fx2, s2, cs}), y => Mm.Wasm.Mem.write(y, Ex.Wasm.w64(a), H.InputImage.clear(xs))))}):
  (+e, t) = h
  zero.both(live, ix, fx, s, fx2, s2, cs, q, a, xs, e, (%e : {W.Wasm.host.index(_) == Some{ix} : MU()}; hx), hs, keeps.both(live, Ex.Wasm.Store.mem(s, ix), Ex.Wasm.Store.mem(s2, ix), t))

def finish(mapped: Bool, t: Maybe<&2, W.Wasm.Turn>, +live: H.Live, +ix: U32, +fx: Ex.Wasm.Fixed, +s: Ex.Wasm.Store, +hx: {W.Wasm.host.index(fx) == Some{ix} : MU()}, +a: U32, +xs: Ip.Bs(), +hs: {H.Live.safe(live, U32.to_nat(a), Ip.Len(xs)) == True{} : Bool}, h: Turn.to(live, ix, fx, s, t)) -> Reply.to(live, ix, fx, s, Wh.Wasm.finish(mapped, t, a, xs)):
  match mapped t:
    case True{} None{}:
      Unit{}
    case False{} None{}:
      Unit{}
    case True{} Some{W.Wasm.Turn.effect{+q, W.Wasm.Instance{+fx2, +s2, +cs}, _}}:
      zero(live, ix, fx, s, hx, fx2, s2, cs, q, a, xs, hs, h)
    case False{} Some{W.Wasm.Turn.effect{_, W.Wasm.Instance{_, _, _}, _}}:
      h
    case True{} Some{W.Wasm.Turn.halt{_}}:
      Unit{}
    case True{} Some{W.Wasm.Turn.out_of_memory{}}:
      Unit{}
    case True{} Some{W.Wasm.Turn.out_of_stack{}}:
      Unit{}
    case True{} Some{W.Wasm.Turn.no_result{}}:
      Unit{}
    case True{} Some{W.Wasm.Turn.unsupported{}}:
      Unit{}
    case True{} Some{W.Wasm.Turn.trap{}}:
      Unit{}
    case True{} Some{W.Wasm.Turn.not_done{}}:
      Unit{}
    case False{} Some{W.Wasm.Turn.halt{_}}:
      Unit{}
    case False{} Some{W.Wasm.Turn.out_of_memory{}}:
      Unit{}
    case False{} Some{W.Wasm.Turn.out_of_stack{}}:
      Unit{}
    case False{} Some{W.Wasm.Turn.no_result{}}:
      Unit{}
    case False{} Some{W.Wasm.Turn.unsupported{}}:
      Unit{}
    case False{} Some{W.Wasm.Turn.trap{}}:
      Unit{}
    case False{} Some{W.Wasm.Turn.not_done{}}:
      Unit{}

# The whole slice
# ---------------

# ok: whether the bytes of the input are safe to write. If not, the slice gives None
def after(full: Bool, ok: Bool, mapped: Bool, +live: H.Live, +ix: U32, +fx: Ex.Wasm.Fixed, +s: Ex.Wasm.Store, +hx: {W.Wasm.host.index(fx) == Some{ix} : MU()}, +cs: Ca.Cs(), +fuel: Nat, +a: U32, +n: U32, +xs: Ip.Bs(), +z: Kp.Sized(Ex.Wasm.Store.mem(s, ix)), +hn: {Ip.Len(xs) == U32.to_nat(n) : Nat}, +hs: {H.Live.safe(live, U32.to_nat(a), U32.to_nat(n)) == ok : Bool}) ->
  Reply.to(live, ix, fx, s, Wh.Wasm.finish(mapped, Wh.Wasm.watch(live, mapped, full, W.Wasm.Instance{fx, s, cs}, fuel, a, n, xs), a, xs)):
  match full ok mapped:
    case True{} _ True{}:
      Unit{}
    case True{} _ False{}:
      Unit{}
    case False{} True{} +mp:
      finish(mp, Wh.Wasm.watch(live, mp, False{}, W.Wasm.Instance{fx, s, cs}, fuel, a, n, xs), live, ix, fx, s, hx, a, xs, (%Equal.sym(Nat, Ip.Len(xs), U32.to_nat(n), hn) : {H.Live.safe(live, U32.to_nat(a), _) == True{} : Bool}; hs), watch(False{}, live, ix, fx, hx, s, cs, fuel, a, n, mp, xs, z, hn))
    case False{} False{} True{}:
      %Equal.sym(Bool, H.Live.safe(live, U32.to_nat(a), U32.to_nat(n)), False{}, hs) : Reply.to(live, ix, fx, s, Wh.Wasm.finish(True{}, Bool.pick(Maybe<&2, W.Wasm.Turn>, _, Wh.Wasm.written(live, Wh.Wasm.project(W.Wasm.run.mem(W.Wasm.Instance{fx, s, cs}), a, n, xs), W.Wasm.export(W.Wasm.fixed.exports(fx), W.Wasm.name.run()), fuel, W.Wasm.Instance{fx, s, cs}, a, n, True{}), None{}), a, xs))
      Unit{}
    case False{} False{} False{}:
      %Equal.sym(Bool, H.Live.safe(live, U32.to_nat(a), U32.to_nat(n)), False{}, hs) : Reply.to(live, ix, fx, s, Wh.Wasm.finish(False{}, Bool.pick(Maybe<&2, W.Wasm.Turn>, _, Wh.Wasm.written(live, Wh.Wasm.project(W.Wasm.run.mem(W.Wasm.Instance{fx, s, cs}), a, n, xs), W.Wasm.export(W.Wasm.fixed.exports(fx), W.Wasm.name.run()), fuel, W.Wasm.Instance{fx, s, cs}, a, n, False{}), None{}), a, xs))
      Unit{}

def reply.trans(r: Maybe<&2, H.Pulse<Wh.Wasm.Resident>>, +live: H.Live, +ix: U32, +fx: Ex.Wasm.Fixed, +s: Ex.Wasm.Store, +fx1: Ex.Wasm.Fixed, +s1: Ex.Wasm.Store, +e: {fx == fx1 : Ex.Wasm.Fixed}, t: So.To(live, ix, s, s1), g: Reply.to(live, ix, fx1, s1, r)) -> Reply.to(live, ix, fx, s, r):
  match r:
    case None{}:
      Unit{}
    case Some{H.Pulse.end{_, _}}:
      Unit{}
    case Some{H.Pulse.reply{Wh.Wasm.Resident.new{_, _}, _}}:
      g
    case Some{H.Pulse.reply{Wh.Wasm.Resident.closed{_}, _}}:
      g
    case Some{H.Pulse.reply{Wh.Wasm.Resident.live{W.Wasm.Instance{+fx2, +s2, _}}, _}}:
      (e2, h) = g
      (Equal.trans(Ex.Wasm.Fixed, fx, fx1, fx2, e, e2), Kp.keeps.trans(live, Ex.Wasm.Store.mem(s, ix), Ex.Wasm.Store.mem(s1, ix), Ex.Wasm.Store.mem(s2, ix), t, h))

def alloced.both(+live: H.Live, +ix: U32, +fx: Ex.Wasm.Fixed, +s: Ex.Wasm.Store, +fx2: Ex.Wasm.Fixed, +s2: Ex.Wasm.Store, +cs: Ca.Cs(), +mapped: Bool, +fuel: Nat, +a: U32, +n: U32, +xs: Ip.Bs(), +e: {fx == fx2 : Ex.Wasm.Fixed}, +hx: {W.Wasm.host.index(fx2) == Some{ix} : MU()}, +hn: {Ip.Len(xs) == U32.to_nat(n) : Nat}, k: Kp.Sized(Ex.Wasm.Store.mem(s2, ix)) & So.To(live, ix, s, s2)) ->
  Reply.to(live, ix, fx, s, Wh.Wasm.finish(mapped, Wh.Wasm.watch(live, mapped, U32.is_eq(a, 4294967295), W.Wasm.Instance{fx2, s2, cs}, fuel, a, n, xs), a, xs)):
  (+z, t) = k
  reply.trans(Wh.Wasm.finish(mapped, Wh.Wasm.watch(live, mapped, U32.is_eq(a, 4294967295), W.Wasm.Instance{fx2, s2, cs}, fuel, a, n, xs), a, xs), live, ix, fx, s, fx2, s2, e, t,
    after(U32.is_eq(a, 4294967295), H.Live.safe(live, U32.to_nat(a), U32.to_nat(n)), mapped, live, ix, fx2, s2, hx, cs, fuel, a, n, xs, z, hn, {==}))

def alloced(+live: H.Live, +ix: U32, +fx: Ex.Wasm.Fixed, +s: Ex.Wasm.Store, +hx: {W.Wasm.host.index(fx) == Some{ix} : MU()}, +fx2: Ex.Wasm.Fixed, +s2: Ex.Wasm.Store, +cs: Ca.Cs(), +mapped: Bool, +fuel: Nat, +a: U32, +n: U32, +xs: Ip.Bs(), +hn: {Ip.Len(xs) == U32.to_nat(n) : Nat}, h: {fx == fx2 : Ex.Wasm.Fixed} & So.To(live, ix, s, s2)) ->
  Reply.to(live, ix, fx, s, Wh.Wasm.finish(mapped, Wh.Wasm.watch(live, mapped, U32.is_eq(a, 4294967295), W.Wasm.Instance{fx2, s2, cs}, fuel, a, n, xs), a, xs)):
  (+e, t) = h
  alloced.both(live, ix, fx, s, fx2, s2, cs, mapped, fuel, a, n, xs, e, (%e : {W.Wasm.host.index(_) == Some{ix} : MU()}; hx), hn, keeps.both(live, Ex.Wasm.Store.mem(s, ix), Ex.Wasm.Store.mem(s2, ix), t))

def mapped.to(r: Maybe<&2, W.Wasm.Invoked>, +live: H.Live, +ix: U32, +fx: Ex.Wasm.Fixed, +s: Ex.Wasm.Store, +hx: {W.Wasm.host.index(fx) == Some{ix} : MU()}, +mapped: Bool, +fuel: Nat, +n: U32, +xs: Ip.Bs(), +hn: {Ip.Len(xs) == U32.to_nat(n) : Nat}, h: Ca.Ran.to(live, ix, fx, s, r)) -> Reply.to(live, ix, fx, s, Wh.Wasm.mapped(live, mapped, r, fuel, n, xs)):
  match r:
    case None{}:
      Unit{}
    case Some{W.Wasm.Invoked.values{Con{Sx.Wasm.Value.i32{+a}, _}, W.Wasm.Instance{+fx2, +s2, +cs}, +used}}:
      alloced(live, ix, fx, s, hx, fx2, s2, cs, mapped, Nat.sub(fuel, used), a, n, xs, hn, h)
    case Some{W.Wasm.Invoked.values{Nil{}, W.Wasm.Instance{_, _, _}, _}}:
      Unit{}
    case Some{W.Wasm.Invoked.values{Con{Sx.Wasm.Value.i64{_}, _}, W.Wasm.Instance{_, _, _}, _}}:
      Unit{}
    case Some{W.Wasm.Invoked.values{Con{Sx.Wasm.Value.f32{_}, _}, W.Wasm.Instance{_, _, _}, _}}:
      Unit{}
    case Some{W.Wasm.Invoked.values{Con{Sx.Wasm.Value.f64{_}, _}, W.Wasm.Instance{_, _, _}, _}}:
      Unit{}
    case Some{W.Wasm.Invoked.values{Con{Sx.Wasm.Value.v128{_}, _}, W.Wasm.Instance{_, _, _}, _}}:
      Unit{}
    case Some{W.Wasm.Invoked.values{Con{Sx.Wasm.Value.null{_}, _}, W.Wasm.Instance{_, _, _}, _}}:
      Unit{}
    case Some{W.Wasm.Invoked.values{Con{Sx.Wasm.Value.func{_}, _}, W.Wasm.Instance{_, _, _}, _}}:
      Unit{}
    case Some{W.Wasm.Invoked.values{Con{Sx.Wasm.Value.exn{_}, _}, W.Wasm.Instance{_, _, _}, _}}:
      Unit{}
    case Some{W.Wasm.Invoked.values{Con{Sx.Wasm.Value.extern{_}, _}, W.Wasm.Instance{_, _, _}, _}}:
      Unit{}
    case Some{W.Wasm.Invoked.trap{_}}:
      Unit{}
    case Some{W.Wasm.Invoked.exception{_}}:
      Unit{}
    case Some{W.Wasm.Invoked.out_of_stack{_}}:
      Unit{}
    case Some{W.Wasm.Invoked.not_done{}}:
      Unit{}
    case Some{W.Wasm.Invoked.unsupported{}}:
      Unit{}

def borrow(len: MU(), +live: H.Live, +ix: U32, +fx: Ex.Wasm.Fixed, +s: Ex.Wasm.Store, +hx: {W.Wasm.host.index(fx) == Some{ix} : MU()}, +cs: Ca.Cs(), +mapped: Bool, +fuel: Nat, +xs: Ip.Bs(), +z: Kp.Sized(Ex.Wasm.Store.mem(s, ix)), +e: {W.Wasm.length32(xs) == len : MU()}) -> Reply.to(live, ix, fx, s, Wh.Wasm.borrow(live, mapped, len, fuel, W.Wasm.Instance{fx, s, cs}, xs)):
  match len:
    case None{}:
      Unit{}
    case Some{+n}:
      mapped.to(Wh.Wasm.alloc(live, W.Wasm.export(W.Wasm.fixed.exports(fx), W.Wasm.name.alloc()), fuel, W.Wasm.Instance{fx, s, cs}, n), live, ix, fx, s, hx, mapped, fuel, n, xs, Ip.length(xs, n, e), alloc(W.Wasm.export(W.Wasm.fixed.exports(fx), W.Wasm.name.alloc()), live, ix, fx, hx, s, cs, fuel, n, z))

# LEMMA
def drive.live(+live: H.Live, +ix: U32, +fx: Ex.Wasm.Fixed, +s: Ex.Wasm.Store, +cs: Ca.Cs(), +hx: {W.Wasm.host.index(fx) == Some{ix} : MU()}, +mapped: Bool, +fuel: Nat, +xs: Ip.Bs(), +z: Kp.Sized(Ex.Wasm.Store.mem(s, ix))) -> Reply.to(live, ix, fx, s, Wh.Wasm.input(live, mapped, fuel, W.Wasm.Instance{fx, s, cs}, xs)):
  borrow(W.Wasm.length32(xs), live, ix, fx, s, hx, cs, mapped, fuel, xs, z, {==})
