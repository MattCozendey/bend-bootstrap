# Link: a run is a session with no answers
# ========================================
#
# Wasm.run and Wasm.run_session do the same with a module (run). A request, which has no
# answer, is no result.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Wasm/shared/shared/syntax.bend as Sx
import ../../../../Wasm/shared/shared/memory.bend as Mm
import ../../../../Wasm/shared/exec.bend as Ex
import ../../../../Wasm/impl.bend as Wm
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/split.bend as By

def Bs() -> Data:
  List<&2, Word(8n)>

# the outcome of a run whose session ends with o
def Out(o: Wm.Wasm.SessionOutcome) -> Wm.Wasm.Outcome:
  match o:
    case Wm.Wasm.SessionOutcome.halt{_, out}:
      Wm.Wasm.Outcome.result{out}
    case Wm.Wasm.SessionOutcome.yield{_}:
      Wm.Wasm.Outcome.trap{}
    case Wm.Wasm.SessionOutcome.out_of_memory{}:
      Wm.Wasm.Outcome.out_of_memory{}
    case Wm.Wasm.SessionOutcome.out_of_stack{}:
      Wm.Wasm.Outcome.out_of_stack{}
    case Wm.Wasm.SessionOutcome.refused{}:
      Wm.Wasm.Outcome.refused{}
    case Wm.Wasm.SessionOutcome.no_result{}:
      Wm.Wasm.Outcome.no_result{}
    case Wm.Wasm.SessionOutcome.unsupported{}:
      Wm.Wasm.Outcome.unsupported{}
    case Wm.Wasm.SessionOutcome.trap{}:
      Wm.Wasm.Outcome.trap{}
    case Wm.Wasm.SessionOutcome.not_done{}:
      Wm.Wasm.Outcome.not_done{}

# that of a turn
def Turn(t: Wm.Wasm.Turn) -> Wm.Wasm.Outcome:
  Out(Wm.Wasm.run_session.turn(Nil{}, t))

# Outputs
# -------

# r is an output, or none
def Is(r: Wm.Wasm.Outcome) -> Data:
  match r:
    case Wm.Wasm.Outcome.result{_}:
      Unit
    case Wm.Wasm.Outcome.trap{}:
      Unit
    case _:
      {True{} == False{} : Bool}

def output.of(a: Maybe<&2, Word(32n)>, n: Maybe<&2, Word(32n)>, +m: Mm.Wasm.Mem) -> Is(Wm.Wasm.run.output.of(a, n, m)):
  match a n:
    case Some{+x} Some{+k}:
      match m:
        case Mm.Wasm.Mem{+is64, +pages, _, +bytes}:
          By.bool(Mm.Wasm.Mem.fits(pages, Mm.Wasm.Mem.wide(Sd.Word.pad(32n, 32n, x)), Sd.Word.pad(32n, 32n, k)), ok => Is(Wm.Wasm.run.read.if(ok, is64, bytes, Sd.Word.pad(32n, 32n, x), k)), Unit{}, Unit{})
    case Some{_} None{}:
      Unit{}
    case None{} _:
      Unit{}

def halt(r: Wm.Wasm.Outcome, h: Is(r)) -> {r == Turn(Wm.Wasm.turn.out_halt(r)) : Wm.Wasm.Outcome}:
  match r:
    case Wm.Wasm.Outcome.result{_}:
      {==}
    case Wm.Wasm.Outcome.out_of_memory{}:
      K.ft({r == Turn(Wm.Wasm.turn.out_halt(r)) : Wm.Wasm.Outcome}, h)
    case Wm.Wasm.Outcome.out_of_stack{}:
      K.ft({r == Turn(Wm.Wasm.turn.out_halt(r)) : Wm.Wasm.Outcome}, h)
    case Wm.Wasm.Outcome.refused{}:
      K.ft({r == Turn(Wm.Wasm.turn.out_halt(r)) : Wm.Wasm.Outcome}, h)
    case Wm.Wasm.Outcome.no_result{}:
      K.ft({r == Turn(Wm.Wasm.turn.out_halt(r)) : Wm.Wasm.Outcome}, h)
    case Wm.Wasm.Outcome.unsupported{}:
      K.ft({r == Turn(Wm.Wasm.turn.out_halt(r)) : Wm.Wasm.Outcome}, h)
    case Wm.Wasm.Outcome.trap{}:
      {==}
    case Wm.Wasm.Outcome.not_done{}:
      K.ft({r == Turn(Wm.Wasm.turn.out_halt(r)) : Wm.Wasm.Outcome}, h)

def written(m: Maybe<&2, Mm.Wasm.Mem>, +f: Nat, inst: Wm.Wasm.Instance, +a: U32, +n: U32) -> {Wm.Wasm.run.written(m, f, inst, a, n) == Turn(Wm.Wasm.turn.written(m, f, inst, a, n)) : Wm.Wasm.Outcome}:
  match m inst:
    case Some{+mem} Wm.Wasm.Instance{+fx, +s, +cs}:
      {\{Wm.Wasm.Invoked.values: \{Con: \{Sx.Wasm.Value.i32: +s2 => _ => +inst2 => +used => {\{True: _ => _ => _ => halt(Wm.Wasm.run.output(Wm.Wasm.run.mem(inst2)), {\{Some: \{Mm.Wasm.Mem: \{False: +pages => _ => +bytes => By.bool(Ex.Wasm.fits(Ex.Wasm.u32(pages), 0, 8), ok => Is(Wm.Wasm.run.output.at(ok, Ex.Wasm.u32(pages), bytes)), {\{Ex.Wasm.Peek: +a2 => +bytes3 => {\{Ex.Wasm.Peek: +n2 => +bytes2 => By.bool(Ex.Wasm.fits(Ex.Wasm.u32(pages), a2, n2), ok2 => Is(Wm.Wasm.run.output.if(ok2, bytes2, a2, n2)), Unit{}, Unit{}); \{}} : @r2: Ex.Wasm.Peek<U32> -> Is(Wm.Wasm.run.output.n(Ex.Wasm.u32(pages), a2, r2))}(Ex.Wasm.read32(bytes3, 4)); \{}} : @r3: Ex.Wasm.Peek<U32> -> Is(Wm.Wasm.run.output.a(Ex.Wasm.u32(pages), r3))}(Ex.Wasm.read32(bytes, 0)), Unit{}); \{True: +pages => +max => +bytes => output.of(Mm.Wasm.Mem.load(4n, Mm.Wasm.Mem{True{}, pages, max, bytes}, Word.zero(64n), Word.zero(64n)), Mm.Wasm.Mem.load(4n, Mm.Wasm.Mem{True{}, pages, max, bytes}, Word.zero(64n), Sd.Word.from_nat(64n, 4n)), Mm.Wasm.Mem{True{}, pages, max, bytes}); \{}}}; \{}}; \{None: Unit{}; \{}}} : @m2: Maybe<&2, Mm.Wasm.Mem> -> Is(Wm.Wasm.run.output(m2))}(Wm.Wasm.run.mem(inst2))); \{False: \{True: _ => _ => {==}; \{False: \{True: _ => {==}; \{False: \{True: {\{Wm.Wasm.Outcome.result: _ => {==}; \{Wm.Wasm.Outcome.out_of_memory: {==}; \{Wm.Wasm.Outcome.out_of_stack: {==}; \{Wm.Wasm.Outcome.refused: {==}; \{Wm.Wasm.Outcome.no_result: {==}; \{Wm.Wasm.Outcome.unsupported: {==}; \{Wm.Wasm.Outcome.trap: {==}; \{Wm.Wasm.Outcome.not_done: {==}; \{}}}}}}}}} : @r4: Wm.Wasm.Outcome -> {Wm.Wasm.Outcome.trap{} == Turn(Wm.Wasm.turn.out_effect(r4, inst2, Nat.sub(f, used))) : Wm.Wasm.Outcome}}(Wm.Wasm.run.output(Wm.Wasm.run.mem(inst2))); \{False: {==}; \{}}}; \{}}}; \{}}}; \{}}} : @zero2: Bool -> @one2: Bool -> @two2: Bool -> @three2: Bool -> {Wm.Wasm.run.status(zero2, one2, two2, Wm.Wasm.run.mem(inst2)) == Turn(Wm.Wasm.turn.status(zero2, one2, two2, three2, inst2, Nat.sub(f, used))) : Wm.Wasm.Outcome}}(U32.is_eq(s2, 0), U32.is_eq(s2, 1), U32.is_eq(s2, 2), U32.is_eq(s2, 3)); \{Sx.Wasm.Value.i64: _ => _ => _ => _ => {==}; \{Sx.Wasm.Value.f32: _ => _ => _ => _ => {==}; \{Sx.Wasm.Value.f64: _ => _ => _ => _ => {==}; \{Sx.Wasm.Value.v128: _ => _ => _ => _ => {==}; \{Sx.Wasm.Value.null: _ => _ => _ => _ => {==}; \{Sx.Wasm.Value.func: _ => _ => _ => _ => {==}; \{Sx.Wasm.Value.exn: _ => _ => _ => _ => {==}; \{Sx.Wasm.Value.extern: _ => _ => _ => _ => {==}; \{}}}}}}}}}}; \{Nil: _ => _ => {==}; \{}}}; \{Wm.Wasm.Invoked.trap: _ => {==}; \{Wm.Wasm.Invoked.exception: _ => {==}; \{Wm.Wasm.Invoked.out_of_stack: _ => {==}; \{Wm.Wasm.Invoked.not_done: {==}; \{Wm.Wasm.Invoked.unsupported: {==}; \{}}}}}}} : @r5: Wm.Wasm.Invoked -> {Wm.Wasm.run.ran(r5) == Turn(Wm.Wasm.turn.ran(r5, f)) : Wm.Wasm.Outcome}}(Wm.Wasm.invoke(f, Wm.Wasm.Instance{fx, Ex.Wasm.Store.with_mem(s, Maybe.default(&2, U32, Wm.Wasm.host.index(fx), 0), mem), cs}, Wm.Wasm.name.run(), [Sx.Wasm.Value.i32{a}, Sx.Wasm.Value.i32{n}]))
    case None{} _:
      {==}

def run(+f: Nat, +w: Bs(), +i: Bs(), +e: Wm.Wasm.Engine) -> {Wm.Wasm.run(f, w, i, e) == Out(Wm.Wasm.run_session(f, w, i, Nil{}, e)) : Wm.Wasm.Outcome}:
  {\{Wm.Wasm.Made.instance: +inst => +used => By.bool(Wm.Wasm.run.is_host(inst), ok => {Wm.Wasm.run.instance(ok, Nat.sub(f, used), inst, i) == Out(Wm.Wasm.run_session.instance(ok, Nat.sub(f, used), inst, i, Nil{})) : Wm.Wasm.Outcome}, By.maybe(U32, Wm.Wasm.length32(i), m2 => {Wm.Wasm.run.sized(m2, Nat.sub(f, used), inst, i) == Turn(Wm.Wasm.turn.sized(m2, Nat.sub(f, used), inst, i)) : Wm.Wasm.Outcome}, {==}, +k => {\{Wm.Wasm.Invoked.values: \{Con: \{Sx.Wasm.Value.i32: +a => _ => +inst2 => +used2 => By.bool(U32.is_eq(a, 4294967295), full => {Wm.Wasm.run.alloced.if(full, Nat.sub(Nat.sub(f, used), used2), inst2, a, k, i) == Turn(Wm.Wasm.turn.alloced.if(full, Nat.sub(Nat.sub(f, used), used2), inst2, a, k, i)) : Wm.Wasm.Outcome}, {==}, {\{Some: \{Mm.Wasm.Mem: \{False: +pages => +max => +bytes => By.bool(Ex.Wasm.fits(Ex.Wasm.u32(pages), a, k), ok2 => {Wm.Wasm.run.written32(ok2, Nat.sub(Nat.sub(f, used), used2), inst2, Mm.Wasm.Mem{False{}, pages, max, Ex.Wasm.write.bytes(i, a, bytes)}, a, k) == Turn(Wm.Wasm.turn.written32(ok2, Nat.sub(Nat.sub(f, used), used2), inst2, Mm.Wasm.Mem{False{}, pages, max, Ex.Wasm.write.bytes(i, a, bytes)}, a, k)) : Wm.Wasm.Outcome}, written(Some{Mm.Wasm.Mem{False{}, pages, max, Ex.Wasm.write.bytes(i, a, bytes)}}, Nat.sub(Nat.sub(f, used), used2), inst2, a, k), {==}); \{True: +pages => +max => +bytes => written(Mm.Wasm.Mem.write(Mm.Wasm.Mem{True{}, pages, max, bytes}, Ex.Wasm.w64(a), i), Nat.sub(Nat.sub(f, used), used2), inst2, a, k); \{}}}; \{}}; \{None: {==}; \{}}} : @m22: Maybe<&2, Mm.Wasm.Mem> -> {Wm.Wasm.run.input.of(m22, Nat.sub(Nat.sub(f, used), used2), inst2, a, k, i) == Turn(Wm.Wasm.turn.input.of(m22, Nat.sub(Nat.sub(f, used), used2), inst2, a, k, i)) : Wm.Wasm.Outcome}}(Wm.Wasm.run.mem(inst2))); \{Sx.Wasm.Value.i64: _ => _ => _ => _ => {==}; \{Sx.Wasm.Value.f32: _ => _ => _ => _ => {==}; \{Sx.Wasm.Value.f64: _ => _ => _ => _ => {==}; \{Sx.Wasm.Value.v128: _ => _ => _ => _ => {==}; \{Sx.Wasm.Value.null: _ => _ => _ => _ => {==}; \{Sx.Wasm.Value.func: _ => _ => _ => _ => {==}; \{Sx.Wasm.Value.exn: _ => _ => _ => _ => {==}; \{Sx.Wasm.Value.extern: _ => _ => _ => _ => {==}; \{}}}}}}}}}}; \{Nil: _ => _ => {==}; \{}}}; \{Wm.Wasm.Invoked.trap: _ => {==}; \{Wm.Wasm.Invoked.exception: _ => {==}; \{Wm.Wasm.Invoked.out_of_stack: _ => {==}; \{Wm.Wasm.Invoked.not_done: {==}; \{Wm.Wasm.Invoked.unsupported: {==}; \{}}}}}}} : @r2: Wm.Wasm.Invoked -> {Wm.Wasm.run.alloced(r2, Nat.sub(f, used), k, i) == Turn(Wm.Wasm.turn.alloced(r2, Nat.sub(f, used), k, i)) : Wm.Wasm.Outcome}}(Wm.Wasm.invoke(Nat.sub(f, used), inst, Wm.Wasm.name.alloc(), [Sx.Wasm.Value.i32{k}]))), {==}); \{Wm.Wasm.Made.unsupported: {==}; \{Wm.Wasm.Made.refused: {==}; \{Wm.Wasm.Made.out_of_memory: {==}; \{Wm.Wasm.Made.trap: {==}; \{Wm.Wasm.Made.exception: {==}; \{Wm.Wasm.Made.out_of_stack: {==}; \{Wm.Wasm.Made.not_done: {==}; \{}}}}}}}}} : @m3: Wm.Wasm.Made -> {Wm.Wasm.run.made(f, m3, i) == Out(Wm.Wasm.run_session.made(f, m3, i, Nil{})) : Wm.Wasm.Outcome}}(Wm.Wasm.instantiate(f, w, e))
