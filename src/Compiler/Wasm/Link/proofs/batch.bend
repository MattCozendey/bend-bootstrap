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

def read.if(ok: Bool, -is64: Bool, -m: Mm.Wasm.Bytes, -a: Word(64n), -n: Word(32n)) -> Is(Wm.Wasm.run.read.if(ok, is64, m, a, n)):
  match ok:
    case True{}:
      Unit{}
    case False{}:
      Unit{}

def read(m: Mm.Wasm.Mem, +a: Word(32n), +n: Word(32n)) -> Is(Wm.Wasm.run.read(m, a, n)):
  match m:
    case Mm.Wasm.Mem{+is64, +pages, _, +bytes}:
      read.if(Mm.Wasm.Mem.fits(pages, Mm.Wasm.Mem.wide(Sd.Word.pad(32n, 32n, a)), Sd.Word.pad(32n, 32n, n)), is64, bytes, Sd.Word.pad(32n, 32n, a), n)

def output.of(a: Maybe<&2, Word(32n)>, n: Maybe<&2, Word(32n)>, +m: Mm.Wasm.Mem) -> Is(Wm.Wasm.run.output.of(a, n, m)):
  match a n:
    case Some{+x} Some{+k}:
      read(m, x, k)
    case Some{_} None{}:
      Unit{}
    case None{} _:
      Unit{}

def output.if(ok: Bool, -bytes: Mm.Wasm.Bytes, -a: U32, -n: U32) -> Is(Wm.Wasm.run.output.if(ok, bytes, a, n)):
  match ok:
    case True{}:
      Unit{}
    case False{}:
      Unit{}

def output.n(+p: U32, +a: U32, r: Ex.Wasm.Peek<U32>) -> Is(Wm.Wasm.run.output.n(p, a, r)):
  match r:
    case Ex.Wasm.Peek{+n, +bytes}:
      output.if(Ex.Wasm.fits(p, a, n), bytes, a, n)

def output.a(+p: U32, r: Ex.Wasm.Peek<U32>) -> Is(Wm.Wasm.run.output.a(p, r)):
  match r:
    case Ex.Wasm.Peek{+a, +bytes}:
      output.n(p, a, Ex.Wasm.read32(bytes, 4))

def output.at(ok: Bool, +p: U32, +bytes: Mm.Wasm.Bytes) -> Is(Wm.Wasm.run.output.at(ok, p, bytes)):
  match ok:
    case True{}:
      output.a(p, Ex.Wasm.read32(bytes, 0))
    case False{}:
      Unit{}

def output(m: Maybe<&2, Mm.Wasm.Mem>) -> Is(Wm.Wasm.run.output(m)):
  match m:
    case Some{Mm.Wasm.Mem{False{}, +pages, _, +bytes}}:
      output.at(Ex.Wasm.fits(Ex.Wasm.u32(pages), 0, 8), Ex.Wasm.u32(pages), bytes)
    case Some{Mm.Wasm.Mem{True{}, +pages, +max, +bytes}}:
      output.of(Mm.Wasm.Mem.load(4n, Mm.Wasm.Mem{True{}, pages, max, bytes}, Word.zero(64n), Word.zero(64n)), Mm.Wasm.Mem.load(4n, Mm.Wasm.Mem{True{}, pages, max, bytes}, Word.zero(64n), Sd.Word.from_nat(64n, 4n)), Mm.Wasm.Mem{True{}, pages, max, bytes})
    case None{}:
      Unit{}

def halt(r: Wm.Wasm.Outcome, h: Is(r)) -> {r == Turn(Wm.Wasm.turn.out_halt(r)) : Wm.Wasm.Outcome}:
  match r:
    case Wm.Wasm.Outcome.result{_}:
      {==}
    case Wm.Wasm.Outcome.out_of_memory{}:
      K.ft({Wm.Wasm.Outcome.out_of_memory{} == Turn(Wm.Wasm.turn.out_halt(Wm.Wasm.Outcome.out_of_memory{})) : Wm.Wasm.Outcome}, h)
    case Wm.Wasm.Outcome.out_of_stack{}:
      K.ft({Wm.Wasm.Outcome.out_of_stack{} == Turn(Wm.Wasm.turn.out_halt(Wm.Wasm.Outcome.out_of_stack{})) : Wm.Wasm.Outcome}, h)
    case Wm.Wasm.Outcome.refused{}:
      K.ft({Wm.Wasm.Outcome.refused{} == Turn(Wm.Wasm.turn.out_halt(Wm.Wasm.Outcome.refused{})) : Wm.Wasm.Outcome}, h)
    case Wm.Wasm.Outcome.no_result{}:
      K.ft({Wm.Wasm.Outcome.no_result{} == Turn(Wm.Wasm.turn.out_halt(Wm.Wasm.Outcome.no_result{})) : Wm.Wasm.Outcome}, h)
    case Wm.Wasm.Outcome.unsupported{}:
      K.ft({Wm.Wasm.Outcome.unsupported{} == Turn(Wm.Wasm.turn.out_halt(Wm.Wasm.Outcome.unsupported{})) : Wm.Wasm.Outcome}, h)
    case Wm.Wasm.Outcome.trap{}:
      {==}
    case Wm.Wasm.Outcome.not_done{}:
      K.ft({Wm.Wasm.Outcome.not_done{} == Turn(Wm.Wasm.turn.out_halt(Wm.Wasm.Outcome.not_done{})) : Wm.Wasm.Outcome}, h)

def effect(r: Wm.Wasm.Outcome, -inst: Wm.Wasm.Instance, -left: Nat) -> {Wm.Wasm.Outcome.trap{} == Turn(Wm.Wasm.turn.out_effect(r, inst, left)) : Wm.Wasm.Outcome}:
  match r:
    case Wm.Wasm.Outcome.result{_}:
      {==}
    case Wm.Wasm.Outcome.out_of_memory{}:
      {==}
    case Wm.Wasm.Outcome.out_of_stack{}:
      {==}
    case Wm.Wasm.Outcome.refused{}:
      {==}
    case Wm.Wasm.Outcome.no_result{}:
      {==}
    case Wm.Wasm.Outcome.unsupported{}:
      {==}
    case Wm.Wasm.Outcome.trap{}:
      {==}
    case Wm.Wasm.Outcome.not_done{}:
      {==}

# Turns
# -----

def status(zero: Bool, one: Bool, two: Bool, three: Bool, +inst: Wm.Wasm.Instance, -left: Nat) -> {Wm.Wasm.run.status(zero, one, two, Wm.Wasm.run.mem(inst)) == Turn(Wm.Wasm.turn.status(zero, one, two, three, inst, left)) : Wm.Wasm.Outcome}:
  match zero one two three:
    case True{} _ _ _:
      halt(Wm.Wasm.run.output(Wm.Wasm.run.mem(inst)), output(Wm.Wasm.run.mem(inst)))
    case False{} True{} _ _:
      {==}
    case False{} False{} True{} _:
      {==}
    case False{} False{} False{} True{}:
      effect(Wm.Wasm.run.output(Wm.Wasm.run.mem(inst)), inst, left)
    case False{} False{} False{} False{}:
      {==}

def ran(r: Wm.Wasm.Invoked, -f: Nat) -> {Wm.Wasm.run.ran(r) == Turn(Wm.Wasm.turn.ran(r, f)) : Wm.Wasm.Outcome}:
  match r:
    case Wm.Wasm.Invoked.values{Con{Sx.Wasm.Value.i32{+s}, _}, +inst, +used}:
      status(U32.is_eq(s, 0), U32.is_eq(s, 1), U32.is_eq(s, 2), U32.is_eq(s, 3), inst, Nat.sub(f, used))
    case Wm.Wasm.Invoked.values{Nil{}, _, _}:
      {==}
    case Wm.Wasm.Invoked.values{Con{Sx.Wasm.Value.i64{_}, _}, _, _}:
      {==}
    case Wm.Wasm.Invoked.values{Con{Sx.Wasm.Value.f32{_}, _}, _, _}:
      {==}
    case Wm.Wasm.Invoked.values{Con{Sx.Wasm.Value.f64{_}, _}, _, _}:
      {==}
    case Wm.Wasm.Invoked.values{Con{Sx.Wasm.Value.v128{_}, _}, _, _}:
      {==}
    case Wm.Wasm.Invoked.values{Con{Sx.Wasm.Value.null{_}, _}, _, _}:
      {==}
    case Wm.Wasm.Invoked.values{Con{Sx.Wasm.Value.func{_}, _}, _, _}:
      {==}
    case Wm.Wasm.Invoked.values{Con{Sx.Wasm.Value.exn{_}, _}, _, _}:
      {==}
    case Wm.Wasm.Invoked.values{Con{Sx.Wasm.Value.extern{_}, _}, _, _}:
      {==}
    case Wm.Wasm.Invoked.trap{_}:
      {==}
    case Wm.Wasm.Invoked.exception{_}:
      {==}
    case Wm.Wasm.Invoked.out_of_stack{_}:
      {==}
    case Wm.Wasm.Invoked.not_done{}:
      {==}
    case Wm.Wasm.Invoked.unsupported{}:
      {==}

def written(m: Maybe<&2, Mm.Wasm.Mem>, +f: Nat, inst: Wm.Wasm.Instance, +a: U32, +n: U32) -> {Wm.Wasm.run.written(m, f, inst, a, n) == Turn(Wm.Wasm.turn.written(m, f, inst, a, n)) : Wm.Wasm.Outcome}:
  match m inst:
    case Some{+mem} Wm.Wasm.Instance{+fx, +s, +cs}:
      ran(Wm.Wasm.invoke(f, Wm.Wasm.Instance{fx, Ex.Wasm.Store.with_mem(s, Maybe.default(&2, U32, Wm.Wasm.host.index(fx), 0), mem), cs}, Wm.Wasm.name.run(), [Sx.Wasm.Value.i32{a}, Sx.Wasm.Value.i32{n}]), f)
    case None{} _:
      {==}

def written32(ok: Bool, +f: Nat, +inst: Wm.Wasm.Instance, +m: Mm.Wasm.Mem, +a: U32, +n: U32) -> {Wm.Wasm.run.written32(ok, f, inst, m, a, n) == Turn(Wm.Wasm.turn.written32(ok, f, inst, m, a, n)) : Wm.Wasm.Outcome}:
  match ok:
    case True{}:
      written(Some{m}, f, inst, a, n)
    case False{}:
      {==}

def input(m: Maybe<&2, Mm.Wasm.Mem>, +f: Nat, +inst: Wm.Wasm.Instance, +a: U32, +n: U32, +i: Bs()) -> {Wm.Wasm.run.input.of(m, f, inst, a, n, i) == Turn(Wm.Wasm.turn.input.of(m, f, inst, a, n, i)) : Wm.Wasm.Outcome}:
  match m:
    case Some{Mm.Wasm.Mem{False{}, +pages, +max, +bytes}}:
      written32(Ex.Wasm.fits(Ex.Wasm.u32(pages), a, n), f, inst, Mm.Wasm.Mem{False{}, pages, max, Ex.Wasm.write.bytes(i, a, bytes)}, a, n)
    case Some{Mm.Wasm.Mem{True{}, +pages, +max, +bytes}}:
      written(Mm.Wasm.Mem.write(Mm.Wasm.Mem{True{}, pages, max, bytes}, Ex.Wasm.w64(a), i), f, inst, a, n)
    case None{}:
      {==}

def alloced.if(full: Bool, +f: Nat, +inst: Wm.Wasm.Instance, +a: U32, +n: U32, +i: Bs()) -> {Wm.Wasm.run.alloced.if(full, f, inst, a, n, i) == Turn(Wm.Wasm.turn.alloced.if(full, f, inst, a, n, i)) : Wm.Wasm.Outcome}:
  match full:
    case True{}:
      {==}
    case False{}:
      input(Wm.Wasm.run.mem(inst), f, inst, a, n, i)

def alloced(r: Wm.Wasm.Invoked, +f: Nat, +n: U32, +i: Bs()) -> {Wm.Wasm.run.alloced(r, f, n, i) == Turn(Wm.Wasm.turn.alloced(r, f, n, i)) : Wm.Wasm.Outcome}:
  match r:
    case Wm.Wasm.Invoked.values{Con{Sx.Wasm.Value.i32{+a}, _}, +inst, +used}:
      alloced.if(U32.is_eq(a, 4294967295), Nat.sub(f, used), inst, a, n, i)
    case Wm.Wasm.Invoked.values{Nil{}, _, _}:
      {==}
    case Wm.Wasm.Invoked.values{Con{Sx.Wasm.Value.i64{_}, _}, _, _}:
      {==}
    case Wm.Wasm.Invoked.values{Con{Sx.Wasm.Value.f32{_}, _}, _, _}:
      {==}
    case Wm.Wasm.Invoked.values{Con{Sx.Wasm.Value.f64{_}, _}, _, _}:
      {==}
    case Wm.Wasm.Invoked.values{Con{Sx.Wasm.Value.v128{_}, _}, _, _}:
      {==}
    case Wm.Wasm.Invoked.values{Con{Sx.Wasm.Value.null{_}, _}, _, _}:
      {==}
    case Wm.Wasm.Invoked.values{Con{Sx.Wasm.Value.func{_}, _}, _, _}:
      {==}
    case Wm.Wasm.Invoked.values{Con{Sx.Wasm.Value.exn{_}, _}, _, _}:
      {==}
    case Wm.Wasm.Invoked.values{Con{Sx.Wasm.Value.extern{_}, _}, _, _}:
      {==}
    case Wm.Wasm.Invoked.trap{_}:
      {==}
    case Wm.Wasm.Invoked.exception{_}:
      {==}
    case Wm.Wasm.Invoked.out_of_stack{_}:
      {==}
    case Wm.Wasm.Invoked.not_done{}:
      {==}
    case Wm.Wasm.Invoked.unsupported{}:
      {==}

def sized(m: Maybe<&2, U32>, +f: Nat, +inst: Wm.Wasm.Instance, +i: Bs()) -> {Wm.Wasm.run.sized(m, f, inst, i) == Turn(Wm.Wasm.turn.sized(m, f, inst, i)) : Wm.Wasm.Outcome}:
  match m:
    case None{}:
      {==}
    case Some{+k}:
      alloced(Wm.Wasm.invoke(f, inst, Wm.Wasm.name.alloc(), [Sx.Wasm.Value.i32{k}]), f, k, i)

# Runs
# ----

def instance(ok: Bool, +f: Nat, +inst: Wm.Wasm.Instance, +i: Bs()) -> {Wm.Wasm.run.instance(ok, f, inst, i) == Out(Wm.Wasm.run_session.instance(ok, f, inst, i, Nil{})) : Wm.Wasm.Outcome}:
  match ok:
    case True{}:
      sized(Wm.Wasm.length32(i), f, inst, i)
    case False{}:
      {==}

def made(+f: Nat, m: Wm.Wasm.Made, +i: Bs()) -> {Wm.Wasm.run.made(f, m, i) == Out(Wm.Wasm.run_session.made(f, m, i, Nil{})) : Wm.Wasm.Outcome}:
  match m:
    case Wm.Wasm.Made.instance{+inst, +used}:
      instance(Wm.Wasm.run.is_host(inst), Nat.sub(f, used), inst, i)
    case Wm.Wasm.Made.unsupported{}:
      {==}
    case Wm.Wasm.Made.refused{}:
      {==}
    case Wm.Wasm.Made.out_of_memory{}:
      {==}
    case Wm.Wasm.Made.trap{}:
      {==}
    case Wm.Wasm.Made.exception{}:
      {==}
    case Wm.Wasm.Made.out_of_stack{}:
      {==}
    case Wm.Wasm.Made.not_done{}:
      {==}

def run(+f: Nat, +w: Bs(), +i: Bs(), +e: Wm.Wasm.Engine) -> {Wm.Wasm.run(f, w, i, e) == Out(Wm.Wasm.run_session(f, w, i, Nil{}, e)) : Wm.Wasm.Outcome}:
  made(f, Wm.Wasm.instantiate(f, w, e), i)
