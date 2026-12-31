import Base
import ../../../src/Shared/shared.bend as Sd
import ../../../src/Targets/shared/outcome.bend as Oc
import ../../../src/Targets/Wasm/Model/impl.bend as Wa
import ../../../src/Targets/Wasm/Model/shared/shared/syntax.bend as Sx
import ../../../src/Targets/Wasm/Model/shared/shared/memory.bend as Mm
import ../../../src/Targets/Wasm/Model/shared/exec.bend as Ex
import ./old.bend as O

# the one run of main is the session with no replies, for all inputs: only a run that ends in a request differs, which main
# called a trap

def Bytes() -> Data:
  List<&2, Word(8n)>

# o, the end that main's run read, is n, the end that a turn reads: the bytes, or a trap, and nothing else
def Is(o: O.Wasm.Outcome, n: Wa.Wasm.Outcome) -> Type:
  match n:
    case Wa.Wasm.Outcome.result{b}: {o == O.Wasm.Outcome.result{b} : O.Wasm.Outcome}
    case Wa.Wasm.Outcome.trap{}: {o == O.Wasm.Outcome.trap{} : O.Wasm.Outcome}
    case Wa.Wasm.Outcome.out_of_memory{}: Empty
    case Wa.Wasm.Outcome.out_of_stack{}: Empty
    case Wa.Wasm.Outcome.refused{}: Empty
    case Wa.Wasm.Outcome.no_result{}: Empty
    case Wa.Wasm.Outcome.unsupported{}: Empty
    case Wa.Wasm.Outcome.not_done{}: Empty

def Turn(t: Wa.Wasm.Turn) -> O.Wasm.Outcome:
  match t:
    case Wa.Wasm.Turn.halt{b}: O.Wasm.Outcome.result{b}
    case Wa.Wasm.Turn.effect{_, _, _}: O.Wasm.Outcome.trap{}
    case Wa.Wasm.Turn.out_of_memory{}: O.Wasm.Outcome.out_of_memory{}
    case Wa.Wasm.Turn.out_of_stack{}: O.Wasm.Outcome.out_of_stack{}
    case Wa.Wasm.Turn.no_result{}: O.Wasm.Outcome.no_result{}
    case Wa.Wasm.Turn.unsupported{}: O.Wasm.Outcome.unsupported{}
    case Wa.Wasm.Turn.trap{}: O.Wasm.Outcome.trap{}
    case Wa.Wasm.Turn.not_done{}: O.Wasm.Outcome.not_done{}

def One(o: Oc.Outcome) -> O.Wasm.Outcome:
  match o:
    case Oc.Outcome.halt{_, b}: O.Wasm.Outcome.result{b}
    case Oc.Outcome.yield{_}: O.Wasm.Outcome.trap{}
    case Oc.Outcome.out_of_memory{}: O.Wasm.Outcome.out_of_memory{}
    case Oc.Outcome.out_of_stack{}: O.Wasm.Outcome.out_of_stack{}
    case Oc.Outcome.refused{}: O.Wasm.Outcome.refused{}
    case Oc.Outcome.no_result{}: O.Wasm.Outcome.no_result{}
    case Oc.Outcome.unsupported{}: O.Wasm.Outcome.unsupported{}
    case Oc.Outcome.trap{}: O.Wasm.Outcome.trap{}
    case Oc.Outcome.not_done{}: O.Wasm.Outcome.not_done{}

def read.if(ok: Bool, is64: Bool, m: Mm.Wasm.Bytes(), a: Word(64n), n: Word(32n)) -> Is(O.Wasm.run.read.if(ok, is64, m, a, n), Wa.Wasm.run.read.if(ok, is64, m, a, n)):
  match ok:
    case True{}: {==}
    case False{}: {==}

def read(m: Mm.Wasm.Mem, +a: Word(32n), +n: Word(32n)) -> Is(O.Wasm.run.read(m, a, n), Wa.Wasm.run.read(m, a, n)):
  match m:
    case Mm.Wasm.Mem{is64, pages, _, bytes}:
      read.if(Mm.Wasm.Mem.fits(pages, Mm.Wasm.Mem.wide(Sd.Word.pad(32n, 32n, a)), Sd.Word.pad(32n, 32n, n)), is64, bytes, Sd.Word.pad(32n, 32n, a), n)

def output.of(a: Maybe<&2, Word(32n)>, n: Maybe<&2, Word(32n)>, m: Mm.Wasm.Mem) -> Is(O.Wasm.run.output.of(a, n, m), Wa.Wasm.run.output.of(a, n, m)):
  match a n:
    case Some{x} Some{k}: read(m, x, k)
    case Some{_} None{}: {==}
    case None{} Some{_}: {==}
    case None{} None{}: {==}

def output.if(ok: Bool, bytes: Mm.Wasm.Bytes(), a: U32, n: U32) -> Is(O.Wasm.run.output.if(ok, bytes, a, n), Wa.Wasm.run.output.if(ok, bytes, a, n)):
  match ok:
    case True{}: {==}
    case False{}: {==}

def output.n(+p: U32, +a: U32, r: Ex.Wasm.Peek<U32>) -> Is(O.Wasm.run.output.n(p, a, r), Wa.Wasm.run.output.n(p, a, r)):
  match r:
    case Ex.Wasm.Peek{+n, bytes}: output.if(Ex.Wasm.fits(p, a, n), bytes, a, n)

def output.a(+p: U32, r: Ex.Wasm.Peek<U32>) -> Is(O.Wasm.run.output.a(p, r), Wa.Wasm.run.output.a(p, r)):
  match r:
    case Ex.Wasm.Peek{a, bytes}: output.n(p, a, Ex.Wasm.read32(bytes, 4))

def output.at(ok: Bool, p: U32, bytes: Mm.Wasm.Bytes()) -> Is(O.Wasm.run.output.at(ok, p, bytes), Wa.Wasm.run.output.at(ok, p, bytes)):
  match ok:
    case True{}: output.a(p, Ex.Wasm.read32(bytes, 0))
    case False{}: {==}

def output(m: Maybe<&2, Mm.Wasm.Mem>) -> Is(O.Wasm.run.output(m), Wa.Wasm.run.output(m)):
  match m:
    case Some{Mm.Wasm.Mem{False{}, +pages, _, bytes}}:
      output.at(Ex.Wasm.fits(Ex.Wasm.u32(pages), 0, 8), Ex.Wasm.u32(pages), bytes)
    case Some{Mm.Wasm.Mem{True{}, +pages, +max, +bytes}}:
      output.of(Mm.Wasm.Mem.load(4n, Mm.Wasm.Mem{True{}, pages, max, bytes}, Word.zero(64n), Word.zero(64n)),
        Mm.Wasm.Mem.load(4n, Mm.Wasm.Mem{True{}, pages, max, bytes}, Word.zero(64n), Sd.Word.from_nat(64n, 4n)),
        Mm.Wasm.Mem{True{}, pages, max, bytes})
    case None{}: {==}

def halted(-o: O.Wasm.Outcome, n: Wa.Wasm.Outcome, h: Is(o, n)) -> {o == Turn(Wa.Wasm.turn.out_halt(n)) : O.Wasm.Outcome}:
  match n h:
    case Wa.Wasm.Outcome.result{_} h: h
    case Wa.Wasm.Outcome.trap{} h: h
    case Wa.Wasm.Outcome.out_of_memory{} h: Empty.absurd({o == Turn(Wa.Wasm.turn.out_halt(Wa.Wasm.Outcome.out_of_memory{})) : O.Wasm.Outcome}, h)
    case Wa.Wasm.Outcome.out_of_stack{} h: Empty.absurd({o == Turn(Wa.Wasm.turn.out_halt(Wa.Wasm.Outcome.out_of_stack{})) : O.Wasm.Outcome}, h)
    case Wa.Wasm.Outcome.refused{} h: Empty.absurd({o == Turn(Wa.Wasm.turn.out_halt(Wa.Wasm.Outcome.refused{})) : O.Wasm.Outcome}, h)
    case Wa.Wasm.Outcome.no_result{} h: Empty.absurd({o == Turn(Wa.Wasm.turn.out_halt(Wa.Wasm.Outcome.no_result{})) : O.Wasm.Outcome}, h)
    case Wa.Wasm.Outcome.unsupported{} h: Empty.absurd({o == Turn(Wa.Wasm.turn.out_halt(Wa.Wasm.Outcome.unsupported{})) : O.Wasm.Outcome}, h)
    case Wa.Wasm.Outcome.not_done{} h: Empty.absurd({o == Turn(Wa.Wasm.turn.out_halt(Wa.Wasm.Outcome.not_done{})) : O.Wasm.Outcome}, h)

def asked(m: Wa.Wasm.Outcome, inst: Wa.Wasm.Instance, left: Nat) -> {O.Wasm.Outcome.trap{} == Turn(Wa.Wasm.turn.out_effect(m, inst, left)) : O.Wasm.Outcome}:
  match m:
    case Wa.Wasm.Outcome.result{_}: {==}
    case Wa.Wasm.Outcome.trap{}: {==}
    case Wa.Wasm.Outcome.out_of_memory{}: {==}
    case Wa.Wasm.Outcome.out_of_stack{}: {==}
    case Wa.Wasm.Outcome.refused{}: {==}
    case Wa.Wasm.Outcome.no_result{}: {==}
    case Wa.Wasm.Outcome.unsupported{}: {==}
    case Wa.Wasm.Outcome.not_done{}: {==}

def status(zero: Bool, one: Bool, two: Bool, three: Bool, +inst: Wa.Wasm.Instance, left: Nat) ->
  {O.Wasm.run.status(zero, one, two, Wa.Wasm.run.mem(inst)) == Turn(Wa.Wasm.turn.status(zero, one, two, three, inst, left)) : O.Wasm.Outcome}:
  match zero one two three:
    case True{} _ _ _:
      halted(O.Wasm.run.output(Wa.Wasm.run.mem(inst)), Wa.Wasm.run.output(Wa.Wasm.run.mem(inst)), output(Wa.Wasm.run.mem(inst)))
    case False{} True{} _ _: {==}
    case False{} False{} True{} _: {==}
    case False{} False{} False{} True{}: asked(Wa.Wasm.run.output(Wa.Wasm.run.mem(inst)), inst, left)
    case False{} False{} False{} False{}: {==}

def ran(r: Wa.Wasm.Invoked, f: Nat) -> {O.Wasm.run.ran(r) == Turn(Wa.Wasm.turn.ran(r, f)) : O.Wasm.Outcome}:
  match r:
    case Wa.Wasm.Invoked.values{Con{Sx.Wasm.Value.i32{+s}, _}, inst, used}:
      status(U32.is_eq(s, 0), U32.is_eq(s, 1), U32.is_eq(s, 2), U32.is_eq(s, 3), inst, Nat.sub(f, used))
    case Wa.Wasm.Invoked.trap{_}: {==}
    case Wa.Wasm.Invoked.exception{_}: {==}
    case Wa.Wasm.Invoked.out_of_stack{_}: {==}
    case Wa.Wasm.Invoked.not_done{}: {==}
    case Wa.Wasm.Invoked.unsupported{}: {==}
    case Wa.Wasm.Invoked.values{Nil{}, _, _}: {==}
    case Wa.Wasm.Invoked.values{Con{Sx.Wasm.Value.i64{_}, _}, _, _}: {==}
    case Wa.Wasm.Invoked.values{Con{Sx.Wasm.Value.f32{_}, _}, _, _}: {==}
    case Wa.Wasm.Invoked.values{Con{Sx.Wasm.Value.f64{_}, _}, _, _}: {==}
    case Wa.Wasm.Invoked.values{Con{Sx.Wasm.Value.v128{_}, _}, _, _}: {==}
    case Wa.Wasm.Invoked.values{Con{Sx.Wasm.Value.null{_}, _}, _, _}: {==}
    case Wa.Wasm.Invoked.values{Con{Sx.Wasm.Value.func{_}, _}, _, _}: {==}
    case Wa.Wasm.Invoked.values{Con{Sx.Wasm.Value.exn{_}, _}, _, _}: {==}
    case Wa.Wasm.Invoked.values{Con{Sx.Wasm.Value.extern{_}, _}, _, _}: {==}

def written(m: Maybe<&2, Mm.Wasm.Mem>, +f: Nat, inst: Wa.Wasm.Instance, a: U32, n: U32) -> {O.Wasm.run.written(m, f, inst, a, n) == Turn(Wa.Wasm.turn.written(m, f, inst, a, n)) : O.Wasm.Outcome}:
  match m inst:
    case Some{mem} Wa.Wasm.Instance{+fx, s, cs}:
      ran(Wa.Wasm.invoke(f, Wa.Wasm.Instance{fx, Ex.Wasm.Store.with_mem(s, Maybe.default(&2, U32, Wa.Wasm.host.index(fx), 0), mem), cs}, Wa.Wasm.name.run(),
        [Sx.Wasm.Value.i32{a}, Sx.Wasm.Value.i32{n}]), f)
    case None{} Wa.Wasm.Instance{_, _, _}: {==}

def written32(ok: Bool, +f: Nat, inst: Wa.Wasm.Instance, m: Mm.Wasm.Mem, a: U32, n: U32) -> {O.Wasm.run.written32(ok, f, inst, m, a, n) == Turn(Wa.Wasm.turn.written32(ok, f, inst, m, a, n)) : O.Wasm.Outcome}:
  match ok:
    case True{}: written(Some{m}, f, inst, a, n)
    case False{}: {==}

def input.of(m: Maybe<&2, Mm.Wasm.Mem>, +f: Nat, inst: Wa.Wasm.Instance, +a: U32, +n: U32, i: Bytes()) -> {O.Wasm.run.input.of(m, f, inst, a, n, i) == Turn(Wa.Wasm.turn.input.of(m, f, inst, a, n, i)) : O.Wasm.Outcome}:
  match m:
    case Some{Mm.Wasm.Mem{False{}, +pages, max, bytes}}:
      written32(Ex.Wasm.fits(Ex.Wasm.u32(pages), a, n), f, inst, Mm.Wasm.Mem{False{}, pages, max, Ex.Wasm.write.bytes(i, a, bytes)}, a, n)
    case Some{Mm.Wasm.Mem{True{}, pages, max, bytes}}:
      written(Mm.Wasm.Mem.write(Mm.Wasm.Mem{True{}, pages, max, bytes}, Ex.Wasm.w64(a), i), f, inst, a, n)
    case None{}: {==}

def alloced.if(full: Bool, +f: Nat, +inst: Wa.Wasm.Instance, +a: U32, +n: U32, i: Bytes()) -> {O.Wasm.run.alloced.if(full, f, inst, a, n, i) == Turn(Wa.Wasm.turn.alloced.if(full, f, inst, a, n, i)) : O.Wasm.Outcome}:
  match full:
    case True{}: {==}
    case False{}: input.of(Wa.Wasm.run.mem(inst), f, inst, a, n, i)

def alloced(r: Wa.Wasm.Invoked, +f: Nat, +n: U32, i: Bytes()) -> {O.Wasm.run.alloced(r, f, n, i) == Turn(Wa.Wasm.turn.alloced(r, f, n, i)) : O.Wasm.Outcome}:
  match r:
    case Wa.Wasm.Invoked.values{Con{Sx.Wasm.Value.i32{+a}, _}, inst, used}: alloced.if(U32.is_eq(a, 4294967295), Nat.sub(f, used), inst, a, n, i)
    case Wa.Wasm.Invoked.trap{_}: {==}
    case Wa.Wasm.Invoked.exception{_}: {==}
    case Wa.Wasm.Invoked.out_of_stack{_}: {==}
    case Wa.Wasm.Invoked.not_done{}: {==}
    case Wa.Wasm.Invoked.unsupported{}: {==}
    case Wa.Wasm.Invoked.values{Nil{}, _, _}: {==}
    case Wa.Wasm.Invoked.values{Con{Sx.Wasm.Value.i64{_}, _}, _, _}: {==}
    case Wa.Wasm.Invoked.values{Con{Sx.Wasm.Value.f32{_}, _}, _, _}: {==}
    case Wa.Wasm.Invoked.values{Con{Sx.Wasm.Value.f64{_}, _}, _, _}: {==}
    case Wa.Wasm.Invoked.values{Con{Sx.Wasm.Value.v128{_}, _}, _, _}: {==}
    case Wa.Wasm.Invoked.values{Con{Sx.Wasm.Value.null{_}, _}, _, _}: {==}
    case Wa.Wasm.Invoked.values{Con{Sx.Wasm.Value.func{_}, _}, _, _}: {==}
    case Wa.Wasm.Invoked.values{Con{Sx.Wasm.Value.exn{_}, _}, _, _}: {==}
    case Wa.Wasm.Invoked.values{Con{Sx.Wasm.Value.extern{_}, _}, _, _}: {==}

def sized(n: Maybe<&2, U32>, +f: Nat, inst: Wa.Wasm.Instance, i: Bytes()) -> {O.Wasm.run.sized(n, f, inst, i) == Turn(Wa.Wasm.turn.sized(n, f, inst, i)) : O.Wasm.Outcome}:
  match n:
    case None{}: {==}
    case Some{+k}: alloced(Wa.Wasm.invoke(f, inst, Wa.Wasm.name.alloc(), [Sx.Wasm.Value.i32{k}]), f, k, i)

def turned(t: Wa.Wasm.Turn) -> {Turn(t) == One(Wa.Wasm.run_session.turn(Nil{}, t)) : O.Wasm.Outcome}:
  match t:
    case Wa.Wasm.Turn.halt{_}: {==}
    case Wa.Wasm.Turn.effect{_, _, _}: {==}
    case Wa.Wasm.Turn.out_of_memory{}: {==}
    case Wa.Wasm.Turn.out_of_stack{}: {==}
    case Wa.Wasm.Turn.no_result{}: {==}
    case Wa.Wasm.Turn.unsupported{}: {==}
    case Wa.Wasm.Turn.trap{}: {==}
    case Wa.Wasm.Turn.not_done{}: {==}

def instance(ok: Bool, +f: Nat, +inst: Wa.Wasm.Instance, +i: Bytes()) -> {O.Wasm.run.instance(ok, f, inst, i) == One(Wa.Wasm.run_session.instance(ok, f, inst, i, Nil{})) : O.Wasm.Outcome}:
  match ok:
    case True{}:
      Equal.trans(O.Wasm.Outcome, O.Wasm.run.sized(Wa.Wasm.length32(i), f, inst, i), Turn(Wa.Wasm.turn(f, inst, i)), One(Wa.Wasm.run_session.turn(Nil{}, Wa.Wasm.turn(f, inst, i))),
        sized(Wa.Wasm.length32(i), f, inst, i), turned(Wa.Wasm.turn(f, inst, i)))
    case False{}: {==}

def made(+f: Nat, m: Wa.Wasm.Made, +i: Bytes()) -> {O.Wasm.run.made(f, m, i) == One(Wa.Wasm.run_session.made(f, m, i, Nil{})) : O.Wasm.Outcome}:
  match m:
    case Wa.Wasm.Made.instance{+inst, used}: instance(Wa.Wasm.run.is_host(inst), Nat.sub(f, used), inst, i)
    case Wa.Wasm.Made.unsupported{}: {==}
    case Wa.Wasm.Made.refused{}: {==}
    case Wa.Wasm.Made.out_of_memory{}: {==}
    case Wa.Wasm.Made.trap{}: {==}
    case Wa.Wasm.Made.exception{}: {==}
    case Wa.Wasm.Made.out_of_stack{}: {==}
    case Wa.Wasm.Made.not_done{}: {==}

# LAW: the old run is the new session with no replies
def run(+f: Nat, w: Bytes(), +i: Bytes(), e: Wa.Wasm.Engine) -> {O.Wasm.run(f, w, i, e) == One(Wa.Wasm.run_session(f, w, i, Nil{}, e)) : O.Wasm.Outcome}:
  made(f, Wa.Wasm.instantiate(f, w, e), i)
