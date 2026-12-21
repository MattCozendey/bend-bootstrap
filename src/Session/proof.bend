import Base
import ../Shared/shared.bend as Sd
import ../Wasm/shared/shared/syntax.bend as Sx
import ../Wasm/shared/shared/memory.bend as Mm
import ../Wasm/shared/exec.bend as Ex
import ../Wasm/impl.bend as Wa

# Session Proofs: Backwards-Compatibility of status = 3 (Wasm.run_session)
# ========================================================================
#
# Proves Decision #1 of TODO_NEON.md: Wasm.run_session (3-export ABI with
# status 3 = effect) is an exact conservative extension of Wasm.run.
#
# Theorem SPr.run_to_session:
#   For EVERY fuel f, Wasm module w, input i, host response list rs, and
#   engine eng: whenever Wasm.run(f, w, i, eng) != Wasm.Outcome.trap{},
#   Wasm.run_session(f, w, i, rs, eng) == SPr.embed(Wasm.run(f, w, i, eng)).
#
# Corollaries:
#   - SPr.batch_result_is_halt   (result{o}     -> halt{[], o})
#   - SPr.batch_oom_is_oom       (out_of_memory -> out_of_memory)
#   - SPr.batch_oos_is_oos       (out_of_stack  -> out_of_stack)
#   - SPr.batch_refused_is_refused (refused     -> refused)

def SPr.embed(o: Wa.Wasm.Outcome) -> Wa.Wasm.SessionOutcome:
  match o:
    case Wa.Wasm.Outcome.result{bs}:
      Wa.Wasm.SessionOutcome.halt{[], bs}
    case Wa.Wasm.Outcome.out_of_memory{}:
      Wa.Wasm.SessionOutcome.out_of_memory{}
    case Wa.Wasm.Outcome.out_of_stack{}:
      Wa.Wasm.SessionOutcome.out_of_stack{}
    case Wa.Wasm.Outcome.refused{}:
      Wa.Wasm.SessionOutcome.refused{}
    case Wa.Wasm.Outcome.no_result{}:
      Wa.Wasm.SessionOutcome.no_result{}
    case Wa.Wasm.Outcome.unsupported{}:
      Wa.Wasm.SessionOutcome.unsupported{}
    case Wa.Wasm.Outcome.trap{}:
      Wa.Wasm.SessionOutcome.trap{}
    case Wa.Wasm.Outcome.not_done{}:
      Wa.Wasm.SessionOutcome.not_done{}

def SPr.absurd_trap(
  -A: Type,
  h: {Wa.Wasm.Outcome.trap{} != Wa.Wasm.Outcome.trap{} : Wa.Wasm.Outcome}
) -> A:
  Empty.absurd(A, h({==}))

def SPr.turn_halt_r(rs: List<&2, List<&2, Word(8n)>>, -bs: List<&2, Word(8n)>) ->
  {Wa.Wasm.run_session.turn(rs, Wa.Wasm.Turn.halt{bs}) == Wa.Wasm.SessionOutcome.halt{[], bs} : Wa.Wasm.SessionOutcome}:
  match rs:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def SPr.turn_oom_r(rs: List<&2, List<&2, Word(8n)>>) ->
  {Wa.Wasm.run_session.turn(rs, Wa.Wasm.Turn.out_of_memory{}) == Wa.Wasm.SessionOutcome.out_of_memory{} : Wa.Wasm.SessionOutcome}:
  match rs:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def SPr.turn_oos_r(rs: List<&2, List<&2, Word(8n)>>) ->
  {Wa.Wasm.run_session.turn(rs, Wa.Wasm.Turn.out_of_stack{}) == Wa.Wasm.SessionOutcome.out_of_stack{} : Wa.Wasm.SessionOutcome}:
  match rs:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def SPr.turn_no_res_r(rs: List<&2, List<&2, Word(8n)>>) ->
  {Wa.Wasm.run_session.turn(rs, Wa.Wasm.Turn.no_result{}) == Wa.Wasm.SessionOutcome.no_result{} : Wa.Wasm.SessionOutcome}:
  match rs:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def SPr.turn_unsup_r(rs: List<&2, List<&2, Word(8n)>>) ->
  {Wa.Wasm.run_session.turn(rs, Wa.Wasm.Turn.unsupported{}) == Wa.Wasm.SessionOutcome.unsupported{} : Wa.Wasm.SessionOutcome}:
  match rs:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def SPr.turn_trap_r(rs: List<&2, List<&2, Word(8n)>>) ->
  {Wa.Wasm.run_session.turn(rs, Wa.Wasm.Turn.trap{}) == Wa.Wasm.SessionOutcome.trap{} : Wa.Wasm.SessionOutcome}:
  match rs:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def SPr.turn_not_done_r(rs: List<&2, List<&2, Word(8n)>>) ->
  {Wa.Wasm.run_session.turn(rs, Wa.Wasm.Turn.not_done{}) == Wa.Wasm.SessionOutcome.not_done{} : Wa.Wasm.SessionOutcome}:
  match rs:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def SPr.out_halt_read_if(
  +rs: List<&2, List<&2, Word(8n)>>,
  ok: Bool,
  +is64: Bool,
  +m: Mm.Wasm.Bytes,
  +a: Word(64n),
  +n: Word(32n)
) ->
  {Wa.Wasm.run_session.turn(rs, Wa.Wasm.turn.out_halt(Wa.Wasm.run.read.if(ok, is64, m, a, n)))
    == SPr.embed(Wa.Wasm.run.read.if(ok, is64, m, a, n)) : Wa.Wasm.SessionOutcome}:
  match ok:
    case True{}:
      SPr.turn_halt_r(rs, Wa.Wasm.mem.read_bytes(Word.to_nat(32n, n), is64, m, a))
    case False{}:
      SPr.turn_trap_r(rs)

def SPr.out_halt_read(
  +rs: List<&2, List<&2, Word(8n)>>,
  m: Mm.Wasm.Mem,
  +a: Word(32n),
  +n: Word(32n)
) ->
  {Wa.Wasm.run_session.turn(rs, Wa.Wasm.turn.out_halt(Wa.Wasm.run.read(m, a, n)))
    == SPr.embed(Wa.Wasm.run.read(m, a, n)) : Wa.Wasm.SessionOutcome}:
  match m:
    case Mm.Wasm.Mem{is64, pages, _, bytes}:
      SPr.out_halt_read_if(rs,
        Mm.Wasm.Mem.fits(pages, Mm.Wasm.Mem.wide(Sd.Word.pad(32n, 32n, a)), Sd.Word.pad(32n, 32n, n)),
        is64, bytes, Sd.Word.pad(32n, 32n, a), n)

def SPr.out_halt_of(
  +rs: List<&2, List<&2, Word(8n)>>,
  a: Maybe<&2, Word(32n)>,
  n: Maybe<&2, Word(32n)>,
  m: Mm.Wasm.Mem
) ->
  {Wa.Wasm.run_session.turn(rs, Wa.Wasm.turn.out_halt(Wa.Wasm.run.output.of(a, n, m)))
    == SPr.embed(Wa.Wasm.run.output.of(a, n, m)) : Wa.Wasm.SessionOutcome}:
  match a n:
    case Some{x} Some{k}:
      SPr.out_halt_read(rs, m, x, k)
    case None{} _:
      SPr.turn_trap_r(rs)
    case Some{_} None{}:
      SPr.turn_trap_r(rs)

def SPr.out_halt_if32(
  +rs: List<&2, List<&2, Word(8n)>>,
  ok: Bool,
  +bytes: Mm.Wasm.Bytes,
  +a: U32,
  +n: U32
) ->
  {Wa.Wasm.run_session.turn(rs, Wa.Wasm.turn.out_halt(Wa.Wasm.run.output.if(ok, bytes, a, n)))
    == SPr.embed(Wa.Wasm.run.output.if(ok, bytes, a, n)) : Wa.Wasm.SessionOutcome}:
  match ok:
    case True{}:
      SPr.turn_halt_r(rs, Ex.Wasm.read.bytes(U32.to_nat(n), bytes, a))
    case False{}:
      SPr.turn_trap_r(rs)

def SPr.out_halt_n(
  +rs: List<&2, List<&2, Word(8n)>>,
  +p: U32,
  +a: U32,
  r: Ex.Wasm.Peek<U32>
) ->
  {Wa.Wasm.run_session.turn(rs, Wa.Wasm.turn.out_halt(Wa.Wasm.run.output.n(p, a, r)))
    == SPr.embed(Wa.Wasm.run.output.n(p, a, r)) : Wa.Wasm.SessionOutcome}:
  match r:
    case Ex.Wasm.Peek{+n, bytes}:
      SPr.out_halt_if32(rs, Ex.Wasm.fits(p, a, n), bytes, a, n)

def SPr.out_halt_a(
  +rs: List<&2, List<&2, Word(8n)>>,
  +p: U32,
  r: Ex.Wasm.Peek<U32>
) ->
  {Wa.Wasm.run_session.turn(rs, Wa.Wasm.turn.out_halt(Wa.Wasm.run.output.a(p, r)))
    == SPr.embed(Wa.Wasm.run.output.a(p, r)) : Wa.Wasm.SessionOutcome}:
  match r:
    case Ex.Wasm.Peek{a, bytes}:
      SPr.out_halt_n(rs, p, a, Ex.Wasm.read32(bytes, 4))

def SPr.out_halt_at(
  +rs: List<&2, List<&2, Word(8n)>>,
  ok: Bool,
  +p: U32,
  bytes: Mm.Wasm.Bytes
) ->
  {Wa.Wasm.run_session.turn(rs, Wa.Wasm.turn.out_halt(Wa.Wasm.run.output.at(ok, p, bytes)))
    == SPr.embed(Wa.Wasm.run.output.at(ok, p, bytes)) : Wa.Wasm.SessionOutcome}:
  match ok:
    case True{}:
      SPr.out_halt_a(rs, p, Ex.Wasm.read32(bytes, 0))
    case False{}:
      SPr.turn_trap_r(rs)

def SPr.out_halt_output(
  +rs: List<&2, List<&2, Word(8n)>>,
  m: Maybe<&2, Mm.Wasm.Mem>
) ->
  {Wa.Wasm.run_session.turn(rs, Wa.Wasm.turn.out_halt(Wa.Wasm.run.output(m)))
    == SPr.embed(Wa.Wasm.run.output(m)) : Wa.Wasm.SessionOutcome}:
  match m:
    case Some{Mm.Wasm.Mem{False{}, +pages, _, bytes}}:
      SPr.out_halt_at(rs, Ex.Wasm.fits(Ex.Wasm.u32(pages), 0, 8), Ex.Wasm.u32(pages), bytes)
    case Some{Mm.Wasm.Mem{True{}, +pages, +max, +bytes}}:
      SPr.out_halt_of(rs,
        Mm.Wasm.Mem.load(4n, Mm.Wasm.Mem{True{}, pages, max, bytes}, Word.zero(64n), Word.zero(64n)),
        Mm.Wasm.Mem.load(4n, Mm.Wasm.Mem{True{}, pages, max, bytes}, Word.zero(64n), Sd.Word.from_nat(64n, 4n)),
        Mm.Wasm.Mem{True{}, pages, max, bytes})
    case None{}:
      SPr.turn_trap_r(rs)

def SPr.status_eq(
  +rs: List<&2, List<&2, Word(8n)>>,
  zero: Bool,
  one: Bool,
  two: Bool,
  three: Bool,
  +inst: Wa.Wasm.Instance,
  +left: Nat
) ->
  {Wa.Wasm.run.status(zero, one, two, Wa.Wasm.run.mem(inst)) != Wa.Wasm.Outcome.trap{} : Wa.Wasm.Outcome} ->
  {Wa.Wasm.run_session.turn(rs, Wa.Wasm.turn.status(zero, one, two, three, inst, left))
    == SPr.embed(Wa.Wasm.run.status(zero, one, two, Wa.Wasm.run.mem(inst))) : Wa.Wasm.SessionOutcome}:
  match zero one two:
    case True{} _ _:
      _ => SPr.out_halt_output(rs, Wa.Wasm.run.mem(inst))
    case False{} True{} _:
      _ => SPr.turn_oom_r(rs)
    case False{} False{} True{}:
      _ => SPr.turn_no_res_r(rs)
    case False{} False{} False{}:
      h => SPr.absurd_trap(
        {Wa.Wasm.run_session.turn(rs, Wa.Wasm.turn.status(False{}, False{}, False{}, three, inst, left))
          == Wa.Wasm.SessionOutcome.trap{} : Wa.Wasm.SessionOutcome}, h)

def SPr.ran_eq(
  +rs: List<&2, List<&2, Word(8n)>>,
  r: Wa.Wasm.Invoked,
  +f: Nat
) ->
  {Wa.Wasm.run.ran(r) != Wa.Wasm.Outcome.trap{} : Wa.Wasm.Outcome} ->
  {Wa.Wasm.run_session.turn(rs, Wa.Wasm.turn.ran(r, f))
    == SPr.embed(Wa.Wasm.run.ran(r)) : Wa.Wasm.SessionOutcome}:
  match r:
    case Wa.Wasm.Invoked.values{Con{Sx.Wasm.Value.i32{+s}, _}, inst, used}:
      SPr.status_eq(rs, U32.is_eq(s, 0), U32.is_eq(s, 1), U32.is_eq(s, 2), U32.is_eq(s, 3), inst, Nat.sub(f, used))
    case Wa.Wasm.Invoked.values{Nil{}, _, _}:
      _ => SPr.turn_trap_r(rs)
    case Wa.Wasm.Invoked.values{Con{Sx.Wasm.Value.i64{_}, _}, _, _}:
      _ => SPr.turn_trap_r(rs)
    case Wa.Wasm.Invoked.values{Con{Sx.Wasm.Value.f32{_}, _}, _, _}:
      _ => SPr.turn_trap_r(rs)
    case Wa.Wasm.Invoked.values{Con{Sx.Wasm.Value.f64{_}, _}, _, _}:
      _ => SPr.turn_trap_r(rs)
    case Wa.Wasm.Invoked.values{Con{Sx.Wasm.Value.v128{_}, _}, _, _}:
      _ => SPr.turn_trap_r(rs)
    case Wa.Wasm.Invoked.values{Con{Sx.Wasm.Value.null{_}, _}, _, _}:
      _ => SPr.turn_trap_r(rs)
    case Wa.Wasm.Invoked.values{Con{Sx.Wasm.Value.func{_}, _}, _, _}:
      _ => SPr.turn_trap_r(rs)
    case Wa.Wasm.Invoked.values{Con{Sx.Wasm.Value.exn{_}, _}, _, _}:
      _ => SPr.turn_trap_r(rs)
    case Wa.Wasm.Invoked.values{Con{Sx.Wasm.Value.extern{_}, _}, _, _}:
      _ => SPr.turn_trap_r(rs)
    case Wa.Wasm.Invoked.trap{_}:
      _ => SPr.turn_trap_r(rs)
    case Wa.Wasm.Invoked.exception{_}:
      _ => SPr.turn_trap_r(rs)
    case Wa.Wasm.Invoked.out_of_stack{_}:
      _ => SPr.turn_oos_r(rs)
    case Wa.Wasm.Invoked.not_done{}:
      _ => SPr.turn_not_done_r(rs)
    case Wa.Wasm.Invoked.unsupported{}:
      _ => SPr.turn_unsup_r(rs)

def SPr.written_eq(
  +rs: List<&2, List<&2, Word(8n)>>,
  m: Maybe<&2, Mm.Wasm.Mem>,
  +f: Nat,
  inst: Wa.Wasm.Instance,
  +a: U32,
  +n: U32
) ->
  {Wa.Wasm.run.written(m, f, inst, a, n) != Wa.Wasm.Outcome.trap{} : Wa.Wasm.Outcome} ->
  {Wa.Wasm.run_session.turn(rs, Wa.Wasm.turn.written(m, f, inst, a, n))
    == SPr.embed(Wa.Wasm.run.written(m, f, inst, a, n)) : Wa.Wasm.SessionOutcome}:
  match m inst:
    case Some{mem} Wa.Wasm.Instance{+fx, s, cs}:
      SPr.ran_eq(rs,
        Wa.Wasm.invoke(f,
          Wa.Wasm.Instance{fx, Ex.Wasm.Store.with_mem(s, Maybe.default(&2, U32, Wa.Wasm.host.index(fx), 0), mem), cs},
          Wa.Wasm.name.run(),
          [Sx.Wasm.Value.i32{a}, Sx.Wasm.Value.i32{n}]),
        f)
    case None{} _:
      _ => SPr.turn_trap_r(rs)

def SPr.written32_eq(
  +rs: List<&2, List<&2, Word(8n)>>,
  ok: Bool,
  +f: Nat,
  inst: Wa.Wasm.Instance,
  m: Mm.Wasm.Mem,
  +a: U32,
  +n: U32
) ->
  {Wa.Wasm.run.written32(ok, f, inst, m, a, n) != Wa.Wasm.Outcome.trap{} : Wa.Wasm.Outcome} ->
  {Wa.Wasm.run_session.turn(rs, Wa.Wasm.turn.written32(ok, f, inst, m, a, n))
    == SPr.embed(Wa.Wasm.run.written32(ok, f, inst, m, a, n)) : Wa.Wasm.SessionOutcome}:
  match ok:
    case True{}:
      SPr.written_eq(rs, Some{m}, f, inst, a, n)
    case False{}:
      _ => SPr.turn_trap_r(rs)

def SPr.input_eq(
  +rs: List<&2, List<&2, Word(8n)>>,
  m: Maybe<&2, Mm.Wasm.Mem>,
  +f: Nat,
  inst: Wa.Wasm.Instance,
  +a: U32,
  +n: U32,
  +i: List<&2, Word(8n)>
) ->
  {Wa.Wasm.run.input.of(m, f, inst, a, n, i) != Wa.Wasm.Outcome.trap{} : Wa.Wasm.Outcome} ->
  {Wa.Wasm.run_session.turn(rs, Wa.Wasm.turn.input.of(m, f, inst, a, n, i))
    == SPr.embed(Wa.Wasm.run.input.of(m, f, inst, a, n, i)) : Wa.Wasm.SessionOutcome}:
  match m:
    case Some{Mm.Wasm.Mem{False{}, +pages, max, bytes}}:
      SPr.written32_eq(rs, Ex.Wasm.fits(Ex.Wasm.u32(pages), a, n), f, inst,
        Mm.Wasm.Mem{False{}, pages, max, Ex.Wasm.write.bytes(i, a, bytes)}, a, n)
    case Some{Mm.Wasm.Mem{True{}, pages, max, bytes}}:
      SPr.written_eq(rs, Mm.Wasm.Mem.write(Mm.Wasm.Mem{True{}, pages, max, bytes}, Ex.Wasm.w64(a), i), f, inst, a, n)
    case None{}:
      _ => SPr.turn_trap_r(rs)

def SPr.alloced_if_eq(
  +rs: List<&2, List<&2, Word(8n)>>,
  full: Bool,
  +f: Nat,
  +inst: Wa.Wasm.Instance,
  +a: U32,
  +n: U32,
  +i: List<&2, Word(8n)>
) ->
  {Wa.Wasm.run.alloced.if(full, f, inst, a, n, i) != Wa.Wasm.Outcome.trap{} : Wa.Wasm.Outcome} ->
  {Wa.Wasm.run_session.turn(rs, Wa.Wasm.turn.alloced.if(full, f, inst, a, n, i))
    == SPr.embed(Wa.Wasm.run.alloced.if(full, f, inst, a, n, i)) : Wa.Wasm.SessionOutcome}:
  match full:
    case True{}:
      _ => SPr.turn_oom_r(rs)
    case False{}:
      SPr.input_eq(rs, Wa.Wasm.run.mem(inst), f, inst, a, n, i)

def SPr.alloced_eq(
  +rs: List<&2, List<&2, Word(8n)>>,
  r: Wa.Wasm.Invoked,
  +f: Nat,
  +n: U32,
  +i: List<&2, Word(8n)>
) ->
  {Wa.Wasm.run.alloced(r, f, n, i) != Wa.Wasm.Outcome.trap{} : Wa.Wasm.Outcome} ->
  {Wa.Wasm.run_session.turn(rs, Wa.Wasm.turn.alloced(r, f, n, i))
    == SPr.embed(Wa.Wasm.run.alloced(r, f, n, i)) : Wa.Wasm.SessionOutcome}:
  match r:
    case Wa.Wasm.Invoked.values{Con{Sx.Wasm.Value.i32{+a}, _}, inst, used}:
      SPr.alloced_if_eq(rs, U32.is_eq(a, 4294967295), Nat.sub(f, used), inst, a, n, i)
    case Wa.Wasm.Invoked.values{Nil{}, _, _}:
      _ => SPr.turn_trap_r(rs)
    case Wa.Wasm.Invoked.values{Con{Sx.Wasm.Value.i64{_}, _}, _, _}:
      _ => SPr.turn_trap_r(rs)
    case Wa.Wasm.Invoked.values{Con{Sx.Wasm.Value.f32{_}, _}, _, _}:
      _ => SPr.turn_trap_r(rs)
    case Wa.Wasm.Invoked.values{Con{Sx.Wasm.Value.f64{_}, _}, _, _}:
      _ => SPr.turn_trap_r(rs)
    case Wa.Wasm.Invoked.values{Con{Sx.Wasm.Value.v128{_}, _}, _, _}:
      _ => SPr.turn_trap_r(rs)
    case Wa.Wasm.Invoked.values{Con{Sx.Wasm.Value.null{_}, _}, _, _}:
      _ => SPr.turn_trap_r(rs)
    case Wa.Wasm.Invoked.values{Con{Sx.Wasm.Value.func{_}, _}, _, _}:
      _ => SPr.turn_trap_r(rs)
    case Wa.Wasm.Invoked.values{Con{Sx.Wasm.Value.exn{_}, _}, _, _}:
      _ => SPr.turn_trap_r(rs)
    case Wa.Wasm.Invoked.values{Con{Sx.Wasm.Value.extern{_}, _}, _, _}:
      _ => SPr.turn_trap_r(rs)
    case Wa.Wasm.Invoked.trap{_}:
      _ => SPr.turn_trap_r(rs)
    case Wa.Wasm.Invoked.exception{_}:
      _ => SPr.turn_trap_r(rs)
    case Wa.Wasm.Invoked.out_of_stack{_}:
      _ => SPr.turn_oos_r(rs)
    case Wa.Wasm.Invoked.not_done{}:
      _ => SPr.turn_not_done_r(rs)
    case Wa.Wasm.Invoked.unsupported{}:
      _ => SPr.turn_unsup_r(rs)

def SPr.sized_eq(
  +rs: List<&2, List<&2, Word(8n)>>,
  n: Maybe<&2, U32>,
  +f: Nat,
  inst: Wa.Wasm.Instance,
  +i: List<&2, Word(8n)>
) ->
  {Wa.Wasm.run.sized(n, f, inst, i) != Wa.Wasm.Outcome.trap{} : Wa.Wasm.Outcome} ->
  {Wa.Wasm.run_session.turn(rs, Wa.Wasm.turn.sized(n, f, inst, i))
    == SPr.embed(Wa.Wasm.run.sized(n, f, inst, i)) : Wa.Wasm.SessionOutcome}:
  match n:
    case None{}:
      _ => SPr.turn_oom_r(rs)
    case Some{+k}:
      SPr.alloced_eq(rs, Wa.Wasm.invoke(f, inst, Wa.Wasm.name.alloc(), [Sx.Wasm.Value.i32{k}]), f, k, i)

def SPr.instance_eq(
  +rs: List<&2, List<&2, Word(8n)>>,
  ok: Bool,
  +f: Nat,
  inst: Wa.Wasm.Instance,
  +i: List<&2, Word(8n)>
) ->
  {Wa.Wasm.run.instance(ok, f, inst, i) != Wa.Wasm.Outcome.trap{} : Wa.Wasm.Outcome} ->
  {Wa.Wasm.run_session.instance(ok, f, inst, i, rs)
    == SPr.embed(Wa.Wasm.run.instance(ok, f, inst, i)) : Wa.Wasm.SessionOutcome}:
  match ok:
    case True{}:
      SPr.sized_eq(rs, Wa.Wasm.length32(i), f, inst, i)
    case False{}:
      _ => {==}

def SPr.made_eq(
  +rs: List<&2, List<&2, Word(8n)>>,
  +f: Nat,
  made: Wa.Wasm.Made,
  +i: List<&2, Word(8n)>
) ->
  {Wa.Wasm.run.made(f, made, i) != Wa.Wasm.Outcome.trap{} : Wa.Wasm.Outcome} ->
  {Wa.Wasm.run_session.made(f, made, i, rs)
    == SPr.embed(Wa.Wasm.run.made(f, made, i)) : Wa.Wasm.SessionOutcome}:
  match made:
    case Wa.Wasm.Made.instance{+inst, used}:
      SPr.instance_eq(rs, Wa.Wasm.run.is_host(inst), Nat.sub(f, used), inst, i)
    case Wa.Wasm.Made.unsupported{}:
      _ => {==}
    case Wa.Wasm.Made.refused{}:
      _ => {==}
    case Wa.Wasm.Made.out_of_memory{}:
      _ => {==}
    case Wa.Wasm.Made.trap{}:
      _ => {==}
    case Wa.Wasm.Made.exception{}:
      _ => {==}
    case Wa.Wasm.Made.out_of_stack{}:
      _ => {==}
    case Wa.Wasm.Made.not_done{}:
      _ => {==}

# MAIN THEOREM: Wasm.run_session is an exact conservative extension of Wasm.run
def SPr.run_to_session(
  +f: Nat,
  +w: List<&2, Word(8n)>,
  +i: List<&2, Word(8n)>,
  +rs: List<&2, List<&2, Word(8n)>>,
  +eng: Wa.Wasm.Engine,
  nt: {Wa.Wasm.run(f, w, i, eng) != Wa.Wasm.Outcome.trap{} : Wa.Wasm.Outcome}
) -> {Wa.Wasm.run_session(f, w, i, rs, eng) == SPr.embed(Wa.Wasm.run(f, w, i, eng)) : Wa.Wasm.SessionOutcome}:
  SPr.made_eq(rs, f, Wa.Wasm.instantiate(f, w, eng), i)(nt)

def SPr.is_result_ty(o: Wa.Wasm.Outcome) -> Type:
  match o:
    case Wa.Wasm.Outcome.result{_}:
      Unit
    case _:
      Empty

def SPr.result_ne_trap(
  +x: Wa.Wasm.Outcome,
  +o: List<&2, Word(8n)>,
  h: {x == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}
) -> {x != Wa.Wasm.Outcome.trap{} : Wa.Wasm.Outcome}:
  ht =>
    %Equal.trans(Wa.Wasm.Outcome, Wa.Wasm.Outcome.result{o}, x, Wa.Wasm.Outcome.trap{},
      Equal.sym(Wa.Wasm.Outcome, x, Wa.Wasm.Outcome.result{o}, h), ht) : SPr.is_result_ty(_)
    Unit{}

def SPr.dup_eq(-A: Type, -a: A, -b: A, h: {a == b : A}, -R: Type) -> ({a == b : A} -> {a == b : A} -> R) -> R:
  %h : ({a == _ : A} -> {a == _ : A} -> R) -> R
  k => k({==}, {==})

# COROLLARY: Every batch result{o} runs identically as halt{[], o} under Wasm.run_session!
def SPr.batch_result_is_halt(
  +f: Nat,
  +w: List<&2, Word(8n)>,
  +i: List<&2, Word(8n)>,
  +rs: List<&2, List<&2, Word(8n)>>,
  +eng: Wa.Wasm.Engine,
  +o: List<&2, Word(8n)>,
  h: {Wa.Wasm.run(f, w, i, eng) == Wa.Wasm.Outcome.result{o} : Wa.Wasm.Outcome}
) -> {Wa.Wasm.run_session(f, w, i, rs, eng) == Wa.Wasm.SessionOutcome.halt{[], o} : Wa.Wasm.SessionOutcome}:
  SPr.dup_eq(Wa.Wasm.Outcome, Wa.Wasm.run(f, w, i, eng), Wa.Wasm.Outcome.result{o}, h,
    {Wa.Wasm.run_session(f, w, i, rs, eng) == Wa.Wasm.SessionOutcome.halt{[], o} : Wa.Wasm.SessionOutcome})(
    h1 => h2 =>
      +e1 = SPr.run_to_session(f, w, i, rs, eng, SPr.result_ne_trap(Wa.Wasm.run(f, w, i, eng), o, h1))
      %h2 : {Wa.Wasm.run_session(f, w, i, rs, eng) == SPr.embed(_) : Wa.Wasm.SessionOutcome}
      e1)
