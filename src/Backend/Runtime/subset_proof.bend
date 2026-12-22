import Base
import ../../Shared/shared.bend as Sd
import ../../Wasm/shared/shared/syntax.bend as Sx
import ../../Wasm/shared/shared/memory.bend as Mm
import ../../Wasm/shared/decode.bend as Dc
import ../../Wasm/shared/valid.bend as Vd
import ../../Wasm/shared/exec.bend as Ex
import ../../Wasm/impl.bend as Wn
import ../Router/impl.bend as Rt
import ./proof.bend as RP

# Backend.Runtime.subset_proof
# ============================
#
# Proves README 2.5 Law 4 (`in_subset`) for BOTH single-turn `Wasm.run` AND
# multi-turn `Wasm.run_session`, universally for ANY valid Wasm 3.0 module
# exporting the 3-export host ABI (memory, alloc:(i32)->i32, run:(i32,i32)->i32)
# with no start function, and instantiates both for:
#   1. `RP.id_module_bytes()` (native 64-bit fast-path identity module)
#   2. `Rt.Router.emit_session_module()` (native 64-bit status=3 session module)

def SubP.is_unsup(o: Wn.Wasm.Outcome) -> Type:
  match o:
    case Wn.Wasm.Outcome.unsupported{}: Unit
    case _: Empty

def SubP.is_sunsup(o: Wn.Wasm.SessionOutcome) -> Type:
  match o:
    case Wn.Wasm.SessionOutcome.unsupported{}: Unit
    case _: Empty

def SubP.is_inv_unsup(r: Wn.Wasm.Invoked) -> Type:
  match r:
    case Wn.Wasm.Invoked.unsupported{}: Unit
    case _: Empty

def SubP.is_turn_unsup(t: Wn.Wasm.Turn) -> Type:
  match t:
    case Wn.Wasm.Turn.unsupported{}: Unit
    case _: Empty

def SubP.invoked_not_unsup(c: Wn.Wasm.Call, fx: Ex.Wasm.Fixed, h: {Wn.Wasm.invoked(c, fx) == Wn.Wasm.Invoked.unsupported{} : Wn.Wasm.Invoked}) -> Empty:
  match c:
    case Wn.Wasm.Call.done{vs, s, cs, n}:
      %Equal.sym(Wn.Wasm.Invoked, Wn.Wasm.Invoked.values{vs, Wn.Wasm.Instance{fx, s, cs}, n}, Wn.Wasm.Invoked.unsupported{}, h) : SubP.is_inv_unsup(_)
      Unit{}
    case Wn.Wasm.Call.trap{s, cs}:
      %Equal.sym(Wn.Wasm.Invoked, Wn.Wasm.Invoked.trap{Wn.Wasm.Instance{fx, s, cs}}, Wn.Wasm.Invoked.unsupported{}, h) : SubP.is_inv_unsup(_)
      Unit{}
    case Wn.Wasm.Call.exception{s, cs}:
      %Equal.sym(Wn.Wasm.Invoked, Wn.Wasm.Invoked.exception{Wn.Wasm.Instance{fx, s, cs}}, Wn.Wasm.Invoked.unsupported{}, h) : SubP.is_inv_unsup(_)
      Unit{}
    case Wn.Wasm.Call.out_of_stack{s, cs}:
      %Equal.sym(Wn.Wasm.Invoked, Wn.Wasm.Invoked.out_of_stack{Wn.Wasm.Instance{fx, s, cs}}, Wn.Wasm.Invoked.unsupported{}, h) : SubP.is_inv_unsup(_)
      Unit{}
    case Wn.Wasm.Call.not_done{}:
      %Equal.sym(Wn.Wasm.Invoked, Wn.Wasm.Invoked.not_done{}, Wn.Wasm.Invoked.unsupported{}, h) : SubP.is_inv_unsup(_)
      Unit{}

def SubP.dup_eq(-A: Data, -a: A, -b: A, h: {a == b : A}, -R: Type) -> ({a == b : A} -> {a == b : A} -> R) -> R:
  %h : ({a == _ : A} -> {a == _ : A} -> R) -> R
  k => k({==}, {==})

def SubP.mod_types(m: Sx.Wasm.Module) -> List<&2, Sx.Wasm.Functype>:
  match m:
    case Sx.Wasm.Module{ts, _, _, _, _, _, _, _, _, _}: ts

def SubP.mod_funcs(m: Sx.Wasm.Module) -> List<&2, Sx.Wasm.Func>:
  match m:
    case Sx.Wasm.Module{_, fs, _, _, _, _, _, _, _, _}: fs

def SubP.fixed_types_eq(m: Sx.Wasm.Module, can: List<&2, U32>, pgs: Word(64n), rel: Ex.Wasm.Relaxed) ->
  {Ex.Wasm.Fixed.types(Ex.Wasm.Fixed{m, can, pgs, rel}) == SubP.mod_types(m) : List<&2, Sx.Wasm.Functype>}:
  match m:
    case Sx.Wasm.Module{_, _, _, _, _, _, _, _, _, _}: {==}

def SubP.fixed_funcs_eq(m: Sx.Wasm.Module, can: List<&2, U32>, pgs: Word(64n), rel: Ex.Wasm.Relaxed) ->
  {Ex.Wasm.Fixed.funcs(Ex.Wasm.Fixed{m, can, pgs, rel}) == SubP.mod_funcs(m) : List<&2, Sx.Wasm.Func>}:
  match m:
    case Sx.Wasm.Module{_, _, _, _, _, _, _, _, _, _}: {==}

# Standard host ABI witness for a decoded Wasm.Module m (matching Emit.link)
def SubP.HostAbi(+m: Sx.Wasm.Module) -> Type:
  Sigma<{Wn.Wasm.module.start(m) == None{} : Maybe<&2, U32>}, _ =>
  Sigma<{Wn.Wasm.export(Wn.Wasm.module.exports(m), Wn.Wasm.name.memory()) == Some{Sx.Wasm.Externidx.memory{0}} : Maybe<&2, Sx.Wasm.Externidx>}, _ =>
  Sigma<{Wn.Wasm.export(Wn.Wasm.module.exports(m), Wn.Wasm.name.alloc()) == Some{Sx.Wasm.Externidx.func{0}} : Maybe<&2, Sx.Wasm.Externidx>}, _ =>
  Sigma<{Wn.Wasm.export(Wn.Wasm.module.exports(m), Wn.Wasm.name.run()) == Some{Sx.Wasm.Externidx.func{1}} : Maybe<&2, Sx.Wasm.Externidx>}, _ =>
  Sigma<List<&2, Sx.Wasm.Valtype>, ls0 => Sigma<List<&2, Sx.Wasm.Instr>, bd0 =>
    Sigma<{Ex.Wasm.at(Sx.Wasm.Func, SubP.mod_funcs(m), 0) == Some{Sx.Wasm.Func{0, ls0, bd0}} : Maybe<&2, Sx.Wasm.Func>}, _ =>
  Sigma<List<&2, Sx.Wasm.Valtype>, ls1 => Sigma<List<&2, Sx.Wasm.Instr>, bd1 =>
    Sigma<{Ex.Wasm.at(Sx.Wasm.Func, SubP.mod_funcs(m), 1) == Some{Sx.Wasm.Func{1, ls1, bd1}} : Maybe<&2, Sx.Wasm.Func>}, _ =>
  Sigma<{Ex.Wasm.at(Sx.Wasm.Functype, SubP.mod_types(m), 0) ==
         Some{Sx.Wasm.Functype{[Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}], [Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}]}} : Maybe<&2, Sx.Wasm.Functype>}, _ =>
        {Ex.Wasm.at(Sx.Wasm.Functype, SubP.mod_types(m), 1) ==
         Some{Sx.Wasm.Functype{[Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}, Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}], [Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}]}} : Maybe<&2, Sx.Wasm.Functype>}>>>>>>>>>>>

def SubP.run_read_if_ne_unsup(ok: Bool, is64: Bool, m: Mm.Wasm.Bytes, a: Word(64n), n: Word(32n)) ->
  {Wn.Wasm.run.read.if(ok, is64, m, a, n) != Wn.Wasm.Outcome.unsupported{} : Wn.Wasm.Outcome}:
  match ok:
    case True{}:
      h => (%Equal.sym(Wn.Wasm.Outcome, Wn.Wasm.Outcome.result{Wn.Wasm.mem.read_bytes(Word.to_nat(32n, n), is64, m, a)}, Wn.Wasm.Outcome.unsupported{}, h) : SubP.is_unsup(_); Unit{})
    case False{}:
      h => (%Equal.sym(Wn.Wasm.Outcome, Wn.Wasm.Outcome.trap{}, Wn.Wasm.Outcome.unsupported{}, h) : SubP.is_unsup(_); Unit{})

def SubP.run_output_if_ne_unsup(ok: Bool, bytes: Mm.Wasm.Bytes, a: U32, n: U32) ->
  {Wn.Wasm.run.output.if(ok, bytes, a, n) != Wn.Wasm.Outcome.unsupported{} : Wn.Wasm.Outcome}:
  match ok:
    case True{}:
      h => (%Equal.sym(Wn.Wasm.Outcome, Wn.Wasm.Outcome.result{Ex.Wasm.read.bytes(U32.to_nat(n), bytes, a)}, Wn.Wasm.Outcome.unsupported{}, h) : SubP.is_unsup(_); Unit{})
    case False{}:
      h => (%Equal.sym(Wn.Wasm.Outcome, Wn.Wasm.Outcome.trap{}, Wn.Wasm.Outcome.unsupported{}, h) : SubP.is_unsup(_); Unit{})

def SubP.run_output_of_ne_unsup(a: Maybe<&2, Word(32n)>, n: Maybe<&2, Word(32n)>, m: Mm.Wasm.Mem) ->
  {Wn.Wasm.run.output.of(a, n, m) != Wn.Wasm.Outcome.unsupported{} : Wn.Wasm.Outcome}:
  match a n m:
    case Some{+x} Some{+k} Mm.Wasm.Mem{+is64, +pages, _, +bytes}:
      SubP.run_read_if_ne_unsup(Mm.Wasm.Mem.fits(pages, Mm.Wasm.Mem.wide(Sd.Word.pad(32n, 32n, x)), Sd.Word.pad(32n, 32n, k)), is64, bytes, Sd.Word.pad(32n, 32n, x), k)
    case None{} _ _:
      h => (%Equal.sym(Wn.Wasm.Outcome, Wn.Wasm.Outcome.trap{}, Wn.Wasm.Outcome.unsupported{}, h) : SubP.is_unsup(_); Unit{})
    case Some{_} None{} _:
      h => (%Equal.sym(Wn.Wasm.Outcome, Wn.Wasm.Outcome.trap{}, Wn.Wasm.Outcome.unsupported{}, h) : SubP.is_unsup(_); Unit{})

def SubP.run_output_n_ne_unsup(+p: U32, +a: U32, r: Ex.Wasm.Peek<U32>) ->
  {Wn.Wasm.run.output.n(p, a, r) != Wn.Wasm.Outcome.unsupported{} : Wn.Wasm.Outcome}:
  match r:
    case Ex.Wasm.Peek{+n, +bs2}:
      SubP.run_output_if_ne_unsup(Ex.Wasm.fits(p, a, n), bs2, a, n)

def SubP.run_output_a_ne_unsup(+p: U32, r: Ex.Wasm.Peek<U32>) ->
  {Wn.Wasm.run.output.a(p, r) != Wn.Wasm.Outcome.unsupported{} : Wn.Wasm.Outcome}:
  match r:
    case Ex.Wasm.Peek{+a, +bs1}:
      SubP.run_output_n_ne_unsup(p, a, Ex.Wasm.read32(bs1, 4))

def SubP.run_output_at_ne_unsup(ok: Bool, +p: U32, bytes: Mm.Wasm.Bytes) ->
  {Wn.Wasm.run.output.at(ok, p, bytes) != Wn.Wasm.Outcome.unsupported{} : Wn.Wasm.Outcome}:
  match ok:
    case False{}:
      h => (%Equal.sym(Wn.Wasm.Outcome, Wn.Wasm.Outcome.trap{}, Wn.Wasm.Outcome.unsupported{}, h) : SubP.is_unsup(_); Unit{})
    case True{}:
      SubP.run_output_a_ne_unsup(p, Ex.Wasm.read32(bytes, 0))

def SubP.run_output_ne_unsup(m: Maybe<&2, Mm.Wasm.Mem>) ->
  {Wn.Wasm.run.output(m) != Wn.Wasm.Outcome.unsupported{} : Wn.Wasm.Outcome}:
  match m:
    case None{}:
      h => (%Equal.sym(Wn.Wasm.Outcome, Wn.Wasm.Outcome.trap{}, Wn.Wasm.Outcome.unsupported{}, h) : SubP.is_unsup(_); Unit{})
    case Some{Mm.Wasm.Mem{False{}, +pages, _, +bytes}}:
      SubP.run_output_at_ne_unsup(Ex.Wasm.fits(Ex.Wasm.u32(pages), 0, 8), Ex.Wasm.u32(pages), bytes)
    case Some{Mm.Wasm.Mem{True{}, +pages, +max, +bytes}}:
      SubP.run_output_of_ne_unsup(
        Mm.Wasm.Mem.load(4n, Mm.Wasm.Mem{True{}, pages, max, bytes}, Word.zero(64n), Word.zero(64n)),
        Mm.Wasm.Mem.load(4n, Mm.Wasm.Mem{True{}, pages, max, bytes}, Word.zero(64n), Sd.Word.from_nat(64n, 4n)),
        Mm.Wasm.Mem{True{}, pages, max, bytes})

def SubP.run_status_ne_unsup(z: Bool, o: Bool, tw: Bool, m: Maybe<&2, Mm.Wasm.Mem>) ->
  {Wn.Wasm.run.status(z, o, tw, m) != Wn.Wasm.Outcome.unsupported{} : Wn.Wasm.Outcome}:
  match z o tw:
    case True{} _ _:
      SubP.run_output_ne_unsup(m)
    case False{} True{} _:
      h => (%Equal.sym(Wn.Wasm.Outcome, Wn.Wasm.Outcome.out_of_memory{}, Wn.Wasm.Outcome.unsupported{}, h) : SubP.is_unsup(_); Unit{})
    case False{} False{} True{}:
      h => (%Equal.sym(Wn.Wasm.Outcome, Wn.Wasm.Outcome.no_result{}, Wn.Wasm.Outcome.unsupported{}, h) : SubP.is_unsup(_); Unit{})
    case False{} False{} False{}:
      h => (%Equal.sym(Wn.Wasm.Outcome, Wn.Wasm.Outcome.trap{}, Wn.Wasm.Outcome.unsupported{}, h) : SubP.is_unsup(_); Unit{})

def SubP.run_ran_ne_unsup(r: Wn.Wasm.Invoked, hne: {r != Wn.Wasm.Invoked.unsupported{} : Wn.Wasm.Invoked}) ->
  {Wn.Wasm.run.ran(r) != Wn.Wasm.Outcome.unsupported{} : Wn.Wasm.Outcome}:
  match r:
    case Wn.Wasm.Invoked.values{Nil{}, _, _}:
      h => (%Equal.sym(Wn.Wasm.Outcome, Wn.Wasm.Outcome.trap{}, Wn.Wasm.Outcome.unsupported{}, h) : SubP.is_unsup(_); Unit{})
    case Wn.Wasm.Invoked.values{Con{v, _}, inst, _}:
      match v:
        case Sx.Wasm.Value.i32{+s}:
          SubP.run_status_ne_unsup(U32.is_eq(s, 0), U32.is_eq(s, 1), U32.is_eq(s, 2), Wn.Wasm.run.mem(inst))
        case Sx.Wasm.Value.i64{_}:
          h => (%Equal.sym(Wn.Wasm.Outcome, Wn.Wasm.Outcome.trap{}, Wn.Wasm.Outcome.unsupported{}, h) : SubP.is_unsup(_); Unit{})
        case Sx.Wasm.Value.f32{_}:
          h => (%Equal.sym(Wn.Wasm.Outcome, Wn.Wasm.Outcome.trap{}, Wn.Wasm.Outcome.unsupported{}, h) : SubP.is_unsup(_); Unit{})
        case Sx.Wasm.Value.f64{_}:
          h => (%Equal.sym(Wn.Wasm.Outcome, Wn.Wasm.Outcome.trap{}, Wn.Wasm.Outcome.unsupported{}, h) : SubP.is_unsup(_); Unit{})
        case Sx.Wasm.Value.v128{_}:
          h => (%Equal.sym(Wn.Wasm.Outcome, Wn.Wasm.Outcome.trap{}, Wn.Wasm.Outcome.unsupported{}, h) : SubP.is_unsup(_); Unit{})
        case Sx.Wasm.Value.null{_}:
          h => (%Equal.sym(Wn.Wasm.Outcome, Wn.Wasm.Outcome.trap{}, Wn.Wasm.Outcome.unsupported{}, h) : SubP.is_unsup(_); Unit{})
        case Sx.Wasm.Value.func{_}:
          h => (%Equal.sym(Wn.Wasm.Outcome, Wn.Wasm.Outcome.trap{}, Wn.Wasm.Outcome.unsupported{}, h) : SubP.is_unsup(_); Unit{})
        case Sx.Wasm.Value.exn{_}:
          h => (%Equal.sym(Wn.Wasm.Outcome, Wn.Wasm.Outcome.trap{}, Wn.Wasm.Outcome.unsupported{}, h) : SubP.is_unsup(_); Unit{})
        case Sx.Wasm.Value.extern{_}:
          h => (%Equal.sym(Wn.Wasm.Outcome, Wn.Wasm.Outcome.trap{}, Wn.Wasm.Outcome.unsupported{}, h) : SubP.is_unsup(_); Unit{})
    case Wn.Wasm.Invoked.trap{_}:
      h => (%Equal.sym(Wn.Wasm.Outcome, Wn.Wasm.Outcome.trap{}, Wn.Wasm.Outcome.unsupported{}, h) : SubP.is_unsup(_); Unit{})
    case Wn.Wasm.Invoked.exception{_}:
      h => (%Equal.sym(Wn.Wasm.Outcome, Wn.Wasm.Outcome.trap{}, Wn.Wasm.Outcome.unsupported{}, h) : SubP.is_unsup(_); Unit{})
    case Wn.Wasm.Invoked.out_of_stack{_}:
      h => (%Equal.sym(Wn.Wasm.Outcome, Wn.Wasm.Outcome.out_of_stack{}, Wn.Wasm.Outcome.unsupported{}, h) : SubP.is_unsup(_); Unit{})
    case Wn.Wasm.Invoked.not_done{}:
      h => (%Equal.sym(Wn.Wasm.Outcome, Wn.Wasm.Outcome.not_done{}, Wn.Wasm.Outcome.unsupported{}, h) : SubP.is_unsup(_); Unit{})
    case Wn.Wasm.Invoked.unsupported{}:
      h => hne({==})

def SubP.invoke_run_ne_unsup(
  +f: Nat, +m: Sx.Wasm.Module, +can: List<&2, U32>, +pgs: Word(64n), +rel: Ex.Wasm.Relaxed,
  +s: Ex.Wasm.Store, +cs: List<&2, Nat>, +a: U32, +n: U32,
  hexp: {Wn.Wasm.export(Wn.Wasm.module.exports(m), Wn.Wasm.name.run()) == Some{Sx.Wasm.Externidx.func{1}} : Maybe<&2, Sx.Wasm.Externidx>},
  +ls1: List<&2, Sx.Wasm.Valtype>, +bd1: List<&2, Sx.Wasm.Instr>,
  hf1: {Ex.Wasm.at(Sx.Wasm.Func, SubP.mod_funcs(m), 1) == Some{Sx.Wasm.Func{1, ls1, bd1}} : Maybe<&2, Sx.Wasm.Func>},
  ht1: {Ex.Wasm.at(Sx.Wasm.Functype, SubP.mod_types(m), 1) ==
        Some{Sx.Wasm.Functype{[Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}, Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}], [Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}]}} : Maybe<&2, Sx.Wasm.Functype>}
) -> {Wn.Wasm.invoke(f, Wn.Wasm.Instance{Ex.Wasm.Fixed{m, can, pgs, rel}, s, cs}, Wn.Wasm.name.run(), [Sx.Wasm.Value.i32{a}, Sx.Wasm.Value.i32{n}]) != Wn.Wasm.Invoked.unsupported{} : Wn.Wasm.Invoked}:
  +fx = {Ex.Wasm.Fixed{m, can, pgs, rel} : Ex.Wasm.Fixed}
  %Equal.sym(Maybe<&2, Sx.Wasm.Externidx>, Wn.Wasm.export(Wn.Wasm.module.exports(m), Wn.Wasm.name.run()), Some{Sx.Wasm.Externidx.func{1}}, hexp) :
    {Wn.Wasm.invoke.found(_, f, fx, [Sx.Wasm.Value.i32{a}, Sx.Wasm.Value.i32{n}], s, cs) != Wn.Wasm.Invoked.unsupported{} : Wn.Wasm.Invoked}
  %Equal.sym(List<&2, Sx.Wasm.Func>, Ex.Wasm.Fixed.funcs(fx), SubP.mod_funcs(m), SubP.fixed_funcs_eq(m, can, pgs, rel)) :
    {Wn.Wasm.invoke.func(Ex.Wasm.at(Sx.Wasm.Func, _, 1), f, fx, [Sx.Wasm.Value.i32{a}, Sx.Wasm.Value.i32{n}], s, cs) != Wn.Wasm.Invoked.unsupported{} : Wn.Wasm.Invoked}
  %Equal.sym(Maybe<&2, Sx.Wasm.Func>, Ex.Wasm.at(Sx.Wasm.Func, SubP.mod_funcs(m), 1), Some{Sx.Wasm.Func{1, ls1, bd1}}, hf1) :
    {Wn.Wasm.invoke.func(_, f, fx, [Sx.Wasm.Value.i32{a}, Sx.Wasm.Value.i32{n}], s, cs) != Wn.Wasm.Invoked.unsupported{} : Wn.Wasm.Invoked}
  %Equal.sym(List<&2, Sx.Wasm.Functype>, Ex.Wasm.Fixed.types(fx), SubP.mod_types(m), SubP.fixed_types_eq(m, can, pgs, rel)) :
    {Wn.Wasm.invoke.typed(Ex.Wasm.at(Sx.Wasm.Functype, _, 1), Sx.Wasm.Func{1, ls1, bd1}, f, fx, [Sx.Wasm.Value.i32{a}, Sx.Wasm.Value.i32{n}], s, cs) != Wn.Wasm.Invoked.unsupported{} : Wn.Wasm.Invoked}
  %Equal.sym(Maybe<&2, Sx.Wasm.Functype>, Ex.Wasm.at(Sx.Wasm.Functype, SubP.mod_types(m), 1),
    Some{Sx.Wasm.Functype{[Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}, Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}], [Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}]}}, ht1) :
    {Wn.Wasm.invoke.typed(_, Sx.Wasm.Func{1, ls1, bd1}, f, fx, [Sx.Wasm.Value.i32{a}, Sx.Wasm.Value.i32{n}], s, cs) != Wn.Wasm.Invoked.unsupported{} : Wn.Wasm.Invoked}
  h => SubP.invoked_not_unsup(Wn.Wasm.call(f, fx, 1n, Sx.Wasm.Func{1, ls1, bd1}, [Sx.Wasm.Value.i32{a}, Sx.Wasm.Value.i32{n}], s, cs), fx, h)

def SubP.run_written_ne_unsup(
  mm: Maybe<&2, Mm.Wasm.Mem>, +f: Nat, +m: Sx.Wasm.Module, +can: List<&2, U32>, +pgs: Word(64n), +rel: Ex.Wasm.Relaxed,
  +s: Ex.Wasm.Store, +cs: List<&2, Nat>, +a: U32, +n: U32,
  hrun: @+f2: Nat -> @+s2: Ex.Wasm.Store -> @+cs2: List<&2, Nat> -> @+a2: U32 -> @+n2: U32 ->
    {Wn.Wasm.invoke(f2, Wn.Wasm.Instance{Ex.Wasm.Fixed{m, can, pgs, rel}, s2, cs2}, Wn.Wasm.name.run(), [Sx.Wasm.Value.i32{a2}, Sx.Wasm.Value.i32{n2}]) != Wn.Wasm.Invoked.unsupported{} : Wn.Wasm.Invoked}
) -> {Wn.Wasm.run.written(mm, f, Wn.Wasm.Instance{Ex.Wasm.Fixed{m, can, pgs, rel}, s, cs}, a, n) != Wn.Wasm.Outcome.unsupported{} : Wn.Wasm.Outcome}:
  match mm:
    case None{}:
      h => (%Equal.sym(Wn.Wasm.Outcome, Wn.Wasm.Outcome.trap{}, Wn.Wasm.Outcome.unsupported{}, h) : SubP.is_unsup(_); Unit{})
    case Some{mem}:
      +fx = {Ex.Wasm.Fixed{m, can, pgs, rel} : Ex.Wasm.Fixed}
      +s2 = Ex.Wasm.Store.with_mem(s, Maybe.default(&2, U32, Wn.Wasm.host.index(fx), 0), mem)
      SubP.run_ran_ne_unsup(Wn.Wasm.invoke(f, Wn.Wasm.Instance{fx, s2, cs}, Wn.Wasm.name.run(), [Sx.Wasm.Value.i32{a}, Sx.Wasm.Value.i32{n}]),
        hrun(f, s2, cs, a, n))

def SubP.run_written32_ne_unsup(
  ok: Bool, +f: Nat, +m: Sx.Wasm.Module, +can: List<&2, U32>, +pgs: Word(64n), +rel: Ex.Wasm.Relaxed,
  +s: Ex.Wasm.Store, +cs: List<&2, Nat>, +mem: Mm.Wasm.Mem, +a: U32, +n: U32,
  hrun: @+f2: Nat -> @+s2: Ex.Wasm.Store -> @+cs2: List<&2, Nat> -> @+a2: U32 -> @+n2: U32 ->
    {Wn.Wasm.invoke(f2, Wn.Wasm.Instance{Ex.Wasm.Fixed{m, can, pgs, rel}, s2, cs2}, Wn.Wasm.name.run(), [Sx.Wasm.Value.i32{a2}, Sx.Wasm.Value.i32{n2}]) != Wn.Wasm.Invoked.unsupported{} : Wn.Wasm.Invoked}
) -> {Wn.Wasm.run.written32(ok, f, Wn.Wasm.Instance{Ex.Wasm.Fixed{m, can, pgs, rel}, s, cs}, mem, a, n) != Wn.Wasm.Outcome.unsupported{} : Wn.Wasm.Outcome}:
  match ok:
    case False{}:
      h => (%Equal.sym(Wn.Wasm.Outcome, Wn.Wasm.Outcome.trap{}, Wn.Wasm.Outcome.unsupported{}, h) : SubP.is_unsup(_); Unit{})
    case True{}:
      SubP.run_written_ne_unsup(Some{mem}, f, m, can, pgs, rel, s, cs, a, n, hrun)

def SubP.run_input_of_ne_unsup(
  mm: Maybe<&2, Mm.Wasm.Mem>, +f: Nat, +m: Sx.Wasm.Module, +can: List<&2, U32>, +pgs: Word(64n), +rel: Ex.Wasm.Relaxed,
  +s: Ex.Wasm.Store, +cs: List<&2, Nat>, +a: U32, +n: U32, +i: List<&2, Word(8n)>,
  hrun: @+f2: Nat -> @+s2: Ex.Wasm.Store -> @+cs2: List<&2, Nat> -> @+a2: U32 -> @+n2: U32 ->
    {Wn.Wasm.invoke(f2, Wn.Wasm.Instance{Ex.Wasm.Fixed{m, can, pgs, rel}, s2, cs2}, Wn.Wasm.name.run(), [Sx.Wasm.Value.i32{a2}, Sx.Wasm.Value.i32{n2}]) != Wn.Wasm.Invoked.unsupported{} : Wn.Wasm.Invoked}
) -> {Wn.Wasm.run.input.of(mm, f, Wn.Wasm.Instance{Ex.Wasm.Fixed{m, can, pgs, rel}, s, cs}, a, n, i) != Wn.Wasm.Outcome.unsupported{} : Wn.Wasm.Outcome}:
  match mm:
    case None{}:
      h => (%Equal.sym(Wn.Wasm.Outcome, Wn.Wasm.Outcome.trap{}, Wn.Wasm.Outcome.unsupported{}, h) : SubP.is_unsup(_); Unit{})
    case Some{Mm.Wasm.Mem{False{}, +pages, max, bytes}}:
      SubP.run_written32_ne_unsup(Ex.Wasm.fits(Ex.Wasm.u32(pages), a, n), f, m, can, pgs, rel, s, cs,
        Mm.Wasm.Mem{False{}, pages, max, Ex.Wasm.write.bytes(i, a, bytes)}, a, n, hrun)
    case Some{Mm.Wasm.Mem{True{}, pages, max, bytes}}:
      SubP.run_written_ne_unsup(Mm.Wasm.Mem.write(Mm.Wasm.Mem{True{}, pages, max, bytes}, Ex.Wasm.w64(a), i),
        f, m, can, pgs, rel, s, cs, a, n, hrun)

def SubP.run_alloced_if_ne_unsup(
  full: Bool, +f: Nat, +m: Sx.Wasm.Module, +can: List<&2, U32>, +pgs: Word(64n), +rel: Ex.Wasm.Relaxed,
  +s: Ex.Wasm.Store, +cs: List<&2, Nat>, +a: U32, +n: U32, +i: List<&2, Word(8n)>,
  hrun: @+f2: Nat -> @+s2: Ex.Wasm.Store -> @+cs2: List<&2, Nat> -> @+a2: U32 -> @+n2: U32 ->
    {Wn.Wasm.invoke(f2, Wn.Wasm.Instance{Ex.Wasm.Fixed{m, can, pgs, rel}, s2, cs2}, Wn.Wasm.name.run(), [Sx.Wasm.Value.i32{a2}, Sx.Wasm.Value.i32{n2}]) != Wn.Wasm.Invoked.unsupported{} : Wn.Wasm.Invoked}
) -> {Wn.Wasm.run.alloced.if(full, f, Wn.Wasm.Instance{Ex.Wasm.Fixed{m, can, pgs, rel}, s, cs}, a, n, i) != Wn.Wasm.Outcome.unsupported{} : Wn.Wasm.Outcome}:
  match full:
    case True{}:
      h => (%Equal.sym(Wn.Wasm.Outcome, Wn.Wasm.Outcome.out_of_memory{}, Wn.Wasm.Outcome.unsupported{}, h) : SubP.is_unsup(_); Unit{})
    case False{}:
      SubP.run_input_of_ne_unsup(Wn.Wasm.run.mem(Wn.Wasm.Instance{Ex.Wasm.Fixed{m, can, pgs, rel}, s, cs}), f, m, can, pgs, rel, s, cs, a, n, i, hrun)

def SubP.run_alloced_call_ne_unsup(
  c: Wn.Wasm.Call, +f: Nat, +m: Sx.Wasm.Module, +can: List<&2, U32>, +pgs: Word(64n), +rel: Ex.Wasm.Relaxed,
  +n: U32, +i: List<&2, Word(8n)>,
  hrun: @+f2: Nat -> @+s2: Ex.Wasm.Store -> @+cs2: List<&2, Nat> -> @+a2: U32 -> @+n2: U32 ->
    {Wn.Wasm.invoke(f2, Wn.Wasm.Instance{Ex.Wasm.Fixed{m, can, pgs, rel}, s2, cs2}, Wn.Wasm.name.run(), [Sx.Wasm.Value.i32{a2}, Sx.Wasm.Value.i32{n2}]) != Wn.Wasm.Invoked.unsupported{} : Wn.Wasm.Invoked}
) -> {Wn.Wasm.run.alloced(Wn.Wasm.invoked(c, Ex.Wasm.Fixed{m, can, pgs, rel}), f, n, i) != Wn.Wasm.Outcome.unsupported{} : Wn.Wasm.Outcome}:
  match c:
    case Wn.Wasm.Call.done{Nil{}, _, _, _}:
      h => (%Equal.sym(Wn.Wasm.Outcome, Wn.Wasm.Outcome.trap{}, Wn.Wasm.Outcome.unsupported{}, h) : SubP.is_unsup(_); Unit{})
    case Wn.Wasm.Call.done{Con{v, _}, s, cs, used}:
      match v:
        case Sx.Wasm.Value.i32{+a}:
          SubP.run_alloced_if_ne_unsup(U32.is_eq(a, 4294967295), Nat.sub(f, used), m, can, pgs, rel, s, cs, a, n, i, hrun)
        case Sx.Wasm.Value.i64{_}:
          h => (%Equal.sym(Wn.Wasm.Outcome, Wn.Wasm.Outcome.trap{}, Wn.Wasm.Outcome.unsupported{}, h) : SubP.is_unsup(_); Unit{})
        case Sx.Wasm.Value.f32{_}:
          h => (%Equal.sym(Wn.Wasm.Outcome, Wn.Wasm.Outcome.trap{}, Wn.Wasm.Outcome.unsupported{}, h) : SubP.is_unsup(_); Unit{})
        case Sx.Wasm.Value.f64{_}:
          h => (%Equal.sym(Wn.Wasm.Outcome, Wn.Wasm.Outcome.trap{}, Wn.Wasm.Outcome.unsupported{}, h) : SubP.is_unsup(_); Unit{})
        case Sx.Wasm.Value.v128{_}:
          h => (%Equal.sym(Wn.Wasm.Outcome, Wn.Wasm.Outcome.trap{}, Wn.Wasm.Outcome.unsupported{}, h) : SubP.is_unsup(_); Unit{})
        case Sx.Wasm.Value.null{_}:
          h => (%Equal.sym(Wn.Wasm.Outcome, Wn.Wasm.Outcome.trap{}, Wn.Wasm.Outcome.unsupported{}, h) : SubP.is_unsup(_); Unit{})
        case Sx.Wasm.Value.func{_}:
          h => (%Equal.sym(Wn.Wasm.Outcome, Wn.Wasm.Outcome.trap{}, Wn.Wasm.Outcome.unsupported{}, h) : SubP.is_unsup(_); Unit{})
        case Sx.Wasm.Value.exn{_}:
          h => (%Equal.sym(Wn.Wasm.Outcome, Wn.Wasm.Outcome.trap{}, Wn.Wasm.Outcome.unsupported{}, h) : SubP.is_unsup(_); Unit{})
        case Sx.Wasm.Value.extern{_}:
          h => (%Equal.sym(Wn.Wasm.Outcome, Wn.Wasm.Outcome.trap{}, Wn.Wasm.Outcome.unsupported{}, h) : SubP.is_unsup(_); Unit{})
    case Wn.Wasm.Call.trap{_, _}:
      h => (%Equal.sym(Wn.Wasm.Outcome, Wn.Wasm.Outcome.trap{}, Wn.Wasm.Outcome.unsupported{}, h) : SubP.is_unsup(_); Unit{})
    case Wn.Wasm.Call.exception{_, _}:
      h => (%Equal.sym(Wn.Wasm.Outcome, Wn.Wasm.Outcome.trap{}, Wn.Wasm.Outcome.unsupported{}, h) : SubP.is_unsup(_); Unit{})
    case Wn.Wasm.Call.out_of_stack{_, _}:
      h => (%Equal.sym(Wn.Wasm.Outcome, Wn.Wasm.Outcome.out_of_stack{}, Wn.Wasm.Outcome.unsupported{}, h) : SubP.is_unsup(_); Unit{})
    case Wn.Wasm.Call.not_done{}:
      h => (%Equal.sym(Wn.Wasm.Outcome, Wn.Wasm.Outcome.not_done{}, Wn.Wasm.Outcome.unsupported{}, h) : SubP.is_unsup(_); Unit{})

def SubP.run_sized_ne_unsup(
  ln: Maybe<&2, U32>, +f: Nat, +m: Sx.Wasm.Module, +can: List<&2, U32>, +pgs: Word(64n), +rel: Ex.Wasm.Relaxed,
  +s: Ex.Wasm.Store, +cs: List<&2, Nat>, +i: List<&2, Word(8n)>,
  haexp: {Wn.Wasm.export(Wn.Wasm.module.exports(m), Wn.Wasm.name.alloc()) == Some{Sx.Wasm.Externidx.func{0}} : Maybe<&2, Sx.Wasm.Externidx>},
  +ls0: List<&2, Sx.Wasm.Valtype>, +bd0: List<&2, Sx.Wasm.Instr>,
  hf0: {Ex.Wasm.at(Sx.Wasm.Func, SubP.mod_funcs(m), 0) == Some{Sx.Wasm.Func{0, ls0, bd0}} : Maybe<&2, Sx.Wasm.Func>},
  ht0: {Ex.Wasm.at(Sx.Wasm.Functype, SubP.mod_types(m), 0) ==
        Some{Sx.Wasm.Functype{[Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}], [Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}]}} : Maybe<&2, Sx.Wasm.Functype>},
  hrun: @+f2: Nat -> @+s2: Ex.Wasm.Store -> @+cs2: List<&2, Nat> -> @+a2: U32 -> @+n2: U32 ->
    {Wn.Wasm.invoke(f2, Wn.Wasm.Instance{Ex.Wasm.Fixed{m, can, pgs, rel}, s2, cs2}, Wn.Wasm.name.run(), [Sx.Wasm.Value.i32{a2}, Sx.Wasm.Value.i32{n2}]) != Wn.Wasm.Invoked.unsupported{} : Wn.Wasm.Invoked}
) -> {Wn.Wasm.run.sized(ln, f, Wn.Wasm.Instance{Ex.Wasm.Fixed{m, can, pgs, rel}, s, cs}, i) != Wn.Wasm.Outcome.unsupported{} : Wn.Wasm.Outcome}:
  match ln:
    case None{}:
      h => (%Equal.sym(Wn.Wasm.Outcome, Wn.Wasm.Outcome.out_of_memory{}, Wn.Wasm.Outcome.unsupported{}, h) : SubP.is_unsup(_); Unit{})
    case Some{+k}:
      +fx = {Ex.Wasm.Fixed{m, can, pgs, rel} : Ex.Wasm.Fixed}
      %Equal.sym(Maybe<&2, Sx.Wasm.Externidx>, Wn.Wasm.export(Wn.Wasm.module.exports(m), Wn.Wasm.name.alloc()), Some{Sx.Wasm.Externidx.func{0}}, haexp) :
        {Wn.Wasm.run.alloced(Wn.Wasm.invoke.found(_, f, fx, [Sx.Wasm.Value.i32{k}], s, cs), f, k, i) != Wn.Wasm.Outcome.unsupported{} : Wn.Wasm.Outcome}
      %Equal.sym(List<&2, Sx.Wasm.Func>, Ex.Wasm.Fixed.funcs(fx), SubP.mod_funcs(m), SubP.fixed_funcs_eq(m, can, pgs, rel)) :
        {Wn.Wasm.run.alloced(Wn.Wasm.invoke.func(Ex.Wasm.at(Sx.Wasm.Func, _, 0), f, fx, [Sx.Wasm.Value.i32{k}], s, cs), f, k, i) != Wn.Wasm.Outcome.unsupported{} : Wn.Wasm.Outcome}
      %Equal.sym(Maybe<&2, Sx.Wasm.Func>, Ex.Wasm.at(Sx.Wasm.Func, SubP.mod_funcs(m), 0), Some{Sx.Wasm.Func{0, ls0, bd0}}, hf0) :
        {Wn.Wasm.run.alloced(Wn.Wasm.invoke.func(_, f, fx, [Sx.Wasm.Value.i32{k}], s, cs), f, k, i) != Wn.Wasm.Outcome.unsupported{} : Wn.Wasm.Outcome}
      %Equal.sym(List<&2, Sx.Wasm.Functype>, Ex.Wasm.Fixed.types(fx), SubP.mod_types(m), SubP.fixed_types_eq(m, can, pgs, rel)) :
        {Wn.Wasm.run.alloced(Wn.Wasm.invoke.typed(Ex.Wasm.at(Sx.Wasm.Functype, _, 0), Sx.Wasm.Func{0, ls0, bd0}, f, fx, [Sx.Wasm.Value.i32{k}], s, cs), f, k, i) != Wn.Wasm.Outcome.unsupported{} : Wn.Wasm.Outcome}
      %Equal.sym(Maybe<&2, Sx.Wasm.Functype>, Ex.Wasm.at(Sx.Wasm.Functype, SubP.mod_types(m), 0),
        Some{Sx.Wasm.Functype{[Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}], [Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}]}}, ht0) :
        {Wn.Wasm.run.alloced(Wn.Wasm.invoke.typed(_, Sx.Wasm.Func{0, ls0, bd0}, f, fx, [Sx.Wasm.Value.i32{k}], s, cs), f, k, i) != Wn.Wasm.Outcome.unsupported{} : Wn.Wasm.Outcome}
      SubP.run_alloced_call_ne_unsup(Wn.Wasm.call(f, fx, 1n, Sx.Wasm.Func{0, ls0, bd0}, [Sx.Wasm.Value.i32{k}], s, cs), f, m, can, pgs, rel, k, i, hrun)

def SubP.is_host_true(
  +m: Sx.Wasm.Module, +can: List<&2, U32>, +pgs: Word(64n), +rel: Ex.Wasm.Relaxed,
  +s: Ex.Wasm.Store, +cs: List<&2, Nat>,
  hmexp: {Wn.Wasm.export(Wn.Wasm.module.exports(m), Wn.Wasm.name.memory()) == Some{Sx.Wasm.Externidx.memory{0}} : Maybe<&2, Sx.Wasm.Externidx>},
  haexp: {Wn.Wasm.export(Wn.Wasm.module.exports(m), Wn.Wasm.name.alloc()) == Some{Sx.Wasm.Externidx.func{0}} : Maybe<&2, Sx.Wasm.Externidx>},
  hrexp: {Wn.Wasm.export(Wn.Wasm.module.exports(m), Wn.Wasm.name.run()) == Some{Sx.Wasm.Externidx.func{1}} : Maybe<&2, Sx.Wasm.Externidx>},
  +ls0: List<&2, Sx.Wasm.Valtype>, +bd0: List<&2, Sx.Wasm.Instr>,
  hf0: {Ex.Wasm.at(Sx.Wasm.Func, SubP.mod_funcs(m), 0) == Some{Sx.Wasm.Func{0, ls0, bd0}} : Maybe<&2, Sx.Wasm.Func>},
  +ls1: List<&2, Sx.Wasm.Valtype>, +bd1: List<&2, Sx.Wasm.Instr>,
  hf1: {Ex.Wasm.at(Sx.Wasm.Func, SubP.mod_funcs(m), 1) == Some{Sx.Wasm.Func{1, ls1, bd1}} : Maybe<&2, Sx.Wasm.Func>},
  ht0: {Ex.Wasm.at(Sx.Wasm.Functype, SubP.mod_types(m), 0) ==
        Some{Sx.Wasm.Functype{[Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}], [Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}]}} : Maybe<&2, Sx.Wasm.Functype>},
  ht1: {Ex.Wasm.at(Sx.Wasm.Functype, SubP.mod_types(m), 1) ==
        Some{Sx.Wasm.Functype{[Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}, Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}], [Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}]}} : Maybe<&2, Sx.Wasm.Functype>}
) -> {Wn.Wasm.run.is_host(Wn.Wasm.Instance{Ex.Wasm.Fixed{m, can, pgs, rel}, s, cs}) == True{} : Bool}:
  +fx = {Ex.Wasm.Fixed{m, can, pgs, rel} : Ex.Wasm.Fixed}
  +es = Wn.Wasm.module.exports(m)
  %Equal.sym(Maybe<&2, Sx.Wasm.Externidx>, Wn.Wasm.export(es, Wn.Wasm.name.memory()), Some{Sx.Wasm.Externidx.memory{0}}, hmexp) :
    {Maybe.is_some(&2, U32, Wn.Wasm.host.memory(_)) &&
     Wn.Wasm.host.func(fx, Wn.Wasm.export(es, Wn.Wasm.name.alloc()), 1n, 1n) &&
     Wn.Wasm.host.func(fx, Wn.Wasm.export(es, Wn.Wasm.name.run()), 2n, 1n) == True{} : Bool}
  %Equal.sym(Maybe<&2, Sx.Wasm.Externidx>, Wn.Wasm.export(es, Wn.Wasm.name.alloc()), Some{Sx.Wasm.Externidx.func{0}}, haexp) :
    {Wn.Wasm.host.func(fx, _, 1n, 1n) && Wn.Wasm.host.func(fx, Wn.Wasm.export(es, Wn.Wasm.name.run()), 2n, 1n) == True{} : Bool}
  %Equal.sym(List<&2, Sx.Wasm.Func>, Ex.Wasm.Fixed.funcs(fx), SubP.mod_funcs(m), SubP.fixed_funcs_eq(m, can, pgs, rel)) :
    {Wn.Wasm.host.type(Ex.Wasm.at(Sx.Wasm.Func, _, 0), fx, 1n, 1n) && Wn.Wasm.host.func(fx, Wn.Wasm.export(es, Wn.Wasm.name.run()), 2n, 1n) == True{} : Bool}
  %Equal.sym(Maybe<&2, Sx.Wasm.Func>, Ex.Wasm.at(Sx.Wasm.Func, SubP.mod_funcs(m), 0), Some{Sx.Wasm.Func{0, ls0, bd0}}, hf0) :
    {Wn.Wasm.host.type(_, fx, 1n, 1n) && Wn.Wasm.host.func(fx, Wn.Wasm.export(es, Wn.Wasm.name.run()), 2n, 1n) == True{} : Bool}
  %Equal.sym(List<&2, Sx.Wasm.Functype>, Ex.Wasm.Fixed.types(fx), SubP.mod_types(m), SubP.fixed_types_eq(m, can, pgs, rel)) :
    {Wn.Wasm.host.functype(Ex.Wasm.at(Sx.Wasm.Functype, _, 0), 1n, 1n) && Wn.Wasm.host.func(fx, Wn.Wasm.export(es, Wn.Wasm.name.run()), 2n, 1n) == True{} : Bool}
  %Equal.sym(Maybe<&2, Sx.Wasm.Functype>, Ex.Wasm.at(Sx.Wasm.Functype, SubP.mod_types(m), 0),
    Some{Sx.Wasm.Functype{[Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}], [Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}]}}, ht0) :
    {Wn.Wasm.host.functype(_, 1n, 1n) && Wn.Wasm.host.func(fx, Wn.Wasm.export(es, Wn.Wasm.name.run()), 2n, 1n) == True{} : Bool}
  %Equal.sym(Maybe<&2, Sx.Wasm.Externidx>, Wn.Wasm.export(es, Wn.Wasm.name.run()), Some{Sx.Wasm.Externidx.func{1}}, hrexp) :
    {Wn.Wasm.host.func(fx, _, 2n, 1n) == True{} : Bool}
  %Equal.sym(List<&2, Sx.Wasm.Func>, Ex.Wasm.Fixed.funcs(fx), SubP.mod_funcs(m), SubP.fixed_funcs_eq(m, can, pgs, rel)) :
    {Wn.Wasm.host.type(Ex.Wasm.at(Sx.Wasm.Func, _, 1), fx, 2n, 1n) == True{} : Bool}
  %Equal.sym(Maybe<&2, Sx.Wasm.Func>, Ex.Wasm.at(Sx.Wasm.Func, SubP.mod_funcs(m), 1), Some{Sx.Wasm.Func{1, ls1, bd1}}, hf1) :
    {Wn.Wasm.host.type(_, fx, 2n, 1n) == True{} : Bool}
  %Equal.sym(List<&2, Sx.Wasm.Functype>, Ex.Wasm.Fixed.types(fx), SubP.mod_types(m), SubP.fixed_types_eq(m, can, pgs, rel)) :
    {Wn.Wasm.host.functype(Ex.Wasm.at(Sx.Wasm.Functype, _, 1), 2n, 1n) == True{} : Bool}
  %Equal.sym(Maybe<&2, Sx.Wasm.Functype>, Ex.Wasm.at(Sx.Wasm.Functype, SubP.mod_types(m), 1),
    Some{Sx.Wasm.Functype{[Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}, Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}], [Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}]}}, ht1) :
    {Wn.Wasm.host.functype(_, 2n, 1n) == True{} : Bool}
  {==}

def SubP.run_stored_ne_unsup(
  ms: Maybe<&2, Ex.Wasm.Store>, +f: Nat, +m: Sx.Wasm.Module, +can: List<&2, U32>, +pgs: Word(64n), +rel: Ex.Wasm.Relaxed,
  +cs: List<&2, Nat>, +i: List<&2, Word(8n)>,
  hst: {Wn.Wasm.module.start(m) == None{} : Maybe<&2, U32>},
  hmexp: {Wn.Wasm.export(Wn.Wasm.module.exports(m), Wn.Wasm.name.memory()) == Some{Sx.Wasm.Externidx.memory{0}} : Maybe<&2, Sx.Wasm.Externidx>},
  haexp: {Wn.Wasm.export(Wn.Wasm.module.exports(m), Wn.Wasm.name.alloc()) == Some{Sx.Wasm.Externidx.func{0}} : Maybe<&2, Sx.Wasm.Externidx>},
  hrexp: {Wn.Wasm.export(Wn.Wasm.module.exports(m), Wn.Wasm.name.run()) == Some{Sx.Wasm.Externidx.func{1}} : Maybe<&2, Sx.Wasm.Externidx>},
  +ls0: List<&2, Sx.Wasm.Valtype>, +bd0: List<&2, Sx.Wasm.Instr>,
  hf0: {Ex.Wasm.at(Sx.Wasm.Func, SubP.mod_funcs(m), 0) == Some{Sx.Wasm.Func{0, ls0, bd0}} : Maybe<&2, Sx.Wasm.Func>},
  +ls1: List<&2, Sx.Wasm.Valtype>, +bd1: List<&2, Sx.Wasm.Instr>,
  hf1: {Ex.Wasm.at(Sx.Wasm.Func, SubP.mod_funcs(m), 1) == Some{Sx.Wasm.Func{1, ls1, bd1}} : Maybe<&2, Sx.Wasm.Func>},
  ht0: {Ex.Wasm.at(Sx.Wasm.Functype, SubP.mod_types(m), 0) ==
        Some{Sx.Wasm.Functype{[Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}], [Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}]}} : Maybe<&2, Sx.Wasm.Functype>},
  ht1: {Ex.Wasm.at(Sx.Wasm.Functype, SubP.mod_types(m), 1) ==
        Some{Sx.Wasm.Functype{[Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}, Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}], [Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}]}} : Maybe<&2, Sx.Wasm.Functype>}
) -> {Wn.Wasm.run.made(f, Wn.Wasm.instantiate.stored(ms, f, Ex.Wasm.Fixed{m, can, pgs, rel}, Wn.Wasm.module.start(m), cs), i) != Wn.Wasm.Outcome.unsupported{} : Wn.Wasm.Outcome}:
  match ms:
    case None{}:
      h => (%Equal.sym(Wn.Wasm.Outcome, Wn.Wasm.Outcome.trap{}, Wn.Wasm.Outcome.unsupported{}, h) : SubP.is_unsup(_); Unit{})
    case Some{+s}:
      +fx = {Ex.Wasm.Fixed{m, can, pgs, rel} : Ex.Wasm.Fixed}
      %Equal.sym(Maybe<&2, U32>, Wn.Wasm.module.start(m), None{}, hst) :
        {Wn.Wasm.run.made(f, Wn.Wasm.instantiate.started(_, f, fx, s, cs), i) != Wn.Wasm.Outcome.unsupported{} : Wn.Wasm.Outcome}
      SubP.dup_eq(Maybe<&2, Sx.Wasm.Externidx>, Wn.Wasm.export(Wn.Wasm.module.exports(m), Wn.Wasm.name.alloc()), Some{Sx.Wasm.Externidx.func{0}}, haexp,
        {Wn.Wasm.run.instance(Wn.Wasm.run.is_host(Wn.Wasm.Instance{fx, s, cs}), Nat.sub(f, 0n), Wn.Wasm.Instance{fx, s, cs}, i) != Wn.Wasm.Outcome.unsupported{} : Wn.Wasm.Outcome})(
        ha1 => ha2 =>
        SubP.dup_eq(Maybe<&2, Sx.Wasm.Externidx>, Wn.Wasm.export(Wn.Wasm.module.exports(m), Wn.Wasm.name.run()), Some{Sx.Wasm.Externidx.func{1}}, hrexp,
          {Wn.Wasm.run.instance(Wn.Wasm.run.is_host(Wn.Wasm.Instance{fx, s, cs}), Nat.sub(f, 0n), Wn.Wasm.Instance{fx, s, cs}, i) != Wn.Wasm.Outcome.unsupported{} : Wn.Wasm.Outcome})(
          hr1 => hr2 =>
          SubP.dup_eq(Maybe<&2, Sx.Wasm.Func>, Ex.Wasm.at(Sx.Wasm.Func, SubP.mod_funcs(m), 0), Some{Sx.Wasm.Func{0, ls0, bd0}}, hf0,
            {Wn.Wasm.run.instance(Wn.Wasm.run.is_host(Wn.Wasm.Instance{fx, s, cs}), Nat.sub(f, 0n), Wn.Wasm.Instance{fx, s, cs}, i) != Wn.Wasm.Outcome.unsupported{} : Wn.Wasm.Outcome})(
            hfa => hfb =>
            SubP.dup_eq(Maybe<&2, Sx.Wasm.Func>, Ex.Wasm.at(Sx.Wasm.Func, SubP.mod_funcs(m), 1), Some{Sx.Wasm.Func{1, ls1, bd1}}, hf1,
              {Wn.Wasm.run.instance(Wn.Wasm.run.is_host(Wn.Wasm.Instance{fx, s, cs}), Nat.sub(f, 0n), Wn.Wasm.Instance{fx, s, cs}, i) != Wn.Wasm.Outcome.unsupported{} : Wn.Wasm.Outcome})(
              hfc => hfd =>
              SubP.dup_eq(Maybe<&2, Sx.Wasm.Functype>, Ex.Wasm.at(Sx.Wasm.Functype, SubP.mod_types(m), 0),
                Some{Sx.Wasm.Functype{[Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}], [Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}]}}, ht0,
                {Wn.Wasm.run.instance(Wn.Wasm.run.is_host(Wn.Wasm.Instance{fx, s, cs}), Nat.sub(f, 0n), Wn.Wasm.Instance{fx, s, cs}, i) != Wn.Wasm.Outcome.unsupported{} : Wn.Wasm.Outcome})(
                hta => htb =>
                SubP.dup_eq(Maybe<&2, Sx.Wasm.Functype>, Ex.Wasm.at(Sx.Wasm.Functype, SubP.mod_types(m), 1),
                  Some{Sx.Wasm.Functype{[Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}, Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}], [Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}]}}, ht1,
                  {Wn.Wasm.run.instance(Wn.Wasm.run.is_host(Wn.Wasm.Instance{fx, s, cs}), Nat.sub(f, 0n), Wn.Wasm.Instance{fx, s, cs}, i) != Wn.Wasm.Outcome.unsupported{} : Wn.Wasm.Outcome})(
                  htc => htd =>
                  %Equal.sym(Bool, Wn.Wasm.run.is_host(Wn.Wasm.Instance{fx, s, cs}), True{},
                    SubP.is_host_true(m, can, pgs, rel, s, cs, hmexp, ha1, hr1, ls0, bd0, hfa, ls1, bd1, hfc, hta, htc)) :
                    {Wn.Wasm.run.instance(_, Nat.sub(f, 0n), Wn.Wasm.Instance{fx, s, cs}, i) != Wn.Wasm.Outcome.unsupported{} : Wn.Wasm.Outcome}
                  SubP.run_sized_ne_unsup(Wn.Wasm.length32(i), Nat.sub(f, 0n), m, can, pgs, rel, s, cs, i, ha2, ls0, bd0, hfb, htb,
                    +f2 => +s2 => +cs2 => +a2 => +n2 => SubP.invoke_run_ne_unsup(f2, m, can, pgs, rel, s2, cs2, a2, n2, hr2, ls1, bd1, hfd, htd))))))))

def SubP.run_sized_mems_ne_unsup(
  ms: Maybe<&2, List<&2, Mm.Wasm.Mem>>, +f: Nat, +m: Sx.Wasm.Module, +pages: Word(64n), +grows: List<&2, Bool>, +cs: List<&2, Nat>,
  rb: Ex.Wasm.Relaxed & List<&2, Bool>, +i: List<&2, Word(8n)>,
  abi: SubP.HostAbi(m)
) -> {Wn.Wasm.run.made(f, Wn.Wasm.instantiate.sized(ms, f, m, pages, grows, cs, rb), i) != Wn.Wasm.Outcome.unsupported{} : Wn.Wasm.Outcome}:
  match ms:
    case None{}:
      h => (%Equal.sym(Wn.Wasm.Outcome, Wn.Wasm.Outcome.out_of_memory{}, Wn.Wasm.Outcome.unsupported{}, h) : SubP.is_unsup(_); Unit{})
    case Some{+mems}:
      (rel, bits) = rb
      match abi:
        case Tuple{hst, Tuple{hmexp, Tuple{haexp, Tuple{hrexp, Tuple{+ls0, Tuple{+bd0, Tuple{hf0, Tuple{+ls1, Tuple{+bd1, Tuple{hf1, Tuple{ht0, ht1}}}}}}}}}}}:
          SubP.run_stored_ne_unsup(Wn.Wasm.instantiate.store(m, mems, grows, bits), f, m,
            Vd.Wasm.valid.canon(Wn.Wasm.module.types(m), Wn.Wasm.module.types(m), Nil{}, 0),
            pages, rel, cs, i, hst, hmexp, haexp, hrexp, ls0, bd0, hf0, ls1, bd1, hf1, ht0, ht1)

def SubP.run_accepted_ne_unsup(
  ok: Bool, +f: Nat, m: Sx.Wasm.Module, +pages: Word(64n), +grows: List<&2, Bool>, +cs: List<&2, Nat>, +bits: List<&2, Bool>, +i: List<&2, Word(8n)>,
  abi: SubP.HostAbi(m)
) -> {Wn.Wasm.run.made(f, Wn.Wasm.instantiate.accepted(ok, f, m, pages, grows, cs, bits), i) != Wn.Wasm.Outcome.unsupported{} : Wn.Wasm.Outcome}:
  match ok:
    case False{}:
      h => (%Equal.sym(Wn.Wasm.Outcome, Wn.Wasm.Outcome.refused{}, Wn.Wasm.Outcome.unsupported{}, h) : SubP.is_unsup(_); Unit{})
    case True{}:
      match m:
        case Sx.Wasm.Module{ts, fs, tables, +mems, globals, tags, elems, datas, start, exports}:
          SubP.run_sized_mems_ne_unsup(Wn.Wasm.mems(mems, pages), f,
            Sx.Wasm.Module{ts, fs, tables, mems, globals, tags, elems, datas, start, exports},
            pages, grows, cs, Wn.Wasm.relaxed(Ex.Wasm.bits(11n, bits)), i, abi)

# UNIVERSAL THEOREM 1 (Batch in_subset): Any decoded, valid Wasm 3.0 module with
# HostAbi satisfies README 2.5 Law 4 (`in_subset`) for EVERY f, i, and engine!
def SubP.in_subset(
  +f: Nat, +w: List<&2, Word(8n)>, +m: Sx.Wasm.Module, +i: List<&2, Word(8n)>, eng: Wn.Wasm.Engine,
  hdec: {Dc.Wasm.decode.module(w) == Some{m} : Maybe<&2, Sx.Wasm.Module>},
  hval: {Vd.Wasm.valid.module(m) == True{} : Bool},
  abi: SubP.HostAbi(m)
) -> {Wn.Wasm.run(f, w, i, eng) != Wn.Wasm.Outcome.unsupported{} : Wn.Wasm.Outcome}:
  match eng:
    case Wn.Wasm.Engine{+pages, +grows, +a, +cs, +bits}:
      %Equal.sym(Maybe<&2, Sx.Wasm.Module>, Dc.Wasm.decode.module(w), Some{m}, hdec) :
        {Wn.Wasm.run.made(f, Wn.Wasm.instantiate.decoded(f, _, Wn.Wasm.Engine{pages, grows, a, cs, bits}), i) != Wn.Wasm.Outcome.unsupported{} : Wn.Wasm.Outcome}
      %Equal.sym(Bool, Vd.Wasm.valid.module(m), True{}, hval) :
        {Wn.Wasm.run.made(f, Wn.Wasm.instantiate.valid(_, f, m, Wn.Wasm.Engine{pages, grows, a, cs, bits}), i) != Wn.Wasm.Outcome.unsupported{} : Wn.Wasm.Outcome}
      SubP.run_accepted_ne_unsup(a, f, m, pages, grows, cs, bits, i, abi)

# Multi-turn Session `in_subset` (status = 3, Wasm.run_session)
# -------------------------------------------------------------

# Predicate that a Turn is never unsupported and any live effect instance preserves Fixed fx
def SubP.TurnSafe(+fx: Ex.Wasm.Fixed, t: Wn.Wasm.Turn) -> Type:
  match t:
    case Wn.Wasm.Turn.unsupported{}:
      Empty
    case Wn.Wasm.Turn.effect{_, Wn.Wasm.Instance{fx2, _, _}, _}:
      {fx2 == fx : Ex.Wasm.Fixed}
    case _:
      Unit

def SubP.turn_out_halt_safe(+fx: Ex.Wasm.Fixed, r: Wn.Wasm.Outcome) -> SubP.TurnSafe(fx, Wn.Wasm.turn.out_halt(r)):
  match r:
    case Wn.Wasm.Outcome.result{_}: Unit{}
    case Wn.Wasm.Outcome.out_of_memory{}: Unit{}
    case Wn.Wasm.Outcome.out_of_stack{}: Unit{}
    case Wn.Wasm.Outcome.refused{}: Unit{}
    case Wn.Wasm.Outcome.no_result{}: Unit{}
    case Wn.Wasm.Outcome.unsupported{}: Unit{}
    case Wn.Wasm.Outcome.trap{}: Unit{}
    case Wn.Wasm.Outcome.not_done{}: Unit{}

def SubP.turn_out_eff_safe(+fx: Ex.Wasm.Fixed, r: Wn.Wasm.Outcome, s: Ex.Wasm.Store, cs: List<&2, Nat>, left: Nat) ->
  SubP.TurnSafe(fx, Wn.Wasm.turn.out_effect(r, Wn.Wasm.Instance{fx, s, cs}, left)):
  match r:
    case Wn.Wasm.Outcome.result{_}: {==}
    case Wn.Wasm.Outcome.out_of_memory{}: Unit{}
    case Wn.Wasm.Outcome.out_of_stack{}: Unit{}
    case Wn.Wasm.Outcome.refused{}: Unit{}
    case Wn.Wasm.Outcome.no_result{}: Unit{}
    case Wn.Wasm.Outcome.unsupported{}: Unit{}
    case Wn.Wasm.Outcome.trap{}: Unit{}
    case Wn.Wasm.Outcome.not_done{}: Unit{}

def SubP.turn_status_safe(+fx: Ex.Wasm.Fixed, z: Bool, o: Bool, tw: Bool, th: Bool, +s: Ex.Wasm.Store, +cs: List<&2, Nat>, left: Nat) ->
  SubP.TurnSafe(fx, Wn.Wasm.turn.status(z, o, tw, th, Wn.Wasm.Instance{fx, s, cs}, left)):
  match z o tw th:
    case True{} _ _ _:
      SubP.turn_out_halt_safe(fx, Wn.Wasm.run.output(Wn.Wasm.run.mem(Wn.Wasm.Instance{fx, s, cs})))
    case False{} True{} _ _:
      Unit{}
    case False{} False{} True{} _:
      Unit{}
    case False{} False{} False{} True{}:
      SubP.turn_out_eff_safe(fx, Wn.Wasm.run.output(Wn.Wasm.run.mem(Wn.Wasm.Instance{fx, s, cs})), s, cs, left)
    case False{} False{} False{} False{}:
      Unit{}

def SubP.turn_ran_call_safe(c: Wn.Wasm.Call, +fx: Ex.Wasm.Fixed, +f: Nat) ->
  SubP.TurnSafe(fx, Wn.Wasm.turn.ran(Wn.Wasm.invoked(c, fx), f)):
  match c:
    case Wn.Wasm.Call.done{Nil{}, _, _, _}:
      Unit{}
    case Wn.Wasm.Call.done{Con{v, _}, s, cs, used}:
      match v:
        case Sx.Wasm.Value.i32{+st}:
          SubP.turn_status_safe(fx, U32.is_eq(st, 0), U32.is_eq(st, 1), U32.is_eq(st, 2), U32.is_eq(st, 3), s, cs, Nat.sub(f, used))
        case Sx.Wasm.Value.i64{_}: Unit{}
        case Sx.Wasm.Value.f32{_}: Unit{}
        case Sx.Wasm.Value.f64{_}: Unit{}
        case Sx.Wasm.Value.v128{_}: Unit{}
        case Sx.Wasm.Value.null{_}: Unit{}
        case Sx.Wasm.Value.func{_}: Unit{}
        case Sx.Wasm.Value.exn{_}: Unit{}
        case Sx.Wasm.Value.extern{_}: Unit{}
    case Wn.Wasm.Call.trap{_, _}: Unit{}
    case Wn.Wasm.Call.exception{_, _}: Unit{}
    case Wn.Wasm.Call.out_of_stack{_, _}: Unit{}
    case Wn.Wasm.Call.not_done{}: Unit{}

def SubP.turn_written_safe(
  mm: Maybe<&2, Mm.Wasm.Mem>, +f: Nat, +m: Sx.Wasm.Module, +can: List<&2, U32>, +pgs: Word(64n), +rel: Ex.Wasm.Relaxed,
  +s: Ex.Wasm.Store, +cs: List<&2, Nat>, +a: U32, +n: U32,
  hrexp: {Wn.Wasm.export(Wn.Wasm.module.exports(m), Wn.Wasm.name.run()) == Some{Sx.Wasm.Externidx.func{1}} : Maybe<&2, Sx.Wasm.Externidx>},
  +ls1: List<&2, Sx.Wasm.Valtype>, +bd1: List<&2, Sx.Wasm.Instr>,
  hf1: {Ex.Wasm.at(Sx.Wasm.Func, SubP.mod_funcs(m), 1) == Some{Sx.Wasm.Func{1, ls1, bd1}} : Maybe<&2, Sx.Wasm.Func>},
  ht1: {Ex.Wasm.at(Sx.Wasm.Functype, SubP.mod_types(m), 1) ==
        Some{Sx.Wasm.Functype{[Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}, Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}], [Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}]}} : Maybe<&2, Sx.Wasm.Functype>}
) -> SubP.TurnSafe(Ex.Wasm.Fixed{m, can, pgs, rel}, Wn.Wasm.turn.written(mm, f, Wn.Wasm.Instance{Ex.Wasm.Fixed{m, can, pgs, rel}, s, cs}, a, n)):
  match mm:
    case None{}:
      Unit{}
    case Some{mem}:
      +fx = {Ex.Wasm.Fixed{m, can, pgs, rel} : Ex.Wasm.Fixed}
      +s2 = Ex.Wasm.Store.with_mem(s, Maybe.default(&2, U32, Wn.Wasm.host.index(fx), 0), mem)
      %Equal.sym(Maybe<&2, Sx.Wasm.Externidx>, Wn.Wasm.export(Wn.Wasm.module.exports(m), Wn.Wasm.name.run()), Some{Sx.Wasm.Externidx.func{1}}, hrexp) :
        SubP.TurnSafe(fx, Wn.Wasm.turn.ran(Wn.Wasm.invoke.found(_, f, fx, [Sx.Wasm.Value.i32{a}, Sx.Wasm.Value.i32{n}], s2, cs), f))
      %Equal.sym(List<&2, Sx.Wasm.Func>, Ex.Wasm.Fixed.funcs(fx), SubP.mod_funcs(m), SubP.fixed_funcs_eq(m, can, pgs, rel)) :
        SubP.TurnSafe(fx, Wn.Wasm.turn.ran(Wn.Wasm.invoke.func(Ex.Wasm.at(Sx.Wasm.Func, _, 1), f, fx, [Sx.Wasm.Value.i32{a}, Sx.Wasm.Value.i32{n}], s2, cs), f))
      %Equal.sym(Maybe<&2, Sx.Wasm.Func>, Ex.Wasm.at(Sx.Wasm.Func, SubP.mod_funcs(m), 1), Some{Sx.Wasm.Func{1, ls1, bd1}}, hf1) :
        SubP.TurnSafe(fx, Wn.Wasm.turn.ran(Wn.Wasm.invoke.func(_, f, fx, [Sx.Wasm.Value.i32{a}, Sx.Wasm.Value.i32{n}], s2, cs), f))
      %Equal.sym(List<&2, Sx.Wasm.Functype>, Ex.Wasm.Fixed.types(fx), SubP.mod_types(m), SubP.fixed_types_eq(m, can, pgs, rel)) :
        SubP.TurnSafe(fx, Wn.Wasm.turn.ran(Wn.Wasm.invoke.typed(Ex.Wasm.at(Sx.Wasm.Functype, _, 1), Sx.Wasm.Func{1, ls1, bd1}, f, fx, [Sx.Wasm.Value.i32{a}, Sx.Wasm.Value.i32{n}], s2, cs), f))
      %Equal.sym(Maybe<&2, Sx.Wasm.Functype>, Ex.Wasm.at(Sx.Wasm.Functype, SubP.mod_types(m), 1),
        Some{Sx.Wasm.Functype{[Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}, Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}], [Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}]}}, ht1) :
        SubP.TurnSafe(fx, Wn.Wasm.turn.ran(Wn.Wasm.invoke.typed(_, Sx.Wasm.Func{1, ls1, bd1}, f, fx, [Sx.Wasm.Value.i32{a}, Sx.Wasm.Value.i32{n}], s2, cs), f))
      SubP.turn_ran_call_safe(Wn.Wasm.call(f, fx, 1n, Sx.Wasm.Func{1, ls1, bd1}, [Sx.Wasm.Value.i32{a}, Sx.Wasm.Value.i32{n}], s2, cs), fx, f)

def SubP.turn_written32_safe(
  ok: Bool, +f: Nat, +m: Sx.Wasm.Module, +can: List<&2, U32>, +pgs: Word(64n), +rel: Ex.Wasm.Relaxed,
  +s: Ex.Wasm.Store, +cs: List<&2, Nat>, +mem: Mm.Wasm.Mem, +a: U32, +n: U32,
  hrexp: {Wn.Wasm.export(Wn.Wasm.module.exports(m), Wn.Wasm.name.run()) == Some{Sx.Wasm.Externidx.func{1}} : Maybe<&2, Sx.Wasm.Externidx>},
  +ls1: List<&2, Sx.Wasm.Valtype>, +bd1: List<&2, Sx.Wasm.Instr>,
  hf1: {Ex.Wasm.at(Sx.Wasm.Func, SubP.mod_funcs(m), 1) == Some{Sx.Wasm.Func{1, ls1, bd1}} : Maybe<&2, Sx.Wasm.Func>},
  ht1: {Ex.Wasm.at(Sx.Wasm.Functype, SubP.mod_types(m), 1) ==
        Some{Sx.Wasm.Functype{[Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}, Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}], [Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}]}} : Maybe<&2, Sx.Wasm.Functype>}
) -> SubP.TurnSafe(Ex.Wasm.Fixed{m, can, pgs, rel}, Wn.Wasm.turn.written32(ok, f, Wn.Wasm.Instance{Ex.Wasm.Fixed{m, can, pgs, rel}, s, cs}, mem, a, n)):
  match ok:
    case False{}: Unit{}
    case True{}: SubP.turn_written_safe(Some{mem}, f, m, can, pgs, rel, s, cs, a, n, hrexp, ls1, bd1, hf1, ht1)

def SubP.turn_input_of_safe(
  mm: Maybe<&2, Mm.Wasm.Mem>, +f: Nat, +m: Sx.Wasm.Module, +can: List<&2, U32>, +pgs: Word(64n), +rel: Ex.Wasm.Relaxed,
  +s: Ex.Wasm.Store, +cs: List<&2, Nat>, +a: U32, +n: U32, +i: List<&2, Word(8n)>,
  hrexp: {Wn.Wasm.export(Wn.Wasm.module.exports(m), Wn.Wasm.name.run()) == Some{Sx.Wasm.Externidx.func{1}} : Maybe<&2, Sx.Wasm.Externidx>},
  +ls1: List<&2, Sx.Wasm.Valtype>, +bd1: List<&2, Sx.Wasm.Instr>,
  hf1: {Ex.Wasm.at(Sx.Wasm.Func, SubP.mod_funcs(m), 1) == Some{Sx.Wasm.Func{1, ls1, bd1}} : Maybe<&2, Sx.Wasm.Func>},
  ht1: {Ex.Wasm.at(Sx.Wasm.Functype, SubP.mod_types(m), 1) ==
        Some{Sx.Wasm.Functype{[Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}, Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}], [Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}]}} : Maybe<&2, Sx.Wasm.Functype>}
) -> SubP.TurnSafe(Ex.Wasm.Fixed{m, can, pgs, rel}, Wn.Wasm.turn.input.of(mm, f, Wn.Wasm.Instance{Ex.Wasm.Fixed{m, can, pgs, rel}, s, cs}, a, n, i)):
  match mm:
    case None{}: Unit{}
    case Some{Mm.Wasm.Mem{False{}, +pages, max, bytes}}:
      SubP.turn_written32_safe(Ex.Wasm.fits(Ex.Wasm.u32(pages), a, n), f, m, can, pgs, rel, s, cs,
        Mm.Wasm.Mem{False{}, pages, max, Ex.Wasm.write.bytes(i, a, bytes)}, a, n, hrexp, ls1, bd1, hf1, ht1)
    case Some{Mm.Wasm.Mem{True{}, pages, max, bytes}}:
      SubP.turn_written_safe(Mm.Wasm.Mem.write(Mm.Wasm.Mem{True{}, pages, max, bytes}, Ex.Wasm.w64(a), i),
        f, m, can, pgs, rel, s, cs, a, n, hrexp, ls1, bd1, hf1, ht1)

def SubP.turn_alloced_if_safe(
  full: Bool, +f: Nat, +m: Sx.Wasm.Module, +can: List<&2, U32>, +pgs: Word(64n), +rel: Ex.Wasm.Relaxed,
  +s: Ex.Wasm.Store, +cs: List<&2, Nat>, +a: U32, +n: U32, +i: List<&2, Word(8n)>,
  hrexp: {Wn.Wasm.export(Wn.Wasm.module.exports(m), Wn.Wasm.name.run()) == Some{Sx.Wasm.Externidx.func{1}} : Maybe<&2, Sx.Wasm.Externidx>},
  +ls1: List<&2, Sx.Wasm.Valtype>, +bd1: List<&2, Sx.Wasm.Instr>,
  hf1: {Ex.Wasm.at(Sx.Wasm.Func, SubP.mod_funcs(m), 1) == Some{Sx.Wasm.Func{1, ls1, bd1}} : Maybe<&2, Sx.Wasm.Func>},
  ht1: {Ex.Wasm.at(Sx.Wasm.Functype, SubP.mod_types(m), 1) ==
        Some{Sx.Wasm.Functype{[Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}, Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}], [Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}]}} : Maybe<&2, Sx.Wasm.Functype>}
) -> SubP.TurnSafe(Ex.Wasm.Fixed{m, can, pgs, rel}, Wn.Wasm.turn.alloced.if(full, f, Wn.Wasm.Instance{Ex.Wasm.Fixed{m, can, pgs, rel}, s, cs}, a, n, i)):
  match full:
    case True{}: Unit{}
    case False{}:
      SubP.turn_input_of_safe(Wn.Wasm.run.mem(Wn.Wasm.Instance{Ex.Wasm.Fixed{m, can, pgs, rel}, s, cs}), f, m, can, pgs, rel, s, cs, a, n, i, hrexp, ls1, bd1, hf1, ht1)

def SubP.turn_alloced_call_safe(
  c: Wn.Wasm.Call, +f: Nat, +m: Sx.Wasm.Module, +can: List<&2, U32>, +pgs: Word(64n), +rel: Ex.Wasm.Relaxed,
  +n: U32, +i: List<&2, Word(8n)>,
  hrexp: {Wn.Wasm.export(Wn.Wasm.module.exports(m), Wn.Wasm.name.run()) == Some{Sx.Wasm.Externidx.func{1}} : Maybe<&2, Sx.Wasm.Externidx>},
  +ls1: List<&2, Sx.Wasm.Valtype>, +bd1: List<&2, Sx.Wasm.Instr>,
  hf1: {Ex.Wasm.at(Sx.Wasm.Func, SubP.mod_funcs(m), 1) == Some{Sx.Wasm.Func{1, ls1, bd1}} : Maybe<&2, Sx.Wasm.Func>},
  ht1: {Ex.Wasm.at(Sx.Wasm.Functype, SubP.mod_types(m), 1) ==
        Some{Sx.Wasm.Functype{[Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}, Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}], [Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}]}} : Maybe<&2, Sx.Wasm.Functype>}
) -> SubP.TurnSafe(Ex.Wasm.Fixed{m, can, pgs, rel}, Wn.Wasm.turn.alloced(Wn.Wasm.invoked(c, Ex.Wasm.Fixed{m, can, pgs, rel}), f, n, i)):
  match c:
    case Wn.Wasm.Call.done{Nil{}, _, _, _}: Unit{}
    case Wn.Wasm.Call.done{Con{v, _}, s, cs, used}:
      match v:
        case Sx.Wasm.Value.i32{+a}:
          SubP.turn_alloced_if_safe(U32.is_eq(a, 4294967295), Nat.sub(f, used), m, can, pgs, rel, s, cs, a, n, i, hrexp, ls1, bd1, hf1, ht1)
        case Sx.Wasm.Value.i64{_}: Unit{}
        case Sx.Wasm.Value.f32{_}: Unit{}
        case Sx.Wasm.Value.f64{_}: Unit{}
        case Sx.Wasm.Value.v128{_}: Unit{}
        case Sx.Wasm.Value.null{_}: Unit{}
        case Sx.Wasm.Value.func{_}: Unit{}
        case Sx.Wasm.Value.exn{_}: Unit{}
        case Sx.Wasm.Value.extern{_}: Unit{}
    case Wn.Wasm.Call.trap{_, _}: Unit{}
    case Wn.Wasm.Call.exception{_, _}: Unit{}
    case Wn.Wasm.Call.out_of_stack{_, _}: Unit{}
    case Wn.Wasm.Call.not_done{}: Unit{}

def SubP.turn_safe(
  ln: Maybe<&2, U32>, +f: Nat, +m: Sx.Wasm.Module, +can: List<&2, U32>, +pgs: Word(64n), +rel: Ex.Wasm.Relaxed,
  +s: Ex.Wasm.Store, +cs: List<&2, Nat>, +i: List<&2, Word(8n)>,
  haexp: {Wn.Wasm.export(Wn.Wasm.module.exports(m), Wn.Wasm.name.alloc()) == Some{Sx.Wasm.Externidx.func{0}} : Maybe<&2, Sx.Wasm.Externidx>},
  hrexp: {Wn.Wasm.export(Wn.Wasm.module.exports(m), Wn.Wasm.name.run()) == Some{Sx.Wasm.Externidx.func{1}} : Maybe<&2, Sx.Wasm.Externidx>},
  +ls0: List<&2, Sx.Wasm.Valtype>, +bd0: List<&2, Sx.Wasm.Instr>,
  hf0: {Ex.Wasm.at(Sx.Wasm.Func, SubP.mod_funcs(m), 0) == Some{Sx.Wasm.Func{0, ls0, bd0}} : Maybe<&2, Sx.Wasm.Func>},
  +ls1: List<&2, Sx.Wasm.Valtype>, +bd1: List<&2, Sx.Wasm.Instr>,
  hf1: {Ex.Wasm.at(Sx.Wasm.Func, SubP.mod_funcs(m), 1) == Some{Sx.Wasm.Func{1, ls1, bd1}} : Maybe<&2, Sx.Wasm.Func>},
  ht0: {Ex.Wasm.at(Sx.Wasm.Functype, SubP.mod_types(m), 0) ==
        Some{Sx.Wasm.Functype{[Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}], [Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}]}} : Maybe<&2, Sx.Wasm.Functype>},
  ht1: {Ex.Wasm.at(Sx.Wasm.Functype, SubP.mod_types(m), 1) ==
        Some{Sx.Wasm.Functype{[Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}, Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}], [Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}]}} : Maybe<&2, Sx.Wasm.Functype>}
) -> SubP.TurnSafe(Ex.Wasm.Fixed{m, can, pgs, rel}, Wn.Wasm.turn.sized(ln, f, Wn.Wasm.Instance{Ex.Wasm.Fixed{m, can, pgs, rel}, s, cs}, i)):
  match ln:
    case None{}: Unit{}
    case Some{+k}:
      +fx = {Ex.Wasm.Fixed{m, can, pgs, rel} : Ex.Wasm.Fixed}
      %Equal.sym(Maybe<&2, Sx.Wasm.Externidx>, Wn.Wasm.export(Wn.Wasm.module.exports(m), Wn.Wasm.name.alloc()), Some{Sx.Wasm.Externidx.func{0}}, haexp) :
        SubP.TurnSafe(fx, Wn.Wasm.turn.alloced(Wn.Wasm.invoke.found(_, f, fx, [Sx.Wasm.Value.i32{k}], s, cs), f, k, i))
      %Equal.sym(List<&2, Sx.Wasm.Func>, Ex.Wasm.Fixed.funcs(fx), SubP.mod_funcs(m), SubP.fixed_funcs_eq(m, can, pgs, rel)) :
        SubP.TurnSafe(fx, Wn.Wasm.turn.alloced(Wn.Wasm.invoke.func(Ex.Wasm.at(Sx.Wasm.Func, _, 0), f, fx, [Sx.Wasm.Value.i32{k}], s, cs), f, k, i))
      %Equal.sym(Maybe<&2, Sx.Wasm.Func>, Ex.Wasm.at(Sx.Wasm.Func, SubP.mod_funcs(m), 0), Some{Sx.Wasm.Func{0, ls0, bd0}}, hf0) :
        SubP.TurnSafe(fx, Wn.Wasm.turn.alloced(Wn.Wasm.invoke.func(_, f, fx, [Sx.Wasm.Value.i32{k}], s, cs), f, k, i))
      %Equal.sym(List<&2, Sx.Wasm.Functype>, Ex.Wasm.Fixed.types(fx), SubP.mod_types(m), SubP.fixed_types_eq(m, can, pgs, rel)) :
        SubP.TurnSafe(fx, Wn.Wasm.turn.alloced(Wn.Wasm.invoke.typed(Ex.Wasm.at(Sx.Wasm.Functype, _, 0), Sx.Wasm.Func{0, ls0, bd0}, f, fx, [Sx.Wasm.Value.i32{k}], s, cs), f, k, i))
      %Equal.sym(Maybe<&2, Sx.Wasm.Functype>, Ex.Wasm.at(Sx.Wasm.Functype, SubP.mod_types(m), 0),
        Some{Sx.Wasm.Functype{[Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}], [Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}]}}, ht0) :
        SubP.TurnSafe(fx, Wn.Wasm.turn.alloced(Wn.Wasm.invoke.typed(_, Sx.Wasm.Func{0, ls0, bd0}, f, fx, [Sx.Wasm.Value.i32{k}], s, cs), f, k, i))
      SubP.turn_alloced_call_safe(Wn.Wasm.call(f, fx, 1n, Sx.Wasm.Func{0, ls0, bd0}, [Sx.Wasm.Value.i32{k}], s, cs), f, m, can, pgs, rel, k, i, hrexp, ls1, bd1, hf1, ht1)

def SubP.session_cons_ne_unsup(req: List<&2, Word(8n)>, o: Wn.Wasm.SessionOutcome, hne: {o != Wn.Wasm.SessionOutcome.unsupported{} : Wn.Wasm.SessionOutcome}) ->
  {Wn.Wasm.session.cons(req, o) != Wn.Wasm.SessionOutcome.unsupported{} : Wn.Wasm.SessionOutcome}:
  match o:
    case Wn.Wasm.SessionOutcome.halt{rs, out}:
      h => (%Equal.sym(Wn.Wasm.SessionOutcome, Wn.Wasm.SessionOutcome.halt{Con{req, rs}, out}, Wn.Wasm.SessionOutcome.unsupported{}, h) : SubP.is_sunsup(_); Unit{})
    case Wn.Wasm.SessionOutcome.yield{rs}:
      h => (%Equal.sym(Wn.Wasm.SessionOutcome, Wn.Wasm.SessionOutcome.yield{Con{req, rs}}, Wn.Wasm.SessionOutcome.unsupported{}, h) : SubP.is_sunsup(_); Unit{})
    case Wn.Wasm.SessionOutcome.out_of_memory{}:
      h => (%Equal.sym(Wn.Wasm.SessionOutcome, Wn.Wasm.SessionOutcome.out_of_memory{}, Wn.Wasm.SessionOutcome.unsupported{}, h) : SubP.is_sunsup(_); Unit{})
    case Wn.Wasm.SessionOutcome.out_of_stack{}:
      h => (%Equal.sym(Wn.Wasm.SessionOutcome, Wn.Wasm.SessionOutcome.out_of_stack{}, Wn.Wasm.SessionOutcome.unsupported{}, h) : SubP.is_sunsup(_); Unit{})
    case Wn.Wasm.SessionOutcome.refused{}:
      h => (%Equal.sym(Wn.Wasm.SessionOutcome, Wn.Wasm.SessionOutcome.refused{}, Wn.Wasm.SessionOutcome.unsupported{}, h) : SubP.is_sunsup(_); Unit{})
    case Wn.Wasm.SessionOutcome.no_result{}:
      h => (%Equal.sym(Wn.Wasm.SessionOutcome, Wn.Wasm.SessionOutcome.no_result{}, Wn.Wasm.SessionOutcome.unsupported{}, h) : SubP.is_sunsup(_); Unit{})
    case Wn.Wasm.SessionOutcome.unsupported{}:
      h => hne({==})
    case Wn.Wasm.SessionOutcome.trap{}:
      h => (%Equal.sym(Wn.Wasm.SessionOutcome, Wn.Wasm.SessionOutcome.trap{}, Wn.Wasm.SessionOutcome.unsupported{}, h) : SubP.is_sunsup(_); Unit{})
    case Wn.Wasm.SessionOutcome.not_done{}:
      h => (%Equal.sym(Wn.Wasm.SessionOutcome, Wn.Wasm.SessionOutcome.not_done{}, Wn.Wasm.SessionOutcome.unsupported{}, h) : SubP.is_sunsup(_); Unit{})

def SubP.run_session_turn_ne_unsup(
  +m: Sx.Wasm.Module, +can: List<&2, U32>, +pgs: Word(64n), +rel: Ex.Wasm.Relaxed,
  rs: List<&2, List<&2, Word(8n)>>, t: Wn.Wasm.Turn,
  ht: SubP.TurnSafe(Ex.Wasm.Fixed{m, can, pgs, rel}, t),
  haexp: {Wn.Wasm.export(Wn.Wasm.module.exports(m), Wn.Wasm.name.alloc()) == Some{Sx.Wasm.Externidx.func{0}} : Maybe<&2, Sx.Wasm.Externidx>},
  hrexp: {Wn.Wasm.export(Wn.Wasm.module.exports(m), Wn.Wasm.name.run()) == Some{Sx.Wasm.Externidx.func{1}} : Maybe<&2, Sx.Wasm.Externidx>},
  +ls0: List<&2, Sx.Wasm.Valtype>, +bd0: List<&2, Sx.Wasm.Instr>,
  hf0: {Ex.Wasm.at(Sx.Wasm.Func, SubP.mod_funcs(m), 0) == Some{Sx.Wasm.Func{0, ls0, bd0}} : Maybe<&2, Sx.Wasm.Func>},
  +ls1: List<&2, Sx.Wasm.Valtype>, +bd1: List<&2, Sx.Wasm.Instr>,
  hf1: {Ex.Wasm.at(Sx.Wasm.Func, SubP.mod_funcs(m), 1) == Some{Sx.Wasm.Func{1, ls1, bd1}} : Maybe<&2, Sx.Wasm.Func>},
  ht0: {Ex.Wasm.at(Sx.Wasm.Functype, SubP.mod_types(m), 0) ==
        Some{Sx.Wasm.Functype{[Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}], [Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}]}} : Maybe<&2, Sx.Wasm.Functype>},
  ht1: {Ex.Wasm.at(Sx.Wasm.Functype, SubP.mod_types(m), 1) ==
        Some{Sx.Wasm.Functype{[Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}, Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}], [Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}]}} : Maybe<&2, Sx.Wasm.Functype>}
) -> {Wn.Wasm.run_session.turn(rs, t) != Wn.Wasm.SessionOutcome.unsupported{} : Wn.Wasm.SessionOutcome}:
  match rs t:
    case _ Wn.Wasm.Turn.halt{out}:
      h => (%Equal.sym(Wn.Wasm.SessionOutcome, Wn.Wasm.SessionOutcome.halt{[], out}, Wn.Wasm.SessionOutcome.unsupported{}, h) : SubP.is_sunsup(_); Unit{})
    case _ Wn.Wasm.Turn.out_of_memory{}:
      h => (%Equal.sym(Wn.Wasm.SessionOutcome, Wn.Wasm.SessionOutcome.out_of_memory{}, Wn.Wasm.SessionOutcome.unsupported{}, h) : SubP.is_sunsup(_); Unit{})
    case _ Wn.Wasm.Turn.out_of_stack{}:
      h => (%Equal.sym(Wn.Wasm.SessionOutcome, Wn.Wasm.SessionOutcome.out_of_stack{}, Wn.Wasm.SessionOutcome.unsupported{}, h) : SubP.is_sunsup(_); Unit{})
    case _ Wn.Wasm.Turn.no_result{}:
      h => (%Equal.sym(Wn.Wasm.SessionOutcome, Wn.Wasm.SessionOutcome.no_result{}, Wn.Wasm.SessionOutcome.unsupported{}, h) : SubP.is_sunsup(_); Unit{})
    case _ Wn.Wasm.Turn.unsupported{}:
      h => ht
    case _ Wn.Wasm.Turn.trap{}:
      h => (%Equal.sym(Wn.Wasm.SessionOutcome, Wn.Wasm.SessionOutcome.trap{}, Wn.Wasm.SessionOutcome.unsupported{}, h) : SubP.is_sunsup(_); Unit{})
    case _ Wn.Wasm.Turn.not_done{}:
      h => (%Equal.sym(Wn.Wasm.SessionOutcome, Wn.Wasm.SessionOutcome.not_done{}, Wn.Wasm.SessionOutcome.unsupported{}, h) : SubP.is_sunsup(_); Unit{})
    case Nil{} Wn.Wasm.Turn.effect{req, _, _}:
      h => (%Equal.sym(Wn.Wasm.SessionOutcome, Wn.Wasm.SessionOutcome.yield{[req]}, Wn.Wasm.SessionOutcome.unsupported{}, h) : SubP.is_sunsup(_); Unit{})
    case Con{+r, +rs2} Wn.Wasm.Turn.effect{+req, Wn.Wasm.Instance{+fx2, +s2, +cs2}, +left}:
      +fx = {Ex.Wasm.Fixed{m, can, pgs, rel} : Ex.Wasm.Fixed}
      %Equal.sym(Ex.Wasm.Fixed, fx2, fx, ht) :
        {Wn.Wasm.session.cons(req, Wn.Wasm.run_session.turn(rs2, Wn.Wasm.turn(left, Wn.Wasm.Instance{_, s2, cs2}, r))) != Wn.Wasm.SessionOutcome.unsupported{} : Wn.Wasm.SessionOutcome}
      SubP.dup_eq(Maybe<&2, Sx.Wasm.Externidx>, Wn.Wasm.export(Wn.Wasm.module.exports(m), Wn.Wasm.name.alloc()), Some{Sx.Wasm.Externidx.func{0}}, haexp,
        {Wn.Wasm.session.cons(req, Wn.Wasm.run_session.turn(rs2, Wn.Wasm.turn(left, Wn.Wasm.Instance{fx, s2, cs2}, r))) != Wn.Wasm.SessionOutcome.unsupported{} : Wn.Wasm.SessionOutcome})(
        ha1 => ha2 =>
        SubP.dup_eq(Maybe<&2, Sx.Wasm.Externidx>, Wn.Wasm.export(Wn.Wasm.module.exports(m), Wn.Wasm.name.run()), Some{Sx.Wasm.Externidx.func{1}}, hrexp,
          {Wn.Wasm.session.cons(req, Wn.Wasm.run_session.turn(rs2, Wn.Wasm.turn(left, Wn.Wasm.Instance{fx, s2, cs2}, r))) != Wn.Wasm.SessionOutcome.unsupported{} : Wn.Wasm.SessionOutcome})(
          hr1 => hr2 =>
          SubP.dup_eq(Maybe<&2, Sx.Wasm.Func>, Ex.Wasm.at(Sx.Wasm.Func, SubP.mod_funcs(m), 0), Some{Sx.Wasm.Func{0, ls0, bd0}}, hf0,
            {Wn.Wasm.session.cons(req, Wn.Wasm.run_session.turn(rs2, Wn.Wasm.turn(left, Wn.Wasm.Instance{fx, s2, cs2}, r))) != Wn.Wasm.SessionOutcome.unsupported{} : Wn.Wasm.SessionOutcome})(
            hfa => hfb =>
            SubP.dup_eq(Maybe<&2, Sx.Wasm.Func>, Ex.Wasm.at(Sx.Wasm.Func, SubP.mod_funcs(m), 1), Some{Sx.Wasm.Func{1, ls1, bd1}}, hf1,
              {Wn.Wasm.session.cons(req, Wn.Wasm.run_session.turn(rs2, Wn.Wasm.turn(left, Wn.Wasm.Instance{fx, s2, cs2}, r))) != Wn.Wasm.SessionOutcome.unsupported{} : Wn.Wasm.SessionOutcome})(
              hfc => hfd =>
              SubP.dup_eq(Maybe<&2, Sx.Wasm.Functype>, Ex.Wasm.at(Sx.Wasm.Functype, SubP.mod_types(m), 0),
                Some{Sx.Wasm.Functype{[Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}], [Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}]}}, ht0,
                {Wn.Wasm.session.cons(req, Wn.Wasm.run_session.turn(rs2, Wn.Wasm.turn(left, Wn.Wasm.Instance{fx, s2, cs2}, r))) != Wn.Wasm.SessionOutcome.unsupported{} : Wn.Wasm.SessionOutcome})(
                hta => htb =>
                SubP.dup_eq(Maybe<&2, Sx.Wasm.Functype>, Ex.Wasm.at(Sx.Wasm.Functype, SubP.mod_types(m), 1),
                  Some{Sx.Wasm.Functype{[Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}, Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}], [Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}]}}, ht1,
                  {Wn.Wasm.session.cons(req, Wn.Wasm.run_session.turn(rs2, Wn.Wasm.turn(left, Wn.Wasm.Instance{fx, s2, cs2}, r))) != Wn.Wasm.SessionOutcome.unsupported{} : Wn.Wasm.SessionOutcome})(
                  htc => htd =>
                  SubP.session_cons_ne_unsup(req, Wn.Wasm.run_session.turn(rs2, Wn.Wasm.turn(left, Wn.Wasm.Instance{fx, s2, cs2}, r)),
                    SubP.run_session_turn_ne_unsup(m, can, pgs, rel, rs2, Wn.Wasm.turn(left, Wn.Wasm.Instance{fx, s2, cs2}, r),
                      SubP.turn_safe(Wn.Wasm.length32(r), left, m, can, pgs, rel, s2, cs2, r, ha1, hr1, ls0, bd0, hfa, ls1, bd1, hfc, hta, htc),
                      ha2, hr2, ls0, bd0, hfb, ls1, bd1, hfd, htb, htd))))))))

def SubP.session_stored_ne_unsup(
  ms: Maybe<&2, Ex.Wasm.Store>, +f: Nat, +m: Sx.Wasm.Module, +can: List<&2, U32>, +pgs: Word(64n), +rel: Ex.Wasm.Relaxed,
  +cs: List<&2, Nat>, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>,
  hst: {Wn.Wasm.module.start(m) == None{} : Maybe<&2, U32>},
  hmexp: {Wn.Wasm.export(Wn.Wasm.module.exports(m), Wn.Wasm.name.memory()) == Some{Sx.Wasm.Externidx.memory{0}} : Maybe<&2, Sx.Wasm.Externidx>},
  haexp: {Wn.Wasm.export(Wn.Wasm.module.exports(m), Wn.Wasm.name.alloc()) == Some{Sx.Wasm.Externidx.func{0}} : Maybe<&2, Sx.Wasm.Externidx>},
  hrexp: {Wn.Wasm.export(Wn.Wasm.module.exports(m), Wn.Wasm.name.run()) == Some{Sx.Wasm.Externidx.func{1}} : Maybe<&2, Sx.Wasm.Externidx>},
  +ls0: List<&2, Sx.Wasm.Valtype>, +bd0: List<&2, Sx.Wasm.Instr>,
  hf0: {Ex.Wasm.at(Sx.Wasm.Func, SubP.mod_funcs(m), 0) == Some{Sx.Wasm.Func{0, ls0, bd0}} : Maybe<&2, Sx.Wasm.Func>},
  +ls1: List<&2, Sx.Wasm.Valtype>, +bd1: List<&2, Sx.Wasm.Instr>,
  hf1: {Ex.Wasm.at(Sx.Wasm.Func, SubP.mod_funcs(m), 1) == Some{Sx.Wasm.Func{1, ls1, bd1}} : Maybe<&2, Sx.Wasm.Func>},
  ht0: {Ex.Wasm.at(Sx.Wasm.Functype, SubP.mod_types(m), 0) ==
        Some{Sx.Wasm.Functype{[Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}], [Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}]}} : Maybe<&2, Sx.Wasm.Functype>},
  ht1: {Ex.Wasm.at(Sx.Wasm.Functype, SubP.mod_types(m), 1) ==
        Some{Sx.Wasm.Functype{[Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}, Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}], [Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}]}} : Maybe<&2, Sx.Wasm.Functype>}
) -> {Wn.Wasm.run_session.made(f, Wn.Wasm.instantiate.stored(ms, f, Ex.Wasm.Fixed{m, can, pgs, rel}, Wn.Wasm.module.start(m), cs), i, rs) != Wn.Wasm.SessionOutcome.unsupported{} : Wn.Wasm.SessionOutcome}:
  match ms:
    case None{}:
      h => (%Equal.sym(Wn.Wasm.SessionOutcome, Wn.Wasm.SessionOutcome.trap{}, Wn.Wasm.SessionOutcome.unsupported{}, h) : SubP.is_sunsup(_); Unit{})
    case Some{+s}:
      +fx = {Ex.Wasm.Fixed{m, can, pgs, rel} : Ex.Wasm.Fixed}
      %Equal.sym(Maybe<&2, U32>, Wn.Wasm.module.start(m), None{}, hst) :
        {Wn.Wasm.run_session.made(f, Wn.Wasm.instantiate.started(_, f, fx, s, cs), i, rs) != Wn.Wasm.SessionOutcome.unsupported{} : Wn.Wasm.SessionOutcome}
      SubP.dup_eq(Maybe<&2, Sx.Wasm.Externidx>, Wn.Wasm.export(Wn.Wasm.module.exports(m), Wn.Wasm.name.alloc()), Some{Sx.Wasm.Externidx.func{0}}, haexp,
        {Wn.Wasm.run_session.instance(Wn.Wasm.run.is_host(Wn.Wasm.Instance{fx, s, cs}), Nat.sub(f, 0n), Wn.Wasm.Instance{fx, s, cs}, i, rs) != Wn.Wasm.SessionOutcome.unsupported{} : Wn.Wasm.SessionOutcome})(
        ha1 => ha2 =>
        SubP.dup_eq(Maybe<&2, Sx.Wasm.Externidx>, Wn.Wasm.export(Wn.Wasm.module.exports(m), Wn.Wasm.name.run()), Some{Sx.Wasm.Externidx.func{1}}, hrexp,
          {Wn.Wasm.run_session.instance(Wn.Wasm.run.is_host(Wn.Wasm.Instance{fx, s, cs}), Nat.sub(f, 0n), Wn.Wasm.Instance{fx, s, cs}, i, rs) != Wn.Wasm.SessionOutcome.unsupported{} : Wn.Wasm.SessionOutcome})(
          hr1 => hr2 =>
          SubP.dup_eq(Maybe<&2, Sx.Wasm.Func>, Ex.Wasm.at(Sx.Wasm.Func, SubP.mod_funcs(m), 0), Some{Sx.Wasm.Func{0, ls0, bd0}}, hf0,
            {Wn.Wasm.run_session.instance(Wn.Wasm.run.is_host(Wn.Wasm.Instance{fx, s, cs}), Nat.sub(f, 0n), Wn.Wasm.Instance{fx, s, cs}, i, rs) != Wn.Wasm.SessionOutcome.unsupported{} : Wn.Wasm.SessionOutcome})(
            hfa => hfb =>
            SubP.dup_eq(Maybe<&2, Sx.Wasm.Func>, Ex.Wasm.at(Sx.Wasm.Func, SubP.mod_funcs(m), 1), Some{Sx.Wasm.Func{1, ls1, bd1}}, hf1,
              {Wn.Wasm.run_session.instance(Wn.Wasm.run.is_host(Wn.Wasm.Instance{fx, s, cs}), Nat.sub(f, 0n), Wn.Wasm.Instance{fx, s, cs}, i, rs) != Wn.Wasm.SessionOutcome.unsupported{} : Wn.Wasm.SessionOutcome})(
              hfc => hfd =>
              SubP.dup_eq(Maybe<&2, Sx.Wasm.Functype>, Ex.Wasm.at(Sx.Wasm.Functype, SubP.mod_types(m), 0),
                Some{Sx.Wasm.Functype{[Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}], [Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}]}}, ht0,
                {Wn.Wasm.run_session.instance(Wn.Wasm.run.is_host(Wn.Wasm.Instance{fx, s, cs}), Nat.sub(f, 0n), Wn.Wasm.Instance{fx, s, cs}, i, rs) != Wn.Wasm.SessionOutcome.unsupported{} : Wn.Wasm.SessionOutcome})(
                hta => htb =>
                SubP.dup_eq(Maybe<&2, Sx.Wasm.Functype>, Ex.Wasm.at(Sx.Wasm.Functype, SubP.mod_types(m), 1),
                  Some{Sx.Wasm.Functype{[Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}, Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}], [Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}]}}, ht1,
                  {Wn.Wasm.run_session.instance(Wn.Wasm.run.is_host(Wn.Wasm.Instance{fx, s, cs}), Nat.sub(f, 0n), Wn.Wasm.Instance{fx, s, cs}, i, rs) != Wn.Wasm.SessionOutcome.unsupported{} : Wn.Wasm.SessionOutcome})(
                  htc => htd =>
                  %Equal.sym(Bool, Wn.Wasm.run.is_host(Wn.Wasm.Instance{fx, s, cs}), True{},
                    SubP.is_host_true(m, can, pgs, rel, s, cs, hmexp, ha1, hr1, ls0, bd0, hfa, ls1, bd1, hfc, hta, htc)) :
                    {Wn.Wasm.run_session.instance(_, Nat.sub(f, 0n), Wn.Wasm.Instance{fx, s, cs}, i, rs) != Wn.Wasm.SessionOutcome.unsupported{} : Wn.Wasm.SessionOutcome}
                  SubP.dup_eq(Maybe<&2, Sx.Wasm.Externidx>, Wn.Wasm.export(Wn.Wasm.module.exports(m), Wn.Wasm.name.alloc()), Some{Sx.Wasm.Externidx.func{0}}, ha2,
                    {Wn.Wasm.run_session.turn(rs, Wn.Wasm.turn(Nat.sub(f, 0n), Wn.Wasm.Instance{fx, s, cs}, i)) != Wn.Wasm.SessionOutcome.unsupported{} : Wn.Wasm.SessionOutcome})(
                    ha3 => ha4 =>
                    SubP.dup_eq(Maybe<&2, Sx.Wasm.Externidx>, Wn.Wasm.export(Wn.Wasm.module.exports(m), Wn.Wasm.name.run()), Some{Sx.Wasm.Externidx.func{1}}, hr2,
                      {Wn.Wasm.run_session.turn(rs, Wn.Wasm.turn(Nat.sub(f, 0n), Wn.Wasm.Instance{fx, s, cs}, i)) != Wn.Wasm.SessionOutcome.unsupported{} : Wn.Wasm.SessionOutcome})(
                      hr3 => hr4 =>
                      SubP.dup_eq(Maybe<&2, Sx.Wasm.Func>, Ex.Wasm.at(Sx.Wasm.Func, SubP.mod_funcs(m), 0), Some{Sx.Wasm.Func{0, ls0, bd0}}, hfb,
                        {Wn.Wasm.run_session.turn(rs, Wn.Wasm.turn(Nat.sub(f, 0n), Wn.Wasm.Instance{fx, s, cs}, i)) != Wn.Wasm.SessionOutcome.unsupported{} : Wn.Wasm.SessionOutcome})(
                        hf0a => hf0b =>
                        SubP.dup_eq(Maybe<&2, Sx.Wasm.Func>, Ex.Wasm.at(Sx.Wasm.Func, SubP.mod_funcs(m), 1), Some{Sx.Wasm.Func{1, ls1, bd1}}, hfd,
                          {Wn.Wasm.run_session.turn(rs, Wn.Wasm.turn(Nat.sub(f, 0n), Wn.Wasm.Instance{fx, s, cs}, i)) != Wn.Wasm.SessionOutcome.unsupported{} : Wn.Wasm.SessionOutcome})(
                          hf1a => hf1b =>
                          SubP.dup_eq(Maybe<&2, Sx.Wasm.Functype>, Ex.Wasm.at(Sx.Wasm.Functype, SubP.mod_types(m), 0),
                            Some{Sx.Wasm.Functype{[Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}], [Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}]}}, htb,
                            {Wn.Wasm.run_session.turn(rs, Wn.Wasm.turn(Nat.sub(f, 0n), Wn.Wasm.Instance{fx, s, cs}, i)) != Wn.Wasm.SessionOutcome.unsupported{} : Wn.Wasm.SessionOutcome})(
                            ht0a => ht0b =>
                            SubP.dup_eq(Maybe<&2, Sx.Wasm.Functype>, Ex.Wasm.at(Sx.Wasm.Functype, SubP.mod_types(m), 1),
                              Some{Sx.Wasm.Functype{[Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}, Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}], [Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}]}}, htd,
                              {Wn.Wasm.run_session.turn(rs, Wn.Wasm.turn(Nat.sub(f, 0n), Wn.Wasm.Instance{fx, s, cs}, i)) != Wn.Wasm.SessionOutcome.unsupported{} : Wn.Wasm.SessionOutcome})(
                              ht1a => ht1b =>
                              SubP.run_session_turn_ne_unsup(m, can, pgs, rel, rs, Wn.Wasm.turn(Nat.sub(f, 0n), Wn.Wasm.Instance{fx, s, cs}, i),
                                SubP.turn_safe(Wn.Wasm.length32(i), Nat.sub(f, 0n), m, can, pgs, rel, s, cs, i, ha3, hr3, ls0, bd0, hf0a, ls1, bd1, hf1a, ht0a, ht1a),
                                ha4, hr4, ls0, bd0, hf0b, ls1, bd1, hf1b, ht0b, ht1b)))))))))))))

def SubP.session_sized_mems_ne_unsup(
  ms: Maybe<&2, List<&2, Mm.Wasm.Mem>>, +f: Nat, +m: Sx.Wasm.Module, +pages: Word(64n), +grows: List<&2, Bool>, +cs: List<&2, Nat>,
  rb: Ex.Wasm.Relaxed & List<&2, Bool>, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>,
  abi: SubP.HostAbi(m)
) -> {Wn.Wasm.run_session.made(f, Wn.Wasm.instantiate.sized(ms, f, m, pages, grows, cs, rb), i, rs) != Wn.Wasm.SessionOutcome.unsupported{} : Wn.Wasm.SessionOutcome}:
  match ms:
    case None{}:
      h => (%Equal.sym(Wn.Wasm.SessionOutcome, Wn.Wasm.SessionOutcome.out_of_memory{}, Wn.Wasm.SessionOutcome.unsupported{}, h) : SubP.is_sunsup(_); Unit{})
    case Some{+mems}:
      (rel, bits) = rb
      match abi:
        case Tuple{hst, Tuple{hmexp, Tuple{haexp, Tuple{hrexp, Tuple{+ls0, Tuple{+bd0, Tuple{hf0, Tuple{+ls1, Tuple{+bd1, Tuple{hf1, Tuple{ht0, ht1}}}}}}}}}}}:
          SubP.session_stored_ne_unsup(Wn.Wasm.instantiate.store(m, mems, grows, bits), f, m,
            Vd.Wasm.valid.canon(Wn.Wasm.module.types(m), Wn.Wasm.module.types(m), Nil{}, 0),
            pages, rel, cs, i, rs, hst, hmexp, haexp, hrexp, ls0, bd0, hf0, ls1, bd1, hf1, ht0, ht1)

def SubP.session_accepted_ne_unsup(
  ok: Bool, +f: Nat, m: Sx.Wasm.Module, +pages: Word(64n), +grows: List<&2, Bool>, +cs: List<&2, Nat>, +bits: List<&2, Bool>,
  +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>,
  abi: SubP.HostAbi(m)
) -> {Wn.Wasm.run_session.made(f, Wn.Wasm.instantiate.accepted(ok, f, m, pages, grows, cs, bits), i, rs) != Wn.Wasm.SessionOutcome.unsupported{} : Wn.Wasm.SessionOutcome}:
  match ok:
    case False{}:
      h => (%Equal.sym(Wn.Wasm.SessionOutcome, Wn.Wasm.SessionOutcome.refused{}, Wn.Wasm.SessionOutcome.unsupported{}, h) : SubP.is_sunsup(_); Unit{})
    case True{}:
      match m:
        case Sx.Wasm.Module{ts, fs, tables, +mems, globals, tags, elems, datas, start, exports}:
          SubP.session_sized_mems_ne_unsup(Wn.Wasm.mems(mems, pages), f,
            Sx.Wasm.Module{ts, fs, tables, mems, globals, tags, elems, datas, start, exports},
            pages, grows, cs, Wn.Wasm.relaxed(Ex.Wasm.bits(11n, bits)), i, rs, abi)

# UNIVERSAL THEOREM 2 (Session in_subset): Any decoded, valid Wasm 3.0 module
# with HostAbi satisfies Session.InSubset for EVERY f, i, rs, and engine!
def SubP.session_in_subset(
  +f: Nat, +w: List<&2, Word(8n)>, +m: Sx.Wasm.Module, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, eng: Wn.Wasm.Engine,
  hdec: {Dc.Wasm.decode.module(w) == Some{m} : Maybe<&2, Sx.Wasm.Module>},
  hval: {Vd.Wasm.valid.module(m) == True{} : Bool},
  abi: SubP.HostAbi(m)
) -> {Wn.Wasm.run_session(f, w, i, rs, eng) != Wn.Wasm.SessionOutcome.unsupported{} : Wn.Wasm.SessionOutcome}:
  match eng:
    case Wn.Wasm.Engine{+pages, +grows, +a, +cs, +bits}:
      %Equal.sym(Maybe<&2, Sx.Wasm.Module>, Dc.Wasm.decode.module(w), Some{m}, hdec) :
        {Wn.Wasm.run_session.made(f, Wn.Wasm.instantiate.decoded(f, _, Wn.Wasm.Engine{pages, grows, a, cs, bits}), i, rs) != Wn.Wasm.SessionOutcome.unsupported{} : Wn.Wasm.SessionOutcome}
      %Equal.sym(Bool, Vd.Wasm.valid.module(m), True{}, hval) :
        {Wn.Wasm.run_session.made(f, Wn.Wasm.instantiate.valid(_, f, m, Wn.Wasm.Engine{pages, grows, a, cs, bits}), i, rs) != Wn.Wasm.SessionOutcome.unsupported{} : Wn.Wasm.SessionOutcome}
      SubP.session_accepted_ne_unsup(a, f, m, pages, grows, cs, bits, i, rs, abi)

# Concrete HostAbi proof for ANY RP.linked_module(entry)
def SubP.code_locals(c: Dc.Wasm.Code) -> List<&2, Sx.Wasm.Valtype>:
  match c:
    case Dc.Wasm.Code{ls, _}: ls

def SubP.code_body(c: Dc.Wasm.Code) -> List<&2, Sx.Wasm.Instr>:
  match c:
    case Dc.Wasm.Code{_, bd}: bd

def SubP.linked_abi(+entry: Dc.Wasm.Code) -> SubP.HostAbi(RP.RP.linked_module(entry)):
  Tuple{{==}, Tuple{{==}, Tuple{{==}, Tuple{{==},
    Tuple{SubP.code_locals(RP.RP.code.host_alloc()), Tuple{SubP.code_body(RP.RP.code.host_alloc()), Tuple{{==},
    Tuple{SubP.code_locals(RP.RP.code.host_run(8)), Tuple{SubP.code_body(RP.RP.code.host_run(8)), Tuple{{==},
    Tuple{{==}, {==}}}}}}}}}}}}

# INSTANTIATIONS: Both native 64-bit modules are 100% in_subset (batch & session)!
def SubP.id_module_in_subset(+f: Nat, +i: List<&2, Word(8n)>, +eng: Wn.Wasm.Engine) ->
  {Wn.Wasm.run(f, RP.RP.id_module_bytes(), i, eng) != Wn.Wasm.Outcome.unsupported{} : Wn.Wasm.Outcome}:
  SubP.in_subset(f, RP.RP.id_module_bytes(), RP.RP.linked_module(RP.RP.code.id_entry()), i, eng,
    RP.RP.decode_id_module(), RP.RP.valid_id_module(), SubP.linked_abi(RP.RP.code.id_entry()))

def SubP.id_module_session_in_subset(+f: Nat, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +eng: Wn.Wasm.Engine) ->
  {Wn.Wasm.run_session(f, RP.RP.id_module_bytes(), i, rs, eng) != Wn.Wasm.SessionOutcome.unsupported{} : Wn.Wasm.SessionOutcome}:
  SubP.session_in_subset(f, RP.RP.id_module_bytes(), RP.RP.linked_module(RP.RP.code.id_entry()), i, rs, eng,
    RP.RP.decode_id_module(), RP.RP.valid_id_module(), SubP.linked_abi(RP.RP.code.id_entry()))

def SubP.session_module_in_subset(+f: Nat, +i: List<&2, Word(8n)>, +eng: Wn.Wasm.Engine) ->
  {Wn.Wasm.run(f, Rt.Router.emit_session_module(), i, eng) != Wn.Wasm.Outcome.unsupported{} : Wn.Wasm.Outcome}:
  SubP.in_subset(f, Rt.Router.emit_session_module(), RP.RP.linked_module(RP.RP.code.session_entry()), i, eng,
    RP.RP.decode_session_module(), RP.RP.valid_session_module(), SubP.linked_abi(RP.RP.code.session_entry()))

def SubP.session_module_session_in_subset(+f: Nat, +i: List<&2, Word(8n)>, +rs: List<&2, List<&2, Word(8n)>>, +eng: Wn.Wasm.Engine) ->
  {Wn.Wasm.run_session(f, Rt.Router.emit_session_module(), i, rs, eng) != Wn.Wasm.SessionOutcome.unsupported{} : Wn.Wasm.SessionOutcome}:
  SubP.session_in_subset(f, Rt.Router.emit_session_module(), RP.RP.linked_module(RP.RP.code.session_entry()), i, rs, eng,
    RP.RP.decode_session_module(), RP.RP.valid_session_module(), SubP.linked_abi(RP.RP.code.session_entry()))
