import Base
import ../../../src/Shared/shared.bend as Sd
import ../../../src/Book/impl.bend as Bk
import ../../../src/Eval/impl.bend as El
import ../../../src/Program/impl.bend as Pg
import ../../../src/Targets/Wasm/Model/impl.bend as Wa
import ../../../src/Targets/Wasm/Model/shared/shared/syntax.bend as Sx
import ../../../src/Targets/Wasm/Model/shared/shared/memory.bend as Mm
import ../../../src/Targets/Wasm/Model/shared/exec.bend as Ex
import ../../../src/Targets/Wasm/Build/impl.bend as Bui

type Wasm.Outcome is Data:
  Wasm.Outcome.result{bytes: List<&2, Word(8n)>}
  Wasm.Outcome.out_of_memory{}
  Wasm.Outcome.out_of_stack{}
  Wasm.Outcome.refused{}
  Wasm.Outcome.no_result{}
  Wasm.Outcome.unsupported{}
  Wasm.Outcome.trap{}
  Wasm.Outcome.not_done{}

def Wasm.run.read.if(ok: Bool, is64: Bool, m: Mm.Wasm.Bytes(), a: Word(64n), n: Word(32n)) -> Wasm.Outcome:
  match ok:
    case True{}:
      Wasm.Outcome.result{Wa.Wasm.mem.read_bytes(Word.to_nat(32n, n), is64, m, a)}
    case False{}:
      Wasm.Outcome.trap{}

def Wasm.run.read(m: Mm.Wasm.Mem, +a: Word(32n), +n: Word(32n)) -> Wasm.Outcome:
  match m:
    case Mm.Wasm.Mem{is64, pages, _, bytes}:
      Wasm.run.read.if(Mm.Wasm.Mem.fits(pages, Mm.Wasm.Mem.wide(Sd.Word.pad(32n, 32n, a)), Sd.Word.pad(32n, 32n, n)), is64, bytes,
        Sd.Word.pad(32n, 32n, a), n)

def Wasm.run.output.of(a: Maybe<&2, Word(32n)>, n: Maybe<&2, Word(32n)>, m: Mm.Wasm.Mem) -> Wasm.Outcome:
  match a n:
    case Some{x} Some{k}:
      Wasm.run.read(m, x, k)
    case _ _:
      Wasm.Outcome.trap{}

def Wasm.run.output.if(ok: Bool, bytes: Mm.Wasm.Bytes(), a: U32, n: U32) -> Wasm.Outcome:
  match ok:
    case True{}:
      Wasm.Outcome.result{Ex.Wasm.read.bytes(U32.to_nat(n), bytes, a)}
    case False{}:
      Wasm.Outcome.trap{}

def Wasm.run.output.n(+p: U32, +a: U32, r: Ex.Wasm.Peek<U32>) -> Wasm.Outcome:
  match r:
    case Ex.Wasm.Peek{+n, bytes}:
      Wasm.run.output.if(Ex.Wasm.fits(p, a, n), bytes, a, n)

def Wasm.run.output.a(+p: U32, r: Ex.Wasm.Peek<U32>) -> Wasm.Outcome:
  match r:
    case Ex.Wasm.Peek{a, bytes}:
      Wasm.run.output.n(p, a, Ex.Wasm.read32(bytes, 4))

def Wasm.run.output.at(ok: Bool, p: U32, bytes: Mm.Wasm.Bytes()) -> Wasm.Outcome:
  match ok:
    case True{}:
      Wasm.run.output.a(p, Ex.Wasm.read32(bytes, 0))
    case False{}:
      Wasm.Outcome.trap{}

def Wasm.run.output(m: Maybe<&2, Mm.Wasm.Mem>) -> Wasm.Outcome:
  match m:
    case Some{Mm.Wasm.Mem{False{}, +pages, _, bytes}}:
      Wasm.run.output.at(Ex.Wasm.fits(Ex.Wasm.u32(pages), 0, 8), Ex.Wasm.u32(pages), bytes)
    case Some{Mm.Wasm.Mem{True{}, +pages, +max, +bytes}}:
      Wasm.run.output.of(Mm.Wasm.Mem.load(4n, Mm.Wasm.Mem{True{}, pages, max, bytes}, Word.zero(64n), Word.zero(64n)),
        Mm.Wasm.Mem.load(4n, Mm.Wasm.Mem{True{}, pages, max, bytes}, Word.zero(64n), Sd.Word.from_nat(64n, 4n)),
        Mm.Wasm.Mem{True{}, pages, max, bytes})
    case None{}:
      Wasm.Outcome.trap{}

def Wasm.run.status(zero: Bool, one: Bool, two: Bool, m: Maybe<&2, Mm.Wasm.Mem>) -> Wasm.Outcome:
  match zero one two:
    case True{} _ _:
      Wasm.run.output(m)
    case False{} True{} _:
      Wasm.Outcome.out_of_memory{}
    case False{} False{} True{}:
      Wasm.Outcome.no_result{}
    case False{} False{} False{}:
      Wasm.Outcome.trap{}

def Wasm.run.ran(r: Wa.Wasm.Invoked) -> Wasm.Outcome:
  match r:
    case Wa.Wasm.Invoked.values{Con{Sx.Wasm.Value.i32{+s}, _}, inst, _}:
      Wasm.run.status(U32.is_eq(s, 0), U32.is_eq(s, 1), U32.is_eq(s, 2), Wa.Wasm.run.mem(inst))
    case Wa.Wasm.Invoked.trap{_}:
      Wasm.Outcome.trap{}
    case Wa.Wasm.Invoked.exception{_}:
      Wasm.Outcome.trap{}
    case Wa.Wasm.Invoked.out_of_stack{_}:
      Wasm.Outcome.out_of_stack{}
    case Wa.Wasm.Invoked.not_done{}:
      Wasm.Outcome.not_done{}
    case Wa.Wasm.Invoked.unsupported{}:
      Wasm.Outcome.unsupported{}
    case _:
      Wasm.Outcome.trap{}

def Wasm.run.written(m: Maybe<&2, Mm.Wasm.Mem>, f: Nat, inst: Wa.Wasm.Instance, a: U32, n: U32) -> Wasm.Outcome:
  match m inst:
    case Some{mem} Wa.Wasm.Instance{+fx, s, cs}:
      Wasm.run.ran(Wa.Wasm.invoke(f,
        Wa.Wasm.Instance{fx, Ex.Wasm.Store.with_mem(s, Maybe.default(&2, U32, Wa.Wasm.host.index(fx), 0), mem), cs}, Wa.Wasm.name.run(),
        [Sx.Wasm.Value.i32{a}, Sx.Wasm.Value.i32{n}]))
    case None{} _:
      Wasm.Outcome.trap{}

def Wasm.run.written32(ok: Bool, f: Nat, inst: Wa.Wasm.Instance, m: Mm.Wasm.Mem, a: U32, n: U32) -> Wasm.Outcome:
  match ok:
    case True{}:
      Wasm.run.written(Some{m}, f, inst, a, n)
    case False{}:
      Wasm.Outcome.trap{}

def Wasm.run.input.of(m: Maybe<&2, Mm.Wasm.Mem>, f: Nat, inst: Wa.Wasm.Instance, +a: U32, +n: U32, i: List<&2, Word(8n)>) -> Wasm.Outcome:
  match m:
    case Some{Mm.Wasm.Mem{False{}, +pages, max, bytes}}:
      Wasm.run.written32(Ex.Wasm.fits(Ex.Wasm.u32(pages), a, n), f, inst,
        Mm.Wasm.Mem{False{}, pages, max, Ex.Wasm.write.bytes(i, a, bytes)}, a, n)
    case Some{Mm.Wasm.Mem{True{}, pages, max, bytes}}:
      Wasm.run.written(Mm.Wasm.Mem.write(Mm.Wasm.Mem{True{}, pages, max, bytes}, Ex.Wasm.w64(a), i), f, inst, a, n)
    case None{}:
      Wasm.Outcome.trap{}

def Wasm.run.input(f: Nat, +inst: Wa.Wasm.Instance, a: U32, n: U32, i: List<&2, Word(8n)>) -> Wasm.Outcome:
  Wasm.run.input.of(Wa.Wasm.run.mem(inst), f, inst, a, n, i)

def Wasm.run.alloced.if(full: Bool, f: Nat, inst: Wa.Wasm.Instance, a: U32, n: U32, i: List<&2, Word(8n)>) -> Wasm.Outcome:
  match full:
    case True{}:
      Wasm.Outcome.out_of_memory{}
    case False{}:
      Wasm.run.input(f, inst, a, n, i)

def Wasm.run.alloced(r: Wa.Wasm.Invoked, f: Nat, n: U32, i: List<&2, Word(8n)>) -> Wasm.Outcome:
  match r:
    case Wa.Wasm.Invoked.values{Con{Sx.Wasm.Value.i32{+a}, _}, inst, used}:
      Wasm.run.alloced.if(U32.is_eq(a, 4294967295), Nat.sub(f, used), inst, a, n, i)
    case Wa.Wasm.Invoked.trap{_}:
      Wasm.Outcome.trap{}
    case Wa.Wasm.Invoked.exception{_}:
      Wasm.Outcome.trap{}
    case Wa.Wasm.Invoked.out_of_stack{_}:
      Wasm.Outcome.out_of_stack{}
    case Wa.Wasm.Invoked.not_done{}:
      Wasm.Outcome.not_done{}
    case Wa.Wasm.Invoked.unsupported{}:
      Wasm.Outcome.unsupported{}
    case _:
      Wasm.Outcome.trap{}

def Wasm.run.sized(n: Maybe<&2, U32>, +f: Nat, inst: Wa.Wasm.Instance, i: List<&2, Word(8n)>) -> Wasm.Outcome:
  match n:
    case None{}:
      Wasm.Outcome.out_of_memory{}
    case Some{+k}:
      Wasm.run.alloced(Wa.Wasm.invoke(f, inst, Wa.Wasm.name.alloc(), [Sx.Wasm.Value.i32{k}]), f, k, i)

def Wasm.run.instance(ok: Bool, f: Nat, inst: Wa.Wasm.Instance, +i: List<&2, Word(8n)>) -> Wasm.Outcome:
  match ok:
    case True{}:
      Wasm.run.sized(Wa.Wasm.length32(i), f, inst, i)
    case False{}:
      Wasm.Outcome.unsupported{}

def Wasm.run.made(f: Nat, made: Wa.Wasm.Made, i: List<&2, Word(8n)>) -> Wasm.Outcome:
  match made:
    case Wa.Wasm.Made.instance{+inst, used}:
      Wasm.run.instance(Wa.Wasm.run.is_host(inst), Nat.sub(f, used), inst, i)
    case Wa.Wasm.Made.unsupported{}:
      Wasm.Outcome.unsupported{}
    case Wa.Wasm.Made.refused{}:
      Wasm.Outcome.refused{}
    case Wa.Wasm.Made.out_of_memory{}:
      Wasm.Outcome.out_of_memory{}
    case Wa.Wasm.Made.trap{}:
      Wasm.Outcome.trap{}
    case Wa.Wasm.Made.exception{}:
      Wasm.Outcome.trap{}
    case Wa.Wasm.Made.out_of_stack{}:
      Wasm.Outcome.out_of_stack{}
    case Wa.Wasm.Made.not_done{}:
      Wasm.Outcome.not_done{}

def Wasm.run(+f: Nat, w: List<&2, Word(8n)>, i: List<&2, Word(8n)>, e: Wa.Wasm.Engine) -> Wasm.Outcome:
  Wasm.run.made(f, Wa.Wasm.instantiate(f, w, e), i)

def Program.result.if(ok: Bool, v: Bk.Term) -> Maybe<&2, List<&2, Word(8n)>>:
  match ok:
    case True{}:
      Pg.Program.unbytes(v)
    case False{}:
      None{}

def Program.result(ds: List<&2, Bk.Def>, r: Maybe<Bk.Term>) -> Maybe<&2, List<&2, Word(8n)>>:
  match r:
    case None{}:
      None{}
    case Some{+v}:
      Program.result.if(El.Eval.vals(ds, v, False{}), v)

def Program.gives.of(r: Maybe<List<&2, Bk.Def>>, i: List<&2, Word(8n)>, n: Nat) -> Maybe<&2, List<&2, Word(8n)>>:
  match r:
    case None{}:
      None{}
    case Some{+ds}:
      Program.result(ds, El.Eval.steps(n, ds, Pg.Program.start(i)))

def Program.gives(p: List<&2, Word(8n)>, i: List<&2, Word(8n)>, n: Nat) -> Maybe<&2, List<&2, Word(8n)>>:
  Program.gives.of(Bk.Book.read(p), i, n)

def Program.largest.of(r: Maybe<List<&2, Bk.Def>>, i: List<&2, Word(8n)>, n: Nat) -> Nat:
  match r:
    case None{}:
      0n
    case Some{ds}:
      Pg.Program.largest.go(n, ds, Pg.Program.start(i))

def Program.largest(p: List<&2, Word(8n)>, i: List<&2, Word(8n)>, n: Nat) -> Nat:
  Program.largest.of(Bk.Book.read(p), i, n)

def Program.need(+p: List<&2, Word(8n)>, i: List<&2, Word(8n)>, n: Nat) -> Nat:
  Nat.add(Nat.mul(64n, Nat.add(Pg.Program.size(p), Program.largest(p, i, n))), 16777216n)

def Compiler.fuel() -> Nat:
  1000n

def Compiler.compile(+p: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Bui.Bytes.build(Compiler.fuel(), p)

def Unpack.at(here: Bool, p: List<&2, Word(8n)>, before: Maybe<&2, List<&2, Word(8n)>>) -> Maybe<&2, List<&2, Word(8n)>>:
  match here:
    case True{}:
      Some{p}
    case False{}:
      before

def Unpack.part(+i: Nat, ps: List<&2, List<&2, Word(8n)>>) -> Maybe<&2, List<&2, Word(8n)>>:
  match ps:
    case Nil{}:
      None{}
    case Con{p, +rest}:
      Unpack.at(Nat.is_eq(i, List.length(&2, List<&2, Word(8n)>, rest)), p, Unpack.part(i, rest))
