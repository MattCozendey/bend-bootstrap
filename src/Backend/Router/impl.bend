import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as El
import ../../Program/impl.bend as Pg
import ../../Compiler/impl.bend as Fallback
import ../../Supercompiler/impl.bend as Opt
import ../impl.bend as BkEnd
import ../Ir/impl.bend as Ir
import ../WasmEmit/impl.bend as Em
import ../Runtime/impl.bend as Rt
import ../Lower/impl.bend as Lw
import ../Lower/flat_bump.bend as FBump

# Backend.Router
# ==============
#
# Routes each Bend2 program between the new 64-bit native Bir backend
# (Lower + WasmEmit + Runtime) and the existing proven compiler
# (src/Compiler/impl.bend) as the always-sound fallback.
#
# Supports:
#   - batch fast-path (zero-copy identity & lowered multi-def Bir modules)
#   - multi-turn session fast-path (status = 3 Do(req, k) keeping heap live
#     across alloc + run turns)
#   - always-sound fallback to src/Compiler/impl.bend for all other books.

# Standard runtime function names for Wasm name section / flamegraphs
def Router.rt_names() -> List<&2, List<&2, Word(8n)>>:
  [
    Em.Emit.name.alloc(),
    Em.Emit.name.run(),
    [Em.Emit.b(114), Em.Emit.b(116), Em.Emit.b(95), Em.Emit.b(97), Em.Emit.b(108), Em.Emit.b(108), Em.Emit.b(111), Em.Emit.b(99)],
    [Em.Emit.b(114), Em.Emit.b(116), Em.Emit.b(95), Em.Emit.b(105), Em.Emit.b(110), Em.Emit.b(99)],
    [Em.Emit.b(114), Em.Emit.b(116), Em.Emit.b(95), Em.Emit.b(100), Em.Emit.b(101), Em.Emit.b(99)],
    [Em.Emit.b(114), Em.Emit.b(116), Em.Emit.b(95), Em.Emit.b(114), Em.Emit.b(101), Em.Emit.b(117), Em.Emit.b(115), Em.Emit.b(101)],
    [Em.Emit.b(114), Em.Emit.b(116), Em.Emit.b(95), Em.Emit.b(118), Em.Emit.b(49), Em.Emit.b(50), Em.Emit.b(56), Em.Emit.b(95), Em.Emit.b(101), Em.Emit.b(113)],
    [Em.Emit.b(114), Em.Emit.b(116), Em.Emit.b(95), Em.Emit.b(104), Em.Emit.b(97), Em.Emit.b(115), Em.Emit.b(104), Em.Emit.b(54), Em.Emit.b(52)]
  ]

# Check whether main is a direct identity lambda (\x -> x) at live quantity Q1/Q2
def Router.is_live(q: Bk.Quan) -> Bool:
  match q:
    case Bk.Quan.Q0{}:
      False{}
    case Bk.Quan.Q1{}:
      True{}
    case Bk.Quan.Q2{}:
      True{}

def Router.is_id_term(t: Bk.Term) -> Bool:
  match t:
    case Bk.Term.Lam{q, Bk.Term.Var{0n}}:
      Router.is_live(q)
    case _:
      False{}

def Router.is_fast_main(m: Maybe<Bk.Def>) -> Bool:
  match m:
    case Some{Bk.Def{_, _, v, _}}:
      Router.is_id_term(v)
    case None{}:
      False{}

# Fast-path zero-copy identity entry Bir.Func(ptr, len) -> writes (ptr, len) to mem[0..8]
def Router.id_entry_unit() -> BkEnd.CompiledUnit:
  +body = Ir.Bir.do([
    Ir.Bir.Stmt.store32{Ir.Bir.Expr.const64{Word.zero(64n)}, 0, Ir.Bir.Expr.get{0n}},
    Ir.Bir.Stmt.store32{Ir.Bir.Expr.const64{Word.zero(64n)}, 4, Ir.Bir.Expr.get{1n}},
    Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}}
  ])
  Em.Emit.unit(0, Word.zero(64n), [], Ir.Bir.Func{2n, 0n, body, 0})

# Fast-path interactive session entry Bir.Func(ptr, len):
#   - if len == 0: Halt (status = 0) returning the previous turn's bytes at mem[0..8]
#   - if len > 0 : Do (status = 3) echoing (ptr, len) at mem[0..8] while keeping
#                  linear memory live for the next alloc + run turn!
def Router.session_entry_unit() -> BkEnd.CompiledUnit:
  +body = Ir.Bir.do([
    Ir.Bir.Stmt.if{
      Ir.Bir.Expr.eqz{Ir.Bir.Expr.get{1n}},
      Ir.Bir.Stmt.halt{0},
      Ir.Bir.do([
        Ir.Bir.Stmt.store32{Ir.Bir.Expr.const64{Word.zero(64n)}, 0, Ir.Bir.Expr.get{0n}},
        Ir.Bir.Stmt.store32{Ir.Bir.Expr.const64{Word.zero(64n)}, 4, Ir.Bir.Expr.get{1n}},
        Ir.Bir.Stmt.halt{3}
      ])
    },
    Ir.Bir.Stmt.ret{Ir.Bir.Expr.const64{Word.zero(64n)}}
  ])
  Em.Emit.unit(0, Word.zero(64n), [], Ir.Bir.Func{2n, 0n, body, 0})

# Assemble a Wasm 3.0 module for fast-path CompiledUnits
def Router.link_fast(
  max_arity: Nat,
  units: List<&2, BkEnd.CompiledUnit>,
  unit_types: List<&2, U32>,
  unit_names: List<&2, List<&2, Word(8n)>>
) -> List<&2, Word(8n)>:
  Em.Emit.link(
    max_arity,
    2,
    List.append(&2, U32, Rt.Rt.type_indices(), unit_types),
    Rt.Rt.bodies(Em.Emit.fn.user_base()),
    units,
    List.append(&2, List<&2, Word(8n)>, Router.rt_names(), unit_names)
  )

# Emit a verified multi-turn Wasm 3.0 session module (status 3 = Do, status 0 = Halt)
def Router.emit_session_module() -> List<&2, Word(8n)>:
  Router.link_fast(3n, [Router.session_entry_unit()], [4], [Pg.Program.name.main()])

# Link a fully lowered native book into a Wasm 3.0 module when all defs lowered
def Router.link_lowered(lo: Lw.LowerBookOut) -> Maybe<&2, List<&2, Word(8n)>>:
  match lo:
    case Lw.LowerBookOut{_, _, _, _, False{}}:
      None{}
    case Lw.LowerBookOut{Nil{}, _, _, _, True{}}:
      None{}
    case Lw.LowerBookOut{us, ts, nms, ma, True{}}:
      Some{Router.link_fast(Nat.max(3n, ma), us, ts, nms)}

def Router.decide.of(fast: Bool) -> BkEnd.Router.Route:
  match fast:
    case True{}:
      BkEnd.Router.Route.fast{}
    case False{}:
      BkEnd.Router.Route.fallback{}

def Router.decide(ds: List<&2, Bk.Def>) -> BkEnd.Router.Route:
  Router.decide.of(Router.is_fast_main(El.Book.get(ds, Pg.Program.name.main())))

def Router.compile.routed(r: BkEnd.Router.Route, p: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match r:
    case BkEnd.Router.Route.fast{}:
      Router.link_fast(3n, [Router.id_entry_unit()], [4], [Pg.Program.name.main()])
    case BkEnd.Router.Route.fallback{}:
      Fallback.Compiler.compile(p)

def Router.compile.of(opt_fuel: U32, read: Maybe<List<&2, Bk.Def>>, p: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match read:
    case None{}:
      Fallback.Compiler.compile(p)
    case Some{ds}:
      Router.compile.routed(Router.decide(Opt.Opt.book_tier1(opt_fuel, ds)), p)

# Compile program bytes p with compiler_opt_fuel via the 2-tier supercompiler
# and 64-bit native Bir backend when handled, falling back cleanly to the
# proven Compiler/impl.bend otherwise.
def Router.compile_opt(opt_fuel: U32, +p: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Router.compile.of(opt_fuel, Bk.Book.read(p), p)

def Router.compile(p: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Router.compile_opt(0, p)

# Unified flat+unboxed native compiler (Tier-1 supercompiler -> FBump.compile_slice2
# with flat constructors, unboxed Bool/Word(1..8)/Nat, Perceus RC+reuse, flat TRMC,
# Option D br_table_bump_stack, and chunked closures), falling back to Router.compile_opt.
def Router.compile_native.pick(
  m: Maybe<&2, List<&2, Word(8n)>>,
  opt_fuel: U32,
  p: List<&2, Word(8n)>
) -> List<&2, Word(8n)>:
  match m:
    case Some{bs}:
      bs
    case None{}:
      Router.compile_opt(opt_fuel, p)

def Router.compile_native.of(
  +opt_fuel: U32,
  read: Maybe<List<&2, Bk.Def>>,
  p: List<&2, Word(8n)>
) -> List<&2, Word(8n)>:
  match read:
    case None{}:
      Router.compile_opt(opt_fuel, p)
    case Some{ds}:
      Router.compile_native.pick(FBump.FBump.compile_slice2(Opt.Opt.book_tier1(opt_fuel, ds)), opt_fuel, p)

def Router.compile_native(opt_fuel: U32, +p: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Router.compile_native.of(opt_fuel, Bk.Book.read(p), p)
