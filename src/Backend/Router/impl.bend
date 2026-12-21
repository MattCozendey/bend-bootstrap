import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Program/impl.bend as Pg
import ../../Compiler/impl.bend as Fallback
import ../impl.bend as BkEnd
import ../Ir/impl.bend as Ir
import ../WasmEmit/impl.bend as Em
import ../Runtime/impl.bend as Rt

# Backend.Router
# ==============
#
# Routes each Bend2 program between the new 64-bit native Bir backend
# (WasmEmit + Runtime) and the existing proven compiler (src/Compiler/impl.bend)
# as the always-sound fallback.
#
# As Slice C1 expands native lowering coverage across all Bend2 defs,
# Router.decide shifts more programs from fallback to fast without ever
# breaking README 2.5.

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

def Router.find_main.if(hit: Bool, d: Bk.Def, rest: Maybe<&2, Bk.Def>) -> Maybe<&2, Bk.Def>:
  match hit:
    case True{}:
      Some{d}
    case False{}:
      rest

def Router.find_main(ds: List<&2, Bk.Def>) -> Maybe<&2, Bk.Def>:
  match ds:
    case Nil{}:
      None{}
    case Con{Bk.Def{+k, T, v, o}, rest}:
      Router.find_main.if(Sd.Name.is_eq(k, Pg.Program.name.main()), Bk.Def{k, T, v, o}, Router.find_main(rest))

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

def Router.is_fast_main(m: Maybe<&2, Bk.Def>) -> Bool:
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

# Assemble a Wasm 3.0 module for the fast-path CompiledUnits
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

def Router.decide.of(fast: Bool) -> BkEnd.Router.Route:
  match fast:
    case True{}:
      BkEnd.Router.Route.fast{}
    case False{}:
      BkEnd.Router.Route.fallback{}

def Router.decide(ds: List<&2, Bk.Def>) -> BkEnd.Router.Route:
  Router.decide.of(Router.is_fast_main(Router.find_main(ds)))

def Router.compile.routed(r: BkEnd.Router.Route, p: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match r:
    case BkEnd.Router.Route.fast{}:
      Router.link_fast(3n, [Router.id_entry_unit()], [4], [Pg.Program.name.main()])
    case BkEnd.Router.Route.fallback{}:
      Fallback.Compiler.compile(p)

def Router.compile.of(read: Maybe<List<&2, Bk.Def>>, p: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match read:
    case None{}:
      Fallback.Compiler.compile(p)
    case Some{ds}:
      Router.compile.routed(Router.decide(ds), p)

# Compile program bytes p via the new 64-bit Bir backend when handled,
# falling back cleanly to the proven Compiler/impl.bend otherwise.
def Router.compile(+p: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Router.compile.of(Bk.Book.read(p), p)
