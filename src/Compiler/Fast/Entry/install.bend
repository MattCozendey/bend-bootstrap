import Base
import ../../../Wasm/impl.bend as W
import ../../../Book/impl.bend as B
import ../../Cir/impl.bend as C
import ../../Machine/impl.bend as M
import ../Nil/impl.bend as I
import ./schema.bend as ABI
import ./words.bend as Words
import ./check.bend as Test
import ./output.bend as Out
import ./isolated.bend as F

def accepted(r: Maybe<List<&2, B.Def>>) -> Bool:
  match r:
    case None{}: False{}
    case Some{ds}: I.accepts(ds)

def eligible(+p: List<&2, Word(8n)>) -> Bool:
  M.Img.small(p, 0) && accepted(B.Book.read(p))

# Build the guard once, during compiler assembly. Its miss edge leaves
# the original run locals, operand stack, and memory intact.
def sized(ok: Bool, n: U32, tests: List<&2, Test.Check>, rest: List<&2, W.Wasm.Instr>) -> List<&2, W.Wasm.Instr>:
  match ok:
    case False{}: Test.code(n, tests, Out.code(), rest)
    case True{}: rest

def select(ok: Bool, len: Maybe<&2, U32>, plan: Maybe<List<&2, Test.Check>>, rest: List<&2, W.Wasm.Instr>) -> List<&2, W.Wasm.Instr>:
  match ok len plan:
    case True{} Some{+n} Some{tests}: sized(U32.is_lt(n, 154), n, tests, rest)
    case _ _ _: rest

def prefix(+p: List<&2, Word(8n)>, rest: List<&2, W.Wasm.Instr>) -> List<&2, W.Wasm.Instr>:
  select(eligible(p), W.Wasm.length32(p), Words.plan(p), rest)

def functions(ok: Bool, fs: List<&2, W.Wasm.Func>) -> List<&2, W.Wasm.Func>:
  match ok fs:
    case True{} Con{a, Con{W.Wasm.Func{ty, locals, body}, tail}}:
      a <> W.Wasm.Func{ty, locals, prefix(ABI.empty(), body)} <> tail
    case _ other: other

def install(m: W.Wasm.Module) -> W.Wasm.Module:
  match m:
    case W.Wasm.Module{ts, +fs, mem, exports, data}:
      W.Wasm.Module{ts, functions(F.funcs(fs), fs), mem, exports, data}
