import Base
import ../../../Wasm/impl.bend as W
import ../../../Shared/shared.bend as Sd
import ../../Cir/simulation_memory_bytes.bend as Y
import ../Nil/emit.bend as E
import ./check.bend as C
import ./output.bend as O
import ./install.bend as L
import ./words.bend as T

# Inside the empty block, br_if 0 resumes the original function with no
# operands. The final br 1 returns one i32 to the function's result label.
def inside(xs: List<&2, W.Wasm.Instr>, h: Nat, locals: U32,
  types: List<&2, W.Wasm.Type>, funcs: List<&2, W.Wasm.Func>) -> Data:
  {W.Wasm.valid.go(xs, h, [0n, 1n], locals, types, funcs, True{}) ==
    Some{W.Wasm.Height.any{}} : Maybe<&2, W.Wasm.Height>}

def get(+i: U32, +xs: List<&2, W.Wasm.Instr>, +h: Nat, +locals: U32,
  +types: List<&2, W.Wasm.Type>, +funcs: List<&2, W.Wasm.Func>,
  ok: {U32.is_lt(i, locals) == True{} : Bool},
  tail: inside(xs, 1n+h, locals, types, funcs)) ->
  inside(W.Wasm.Instr.local_get{i} <> xs, h, locals, types, funcs):
  %Equal.sym(Bool, U32.is_lt(i, locals), True{}, ok) :
    {W.Wasm.valid.if(_, u => W.Wasm.valid.go(xs, 1n+h, [0n, 1n], locals, types, funcs, True{})) ==
      Some{W.Wasm.Height.any{}} : Maybe<&2, W.Wasm.Height>}
  tail

def finish(+locals: U32, +types: List<&2, W.Wasm.Type>, +funcs: List<&2, W.Wasm.Func>,
  zero: {U32.is_lt(0, locals) == True{} : Bool}) ->
  inside(O.finish(), 0n, locals, types, funcs):
  get(0, [W.Wasm.Instr.store{0}, W.Wasm.Instr.const{0}, W.Wasm.Instr.const{154},
    W.Wasm.Instr.store{4}, W.Wasm.Instr.const{0}, W.Wasm.Instr.br{1}],
    1n, locals, types, funcs, zero, {==})

def output(bs: List<&2, Word(8n)>, +j: Nat) -> List<&2, W.Wasm.Instr>:
  List.append(&2, W.Wasm.Instr, O.write(bs, j), O.finish())

def byte(+a: Word(8n), +xs: List<&2, Word(8n)>, +j: Nat, +locals: U32,
  +types: List<&2, W.Wasm.Type>, +funcs: List<&2, W.Wasm.Func>,
  zero: {U32.is_lt(0, locals) == True{} : Bool},
  tail: inside(output(xs, 1n+j), 0n, locals, types, funcs)) ->
  inside(W.Wasm.Instr.local_get{0} <> W.Wasm.Instr.const{Sd.Byte.to_u32(a)} <>
    W.Wasm.Instr.store8{U32.from_nat(j)} <> output(xs, 1n+j), 0n, locals, types, funcs):
  get(0, W.Wasm.Instr.const{Sd.Byte.to_u32(a)} <> W.Wasm.Instr.store8{U32.from_nat(j)} <>
    output(xs, 1n+j), 0n, locals, types, funcs, zero, tail)

def write(bs: List<&2, Word(8n)>, +j: Nat, +locals: U32, +types: List<&2, W.Wasm.Type>,
  +funcs: List<&2, W.Wasm.Func>, +zero: {U32.is_lt(0, locals) == True{} : Bool}) ->
  inside(output(bs, j), 0n, locals, types, funcs):
  match bs:
    case Nil{}: finish(locals, types, funcs, zero)
    case Con{+a, Nil{}}:
      byte(a, [], j, locals, types, funcs, zero, finish(locals, types, funcs, zero))
    case Con{+a, Con{+b, Nil{}}}:
      byte(a, [b], j, locals, types, funcs, zero, write([b], 1n+j, locals, types, funcs, zero))
    case Con{+a, Con{+b, Con{+c, Nil{}}}}:
      byte(a, [b, c], j, locals, types, funcs, zero, write([b, c], 1n+j, locals, types, funcs, zero))
    case Con{+a, Con{+b, Con{+c, Con{+d, +r}}}}:
      get(0, W.Wasm.Instr.const{Y.V4(a, b, c, d)} <> W.Wasm.Instr.store{U32.from_nat(j)} <>
        output(r, 4n+j), 0n, locals, types, funcs, zero, write(r, 4n+j, locals, types, funcs, zero))

def mask(all: Bool, +m: U32, +v: U32, +xs: List<&2, W.Wasm.Instr>, +locals: U32,
  +types: List<&2, W.Wasm.Type>, +funcs: List<&2, W.Wasm.Func>,
  tail: inside(xs, 0n, locals, types, funcs)) ->
  inside(C.masked(all, m, C.compare(v, xs)), 1n, locals, types, funcs):
  match all:
    case True{}: tail
    case False{}: tail

def body(tests: List<&2, C.Check>, +locals: U32, +types: List<&2, W.Wasm.Type>,
  +funcs: List<&2, W.Wasm.Func>, +zero: {U32.is_lt(0, locals) == True{} : Bool}) ->
  inside(C.body(tests, O.code()), 0n, locals, types, funcs):
  match tests:
    case Nil{}: write(E.bytes(), 0n, locals, types, funcs, zero)
    case Con{C.Check{+at, +m, +v}, +r}:
      +xs = C.body(r, O.code())
      +all = U32.is_eq(m, 4294967295)
      get(0, W.Wasm.Instr.load{at} <> C.masked(all, m, C.compare(v, xs)), 0n, locals, types, funcs, zero,
        mask(all, m, v, xs, locals, types, funcs, body(r, locals, types, funcs, zero)))

def block(+inner: List<&2, W.Wasm.Instr>, +rest: List<&2, W.Wasm.Instr>,
  +locals: U32, +types: List<&2, W.Wasm.Type>, +funcs: List<&2, W.Wasm.Func>,
  checked: inside(inner, 0n, locals, types, funcs)) ->
  {W.Wasm.valid.go(W.Wasm.Instr.block{W.Wasm.Blocktype.empty{}, inner} <> rest, 0n, [1n], locals, types, funcs, True{}) ==
    W.Wasm.valid.go(rest, 0n, [1n], locals, types, funcs, True{}) : Maybe<&2, W.Wasm.Height>}:
  %Equal.sym(Maybe<&2, W.Wasm.Height>, W.Wasm.valid.go(inner, 0n, [0n, 1n], locals, types, funcs, True{}),
    Some{W.Wasm.Height.any{}}, checked) :
    {W.Wasm.valid.if(W.Wasm.valid.is_results(_, 0n), u => W.Wasm.valid.go(rest, 0n, [1n], locals, types, funcs, True{})) ==
      W.Wasm.valid.go(rest, 0n, [1n], locals, types, funcs, True{}) : Maybe<&2, W.Wasm.Height>}
  {==}

def code(+len: U32, +tests: List<&2, C.Check>, +rest: List<&2, W.Wasm.Instr>,
  +locals: U32, +types: List<&2, W.Wasm.Type>, +funcs: List<&2, W.Wasm.Func>,
  +zero: {U32.is_lt(0, locals) == True{} : Bool},
  one: {U32.is_lt(1, locals) == True{} : Bool}) ->
  {W.Wasm.valid.go(C.code(len, tests, O.code(), rest), 0n, [1n], locals, types, funcs, True{}) ==
    W.Wasm.valid.go(rest, 0n, [1n], locals, types, funcs, True{}) : Maybe<&2, W.Wasm.Height>}:
  +xs = C.compare(len, C.body(tests, O.code()))
  block(W.Wasm.Instr.local_get{1} <> xs, rest, locals, types, funcs,
    get(1, xs, 0n, locals, types, funcs, one, body(tests, locals, types, funcs, zero)))

def sized(ok: Bool, +len: U32, +tests: List<&2, C.Check>, +rest: List<&2, W.Wasm.Instr>,
  +locals: U32, +types: List<&2, W.Wasm.Type>, +funcs: List<&2, W.Wasm.Func>,
  +zero: {U32.is_lt(0, locals) == True{} : Bool},
  one: {U32.is_lt(1, locals) == True{} : Bool}) ->
  {W.Wasm.valid.go(L.sized(ok, len, tests, rest), 0n, [1n], locals, types, funcs, True{}) ==
    W.Wasm.valid.go(rest, 0n, [1n], locals, types, funcs, True{}) : Maybe<&2, W.Wasm.Height>}:
  match ok:
    case True{}: {==}
    case False{}: code(len, tests, rest, locals, types, funcs, zero, one)

def select(ok: Bool, len: Maybe<&2, U32>, tests: Maybe<List<&2, C.Check>>, +rest: List<&2, W.Wasm.Instr>,
  +locals: U32, +types: List<&2, W.Wasm.Type>, +funcs: List<&2, W.Wasm.Func>,
  +zero: {U32.is_lt(0, locals) == True{} : Bool},
  one: {U32.is_lt(1, locals) == True{} : Bool}) ->
  {W.Wasm.valid.go(L.select(ok, len, tests, rest), 0n, [1n], locals, types, funcs, True{}) ==
    W.Wasm.valid.go(rest, 0n, [1n], locals, types, funcs, True{}) : Maybe<&2, W.Wasm.Height>}:
  match ok len tests:
    case True{} Some{+n} Some{+ts}: sized(U32.is_lt(n, 154), n, ts, rest, locals, types, funcs, zero, one)
    case False{} _ _: {==}
    case True{} None{} _: {==}
    case True{} Some{_} None{}: {==}

def prefix(+template: List<&2, Word(8n)>, +rest: List<&2, W.Wasm.Instr>,
  +locals: U32, +types: List<&2, W.Wasm.Type>, +funcs: List<&2, W.Wasm.Func>,
  +zero: {U32.is_lt(0, locals) == True{} : Bool},
  one: {U32.is_lt(1, locals) == True{} : Bool}) ->
  {W.Wasm.valid.go(L.prefix(template, rest), 0n, [1n], locals, types, funcs, True{}) ==
    W.Wasm.valid.go(rest, 0n, [1n], locals, types, funcs, True{}) : Maybe<&2, W.Wasm.Height>}:
  select(L.eligible(template), W.Wasm.length32(template), T.plan(template), rest, locals, types, funcs, zero, one)
