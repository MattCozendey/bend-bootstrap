# What an instruction does to the memories
# ========================================
#
# An instruction that is no store, no bulk write and no grow leaves the memories of the store as they were.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../shared/shared/syntax.bend as Sx
import ../shared/shared/memory.bend as Mm
import ../shared/shared/num/simd.bend as Sm
import ../shared/exec.bend as Ex

def MS() -> Data:
  List<&2, Mm.Wasm.Mem>

def Plain.store(p: Ex.Wasm.Plain) -> Ex.Wasm.Store:
  match p:
    case Ex.Wasm.Plain.ok{_, s}:
      s
    case Ex.Wasm.Plain.trap{s}:
      s

def Plain.mems(p: Ex.Wasm.Plain) -> MS():
  Ex.Wasm.Store.mems(Plain.store(p))

def Step.store(t: Ex.Wasm.Step) -> Ex.Wasm.Store:
  match t:
    case Ex.Wasm.Step.next{_, s}:
      s
    case Ex.Wasm.Step.call{_, _, s}:
      s
    case Ex.Wasm.Step.tail{_, s}:
      s
    case Ex.Wasm.Step.done{_, s}:
      s
    case Ex.Wasm.Step.trap{s}:
      s
    case Ex.Wasm.Step.throw{_, s}:
      s

def Step.mems(t: Ex.Wasm.Step) -> MS():
  Ex.Wasm.Store.mems(Step.store(t))

# The store with another part
# ---------------------------

def granted(r: Bool & Ex.Wasm.Store) -> Ex.Wasm.Store:
  (_, s) = r
  s

def Store.with_bits(+s: Ex.Wasm.Store, -x: List<&2, Bool>) -> {Ex.Wasm.Store.mems(Ex.Wasm.Store.with_bits(s, x)) == Ex.Wasm.Store.mems(s) : MS()}:
  match s:
    case Ex.Wasm.Store{_, _, _, _, _, _, _, _}:
      {==}

def Store.with_tables(+s: Ex.Wasm.Store, -x: List<&2, Ex.Wasm.Tab>) -> {Ex.Wasm.Store.mems(Ex.Wasm.Store.with_tables(s, x)) == Ex.Wasm.Store.mems(s) : MS()}:
  match s:
    case Ex.Wasm.Store{_, _, _, _, _, _, _, _}:
      {==}

def Store.with_globals(+s: Ex.Wasm.Store, -x: List<&2, Sx.Wasm.Value>) -> {Ex.Wasm.Store.mems(Ex.Wasm.Store.with_globals(s, x)) == Ex.Wasm.Store.mems(s) : MS()}:
  match s:
    case Ex.Wasm.Store{_, _, _, _, _, _, _, _}:
      {==}

def Store.with_elems(+s: Ex.Wasm.Store, -x: List<&2, List<&2, Sx.Wasm.Value>>) -> {Ex.Wasm.Store.mems(Ex.Wasm.Store.with_elems(s, x)) == Ex.Wasm.Store.mems(s) : MS()}:
  match s:
    case Ex.Wasm.Store{_, _, _, _, _, _, _, _}:
      {==}

def Store.with_datas(+s: Ex.Wasm.Store, -x: List<&2, List<&2, Word(8n)>>) -> {Ex.Wasm.Store.mems(Ex.Wasm.Store.with_datas(s, x)) == Ex.Wasm.Store.mems(s) : MS()}:
  match s:
    case Ex.Wasm.Store{_, _, _, _, _, _, _, _}:
      {==}

def Store.with_exns(+s: Ex.Wasm.Store, -x: List<&2, Ex.Wasm.Exn>) -> {Ex.Wasm.Store.mems(Ex.Wasm.Store.with_exns(s, x)) == Ex.Wasm.Store.mems(s) : MS()}:
  match s:
    case Ex.Wasm.Store{_, _, _, _, _, _, _, _}:
      {==}

def Store.with_grows(+s: Ex.Wasm.Store, -x: List<&2, Bool>) -> {Ex.Wasm.Store.mems(Ex.Wasm.Store.with_grows(s, x)) == Ex.Wasm.Store.mems(s) : MS()}:
  match s:
    case Ex.Wasm.Store{_, _, _, _, _, _, _, _}:
      {==}

def Store.with_table(+s: Ex.Wasm.Store, +x: U32, +t: Ex.Wasm.Tab) -> {Ex.Wasm.Store.mems(Ex.Wasm.Store.with_table(s, x, t)) == Ex.Wasm.Store.mems(s) : MS()}:
  Store.with_tables(s, Ex.Wasm.put(Ex.Wasm.Tab, Ex.Wasm.Store.tables(s), x, t))

def Store.grow(+ok: Bool, +s: Ex.Wasm.Store) -> {Ex.Wasm.Store.mems(granted(Ex.Wasm.Store.grow(ok, s))) == Ex.Wasm.Store.mems(s) : MS()}:
  match ok:
    case True{}:
      Store.with_grows(s, List.drop(&2, Bool, Ex.Wasm.Store.grows(s), 1n))
    case False{}:
      {==}

# Numbers, references, variables and tables
# -----------------------------------------

def plain.if(+ok: Bool, +s: Ex.Wasm.Store, -more: Ex.Wasm.Store -> Ex.Wasm.Plain, h: @+t: Ex.Wasm.Store -> {Plain.mems(more(t)) == Ex.Wasm.Store.mems(t) : MS()}) -> {Plain.mems(Ex.Wasm.plain.if(ok, s, more)) == Ex.Wasm.Store.mems(s) : MS()}:
  match ok:
    case True{}:
      h(s)
    case False{}:
      {==}

def plain.pick(ok: Bool, +s: Ex.Wasm.Store, -p: Ex.Wasm.Plain, h: {Plain.mems(p) == Ex.Wasm.Store.mems(s) : MS()}) -> {Plain.mems(Bool.pick(Ex.Wasm.Plain, ok, p, Ex.Wasm.Plain.trap{s})) == Ex.Wasm.Store.mems(s) : MS()}:
  match ok:
    case True{}:
      h
    case False{}:
      {==}

def as_non_null.if(ok: Bool, -a: List<&2, Sx.Wasm.Value>, -s: Ex.Wasm.Store) -> {Plain.mems(Bool.pick(Ex.Wasm.Plain, ok, Ex.Wasm.Plain.trap{s}, Ex.Wasm.Plain.ok{a, s})) == Ex.Wasm.Store.mems(s) : MS()}:
  match ok:
    case True{}:
      {==}
    case False{}:
      {==}

def exec.as_non_null(+stack: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store) -> {Plain.mems(Ex.Wasm.exec.as_non_null(stack, s)) == Ex.Wasm.Store.mems(s) : MS()}:
  match stack:
    case Con{+v, +rest}:
      as_non_null.if(Ex.Wasm.is_null(v), Con{v, rest}, s)
    case Nil{}:
      {==}

def table_grow.done(r: Bool & Ex.Wasm.Store, +x: U32, +is64: Bool, +size: Word(64n), +max: Maybe<&2, Word(64n)>, +refs: Ex.Wasm.Refs, +n: Word(64n), +v: Sx.Wasm.Value, +stack: List<&2, Sx.Wasm.Value>) ->
  {Plain.mems(Ex.Wasm.exec.table_grow.done(r, x, is64, size, max, refs, n, v, stack)) == Ex.Wasm.Store.mems(granted(r)) : MS()}:
  (ok, +s) = r
  match ok:
    case True{}:
      Store.with_table(s, x, Ex.Wasm.Tab{is64, Word.add(64n, size, n), max, Ex.Wasm.Refs.splice(refs, Ex.Wasm.Refs.all{v}, size)})
    case False{}:
      {==}

def table_grow.of(+t: Maybe<&2, Ex.Wasm.Tab>, +x: U32, +n: Word(64n), +v: Sx.Wasm.Value, +stack: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store) ->
  {Plain.mems(Ex.Wasm.exec.table_grow.of(t, x, n, v, stack, s)) == Ex.Wasm.Store.mems(s) : MS()}:
  match t:
    case Some{Ex.Wasm.Tab{+is64, +size, +max, +refs}}:
      +ok: Bool = Mm.Wasm.Mem.grow.max(Word.add(80n, Mm.Wasm.Mem.wide(size), Mm.Wasm.Mem.wide(n)), max) && Cmp.is_le(Word.cmp(80n, Word.add(80n, Mm.Wasm.Mem.wide(size), Mm.Wasm.Mem.wide(n)), Ex.Wasm.Tab.limit(is64)))
      Equal.trans(MS(), Plain.mems(Ex.Wasm.exec.table_grow.done(Ex.Wasm.Store.grow(ok, s), x, is64, size, max, refs, n, v, stack)), Ex.Wasm.Store.mems(granted(Ex.Wasm.Store.grow(ok, s))), Ex.Wasm.Store.mems(s),
        table_grow.done(Ex.Wasm.Store.grow(ok, s), x, is64, size, max, refs, n, v, stack), Store.grow(ok, s))
    case None{}:
      {==}

def exec.table_grow(+x: U32, +stack: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store) -> {Plain.mems(Ex.Wasm.exec.table_grow(x, stack, s)) == Ex.Wasm.Store.mems(s) : MS()}:
  match stack:
    case Con{+n, Con{+v, +rest}}:
      table_grow.of(Ex.Wasm.at(Ex.Wasm.Tab, Ex.Wasm.Store.tables(s), x), x, Ex.Wasm.addr(n), v, rest, s)
    case Nil{}:
      {==}
    case Con{_, Nil{}}:
      {==}

def pushed(+g: Ex.Wasm.Got, +stack: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store) -> {Plain.mems(Ex.Wasm.pushed(g, stack, s)) == Ex.Wasm.Store.mems(s) : MS()}:
  match g:
    case Ex.Wasm.Got{None{}, +bits}:
      Store.with_bits(s, bits)
    case Ex.Wasm.Got{Some{+v}, +bits}:
      Store.with_bits(s, bits)

def push(+r: Maybe<&2, Sx.Wasm.Value>, +stack: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store) -> {Plain.mems(Ex.Wasm.push(r, stack, s)) == Ex.Wasm.Store.mems(s) : MS()}:
  match r:
    case None{}:
      {==}
    case Some{+v}:
      {==}

def vpushed(r: Word(128n) & List<&2, Bool>, +stack: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store) -> {Plain.mems(Ex.Wasm.vpushed(r, stack, s)) == Ex.Wasm.Store.mems(s) : MS()}:
  (+w, +bits) = r
  Store.with_bits(s, bits)

def exec.unop(+op: Sx.Wasm.Unop, +stack: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store) -> {Plain.mems(Ex.Wasm.exec.unop(op, stack, s)) == Ex.Wasm.Store.mems(s) : MS()}:
  match stack:
    case Con{+a, +rest}:
      pushed(Ex.Wasm.unop(op, a, Ex.Wasm.Store.bits(s)), rest, s)
    case Nil{}:
      {==}

def exec.binop(+op: Sx.Wasm.Binop, +stack: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store) -> {Plain.mems(Ex.Wasm.exec.binop(op, stack, s)) == Ex.Wasm.Store.mems(s) : MS()}:
  match stack:
    case Con{+b, Con{+a, +rest}}:
      pushed(Ex.Wasm.binop(op, a, b, Ex.Wasm.Store.bits(s)), rest, s)
    case Con{_, Nil{}}:
      {==}
    case Nil{}:
      {==}

def exec.eqz(+stack: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store) -> {Plain.mems(Ex.Wasm.exec.eqz(stack, s)) == Ex.Wasm.Store.mems(s) : MS()}:
  match stack:
    case Con{+a, +rest}:
      push(Ex.Wasm.eqz(a), rest, s)
    case Nil{}:
      {==}

def exec.relop(+op: Sx.Wasm.Relop, +stack: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store) -> {Plain.mems(Ex.Wasm.exec.relop(op, stack, s)) == Ex.Wasm.Store.mems(s) : MS()}:
  match stack:
    case Con{+b, Con{+a, +rest}}:
      push(Ex.Wasm.relop(op, a, b), rest, s)
    case Con{_, Nil{}}:
      {==}
    case Nil{}:
      {==}

def exec.cvtop(+t: Sx.Wasm.Numtype, +op: Sx.Wasm.Cvtop, +stack: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store) -> {Plain.mems(Ex.Wasm.exec.cvtop(t, op, stack, s)) == Ex.Wasm.Store.mems(s) : MS()}:
  match stack:
    case Con{+a, +rest}:
      pushed(Ex.Wasm.cvtop(t, op, a, Ex.Wasm.Store.bits(s)), rest, s)
    case Nil{}:
      {==}

def exec.vec.of(+k: Nat, +r: Ex.Wasm.Relaxed, +op: Sx.Wasm.Vecop, +stack: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store) -> {Plain.mems(Ex.Wasm.exec.vec.of(k, r, op, stack, s)) == Ex.Wasm.Store.mems(s) : MS()}:
  match k stack:
    case 1n Con{Sx.Wasm.Value.v128{+a}, +rest}:
      vpushed(Ex.Wasm.v1(r, op, a, Ex.Wasm.Store.bits(s)), rest, s)
    case 2n Con{Sx.Wasm.Value.v128{+b}, Con{Sx.Wasm.Value.v128{+a}, +rest}}:
      vpushed(Ex.Wasm.v2(r, op, a, b, Ex.Wasm.Store.bits(s)), rest, s)
    case 3n Con{Sx.Wasm.Value.v128{+c}, Con{Sx.Wasm.Value.v128{+b}, Con{Sx.Wasm.Value.v128{+a}, +rest}}}:
      vpushed(Ex.Wasm.v3(r, op, a, b, c, Ex.Wasm.Store.bits(s)), rest, s)
    case 4n Con{Sx.Wasm.Value.v128{+a}, +rest}:
      push(Ex.Wasm.v.test(op, a), rest, s)
    case 5n Con{Sx.Wasm.Value.i32{U32{+n}}, Con{Sx.Wasm.Value.v128{+a}, +rest}}:
      {==}
    case 6n Con{+x, +rest}:
      push(Ex.Wasm.v.splat(op, x), rest, s)
    case 7n Con{+x, Con{Sx.Wasm.Value.v128{+a}, +rest}}:
      push(Ex.Wasm.v.replace(op, a, x), rest, s)
    case 1n Con{Sx.Wasm.Value.i32{_}, _}:
      {==}
    case 1n Con{Sx.Wasm.Value.i64{_}, _}:
      {==}
    case 1n Con{Sx.Wasm.Value.f32{_}, _}:
      {==}
    case 1n Con{Sx.Wasm.Value.f64{_}, _}:
      {==}
    case 1n Con{Sx.Wasm.Value.null{_}, _}:
      {==}
    case 1n Con{Sx.Wasm.Value.func{_}, _}:
      {==}
    case 1n Con{Sx.Wasm.Value.exn{_}, _}:
      {==}
    case 1n Con{Sx.Wasm.Value.extern{_}, _}:
      {==}
    case 1n Nil{}:
      {==}
    case 2n Con{Sx.Wasm.Value.i32{_}, _}:
      {==}
    case 2n Con{Sx.Wasm.Value.i64{_}, _}:
      {==}
    case 2n Con{Sx.Wasm.Value.f32{_}, _}:
      {==}
    case 2n Con{Sx.Wasm.Value.f64{_}, _}:
      {==}
    case 2n Con{Sx.Wasm.Value.v128{_}, Con{Sx.Wasm.Value.i32{_}, _}}:
      {==}
    case 2n Con{Sx.Wasm.Value.v128{_}, Con{Sx.Wasm.Value.i64{_}, _}}:
      {==}
    case 2n Con{Sx.Wasm.Value.v128{_}, Con{Sx.Wasm.Value.f32{_}, _}}:
      {==}
    case 2n Con{Sx.Wasm.Value.v128{_}, Con{Sx.Wasm.Value.f64{_}, _}}:
      {==}
    case 2n Con{Sx.Wasm.Value.v128{_}, Con{Sx.Wasm.Value.null{_}, _}}:
      {==}
    case 2n Con{Sx.Wasm.Value.v128{_}, Con{Sx.Wasm.Value.func{_}, _}}:
      {==}
    case 2n Con{Sx.Wasm.Value.v128{_}, Con{Sx.Wasm.Value.exn{_}, _}}:
      {==}
    case 2n Con{Sx.Wasm.Value.v128{_}, Con{Sx.Wasm.Value.extern{_}, _}}:
      {==}
    case 2n Con{Sx.Wasm.Value.v128{_}, Nil{}}:
      {==}
    case 2n Con{Sx.Wasm.Value.null{_}, _}:
      {==}
    case 2n Con{Sx.Wasm.Value.func{_}, _}:
      {==}
    case 2n Con{Sx.Wasm.Value.exn{_}, _}:
      {==}
    case 2n Con{Sx.Wasm.Value.extern{_}, _}:
      {==}
    case 2n Nil{}:
      {==}
    case 3n Con{Sx.Wasm.Value.i32{_}, _}:
      {==}
    case 3n Con{Sx.Wasm.Value.i64{_}, _}:
      {==}
    case 3n Con{Sx.Wasm.Value.f32{_}, _}:
      {==}
    case 3n Con{Sx.Wasm.Value.f64{_}, _}:
      {==}
    case 3n Con{Sx.Wasm.Value.v128{_}, Con{Sx.Wasm.Value.i32{_}, _}}:
      {==}
    case 3n Con{Sx.Wasm.Value.v128{_}, Con{Sx.Wasm.Value.i64{_}, _}}:
      {==}
    case 3n Con{Sx.Wasm.Value.v128{_}, Con{Sx.Wasm.Value.f32{_}, _}}:
      {==}
    case 3n Con{Sx.Wasm.Value.v128{_}, Con{Sx.Wasm.Value.f64{_}, _}}:
      {==}
    case 3n Con{Sx.Wasm.Value.v128{_}, Con{Sx.Wasm.Value.v128{_}, Con{Sx.Wasm.Value.i32{_}, _}}}:
      {==}
    case 3n Con{Sx.Wasm.Value.v128{_}, Con{Sx.Wasm.Value.v128{_}, Con{Sx.Wasm.Value.i64{_}, _}}}:
      {==}
    case 3n Con{Sx.Wasm.Value.v128{_}, Con{Sx.Wasm.Value.v128{_}, Con{Sx.Wasm.Value.f32{_}, _}}}:
      {==}
    case 3n Con{Sx.Wasm.Value.v128{_}, Con{Sx.Wasm.Value.v128{_}, Con{Sx.Wasm.Value.f64{_}, _}}}:
      {==}
    case 3n Con{Sx.Wasm.Value.v128{_}, Con{Sx.Wasm.Value.v128{_}, Con{Sx.Wasm.Value.null{_}, _}}}:
      {==}
    case 3n Con{Sx.Wasm.Value.v128{_}, Con{Sx.Wasm.Value.v128{_}, Con{Sx.Wasm.Value.func{_}, _}}}:
      {==}
    case 3n Con{Sx.Wasm.Value.v128{_}, Con{Sx.Wasm.Value.v128{_}, Con{Sx.Wasm.Value.exn{_}, _}}}:
      {==}
    case 3n Con{Sx.Wasm.Value.v128{_}, Con{Sx.Wasm.Value.v128{_}, Con{Sx.Wasm.Value.extern{_}, _}}}:
      {==}
    case 3n Con{Sx.Wasm.Value.v128{_}, Con{Sx.Wasm.Value.v128{_}, Nil{}}}:
      {==}
    case 3n Con{Sx.Wasm.Value.v128{_}, Con{Sx.Wasm.Value.null{_}, _}}:
      {==}
    case 3n Con{Sx.Wasm.Value.v128{_}, Con{Sx.Wasm.Value.func{_}, _}}:
      {==}
    case 3n Con{Sx.Wasm.Value.v128{_}, Con{Sx.Wasm.Value.exn{_}, _}}:
      {==}
    case 3n Con{Sx.Wasm.Value.v128{_}, Con{Sx.Wasm.Value.extern{_}, _}}:
      {==}
    case 3n Con{Sx.Wasm.Value.v128{_}, Nil{}}:
      {==}
    case 3n Con{Sx.Wasm.Value.null{_}, _}:
      {==}
    case 3n Con{Sx.Wasm.Value.func{_}, _}:
      {==}
    case 3n Con{Sx.Wasm.Value.exn{_}, _}:
      {==}
    case 3n Con{Sx.Wasm.Value.extern{_}, _}:
      {==}
    case 3n Nil{}:
      {==}
    case 4n Con{Sx.Wasm.Value.i32{_}, _}:
      {==}
    case 4n Con{Sx.Wasm.Value.i64{_}, _}:
      {==}
    case 4n Con{Sx.Wasm.Value.f32{_}, _}:
      {==}
    case 4n Con{Sx.Wasm.Value.f64{_}, _}:
      {==}
    case 4n Con{Sx.Wasm.Value.null{_}, _}:
      {==}
    case 4n Con{Sx.Wasm.Value.func{_}, _}:
      {==}
    case 4n Con{Sx.Wasm.Value.exn{_}, _}:
      {==}
    case 4n Con{Sx.Wasm.Value.extern{_}, _}:
      {==}
    case 4n Nil{}:
      {==}
    case 5n Con{Sx.Wasm.Value.i32{U32{_}}, Con{Sx.Wasm.Value.i32{_}, _}}:
      {==}
    case 5n Con{Sx.Wasm.Value.i32{U32{_}}, Con{Sx.Wasm.Value.i64{_}, _}}:
      {==}
    case 5n Con{Sx.Wasm.Value.i32{U32{_}}, Con{Sx.Wasm.Value.f32{_}, _}}:
      {==}
    case 5n Con{Sx.Wasm.Value.i32{U32{_}}, Con{Sx.Wasm.Value.f64{_}, _}}:
      {==}
    case 5n Con{Sx.Wasm.Value.i32{U32{_}}, Con{Sx.Wasm.Value.null{_}, _}}:
      {==}
    case 5n Con{Sx.Wasm.Value.i32{U32{_}}, Con{Sx.Wasm.Value.func{_}, _}}:
      {==}
    case 5n Con{Sx.Wasm.Value.i32{U32{_}}, Con{Sx.Wasm.Value.exn{_}, _}}:
      {==}
    case 5n Con{Sx.Wasm.Value.i32{U32{_}}, Con{Sx.Wasm.Value.extern{_}, _}}:
      {==}
    case 5n Con{Sx.Wasm.Value.i32{U32{_}}, Nil{}}:
      {==}
    case 5n Con{Sx.Wasm.Value.i64{_}, _}:
      {==}
    case 5n Con{Sx.Wasm.Value.f32{_}, _}:
      {==}
    case 5n Con{Sx.Wasm.Value.f64{_}, _}:
      {==}
    case 5n Con{Sx.Wasm.Value.v128{_}, _}:
      {==}
    case 5n Con{Sx.Wasm.Value.null{_}, _}:
      {==}
    case 5n Con{Sx.Wasm.Value.func{_}, _}:
      {==}
    case 5n Con{Sx.Wasm.Value.exn{_}, _}:
      {==}
    case 5n Con{Sx.Wasm.Value.extern{_}, _}:
      {==}
    case 5n Nil{}:
      {==}
    case 6n Nil{}:
      {==}
    case 7n Con{_, Con{Sx.Wasm.Value.i32{_}, _}}:
      {==}
    case 7n Con{_, Con{Sx.Wasm.Value.i64{_}, _}}:
      {==}
    case 7n Con{_, Con{Sx.Wasm.Value.f32{_}, _}}:
      {==}
    case 7n Con{_, Con{Sx.Wasm.Value.f64{_}, _}}:
      {==}
    case 7n Con{_, Con{Sx.Wasm.Value.null{_}, _}}:
      {==}
    case 7n Con{_, Con{Sx.Wasm.Value.func{_}, _}}:
      {==}
    case 7n Con{_, Con{Sx.Wasm.Value.exn{_}, _}}:
      {==}
    case 7n Con{_, Con{Sx.Wasm.Value.extern{_}, _}}:
      {==}
    case 7n Con{_, Nil{}}:
      {==}
    case 7n Nil{}:
      {==}
    case 0n _:
      {==}
    case 8n+_ _:
      {==}

def exec.vec(+r: Ex.Wasm.Relaxed, +op: Sx.Wasm.Vecop, +stack: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store) -> {Plain.mems(Ex.Wasm.exec.vec(r, op, stack, s)) == Ex.Wasm.Store.mems(s) : MS()}:
  exec.vec.of(Ex.Wasm.v.kind(op), r, op, stack, s)

def exec.is_null(+stack: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store) -> {Plain.mems(Ex.Wasm.exec.is_null(stack, s)) == Ex.Wasm.Store.mems(s) : MS()}:
  match stack:
    case Con{+v, +rest}:
      {==}
    case Nil{}:
      {==}

def exec.drop(+stack: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store) -> {Plain.mems(Ex.Wasm.exec.drop(stack, s)) == Ex.Wasm.Store.mems(s) : MS()}:
  match stack:
    case Con{_, +rest}:
      {==}
    case Nil{}:
      {==}

def exec.select(+stack: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store) -> {Plain.mems(Ex.Wasm.exec.select(stack, s)) == Ex.Wasm.Store.mems(s) : MS()}:
  match stack:
    case Con{Sx.Wasm.Value.i32{+c}, Con{+b, Con{+a, +rest}}}:
      {==}
    case Con{Sx.Wasm.Value.i32{_}, Con{_, Nil{}}}:
      {==}
    case Con{Sx.Wasm.Value.i32{_}, Nil{}}:
      {==}
    case Con{Sx.Wasm.Value.i64{_}, _}:
      {==}
    case Con{Sx.Wasm.Value.f32{_}, _}:
      {==}
    case Con{Sx.Wasm.Value.f64{_}, _}:
      {==}
    case Con{Sx.Wasm.Value.v128{_}, _}:
      {==}
    case Con{Sx.Wasm.Value.null{_}, _}:
      {==}
    case Con{Sx.Wasm.Value.func{_}, _}:
      {==}
    case Con{Sx.Wasm.Value.exn{_}, _}:
      {==}
    case Con{Sx.Wasm.Value.extern{_}, _}:
      {==}
    case Nil{}:
      {==}

def exec.global_get(+i: U32, +stack: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store) -> {Plain.mems(Ex.Wasm.exec.global_get(i, stack, s)) == Ex.Wasm.Store.mems(s) : MS()}:
  push(Ex.Wasm.at(Sx.Wasm.Value, Ex.Wasm.Store.globals(s), i), stack, s)

def exec.global_set(+i: U32, +stack: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store) -> {Plain.mems(Ex.Wasm.exec.global_set(i, stack, s)) == Ex.Wasm.Store.mems(s) : MS()}:
  match stack:
    case Con{+v, +rest}:
      Store.with_globals(s, Ex.Wasm.put(Sx.Wasm.Value, Ex.Wasm.Store.globals(s), i, v))
    case Nil{}:
      {==}

def exec.table_get.of(+t: Maybe<&2, Ex.Wasm.Tab>, +i: Word(64n), +stack: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store) -> {Plain.mems(Ex.Wasm.exec.table_get.of(t, i, stack, s)) == Ex.Wasm.Store.mems(s) : MS()}:
  match t:
    case Some{Ex.Wasm.Tab{_, +size, _, +refs}}:
      plain.pick(Ex.Wasm.fits64(size, i, Ex.Wasm.one()), s, Ex.Wasm.Plain.ok{Con{Ex.Wasm.Refs.get(refs, i), stack}, s}, {==})
    case None{}:
      {==}

def exec.table_get(+x: U32, +stack: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store) -> {Plain.mems(Ex.Wasm.exec.table_get(x, stack, s)) == Ex.Wasm.Store.mems(s) : MS()}:
  match stack:
    case Con{+i, +rest}:
      exec.table_get.of(Ex.Wasm.at(Ex.Wasm.Tab, Ex.Wasm.Store.tables(s), x), Ex.Wasm.addr(i), rest, s)
    case Nil{}:
      {==}

def exec.table_set.of(+t: Maybe<&2, Ex.Wasm.Tab>, +x: U32, +i: Word(64n), +v: Sx.Wasm.Value, +stack: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store) -> {Plain.mems(Ex.Wasm.exec.table_set.of(t, x, i, v, stack, s)) == Ex.Wasm.Store.mems(s) : MS()}:
  match t:
    case Some{Ex.Wasm.Tab{+is64, +size, +max, +refs}}:
      plain.pick(Ex.Wasm.fits64(size, i, Ex.Wasm.one()), s, Ex.Wasm.Plain.ok{stack, Ex.Wasm.Store.with_table(s, x, Ex.Wasm.Tab{is64, size, max, Ex.Wasm.Refs.set(refs, i, v)})}, Store.with_table(s, x, Ex.Wasm.Tab{is64, size, max, Ex.Wasm.Refs.set(refs, i, v)}))
    case None{}:
      {==}

def exec.table_set(+x: U32, +stack: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store) -> {Plain.mems(Ex.Wasm.exec.table_set(x, stack, s)) == Ex.Wasm.Store.mems(s) : MS()}:
  match stack:
    case Con{+v, Con{+i, +rest}}:
      exec.table_set.of(Ex.Wasm.at(Ex.Wasm.Tab, Ex.Wasm.Store.tables(s), x), x, Ex.Wasm.addr(i), v, rest, s)
    case Con{_, Nil{}}:
      {==}
    case Nil{}:
      {==}

def exec.table_size.of(+t: Maybe<&2, Ex.Wasm.Tab>, +stack: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store) -> {Plain.mems(Ex.Wasm.exec.table_size.of(t, stack, s)) == Ex.Wasm.Store.mems(s) : MS()}:
  match t:
    case Some{Ex.Wasm.Tab{+is64, +size, _, _}}:
      {==}
    case None{}:
      {==}

def exec.table_size(+x: U32, +stack: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store) -> {Plain.mems(Ex.Wasm.exec.table_size(x, stack, s)) == Ex.Wasm.Store.mems(s) : MS()}:
  exec.table_size.of(Ex.Wasm.at(Ex.Wasm.Tab, Ex.Wasm.Store.tables(s), x), stack, s)

def exec.table_fill.of(+t: Maybe<&2, Ex.Wasm.Tab>, +x: U32, +i: Word(64n), +v: Sx.Wasm.Value, +n: Word(64n), +stack: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store) -> {Plain.mems(Ex.Wasm.exec.table_fill.of(t, x, i, v, n, stack, s)) == Ex.Wasm.Store.mems(s) : MS()}:
  match t:
    case Some{Ex.Wasm.Tab{+is64, +size, +max, +refs}}:
      plain.pick(Ex.Wasm.fits64(size, i, n), s, Ex.Wasm.Plain.ok{stack, Ex.Wasm.Store.with_table(s, x, Ex.Wasm.Tab{is64, size, max, Ex.Wasm.Refs.fill(refs, i, v, n)})}, Store.with_table(s, x, Ex.Wasm.Tab{is64, size, max, Ex.Wasm.Refs.fill(refs, i, v, n)}))
    case None{}:
      {==}

def exec.table_fill(+x: U32, +stack: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store) -> {Plain.mems(Ex.Wasm.exec.table_fill(x, stack, s)) == Ex.Wasm.Store.mems(s) : MS()}:
  match stack:
    case Con{+n, Con{+v, Con{+i, +rest}}}:
      exec.table_fill.of(Ex.Wasm.at(Ex.Wasm.Tab, Ex.Wasm.Store.tables(s), x), x, Ex.Wasm.addr(i), v, Ex.Wasm.addr(n), rest, s)
    case Con{_, Con{_, Nil{}}}:
      {==}
    case Con{_, Nil{}}:
      {==}
    case Nil{}:
      {==}

def exec.table_copy.of(+t: Maybe<&2, Ex.Wasm.Tab>, +u: Maybe<&2, Ex.Wasm.Tab>, +x: U32, +d: Word(64n), +i: Word(64n), +n: Word(64n), +stack: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store) -> {Plain.mems(Ex.Wasm.exec.table_copy.of(t, u, x, d, i, n, stack, s)) == Ex.Wasm.Store.mems(s) : MS()}:
  match t u:
    case Some{Ex.Wasm.Tab{+is64, +size, +max, +refs}} Some{Ex.Wasm.Tab{_, +usize, _, +urefs}}:
      plain.if(Ex.Wasm.fits64(size, d, n) && Ex.Wasm.fits64(usize, i, n), s, s2 => Ex.Wasm.Plain.ok{stack, Ex.Wasm.Store.with_table(s2, x, Ex.Wasm.Tab{is64, size, max, Ex.Wasm.Refs.copy(refs, d, urefs, i, n)})}, s2 => Store.with_table(s2, x, Ex.Wasm.Tab{is64, size, max, Ex.Wasm.Refs.copy(refs, d, urefs, i, n)}))
    case None{} _:
      {==}
    case Some{Ex.Wasm.Tab{_, _, _, _}} None{}:
      {==}

def exec.table_copy(+x: U32, +y: U32, +stack: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store) -> {Plain.mems(Ex.Wasm.exec.table_copy(x, y, stack, s)) == Ex.Wasm.Store.mems(s) : MS()}:
  match stack:
    case Con{+n, Con{+i, Con{+d, +rest}}}:
      exec.table_copy.of(Ex.Wasm.at(Ex.Wasm.Tab, Ex.Wasm.Store.tables(s), x), Ex.Wasm.at(Ex.Wasm.Tab, Ex.Wasm.Store.tables(s), y), x, Ex.Wasm.addr(d), Ex.Wasm.addr(i), Ex.Wasm.addr(n), rest, s)
    case Con{_, Con{_, Nil{}}}:
      {==}
    case Con{_, Nil{}}:
      {==}
    case Nil{}:
      {==}

def exec.table_init.of(+t: Maybe<&2, Ex.Wasm.Tab>, +xs: Maybe<&2, List<&2, Sx.Wasm.Value>>, +x: U32, +i: Word(64n), +n: Word(64n), +stack: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store) -> {Plain.mems(Ex.Wasm.exec.table_init.of(t, xs, x, i, n, stack, s)) == Ex.Wasm.Store.mems(s) : MS()}:
  match t xs:
    case Some{Ex.Wasm.Tab{+is64, +size, +max, +refs}} Some{+ys}:
      plain.pick(Ex.Wasm.fits64(size, i, n), s, Ex.Wasm.Plain.ok{stack, Ex.Wasm.Store.with_table(s, x, Ex.Wasm.Tab{is64, size, max, Ex.Wasm.Refs.write(ys, i, refs)})}, Store.with_table(s, x, Ex.Wasm.Tab{is64, size, max, Ex.Wasm.Refs.write(ys, i, refs)}))
    case None{} _:
      {==}
    case Some{Ex.Wasm.Tab{_, _, _, _}} None{}:
      {==}

def exec.table_init(+x: U32, +e: U32, +stack: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store) -> {Plain.mems(Ex.Wasm.exec.table_init(x, e, stack, s)) == Ex.Wasm.Store.mems(s) : MS()}:
  match stack:
    case Con{Sx.Wasm.Value.i32{+n}, Con{Sx.Wasm.Value.i32{+j}, Con{+i, +rest}}}:
      exec.table_init.of(Ex.Wasm.at(Ex.Wasm.Tab, Ex.Wasm.Store.tables(s), x), Ex.Wasm.segment(Sx.Wasm.Value, Maybe.default(&2, List<&2, Sx.Wasm.Value>, Ex.Wasm.at(List<&2, Sx.Wasm.Value>, Ex.Wasm.Store.elems(s), e), Nil{}), j, n), x, Ex.Wasm.addr(i), Ex.Wasm.addr(Sx.Wasm.Value.i32{n}), rest, s)
    case Con{Sx.Wasm.Value.i32{_}, Con{Sx.Wasm.Value.i32{_}, Nil{}}}:
      {==}
    case Con{Sx.Wasm.Value.i32{_}, Con{Sx.Wasm.Value.i64{_}, _}}:
      {==}
    case Con{Sx.Wasm.Value.i32{_}, Con{Sx.Wasm.Value.f32{_}, _}}:
      {==}
    case Con{Sx.Wasm.Value.i32{_}, Con{Sx.Wasm.Value.f64{_}, _}}:
      {==}
    case Con{Sx.Wasm.Value.i32{_}, Con{Sx.Wasm.Value.v128{_}, _}}:
      {==}
    case Con{Sx.Wasm.Value.i32{_}, Con{Sx.Wasm.Value.null{_}, _}}:
      {==}
    case Con{Sx.Wasm.Value.i32{_}, Con{Sx.Wasm.Value.func{_}, _}}:
      {==}
    case Con{Sx.Wasm.Value.i32{_}, Con{Sx.Wasm.Value.exn{_}, _}}:
      {==}
    case Con{Sx.Wasm.Value.i32{_}, Con{Sx.Wasm.Value.extern{_}, _}}:
      {==}
    case Con{Sx.Wasm.Value.i32{_}, Nil{}}:
      {==}
    case Con{Sx.Wasm.Value.i64{_}, _}:
      {==}
    case Con{Sx.Wasm.Value.f32{_}, _}:
      {==}
    case Con{Sx.Wasm.Value.f64{_}, _}:
      {==}
    case Con{Sx.Wasm.Value.v128{_}, _}:
      {==}
    case Con{Sx.Wasm.Value.null{_}, _}:
      {==}
    case Con{Sx.Wasm.Value.func{_}, _}:
      {==}
    case Con{Sx.Wasm.Value.exn{_}, _}:
      {==}
    case Con{Sx.Wasm.Value.extern{_}, _}:
      {==}
    case Nil{}:
      {==}

def exec.elem_drop(+e: U32, +stack: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store) -> {Plain.mems(Ex.Wasm.exec.elem_drop(e, stack, s)) == Ex.Wasm.Store.mems(s) : MS()}:
  Store.with_elems(s, Ex.Wasm.put(List<&2, Sx.Wasm.Value>, Ex.Wasm.Store.elems(s), e, Nil{}))

def loaded(-n: Nat, +r: Maybe<&2, Word(n)>, f: Word(n) -> Sx.Wasm.Value, +stack: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store) -> {Plain.mems(Ex.Wasm.loaded(n, r, f, stack, s)) == Ex.Wasm.Store.mems(s) : MS()}:
  match r:
    case None{}:
      {==}
    case Some{+w}:
      {==}

def vload.at(+mem: Maybe<&2, Mm.Wasm.Mem>, +how: Sx.Wasm.Vload, +a: Word(64n), +o: Word(64n), +stack: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store) -> {Plain.mems(Ex.Wasm.vload.at(mem, how, a, o, stack, s)) == Ex.Wasm.Store.mems(s) : MS()}:
  match mem:
    case None{}:
      {==}
    case Some{+m}:
      match how:
        case Sx.Wasm.Vload.full{}:
          loaded(128n, Mm.Wasm.Mem.load(16n, m, a, o), w => Sx.Wasm.Value.v128{w}, stack, s)
        case Sx.Wasm.Vload.extend{+k, _, +sx}:
          match k:
            case 8n:
              loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.load_extend(~8n, ~8n, 8n, sx, w)}, stack, s)
            case 16n:
              loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.load_extend(~16n, ~16n, 4n, sx, w)}, stack, s)
            case 0n:
              loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.load_extend(~32n, ~32n, 2n, sx, w)}, stack, s)
            case 1n:
              loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.load_extend(~32n, ~32n, 2n, sx, w)}, stack, s)
            case 2n:
              loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.load_extend(~32n, ~32n, 2n, sx, w)}, stack, s)
            case 3n:
              loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.load_extend(~32n, ~32n, 2n, sx, w)}, stack, s)
            case 4n:
              loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.load_extend(~32n, ~32n, 2n, sx, w)}, stack, s)
            case 5n:
              loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.load_extend(~32n, ~32n, 2n, sx, w)}, stack, s)
            case 6n:
              loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.load_extend(~32n, ~32n, 2n, sx, w)}, stack, s)
            case 7n:
              loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.load_extend(~32n, ~32n, 2n, sx, w)}, stack, s)
            case 9n:
              loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.load_extend(~32n, ~32n, 2n, sx, w)}, stack, s)
            case 10n:
              loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.load_extend(~32n, ~32n, 2n, sx, w)}, stack, s)
            case 11n:
              loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.load_extend(~32n, ~32n, 2n, sx, w)}, stack, s)
            case 12n:
              loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.load_extend(~32n, ~32n, 2n, sx, w)}, stack, s)
            case 13n:
              loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.load_extend(~32n, ~32n, 2n, sx, w)}, stack, s)
            case 14n:
              loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.load_extend(~32n, ~32n, 2n, sx, w)}, stack, s)
            case 15n:
              loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.load_extend(~32n, ~32n, 2n, sx, w)}, stack, s)
            case 17n+_:
              loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.load_extend(~32n, ~32n, 2n, sx, w)}, stack, s)
        case Sx.Wasm.Vload.splat{+k}:
          match k:
            case 8n:
              loaded(8n, Mm.Wasm.Mem.load(1n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.splat(16n, 8n, 8n, w)}, stack, s)
            case 16n:
              loaded(16n, Mm.Wasm.Mem.load(2n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.splat(8n, 16n, 16n, w)}, stack, s)
            case 32n:
              loaded(32n, Mm.Wasm.Mem.load(4n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.splat(4n, 32n, 32n, w)}, stack, s)
            case 0n:
              loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.splat(2n, 64n, 64n, w)}, stack, s)
            case 1n:
              loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.splat(2n, 64n, 64n, w)}, stack, s)
            case 2n:
              loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.splat(2n, 64n, 64n, w)}, stack, s)
            case 3n:
              loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.splat(2n, 64n, 64n, w)}, stack, s)
            case 4n:
              loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.splat(2n, 64n, 64n, w)}, stack, s)
            case 5n:
              loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.splat(2n, 64n, 64n, w)}, stack, s)
            case 6n:
              loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.splat(2n, 64n, 64n, w)}, stack, s)
            case 7n:
              loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.splat(2n, 64n, 64n, w)}, stack, s)
            case 9n:
              loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.splat(2n, 64n, 64n, w)}, stack, s)
            case 10n:
              loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.splat(2n, 64n, 64n, w)}, stack, s)
            case 11n:
              loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.splat(2n, 64n, 64n, w)}, stack, s)
            case 12n:
              loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.splat(2n, 64n, 64n, w)}, stack, s)
            case 13n:
              loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.splat(2n, 64n, 64n, w)}, stack, s)
            case 14n:
              loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.splat(2n, 64n, 64n, w)}, stack, s)
            case 15n:
              loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.splat(2n, 64n, 64n, w)}, stack, s)
            case 17n:
              loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.splat(2n, 64n, 64n, w)}, stack, s)
            case 18n:
              loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.splat(2n, 64n, 64n, w)}, stack, s)
            case 19n:
              loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.splat(2n, 64n, 64n, w)}, stack, s)
            case 20n:
              loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.splat(2n, 64n, 64n, w)}, stack, s)
            case 21n:
              loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.splat(2n, 64n, 64n, w)}, stack, s)
            case 22n:
              loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.splat(2n, 64n, 64n, w)}, stack, s)
            case 23n:
              loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.splat(2n, 64n, 64n, w)}, stack, s)
            case 24n:
              loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.splat(2n, 64n, 64n, w)}, stack, s)
            case 25n:
              loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.splat(2n, 64n, 64n, w)}, stack, s)
            case 26n:
              loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.splat(2n, 64n, 64n, w)}, stack, s)
            case 27n:
              loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.splat(2n, 64n, 64n, w)}, stack, s)
            case 28n:
              loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.splat(2n, 64n, 64n, w)}, stack, s)
            case 29n:
              loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.splat(2n, 64n, 64n, w)}, stack, s)
            case 30n:
              loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.splat(2n, 64n, 64n, w)}, stack, s)
            case 31n:
              loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.splat(2n, 64n, 64n, w)}, stack, s)
            case 33n+_:
              loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.splat(2n, 64n, 64n, w)}, stack, s)
        case Sx.Wasm.Vload.zero{+k}:
          match k:
            case 32n:
              loaded(32n, Mm.Wasm.Mem.load(4n, m, a, o), w => Sx.Wasm.Value.v128{Sd.Word.resize(32n, 128n, w)}, stack, s)
            case 0n:
              loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sd.Word.resize(64n, 128n, w)}, stack, s)
            case 1n:
              loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sd.Word.resize(64n, 128n, w)}, stack, s)
            case 2n:
              loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sd.Word.resize(64n, 128n, w)}, stack, s)
            case 3n:
              loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sd.Word.resize(64n, 128n, w)}, stack, s)
            case 4n:
              loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sd.Word.resize(64n, 128n, w)}, stack, s)
            case 5n:
              loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sd.Word.resize(64n, 128n, w)}, stack, s)
            case 6n:
              loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sd.Word.resize(64n, 128n, w)}, stack, s)
            case 7n:
              loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sd.Word.resize(64n, 128n, w)}, stack, s)
            case 8n:
              loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sd.Word.resize(64n, 128n, w)}, stack, s)
            case 9n:
              loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sd.Word.resize(64n, 128n, w)}, stack, s)
            case 10n:
              loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sd.Word.resize(64n, 128n, w)}, stack, s)
            case 11n:
              loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sd.Word.resize(64n, 128n, w)}, stack, s)
            case 12n:
              loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sd.Word.resize(64n, 128n, w)}, stack, s)
            case 13n:
              loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sd.Word.resize(64n, 128n, w)}, stack, s)
            case 14n:
              loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sd.Word.resize(64n, 128n, w)}, stack, s)
            case 15n:
              loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sd.Word.resize(64n, 128n, w)}, stack, s)
            case 16n:
              loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sd.Word.resize(64n, 128n, w)}, stack, s)
            case 17n:
              loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sd.Word.resize(64n, 128n, w)}, stack, s)
            case 18n:
              loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sd.Word.resize(64n, 128n, w)}, stack, s)
            case 19n:
              loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sd.Word.resize(64n, 128n, w)}, stack, s)
            case 20n:
              loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sd.Word.resize(64n, 128n, w)}, stack, s)
            case 21n:
              loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sd.Word.resize(64n, 128n, w)}, stack, s)
            case 22n:
              loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sd.Word.resize(64n, 128n, w)}, stack, s)
            case 23n:
              loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sd.Word.resize(64n, 128n, w)}, stack, s)
            case 24n:
              loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sd.Word.resize(64n, 128n, w)}, stack, s)
            case 25n:
              loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sd.Word.resize(64n, 128n, w)}, stack, s)
            case 26n:
              loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sd.Word.resize(64n, 128n, w)}, stack, s)
            case 27n:
              loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sd.Word.resize(64n, 128n, w)}, stack, s)
            case 28n:
              loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sd.Word.resize(64n, 128n, w)}, stack, s)
            case 29n:
              loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sd.Word.resize(64n, 128n, w)}, stack, s)
            case 30n:
              loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sd.Word.resize(64n, 128n, w)}, stack, s)
            case 31n:
              loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sd.Word.resize(64n, 128n, w)}, stack, s)
            case 33n+_:
              loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sd.Word.resize(64n, 128n, w)}, stack, s)

def exec.vload(+how: Sx.Wasm.Vload, +ma: Sx.Wasm.Memarg, +stack: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store) -> {Plain.mems(Ex.Wasm.exec.vload(how, ma, stack, s)) == Ex.Wasm.Store.mems(s) : MS()}:
  match ma stack:
    case Sx.Wasm.Memarg{+x, _, +o} Con{+a, +rest}:
      vload.at(Ex.Wasm.Store.mem(s, x), how, Ex.Wasm.addr(a), o, rest, s)
    case Sx.Wasm.Memarg{_, _, _} Nil{}:
      {==}

def vload_lane.at(+mem: Maybe<&2, Mm.Wasm.Mem>, +k: Nat, +a: Word(64n), +o: Word(64n), +i: Nat, +v: Word(128n), +stack: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store) -> {Plain.mems(Ex.Wasm.vload_lane.at(mem, k, a, o, i, v, stack, s)) == Ex.Wasm.Store.mems(s) : MS()}:
  match mem:
    case None{}:
      {==}
    case Some{+m}:
      match k:
        case 8n:
          loaded(8n, Mm.Wasm.Mem.load(1n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.replace_lane(16n, 8n, 8n, v, i, w)}, stack, s)
        case 16n:
          loaded(16n, Mm.Wasm.Mem.load(2n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.replace_lane(8n, 16n, 16n, v, i, w)}, stack, s)
        case 32n:
          loaded(32n, Mm.Wasm.Mem.load(4n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.replace_lane(4n, 32n, 32n, v, i, w)}, stack, s)
        case 0n:
          loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.replace_lane(2n, 64n, 64n, v, i, w)}, stack, s)
        case 1n:
          loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.replace_lane(2n, 64n, 64n, v, i, w)}, stack, s)
        case 2n:
          loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.replace_lane(2n, 64n, 64n, v, i, w)}, stack, s)
        case 3n:
          loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.replace_lane(2n, 64n, 64n, v, i, w)}, stack, s)
        case 4n:
          loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.replace_lane(2n, 64n, 64n, v, i, w)}, stack, s)
        case 5n:
          loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.replace_lane(2n, 64n, 64n, v, i, w)}, stack, s)
        case 6n:
          loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.replace_lane(2n, 64n, 64n, v, i, w)}, stack, s)
        case 7n:
          loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.replace_lane(2n, 64n, 64n, v, i, w)}, stack, s)
        case 9n:
          loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.replace_lane(2n, 64n, 64n, v, i, w)}, stack, s)
        case 10n:
          loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.replace_lane(2n, 64n, 64n, v, i, w)}, stack, s)
        case 11n:
          loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.replace_lane(2n, 64n, 64n, v, i, w)}, stack, s)
        case 12n:
          loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.replace_lane(2n, 64n, 64n, v, i, w)}, stack, s)
        case 13n:
          loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.replace_lane(2n, 64n, 64n, v, i, w)}, stack, s)
        case 14n:
          loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.replace_lane(2n, 64n, 64n, v, i, w)}, stack, s)
        case 15n:
          loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.replace_lane(2n, 64n, 64n, v, i, w)}, stack, s)
        case 17n:
          loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.replace_lane(2n, 64n, 64n, v, i, w)}, stack, s)
        case 18n:
          loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.replace_lane(2n, 64n, 64n, v, i, w)}, stack, s)
        case 19n:
          loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.replace_lane(2n, 64n, 64n, v, i, w)}, stack, s)
        case 20n:
          loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.replace_lane(2n, 64n, 64n, v, i, w)}, stack, s)
        case 21n:
          loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.replace_lane(2n, 64n, 64n, v, i, w)}, stack, s)
        case 22n:
          loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.replace_lane(2n, 64n, 64n, v, i, w)}, stack, s)
        case 23n:
          loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.replace_lane(2n, 64n, 64n, v, i, w)}, stack, s)
        case 24n:
          loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.replace_lane(2n, 64n, 64n, v, i, w)}, stack, s)
        case 25n:
          loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.replace_lane(2n, 64n, 64n, v, i, w)}, stack, s)
        case 26n:
          loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.replace_lane(2n, 64n, 64n, v, i, w)}, stack, s)
        case 27n:
          loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.replace_lane(2n, 64n, 64n, v, i, w)}, stack, s)
        case 28n:
          loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.replace_lane(2n, 64n, 64n, v, i, w)}, stack, s)
        case 29n:
          loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.replace_lane(2n, 64n, 64n, v, i, w)}, stack, s)
        case 30n:
          loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.replace_lane(2n, 64n, 64n, v, i, w)}, stack, s)
        case 31n:
          loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.replace_lane(2n, 64n, 64n, v, i, w)}, stack, s)
        case 33n+_:
          loaded(64n, Mm.Wasm.Mem.load(8n, m, a, o), w => Sx.Wasm.Value.v128{Sm.V128.replace_lane(2n, 64n, 64n, v, i, w)}, stack, s)

def exec.vload_lane(+k: Nat, +ma: Sx.Wasm.Memarg, +i: Nat, +stack: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store) -> {Plain.mems(Ex.Wasm.exec.vload_lane(k, ma, i, stack, s)) == Ex.Wasm.Store.mems(s) : MS()}:
  match ma stack:
    case Sx.Wasm.Memarg{+x, _, +o} Con{Sx.Wasm.Value.v128{+v}, Con{+a, +rest}}:
      vload_lane.at(Ex.Wasm.Store.mem(s, x), k, Ex.Wasm.addr(a), o, i, v, rest, s)
    case Sx.Wasm.Memarg{_, _, _} Con{Sx.Wasm.Value.i32{_}, _}:
      {==}
    case Sx.Wasm.Memarg{_, _, _} Con{Sx.Wasm.Value.i64{_}, _}:
      {==}
    case Sx.Wasm.Memarg{_, _, _} Con{Sx.Wasm.Value.f32{_}, _}:
      {==}
    case Sx.Wasm.Memarg{_, _, _} Con{Sx.Wasm.Value.f64{_}, _}:
      {==}
    case Sx.Wasm.Memarg{_, _, _} Con{Sx.Wasm.Value.v128{_}, Nil{}}:
      {==}
    case Sx.Wasm.Memarg{_, _, _} Con{Sx.Wasm.Value.null{_}, _}:
      {==}
    case Sx.Wasm.Memarg{_, _, _} Con{Sx.Wasm.Value.func{_}, _}:
      {==}
    case Sx.Wasm.Memarg{_, _, _} Con{Sx.Wasm.Value.exn{_}, _}:
      {==}
    case Sx.Wasm.Memarg{_, _, _} Con{Sx.Wasm.Value.extern{_}, _}:
      {==}
    case Sx.Wasm.Memarg{_, _, _} Nil{}:
      {==}

def exec.memory_size.of(+m: Maybe<&2, Mm.Wasm.Mem>, +stack: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store) -> {Plain.mems(Ex.Wasm.exec.memory_size.of(m, stack, s)) == Ex.Wasm.Store.mems(s) : MS()}:
  match m:
    case Some{Mm.Wasm.Mem{+is64, +pages, _, _}}:
      {==}
    case None{}:
      {==}

def exec.memory_size(+x: U32, +stack: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store) -> {Plain.mems(Ex.Wasm.exec.memory_size(x, stack, s)) == Ex.Wasm.Store.mems(s) : MS()}:
  exec.memory_size.of(Ex.Wasm.Store.mem(s, x), stack, s)

def exec.data_drop(+d: U32, +stack: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store) -> {Plain.mems(Ex.Wasm.exec.data_drop(d, stack, s)) == Ex.Wasm.Store.mems(s) : MS()}:
  Store.with_datas(s, Ex.Wasm.put(List<&2, Word(8n)>, Ex.Wasm.Store.datas(s), d, Nil{}))

# Control
# -------

def step.plain(p: Ex.Wasm.Plain, -rest: List<&2, Sx.Wasm.Instr>, -labels: List<&2, Ex.Wasm.Label>, -results: Nat, -locals: List<&2, Sx.Wasm.Value>) -> {Step.mems(Ex.Wasm.step.plain(p, rest, labels, results, locals)) == Plain.mems(p) : MS()}:
  match p:
    case Ex.Wasm.Plain.ok{_, _}:
      {==}
    case Ex.Wasm.Plain.trap{_}:
      {==}

def step.checked.if(+ok: Bool, +s: Ex.Wasm.Store, -more: Ex.Wasm.Store -> Ex.Wasm.Step, h: @+t: Ex.Wasm.Store -> {Step.mems(more(t)) == Ex.Wasm.Store.mems(t) : MS()}) -> {Step.mems(Ex.Wasm.step.checked.if(ok, s, more)) == Ex.Wasm.Store.mems(s) : MS()}:
  match ok:
    case True{}:
      h(s)
    case False{}:
      {==}

def step.end(+labels: List<&2, Ex.Wasm.Label>, +results: Nat, +stack: List<&2, Sx.Wasm.Value>, +locals: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store) -> {Step.mems(Ex.Wasm.step.end(labels, results, stack, locals, s)) == Ex.Wasm.Store.mems(s) : MS()}:
  match labels:
    case Nil{}:
      {==}
    case Con{Ex.Wasm.Label{_, _, +after, _, _}, +outer}:
      {==}

def step.br.to(+n: Nat, +loop: Maybe<&2, List<&2, Sx.Wasm.Instr>>, +after: List<&2, Sx.Wasm.Instr>, +h: Nat, +outer: List<&2, Ex.Wasm.Label>, +results: Nat, +kept: List<&2, Sx.Wasm.Value>, +locals: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store) -> {Step.mems(Ex.Wasm.step.br.to(n, loop, after, h, outer, results, kept, locals, s)) == Ex.Wasm.Store.mems(s) : MS()}:
  match loop:
    case None{}:
      {==}
    case Some{+body}:
      {==}

def step.br(+ls: List<&2, Ex.Wasm.Label>, +results: Nat, +stack: List<&2, Sx.Wasm.Value>, +locals: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store) -> {Step.mems(Ex.Wasm.step.br(ls, results, stack, locals, s)) == Ex.Wasm.Store.mems(s) : MS()}:
  match ls:
    case Nil{}:
      {==}
    case Con{Ex.Wasm.Label{+n, +loop, +after, +h, _}, +outer}:
      step.br.to(n, loop, after, h, outer, results, List.append(&2, Sx.Wasm.Value, List.take(&2, Sx.Wasm.Value, stack, n), List.drop(&2, Sx.Wasm.Value, stack, Nat.sub(List.length(&2, Sx.Wasm.Value, stack), h))), locals, s)

def step.set(+i: U32, +rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>, +results: Nat, +stack: List<&2, Sx.Wasm.Value>, +locals: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store) -> {Step.mems(Ex.Wasm.step.set(i, rest, labels, results, stack, locals, s)) == Ex.Wasm.Store.mems(s) : MS()}:
  match stack:
    case Con{+v, +rest_stack}:
      {==}
    case Nil{}:
      {==}

def step.tee(+i: U32, +rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>, +results: Nat, +stack: List<&2, Sx.Wasm.Value>, +locals: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store) -> {Step.mems(Ex.Wasm.step.tee(i, rest, labels, results, stack, locals, s)) == Ex.Wasm.Store.mems(s) : MS()}:
  match stack:
    case Con{+v, +rest_stack}:
      {==}
    case Nil{}:
      {==}

def step.block(+t: Maybe<&2, Sx.Wasm.Functype>, +loop: Maybe<&2, List<&2, Sx.Wasm.Instr>>, +cs: List<&2, Sx.Wasm.Catch>, +body: List<&2, Sx.Wasm.Instr>, +rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>, +results: Nat, +stack: List<&2, Sx.Wasm.Value>, +locals: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store) -> {Step.mems(Ex.Wasm.step.block(t, loop, cs, body, rest, labels, results, stack, locals, s)) == Ex.Wasm.Store.mems(s) : MS()}:
  match t:
    case None{}:
      {==}
    case Some{Sx.Wasm.Functype{+ps, +qs}}:
      +p = List.length(&2, Sx.Wasm.Valtype, ps)
      {==}

def step.if(+t: Maybe<&2, Sx.Wasm.Functype>, +then: List<&2, Sx.Wasm.Instr>, +else: List<&2, Sx.Wasm.Instr>, +rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>, +results: Nat, +stack: List<&2, Sx.Wasm.Value>, +locals: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store) -> {Step.mems(Ex.Wasm.step.if(t, then, else, rest, labels, results, stack, locals, s)) == Ex.Wasm.Store.mems(s) : MS()}:
  match stack:
    case Con{Sx.Wasm.Value.i32{+c}, +rest_stack}:
      step.block(t, None{}, Nil{}, Bool.pick(List<&2, Sx.Wasm.Instr>, U32.is_zero(c), else, then), rest, labels, results, rest_stack, locals, s)
    case Con{Sx.Wasm.Value.i64{_}, _}:
      {==}
    case Con{Sx.Wasm.Value.f32{_}, _}:
      {==}
    case Con{Sx.Wasm.Value.f64{_}, _}:
      {==}
    case Con{Sx.Wasm.Value.v128{_}, _}:
      {==}
    case Con{Sx.Wasm.Value.null{_}, _}:
      {==}
    case Con{Sx.Wasm.Value.func{_}, _}:
      {==}
    case Con{Sx.Wasm.Value.exn{_}, _}:
      {==}
    case Con{Sx.Wasm.Value.extern{_}, _}:
      {==}
    case Nil{}:
      {==}

def step.br_if.if(+zero: Bool, +l: U32, +rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>, +results: Nat, +stack: List<&2, Sx.Wasm.Value>, +locals: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store) -> {Step.mems(Ex.Wasm.step.br_if.if(zero, l, rest, labels, results, stack, locals, s)) == Ex.Wasm.Store.mems(s) : MS()}:
  match zero:
    case True{}:
      {==}
    case False{}:
      step.br(List.drop(&2, Ex.Wasm.Label, labels, U32.to_nat(l)), results, stack, locals, s)

def step.br_if(+l: U32, +rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>, +results: Nat, +stack: List<&2, Sx.Wasm.Value>, +locals: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store) -> {Step.mems(Ex.Wasm.step.br_if(l, rest, labels, results, stack, locals, s)) == Ex.Wasm.Store.mems(s) : MS()}:
  match stack:
    case Con{Sx.Wasm.Value.i32{+c}, +rest_stack}:
      step.br_if.if(U32.is_zero(c), l, rest, labels, results, rest_stack, locals, s)
    case Con{Sx.Wasm.Value.i64{_}, _}:
      {==}
    case Con{Sx.Wasm.Value.f32{_}, _}:
      {==}
    case Con{Sx.Wasm.Value.f64{_}, _}:
      {==}
    case Con{Sx.Wasm.Value.v128{_}, _}:
      {==}
    case Con{Sx.Wasm.Value.null{_}, _}:
      {==}
    case Con{Sx.Wasm.Value.func{_}, _}:
      {==}
    case Con{Sx.Wasm.Value.exn{_}, _}:
      {==}
    case Con{Sx.Wasm.Value.extern{_}, _}:
      {==}
    case Nil{}:
      {==}

def step.br_table(+ls: List<&2, U32>, +d: U32, +labels: List<&2, Ex.Wasm.Label>, +results: Nat, +stack: List<&2, Sx.Wasm.Value>, +locals: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store) -> {Step.mems(Ex.Wasm.step.br_table(ls, d, labels, results, stack, locals, s)) == Ex.Wasm.Store.mems(s) : MS()}:
  match stack:
    case Con{Sx.Wasm.Value.i32{+i}, +rest_stack}:
      step.br(List.drop(&2, Ex.Wasm.Label, labels, U32.to_nat(Ex.Wasm.br_table.target(ls, i, d))), results, rest_stack, locals, s)
    case Con{Sx.Wasm.Value.i64{_}, _}:
      {==}
    case Con{Sx.Wasm.Value.f32{_}, _}:
      {==}
    case Con{Sx.Wasm.Value.f64{_}, _}:
      {==}
    case Con{Sx.Wasm.Value.v128{_}, _}:
      {==}
    case Con{Sx.Wasm.Value.null{_}, _}:
      {==}
    case Con{Sx.Wasm.Value.func{_}, _}:
      {==}
    case Con{Sx.Wasm.Value.exn{_}, _}:
      {==}
    case Con{Sx.Wasm.Value.extern{_}, _}:
      {==}
    case Nil{}:
      {==}

def step.br_on_null(+l: U32, +rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>, +results: Nat, +stack: List<&2, Sx.Wasm.Value>, +locals: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store) -> {Step.mems(Ex.Wasm.step.br_on_null(l, rest, labels, results, stack, locals, s)) == Ex.Wasm.Store.mems(s) : MS()}:
  match stack:
    case Con{+v, +rest_stack}:
      step.br_if.if(Bool.not(Ex.Wasm.is_null(v)), l, rest, labels, results, Bool.pick(List<&2, Sx.Wasm.Value>, Ex.Wasm.is_null(v), rest_stack, Con{v, rest_stack}), locals, s)
    case Nil{}:
      {==}

def step.br_on_non_null(+l: U32, +rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>, +results: Nat, +stack: List<&2, Sx.Wasm.Value>, +locals: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store) -> {Step.mems(Ex.Wasm.step.br_on_non_null(l, rest, labels, results, stack, locals, s)) == Ex.Wasm.Store.mems(s) : MS()}:
  match stack:
    case Con{+v, +rest_stack}:
      step.br_if.if(Ex.Wasm.is_null(v), l, rest, labels, results, Bool.pick(List<&2, Sx.Wasm.Value>, Ex.Wasm.is_null(v), rest_stack, Con{v, rest_stack}), locals, s)
    case Nil{}:
      {==}

def step.called(+tail: Bool, +callee: Ex.Wasm.Frame, +caller: Ex.Wasm.Frame, +s: Ex.Wasm.Store) -> {Step.mems(Ex.Wasm.step.called(tail, callee, caller, s)) == Ex.Wasm.Store.mems(s) : MS()}:
  match tail:
    case True{}:
      {==}
    case False{}:
      {==}

def step.invoke.of(+t: Maybe<&2, Sx.Wasm.Functype>, +ls: List<&2, Sx.Wasm.Valtype>, +body: List<&2, Sx.Wasm.Instr>, +tail: Bool, +rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>, +results: Nat, +stack: List<&2, Sx.Wasm.Value>, +locals: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store) -> {Step.mems(Ex.Wasm.step.invoke.of(t, ls, body, tail, rest, labels, results, stack, locals, s)) == Ex.Wasm.Store.mems(s) : MS()}:
  match t:
    case None{}:
      {==}
    case Some{Sx.Wasm.Functype{+ps, +qs}}:
      +p = List.length(&2, Sx.Wasm.Valtype, ps)
      step.called(tail, Ex.Wasm.Frame{body, Nil{}, List.length(&2, Sx.Wasm.Valtype, qs), Nil{}, List.append(&2, Sx.Wasm.Value, List.reverse(&2, Sx.Wasm.Value, List.take(&2, Sx.Wasm.Value, stack, p)), Ex.Wasm.defaults(ls))}, Ex.Wasm.Frame{rest, labels, results, List.drop(&2, Sx.Wasm.Value, stack, p), locals}, s)

def step.invoke(+fx: Ex.Wasm.Fixed, +f: Maybe<&2, Sx.Wasm.Func>, +tail: Bool, +rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>, +results: Nat, +stack: List<&2, Sx.Wasm.Value>, +locals: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store) -> {Step.mems(Ex.Wasm.step.invoke(fx, f, tail, rest, labels, results, stack, locals, s)) == Ex.Wasm.Store.mems(s) : MS()}:
  match f:
    case None{}:
      {==}
    case Some{Sx.Wasm.Func{+x, +ls, +body}}:
      step.invoke.of(Ex.Wasm.at(Sx.Wasm.Functype, Ex.Wasm.Fixed.types(fx), x), ls, body, tail, rest, labels, results, stack, locals, s)

def step.call_ref(+fx: Ex.Wasm.Fixed, +tail: Bool, +rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>, +results: Nat, +stack: List<&2, Sx.Wasm.Value>, +locals: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store) -> {Step.mems(Ex.Wasm.step.call_ref(fx, tail, rest, labels, results, stack, locals, s)) == Ex.Wasm.Store.mems(s) : MS()}:
  match stack:
    case Con{Sx.Wasm.Value.func{+a}, +rest_stack}:
      step.invoke(fx, Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), a), tail, rest, labels, results, rest_stack, locals, s)
    case Con{Sx.Wasm.Value.i32{_}, _}:
      {==}
    case Con{Sx.Wasm.Value.i64{_}, _}:
      {==}
    case Con{Sx.Wasm.Value.f32{_}, _}:
      {==}
    case Con{Sx.Wasm.Value.f64{_}, _}:
      {==}
    case Con{Sx.Wasm.Value.v128{_}, _}:
      {==}
    case Con{Sx.Wasm.Value.null{_}, _}:
      {==}
    case Con{Sx.Wasm.Value.exn{_}, _}:
      {==}
    case Con{Sx.Wasm.Value.extern{_}, _}:
      {==}
    case Nil{}:
      {==}

def step.checked(+fx: Ex.Wasm.Fixed, +f: Maybe<&2, Sx.Wasm.Func>, +y: U32, +tail: Bool, +rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>, +results: Nat, +stack: List<&2, Sx.Wasm.Value>, +locals: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store) -> {Step.mems(Ex.Wasm.step.checked(fx, f, y, tail, rest, labels, results, stack, locals, s)) == Ex.Wasm.Store.mems(s) : MS()}:
  match f:
    case Some{Sx.Wasm.Func{+x, +ls, +body}}:
      step.checked.if(Ex.Wasm.is_same(Ex.Wasm.Fixed.canon(fx), x, y), s, s2 => Ex.Wasm.step.invoke.of(Ex.Wasm.at(Sx.Wasm.Functype, Ex.Wasm.Fixed.types(fx), x), ls, body, tail, rest, labels, results, stack, locals, s2), s2 => step.invoke.of(Ex.Wasm.at(Sx.Wasm.Functype, Ex.Wasm.Fixed.types(fx), x), ls, body, tail, rest, labels, results, stack, locals, s2))
    case None{}:
      {==}

def step.indirect(+fx: Ex.Wasm.Fixed, +r: Maybe<&2, Sx.Wasm.Value>, +y: U32, +tail: Bool, +rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>, +results: Nat, +stack: List<&2, Sx.Wasm.Value>, +locals: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store) -> {Step.mems(Ex.Wasm.step.indirect(fx, r, y, tail, rest, labels, results, stack, locals, s)) == Ex.Wasm.Store.mems(s) : MS()}:
  match r:
    case Some{Sx.Wasm.Value.func{+a}}:
      step.checked(fx, Ex.Wasm.at(Sx.Wasm.Func, Ex.Wasm.Fixed.funcs(fx), a), y, tail, rest, labels, results, stack, locals, s)
    case None{}:
      {==}
    case Some{Sx.Wasm.Value.i32{_}}:
      {==}
    case Some{Sx.Wasm.Value.i64{_}}:
      {==}
    case Some{Sx.Wasm.Value.f32{_}}:
      {==}
    case Some{Sx.Wasm.Value.f64{_}}:
      {==}
    case Some{Sx.Wasm.Value.v128{_}}:
      {==}
    case Some{Sx.Wasm.Value.null{_}}:
      {==}
    case Some{Sx.Wasm.Value.exn{_}}:
      {==}
    case Some{Sx.Wasm.Value.extern{_}}:
      {==}

def step.call_indirect(+fx: Ex.Wasm.Fixed, +x: U32, +y: U32, +tail: Bool, +rest: List<&2, Sx.Wasm.Instr>, +labels: List<&2, Ex.Wasm.Label>, +results: Nat, +stack: List<&2, Sx.Wasm.Value>, +locals: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store) -> {Step.mems(Ex.Wasm.step.call_indirect(fx, x, y, tail, rest, labels, results, stack, locals, s)) == Ex.Wasm.Store.mems(s) : MS()}:
  match stack:
    case Con{+i, +rest_stack}:
      step.indirect(fx, Ex.Wasm.table.entry(Ex.Wasm.at(Ex.Wasm.Tab, Ex.Wasm.Store.tables(s), x), Ex.Wasm.addr(i)), y, tail, rest, labels, results, rest_stack, locals, s)
    case Nil{}:
      {==}

def step.catch(+k: Sx.Wasm.Catch, +a: U32, +fields: List<&2, Sx.Wasm.Value>, +base: List<&2, Sx.Wasm.Value>, +outer: List<&2, Ex.Wasm.Label>, +results: Nat, +locals: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store) -> {Step.mems(Ex.Wasm.step.catch(k, a, fields, base, outer, results, locals, s)) == Ex.Wasm.Store.mems(s) : MS()}:
  match k:
    case Sx.Wasm.Catch.tag{_, +l}:
      step.br(List.drop(&2, Ex.Wasm.Label, outer, U32.to_nat(l)), results, List.append(&2, Sx.Wasm.Value, List.reverse(&2, Sx.Wasm.Value, fields), base), locals, s)
    case Sx.Wasm.Catch.tag_ref{_, +l}:
      step.br(List.drop(&2, Ex.Wasm.Label, outer, U32.to_nat(l)), results, Con{Sx.Wasm.Value.exn{a}, List.append(&2, Sx.Wasm.Value, List.reverse(&2, Sx.Wasm.Value, fields), base)}, locals, s)
    case Sx.Wasm.Catch.all{+l}:
      step.br(List.drop(&2, Ex.Wasm.Label, outer, U32.to_nat(l)), results, base, locals, s)
    case Sx.Wasm.Catch.all_ref{+l}:
      step.br(List.drop(&2, Ex.Wasm.Label, outer, U32.to_nat(l)), results, Con{Sx.Wasm.Value.exn{a}, base}, locals, s)

def step.caught(+c: Maybe<&2, Sx.Wasm.Catch>, +a: U32, +fields: List<&2, Sx.Wasm.Value>, +h: Nat, +outer: List<&2, Ex.Wasm.Label>, +results: Nat, +stack: List<&2, Sx.Wasm.Value>, +locals: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store, -more: Unit -> Ex.Wasm.Step,
  g: @u: Unit -> {Step.mems(more(u)) == Ex.Wasm.Store.mems(s) : MS()}) -> {Step.mems(Ex.Wasm.step.caught(c, a, fields, h, outer, results, stack, locals, s, more)) == Ex.Wasm.Store.mems(s) : MS()}:
  match c:
    case None{}:
      g(Unit{})
    case Some{+k}:
      step.catch(k, a, fields, List.drop(&2, Sx.Wasm.Value, stack, Nat.sub(List.length(&2, Sx.Wasm.Value, stack), h)), outer, results, locals, s)

def step.handle(+a: U32, +t: U32, +fields: List<&2, Sx.Wasm.Value>, labels: List<&2, Ex.Wasm.Label>, +results: Nat, +stack: List<&2, Sx.Wasm.Value>, +locals: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store) -> {Step.mems(Ex.Wasm.step.handle(a, t, fields, labels, results, stack, locals, s)) == Ex.Wasm.Store.mems(s) : MS()}:
  match labels:
    case Nil{}:
      {==}
    case Con{Ex.Wasm.Label{_, _, _, +h, +cs}, +outer}:
      step.caught(Ex.Wasm.catch.find(t, cs), a, fields, h, outer, results, stack, locals, s, u => Ex.Wasm.step.handle(a, t, fields, outer, results, stack, locals, s), u => step.handle(a, t, fields, outer, results, stack, locals, s))

def step.throw.of(+t: Maybe<&2, Sx.Wasm.Functype>, +x: U32, +labels: List<&2, Ex.Wasm.Label>, +results: Nat, +stack: List<&2, Sx.Wasm.Value>, +locals: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store) -> {Step.mems(Ex.Wasm.step.throw.of(t, x, labels, results, stack, locals, s)) == Ex.Wasm.Store.mems(s) : MS()}:
  match t:
    case None{}:
      {==}
    case Some{Sx.Wasm.Functype{+ps, _}}:
      +p = List.length(&2, Sx.Wasm.Valtype, ps)
      +fields = List.reverse(&2, Sx.Wasm.Value, List.take(&2, Sx.Wasm.Value, stack, p))
      +a = U32.from_nat(List.length(&2, Ex.Wasm.Exn, Ex.Wasm.Store.exns(s)))
      +es = List.append(&2, Ex.Wasm.Exn, Ex.Wasm.Store.exns(s), [Ex.Wasm.Exn{x, fields}])
      Equal.trans(MS(), Step.mems(Ex.Wasm.step.handle(a, x, fields, labels, results, List.drop(&2, Sx.Wasm.Value, stack, p), locals, Ex.Wasm.Store.with_exns(s, es))), Ex.Wasm.Store.mems(Ex.Wasm.Store.with_exns(s, es)), Ex.Wasm.Store.mems(s),
        step.handle(a, x, fields, labels, results, List.drop(&2, Sx.Wasm.Value, stack, p), locals, Ex.Wasm.Store.with_exns(s, es)), Store.with_exns(s, es))

def step.thrown(+e: Maybe<&2, Ex.Wasm.Exn>, +a: U32, +labels: List<&2, Ex.Wasm.Label>, +results: Nat, +stack: List<&2, Sx.Wasm.Value>, +locals: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store) -> {Step.mems(Ex.Wasm.step.thrown(e, a, labels, results, stack, locals, s)) == Ex.Wasm.Store.mems(s) : MS()}:
  match e:
    case Some{Ex.Wasm.Exn{+t, +fields}}:
      step.handle(a, t, fields, labels, results, stack, locals, s)
    case None{}:
      {==}

def step.throw(+fx: Ex.Wasm.Fixed, +x: U32, +labels: List<&2, Ex.Wasm.Label>, +results: Nat, +stack: List<&2, Sx.Wasm.Value>, +locals: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store) -> {Step.mems(Ex.Wasm.step.throw(fx, x, labels, results, stack, locals, s)) == Ex.Wasm.Store.mems(s) : MS()}:
  step.throw.of(Maybe.bind(&2, U32, Sx.Wasm.Functype, Ex.Wasm.at(U32, Ex.Wasm.Fixed.tags(fx), x), i => Ex.Wasm.at(Sx.Wasm.Functype, Ex.Wasm.Fixed.types(fx), i)), x, labels, results, stack, locals, s)

def step.throw_ref(+labels: List<&2, Ex.Wasm.Label>, +results: Nat, +stack: List<&2, Sx.Wasm.Value>, +locals: List<&2, Sx.Wasm.Value>, +s: Ex.Wasm.Store) -> {Step.mems(Ex.Wasm.step.throw_ref(labels, results, stack, locals, s)) == Ex.Wasm.Store.mems(s) : MS()}:
  match stack:
    case Con{Sx.Wasm.Value.exn{+a}, +rest_stack}:
      step.thrown(Ex.Wasm.at(Ex.Wasm.Exn, Ex.Wasm.Store.exns(s), a), a, labels, results, rest_stack, locals, s)
    case Con{Sx.Wasm.Value.i32{_}, _}:
      {==}
    case Con{Sx.Wasm.Value.i64{_}, _}:
      {==}
    case Con{Sx.Wasm.Value.f32{_}, _}:
      {==}
    case Con{Sx.Wasm.Value.f64{_}, _}:
      {==}
    case Con{Sx.Wasm.Value.v128{_}, _}:
      {==}
    case Con{Sx.Wasm.Value.null{_}, _}:
      {==}
    case Con{Sx.Wasm.Value.func{_}, _}:
      {==}
    case Con{Sx.Wasm.Value.extern{_}, _}:
      {==}
    case Nil{}:
      {==}
