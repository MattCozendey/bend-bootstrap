import Base
import ../../../../Shared/shared.bend as Sd
import ./shared/syntax.bend as Sx

# Validation
# ==========
#
# The spec's rules of validity (spec 3) for the syntax of syntax.bend, as the
# spec's validation algorithm (spec, appendix: Validation Algorithm) checks
# them: in one pass over each instruction sequence, on a stack of the types of
# its operands. Wasm.valid.module(m) holds when the module m is valid.

# Types
# -----

# an operand's type on the stack (the validation algorithm): a value type; a
# non-null reference of an unknown heap type; or an unknown type, which a
# polymorphic stack gives
type Wasm.Operand is Data:
  Wasm.Operand.val{t: Sx.Wasm.Valtype}
  Wasm.Operand.ref{}
  Wasm.Operand.any{}

# a local type (spec 3.1.5): a local's value type, and whether it is set
type Wasm.Local is Data:
  Wasm.Local{set: Bool, t: Sx.Wasm.Valtype}

# the operands of a block, top first; whether the rest of the block is
# unreachable, which makes the stack under them polymorphic; and the locals,
# whose state changes from an instruction to the next
type Wasm.Stack is Data:
  Wasm.Stack{vals: List<&2, Wasm.Operand>, poly: Bool, locals: List<&2, Wasm.Local>}

# a context (spec 3.1.6) but for its locals (Wasm.Stack): a function's type
# by the index of its type, a tag's too, and an element segment's reference
# type as a value type; canon holds the first index of the type of each index
# (Wasm.valid.canon), and refs the functions that ref.func may name
type Wasm.Ctx is Data:
  Wasm.Ctx{
    types: List<&2, Sx.Wasm.Functype>,
    canon: List<&2, U32>,
    funcs: List<&2, U32>,
    tables: List<&2, Sx.Wasm.Tabletype>,
    mems: List<&2, Sx.Wasm.Memtype>,
    globals: List<&2, Sx.Wasm.Globaltype>,
    tags: List<&2, U32>,
    elems: List<&2, Sx.Wasm.Valtype>,
    datas: U32,
    refs: List<&2, U32>,
    labels: List<&2, List<&2, Sx.Wasm.Valtype>>,
    ret: List<&2, Sx.Wasm.Valtype>}

# Lists by index
# --------------

def Wasm.at.if(-A: Data, zero: Bool, x: A, more: Unit -> Maybe<&2, A>) -> Maybe<&2, A>:
  match zero:
    case True{}:
      Some{x}
    case False{}:
      more(Unit{})

# the item of index i, which is a U32 (a large one never becomes a Nat)
def Wasm.at(-A: Data, xs: List<&2, A>, +i: U32) -> Maybe<&2, A>:
  match xs:
    case Nil{}:
      None{}
    case Con{x, rest}:
      Wasm.at.if(A, U32.is_zero(i), x, u => Wasm.at(A, rest, U32.sub(i, 1)))

def Wasm.put.if(-A: Data, zero: Bool, x: A, y: A, rest: List<&2, A>, more: Unit -> List<&2, A>) -> List<&2, A>:
  match zero:
    case True{}:
      Con{y, rest}
    case False{}:
      Con{x, more(Unit{})}

# the items with y at index i; the same when there is none
def Wasm.put(-A: Data, xs: List<&2, A>, +i: U32, +y: A) -> List<&2, A>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{x, +rest}:
      Wasm.put.if(A, U32.is_zero(i), x, y, rest, u => Wasm.put(A, rest, U32.sub(i, 1), y))

# the number of items, as a bound of their indices
def Wasm.valid.count(-A: Data, xs: List<&2, A>) -> U32:
  U32.from_nat(List.length(&2, A, xs))

# x, when ok holds
def Wasm.valid.when(-A: Data, ok: Bool, x: A) -> Maybe<&2, A>:
  match ok:
    case True{}:
      Some{x}
    case False{}:
      None{}

def Wasm.valid.if(ok: Bool, more: Unit -> Maybe<&2, Wasm.Stack>) -> Maybe<&2, Wasm.Stack>:
  match ok:
    case True{}:
      more(Unit{})
    case False{}:
      None{}

# Value types
# -----------

def Wasm.valid.i32() -> Sx.Wasm.Valtype:
  Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}

def Wasm.valid.i64() -> Sx.Wasm.Valtype:
  Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i64{}}

def Wasm.valid.f32() -> Sx.Wasm.Valtype:
  Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.f32{}}

def Wasm.valid.f64() -> Sx.Wasm.Valtype:
  Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.f64{}}

def Wasm.valid.v128() -> Sx.Wasm.Valtype:
  Sx.Wasm.Valtype.v128{}

# (ref exn), what a catch clause gives with _ref
def Wasm.valid.exnref() -> Sx.Wasm.Valtype:
  Sx.Wasm.Valtype.ref{False{}, Sx.Wasm.Heaptype.exn{}}

# the number type of an address type (spec 2.3.11)
def Wasm.valid.addr(at: Sx.Wasm.Addrtype) -> Sx.Wasm.Valtype:
  match at:
    case Sx.Wasm.Addrtype.i32{}:
      Wasm.valid.i32()
    case Sx.Wasm.Addrtype.i64{}:
      Wasm.valid.i64()

# the smaller address type, which a copy's length has (spec 3.4.4, table.copy)
def Wasm.valid.addr.min(a: Sx.Wasm.Addrtype, b: Sx.Wasm.Addrtype) -> Sx.Wasm.Addrtype:
  match a b:
    case Sx.Wasm.Addrtype.i64{} Sx.Wasm.Addrtype.i64{}:
      Sx.Wasm.Addrtype.i64{}
    case _ _:
      Sx.Wasm.Addrtype.i32{}

def Wasm.valid.num.is_eq(a: Sx.Wasm.Numtype, b: Sx.Wasm.Numtype) -> Bool:
  match a b:
    case Sx.Wasm.Numtype.i32{} Sx.Wasm.Numtype.i32{}:
      True{}
    case Sx.Wasm.Numtype.i64{} Sx.Wasm.Numtype.i64{}:
      True{}
    case Sx.Wasm.Numtype.f32{} Sx.Wasm.Numtype.f32{}:
      True{}
    case Sx.Wasm.Numtype.f64{} Sx.Wasm.Numtype.f64{}:
      True{}
    case _ _:
      False{}

def Wasm.valid.num.is_int(t: Sx.Wasm.Numtype) -> Bool:
  match t:
    case Sx.Wasm.Numtype.i32{}:
      True{}
    case Sx.Wasm.Numtype.i64{}:
      True{}
    case _:
      False{}

# the bits of a number type
def Wasm.valid.num.size(t: Sx.Wasm.Numtype) -> Nat:
  match t:
    case Sx.Wasm.Numtype.i32{}:
      32n
    case Sx.Wasm.Numtype.f32{}:
      32n
    case _:
      64n

# a pack size (spec 2.4.1, sz): 8, 16, 32 or 64 bits
def Wasm.valid.is_sz(+n: Nat) -> Bool:
  Nat.is_eq(n, 8n) || Nat.is_eq(n, 16n) || Nat.is_eq(n, 32n) || Nat.is_eq(n, 64n)

def Wasm.valid.is_ref(t: Sx.Wasm.Valtype) -> Bool:
  match t:
    case Sx.Wasm.Valtype.ref{_, _}:
      True{}
    case _:
      False{}

# a type with a default value (spec 4.2.1): all but non-null references
def Wasm.valid.is_defaultable(t: Sx.Wasm.Valtype) -> Bool:
  match t:
    case Sx.Wasm.Valtype.ref{null, _}:
      null
    case _:
      True{}

# a heap type of the first n types (spec 3.2.4)
def Wasm.valid.is_heap_ok(+n: U32, ht: Sx.Wasm.Heaptype) -> Bool:
  match ht:
    case Sx.Wasm.Heaptype.idx{x}:
      U32.is_lt(x, n)
    case _:
      True{}

# a value type of the first n types (spec 3.2.6)
def Wasm.valid.is_val_ok(+n: U32, t: Sx.Wasm.Valtype) -> Bool:
  match t:
    case Sx.Wasm.Valtype.ref{_, ht}:
      Wasm.valid.is_heap_ok(n, ht)
    case _:
      True{}

def Wasm.valid.is_vals_ok(+n: U32, ts: List<&2, Sx.Wasm.Valtype>) -> Bool:
  match ts:
    case Nil{}:
      True{}
    case Con{t, rest}:
      Wasm.valid.is_val_ok(n, t) && Wasm.valid.is_vals_ok(n, rest)

# Matching
# --------

def Wasm.valid.is_same.of(a: Maybe<&2, U32>, b: Maybe<&2, U32>) -> Bool:
  match a b:
    case Some{x} Some{y}:
      U32.is_eq(x, y)
    case _ _:
      False{}

# the types of indices x and y are the same (spec 3.3.10): they have the same
# first index
def Wasm.valid.is_same(+canon: List<&2, U32>, x: U32, y: U32) -> Bool:
  Wasm.valid.is_same.of(Wasm.at(U32, canon, x), Wasm.at(U32, canon, y))

# a heap type matches another (spec 3.3.3): nofunc, then each defined type
# (a function type), then func; noextern, then extern; noexn, then exn
def Wasm.valid.is_heap_sub(+canon: List<&2, U32>, a: Sx.Wasm.Heaptype, b: Sx.Wasm.Heaptype) -> Bool:
  match a b:
    case Sx.Wasm.Heaptype.idx{x} Sx.Wasm.Heaptype.idx{y}:
      Wasm.valid.is_same(canon, x, y)
    case Sx.Wasm.Heaptype.idx{_} Sx.Wasm.Heaptype.func{}:
      True{}
    case Sx.Wasm.Heaptype.func{} Sx.Wasm.Heaptype.func{}:
      True{}
    case Sx.Wasm.Heaptype.nofunc{} Sx.Wasm.Heaptype.func{}:
      True{}
    case Sx.Wasm.Heaptype.nofunc{} Sx.Wasm.Heaptype.idx{_}:
      True{}
    case Sx.Wasm.Heaptype.nofunc{} Sx.Wasm.Heaptype.nofunc{}:
      True{}
    case Sx.Wasm.Heaptype.extern{} Sx.Wasm.Heaptype.extern{}:
      True{}
    case Sx.Wasm.Heaptype.noextern{} Sx.Wasm.Heaptype.extern{}:
      True{}
    case Sx.Wasm.Heaptype.noextern{} Sx.Wasm.Heaptype.noextern{}:
      True{}
    case Sx.Wasm.Heaptype.exn{} Sx.Wasm.Heaptype.exn{}:
      True{}
    case Sx.Wasm.Heaptype.noexn{} Sx.Wasm.Heaptype.exn{}:
      True{}
    case Sx.Wasm.Heaptype.noexn{} Sx.Wasm.Heaptype.noexn{}:
      True{}
    case _ _:
      False{}

# a value type matches another (spec 3.3.5): a number or vector type itself;
# a reference, if a nullable one only a nullable one
def Wasm.valid.is_sub(+canon: List<&2, U32>, a: Sx.Wasm.Valtype, b: Sx.Wasm.Valtype) -> Bool:
  match a b:
    case Sx.Wasm.Valtype.num{x} Sx.Wasm.Valtype.num{y}:
      Wasm.valid.num.is_eq(x, y)
    case Sx.Wasm.Valtype.v128{} Sx.Wasm.Valtype.v128{}:
      True{}
    case Sx.Wasm.Valtype.ref{n1, h1} Sx.Wasm.Valtype.ref{n2, h2}:
      (n2 || Bool.not(n1)) && Wasm.valid.is_heap_sub(canon, h1, h2)
    case _ _:
      False{}

# a result type matches another (spec 3.3.6), type by type
def Wasm.valid.is_subs(+canon: List<&2, U32>, as: List<&2, Sx.Wasm.Valtype>, bs: List<&2, Sx.Wasm.Valtype>) -> Bool:
  match as bs:
    case Nil{} Nil{}:
      True{}
    case Con{a, ra} Con{b, rb}:
      Wasm.valid.is_sub(canon, a, b) && Wasm.valid.is_subs(canon, ra, rb)
    case _ _:
      False{}

# an operand of the type o matches t (the validation algorithm): an unknown
# type matches all, a non-null reference of an unknown heap type each
# reference type
def Wasm.valid.is_match(+canon: List<&2, U32>, o: Wasm.Operand, t: Sx.Wasm.Valtype) -> Bool:
  match o:
    case Wasm.Operand.val{a}:
      Wasm.valid.is_sub(canon, a, t)
    case Wasm.Operand.ref{}:
      Wasm.valid.is_ref(t)
    case Wasm.Operand.any{}:
      True{}

# Defined types
# -------------
#
# Each type of the module is a function type of its own recursive group
# (spec 3.5.1), which may name itself or a type before it. Two of them are
# the same (spec 3.3.10) when, with each index before them closed over, they
# are equal, as each names itself where the other names itself.

def Wasm.valid.is_heap_eq.of(+canon: List<&2, U32>, own_a: Bool, own_b: Bool, x: U32, y: U32) -> Bool:
  match own_a own_b:
    case True{} True{}:
      True{}
    case False{} False{}:
      Wasm.valid.is_same(canon, x, y)
    case _ _:
      False{}

# the heap type a in the type of index i is the same as b in the type of
# index j, of the first types, whose first indices canon holds
def Wasm.valid.is_heap_eq(
  +canon: List<&2, U32>, +i: U32, +j: U32, +a: Sx.Wasm.Heaptype, +b: Sx.Wasm.Heaptype
) -> Bool:
  match a b:
    case Sx.Wasm.Heaptype.idx{+x} Sx.Wasm.Heaptype.idx{+y}:
      Wasm.valid.is_heap_eq.of(canon, U32.is_eq(x, i), U32.is_eq(y, j), x, y)
    case Sx.Wasm.Heaptype.idx{_} _:
      False{}
    case _ Sx.Wasm.Heaptype.idx{_}:
      False{}
    case _ _:
      Wasm.valid.is_heap_sub(canon, a, b) && Wasm.valid.is_heap_sub(canon, b, a)

def Wasm.valid.is_val_eq(+canon: List<&2, U32>, +i: U32, +j: U32, a: Sx.Wasm.Valtype, b: Sx.Wasm.Valtype) -> Bool:
  match a b:
    case Sx.Wasm.Valtype.num{x} Sx.Wasm.Valtype.num{y}:
      Wasm.valid.num.is_eq(x, y)
    case Sx.Wasm.Valtype.v128{} Sx.Wasm.Valtype.v128{}:
      True{}
    case Sx.Wasm.Valtype.ref{n1, h1} Sx.Wasm.Valtype.ref{n2, h2}:
      Bool.not(Bool.xor(n1, n2)) && Wasm.valid.is_heap_eq(canon, i, j, h1, h2)
    case _ _:
      False{}

def Wasm.valid.is_vals_eq(
  +canon: List<&2, U32>, +i: U32, +j: U32, as: List<&2, Sx.Wasm.Valtype>, bs: List<&2, Sx.Wasm.Valtype>
) -> Bool:
  match as bs:
    case Nil{} Nil{}:
      True{}
    case Con{a, ra} Con{b, rb}:
      Wasm.valid.is_val_eq(canon, i, j, a, b) && Wasm.valid.is_vals_eq(canon, i, j, ra, rb)
    case _ _:
      False{}

def Wasm.valid.is_type_eq(+canon: List<&2, U32>, +i: U32, +j: U32, a: Sx.Wasm.Functype, b: Sx.Wasm.Functype) -> Bool:
  match a b:
    case Sx.Wasm.Functype{p1, r1} Sx.Wasm.Functype{p2, r2}:
      Wasm.valid.is_vals_eq(canon, i, j, p1, p2) && Wasm.valid.is_vals_eq(canon, i, j, r1, r2)

def Wasm.valid.canon.if(same: Bool, j: U32, more: Unit -> U32) -> U32:
  match same:
    case True{}:
      j
    case False{}:
      more(Unit{})

# the first index j of the types ts whose type is the same as t, of index i
def Wasm.valid.canon.of(ts: List<&2, Sx.Wasm.Functype>, +canon: List<&2, U32>, +i: U32, +t: Sx.Wasm.Functype, +j: U32) -> U32:
  match ts:
    case Nil{}:
      i
    case Con{u, rest}:
      Wasm.valid.canon.if(Wasm.valid.is_type_eq(canon, i, j, t, u), j,
        v => Wasm.valid.canon.of(rest, canon, i, t, U32.inc(j)))

# the first index of the type of each index of ts, from i, after canon of
# the indices before it; all holds every type
def Wasm.valid.canon(ts: List<&2, Sx.Wasm.Functype>, +all: List<&2, Sx.Wasm.Functype>, +canon: List<&2, U32>, +i: U32) -> List<&2, U32>:
  match ts:
    case Nil{}:
      canon
    case Con{t, rest}:
      Wasm.valid.canon(rest, all, List.append(&2, U32, canon, [Wasm.valid.canon.of(all, canon, i, t, 0)]), U32.inc(i))

# Contexts
# --------

def Wasm.Ctx.types(c: Wasm.Ctx) -> List<&2, Sx.Wasm.Functype>:
  match c:
    case Wasm.Ctx{types, _, _, _, _, _, _, _, _, _, _, _}:
      types

def Wasm.Ctx.canon(c: Wasm.Ctx) -> List<&2, U32>:
  match c:
    case Wasm.Ctx{_, canon, _, _, _, _, _, _, _, _, _, _}:
      canon

def Wasm.Ctx.funcs(c: Wasm.Ctx) -> List<&2, U32>:
  match c:
    case Wasm.Ctx{_, _, funcs, _, _, _, _, _, _, _, _, _}:
      funcs

def Wasm.Ctx.tables(c: Wasm.Ctx) -> List<&2, Sx.Wasm.Tabletype>:
  match c:
    case Wasm.Ctx{_, _, _, tables, _, _, _, _, _, _, _, _}:
      tables

def Wasm.Ctx.mems(c: Wasm.Ctx) -> List<&2, Sx.Wasm.Memtype>:
  match c:
    case Wasm.Ctx{_, _, _, _, mems, _, _, _, _, _, _, _}:
      mems

def Wasm.Ctx.globals(c: Wasm.Ctx) -> List<&2, Sx.Wasm.Globaltype>:
  match c:
    case Wasm.Ctx{_, _, _, _, _, globals, _, _, _, _, _, _}:
      globals

def Wasm.Ctx.tags(c: Wasm.Ctx) -> List<&2, U32>:
  match c:
    case Wasm.Ctx{_, _, _, _, _, _, tags, _, _, _, _, _}:
      tags

def Wasm.Ctx.elems(c: Wasm.Ctx) -> List<&2, Sx.Wasm.Valtype>:
  match c:
    case Wasm.Ctx{_, _, _, _, _, _, _, elems, _, _, _, _}:
      elems

def Wasm.Ctx.datas(c: Wasm.Ctx) -> U32:
  match c:
    case Wasm.Ctx{_, _, _, _, _, _, _, _, datas, _, _, _}:
      datas

def Wasm.Ctx.refs(c: Wasm.Ctx) -> List<&2, U32>:
  match c:
    case Wasm.Ctx{_, _, _, _, _, _, _, _, _, refs, _, _}:
      refs

def Wasm.Ctx.labels(c: Wasm.Ctx) -> List<&2, List<&2, Sx.Wasm.Valtype>>:
  match c:
    case Wasm.Ctx{_, _, _, _, _, _, _, _, _, _, labels, _}:
      labels

def Wasm.Ctx.ret(c: Wasm.Ctx) -> List<&2, Sx.Wasm.Valtype>:
  match c:
    case Wasm.Ctx{_, _, _, _, _, _, _, _, _, _, _, ret}:
      ret

# the number of c's types, the bound of its type indices
def Wasm.Ctx.ntypes(c: Wasm.Ctx) -> U32:
  Wasm.valid.count(Sx.Wasm.Functype, Wasm.Ctx.types(c))

# c with the label of the type ts inside its labels
def Wasm.Ctx.label(c: Wasm.Ctx, ts: List<&2, Sx.Wasm.Valtype>) -> Wasm.Ctx:
  match c:
    case Wasm.Ctx{types, canon, funcs, tables, mems, globals, tags, elems, datas, refs, labels, ret}:
      Wasm.Ctx{types, canon, funcs, tables, mems, globals, tags, elems, datas, refs, Con{ts, labels}, ret}

# c for the body of a function of the results rs (spec 3.5.6): its one
# label, and its return, take them
def Wasm.Ctx.func(c: Wasm.Ctx, +rs: List<&2, Sx.Wasm.Valtype>) -> Wasm.Ctx:
  match c:
    case Wasm.Ctx{types, canon, funcs, tables, mems, globals, tags, elems, datas, refs, _, _}:
      Wasm.Ctx{types, canon, funcs, tables, mems, globals, tags, elems, datas, refs, [rs], rs}

# c with the globals gs only
def Wasm.Ctx.with_globals(c: Wasm.Ctx, gs: List<&2, Sx.Wasm.Globaltype>) -> Wasm.Ctx:
  match c:
    case Wasm.Ctx{types, canon, funcs, tables, mems, _, tags, elems, datas, refs, labels, ret}:
      Wasm.Ctx{types, canon, funcs, tables, mems, gs, tags, elems, datas, refs, labels, ret}

# the function type of type index x
def Wasm.valid.functype(+c: Wasm.Ctx, x: U32) -> Maybe<&2, Sx.Wasm.Functype>:
  Wasm.at(Sx.Wasm.Functype, Wasm.Ctx.types(c), x)

def Wasm.valid.func.of(+c: Wasm.Ctx, x: Maybe<&2, U32>) -> Maybe<&2, Sx.Wasm.Functype>:
  match x:
    case None{}:
      None{}
    case Some{y}:
      Wasm.valid.functype(c, y)

# the function type of function index x
def Wasm.valid.func(+c: Wasm.Ctx, x: U32) -> Maybe<&2, Sx.Wasm.Functype>:
  Wasm.valid.func.of(c, Wasm.at(U32, Wasm.Ctx.funcs(c), x))

# the function type of tag index x
def Wasm.valid.tag(+c: Wasm.Ctx, x: U32) -> Maybe<&2, Sx.Wasm.Functype>:
  Wasm.valid.func.of(c, Wasm.at(U32, Wasm.Ctx.tags(c), x))

def Wasm.valid.table(+c: Wasm.Ctx, x: U32) -> Maybe<&2, Sx.Wasm.Tabletype>:
  Wasm.at(Sx.Wasm.Tabletype, Wasm.Ctx.tables(c), x)

def Wasm.valid.mem.of(m: Maybe<&2, Sx.Wasm.Memtype>) -> Maybe<&2, Sx.Wasm.Addrtype>:
  match m:
    case Some{Sx.Wasm.Memtype{at, _}}:
      Some{at}
    case None{}:
      None{}

# the address type of memory index x
def Wasm.valid.mem(+c: Wasm.Ctx, x: U32) -> Maybe<&2, Sx.Wasm.Addrtype>:
  Wasm.valid.mem.of(Wasm.at(Sx.Wasm.Memtype, Wasm.Ctx.mems(c), x))

def Wasm.valid.global(+c: Wasm.Ctx, x: U32) -> Maybe<&2, Sx.Wasm.Globaltype>:
  Wasm.at(Sx.Wasm.Globaltype, Wasm.Ctx.globals(c), x)

# the type of the label l, from the innermost
def Wasm.valid.label(+c: Wasm.Ctx, l: U32) -> Maybe<&2, List<&2, Sx.Wasm.Valtype>>:
  Wasm.at(List<&2, Sx.Wasm.Valtype>, Wasm.Ctx.labels(c), l)

def Wasm.valid.table.at(tt: Sx.Wasm.Tabletype) -> Sx.Wasm.Addrtype:
  match tt:
    case Sx.Wasm.Tabletype{at, _, _, _}:
      at

# the reference type of a table's elements, as a value type
def Wasm.valid.table.rt(tt: Sx.Wasm.Tabletype) -> Sx.Wasm.Valtype:
  match tt:
    case Sx.Wasm.Tabletype{_, _, null, ht}:
      Sx.Wasm.Valtype.ref{null, ht}

# Stacks
# ------
#
# The validation algorithm's value stack, of a block's operands, and its
# initialization of locals.

def Wasm.valid.push(s: Wasm.Stack, o: Wasm.Operand) -> Wasm.Stack:
  match s:
    case Wasm.Stack{vals, poly, locals}:
      Wasm.Stack{Con{o, vals}, poly, locals}

# s with operands of the types ts on top, the last on top
def Wasm.valid.pushes(ts: List<&2, Sx.Wasm.Valtype>, s: Wasm.Stack) -> Wasm.Stack:
  match ts:
    case Nil{}:
      s
    case Con{t, rest}:
      Wasm.valid.pushes(rest, Wasm.valid.push(s, Wasm.Operand.val{t}))

# the top operand's type: unknown on an empty stack
def Wasm.valid.top(s: Wasm.Stack) -> Wasm.Operand:
  match s:
    case Wasm.Stack{Con{o, _}, _, _}:
      o
    case _:
      Wasm.Operand.any{}

# s without its top operand (pop_val): an empty stack has one only when it
# is polymorphic
def Wasm.valid.drop(s: Wasm.Stack) -> Maybe<&2, Wasm.Stack>:
  match s:
    case Wasm.Stack{Nil{}, +poly, locals}:
      Wasm.valid.when(Wasm.Stack, poly, Wasm.Stack{Nil{}, poly, locals})
    case Wasm.Stack{Con{_, vals}, poly, locals}:
      Some{Wasm.Stack{vals, poly, locals}}

# s without its top operand, which matches t (pop_val(t))
def Wasm.valid.pop(+canon: List<&2, U32>, s: Wasm.Stack, t: Sx.Wasm.Valtype) -> Maybe<&2, Wasm.Stack>:
  match s:
    case Wasm.Stack{Nil{}, +poly, locals}:
      Wasm.valid.when(Wasm.Stack, poly, Wasm.Stack{Nil{}, poly, locals})
    case Wasm.Stack{Con{o, vals}, poly, locals}:
      Wasm.valid.when(Wasm.Stack, Wasm.valid.is_match(canon, o, t), Wasm.Stack{vals, poly, locals})

def Wasm.valid.pops.go(+canon: List<&2, U32>, ts: List<&2, Sx.Wasm.Valtype>, s: Wasm.Stack) -> Maybe<&2, Wasm.Stack>:
  match ts:
    case Nil{}:
      Some{s}
    case Con{t, rest}:
      Maybe.bind(&2, Wasm.Stack, Wasm.Stack, Wasm.valid.pop(canon, s, t), r => Wasm.valid.pops.go(canon, rest, r))

# s without operands of the types ts on top, the last on top (pop_vals)
def Wasm.valid.pops(+c: Wasm.Ctx, s: Wasm.Stack, ts: List<&2, Sx.Wasm.Valtype>) -> Maybe<&2, Wasm.Stack>:
  Wasm.valid.pops.go(Wasm.Ctx.canon(c), List.reverse(&2, Sx.Wasm.Valtype, ts), s)

# the rest of a block is unreachable (unreachable()): its operands go, and
# its stack becomes polymorphic
def Wasm.valid.unreachable(s: Wasm.Stack) -> Wasm.Stack:
  match s:
    case Wasm.Stack{_, _, locals}:
      Wasm.Stack{Nil{}, True{}, locals}

# the stack at the start of a block of the parameters ps, inside s
def Wasm.valid.enter(ps: List<&2, Sx.Wasm.Valtype>, s: Wasm.Stack) -> Wasm.Stack:
  match s:
    case Wasm.Stack{_, _, locals}:
      Wasm.valid.pushes(ps, Wasm.Stack{Nil{}, False{}, locals})

def Wasm.valid.is_empty(m: Maybe<&2, Wasm.Stack>) -> Bool:
  match m:
    case Some{Wasm.Stack{Nil{}, _, _}}:
      True{}
    case _:
      False{}

# a block's instructions end with s, of exactly its results rs (pop_ctrl)
def Wasm.valid.is_end(+c: Wasm.Ctx, m: Maybe<&2, Wasm.Stack>, rs: List<&2, Sx.Wasm.Valtype>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{s}:
      Wasm.valid.is_empty(Wasm.valid.pops(c, s, rs))

# the local of index x
def Wasm.valid.local(s: Wasm.Stack, x: U32) -> Maybe<&2, Wasm.Local>:
  match s:
    case Wasm.Stack{_, _, locals}:
      Wasm.at(Wasm.Local, locals, x)

# s with the local of index x, of the type t, set
def Wasm.valid.set(s: Wasm.Stack, +x: U32, +t: Sx.Wasm.Valtype) -> Wasm.Stack:
  match s:
    case Wasm.Stack{vals, poly, locals}:
      Wasm.Stack{vals, poly, Wasm.put(Wasm.Local, locals, x, Wasm.Local{True{}, t})}

# Numeric instructions
# --------------------

# n operands of the type t, then a result of r
def Wasm.valid.op(n: Nat, +t: Sx.Wasm.Numtype, r: Sx.Wasm.Numtype) -> Sx.Wasm.Functype:
  Sx.Wasm.Functype{List.replicate(Sx.Wasm.Valtype, n, Sx.Wasm.Valtype.num{t}), [Sx.Wasm.Valtype.num{r}]}

# t.const c (spec 3.4.10): of a number or a vector
def Wasm.valid.const(v: Sx.Wasm.Value) -> Maybe<&2, Sx.Wasm.Functype>:
  match v:
    case Sx.Wasm.Value.i32{_}:
      Some{Sx.Wasm.Functype{[], [Wasm.valid.i32()]}}
    case Sx.Wasm.Value.i64{_}:
      Some{Sx.Wasm.Functype{[], [Wasm.valid.i64()]}}
    case Sx.Wasm.Value.f32{_}:
      Some{Sx.Wasm.Functype{[], [Wasm.valid.f32()]}}
    case Sx.Wasm.Value.f64{_}:
      Some{Sx.Wasm.Functype{[], [Wasm.valid.f64()]}}
    case Sx.Wasm.Value.v128{_}:
      Some{Sx.Wasm.Functype{[], [Wasm.valid.v128()]}}
    case _:
      None{}

def Wasm.valid.is_unop.of(int: Bool, +size: Nat, op: Sx.Wasm.Unop) -> Bool:
  match int op:
    case True{} Sx.Wasm.Unop.clz{}:
      True{}
    case True{} Sx.Wasm.Unop.ctz{}:
      True{}
    case True{} Sx.Wasm.Unop.popcnt{}:
      True{}
    case True{} Sx.Wasm.Unop.extend{+bits}:
      Wasm.valid.is_sz(bits) && Nat.is_lt(bits, size)
    case False{} Sx.Wasm.Unop.abs{}:
      True{}
    case False{} Sx.Wasm.Unop.neg{}:
      True{}
    case False{} Sx.Wasm.Unop.sqrt{}:
      True{}
    case False{} Sx.Wasm.Unop.ceil{}:
      True{}
    case False{} Sx.Wasm.Unop.floor{}:
      True{}
    case False{} Sx.Wasm.Unop.trunc{}:
      True{}
    case False{} Sx.Wasm.Unop.nearest{}:
      True{}
    case _ _:
      False{}

# a unary operator of the number type t (spec 2.4.1, unop_t); extendN_s
# extends fewer bits than t has
def Wasm.valid.is_unop(+t: Sx.Wasm.Numtype, op: Sx.Wasm.Unop) -> Bool:
  Wasm.valid.is_unop.of(Wasm.valid.num.is_int(t), Wasm.valid.num.size(t), op)

# a binary operator of integers, or else of floats (spec 2.4.1, binop_t)
def Wasm.valid.is_binop(int: Bool, op: Sx.Wasm.Binop) -> Bool:
  match int op:
    case _ Sx.Wasm.Binop.add{}:
      True{}
    case _ Sx.Wasm.Binop.sub{}:
      True{}
    case _ Sx.Wasm.Binop.mul{}:
      True{}
    case True{} Sx.Wasm.Binop.div{_}:
      True{}
    case True{} Sx.Wasm.Binop.rem{_}:
      True{}
    case True{} Sx.Wasm.Binop.and{}:
      True{}
    case True{} Sx.Wasm.Binop.or{}:
      True{}
    case True{} Sx.Wasm.Binop.xor{}:
      True{}
    case True{} Sx.Wasm.Binop.shl{}:
      True{}
    case True{} Sx.Wasm.Binop.shr{_}:
      True{}
    case True{} Sx.Wasm.Binop.rotl{}:
      True{}
    case True{} Sx.Wasm.Binop.rotr{}:
      True{}
    case False{} Sx.Wasm.Binop.fdiv{}:
      True{}
    case False{} Sx.Wasm.Binop.min{}:
      True{}
    case False{} Sx.Wasm.Binop.max{}:
      True{}
    case False{} Sx.Wasm.Binop.copysign{}:
      True{}
    case _ _:
      False{}

# a comparison of integers, or else of floats (spec 2.4.1, relop_t)
def Wasm.valid.is_relop(int: Bool, op: Sx.Wasm.Relop) -> Bool:
  match int op:
    case _ Sx.Wasm.Relop.eq{}:
      True{}
    case _ Sx.Wasm.Relop.ne{}:
      True{}
    case True{} Sx.Wasm.Relop.lt{_}:
      True{}
    case True{} Sx.Wasm.Relop.gt{_}:
      True{}
    case True{} Sx.Wasm.Relop.le{_}:
      True{}
    case True{} Sx.Wasm.Relop.ge{_}:
      True{}
    case False{} Sx.Wasm.Relop.flt{}:
      True{}
    case False{} Sx.Wasm.Relop.fgt{}:
      True{}
    case False{} Sx.Wasm.Relop.fle{}:
      True{}
    case False{} Sx.Wasm.Relop.fge{}:
      True{}
    case _ _:
      False{}

# a conversion to the number type t from f (spec 2.4.1, cvtop_f_t)
def Wasm.valid.is_cvtop(+t: Sx.Wasm.Numtype, op: Sx.Wasm.Cvtop, +f: Sx.Wasm.Numtype) -> Bool:
  match op:
    case Sx.Wasm.Cvtop.extend{_}:
      Wasm.valid.num.is_eq(t, Sx.Wasm.Numtype.i64{}) && Wasm.valid.num.is_eq(f, Sx.Wasm.Numtype.i32{})
    case Sx.Wasm.Cvtop.wrap{}:
      Wasm.valid.num.is_eq(t, Sx.Wasm.Numtype.i32{}) && Wasm.valid.num.is_eq(f, Sx.Wasm.Numtype.i64{})
    case Sx.Wasm.Cvtop.convert{_}:
      Bool.not(Wasm.valid.num.is_int(t)) && Wasm.valid.num.is_int(f)
    case Sx.Wasm.Cvtop.reinterpret{}:
      Bool.xor(Wasm.valid.num.is_int(t), Wasm.valid.num.is_int(f)) &&
        Nat.is_eq(Wasm.valid.num.size(t), Wasm.valid.num.size(f))
    case Sx.Wasm.Cvtop.trunc{_}:
      Wasm.valid.num.is_int(t) && Bool.not(Wasm.valid.num.is_int(f))
    case Sx.Wasm.Cvtop.trunc_sat{_}:
      Wasm.valid.num.is_int(t) && Bool.not(Wasm.valid.num.is_int(f))
    case Sx.Wasm.Cvtop.promote{}:
      Wasm.valid.num.is_eq(t, Sx.Wasm.Numtype.f64{}) && Wasm.valid.num.is_eq(f, Sx.Wasm.Numtype.f32{})
    case Sx.Wasm.Cvtop.demote{}:
      Wasm.valid.num.is_eq(t, Sx.Wasm.Numtype.f32{}) && Wasm.valid.num.is_eq(f, Sx.Wasm.Numtype.f64{})

# Vector instructions
# -------------------

# n vectors, then a vector
def Wasm.valid.vop(n: Nat) -> Sx.Wasm.Functype:
  Sx.Wasm.Functype{List.replicate(Sx.Wasm.Valtype, n, Wasm.valid.v128()), [Wasm.valid.v128()]}

# a lane type (spec 2.4.2): an integer of 8, 16, 32 or 64 bits, or a float
# of 32 or 64
def Wasm.valid.is_lane(lt: Sx.Wasm.Lanetype) -> Bool:
  match lt:
    case Sx.Wasm.Lanetype.int{bits}:
      Wasm.valid.is_sz(bits)
    case Sx.Wasm.Lanetype.float{+bits}:
      Nat.is_eq(bits, 32n) || Nat.is_eq(bits, 64n)

# the number type of a lane (spec 2.4.2, unpack): i32 for an integer of at
# most 32 bits
def Wasm.valid.unpack(lt: Sx.Wasm.Lanetype) -> Sx.Wasm.Valtype:
  match lt:
    case Sx.Wasm.Lanetype.int{bits}:
      Bool.pick(Sx.Wasm.Valtype, Nat.is_eq(bits, 64n), Wasm.valid.i64(), Wasm.valid.i32())
    case Sx.Wasm.Lanetype.float{bits}:
      Bool.pick(Sx.Wasm.Valtype, Nat.is_eq(bits, 64n), Wasm.valid.f64(),
        Wasm.valid.f32())

def Wasm.valid.shape.lane(sh: Sx.Wasm.Shape) -> Sx.Wasm.Lanetype:
  match sh:
    case Sx.Wasm.Shape{lt, _}:
      lt

def Wasm.valid.shape.dim(sh: Sx.Wasm.Shape) -> Nat:
  match sh:
    case Sx.Wasm.Shape{_, dim}:
      dim

# a shape (spec 2.4.2): lanes of a lane type that fill 128 bits
def Wasm.valid.is_shape(sh: Sx.Wasm.Shape) -> Bool:
  match sh:
    case Sx.Wasm.Shape{+lt, dim}:
      Wasm.valid.is_lane(lt) && Nat.is_eq(Nat.mul(dim, Sx.Wasm.Lanetype.bits(lt)), 128n)

def Wasm.valid.is_int(sh: Sx.Wasm.Shape) -> Bool:
  match sh:
    case Sx.Wasm.Shape{Sx.Wasm.Lanetype.int{_}, _}:
      True{}
    case _:
      False{}

# a shape of integer lanes (spec 2.4.2, ishape)
def Wasm.valid.is_ishape(+sh: Sx.Wasm.Shape) -> Bool:
  Wasm.valid.is_shape(sh) && Wasm.valid.is_int(sh)

# a shape of float lanes
def Wasm.valid.is_fshape(+sh: Sx.Wasm.Shape) -> Bool:
  Wasm.valid.is_shape(sh) && Bool.not(Wasm.valid.is_int(sh))

# an integer shape of lanes of at most n bits
def Wasm.valid.is_ishape_le(+sh: Sx.Wasm.Shape, n: Nat) -> Bool:
  Wasm.valid.is_ishape(sh) && Nat.is_le(Sx.Wasm.Shape.bits(sh), n)

def Wasm.valid.is_vunop.of(int: Bool, +bits: Nat, op: Sx.Wasm.Unop) -> Bool:
  match int op:
    case _ Sx.Wasm.Unop.abs{}:
      True{}
    case _ Sx.Wasm.Unop.neg{}:
      True{}
    case True{} Sx.Wasm.Unop.popcnt{}:
      Nat.is_eq(bits, 8n)
    case False{} Sx.Wasm.Unop.sqrt{}:
      True{}
    case False{} Sx.Wasm.Unop.ceil{}:
      True{}
    case False{} Sx.Wasm.Unop.floor{}:
      True{}
    case False{} Sx.Wasm.Unop.trunc{}:
      True{}
    case False{} Sx.Wasm.Unop.nearest{}:
      True{}
    case _ _:
      False{}

# vunop_sh (spec 2.4.2): popcnt of 8-bit lanes only
def Wasm.valid.is_vunop(+sh: Sx.Wasm.Shape, op: Sx.Wasm.Unop) -> Bool:
  Wasm.valid.is_shape(sh) && Wasm.valid.is_vunop.of(Wasm.valid.is_int(sh), Sx.Wasm.Shape.bits(sh), op)

def Wasm.valid.is_vbinop.of(int: Bool, +bits: Nat, op: Sx.Wasm.Binop) -> Bool:
  match int op:
    case _ Sx.Wasm.Binop.add{}:
      True{}
    case _ Sx.Wasm.Binop.sub{}:
      True{}
    case True{} Sx.Wasm.Binop.mul{}:
      Nat.is_ge(bits, 16n)
    case False{} Sx.Wasm.Binop.mul{}:
      True{}
    case False{} Sx.Wasm.Binop.fdiv{}:
      True{}
    case False{} Sx.Wasm.Binop.min{}:
      True{}
    case False{} Sx.Wasm.Binop.max{}:
      True{}
    case _ _:
      False{}

# vbinop_sh (spec 2.4.2) of the operators that a scalar has too: mul of
# lanes of at least 16 bits
def Wasm.valid.is_vbinop(+sh: Sx.Wasm.Shape, op: Sx.Wasm.Binop) -> Bool:
  Wasm.valid.is_shape(sh) && Wasm.valid.is_vbinop.of(Wasm.valid.is_int(sh), Sx.Wasm.Shape.bits(sh), op)

def Wasm.valid.is_vrelop.of(int: Bool, +bits: Nat, op: Sx.Wasm.Relop) -> Bool:
  match int op:
    case _ Sx.Wasm.Relop.eq{}:
      True{}
    case _ Sx.Wasm.Relop.ne{}:
      True{}
    case True{} Sx.Wasm.Relop.lt{signed}:
      signed || Bool.not(Nat.is_eq(bits, 64n))
    case True{} Sx.Wasm.Relop.gt{signed}:
      signed || Bool.not(Nat.is_eq(bits, 64n))
    case True{} Sx.Wasm.Relop.le{signed}:
      signed || Bool.not(Nat.is_eq(bits, 64n))
    case True{} Sx.Wasm.Relop.ge{signed}:
      signed || Bool.not(Nat.is_eq(bits, 64n))
    case False{} Sx.Wasm.Relop.flt{}:
      True{}
    case False{} Sx.Wasm.Relop.fgt{}:
      True{}
    case False{} Sx.Wasm.Relop.fle{}:
      True{}
    case False{} Sx.Wasm.Relop.fge{}:
      True{}
    case _ _:
      False{}

# vrelop_sh (spec 2.4.2): of 64-bit integer lanes, only signed ones order
def Wasm.valid.is_vrelop(+sh: Sx.Wasm.Shape, op: Sx.Wasm.Relop) -> Bool:
  Wasm.valid.is_shape(sh) && Wasm.valid.is_vrelop.of(Wasm.valid.is_int(sh), Sx.Wasm.Shape.bits(sh), op)

# integer shapes from and to, of lanes of n times the bits of from's
# (vextunop, vextbinop, vcvtop extend and vnarrow, spec 2.4.2)
def Wasm.valid.is_widen(+from: Sx.Wasm.Shape, +to: Sx.Wasm.Shape, n: Nat) -> Bool:
  Wasm.valid.is_ishape(from) && Wasm.valid.is_ishape(to) &&
    Nat.is_eq(Sx.Wasm.Shape.bits(to), Nat.mul(n, Sx.Wasm.Shape.bits(from)))

# lanes of a bits to lanes of b: 32 to 32, or, when half, a to 2 * a
def Wasm.valid.is_half(half: Bool, +a: Nat, +b: Nat) -> Bool:
  match half:
    case True{}:
      Nat.is_eq(b, Nat.mul(2n, a))
    case False{}:
      Nat.is_eq(a, 32n) && Nat.is_eq(b, 32n)

# the integer shape from to the float shape to (vcvtop convert, spec 2.4.2):
# of lanes of 32 bits, or low to twice as many bits
def Wasm.valid.is_convert(+from: Sx.Wasm.Shape, +to: Sx.Wasm.Shape, low: Bool) -> Bool:
  Wasm.valid.is_ishape(from) && Wasm.valid.is_fshape(to) &&
    Wasm.valid.is_half(low, Sx.Wasm.Shape.bits(from), Sx.Wasm.Shape.bits(to))

# the float shape from to the integer shape to (vcvtop trunc_sat and
# relaxed_trunc, spec 2.4.2): of lanes of 32 bits, or zero from twice as
# many bits
def Wasm.valid.is_trunc(+from: Sx.Wasm.Shape, +to: Sx.Wasm.Shape, zero: Bool) -> Bool:
  Wasm.valid.is_fshape(from) && Wasm.valid.is_ishape(to) &&
    Wasm.valid.is_half(zero, Sx.Wasm.Shape.bits(to), Sx.Wasm.Shape.bits(from))

# each lane index of a shuffle picks one of the 32 lanes of its operands
def Wasm.valid.is_lanes(ls: List<&2, Nat>) -> Bool:
  match ls:
    case Nil{}:
      True{}
    case Con{l, rest}:
      Nat.is_lt(l, 32n) && Wasm.valid.is_lanes(rest)

# the type of a vector instruction (spec 3.4.11), of an operator of its
# shape (spec 2.4.2)
def Wasm.valid.vec(op: Sx.Wasm.Vecop) -> Maybe<&2, Sx.Wasm.Functype>:
  match op:
    case Sx.Wasm.Vecop.vvnot{}:
      Some{Wasm.valid.vop(1n)}
    case Sx.Wasm.Vecop.vvand{}:
      Some{Wasm.valid.vop(2n)}
    case Sx.Wasm.Vecop.vvandnot{}:
      Some{Wasm.valid.vop(2n)}
    case Sx.Wasm.Vecop.vvor{}:
      Some{Wasm.valid.vop(2n)}
    case Sx.Wasm.Vecop.vvxor{}:
      Some{Wasm.valid.vop(2n)}
    case Sx.Wasm.Vecop.vvbitselect{}:
      Some{Wasm.valid.vop(3n)}
    case Sx.Wasm.Vecop.vvany_true{}:
      Some{Sx.Wasm.Functype{[Wasm.valid.v128()], [Wasm.valid.i32()]}}
    case Sx.Wasm.Vecop.unop{sh, op}:
      Wasm.valid.when(Sx.Wasm.Functype, Wasm.valid.is_vunop(sh, op), Wasm.valid.vop(1n))
    case Sx.Wasm.Vecop.binop{sh, op}:
      Wasm.valid.when(Sx.Wasm.Functype, Wasm.valid.is_vbinop(sh, op), Wasm.valid.vop(2n))
    case Sx.Wasm.Vecop.add_sat{sh, _}:
      Wasm.valid.when(Sx.Wasm.Functype, Wasm.valid.is_ishape_le(sh, 16n), Wasm.valid.vop(2n))
    case Sx.Wasm.Vecop.sub_sat{sh, _}:
      Wasm.valid.when(Sx.Wasm.Functype, Wasm.valid.is_ishape_le(sh, 16n), Wasm.valid.vop(2n))
    case Sx.Wasm.Vecop.avgr_u{sh}:
      Wasm.valid.when(Sx.Wasm.Functype, Wasm.valid.is_ishape_le(sh, 16n), Wasm.valid.vop(2n))
    case Sx.Wasm.Vecop.q15mulr_sat_s{}:
      Some{Wasm.valid.vop(2n)}
    case Sx.Wasm.Vecop.relaxed_q15mulr_s{}:
      Some{Wasm.valid.vop(2n)}
    case Sx.Wasm.Vecop.imin{sh, _}:
      Wasm.valid.when(Sx.Wasm.Functype, Wasm.valid.is_ishape_le(sh, 32n), Wasm.valid.vop(2n))
    case Sx.Wasm.Vecop.imax{sh, _}:
      Wasm.valid.when(Sx.Wasm.Functype, Wasm.valid.is_ishape_le(sh, 32n), Wasm.valid.vop(2n))
    case Sx.Wasm.Vecop.pmin{sh}:
      Wasm.valid.when(Sx.Wasm.Functype, Wasm.valid.is_fshape(sh), Wasm.valid.vop(2n))
    case Sx.Wasm.Vecop.pmax{sh}:
      Wasm.valid.when(Sx.Wasm.Functype, Wasm.valid.is_fshape(sh), Wasm.valid.vop(2n))
    case Sx.Wasm.Vecop.relaxed_min{sh}:
      Wasm.valid.when(Sx.Wasm.Functype, Wasm.valid.is_fshape(sh), Wasm.valid.vop(2n))
    case Sx.Wasm.Vecop.relaxed_max{sh}:
      Wasm.valid.when(Sx.Wasm.Functype, Wasm.valid.is_fshape(sh), Wasm.valid.vop(2n))
    case Sx.Wasm.Vecop.relaxed_laneselect{sh}:
      Wasm.valid.when(Sx.Wasm.Functype, Wasm.valid.is_ishape(sh), Wasm.valid.vop(3n))
    case Sx.Wasm.Vecop.relaxed_madd{sh}:
      Wasm.valid.when(Sx.Wasm.Functype, Wasm.valid.is_fshape(sh), Wasm.valid.vop(3n))
    case Sx.Wasm.Vecop.relaxed_nmadd{sh}:
      Wasm.valid.when(Sx.Wasm.Functype, Wasm.valid.is_fshape(sh), Wasm.valid.vop(3n))
    case Sx.Wasm.Vecop.all_true{sh}:
      Wasm.valid.when(Sx.Wasm.Functype, Wasm.valid.is_ishape(sh),
        Sx.Wasm.Functype{[Wasm.valid.v128()], [Wasm.valid.i32()]})
    case Sx.Wasm.Vecop.relop{sh, op}:
      Wasm.valid.when(Sx.Wasm.Functype, Wasm.valid.is_vrelop(sh, op), Wasm.valid.vop(2n))
    case Sx.Wasm.Vecop.shl{sh}:
      Wasm.valid.when(Sx.Wasm.Functype, Wasm.valid.is_ishape(sh),
        Sx.Wasm.Functype{[Wasm.valid.v128(), Wasm.valid.i32()], [Wasm.valid.v128()]})
    case Sx.Wasm.Vecop.shr{sh, _}:
      Wasm.valid.when(Sx.Wasm.Functype, Wasm.valid.is_ishape(sh),
        Sx.Wasm.Functype{[Wasm.valid.v128(), Wasm.valid.i32()], [Wasm.valid.v128()]})
    case Sx.Wasm.Vecop.bitmask{sh}:
      Wasm.valid.when(Sx.Wasm.Functype, Wasm.valid.is_ishape(sh),
        Sx.Wasm.Functype{[Wasm.valid.v128()], [Wasm.valid.i32()]})
    case Sx.Wasm.Vecop.swizzle{}:
      Some{Wasm.valid.vop(2n)}
    case Sx.Wasm.Vecop.relaxed_swizzle{}:
      Some{Wasm.valid.vop(2n)}
    case Sx.Wasm.Vecop.shuffle{+lanes}:
      Wasm.valid.when(Sx.Wasm.Functype,
        Nat.is_eq(List.length(&2, Nat, lanes), 16n) && Wasm.valid.is_lanes(lanes), Wasm.valid.vop(2n))
    case Sx.Wasm.Vecop.splat{+sh}:
      Wasm.valid.when(Sx.Wasm.Functype, Wasm.valid.is_shape(sh),
        Sx.Wasm.Functype{[Wasm.valid.unpack(Wasm.valid.shape.lane(sh))], [Wasm.valid.v128()]})
    case Sx.Wasm.Vecop.extract_lane{+sh, _, lane}:
      Wasm.valid.when(Sx.Wasm.Functype, Wasm.valid.is_shape(sh) && Nat.is_lt(lane, Wasm.valid.shape.dim(sh)),
        Sx.Wasm.Functype{[Wasm.valid.v128()], [Wasm.valid.unpack(Wasm.valid.shape.lane(sh))]})
    case Sx.Wasm.Vecop.replace_lane{+sh, lane}:
      Wasm.valid.when(Sx.Wasm.Functype, Wasm.valid.is_shape(sh) && Nat.is_lt(lane, Wasm.valid.shape.dim(sh)),
        Sx.Wasm.Functype{[Wasm.valid.v128(), Wasm.valid.unpack(Wasm.valid.shape.lane(sh))], [Wasm.valid.v128()]})
    case Sx.Wasm.Vecop.extadd_pairwise{+from, to, _}:
      Wasm.valid.when(Sx.Wasm.Functype,
        Wasm.valid.is_widen(from, to, 2n) && Nat.is_le(Sx.Wasm.Shape.bits(from), 16n), Wasm.valid.vop(1n))
    case Sx.Wasm.Vecop.extmul{from, to, _, _}:
      Wasm.valid.when(Sx.Wasm.Functype, Wasm.valid.is_widen(from, to, 2n), Wasm.valid.vop(2n))
    case Sx.Wasm.Vecop.dot_s{}:
      Some{Wasm.valid.vop(2n)}
    case Sx.Wasm.Vecop.relaxed_dot_s{}:
      Some{Wasm.valid.vop(2n)}
    case Sx.Wasm.Vecop.relaxed_dot_add_s{}:
      Some{Wasm.valid.vop(3n)}
    case Sx.Wasm.Vecop.narrow{from, +to, _}:
      Wasm.valid.when(Sx.Wasm.Functype,
        Wasm.valid.is_widen(to, from, 2n) && Nat.is_le(Sx.Wasm.Shape.bits(to), 16n), Wasm.valid.vop(2n))
    case Sx.Wasm.Vecop.extend{from, to, _, _}:
      Wasm.valid.when(Sx.Wasm.Functype, Wasm.valid.is_widen(from, to, 2n), Wasm.valid.vop(1n))
    case Sx.Wasm.Vecop.convert{from, to, low, _}:
      Wasm.valid.when(Sx.Wasm.Functype, Wasm.valid.is_convert(from, to, low), Wasm.valid.vop(1n))
    case Sx.Wasm.Vecop.trunc_sat{from, to, zero, _}:
      Wasm.valid.when(Sx.Wasm.Functype, Wasm.valid.is_trunc(from, to, zero), Wasm.valid.vop(1n))
    case Sx.Wasm.Vecop.relaxed_trunc{from, to, zero, _}:
      Wasm.valid.when(Sx.Wasm.Functype, Wasm.valid.is_trunc(from, to, zero), Wasm.valid.vop(1n))
    case Sx.Wasm.Vecop.demote_zero{}:
      Some{Wasm.valid.vop(1n)}
    case Sx.Wasm.Vecop.promote_low{}:
      Some{Wasm.valid.vop(1n)}

# Memory and table instructions
# -----------------------------

# 2^k, of n bits
def Wasm.valid.bit(n: Nat, k: Nat) -> Word(n):
  match n k:
    case 0n _:
      WNil{}
    case 1n+p 0n:
      WCon{True{}, Word.zero(p)}
    case 1n+p 1n+q:
      WCon{False{}, Wasm.valid.bit(p, q)}

def Wasm.valid.is_le64(a: Word(64n), b: Word(64n)) -> Bool:
  Cmp.is_le(Word.cmp(64n, a, b))

# a memarg's alignment (spec 3.4.5) is at most that of an access of n bits:
# 2^align <= n/8
def Wasm.valid.is_align(align: U32, n: Nat) -> Bool:
  U32.is_le(align, U32.from_nat(Nat.sub(U32.log2(U32.from_nat(n)), 3n)))

# a memarg's offset (spec 3.4.5) is below 2^32 for a memory of 32-bit
# addresses
def Wasm.valid.is_offset(at: Sx.Wasm.Addrtype, offset: Word(64n)) -> Bool:
  match at:
    case Sx.Wasm.Addrtype.i32{}:
      Cmp.is_lt(Word.cmp(64n, offset, Wasm.valid.bit(64n, 32n)))
    case Sx.Wasm.Addrtype.i64{}:
      True{}

def Wasm.valid.memop.of(
  at: Maybe<&2, Sx.Wasm.Addrtype>, align: U32, offset: Word(64n), n: Nat, f: Sx.Wasm.Valtype -> Sx.Wasm.Functype
) -> Maybe<&2, Sx.Wasm.Functype>:
  match at:
    case None{}:
      None{}
    case Some{+at}:
      Wasm.valid.when(Sx.Wasm.Functype, Wasm.valid.is_align(align, n) && Wasm.valid.is_offset(at, offset),
        f(Wasm.valid.addr(at)))

# an access of n bits by the memarg ma (spec 3.4.5): f of its memory's
# address type gives its type
def Wasm.valid.memop(
  +c: Wasm.Ctx, ma: Sx.Wasm.Memarg, n: Maybe<&2, Nat>, f: Sx.Wasm.Valtype -> Sx.Wasm.Functype
) -> Maybe<&2, Sx.Wasm.Functype>:
  match ma n:
    case Sx.Wasm.Memarg{x, align, offset} Some{k}:
      Wasm.valid.memop.of(Wasm.valid.mem(c, x), align, offset, k, f)
    case _ _:
      None{}

# the bits that a load or a store of the number type t accesses (spec
# 3.4.5): fewer than t has, of an integer, when it packs them
def Wasm.valid.pack(+t: Sx.Wasm.Numtype, bits: Maybe<&2, Nat>) -> Maybe<&2, Nat>:
  match bits:
    case None{}:
      Some{Wasm.valid.num.size(t)}
    case Some{+n}:
      Wasm.valid.when(Nat, Wasm.valid.num.is_int(t) && Wasm.valid.is_sz(n) && Nat.is_lt(n, Wasm.valid.num.size(t)), n)

def Wasm.valid.pack.bits(p: Maybe<&2, Sx.Wasm.Pack>) -> Maybe<&2, Nat>:
  match p:
    case None{}:
      None{}
    case Some{Sx.Wasm.Pack{bits, _}}:
      Some{bits}

# the bits that a vector load accesses (spec 3.4.5): 64 bits of lanes it
# extends, or one lane, of at least 32 bits when it zeros the rest
def Wasm.valid.vload(how: Sx.Wasm.Vload) -> Maybe<&2, Nat>:
  match how:
    case Sx.Wasm.Vload.full{}:
      Some{128n}
    case Sx.Wasm.Vload.extend{+bits, dim, _}:
      Wasm.valid.when(Nat, Wasm.valid.is_sz(bits) && Nat.is_eq(Nat.mul(dim, bits), 64n), 64n)
    case Sx.Wasm.Vload.splat{+bits}:
      Wasm.valid.when(Nat, Wasm.valid.is_sz(bits), bits)
    case Sx.Wasm.Vload.zero{+bits}:
      Wasm.valid.when(Nat, Nat.is_eq(bits, 32n) || Nat.is_eq(bits, 64n), bits)

# a lane of n bits, of index i, of a vector (spec 3.4.5, v128.loadN_lane)
def Wasm.valid.lane(+n: Nat, i: Nat) -> Maybe<&2, Nat>:
  Wasm.valid.when(Nat, Wasm.valid.is_sz(n) && Nat.is_lt(i, Nat.div(128n, n)), n)

# the type of an instruction on the memory x, which f gives from its
# address type
def Wasm.valid.mem.op(+c: Wasm.Ctx, x: U32, f: Sx.Wasm.Valtype -> Sx.Wasm.Functype) -> Maybe<&2, Sx.Wasm.Functype>:
  Maybe.map(&2, Sx.Wasm.Addrtype, Sx.Wasm.Functype, at => f(Wasm.valid.addr(at)), Wasm.valid.mem(c, x))

# the type of an instruction on the table x, which f gives from its address
# type and its elements' type
def Wasm.valid.table.op(
  +c: Wasm.Ctx, x: U32, f: Sx.Wasm.Valtype -> Sx.Wasm.Valtype -> Sx.Wasm.Functype
) -> Maybe<&2, Sx.Wasm.Functype>:
  Maybe.map(&2, Sx.Wasm.Tabletype, Sx.Wasm.Functype,
    +tt => f(Wasm.valid.addr(Wasm.valid.table.at(tt)), Wasm.valid.table.rt(tt)), Wasm.valid.table(c, x))

# table.copy x y (spec 3.4.4): from y's elements to x's
def Wasm.valid.table_copy.of(
  +canon: List<&2, U32>, x: Maybe<&2, Sx.Wasm.Tabletype>, y: Maybe<&2, Sx.Wasm.Tabletype>
) -> Maybe<&2, Sx.Wasm.Functype>:
  match x y:
    case Some{+a} Some{+b}:
      Wasm.valid.when(Sx.Wasm.Functype,
        Wasm.valid.is_sub(canon, Wasm.valid.table.rt(b), Wasm.valid.table.rt(a)),
        Sx.Wasm.Functype{
          [Wasm.valid.addr(Wasm.valid.table.at(a)), Wasm.valid.addr(Wasm.valid.table.at(b)),
            Wasm.valid.addr(Wasm.valid.addr.min(Wasm.valid.table.at(a), Wasm.valid.table.at(b)))], []})
    case _ _:
      None{}

# table.init x e (spec 3.4.4): from the segment's elements of the type et
def Wasm.valid.table_init.of(
  +canon: List<&2, U32>, x: Maybe<&2, Sx.Wasm.Tabletype>, et: Maybe<&2, Sx.Wasm.Valtype>
) -> Maybe<&2, Sx.Wasm.Functype>:
  match x et:
    case Some{+tt} Some{t}:
      Wasm.valid.when(Sx.Wasm.Functype, Wasm.valid.is_sub(canon, t, Wasm.valid.table.rt(tt)),
        Sx.Wasm.Functype{[Wasm.valid.addr(Wasm.valid.table.at(tt)), Wasm.valid.i32(), Wasm.valid.i32()], []})
    case _ _:
      None{}

# memory.copy x y (spec 3.4.5)
def Wasm.valid.memory_copy.of(x: Maybe<&2, Sx.Wasm.Addrtype>, y: Maybe<&2, Sx.Wasm.Addrtype>) -> Maybe<&2, Sx.Wasm.Functype>:
  match x y:
    case Some{+a} Some{+b}:
      Some{Sx.Wasm.Functype{[Wasm.valid.addr(a), Wasm.valid.addr(b), Wasm.valid.addr(Wasm.valid.addr.min(a, b))], []}}
    case _ _:
      None{}

# Instructions
# ------------

def Wasm.valid.global_get.of(g: Maybe<&2, Sx.Wasm.Globaltype>) -> Maybe<&2, Sx.Wasm.Functype>:
  match g:
    case Some{Sx.Wasm.Globaltype{_, t}}:
      Some{Sx.Wasm.Functype{[], [t]}}
    case None{}:
      None{}

def Wasm.valid.global_set.of(g: Maybe<&2, Sx.Wasm.Globaltype>) -> Maybe<&2, Sx.Wasm.Functype>:
  match g:
    case Some{Sx.Wasm.Globaltype{True{}, t}}:
      Some{Sx.Wasm.Functype{[t], []}}
    case _:
      None{}

# ref.func x (spec 3.4.6): a non-null reference to the type of the function
# x, which refs must hold
def Wasm.valid.ref_func.of(ok: Bool, x: Maybe<&2, U32>) -> Maybe<&2, Sx.Wasm.Functype>:
  match ok x:
    case True{} Some{y}:
      Some{Sx.Wasm.Functype{[], [Sx.Wasm.Valtype.ref{False{}, Sx.Wasm.Heaptype.idx{y}}]}}
    case _ _:
      None{}

# ft, with a reference to the function type x on top of its parameters
# (call_ref, spec 3.4.2)
def Wasm.valid.call_ref.of(+x: U32, ft: Maybe<&2, Sx.Wasm.Functype>) -> Maybe<&2, Sx.Wasm.Functype>:
  match ft:
    case Some{Sx.Wasm.Functype{ps, rs}}:
      Some{Sx.Wasm.Functype{
        List.append(&2, Sx.Wasm.Valtype, ps, [Sx.Wasm.Valtype.ref{True{}, Sx.Wasm.Heaptype.idx{x}}]), rs}}
    case None{}:
      None{}

# ft, with an address of the table tt on top of its parameters, when tt holds
# functions (call_indirect, spec 3.4.2)
def Wasm.valid.call_indirect.of(
  +canon: List<&2, U32>, tt: Maybe<&2, Sx.Wasm.Tabletype>, ft: Maybe<&2, Sx.Wasm.Functype>
) -> Maybe<&2, Sx.Wasm.Functype>:
  match tt ft:
    case Some{+tt} Some{Sx.Wasm.Functype{ps, rs}}:
      Wasm.valid.when(Sx.Wasm.Functype,
        Wasm.valid.is_sub(canon, Wasm.valid.table.rt(tt), Sx.Wasm.Valtype.ref{True{}, Sx.Wasm.Heaptype.func{}}),
        Sx.Wasm.Functype{List.append(&2, Sx.Wasm.Valtype, ps, [Wasm.valid.addr(Wasm.valid.table.at(tt))]), rs})
    case _ _:
      None{}

# the type of the instruction i (spec 3.4) in c, when it depends on c only;
# None when it is invalid, or of another kind (Wasm.valid.step)
def Wasm.valid.type(+c: Wasm.Ctx, i: Sx.Wasm.Instr) -> Maybe<&2, Sx.Wasm.Functype>:
  match i:
    case Sx.Wasm.Instr.const{v}:
      Wasm.valid.const(v)
    case Sx.Wasm.Instr.unop{+t, op}:
      Wasm.valid.when(Sx.Wasm.Functype, Wasm.valid.is_unop(t, op), Wasm.valid.op(1n, t, t))
    case Sx.Wasm.Instr.binop{+t, op}:
      Wasm.valid.when(Sx.Wasm.Functype, Wasm.valid.is_binop(Wasm.valid.num.is_int(t), op), Wasm.valid.op(2n, t, t))
    case Sx.Wasm.Instr.eqz{+t}:
      Wasm.valid.when(Sx.Wasm.Functype, Wasm.valid.num.is_int(t), Wasm.valid.op(1n, t, Sx.Wasm.Numtype.i32{}))
    case Sx.Wasm.Instr.relop{+t, op}:
      Wasm.valid.when(Sx.Wasm.Functype, Wasm.valid.is_relop(Wasm.valid.num.is_int(t), op),
        Wasm.valid.op(2n, t, Sx.Wasm.Numtype.i32{}))
    case Sx.Wasm.Instr.cvtop{+to, op, +from}:
      Wasm.valid.when(Sx.Wasm.Functype, Wasm.valid.is_cvtop(to, op, from), Wasm.valid.op(1n, from, to))
    case Sx.Wasm.Instr.vec{op}:
      Wasm.valid.vec(op)
    case Sx.Wasm.Instr.ref_null{+ht}:
      Wasm.valid.when(Sx.Wasm.Functype, Wasm.valid.is_heap_ok(Wasm.Ctx.ntypes(c), ht),
        Sx.Wasm.Functype{[], [Sx.Wasm.Valtype.ref{True{}, ht}]})
    case Sx.Wasm.Instr.ref_func{+x}:
      Wasm.valid.ref_func.of(List.contains(~U32, ~U32.is_eq, Wasm.Ctx.refs(c), x), Wasm.at(U32, Wasm.Ctx.funcs(c), x))
    case Sx.Wasm.Instr.nop{}:
      Some{Sx.Wasm.Functype{[], []}}
    case Sx.Wasm.Instr.select{Some{+t}}:
      Wasm.valid.when(Sx.Wasm.Functype, Wasm.valid.is_val_ok(Wasm.Ctx.ntypes(c), t),
        Sx.Wasm.Functype{[t, t, Wasm.valid.i32()], [t]})
    case Sx.Wasm.Instr.global_get{x}:
      Wasm.valid.global_get.of(Wasm.valid.global(c, x))
    case Sx.Wasm.Instr.global_set{x}:
      Wasm.valid.global_set.of(Wasm.valid.global(c, x))
    case Sx.Wasm.Instr.table_get{x}:
      Wasm.valid.table.op(c, x, at => rt => Sx.Wasm.Functype{[at], [rt]})
    case Sx.Wasm.Instr.table_set{x}:
      Wasm.valid.table.op(c, x, at => rt => Sx.Wasm.Functype{[at, rt], []})
    case Sx.Wasm.Instr.table_size{x}:
      Wasm.valid.table.op(c, x, at => rt => Sx.Wasm.Functype{[], [at]})
    case Sx.Wasm.Instr.table_grow{x}:
      Wasm.valid.table.op(c, x, +at => rt => Sx.Wasm.Functype{[rt, at], [at]})
    case Sx.Wasm.Instr.table_fill{x}:
      Wasm.valid.table.op(c, x, +at => rt => Sx.Wasm.Functype{[at, rt, at], []})
    case Sx.Wasm.Instr.table_copy{x, y}:
      Wasm.valid.table_copy.of(Wasm.Ctx.canon(c), Wasm.valid.table(c, x), Wasm.valid.table(c, y))
    case Sx.Wasm.Instr.table_init{x, e}:
      Wasm.valid.table_init.of(Wasm.Ctx.canon(c), Wasm.valid.table(c, x), Wasm.at(Sx.Wasm.Valtype, Wasm.Ctx.elems(c), e))
    case Sx.Wasm.Instr.elem_drop{e}:
      Wasm.valid.when(Sx.Wasm.Functype, Maybe.is_some(&2, Sx.Wasm.Valtype, Wasm.at(Sx.Wasm.Valtype, Wasm.Ctx.elems(c), e)),
        Sx.Wasm.Functype{[], []})
    case Sx.Wasm.Instr.load{+t, pack, ma}:
      Wasm.valid.memop(c, ma, Wasm.valid.pack(t, Wasm.valid.pack.bits(pack)),
        at => Sx.Wasm.Functype{[at], [Sx.Wasm.Valtype.num{t}]})
    case Sx.Wasm.Instr.store{+t, bits, ma}:
      Wasm.valid.memop(c, ma, Wasm.valid.pack(t, bits), at => Sx.Wasm.Functype{[at, Sx.Wasm.Valtype.num{t}], []})
    case Sx.Wasm.Instr.vload{how, ma}:
      Wasm.valid.memop(c, ma, Wasm.valid.vload(how), at => Sx.Wasm.Functype{[at], [Wasm.valid.v128()]})
    case Sx.Wasm.Instr.vload_lane{bits, ma, lane}:
      Wasm.valid.memop(c, ma, Wasm.valid.lane(bits, lane),
        at => Sx.Wasm.Functype{[at, Wasm.valid.v128()], [Wasm.valid.v128()]})
    case Sx.Wasm.Instr.vstore{ma}:
      Wasm.valid.memop(c, ma, Some{128n}, at => Sx.Wasm.Functype{[at, Wasm.valid.v128()], []})
    case Sx.Wasm.Instr.vstore_lane{bits, ma, lane}:
      Wasm.valid.memop(c, ma, Wasm.valid.lane(bits, lane), at => Sx.Wasm.Functype{[at, Wasm.valid.v128()], []})
    case Sx.Wasm.Instr.memory_size{x}:
      Wasm.valid.mem.op(c, x, at => Sx.Wasm.Functype{[], [at]})
    case Sx.Wasm.Instr.memory_grow{x}:
      Wasm.valid.mem.op(c, x, +at => Sx.Wasm.Functype{[at], [at]})
    case Sx.Wasm.Instr.memory_fill{x}:
      Wasm.valid.mem.op(c, x, +at => Sx.Wasm.Functype{[at, Wasm.valid.i32(), at], []})
    case Sx.Wasm.Instr.memory_copy{x, y}:
      Wasm.valid.memory_copy.of(Wasm.valid.mem(c, x), Wasm.valid.mem(c, y))
    case Sx.Wasm.Instr.memory_init{x, d}:
      Maybe.bind(&2, Sx.Wasm.Functype, Sx.Wasm.Functype,
        Wasm.valid.mem.op(c, x, at => Sx.Wasm.Functype{[at, Wasm.valid.i32(), Wasm.valid.i32()], []}),
        ft => Wasm.valid.when(Sx.Wasm.Functype, U32.is_lt(d, Wasm.Ctx.datas(c)), ft))
    case Sx.Wasm.Instr.data_drop{d}:
      Wasm.valid.when(Sx.Wasm.Functype, U32.is_lt(d, Wasm.Ctx.datas(c)), Sx.Wasm.Functype{[], []})
    case Sx.Wasm.Instr.call{x}:
      Wasm.valid.func(c, x)
    case Sx.Wasm.Instr.call_ref{+x}:
      Wasm.valid.call_ref.of(x, Wasm.valid.functype(c, x))
    case Sx.Wasm.Instr.call_indirect{t, x}:
      Wasm.valid.call_indirect.of(Wasm.Ctx.canon(c), Wasm.valid.table(c, t), Wasm.valid.functype(c, x))
    case _:
      None{}

# the stack s after an instruction of the type ft (spec 3.4): its operands
# leave, its results come
def Wasm.valid.apply(+c: Wasm.Ctx, ft: Maybe<&2, Sx.Wasm.Functype>, s: Wasm.Stack) -> Maybe<&2, Wasm.Stack>:
  match ft:
    case None{}:
      None{}
    case Some{Sx.Wasm.Functype{ps, rs}}:
      Maybe.map(&2, Wasm.Stack, Wasm.Stack, b => Wasm.valid.pushes(rs, b), Wasm.valid.pops(c, s, ps))

# the type that select without a type gives to its operands of the types a
# and b (the validation algorithm): both numbers, or both vectors, the same
def Wasm.valid.select.type(a: Wasm.Operand, b: Wasm.Operand) -> Maybe<&2, Wasm.Operand>:
  match a b:
    case Wasm.Operand.any{} Wasm.Operand.any{}:
      Some{Wasm.Operand.any{}}
    case Wasm.Operand.any{} Wasm.Operand.val{+t}:
      Wasm.valid.when(Wasm.Operand, Bool.not(Wasm.valid.is_ref(t)), Wasm.Operand.val{t})
    case Wasm.Operand.val{+t} Wasm.Operand.any{}:
      Wasm.valid.when(Wasm.Operand, Bool.not(Wasm.valid.is_ref(t)), Wasm.Operand.val{t})
    case Wasm.Operand.val{+t} Wasm.Operand.val{u}:
      Wasm.valid.when(Wasm.Operand, Bool.not(Wasm.valid.is_ref(t)) && Wasm.valid.is_sub([], t, u), Wasm.Operand.val{t})
    case _ _:
      None{}

def Wasm.valid.select.done(o: Maybe<&2, Wasm.Operand>, s: Maybe<&2, Wasm.Stack>) -> Maybe<&2, Wasm.Stack>:
  match o s:
    case Some{o} Some{s}:
      Some{Wasm.valid.push(s, o)}
    case _ _:
      None{}

def Wasm.valid.select.of(+a: Wasm.Operand, +s: Wasm.Stack) -> Maybe<&2, Wasm.Stack>:
  Maybe.bind(&2, Wasm.Stack, Wasm.Stack, Wasm.valid.drop(s),
    +b => Wasm.valid.select.done(Wasm.valid.select.type(a, Wasm.valid.top(b)), Wasm.valid.drop(b)))

# select without a type (spec 3.4.1): of two numbers or two vectors of the
# same type, under the condition
def Wasm.valid.select(+c: Wasm.Ctx, s: Wasm.Stack) -> Maybe<&2, Wasm.Stack>:
  Maybe.bind(&2, Wasm.Stack, Wasm.Stack, Wasm.valid.pop(Wasm.Ctx.canon(c), s, Wasm.valid.i32()),
    +b => Wasm.valid.select.of(Wasm.valid.top(b), b))

# the operand o is a reference
def Wasm.valid.is_ref_operand(o: Wasm.Operand) -> Bool:
  match o:
    case Wasm.Operand.val{t}:
      Wasm.valid.is_ref(t)
    case _:
      True{}

# the type of a reference operand o, but non-null
def Wasm.valid.non_null(o: Wasm.Operand) -> Wasm.Operand:
  match o:
    case Wasm.Operand.val{Sx.Wasm.Valtype.ref{_, ht}}:
      Wasm.Operand.val{Sx.Wasm.Valtype.ref{False{}, ht}}
    case _:
      Wasm.Operand.ref{}

def Wasm.valid.ref_op.of(+o: Wasm.Operand, m: Maybe<&2, Wasm.Stack>, f: Wasm.Operand -> Wasm.Operand) -> Maybe<&2, Wasm.Stack>:
  match m:
    case None{}:
      None{}
    case Some{b}:
      Wasm.valid.when(Wasm.Stack, Wasm.valid.is_ref_operand(o), Wasm.valid.push(b, f(o)))

# s with its top operand, a reference o, replaced by f(o) (ref.is_null and
# ref.as_non_null, spec 3.4.6)
def Wasm.valid.ref_op(+s: Wasm.Stack, f: Wasm.Operand -> Wasm.Operand) -> Maybe<&2, Wasm.Stack>:
  Wasm.valid.ref_op.of(Wasm.valid.top(s), Wasm.valid.drop(s), f)

def Wasm.valid.local_get.of(l: Maybe<&2, Wasm.Local>, s: Wasm.Stack) -> Maybe<&2, Wasm.Stack>:
  match l:
    case Some{Wasm.Local{set, t}}:
      Wasm.valid.when(Wasm.Stack, set, Wasm.valid.push(s, Wasm.Operand.val{t}))
    case None{}:
      None{}

# local.get x (spec 3.4.3): of a local that is set
def Wasm.valid.local_get(+s: Wasm.Stack, x: U32) -> Maybe<&2, Wasm.Stack>:
  Wasm.valid.local_get.of(Wasm.valid.local(s, x), s)

def Wasm.valid.local_set.of(+c: Wasm.Ctx, l: Maybe<&2, Wasm.Local>, s: Wasm.Stack, +x: U32, tee: Bool) -> Maybe<&2, Wasm.Stack>:
  match l:
    case Some{Wasm.Local{_, +t}}:
      Maybe.map(&2, Wasm.Stack, Wasm.Stack,
        b => Wasm.valid.set(Wasm.valid.pushes(Bool.pick(List<&2, Sx.Wasm.Valtype>, tee, [t], []), b), x, t),
        Wasm.valid.pop(Wasm.Ctx.canon(c), s, t))
    case None{}:
      None{}

# local.set x and, with tee, local.tee x (spec 3.4.3): they set the local
def Wasm.valid.local_set(+c: Wasm.Ctx, +s: Wasm.Stack, +x: U32, tee: Bool) -> Maybe<&2, Wasm.Stack>:
  Wasm.valid.local_set.of(c, Wasm.valid.local(s, x), s, x, tee)

# br l (spec 3.4.2): it takes the label's values, and the rest of its block
# is unreachable
def Wasm.valid.br(+c: Wasm.Ctx, l: Maybe<&2, List<&2, Sx.Wasm.Valtype>>, s: Wasm.Stack) -> Maybe<&2, Wasm.Stack>:
  match l:
    case None{}:
      None{}
    case Some{ts}:
      Maybe.map(&2, Wasm.Stack, Wasm.Stack, b => Wasm.valid.unreachable(b), Wasm.valid.pops(c, s, ts))

# br_if l (spec 3.4.2): it takes the label's values and the condition, and
# leaves the values, of the label's types
def Wasm.valid.br_if(+c: Wasm.Ctx, l: Maybe<&2, List<&2, Sx.Wasm.Valtype>>, s: Wasm.Stack) -> Maybe<&2, Wasm.Stack>:
  match l:
    case None{}:
      None{}
    case Some{+ts}:
      Wasm.valid.apply(c, Some{Sx.Wasm.Functype{List.append(&2, Sx.Wasm.Valtype, ts, [Wasm.valid.i32()]), ts}}, s)

def Wasm.valid.is_br_label(+c: Wasm.Ctx, +n: Nat, s: Wasm.Stack, l: Maybe<&2, List<&2, Sx.Wasm.Valtype>>) -> Bool:
  match l:
    case None{}:
      False{}
    case Some{+ts}:
      Nat.is_eq(List.length(&2, Sx.Wasm.Valtype, ts), n) && Maybe.is_some(&2, Wasm.Stack, Wasm.valid.pops(c, s, ts))

# each label of ls takes n values, which s has on top
def Wasm.valid.is_br_labels(ls: List<&2, U32>, +c: Wasm.Ctx, +n: Nat, +s: Wasm.Stack) -> Bool:
  match ls:
    case Nil{}:
      True{}
    case Con{l, rest}:
      Wasm.valid.is_br_label(c, n, s, Wasm.valid.label(c, l)) && Wasm.valid.is_br_labels(rest, c, n, s)

# br_table ls d (spec 3.4.2): each label of ls takes as many values as d,
# from the stack under the index
def Wasm.valid.br_table(
  +c: Wasm.Ctx, ls: List<&2, U32>, d: Maybe<&2, List<&2, Sx.Wasm.Valtype>>, s: Wasm.Stack
) -> Maybe<&2, Wasm.Stack>:
  match d:
    case None{}:
      None{}
    case Some{+ts}:
      Maybe.bind(&2, Wasm.Stack, Wasm.Stack, Wasm.valid.pop(Wasm.Ctx.canon(c), s, Wasm.valid.i32()),
        +b => Wasm.valid.if(Wasm.valid.is_br_labels(ls, c, List.length(&2, Sx.Wasm.Valtype, ts), b),
          u => Wasm.valid.br(c, Some{ts}, b)))

# br_on_null l (spec 3.4.2): it takes the label's values and a reference,
# and leaves them, the reference non-null
def Wasm.valid.br_on_null(+c: Wasm.Ctx, l: Maybe<&2, List<&2, Sx.Wasm.Valtype>>, +s: Wasm.Stack) -> Maybe<&2, Wasm.Stack>:
  match l:
    case None{}:
      None{}
    case Some{+ts}:
      Maybe.bind(&2, Wasm.Stack, Wasm.Stack, Wasm.valid.drop(s),
        b => Wasm.valid.ref_op.of(Wasm.valid.top(s), Wasm.valid.apply(c, Some{Sx.Wasm.Functype{ts, ts}}, b),
          o => Wasm.valid.non_null(o)))

def Wasm.valid.br_on_non_null.of(+c: Wasm.Ctx, rts: List<&2, Sx.Wasm.Valtype>, s: Wasm.Stack) -> Maybe<&2, Wasm.Stack>:
  match rts:
    case Con{Sx.Wasm.Valtype.ref{_, ht}, rest}:
      +ts = List.reverse(&2, Sx.Wasm.Valtype, rest)
      Maybe.bind(&2, Wasm.Stack, Wasm.Stack, Wasm.valid.pop(Wasm.Ctx.canon(c), s, Sx.Wasm.Valtype.ref{True{}, ht}),
        b => Wasm.valid.apply(c, Some{Sx.Wasm.Functype{ts, ts}}, b))
    case _:
      None{}

# br_on_non_null l (spec 3.4.2): the label takes values, then a reference;
# it takes those values and a nullable such reference, and leaves the values
def Wasm.valid.br_on_non_null(+c: Wasm.Ctx, l: Maybe<&2, List<&2, Sx.Wasm.Valtype>>, s: Wasm.Stack) -> Maybe<&2, Wasm.Stack>:
  match l:
    case None{}:
      None{}
    case Some{ts}:
      Wasm.valid.br_on_non_null.of(c, List.reverse(&2, Sx.Wasm.Valtype, ts), s)

# return_call, return_call_ref and return_call_indirect of the type ft
# (spec 3.4.2): the callee's results match the function's, and the rest of
# the block is unreachable
def Wasm.valid.return_call(+c: Wasm.Ctx, ft: Maybe<&2, Sx.Wasm.Functype>, s: Wasm.Stack) -> Maybe<&2, Wasm.Stack>:
  match ft:
    case None{}:
      None{}
    case Some{Sx.Wasm.Functype{ps, rs}}:
      Wasm.valid.if(Wasm.valid.is_subs(Wasm.Ctx.canon(c), rs, Wasm.Ctx.ret(c)), u => Wasm.valid.br(c, Some{ps}, s))

# throw x of the tag's type ft (spec 3.4.2): it takes the tag's values
def Wasm.valid.throw(+c: Wasm.Ctx, ft: Maybe<&2, Sx.Wasm.Functype>, s: Wasm.Stack) -> Maybe<&2, Wasm.Stack>:
  match ft:
    case None{}:
      None{}
    case Some{Sx.Wasm.Functype{ps, _}}:
      Wasm.valid.br(c, Some{ps}, s)

# the instruction i, but a structured one (spec 3.4), from the stack s
def Wasm.valid.step(+c: Wasm.Ctx, +i: Sx.Wasm.Instr, +s: Wasm.Stack) -> Maybe<&2, Wasm.Stack>:
  match i:
    case Sx.Wasm.Instr.unreachable{}:
      Some{Wasm.valid.unreachable(s)}
    case Sx.Wasm.Instr.drop{}:
      Wasm.valid.drop(s)
    case Sx.Wasm.Instr.select{None{}}:
      Wasm.valid.select(c, s)
    case Sx.Wasm.Instr.ref_is_null{}:
      Wasm.valid.ref_op(s, o => Wasm.Operand.val{Wasm.valid.i32()})
    case Sx.Wasm.Instr.ref_as_non_null{}:
      Wasm.valid.ref_op(s, o => Wasm.valid.non_null(o))
    case Sx.Wasm.Instr.local_get{x}:
      Wasm.valid.local_get(s, x)
    case Sx.Wasm.Instr.local_set{x}:
      Wasm.valid.local_set(c, s, x, False{})
    case Sx.Wasm.Instr.local_tee{x}:
      Wasm.valid.local_set(c, s, x, True{})
    case Sx.Wasm.Instr.br{l}:
      Wasm.valid.br(c, Wasm.valid.label(c, l), s)
    case Sx.Wasm.Instr.br_if{l}:
      Wasm.valid.br_if(c, Wasm.valid.label(c, l), s)
    case Sx.Wasm.Instr.br_table{ls, d}:
      Wasm.valid.br_table(c, ls, Wasm.valid.label(c, d), s)
    case Sx.Wasm.Instr.br_on_null{l}:
      Wasm.valid.br_on_null(c, Wasm.valid.label(c, l), s)
    case Sx.Wasm.Instr.br_on_non_null{l}:
      Wasm.valid.br_on_non_null(c, Wasm.valid.label(c, l), s)
    case Sx.Wasm.Instr.return{}:
      Wasm.valid.br(c, Some{Wasm.Ctx.ret(c)}, s)
    case Sx.Wasm.Instr.return_call{x}:
      Wasm.valid.return_call(c, Wasm.valid.type(c, Sx.Wasm.Instr.call{x}), s)
    case Sx.Wasm.Instr.return_call_ref{x}:
      Wasm.valid.return_call(c, Wasm.valid.type(c, Sx.Wasm.Instr.call_ref{x}), s)
    case Sx.Wasm.Instr.return_call_indirect{t, x}:
      Wasm.valid.return_call(c, Wasm.valid.type(c, Sx.Wasm.Instr.call_indirect{t, x}), s)
    case Sx.Wasm.Instr.throw{x}:
      Wasm.valid.throw(c, Wasm.valid.tag(c, x), s)
    case Sx.Wasm.Instr.throw_ref{}:
      Maybe.map(&2, Wasm.Stack, Wasm.Stack, b => Wasm.valid.unreachable(b),
        Wasm.valid.pop(Wasm.Ctx.canon(c), s, Sx.Wasm.Valtype.ref{True{}, Sx.Wasm.Heaptype.exn{}}))
    case _:
      Wasm.valid.apply(c, Wasm.valid.type(c, i), s)

# the function type of a block type (spec 3.2.8)
def Wasm.valid.blocktype(+c: Wasm.Ctx, bt: Sx.Wasm.Blocktype) -> Maybe<&2, Sx.Wasm.Functype>:
  match bt:
    case Sx.Wasm.Blocktype.empty{}:
      Some{Sx.Wasm.Functype{[], []}}
    case Sx.Wasm.Blocktype.value{+t}:
      Wasm.valid.when(Sx.Wasm.Functype, Wasm.valid.is_val_ok(Wasm.Ctx.ntypes(c), t),
        Sx.Wasm.Functype{[], [t]})
    case Sx.Wasm.Blocktype.index{x}:
      Wasm.valid.functype(c, x)

# a block, a loop, an if or a try_table of the type ft (spec 3.4.2), on the
# stack s, which has its parameters on top. body(c', s', rs) says that its
# instructions, in c with its label (of its parameters for a loop, else of
# its results), from s' of its parameters, end with its results rs. more
# checks the instructions after it, from s with its results in place of its
# parameters, and with the locals that it does not set.
def Wasm.valid.block(
  +c: Wasm.Ctx, ft: Maybe<&2, Sx.Wasm.Functype>, loop: Bool, s: Wasm.Stack,
  body: Wasm.Ctx -> Wasm.Stack -> List<&2, Sx.Wasm.Valtype> -> Bool, more: Wasm.Stack -> Maybe<&2, Wasm.Stack>
) -> Maybe<&2, Wasm.Stack>:
  match ft:
    case None{}:
      None{}
    case Some{Sx.Wasm.Functype{+ps, +rs}}:
      Maybe.bind(&2, Wasm.Stack, Wasm.Stack, Wasm.valid.pops(c, s, ps),
        +b => Wasm.valid.if(
          body(Wasm.Ctx.label(c, Bool.pick(List<&2, Sx.Wasm.Valtype>, loop, ps, rs)), Wasm.valid.enter(ps, b), rs),
          u => more(Wasm.valid.pushes(rs, b))))

def Wasm.valid.params(ft: Sx.Wasm.Functype) -> List<&2, Sx.Wasm.Valtype>:
  match ft:
    case Sx.Wasm.Functype{ps, _}:
      ps

# the type that a catch clause (spec 3.4.2) gives to its label: the tag's
# values, and with _ref the exception
def Wasm.valid.catch.types(+c: Wasm.Ctx, k: Sx.Wasm.Catch) -> Maybe<&2, List<&2, Sx.Wasm.Valtype>>:
  match k:
    case Sx.Wasm.Catch.tag{x, _}:
      Maybe.map(&2, Sx.Wasm.Functype, List<&2, Sx.Wasm.Valtype>, ft => Wasm.valid.params(ft), Wasm.valid.tag(c, x))
    case Sx.Wasm.Catch.tag_ref{x, _}:
      Maybe.map(&2, Sx.Wasm.Functype, List<&2, Sx.Wasm.Valtype>,
        ft => List.append(&2, Sx.Wasm.Valtype, Wasm.valid.params(ft), [Wasm.valid.exnref()]), Wasm.valid.tag(c, x))
    case Sx.Wasm.Catch.all{_}:
      Some{[]}
    case Sx.Wasm.Catch.all_ref{_}:
      Some{[Wasm.valid.exnref()]}

def Wasm.valid.catch.label(k: Sx.Wasm.Catch) -> U32:
  match k:
    case Sx.Wasm.Catch.tag{_, l}:
      l
    case Sx.Wasm.Catch.tag_ref{_, l}:
      l
    case Sx.Wasm.Catch.all{l}:
      l
    case Sx.Wasm.Catch.all_ref{l}:
      l

def Wasm.valid.is_catch.of(
  +canon: List<&2, U32>, ts: Maybe<&2, List<&2, Sx.Wasm.Valtype>>, l: Maybe<&2, List<&2, Sx.Wasm.Valtype>>
) -> Bool:
  match ts l:
    case Some{ts} Some{ls}:
      Wasm.valid.is_subs(canon, ts, ls)
    case _ _:
      False{}

# the catch clauses of a try_table (spec 3.4.2): each gives what its label
# takes, of the labels around the try_table
def Wasm.valid.is_catches(ks: List<&2, Sx.Wasm.Catch>, +c: Wasm.Ctx) -> Bool:
  match ks:
    case Nil{}:
      True{}
    case Con{+k, rest}:
      Wasm.valid.is_catch.of(Wasm.Ctx.canon(c), Wasm.valid.catch.types(c, k), Wasm.valid.label(c, Wasm.valid.catch.label(k))) &&
        Wasm.valid.is_catches(rest, c)

# the instructions xs (spec 3.4.12), in the context c, from the stack s:
# the stack at their end, or None when they are invalid
def Wasm.valid.go(xs: List<&2, Sx.Wasm.Instr>, +c: Wasm.Ctx, +s: Wasm.Stack) -> Maybe<&2, Wasm.Stack>:
  match xs:
    case Nil{}:
      Some{s}
    case Con{Sx.Wasm.Instr.block{bt, body}, rest}:
      Wasm.valid.block(c, Wasm.valid.blocktype(c, bt), False{}, s,
        +d => b => rs => Wasm.valid.is_end(d, Wasm.valid.go(body, d, b), rs),
        e => Wasm.valid.go(rest, c, e))
    case Con{Sx.Wasm.Instr.loop{bt, body}, rest}:
      Wasm.valid.block(c, Wasm.valid.blocktype(c, bt), True{}, s,
        +d => b => rs => Wasm.valid.is_end(d, Wasm.valid.go(body, d, b), rs),
        e => Wasm.valid.go(rest, c, e))
    case Con{Sx.Wasm.Instr.if{bt, then, else}, rest}:
      Maybe.bind(&2, Wasm.Stack, Wasm.Stack, Wasm.valid.pop(Wasm.Ctx.canon(c), s, Wasm.valid.i32()),
        a => Wasm.valid.block(c, Wasm.valid.blocktype(c, bt), False{}, a,
          +d => +b => +rs =>
            Wasm.valid.is_end(d, Wasm.valid.go(then, d, b), rs) && Wasm.valid.is_end(d, Wasm.valid.go(else, d, b), rs),
          e => Wasm.valid.go(rest, c, e)))
    case Con{Sx.Wasm.Instr.try_table{bt, catches, body}, rest}:
      Wasm.valid.if(Wasm.valid.is_catches(catches, c),
        u => Wasm.valid.block(c, Wasm.valid.blocktype(c, bt), False{}, s,
          +d => b => rs => Wasm.valid.is_end(d, Wasm.valid.go(body, d, b), rs),
          e => Wasm.valid.go(rest, c, e)))
    case Con{i, rest}:
      Maybe.bind(&2, Wasm.Stack, Wasm.Stack, Wasm.valid.step(c, i, s), e => Wasm.valid.go(rest, c, e))

# Constant expressions
# --------------------

def Wasm.valid.is_const.global(g: Maybe<&2, Sx.Wasm.Globaltype>) -> Bool:
  match g:
    case Some{Sx.Wasm.Globaltype{False{}, _}}:
      True{}
    case _:
      False{}

def Wasm.valid.is_const.binop(op: Sx.Wasm.Binop) -> Bool:
  match op:
    case Sx.Wasm.Binop.add{}:
      True{}
    case Sx.Wasm.Binop.sub{}:
      True{}
    case Sx.Wasm.Binop.mul{}:
      True{}
    case _:
      False{}

# a constant instruction (spec 3.4.13): t.const, ref.null, ref.func,
# global.get of an immutable global, and add, sub and mul of integers
def Wasm.valid.is_const(+c: Wasm.Ctx, i: Sx.Wasm.Instr) -> Bool:
  match i:
    case Sx.Wasm.Instr.const{_}:
      True{}
    case Sx.Wasm.Instr.ref_null{_}:
      True{}
    case Sx.Wasm.Instr.ref_func{_}:
      True{}
    case Sx.Wasm.Instr.global_get{x}:
      Wasm.valid.is_const.global(Wasm.valid.global(c, x))
    case Sx.Wasm.Instr.binop{t, op}:
      Wasm.valid.num.is_int(t) && Wasm.valid.is_const.binop(op)
    case _:
      False{}

def Wasm.valid.is_consts(e: List<&2, Sx.Wasm.Instr>, +c: Wasm.Ctx) -> Bool:
  match e:
    case Nil{}:
      True{}
    case Con{i, rest}:
      Wasm.valid.is_const(c, i) && Wasm.valid.is_consts(rest, c)

# a constant expression of the type t (spec 3.4.13)
def Wasm.valid.is_expr(+c: Wasm.Ctx, +e: List<&2, Sx.Wasm.Instr>, t: Sx.Wasm.Valtype) -> Bool:
  Wasm.valid.is_consts(e, c) && Wasm.valid.is_end(c, Wasm.valid.go(e, c, Wasm.Stack{[], False{}, []}), [t])

# Modules
# -------

# the types (spec 3.5.1): each of the types up to itself, from index i
def Wasm.valid.is_types(ts: List<&2, Sx.Wasm.Functype>, +i: U32) -> Bool:
  match ts:
    case Nil{}:
      True{}
    case Con{Sx.Wasm.Functype{ps, rs}, rest}:
      +n = U32.inc(i)
      Wasm.valid.is_vals_ok(n, ps) && Wasm.valid.is_vals_ok(n, rs) && Wasm.valid.is_types(rest, n)

def Wasm.valid.is_tag(ft: Maybe<&2, Sx.Wasm.Functype>) -> Bool:
  match ft:
    case Some{Sx.Wasm.Functype{_, Nil{}}}:
      True{}
    case _:
      False{}

# the tags (spec 3.5.2): function types of no results
def Wasm.valid.is_tags(xs: List<&2, U32>, +c: Wasm.Ctx) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{x, rest}:
      Wasm.valid.is_tag(Wasm.valid.functype(c, x)) && Wasm.valid.is_tags(rest, c)

def Wasm.valid.is_global(+c: Wasm.Ctx, gs: List<&2, Sx.Wasm.Globaltype>, gt: Sx.Wasm.Globaltype, init: List<&2, Sx.Wasm.Instr>) -> Bool:
  match gt:
    case Sx.Wasm.Globaltype{_, +t}:
      Wasm.valid.is_val_ok(Wasm.Ctx.ntypes(c), t) &&
        Wasm.valid.is_expr(Wasm.Ctx.with_globals(c, gs), init, t)

# the globals (spec 3.5.3), each initializer in the scope before its declaration
def Wasm.valid.globals.rev(xs: List<&2, Sx.Wasm.Global>, +c: Wasm.Ctx, +rev: List<&2, Sx.Wasm.Globaltype>, +n: U32) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{Sx.Wasm.Global{+gt, init}, rest}:
      Wasm.valid.is_global(c, rev, gt, Sx.Wasm.Global.reindex(init, n)) &&
        Wasm.valid.globals.rev(rest, c, Con{gt, rev}, U32.inc(n))

def Wasm.valid.is_globals(xs: List<&2, Sx.Wasm.Global>, c: Wasm.Ctx, +gs: List<&2, Sx.Wasm.Globaltype>) -> Bool:
  Wasm.valid.globals.rev(xs, c, List.reverse(&2, Sx.Wasm.Globaltype, gs), U32.from_nat(List.length(&2, Sx.Wasm.Globaltype, gs)))

# limits (spec 3.2.12) within k: min <= k, and min <= max <= k
def Wasm.valid.is_limits(l: Sx.Wasm.Limits, +k: Word(64n)) -> Bool:
  match l:
    case Sx.Wasm.Limits{+min, None{}}:
      Wasm.valid.is_le64(min, k)
    case Sx.Wasm.Limits{+min, Some{+max}}:
      Wasm.valid.is_le64(min, max) && Wasm.valid.is_le64(max, k)

# a memory type (spec 3.2.15): at most 2^16 pages of 32-bit addresses, 2^48
# of 64-bit ones
def Wasm.valid.is_mem(mt: Sx.Wasm.Memtype) -> Bool:
  match mt:
    case Sx.Wasm.Memtype{Sx.Wasm.Addrtype.i32{}, l}:
      Wasm.valid.is_limits(l, Wasm.valid.bit(64n, 16n))
    case Sx.Wasm.Memtype{Sx.Wasm.Addrtype.i64{}, l}:
      Wasm.valid.is_limits(l, Wasm.valid.bit(64n, 48n))

def Wasm.valid.is_mems(ms: List<&2, Sx.Wasm.Memtype>) -> Bool:
  match ms:
    case Nil{}:
      True{}
    case Con{m, rest}:
      Wasm.valid.is_mem(m) && Wasm.valid.is_mems(rest)

# a table type of the first n types (spec 3.2.16): at most 2^32 - 1
# elements of 32-bit addresses, 2^64 - 1 of 64-bit ones
def Wasm.valid.is_tabletype(+n: U32, tt: Sx.Wasm.Tabletype) -> Bool:
  match tt:
    case Sx.Wasm.Tabletype{Sx.Wasm.Addrtype.i32{}, l, _, ht}:
      Wasm.valid.is_limits(l, Word.sub(64n, Wasm.valid.bit(64n, 32n), Wasm.valid.bit(64n, 0n))) &&
        Wasm.valid.is_heap_ok(n, ht)
    case Sx.Wasm.Tabletype{Sx.Wasm.Addrtype.i64{}, l, _, ht}:
      Wasm.valid.is_limits(l, Word.not(64n, Word.zero(64n))) && Wasm.valid.is_heap_ok(n, ht)

# the tables (spec 3.5.5): each initializer of the table's elements is in c,
# which has no globals, as the module imports none
def Wasm.valid.is_tables(ts: List<&2, Sx.Wasm.Table>, +c: Wasm.Ctx) -> Bool:
  match ts:
    case Nil{}:
      True{}
    case Con{Sx.Wasm.Table{+tt, init}, rest}:
      Wasm.valid.is_tabletype(Wasm.Ctx.ntypes(c), tt) &&
        Wasm.valid.is_expr(c, init, Wasm.valid.table.rt(tt)) && Wasm.valid.is_tables(rest, c)

# the locals of the types ts, set when they are parameters, or when they
# have a default value (spec 3.5.7)
def Wasm.valid.locals(ts: List<&2, Sx.Wasm.Valtype>, +params: Bool) -> List<&2, Wasm.Local>:
  match ts:
    case Nil{}:
      Nil{}
    case Con{+t, rest}:
      Con{Wasm.Local{params || Wasm.valid.is_defaultable(t), t}, Wasm.valid.locals(rest, params)}

def Wasm.valid.is_func.of(
  +c: Wasm.Ctx, ft: Maybe<&2, Sx.Wasm.Functype>, +locals: List<&2, Sx.Wasm.Valtype>, body: List<&2, Sx.Wasm.Instr>
) -> Bool:
  match ft:
    case None{}:
      False{}
    case Some{Sx.Wasm.Functype{ps, +rs}}:
      Wasm.valid.is_vals_ok(Wasm.Ctx.ntypes(c), locals) &&
        Wasm.valid.is_end(c,
          Wasm.valid.go(body, Wasm.Ctx.func(c, rs),
            Wasm.Stack{[], False{}, List.append(&2, Wasm.Local, Wasm.valid.locals(ps, True{}), Wasm.valid.locals(locals, False{}))}),
          rs)

# the functions (spec 3.5.6): each body, from its locals, ends with its
# results
def Wasm.valid.is_funcs(fs: List<&2, Sx.Wasm.Func>, +c: Wasm.Ctx) -> Bool:
  match fs:
    case Nil{}:
      True{}
    case Con{Sx.Wasm.Func{x, locals, body}, rest}:
      Wasm.valid.is_func.of(c, Wasm.valid.functype(c, x), locals, body) && Wasm.valid.is_funcs(rest, c)

def Wasm.valid.is_data.of(+c: Wasm.Ctx, at: Maybe<&2, Sx.Wasm.Addrtype>, offset: List<&2, Sx.Wasm.Instr>) -> Bool:
  match at:
    case None{}:
      False{}
    case Some{at}:
      Wasm.valid.is_expr(c, offset, Wasm.valid.addr(at))

# the data segments (spec 3.5.8): passive, or active in a memory at an
# offset of its address type
def Wasm.valid.is_datas(ds: List<&2, Sx.Wasm.Data>, +c: Wasm.Ctx) -> Bool:
  match ds:
    case Nil{}:
      True{}
    case Con{Sx.Wasm.Data{_, Sx.Wasm.Mode.active{x, offset}}, rest}:
      Wasm.valid.is_data.of(c, Wasm.valid.mem(c, x), offset) && Wasm.valid.is_datas(rest, c)
    case Con{Sx.Wasm.Data{_, Sx.Wasm.Mode.passive{}}, rest}:
      Wasm.valid.is_datas(rest, c)
    case Con{Sx.Wasm.Data{_, Sx.Wasm.Mode.declarative{}}, _}:
      False{}

def Wasm.valid.is_exprs(es: List<&2, List<&2, Sx.Wasm.Instr>>, +c: Wasm.Ctx, +t: Sx.Wasm.Valtype) -> Bool:
  match es:
    case Nil{}:
      True{}
    case Con{e, rest}:
      Wasm.valid.is_expr(c, e, t) && Wasm.valid.is_exprs(rest, c, t)

def Wasm.valid.is_elem.of(+c: Wasm.Ctx, tt: Maybe<&2, Sx.Wasm.Tabletype>, t: Sx.Wasm.Valtype, offset: List<&2, Sx.Wasm.Instr>) -> Bool:
  match tt:
    case None{}:
      False{}
    case Some{+tt}:
      Wasm.valid.is_sub(Wasm.Ctx.canon(c), t, Wasm.valid.table.rt(tt)) &&
        Wasm.valid.is_expr(c, offset, Wasm.valid.addr(Wasm.valid.table.at(tt)))

def Wasm.valid.is_elem.mode(+c: Wasm.Ctx, m: Sx.Wasm.Mode, t: Sx.Wasm.Valtype) -> Bool:
  match m:
    case Sx.Wasm.Mode.active{x, offset}:
      Wasm.valid.is_elem.of(c, Wasm.valid.table(c, x), t, offset)
    case _:
      True{}

# the element segments (spec 3.5.9): elements of their reference type,
# which, when active, matches the table's
def Wasm.valid.is_elems(es: List<&2, Sx.Wasm.Elem>, +c: Wasm.Ctx) -> Bool:
  match es:
    case Nil{}:
      True{}
    case Con{Sx.Wasm.Elem{+null, +ht, init, mode}, rest}:
      Wasm.valid.is_heap_ok(Wasm.Ctx.ntypes(c), ht) &&
        Wasm.valid.is_exprs(init, c, Sx.Wasm.Valtype.ref{null, ht}) &&
        Wasm.valid.is_elem.mode(c, mode, Sx.Wasm.Valtype.ref{null, ht}) && Wasm.valid.is_elems(rest, c)

def Wasm.valid.is_start.of(ft: Maybe<&2, Sx.Wasm.Functype>) -> Bool:
  match ft:
    case Some{Sx.Wasm.Functype{Nil{}, Nil{}}}:
      True{}
    case _:
      False{}

# the start function (spec 3.5.10), of no parameters and no results
def Wasm.valid.is_start(+c: Wasm.Ctx, x: Maybe<&2, U32>) -> Bool:
  match x:
    case None{}:
      True{}
    case Some{x}:
      Wasm.valid.is_start.of(Wasm.valid.func(c, x))

# what an export names exists (spec 3.5.12)
def Wasm.valid.is_externidx(+c: Wasm.Ctx, x: Sx.Wasm.Externidx) -> Bool:
  match x:
    case Sx.Wasm.Externidx.func{x}:
      Maybe.is_some(&2, U32, Wasm.at(U32, Wasm.Ctx.funcs(c), x))
    case Sx.Wasm.Externidx.table{x}:
      Maybe.is_some(&2, Sx.Wasm.Tabletype, Wasm.valid.table(c, x))
    case Sx.Wasm.Externidx.memory{x}:
      Maybe.is_some(&2, Sx.Wasm.Addrtype, Wasm.valid.mem(c, x))
    case Sx.Wasm.Externidx.global{x}:
      Maybe.is_some(&2, Sx.Wasm.Globaltype, Wasm.valid.global(c, x))
    case Sx.Wasm.Externidx.tag{x}:
      Maybe.is_some(&2, U32, Wasm.at(U32, Wasm.Ctx.tags(c), x))

def Wasm.valid.export.name(e: Sx.Wasm.Export) -> List<&2, Word(8n)>:
  match e:
    case Sx.Wasm.Export{n, _}:
      n

# no export of es is named n
def Wasm.valid.is_new(+n: List<&2, Word(8n)>, es: List<&2, Sx.Wasm.Export>) -> Bool:
  match es:
    case Nil{}:
      True{}
    case Con{e, rest}:
      Bool.not(Sd.Name.is_eq(n, Wasm.valid.export.name(e))) && Wasm.valid.is_new(n, rest)

# the exports (spec 3.5.12): of what exists, each with its own name
def Wasm.valid.is_exports(es: List<&2, Sx.Wasm.Export>, +c: Wasm.Ctx) -> Bool:
  match es:
    case Nil{}:
      True{}
    case Con{Sx.Wasm.Export{+n, x}, +rest}:
      Wasm.valid.is_externidx(c, x) && Wasm.valid.is_new(n, rest) && Wasm.valid.is_exports(rest, c)

# the functions that an expression names by ref.func, then fs
def Wasm.valid.refs.expr(e: List<&2, Sx.Wasm.Instr>, fs: List<&2, U32>) -> List<&2, U32>:
  match e:
    case Nil{}:
      fs
    case Con{Sx.Wasm.Instr.ref_func{x}, rest}:
      Con{x, Wasm.valid.refs.expr(rest, fs)}
    case Con{_, rest}:
      Wasm.valid.refs.expr(rest, fs)

def Wasm.valid.refs.exprs(es: List<&2, List<&2, Sx.Wasm.Instr>>, fs: List<&2, U32>) -> List<&2, U32>:
  match es:
    case Nil{}:
      fs
    case Con{e, rest}:
      Wasm.valid.refs.expr(e, Wasm.valid.refs.exprs(rest, fs))

def Wasm.valid.refs.globals(gs: List<&2, Sx.Wasm.Global>, fs: List<&2, U32>) -> List<&2, U32>:
  match gs:
    case Nil{}:
      fs
    case Con{Sx.Wasm.Global{_, init}, rest}:
      Wasm.valid.refs.expr(init, Wasm.valid.refs.globals(rest, fs))

def Wasm.valid.refs.tables(ts: List<&2, Sx.Wasm.Table>, fs: List<&2, U32>) -> List<&2, U32>:
  match ts:
    case Nil{}:
      fs
    case Con{Sx.Wasm.Table{_, init}, rest}:
      Wasm.valid.refs.expr(init, Wasm.valid.refs.tables(rest, fs))

def Wasm.valid.refs.mode(m: Sx.Wasm.Mode, fs: List<&2, U32>) -> List<&2, U32>:
  match m:
    case Sx.Wasm.Mode.active{_, offset}:
      Wasm.valid.refs.expr(offset, fs)
    case _:
      fs

def Wasm.valid.refs.elems(es: List<&2, Sx.Wasm.Elem>, fs: List<&2, U32>) -> List<&2, U32>:
  match es:
    case Nil{}:
      fs
    case Con{Sx.Wasm.Elem{_, _, init, mode}, rest}:
      Wasm.valid.refs.exprs(init, Wasm.valid.refs.mode(mode, Wasm.valid.refs.elems(rest, fs)))

def Wasm.valid.refs.exports(es: List<&2, Sx.Wasm.Export>) -> List<&2, U32>:
  match es:
    case Nil{}:
      Nil{}
    case Con{Sx.Wasm.Export{_, Sx.Wasm.Externidx.func{x}}, rest}:
      Con{x, Wasm.valid.refs.exports(rest)}
    case Con{_, rest}:
      Wasm.valid.refs.exports(rest)

def Wasm.valid.funcs(fs: List<&2, Sx.Wasm.Func>) -> List<&2, U32>:
  match fs:
    case Nil{}:
      Nil{}
    case Con{Sx.Wasm.Func{x, _, _}, rest}:
      Con{x, Wasm.valid.funcs(rest)}

def Wasm.valid.tables(ts: List<&2, Sx.Wasm.Table>) -> List<&2, Sx.Wasm.Tabletype>:
  match ts:
    case Nil{}:
      Nil{}
    case Con{Sx.Wasm.Table{tt, _}, rest}:
      Con{tt, Wasm.valid.tables(rest)}

def Wasm.valid.globals(gs: List<&2, Sx.Wasm.Global>) -> List<&2, Sx.Wasm.Globaltype>:
  match gs:
    case Nil{}:
      Nil{}
    case Con{Sx.Wasm.Global{gt, _}, rest}:
      Con{gt, Wasm.valid.globals(rest)}

def Wasm.valid.elems(es: List<&2, Sx.Wasm.Elem>) -> List<&2, Sx.Wasm.Valtype>:
  match es:
    case Nil{}:
      Nil{}
    case Con{Sx.Wasm.Elem{null, ht, _, _}, rest}:
      Con{Sx.Wasm.Valtype.ref{null, ht}, Wasm.valid.elems(rest)}

# a module (spec 3.5.13), in the context c of all it defines; the
# initializers of its globals see only the globals before them, those of its
# tables none, and ref.func the functions that are named outside of
# functions (refs)
def Wasm.valid.module(m: Sx.Wasm.Module) -> Bool:
  match m:
    case Sx.Wasm.Module{+types, +funcs, +tables, +mems, +globals, +tags, +elems, +datas, start, +exports}:
      +refs = Wasm.valid.refs.globals(globals, Wasm.valid.refs.tables(tables,
        Wasm.valid.refs.elems(elems, Wasm.valid.refs.exports(exports))))
      +c = {Wasm.Ctx{
        types, Wasm.valid.canon(types, types, [], 0), Wasm.valid.funcs(funcs), Wasm.valid.tables(tables), mems,
        Wasm.valid.globals(globals), tags, Wasm.valid.elems(elems), Wasm.valid.count(Sx.Wasm.Data, datas), refs, [], []} : Wasm.Ctx}
      Wasm.valid.is_types(types, 0) && Wasm.valid.is_tags(tags, c) && Wasm.valid.is_globals(globals, c, []) &&
        Wasm.valid.is_mems(mems) && Wasm.valid.is_tables(tables, Wasm.Ctx.with_globals(c, [])) &&
        Wasm.valid.is_funcs(funcs, c) && Wasm.valid.is_datas(datas, c) && Wasm.valid.is_elems(elems, c) &&
        Wasm.valid.is_start(c, start) && Wasm.valid.is_exports(exports, c)
