import Base

# Syntax
# ======
#
# The abstract syntax of WebAssembly 3.0 (spec 2), as the model covers it:
# all of it but the types and instructions of garbage-collected data (struct,
# array, i31, casts). The binary format (decode.bend) reads it, validation
# (valid.bend) checks it, and execution (exec.bend) runs it.

# Types
# -----

# a number type (spec 2.3.1)
type Wasm.Numtype is Data:
  Wasm.Numtype.i32{}
  Wasm.Numtype.i64{}
  Wasm.Numtype.f32{}
  Wasm.Numtype.f64{}

# an address type (spec 2.3.11): of a memory or a table
type Wasm.Addrtype is Data:
  Wasm.Addrtype.i32{}
  Wasm.Addrtype.i64{}

# a heap type (spec 2.3.3): an abstract one, or the defined type of an index
type Wasm.Heaptype is Data:
  Wasm.Heaptype.func{}
  Wasm.Heaptype.nofunc{}
  Wasm.Heaptype.extern{}
  Wasm.Heaptype.noextern{}
  Wasm.Heaptype.exn{}
  Wasm.Heaptype.noexn{}
  Wasm.Heaptype.idx{x: U32}

# a value type (spec 2.3.4): a number, a vector of 128 bits, or a reference,
# which may be null
type Wasm.Valtype is Data:
  Wasm.Valtype.num{t: Wasm.Numtype}
  Wasm.Valtype.v128{}
  Wasm.Valtype.ref{null: Bool, ht: Wasm.Heaptype}

# a function type (spec 2.3.7)
type Wasm.Functype is Data:
  Wasm.Functype{params: List<&2, Wasm.Valtype>, results: List<&2, Wasm.Valtype>}

# limits (spec 2.3.10): a minimum, and a maximum if any
type Wasm.Limits is Data:
  Wasm.Limits{min: Word(64n), max: Maybe<&2, Word(64n)>}

# a memory type (spec 2.3.11), in pages of 2^16 bytes
type Wasm.Memtype is Data:
  Wasm.Memtype{at: Wasm.Addrtype, limits: Wasm.Limits}

# a table type (spec 2.3.12)
type Wasm.Tabletype is Data:
  Wasm.Tabletype{at: Wasm.Addrtype, limits: Wasm.Limits, rt_null: Bool, rt_ht: Wasm.Heaptype}

# a global type (spec 2.3.13)
type Wasm.Globaltype is Data:
  Wasm.Globaltype{mutable: Bool, t: Wasm.Valtype}

# a block type (spec 2.4.8): the type of the values that a block takes and
# gives
type Wasm.Blocktype is Data:
  Wasm.Blocktype.empty{}
  Wasm.Blocktype.value{t: Wasm.Valtype}
  Wasm.Blocktype.index{x: U32}

# Values
# ------

# a value (spec 4.2.1): the bits of a number or a vector, lowest bit first;
# or a reference: null, of a heap type, or to a function, an exception or
# an external value by its address in the store
type Wasm.Value is Data:
  Wasm.Value.i32{n: U32}
  Wasm.Value.i64{n: Word(64n)}
  Wasm.Value.f32{n: Word(32n)}
  Wasm.Value.f64{n: Word(64n)}
  Wasm.Value.v128{n: Word(128n)}
  Wasm.Value.null{ht: Wasm.Heaptype}
  Wasm.Value.func{a: U32}
  Wasm.Value.exn{a: U32}
  Wasm.Value.extern{a: U32}

# Instructions
# ------------

# a numeric unary operator (spec 2.4.1): of integers, then of floats;
# extend{8, 16 or 32} sign-extends the low bits
type Wasm.Unop is Data:
  Wasm.Unop.clz{}
  Wasm.Unop.ctz{}
  Wasm.Unop.popcnt{}
  Wasm.Unop.extend{bits: Nat}
  Wasm.Unop.abs{}
  Wasm.Unop.neg{}
  Wasm.Unop.sqrt{}
  Wasm.Unop.ceil{}
  Wasm.Unop.floor{}
  Wasm.Unop.trunc{}
  Wasm.Unop.nearest{}

# a numeric binary operator (spec 2.4.1); signed is True for _s
type Wasm.Binop is Data:
  Wasm.Binop.add{}
  Wasm.Binop.sub{}
  Wasm.Binop.mul{}
  Wasm.Binop.div{signed: Bool}
  Wasm.Binop.rem{signed: Bool}
  Wasm.Binop.and{}
  Wasm.Binop.or{}
  Wasm.Binop.xor{}
  Wasm.Binop.shl{}
  Wasm.Binop.shr{signed: Bool}
  Wasm.Binop.rotl{}
  Wasm.Binop.rotr{}
  Wasm.Binop.fdiv{}
  Wasm.Binop.min{}
  Wasm.Binop.max{}
  Wasm.Binop.copysign{}

# a numeric comparison (spec 2.4.1): of integers, signed or not, then of
# floats
type Wasm.Relop is Data:
  Wasm.Relop.eq{}
  Wasm.Relop.ne{}
  Wasm.Relop.lt{signed: Bool}
  Wasm.Relop.gt{signed: Bool}
  Wasm.Relop.le{signed: Bool}
  Wasm.Relop.ge{signed: Bool}
  Wasm.Relop.flt{}
  Wasm.Relop.fgt{}
  Wasm.Relop.fle{}
  Wasm.Relop.fge{}

# a conversion (spec 2.4.1), from the number type of the instruction's
# second type to its first
type Wasm.Cvtop is Data:
  Wasm.Cvtop.extend{signed: Bool}
  Wasm.Cvtop.wrap{}
  Wasm.Cvtop.convert{signed: Bool}
  Wasm.Cvtop.reinterpret{}
  Wasm.Cvtop.trunc{signed: Bool}
  Wasm.Cvtop.trunc_sat{signed: Bool}
  Wasm.Cvtop.promote{}
  Wasm.Cvtop.demote{}

# a lane type of a vector shape (spec 2.4.2): bits 8, 16, 32 or 64, an
# integer or a float
type Wasm.Lanetype is Data:
  Wasm.Lanetype.int{bits: Nat}
  Wasm.Lanetype.float{bits: Nat}

# a vector shape (spec 2.4.2): its lane type and its number of lanes
type Wasm.Shape is Data:
  Wasm.Shape{lt: Wasm.Lanetype, dim: Nat}

# the bits of a lane of the type lt
def Wasm.Lanetype.bits(lt: Wasm.Lanetype) -> Nat:
  match lt:
    case Wasm.Lanetype.int{bits}:
      bits
    case Wasm.Lanetype.float{bits}:
      bits

# the bits of each lane of a shape
def Wasm.Shape.bits(sh: Wasm.Shape) -> Nat:
  match sh:
    case Wasm.Shape{lt, _}:
      Wasm.Lanetype.bits(lt)

# a vector instruction (spec 2.4.2) whose operands and result are only
# vectors, numbers and lane indices: its spec name, as the shape-indexed
# families of the spec's syntax spell it (vunop, vbinop, ...), with what
# the operator needs; the executor gives each its meaning (exec.bend)
type Wasm.Vecop is Data:
  Wasm.Vecop.vvnot{}
  Wasm.Vecop.vvand{}
  Wasm.Vecop.vvandnot{}
  Wasm.Vecop.vvor{}
  Wasm.Vecop.vvxor{}
  Wasm.Vecop.vvbitselect{}
  Wasm.Vecop.vvany_true{}
  Wasm.Vecop.unop{sh: Wasm.Shape, op: Wasm.Unop}
  Wasm.Vecop.binop{sh: Wasm.Shape, op: Wasm.Binop}
  Wasm.Vecop.add_sat{sh: Wasm.Shape, signed: Bool}
  Wasm.Vecop.sub_sat{sh: Wasm.Shape, signed: Bool}
  Wasm.Vecop.avgr_u{sh: Wasm.Shape}
  Wasm.Vecop.q15mulr_sat_s{}
  Wasm.Vecop.relaxed_q15mulr_s{}
  Wasm.Vecop.imin{sh: Wasm.Shape, signed: Bool}
  Wasm.Vecop.imax{sh: Wasm.Shape, signed: Bool}
  Wasm.Vecop.pmin{sh: Wasm.Shape}
  Wasm.Vecop.pmax{sh: Wasm.Shape}
  Wasm.Vecop.relaxed_min{sh: Wasm.Shape}
  Wasm.Vecop.relaxed_max{sh: Wasm.Shape}
  Wasm.Vecop.relaxed_laneselect{sh: Wasm.Shape}
  Wasm.Vecop.relaxed_madd{sh: Wasm.Shape}
  Wasm.Vecop.relaxed_nmadd{sh: Wasm.Shape}
  Wasm.Vecop.all_true{sh: Wasm.Shape}
  Wasm.Vecop.relop{sh: Wasm.Shape, op: Wasm.Relop}
  Wasm.Vecop.shl{sh: Wasm.Shape}
  Wasm.Vecop.shr{sh: Wasm.Shape, signed: Bool}
  Wasm.Vecop.bitmask{sh: Wasm.Shape}
  Wasm.Vecop.swizzle{}
  Wasm.Vecop.relaxed_swizzle{}
  Wasm.Vecop.shuffle{lanes: List<&2, Nat>}
  Wasm.Vecop.splat{sh: Wasm.Shape}
  Wasm.Vecop.extract_lane{sh: Wasm.Shape, signed: Bool, lane: Nat}
  Wasm.Vecop.replace_lane{sh: Wasm.Shape, lane: Nat}
  Wasm.Vecop.extadd_pairwise{from: Wasm.Shape, to: Wasm.Shape, signed: Bool}
  Wasm.Vecop.extmul{from: Wasm.Shape, to: Wasm.Shape, high: Bool, signed: Bool}
  Wasm.Vecop.dot_s{}
  Wasm.Vecop.relaxed_dot_s{}
  Wasm.Vecop.relaxed_dot_add_s{}
  Wasm.Vecop.narrow{from: Wasm.Shape, to: Wasm.Shape, signed: Bool}
  Wasm.Vecop.extend{from: Wasm.Shape, to: Wasm.Shape, high: Bool, signed: Bool}
  Wasm.Vecop.convert{from: Wasm.Shape, to: Wasm.Shape, low: Bool, signed: Bool}
  Wasm.Vecop.trunc_sat{from: Wasm.Shape, to: Wasm.Shape, zero: Bool, signed: Bool}
  Wasm.Vecop.relaxed_trunc{from: Wasm.Shape, to: Wasm.Shape, zero: Bool, signed: Bool}
  Wasm.Vecop.demote_zero{}
  Wasm.Vecop.promote_low{}

# a memory argument (spec 2.4.6): the memory's index, the alignment (an
# exponent of 2, a hint) and the offset
type Wasm.Memarg is Data:
  Wasm.Memarg{mem: U32, align: U32, offset: Word(64n)}

# the way a load of fewer bytes than its type extends them (spec 2.4.6):
# the number of bits, and whether it extends the sign
type Wasm.Pack is Data:
  Wasm.Pack{bits: Nat, signed: Bool}

# the way a vector load reads (spec 2.4.6): bits of each lane, then as many
# lanes, extended; one lane, repeated; or one lane, the rest zeros
type Wasm.Vload is Data:
  Wasm.Vload.full{}
  Wasm.Vload.extend{bits: Nat, dim: Nat, signed: Bool}
  Wasm.Vload.splat{bits: Nat}
  Wasm.Vload.zero{bits: Nat}

# a catch clause of try_table (spec 2.4.8)
type Wasm.Catch is Data:
  Wasm.Catch.tag{tag: U32, label: U32}
  Wasm.Catch.tag_ref{tag: U32, label: U32}
  Wasm.Catch.all{label: U32}
  Wasm.Catch.all_ref{label: U32}

# an instruction (spec 2.4); a structured one holds its block type and body
type Wasm.Instr is Data:
  Wasm.Instr.const{v: Wasm.Value}
  Wasm.Instr.unop{t: Wasm.Numtype, op: Wasm.Unop}
  Wasm.Instr.binop{t: Wasm.Numtype, op: Wasm.Binop}
  Wasm.Instr.eqz{t: Wasm.Numtype}
  Wasm.Instr.relop{t: Wasm.Numtype, op: Wasm.Relop}
  Wasm.Instr.cvtop{to: Wasm.Numtype, op: Wasm.Cvtop, from: Wasm.Numtype}
  Wasm.Instr.vec{op: Wasm.Vecop}
  Wasm.Instr.ref_null{ht: Wasm.Heaptype}
  Wasm.Instr.ref_is_null{}
  Wasm.Instr.ref_as_non_null{}
  Wasm.Instr.ref_func{x: U32}
  Wasm.Instr.nop{}
  Wasm.Instr.unreachable{}
  Wasm.Instr.drop{}
  Wasm.Instr.select{t: Maybe<&2, Wasm.Valtype>}
  Wasm.Instr.local_get{i: U32}
  Wasm.Instr.local_set{i: U32}
  Wasm.Instr.local_tee{i: U32}
  Wasm.Instr.global_get{i: U32}
  Wasm.Instr.global_set{i: U32}
  Wasm.Instr.table_get{x: U32}
  Wasm.Instr.table_set{x: U32}
  Wasm.Instr.table_size{x: U32}
  Wasm.Instr.table_grow{x: U32}
  Wasm.Instr.table_fill{x: U32}
  Wasm.Instr.table_copy{x: U32, y: U32}
  Wasm.Instr.table_init{x: U32, e: U32}
  Wasm.Instr.elem_drop{e: U32}
  Wasm.Instr.load{t: Wasm.Numtype, pack: Maybe<&2, Wasm.Pack>, ma: Wasm.Memarg}
  Wasm.Instr.store{t: Wasm.Numtype, bits: Maybe<&2, Nat>, ma: Wasm.Memarg}
  Wasm.Instr.vload{how: Wasm.Vload, ma: Wasm.Memarg}
  Wasm.Instr.vload_lane{bits: Nat, ma: Wasm.Memarg, lane: Nat}
  Wasm.Instr.vstore{ma: Wasm.Memarg}
  Wasm.Instr.vstore_lane{bits: Nat, ma: Wasm.Memarg, lane: Nat}
  Wasm.Instr.memory_size{x: U32}
  Wasm.Instr.memory_grow{x: U32}
  Wasm.Instr.memory_fill{x: U32}
  Wasm.Instr.memory_copy{x: U32, y: U32}
  Wasm.Instr.memory_init{x: U32, d: U32}
  Wasm.Instr.data_drop{d: U32}
  Wasm.Instr.block{bt: Wasm.Blocktype, body: List<&2, Wasm.Instr>}
  Wasm.Instr.loop{bt: Wasm.Blocktype, body: List<&2, Wasm.Instr>}
  Wasm.Instr.if{bt: Wasm.Blocktype, then: List<&2, Wasm.Instr>, else: List<&2, Wasm.Instr>}
  Wasm.Instr.try_table{bt: Wasm.Blocktype, catches: List<&2, Wasm.Catch>, body: List<&2, Wasm.Instr>}
  Wasm.Instr.br{l: U32}
  Wasm.Instr.br_if{l: U32}
  Wasm.Instr.br_table{ls: List<&2, U32>, d: U32}
  Wasm.Instr.br_on_null{l: U32}
  Wasm.Instr.br_on_non_null{l: U32}
  Wasm.Instr.return{}
  Wasm.Instr.call{x: U32}
  Wasm.Instr.call_ref{x: U32}
  Wasm.Instr.call_indirect{table: U32, x: U32}
  Wasm.Instr.return_call{x: U32}
  Wasm.Instr.return_call_ref{x: U32}
  Wasm.Instr.return_call_indirect{table: U32, x: U32}
  Wasm.Instr.throw{tag: U32}
  Wasm.Instr.throw_ref{}

# Modules
# -------

# a function (spec 2.5.3): the index of its type, its locals' types (after
# the parameters), and its body
type Wasm.Func is Data:
  Wasm.Func{typeidx: U32, locals: List<&2, Wasm.Valtype>, body: List<&2, Wasm.Instr>}

# a global (spec 2.5.6): its type and its initializer, a constant expression
type Wasm.Global is Data:
  Wasm.Global{gt: Wasm.Globaltype, init: List<&2, Wasm.Instr>}

# During initialization the n preceding globals are newest first. Translate
# only global.get in a constant expression. Index n stays out of bounds.
def Wasm.Global.reindex(init: List<&2, Wasm.Instr>, +n: U32) -> List<&2, Wasm.Instr>:
  match init:
    case Nil{}: Nil{}
    case Con{Wasm.Instr.global_get{+i}, rest}:
      j = Bool.pick(U32, U32.is_lt(i, n), U32.sub(n, U32.inc(i)), n)
      Con{Wasm.Instr.global_get{j}, Wasm.Global.reindex(rest, n)}
    case Con{x, rest}:
      Con{x, Wasm.Global.reindex(rest, n)}

# a table (spec 2.5.4): its type and the initializer of its elements
type Wasm.Table is Data:
  Wasm.Table{tt: Wasm.Tabletype, init: List<&2, Wasm.Instr>}

# a segment's mode (spec 2.5.7, 2.5.8): active, at the offset that a
# constant expression gives in a memory or a table; passive; or declarative
type Wasm.Mode is Data:
  Wasm.Mode.active{x: U32, offset: List<&2, Wasm.Instr>}
  Wasm.Mode.passive{}
  Wasm.Mode.declarative{}

# an element segment (spec 2.5.7): its reference type and its elements,
# each a constant expression
type Wasm.Elem is Data:
  Wasm.Elem{null: Bool, ht: Wasm.Heaptype, init: List<&2, List<&2, Wasm.Instr>>, mode: Wasm.Mode}

# a data segment (spec 2.5.8)
type Wasm.Data is Data:
  Wasm.Data{bytes: List<&2, Word(8n)>, mode: Wasm.Mode}

# what an export names (spec 2.5.11)
type Wasm.Externidx is Data:
  Wasm.Externidx.func{x: U32}
  Wasm.Externidx.table{x: U32}
  Wasm.Externidx.memory{x: U32}
  Wasm.Externidx.global{x: U32}
  Wasm.Externidx.tag{x: U32}

# an export (spec 2.5.11)
type Wasm.Export is Data:
  Wasm.Export{name: List<&2, Word(8n)>, x: Wasm.Externidx}

# a module (spec 2.5): with no imports, which the host of README 3.1 does not
# give; tags are function types of no results
type Wasm.Module is Data:
  Wasm.Module{
    types: List<&2, Wasm.Functype>,
    funcs: List<&2, Wasm.Func>,
    tables: List<&2, Wasm.Table>,
    mems: List<&2, Wasm.Memtype>,
    globals: List<&2, Wasm.Global>,
    tags: List<&2, U32>,
    elems: List<&2, Wasm.Elem>,
    datas: List<&2, Wasm.Data>,
    start: Maybe<&2, U32>,
    exports: List<&2, Wasm.Export>}
