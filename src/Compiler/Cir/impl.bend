import Base
import ../../Shared/shared.bend as Sd
import ../../Wasm/impl.bend as Wa

# Cir
# ===
#
# The language of the machine (Cir), and its translation to a WASM module
# (Compiler/impl.bend says how the compiler uses them).

# Encoding
# --------
#
# The bytes of a module of the subset, as Wasm.decode.module reads them.

def Wasm.encode.leb.if(last: Bool, b: U32, more: Unit -> List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match last:
    case True{}:
      [Sd.Byte.from_u32(b)]
    case False{}:
      Con{Sd.Byte.from_u32(U32.or(b, 128)), more(Unit{})}

def Wasm.encode.uleb.go(fuel: Nat, +v: U32) -> List<&2, Word(8n)>:
  match fuel:
    case 0n:
      []
    case 1n+f:
      +r = U32.shrn(v, 7n)
      Wasm.encode.leb.if(U32.is_zero(r), U32.and(v, 127), u => Wasm.encode.uleb.go(f, r))

# a U32 as unsigned LEB128 (spec 5.2.2): seven bits a byte, the lowest first
def Wasm.encode.uleb(v: U32) -> List<&2, Word(8n)>:
  Wasm.encode.uleb.go(5n, v)

# the bits that an arithmetic shift right by 7 brings in at the top
def Wasm.encode.sign(neg: Bool) -> U32:
  match neg:
    case True{}:
      4261412864
    case False{}:
      0

def Wasm.encode.sleb.go(fuel: Nat, +v: U32) -> List<&2, Word(8n)>:
  match fuel:
    case 0n:
      []
    case 1n+f:
      +b = U32.and(v, 127)
      +r = U32.or(U32.shrn(v, 7n), Wasm.encode.sign(U32.is_ne(U32.and(v, 2147483648), 0)))
      +low = U32.is_zero(U32.and(b, 64))
      Wasm.encode.leb.if((U32.is_zero(r) && low) || (U32.is_eq(r, 4294967295) && Bool.not(low)), b,
        u => Wasm.encode.sleb.go(f, r))

# a U32 as signed 32-bit LEB128 (spec 5.2.2), of its two's complement value
def Wasm.encode.sleb(v: U32) -> List<&2, Word(8n)>:
  Wasm.encode.sleb.go(5n, v)

def Wasm.encode.s33.go(fuel: Nat, +v: U32) -> List<&2, Word(8n)>:
  match fuel:
    case 0n:
      []
    case 1n+f:
      +b = U32.and(v, 127)
      +r = U32.shrn(v, 7n)
      Wasm.encode.leb.if(U32.is_zero(r) && U32.is_lt(b, 64), b, u => Wasm.encode.s33.go(f, r))

# a U32 as signed 33-bit LEB128 (spec 5.2.2), of its value, which is at
# least 0: seven bits a byte, the lowest first, up to a last byte whose sign
# bit (2^6) is 0
def Wasm.encode.s33(v: U32) -> List<&2, Word(8n)>:
  Wasm.encode.s33.go(5n, v)

def Wasm.encode.len.go(-A: Data, xs: List<&2, A>, +n: U32) -> U32:
  match xs:
    case Nil{}:
      n
    case Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, Con{_, rest}}}}}}}}:
      Wasm.encode.len.go(A, rest, U32.add(n, 8))
    case Con{_, rest}:
      Wasm.encode.len.go(A, rest, U32.inc(n))

# the number of items of a list
def Wasm.encode.len(-A: Data, xs: List<&2, A>) -> U32:
  Wasm.encode.len.go(A, xs, 0)

# a vector (spec 5.1.3): the number n of its items, then their bytes
def Wasm.encode.vec(n: U32, items: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  List.append(&2, Word(8n), Wasm.encode.uleb(n), items)

# bytes after their number: a vector of bytes or a name (spec 5.1.3, 5.2.4)
def Wasm.encode.sized(+c: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Wasm.encode.vec(Wasm.encode.len(Word(8n), c), c)

def Wasm.encode.opcode(o: Wa.Wasm.Op) -> U32:
  match o:
    case Wa.Wasm.Op.add{}:
      106
    case Wa.Wasm.Op.sub{}:
      107
    case Wa.Wasm.Op.and{}:
      113
    case Wa.Wasm.Op.or{}:
      114
    case Wa.Wasm.Op.shl{}:
      116
    case Wa.Wasm.Op.shr_u{}:
      118
    case Wa.Wasm.Op.eq{}:
      70
    case Wa.Wasm.Op.ne{}:
      71
    case Wa.Wasm.Op.lt_u{}:
      73
    case Wa.Wasm.Op.gt_u{}:
      75
    case Wa.Wasm.Op.le_u{}:
      77
    case Wa.Wasm.Op.ge_u{}:
      79

# an opcode and its immediate, then the bytes acc
def Wasm.encode.with(op: U32, imm: List<&2, Word(8n)>, acc: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Con{Sd.Byte.from_u32(op), List.append(&2, Word(8n), imm, acc)}

# a block type (spec 5.4.2): 0x40 for no values, the value type i32 (0x7F)
# for one result, or its type index as s33
def Wasm.encode.blocktype(bt: Wa.Wasm.Blocktype) -> List<&2, Word(8n)>:
  match bt:
    case Wa.Wasm.Blocktype.empty{}:
      [Sd.Byte.from_u32(64)]
    case Wa.Wasm.Blocktype.i32{}:
      [Sd.Byte.from_u32(127)]
    case Wa.Wasm.Blocktype.index{x}:
      Wasm.encode.s33(x)

def Wasm.encode.ulebs(ls: List<&2, U32>, acc: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match ls:
    case Nil{}:
      acc
    case Con{l, rest}:
      List.append(&2, Word(8n), Wasm.encode.uleb(l), Wasm.encode.ulebs(rest, acc))

# the instructions xs (spec 5.4), then the bytes acc; a load or a store names
# the natural alignment of its width
def Wasm.encode.instrs(xs: List<&2, Wa.Wasm.Instr>, acc: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match xs:
    case Nil{}:
      acc
    case Con{x, rest}:
      match x:
        case Wa.Wasm.Instr.const{n}:
          Wasm.encode.with(65, Wasm.encode.sleb(n), Wasm.encode.instrs(rest, acc))
        case Wa.Wasm.Instr.local_get{i}:
          Wasm.encode.with(32, Wasm.encode.uleb(i), Wasm.encode.instrs(rest, acc))
        case Wa.Wasm.Instr.local_set{i}:
          Wasm.encode.with(33, Wasm.encode.uleb(i), Wasm.encode.instrs(rest, acc))
        case Wa.Wasm.Instr.local_tee{i}:
          Wasm.encode.with(34, Wasm.encode.uleb(i), Wasm.encode.instrs(rest, acc))
        case Wa.Wasm.Instr.op{o}:
          Con{Sd.Byte.from_u32(Wasm.encode.opcode(o)), Wasm.encode.instrs(rest, acc)}
        case Wa.Wasm.Instr.eqz{}:
          Con{Sd.Byte.from_u32(69), Wasm.encode.instrs(rest, acc)}
        case Wa.Wasm.Instr.load{o}:
          Wasm.encode.with(40, Con{Sd.Byte.from_u32(2), Wasm.encode.uleb(o)}, Wasm.encode.instrs(rest, acc))
        case Wa.Wasm.Instr.load8_u{o}:
          Wasm.encode.with(45, Con{Sd.Byte.from_u32(0), Wasm.encode.uleb(o)}, Wasm.encode.instrs(rest, acc))
        case Wa.Wasm.Instr.store{o}:
          Wasm.encode.with(54, Con{Sd.Byte.from_u32(2), Wasm.encode.uleb(o)}, Wasm.encode.instrs(rest, acc))
        case Wa.Wasm.Instr.store8{o}:
          Wasm.encode.with(58, Con{Sd.Byte.from_u32(0), Wasm.encode.uleb(o)}, Wasm.encode.instrs(rest, acc))
        case Wa.Wasm.Instr.memory_size{}:
          Con{Sd.Byte.from_u32(63), Con{Sd.Byte.from_u32(0), Wasm.encode.instrs(rest, acc)}}
        case Wa.Wasm.Instr.memory_grow{}:
          Con{Sd.Byte.from_u32(64), Con{Sd.Byte.from_u32(0), Wasm.encode.instrs(rest, acc)}}
        case Wa.Wasm.Instr.block{bt, body}:
          Wasm.encode.with(2, Wasm.encode.blocktype(bt), Wasm.encode.instrs(body, Con{Sd.Byte.from_u32(11), Wasm.encode.instrs(rest, acc)}))
        case Wa.Wasm.Instr.loop{bt, body}:
          Wasm.encode.with(3, Wasm.encode.blocktype(bt), Wasm.encode.instrs(body, Con{Sd.Byte.from_u32(11), Wasm.encode.instrs(rest, acc)}))
        case Wa.Wasm.Instr.br{l}:
          Wasm.encode.with(12, Wasm.encode.uleb(l), Wasm.encode.instrs(rest, acc))
        case Wa.Wasm.Instr.br_if{l}:
          Wasm.encode.with(13, Wasm.encode.uleb(l), Wasm.encode.instrs(rest, acc))
        case Wa.Wasm.Instr.br_table{+ls, d}:
          Wasm.encode.with(14, List.append(&2, Word(8n), Wasm.encode.uleb(Wasm.encode.len(U32, ls)),
            Wasm.encode.ulebs(ls, Wasm.encode.uleb(d))), Wasm.encode.instrs(rest, acc))
        case Wa.Wasm.Instr.call{idx}:
          Wasm.encode.with(16, Wasm.encode.uleb(idx), Wasm.encode.instrs(rest, acc))

# the value type i32, n times
def Wasm.encode.i32s(n: Nat) -> List<&2, Word(8n)>:
  match n:
    case 0n:
      []
    case 1n+p:
      Con{Sd.Byte.from_u32(127), Wasm.encode.i32s(p)}

# a function type (spec 5.3.7): 0x60, then its parameters and results
def Wasm.encode.functype(t: Wa.Wasm.Type) -> List<&2, Word(8n)>:
  match t:
    case Wa.Wasm.Type{p, q}:
      Con{Sd.Byte.from_u32(96), List.append(&2, Word(8n), Wasm.encode.sized(Wasm.encode.i32s(p)), Wasm.encode.sized(Wasm.encode.i32s(q)))}

def Wasm.encode.functypes(ts: List<&2, Wa.Wasm.Type>) -> List<&2, Word(8n)>:
  match ts:
    case Nil{}:
      []
    case Con{t, rest}:
      List.append(&2, Word(8n), Wasm.encode.functype(t), Wasm.encode.functypes(rest))

# the function section: each function's type index
def Wasm.encode.indices(fs: List<&2, Wa.Wasm.Func>) -> List<&2, Word(8n)>:
  match fs:
    case Nil{}:
      []
    case Con{Wa.Wasm.Func{x, _, _}, rest}:
      List.append(&2, Word(8n), Wasm.encode.uleb(x), Wasm.encode.indices(rest))

# a function's locals after its parameters (spec 5.5.13): one group of n
# locals of i32, or none
def Wasm.encode.locals(+n: Nat) -> List<&2, Word(8n)>:
  match n:
    case 0n:
      [Sd.Byte.from_u32(0)]
    case 1n+_:
      Con{Sd.Byte.from_u32(1), List.append(&2, Word(8n), Wasm.encode.uleb(U32.from_nat(n)), [Sd.Byte.from_u32(127)])}

# a function's code (spec 5.5.13): its size, its locals, its body and its end
def Wasm.encode.code(f: Wa.Wasm.Func) -> List<&2, Word(8n)>:
  match f:
    case Wa.Wasm.Func{_, n, body}:
      Wasm.encode.sized(List.append(&2, Word(8n), Wasm.encode.locals(n), Wasm.encode.instrs(body, [Sd.Byte.from_u32(11)])))

def Wasm.encode.codes(fs: List<&2, Wa.Wasm.Func>) -> List<&2, Word(8n)>:
  match fs:
    case Nil{}:
      []
    case Con{f, rest}:
      List.append(&2, Word(8n), Wasm.encode.code(f), Wasm.encode.codes(rest))

# an export (spec 5.5.10): its name, then 0 and a function index, or 2 and
# memory 0
def Wasm.encode.export(e: Wa.Wasm.Export) -> List<&2, Word(8n)>:
  match e:
    case Wa.Wasm.Export.func{name, i}:
      List.append(&2, Word(8n), Wasm.encode.sized(name), Con{Sd.Byte.from_u32(0), Wasm.encode.uleb(i)})
    case Wa.Wasm.Export.memory{name}:
      List.append(&2, Word(8n), Wasm.encode.sized(name), [Sd.Byte.from_u32(2), Sd.Byte.from_u32(0)])

def Wasm.encode.exports(es: List<&2, Wa.Wasm.Export>) -> List<&2, Word(8n)>:
  match es:
    case Nil{}:
      []
    case Con{e, rest}:
      List.append(&2, Word(8n), Wasm.encode.export(e), Wasm.encode.exports(rest))

# a section (spec 5.5.2): its id, its size and its content c; then the bytes
# acc
def Wasm.encode.section(id: U32, c: List<&2, Word(8n)>, acc: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Con{Sd.Byte.from_u32(id), List.append(&2, Word(8n), Wasm.encode.sized(c), acc)}

# the memory section, when there is a memory: one memory, of limits 0 and a
# minimum (spec 5.3.9)
def Wasm.encode.memory(m: Maybe<&2, Wa.Wasm.Limits>, acc: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match m:
    case None{}:
      acc
    case Some{Wa.Wasm.Limits{min}}:
      Wasm.encode.section(5, Con{Sd.Byte.from_u32(1), Con{Sd.Byte.from_u32(0), Wasm.encode.uleb(min)}}, acc)

# the data section, when there is a segment: 0, an active segment of memory
# 0, its offset as the constant expression i32.const n end, then its bytes
def Wasm.encode.data(d: Maybe<&2, Wa.Wasm.Segment>) -> List<&2, Word(8n)>:
  match d:
    case None{}:
      []
    case Some{Wa.Wasm.Segment{o, +bs}}:
      +blen = Wasm.encode.len(Word(8n), bs)
      +bsize = Wasm.encode.uleb(blen)
      +osleb = Wasm.encode.sleb(o)
      +slen = U32.add(4, U32.add(Wasm.encode.len(Word(8n), osleb), U32.add(Wasm.encode.len(Word(8n), bsize), blen)))
      Con{Sd.Byte.from_u32(11), List.append(&2, Word(8n), Wasm.encode.uleb(slen),
        Con{Sd.Byte.from_u32(1), Con{Sd.Byte.from_u32(0), Con{Sd.Byte.from_u32(65),
          List.append(&2, Word(8n), osleb, Con{Sd.Byte.from_u32(11),
            List.append(&2, Word(8n), bsize, bs)})}}})}

# a module of the subset (spec 5.5.17): its header, then its sections in the
# order of their ids
def Wasm.encode(m: Wa.Wasm.Module) -> List<&2, Word(8n)>:
  match m:
    case Wa.Wasm.Module{+ts, +fs, mem, +es, d}:
      +n = Wasm.encode.len(Wa.Wasm.Func, fs)
      List.append(&2, Word(8n), Wa.Wasm.header(),
        Wasm.encode.section(1, Wasm.encode.vec(Wasm.encode.len(Wa.Wasm.Type, ts), Wasm.encode.functypes(ts)),
          Wasm.encode.section(3, Wasm.encode.vec(n, Wasm.encode.indices(fs)),
            Wasm.encode.memory(mem,
              Wasm.encode.section(7, Wasm.encode.vec(Wasm.encode.len(Wa.Wasm.Export, es), Wasm.encode.exports(es)),
                Wasm.encode.section(10, Wasm.encode.vec(n, Wasm.encode.codes(fs)), Wasm.encode.data(d)))))))

# Cir
# ---
#
# The language of the machine: statements over U32 registers, a memory of
# cells of five U32 fields, the input's bytes and the output's. Cell c is the
# 20 bytes from byte 20 × c of the module's memory: cells 1 to `image` hold
# the book, the input's bytes follow them, and the machine's own cells start
# at `first`. The memory grows by the pages that an access needs, as in the
# module that Cir.module makes, so that Cir.exec says what that module does. An access that the module could
# not make in the same way traps: the machine makes none.

# a cell: four 32-bit fields (16 bytes, c << 4)
type Cir.Cell is Data:
  Cir.Cell{f0: U32, f1: U32, f2: U32, f3: U32}

def Cir.Cell.zero() -> Cir.Cell:
  Cir.Cell{0, 0, 0, 0}

# field k of a cell, from 0 to 3
def Cir.Cell.get(k: Nat, c: Cir.Cell) -> U32:
  match k c:
    case 0n Cir.Cell{a, _, _, _}:
      a
    case 1n Cir.Cell{_, b, _, _}:
      b
    case 2n Cir.Cell{_, _, x, _}:
      x
    case _ Cir.Cell{_, _, _, y}:
      y

def Cir.Cell.set(k: Nat, c: Cir.Cell, v: U32) -> Cir.Cell:
  match k c:
    case 0n Cir.Cell{_, b, x, y}:
      Cir.Cell{v, b, x, y}
    case 1n Cir.Cell{a, _, x, y}:
      Cir.Cell{a, v, x, y}
    case 2n Cir.Cell{a, b, _, y}:
      Cir.Cell{a, b, v, y}
    case _ Cir.Cell{a, b, x, _}:
      Cir.Cell{a, b, x, v}

# the cells, by the bits of their number, the lowest first; a missing cell is
# all zeros
type Cir.Cells is Data:
  Cir.Cells.none{}
  Cir.Cells.one{c: Cir.Cell}
  Cir.Cells.node{lo: Cir.Cells, hi: Cir.Cells}

def Cir.Cells.get.at(n: Nat, w: Word(n), m: Cir.Cells) -> Cir.Cell:
  match n:
    case 0n:
      match m:
        case Cir.Cells.one{c}:
          c
        case _:
          Cir.Cell.zero()
    case 1n+p:
      match w:
        case WCon{bit, t}:
          match bit m:
            case False{} Cir.Cells.node{lo, _}:
              Cir.Cells.get.at(p, t, lo)
            case True{} Cir.Cells.node{_, hi}:
              Cir.Cells.get.at(p, t, hi)
            case _ _:
              Cir.Cell.zero()

def Cir.Cells.set.at(n: Nat, w: Word(n), m: Cir.Cells, c: Cir.Cell) -> Cir.Cells:
  match n:
    case 0n:
      Cir.Cells.one{c}
    case 1n+p:
      match w:
        case WCon{bit, t}:
          match bit m:
            case False{} Cir.Cells.node{lo, hi}:
              Cir.Cells.node{Cir.Cells.set.at(p, t, lo, c), hi}
            case True{} Cir.Cells.node{lo, hi}:
              Cir.Cells.node{lo, Cir.Cells.set.at(p, t, hi, c)}
            case False{} _:
              Cir.Cells.node{Cir.Cells.set.at(p, t, Cir.Cells.none{}, c), Cir.Cells.none{}}
            case True{} _:
              Cir.Cells.node{Cir.Cells.none{}, Cir.Cells.set.at(p, t, Cir.Cells.none{}, c)}

# the cell numbered i
def Cir.Cells.get(m: Cir.Cells, i: U32) -> Cir.Cell:
  match i:
    case U32{w}:
      Cir.Cells.get.at(32n, w, m)

def Cir.Cells.set(m: Cir.Cells, i: U32, c: Cir.Cell) -> Cir.Cells:
  match i:
    case U32{w}:
      Cir.Cells.set.at(32n, w, m, c)

# binary 32-bit operations of Cir (target-independent)
type Cir.Op is Data:
  Cir.Op.add{}
  Cir.Op.sub{}
  Cir.Op.and{}
  Cir.Op.or{}
  Cir.Op.shl{}
  Cir.Op.shr_u{}
  Cir.Op.eq{}
  Cir.Op.ne{}
  Cir.Op.lt_u{}
  Cir.Op.gt_u{}
  Cir.Op.le_u{}
  Cir.Op.ge_u{}

# the registers r of a Cir program are Nat; its cells' fields are numbered 0
# to 3
type Cir.Expr is Data:
  Cir.Expr.const{n: U32}
  Cir.Expr.get{r: Nat}
  Cir.Expr.op{op: Cir.Op, a: Cir.Expr, b: Cir.Expr}
  Cir.Expr.eqz{a: Cir.Expr}
  Cir.Expr.field{k: Nat, c: Cir.Expr}
  Cir.Expr.byte{i: Cir.Expr}
  Cir.Expr.size{}

# a while repeats its body while its condition is not 0; halt ends the run
# with a status: 0 a result, 2 no result; make allocates via $cell_make;
# release pushes onto mem[8] free list; switch emits br_table; call calls a
# helper function (index 4 + fn)
type Cir.Stmt is Data:
  Cir.Stmt.nop{}
  Cir.Stmt.set{r: Nat, e: Cir.Expr}
  Cir.Stmt.store{k: Nat, c: Cir.Expr, v: Cir.Expr}
  Cir.Stmt.alloc{r: Nat}
  Cir.Stmt.make{r: Nat, f0: Cir.Expr, f1: Cir.Expr, f2: Cir.Expr, f3: Cir.Expr}
  Cir.Stmt.release{c: Cir.Expr}
  Cir.Stmt.emit{v: Cir.Expr}
  Cir.Stmt.seq{a: Cir.Stmt, b: Cir.Stmt}
  Cir.Stmt.if{c: Cir.Expr, t: Cir.Stmt, e: Cir.Stmt}
  Cir.Stmt.br_table{e: Cir.Expr, n: Nat}
  Cir.Stmt.arm{inner: Cir.Stmt, body: Cir.Stmt, rem: Nat}
  Cir.Stmt.switch_end{inner: Cir.Stmt, other: Cir.Stmt}
  Cir.Stmt.while{c: Cir.Expr, body: Cir.Stmt}
  Cir.Stmt.call{fn: U32, args: List<&2, Cir.Expr>, dsts: List<&2, Nat>, oom_zero: Bool}
  Cir.Stmt.halt{s: U32}

# a helper function in Cir.module.with: params registers 0..params-1, total regs,
# body, normal return expressions, and OOM return constants (empty if infallible)
type Cir.Func is Data:
  Cir.Func{params: Nat, regs: Nat, body: Cir.Stmt, ret: List<&2, Cir.Expr>, oom: List<&2, U32>}

# the state of a run: the registers; the cells, the first never used (next),
# the first of the machine's own (first) and the last of the book's (image);
# the memory's size and the limit of its growth, in pages; the input; and the
# output, the last byte first, with its length
type Cir.State is Data:
  Cir.State{
    regs: List<&2, U32>, cells: Cir.Cells, next: U32, first: U32, image: U32,
    pages: U32, limit: U32, input: List<&2, Word(8n)>, out: List<&2, Word(8n)>, outn: U32}

# how a statement ends: after it, with the state; halted, with a status; out
# of memory; with an access that the module could not make in the same way;
# or out of fuel
type Cir.Out is Data:
  Cir.Out.next{st: Cir.State}
  Cir.Out.halt{s: U32, st: Cir.State}
  Cir.Out.out_of_memory{}
  Cir.Out.trap{}
  Cir.Out.not_done{}

# the cell i is one the machine may use: one of the book's, or one of its own
# that it took
def Cir.is_cell(+i: U32, +image: U32, +first: U32, +next: U32) -> Bool:
  (Bool.not(U32.is_zero(i)) && U32.is_le(i, image)) || (U32.is_le(first, i) && U32.is_lt(i, next))

def Cir.op.eval(o: Cir.Op, +a: U32, +b: U32) -> U32:
  match o:
    case Cir.Op.add{}:
      U32.add(a, b)
    case Cir.Op.sub{}:
      U32.sub(a, b)
    case Cir.Op.and{}:
      U32.and(a, b)
    case Cir.Op.or{}:
      U32.or(a, b)
    case Cir.Op.shl{}:
      U32.shln(a, U32.to_nat(U32.and(b, 31)))
    case Cir.Op.shr_u{}:
      U32.shrn(a, U32.to_nat(U32.and(b, 31)))
    case Cir.Op.eq{}:
      Bool.to_u32(U32.is_eq(a, b))
    case Cir.Op.ne{}:
      Bool.to_u32(U32.is_ne(a, b))
    case Cir.Op.lt_u{}:
      Bool.to_u32(U32.is_lt(a, b))
    case Cir.Op.gt_u{}:
      Bool.to_u32(U32.is_gt(a, b))
    case Cir.Op.le_u{}:
      Bool.to_u32(U32.is_le(a, b))
    case Cir.Op.ge_u{}:
      Bool.to_u32(U32.is_ge(a, b))

def Cir.eval.op(o: Cir.Op, a: Maybe<&2, U32>, b: Maybe<&2, U32>) -> Maybe<&2, U32>:
  match a b:
    case Some{x} Some{y}:
      Some{Cir.op.eval(o, x, y)}
    case _ _:
      None{}

def Cir.eval.eqz(a: Maybe<&2, U32>) -> Maybe<&2, U32>:
  match a:
    case Some{x}:
      Some{Bool.to_u32(U32.is_zero(x))}
    case None{}:
      None{}

def Cir.eval.field.if(ok: Bool, k: Nat, cells: Cir.Cells, i: U32) -> Maybe<&2, U32>:
  match ok:
    case True{}:
      Some{Cir.Cell.get(k, Cir.Cells.get(cells, i))}
    case False{}:
      None{}

def Cir.eval.field(k: Nat, c: Maybe<&2, U32>, st: Cir.State) -> Maybe<&2, U32>:
  match c st:
    case Some{+i} Cir.State{_, cells, next, first, image, _, _, _, _, _}:
      Cir.eval.field.if(Cir.is_cell(i, image, first, next), k, cells, i)
    case None{} _:
      None{}

def Cir.eval.byte.of(b: Maybe<&2, Word(8n)>) -> Maybe<&2, U32>:
  match b:
    case Some{x}:
      Some{Sd.Byte.to_u32(x)}
    case None{}:
      None{}

# the value of the input's byte i
def Cir.eval.byte(i: Maybe<&2, U32>, input: List<&2, Word(8n)>) -> Maybe<&2, U32>:
  match i:
    case Some{x}:
      Cir.eval.byte.of(List.get(&2, Word(8n), input, U32.to_nat(x)))
    case None{}:
      None{}

def Cir.eval.size(st: Cir.State) -> Maybe<&2, U32>:
  match st:
    case Cir.State{_, _, _, _, _, _, _, input, _, _}:
      Some{Wasm.encode.len(Word(8n), input)}

def Cir.eval.get(r: Nat, st: Cir.State) -> Maybe<&2, U32>:
  match st:
    case Cir.State{regs, _, _, _, _, _, _, _, _, _}:
      List.get(&2, U32, regs, r)

def Cir.eval.input(st: Cir.State) -> List<&2, Word(8n)>:
  match st:
    case Cir.State{_, _, _, _, _, _, _, input, _, _}:
      input

# the value of an expression; nothing for an access that traps
def Cir.eval(e: Cir.Expr, +st: Cir.State) -> Maybe<&2, U32>:
  match e:
    case Cir.Expr.const{n}:
      Some{n}
    case Cir.Expr.get{r}:
      Cir.eval.get(r, st)
    case Cir.Expr.op{o, a, b}:
      Cir.eval.op(o, Cir.eval(a, st), Cir.eval(b, st))
    case Cir.Expr.eqz{a}:
      Cir.eval.eqz(Cir.eval(a, st))
    case Cir.Expr.field{k, c}:
      Cir.eval.field(k, Cir.eval(c, st), st)
    case Cir.Expr.byte{i}:
      Cir.eval.byte(Cir.eval(i, st), Cir.eval.input(st))
    case Cir.Expr.size{}:
      Cir.eval.size(st)

def Cir.regs.set.if(ok: Bool, regs: List<&2, U32>, r: Nat, v: U32) -> Maybe<&2, List<&2, U32>>:
  match ok:
    case True{}:
      Some{List.set(&2, U32, regs, r, v)}
    case False{}:
      None{}

# the registers with r set to v, when there is a register r
def Cir.regs.set(+regs: List<&2, U32>, +r: Nat, v: U32) -> Maybe<&2, List<&2, U32>>:
  Cir.regs.set.if(Nat.is_lt(r, List.length(&2, U32, regs)), regs, r, v)

def Cir.exec.set.of(regs: Maybe<&2, List<&2, U32>>, st: Cir.State) -> Cir.Out:
  match regs st:
    case Some{rs} Cir.State{_, cells, next, first, image, pages, limit, input, out, outn}:
      Cir.Out.next{Cir.State{rs, cells, next, first, image, pages, limit, input, out, outn}}
    case None{} _:
      Cir.Out.trap{}

def Cir.exec.set(r: Nat, v: Maybe<&2, U32>, +st: Cir.State) -> Cir.Out:
  match v st:
    case Some{x} Cir.State{regs, _, _, _, _, _, _, _, _, _}:
      Cir.exec.set.of(Cir.regs.set(regs, r, x), st)
    case None{} _:
      Cir.Out.trap{}

def Cir.exec.store.if(ok: Bool, k: Nat, +i: U32, v: U32, st: Cir.State) -> Cir.Out:
  match ok st:
    case True{} Cir.State{regs, +cells, next, first, image, pages, limit, input, out, outn}:
      Cir.Out.next{Cir.State{regs, Cir.Cells.set(cells, i, Cir.Cell.set(k, Cir.Cells.get(cells, i), v)), next, first, image, pages, limit, input, out, outn}}
    case False{} _:
      Cir.Out.trap{}

def Cir.exec.store(k: Nat, c: Maybe<&2, U32>, v: Maybe<&2, U32>, +st: Cir.State) -> Cir.Out:
  match c v st:
    case Some{+i} Some{x} Cir.State{_, _, +next, +first, +image, _, _, _, _, _}:
      Cir.exec.store.if(Cir.is_cell(i, image, first, next), k, i, x, st)
    case _ _ _:
      Cir.Out.trap{}

# a register holds the cell i, made all zeros
def Cir.exec.took(r: Nat, +i: U32, st: Cir.State, next: U32, pages: U32) -> Cir.Out:
  match st:
    case Cir.State{regs, cells, _, first, image, _, limit, input, out, outn}:
      Cir.exec.set(r, Some{i},
        Cir.State{regs, Cir.Cells.set(cells, i, Cir.Cell.zero()), next, first, image, pages, limit, input, out, outn})

def Cir.room.if(inside: Bool, can_grow: Bool, p: U32, need: U32) -> Maybe<&2, U32>:
  match inside can_grow:
    case True{} _:
      Some{p}
    case False{} True{}:
      Some{need}
    case False{} False{}:
      None{}

# the pages that the memory has once the byte b is in it, when it holds p
# pages and may grow to lim: (b >> 16) + 1 at least; none when it cannot grow
# that far
def Cir.room(b: U32, +p: U32, +lim: U32) -> Maybe<&2, U32>:
  +need = U32.inc(U32.shrn(b, 16n))
  Cir.room.if(U32.is_le(need, p), U32.is_le(need, lim), p, need)

# 16 × c, the first byte of the cell c
def Cir.at(+c: U32) -> U32:
  U32.shln(c, 4n)

def Cir.exec.bump.of(r: Nat, +next: U32, st: Cir.State, pages: Maybe<&2, U32>) -> Cir.Out:
  match pages:
    case Some{p}:
      Cir.exec.took(r, next, st, U32.inc(next), p)
    case None{}:
      Cir.Out.out_of_memory{}

def Cir.exec.bump.if(fits: Bool, r: Nat, +next: U32, +pages: U32, lim: U32, st: Cir.State) -> Cir.Out:
  match fits:
    case True{}:
      Cir.exec.bump.of(r, next, st, Cir.room(U32.add(Cir.at(next), 15), pages, lim))
    case False{}:
      Cir.Out.out_of_memory{}

def Cir.exec.alloc.if(no_out: Bool, r: Nat, +st: Cir.State) -> Cir.Out:
  match no_out st:
    case True{} Cir.State{_, _, +next, _, _, +pages, lim, _, _, _}:
      Cir.exec.bump.if(U32.is_lt(next, 268435456), r, next, pages, lim, st)
    case False{} _:
      Cir.Out.trap{}

# a register gets a new cell, all zeros, which may grow the memory; out of
# memory when the memory cannot grow. Once
# the output has begun, no cell may be taken: they would overlap
def Cir.exec.alloc(r: Nat, +st: Cir.State) -> Cir.Out:
  match st:
    case Cir.State{_, _, _, _, _, _, _, _, _, outn}:
      Cir.exec.alloc.if(U32.is_zero(outn), r, st)

def Cir.exec.emit.of(pages: Maybe<&2, U32>, v: U32, st: Cir.State) -> Cir.Out:
  match pages st:
    case Some{p} Cir.State{regs, cells, next, first, image, _, limit, input, out, outn}:
      Cir.Out.next{Cir.State{regs, cells, next, first, image, p, limit, input, Con{Sd.Byte.from_u32(v), out}, U32.inc(outn)}}
    case None{} _:
      Cir.Out.out_of_memory{}

def Cir.exec.emit.if(ok: Bool, +b: U32, v: U32, +st: Cir.State) -> Cir.Out:
  match ok st:
    case True{} Cir.State{_, _, _, _, _, +pages, lim, _, _, _}:
      Cir.exec.emit.of(Cir.room(b, pages, lim), v, st)
    case False{} _:
      Cir.Out.out_of_memory{}

# the low byte of v goes at the end of the output, which lies after
# the cells, at byte 20 × next; out of memory when the memory cannot grow to
# hold it
def Cir.exec.emit(v: Maybe<&2, U32>, +st: Cir.State) -> Cir.Out:
  match v st:
    case Some{x} Cir.State{_, _, +next, _, _, _, _, _, _, +outn}:
      +b = U32.add(Cir.at(next), outn)
      Cir.exec.emit.if(U32.is_lt(next, 268435456) && U32.is_ge(b, outn), b, x, st)
    case None{} _:
      Cir.Out.trap{}

def Cir.exec.then(r: Cir.Out, more: Cir.State -> Cir.Out) -> Cir.Out:
  match r:
    case Cir.Out.next{st}:
      more(st)
    case Cir.Out.halt{s, st}:
      Cir.Out.halt{s, st}
    case Cir.Out.out_of_memory{}:
      Cir.Out.out_of_memory{}
    case Cir.Out.trap{}:
      Cir.Out.trap{}
    case Cir.Out.not_done{}:
      Cir.Out.not_done{}

def Cir.exec.if.of(zero: Bool, yes: Unit -> Cir.Out, no: Unit -> Cir.Out) -> Cir.Out:
  match zero:
    case False{}:
      yes(Unit{})
    case True{}:
      no(Unit{})

def Cir.exec.if(c: Maybe<&2, U32>, yes: Unit -> Cir.Out, no: Unit -> Cir.Out) -> Cir.Out:
  match c:
    case Some{x}:
      Cir.exec.if.of(U32.is_zero(x), yes, no)
    case None{}:
      Cir.Out.trap{}

# a run of the statement s from the state st; each round of a while takes a
# unit of fuel
def Cir.exec(+fuel: Nat, s: Cir.Stmt, +st: Cir.State) -> Cir.Out:
  match fuel s:
    case _ Cir.Stmt.nop{}:
      Cir.Out.next{st}
    case _ Cir.Stmt.set{r, e}:
      Cir.exec.set(r, Cir.eval(e, st), st)
    case _ Cir.Stmt.store{k, c, v}:
      Cir.exec.store(k, Cir.eval(c, st), Cir.eval(v, st), st)
    case _ Cir.Stmt.alloc{r}:
      Cir.exec.alloc(r, st)
    case _ Cir.Stmt.make{_, _, _, _, _}:
      Cir.Out.trap{}
    case _ Cir.Stmt.release{_}:
      Cir.Out.trap{}
    case _ Cir.Stmt.emit{v}:
      Cir.exec.emit(Cir.eval(v, st), st)
    case _ Cir.Stmt.seq{a, b}:
      Cir.exec.then(Cir.exec(fuel, a, st), t => Cir.exec(fuel, b, t))
    case _ Cir.Stmt.if{c, t, e}:
      Cir.exec.if(Cir.eval(c, st), u => Cir.exec(fuel, t, st), u => Cir.exec(fuel, e, st))
    case _ Cir.Stmt.br_table{_, _}:
      Cir.Out.trap{}
    case _ Cir.Stmt.arm{_, _, _}:
      Cir.Out.trap{}
    case _ Cir.Stmt.switch_end{_, _}:
      Cir.Out.trap{}
    case 0n Cir.Stmt.while{_, _}:
      Cir.Out.not_done{}
    case 1n+f Cir.Stmt.while{+c, +body}:
      Cir.exec.if(Cir.eval(c, st),
        u => Cir.exec.then(Cir.exec(f, body, st), t => Cir.exec(f, Cir.Stmt.while{c, body}, t)),
        u => Cir.Out.next{st})
    case _ Cir.Stmt.call{_, _, _, _}:
      Cir.Out.trap{}
    case _ Cir.Stmt.halt{s}:
      Cir.Out.halt{s, st}

# Translation
# -----------
#
# Cir.module: the module of a Cir program, with the book's cells as the data
# of its memory, from byte 20. Its function run (see Host) keeps, in its locals 2 to
# 7, the status it returns, the first cell never used, the output's length and
# three scratch values; register r of the program is local 8 + r. Every
# branch out of run is the last instruction of a block of its own, as the subset asks. Its
# function alloc takes the input's bytes just after the book's cells.

def Cir.l.status() -> U32:
  2

def Cir.l.next() -> U32:
  3

def Cir.l.outn() -> U32:
  4

def Cir.l.tmp() -> U32:
  5

def Cir.l.need() -> U32:
  6

def Cir.l.addr() -> U32:
  7

def Cir.l.reg(r: Nat) -> U32:
  U32.add(8, U32.from_nat(r))

def Cir.i.get(l: U32) -> Wa.Wasm.Instr:
  Wa.Wasm.Instr.local_get{l}

def Cir.i.set(l: U32) -> Wa.Wasm.Instr:
  Wa.Wasm.Instr.local_set{l}

def Cir.i.op(o: Wa.Wasm.Op) -> Wa.Wasm.Instr:
  Wa.Wasm.Instr.op{o}

def Cir.i.const(n: U32) -> Wa.Wasm.Instr:
  Wa.Wasm.Instr.const{n}

# a block, and a loop, that take and give no values
def Cir.i.block(body: List<&2, Wa.Wasm.Instr>) -> Wa.Wasm.Instr:
  Wa.Wasm.Instr.block{Wa.Wasm.Blocktype.empty{}, body}

def Cir.i.loop(body: List<&2, Wa.Wasm.Instr>) -> Wa.Wasm.Instr:
  Wa.Wasm.Instr.loop{Wa.Wasm.Blocktype.empty{}, body}

# the cell number on the stack, turned into its first byte, 16 × c; then acc
def Cir.code.at(acc: List<&2, Wa.Wasm.Instr>) -> List<&2, Wa.Wasm.Instr>:
  Con{Cir.i.const(4), Con{Cir.i.op(Wa.Wasm.Op.shl{}), acc}}

# local index for register r, with base offset (8 in run, 0 in helper funcs)
def Cir.l.of(+base: U32, r: Nat) -> U32:
  U32.add(base, U32.from_nat(r))

def Cir.op.wasm(o: Cir.Op) -> Wa.Wasm.Op:
  match o:
    case Cir.Op.add{}:
      Wa.Wasm.Op.add{}
    case Cir.Op.sub{}:
      Wa.Wasm.Op.sub{}
    case Cir.Op.and{}:
      Wa.Wasm.Op.and{}
    case Cir.Op.or{}:
      Wa.Wasm.Op.or{}
    case Cir.Op.shl{}:
      Wa.Wasm.Op.shl{}
    case Cir.Op.shr_u{}:
      Wa.Wasm.Op.shr_u{}
    case Cir.Op.eq{}:
      Wa.Wasm.Op.eq{}
    case Cir.Op.ne{}:
      Wa.Wasm.Op.ne{}
    case Cir.Op.lt_u{}:
      Wa.Wasm.Op.lt_u{}
    case Cir.Op.gt_u{}:
      Wa.Wasm.Op.gt_u{}
    case Cir.Op.le_u{}:
      Wa.Wasm.Op.le_u{}
    case Cir.Op.ge_u{}:
      Wa.Wasm.Op.ge_u{}

# an expression, whose value it leaves on the stack; then acc
def Cir.code.expr(+base: U32, e: Cir.Expr, acc: List<&2, Wa.Wasm.Instr>) -> List<&2, Wa.Wasm.Instr>:
  match e:
    case Cir.Expr.const{n}:
      Con{Cir.i.const(n), acc}
    case Cir.Expr.get{r}:
      Con{Cir.i.get(Cir.l.of(base, r)), acc}
    case Cir.Expr.op{o, a, b}:
      Cir.code.expr(base, a, Cir.code.expr(base, b, Con{Cir.i.op(Cir.op.wasm(o)), acc}))
    case Cir.Expr.eqz{a}:
      Cir.code.expr(base, a, Con{Wa.Wasm.Instr.eqz{}, acc})
    case Cir.Expr.field{k, c}:
      Cir.code.expr(base, c, Cir.code.at(Con{Wa.Wasm.Instr.load{U32.shln(U32.from_nat(k), 2n)}, acc}))
    case Cir.Expr.byte{i}:
      Cir.code.expr(base, i, Con{Cir.i.get(0), Con{Cir.i.op(Wa.Wasm.Op.add{}), Con{Wa.Wasm.Instr.load8_u{0}, acc}}})
    case Cir.Expr.size{}:
      Con{Cir.i.get(1), acc}

def Cir.code.exprs(+base: U32, es: List<&2, Cir.Expr>, acc: List<&2, Wa.Wasm.Instr>) -> List<&2, Wa.Wasm.Instr>:
  match es:
    case Nil{}:
      acc
    case Con{e, rest}:
      Cir.code.expr(base, e, Cir.code.exprs(base, rest, acc))

def Cir.code.consts(xs: List<&2, U32>, acc: List<&2, Wa.Wasm.Instr>) -> List<&2, Wa.Wasm.Instr>:
  match xs:
    case Nil{}:
      acc
    case Con{x, rest}:
      Con{Cir.i.const(x), Cir.code.consts(rest, acc)}

# the status s, then a branch out of run: the label d + 1 levels out, from a
# block of its own at d levels inside run's block
def Cir.code.exit(s: U32, d: Nat) -> Wa.Wasm.Instr:
  Cir.i.block([Cir.i.const(s), Cir.i.set(Cir.l.status()), Wa.Wasm.Instr.br{U32.from_nat(1n+d)}])

# OOM exit: in run (oom empty) exits with status 1; in a helper func pushes oom
# values and branches out of the function's outer block
def Cir.code.oom(oom: List<&2, U32>, d: Nat) -> Wa.Wasm.Instr:
  match oom:
    case Nil{}:
      Cir.code.exit(1, d)
    case Con{x, rest}:
      Cir.i.block(Cir.code.consts(Con{x, rest}, [Wa.Wasm.Instr.br{U32.from_nat(1n+d)}]))

# the instructions cond, which leave a Bool; when it is 0, out of memory
def Cir.code.unless(cond: List<&2, Wa.Wasm.Instr>, d: Nat, acc: List<&2, Wa.Wasm.Instr>) -> List<&2, Wa.Wasm.Instr>:
  Con{Cir.i.block(List.append(&2, Wa.Wasm.Instr, cond, [Wa.Wasm.Instr.br_if{0}, Cir.code.exit(1, 1n+d)])), acc}

# the memory grows to the pages in local need, when it has fewer; out of
# memory when it cannot
def Cir.code.grow(d: Nat, acc: List<&2, Wa.Wasm.Instr>) -> List<&2, Wa.Wasm.Instr>:
  Con{Cir.i.block(Con{Cir.i.get(Cir.l.need()), Con{Wa.Wasm.Instr.memory_size{}, Con{Cir.i.op(Wa.Wasm.Op.le_u{}),
    Con{Wa.Wasm.Instr.br_if{0},
      Cir.code.unless([Cir.i.get(Cir.l.need()), Wa.Wasm.Instr.memory_size{}, Cir.i.op(Wa.Wasm.Op.sub{}),
        Wa.Wasm.Instr.memory_grow{}, Cir.i.const(4294967295), Cir.i.op(Wa.Wasm.Op.ne{})], 1n+d, [])}}}}), acc}

# the pages (b >> 16) + 1 that the byte b on the stack needs, into local need
def Cir.code.need(acc: List<&2, Wa.Wasm.Instr>) -> List<&2, Wa.Wasm.Instr>:
  Con{Cir.i.const(16), Con{Cir.i.op(Wa.Wasm.Op.shr_u{}), Con{Cir.i.const(1), Con{Cir.i.op(Wa.Wasm.Op.add{}),
    Con{Cir.i.set(Cir.l.need()), acc}}}}}

# check if local r == 0; if so, OOM exit
def Cir.code.check_oom(+r: U32, +oom: List<&2, U32>, +d: Nat, acc: List<&2, Wa.Wasm.Instr>) -> List<&2, Wa.Wasm.Instr>:
  Con{Cir.i.block([Cir.i.get(r), Cir.i.const(0), Cir.i.op(Wa.Wasm.Op.ne{}), Wa.Wasm.Instr.br_if{0}, Cir.code.oom(oom, 1n+d)]), acc}

# Cir.exec.emit: the byte at 16 × mem[12] + outn, after the memory grows to hold
# it (used only in run, where base = 8)
def Cir.code.emit(+base: U32, v: Cir.Expr, +d: Nat, acc: List<&2, Wa.Wasm.Instr>) -> List<&2, Wa.Wasm.Instr>:
  Con{Cir.i.const(0), Con{Wa.Wasm.Instr.load{12}, Cir.code.at(Con{Cir.i.get(Cir.l.outn()), Con{Cir.i.op(Wa.Wasm.Op.add{}),
    Con{Cir.i.set(Cir.l.addr()),
      Cir.code.unless([Cir.i.const(0), Wa.Wasm.Instr.load{12}, Cir.i.const(268435456), Cir.i.op(Wa.Wasm.Op.lt_u{}),
        Cir.i.get(Cir.l.addr()), Cir.i.get(Cir.l.outn()), Cir.i.op(Wa.Wasm.Op.ge_u{}), Cir.i.op(Wa.Wasm.Op.and{})], d,
        Con{Cir.i.get(Cir.l.addr()), Cir.code.need(Cir.code.grow(d,
          Con{Cir.i.get(Cir.l.addr()), Cir.code.expr(base, v, Con{Wa.Wasm.Instr.store8{0},
            Con{Cir.i.get(Cir.l.outn()), Con{Cir.i.const(1), Con{Cir.i.op(Wa.Wasm.Op.add{}),
              Con{Cir.i.set(Cir.l.outn()), acc}}}}})}))})}}})}}

# for a result, the output's first byte, 16 × mem[12], at byte 0, and its length
# at byte 4 (see Host)
def Cir.code.result(ok: Bool) -> List<&2, Wa.Wasm.Instr>:
  match ok:
    case True{}:
      Con{Cir.i.const(0), Con{Cir.i.const(0), Con{Wa.Wasm.Instr.load{12}, Cir.code.at(
        [Wa.Wasm.Instr.store{0}, Cir.i.const(0), Cir.i.get(Cir.l.outn()), Wa.Wasm.Instr.store{4}])}}}
    case False{}:
      []

def Cir.code.halt(+s: U32, d: Nat) -> Wa.Wasm.Instr:
  Cir.i.block(Con{Cir.i.const(s), Con{Cir.i.set(Cir.l.status()),
    List.append(&2, Wa.Wasm.Instr, Cir.code.result(U32.is_zero(s)), [Wa.Wasm.Instr.br{U32.from_nat(1n+d)}])}})

# pop call results into dsts (top of stack goes to last dst)
def Cir.code.pops(+base: U32, dsts: List<&2, Nat>, acc: List<&2, Wa.Wasm.Instr>) -> List<&2, Wa.Wasm.Instr>:
  match dsts:
    case Nil{}:
      acc
    case Con{r, rest}:
      Cir.code.pops(base, rest, Con{Cir.i.set(Cir.l.of(base, r)), acc})

def Cir.code.call_oom(+base: U32, oom_zero: Bool, dsts: List<&2, Nat>, +oom: List<&2, U32>, +d: Nat, acc: List<&2, Wa.Wasm.Instr>) -> List<&2, Wa.Wasm.Instr>:
  match oom_zero dsts:
    case True{} Con{r, _}:
      Cir.code.check_oom(Cir.l.of(base, r), oom, d, acc)
    case _ _:
      acc

# [0, 1, ..., n-1] for br_table
def Cir.code.iota(n: Nat, +i: U32) -> List<&2, U32>:
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      Con{i, Cir.code.iota(p, U32.inc(i))}

# a statement at d levels inside outer block; then acc
def Cir.code.stmt(+base: U32, +oom: List<&2, U32>, s: Cir.Stmt, +d: Nat, acc: List<&2, Wa.Wasm.Instr>) -> List<&2, Wa.Wasm.Instr>:
  match s:
    case Cir.Stmt.nop{}:
      acc
    case Cir.Stmt.set{r, e}:
      Cir.code.expr(base, e, Con{Cir.i.set(Cir.l.of(base, r)), acc})
    case Cir.Stmt.store{k, c, v}:
      Cir.code.expr(base, c, Cir.code.at(Cir.code.expr(base, v, Con{Wa.Wasm.Instr.store{U32.shln(U32.from_nat(k), 2n)}, acc})))
    case Cir.Stmt.alloc{+r}:
      +lr = Cir.l.of(base, r)
      Con{Wa.Wasm.Instr.call{2}, Con{Cir.i.set(lr), Cir.code.check_oom(lr, oom, d, acc)}}
    case Cir.Stmt.make{+r, f0, f1, f2, f3}:
      +lr = Cir.l.of(base, r)
      Cir.code.expr(base, f0, Cir.code.expr(base, f1, Cir.code.expr(base, f2, Cir.code.expr(base, f3,
        Con{Wa.Wasm.Instr.call{3}, Con{Cir.i.set(lr), Cir.code.check_oom(lr, oom, d, acc)}}))))
    case Cir.Stmt.release{c}:
      Cir.code.expr(base, c, Con{Wa.Wasm.Instr.call{4}, acc})
    case Cir.Stmt.emit{v}:
      Cir.code.emit(base, v, d, acc)
    case Cir.Stmt.seq{a, b}:
      Cir.code.stmt(base, oom, a, d, Cir.code.stmt(base, oom, b, d, acc))
    case Cir.Stmt.if{c, t, e}:
      Con{Cir.i.block(Con{
        Cir.i.block(Cir.code.expr(base, c, Con{Wa.Wasm.Instr.eqz{}, Con{Wa.Wasm.Instr.br_if{0},
          Cir.code.stmt(base, oom, t, 2n+d, [Wa.Wasm.Instr.br{1}])}})),
        Cir.code.stmt(base, oom, e, 1n+d, [])}), acc}
    case Cir.Stmt.br_table{e, +n}:
      Con{Cir.i.block(Cir.code.expr(base, e, [Wa.Wasm.Instr.br_table{Cir.code.iota(n, 0), U32.from_nat(n)}])), acc}
    case Cir.Stmt.arm{inner, body, +rem}:
      Con{Cir.i.block(Cir.code.stmt(base, oom, inner, 1n+d,
        Cir.code.stmt(base, oom, body, 1n+d, [Wa.Wasm.Instr.br{U32.from_nat(rem)}]))), acc}
    case Cir.Stmt.switch_end{inner, other}:
      Con{Cir.i.block(Cir.code.stmt(base, oom, inner, 1n+d, Cir.code.stmt(base, oom, other, 1n+d, []))), acc}
    case Cir.Stmt.while{c, body}:
      Con{Cir.i.block([Cir.i.loop(Cir.code.expr(base, c, Con{Wa.Wasm.Instr.eqz{}, Con{Wa.Wasm.Instr.br_if{1},
        Cir.code.stmt(base, oom, body, 2n+d, [Wa.Wasm.Instr.br{0}])}}))]), acc}
    case Cir.Stmt.call{fn, args, +dsts, oom_zero}:
      Cir.code.exprs(base, args, Con{Wa.Wasm.Instr.call{U32.add(5, fn)},
        Cir.code.pops(base, dsts, Cir.code.call_oom(base, oom_zero, dsts, oom, d, acc))})
    case Cir.Stmt.halt{s}:
      Con{Cir.code.halt(s, d), acc}

# the first byte of the input: just after cells 0 to k
def Cir.input.at(k: U32) -> U32:
  Cir.at(U32.inc(k))

# alloc(n) (see Host): the first byte of the input's n bytes, just after the book's
# k cells, once the memory holds them; -1 when it cannot.
def Cir.alloc(+k: U32) -> Wa.Wasm.Func:
  +a = Cir.input.at(k)
  Wa.Wasm.Func{0, 3n, [
    Cir.i.const(4294967295), Cir.i.set(2),
    Cir.i.const(a), Cir.i.get(0), Cir.i.op(Wa.Wasm.Op.add{}), Cir.i.set(1),
    Cir.i.block([
      Cir.i.get(1), Cir.i.const(a), Cir.i.op(Wa.Wasm.Op.lt_u{}), Wa.Wasm.Instr.br_if{0},
      Cir.i.get(1), Cir.i.const(4294967280), Cir.i.op(Wa.Wasm.Op.gt_u{}), Wa.Wasm.Instr.br_if{0},
      Cir.i.get(1), Cir.i.const(1), Cir.i.op(Wa.Wasm.Op.sub{}), Cir.i.const(16), Cir.i.op(Wa.Wasm.Op.shr_u{}),
      Cir.i.const(1), Cir.i.op(Wa.Wasm.Op.add{}), Cir.i.set(3),
      Cir.i.block([
        Cir.i.get(3), Wa.Wasm.Instr.memory_size{}, Cir.i.op(Wa.Wasm.Op.le_u{}), Wa.Wasm.Instr.br_if{0},
        Cir.i.get(3), Wa.Wasm.Instr.memory_size{}, Cir.i.op(Wa.Wasm.Op.sub{}), Wa.Wasm.Instr.memory_grow{},
        Cir.i.const(4294967295), Cir.i.op(Wa.Wasm.Op.eq{}), Wa.Wasm.Instr.br_if{1}]),
      Cir.i.const(a), Cir.i.set(2)]),
    Cir.i.get(2)]}

# func 2: $cell_alloc() -> cell (0 on OOM). Uses mem[8] = free, mem[12] = next
def Cir.fn.alloc() -> Wa.Wasm.Func:
  Wa.Wasm.Func{2, 3n, [
    Wa.Wasm.Instr.block{Wa.Wasm.Blocktype.i32{}, [
      Cir.i.const(0), Wa.Wasm.Instr.load{8}, Cir.i.set(0),
      Cir.i.block([
        Cir.i.get(0), Wa.Wasm.Instr.eqz{}, Wa.Wasm.Instr.br_if{0},
        Cir.i.const(0), Cir.i.get(0), Cir.i.const(4), Cir.i.op(Wa.Wasm.Op.shl{}),
        Wa.Wasm.Instr.load{4}, Wa.Wasm.Instr.store{8},
        Cir.i.get(0), Wa.Wasm.Instr.br{1}]),
      Cir.i.const(0), Wa.Wasm.Instr.load{12}, Cir.i.set(1),
      Cir.i.block([
        Cir.i.get(1), Cir.i.const(268435456), Cir.i.op(Wa.Wasm.Op.lt_u{}), Wa.Wasm.Instr.br_if{0},
        Cir.i.const(0), Wa.Wasm.Instr.br{1}]),
      Cir.i.get(1), Cir.i.const(4), Cir.i.op(Wa.Wasm.Op.shl{}), Cir.i.const(15), Cir.i.op(Wa.Wasm.Op.add{}),
      Cir.i.const(16), Cir.i.op(Wa.Wasm.Op.shr_u{}), Cir.i.const(1), Cir.i.op(Wa.Wasm.Op.add{}), Cir.i.set(2),
      Cir.i.block([
        Cir.i.get(2), Wa.Wasm.Instr.memory_size{}, Cir.i.op(Wa.Wasm.Op.le_u{}), Wa.Wasm.Instr.br_if{0},
        Cir.i.get(2), Wa.Wasm.Instr.memory_size{}, Cir.i.op(Wa.Wasm.Op.sub{}), Wa.Wasm.Instr.memory_grow{},
        Cir.i.const(4294967295), Cir.i.op(Wa.Wasm.Op.ne{}), Wa.Wasm.Instr.br_if{0},
        Cir.i.const(0), Wa.Wasm.Instr.br{1}]),
      Cir.i.const(0), Cir.i.get(1), Cir.i.const(1), Cir.i.op(Wa.Wasm.Op.add{}), Wa.Wasm.Instr.store{12},
      Cir.i.get(1)]}]}

# func 3: $cell_make(f0, f1, f2, f3) -> cell (0 on OOM); fast-paths mem[8] free list
def Cir.fn.make() -> Wa.Wasm.Func:
  Wa.Wasm.Func{3, 2n, [
    Wa.Wasm.Instr.block{Wa.Wasm.Blocktype.i32{}, [
      Cir.i.const(0), Wa.Wasm.Instr.load{8}, Cir.i.set(4),
      Cir.i.block([
        Cir.i.block([
          Cir.i.get(4), Wa.Wasm.Instr.eqz{}, Wa.Wasm.Instr.br_if{0},
          Cir.i.const(0), Cir.i.get(4), Cir.i.const(4), Cir.i.op(Wa.Wasm.Op.shl{}),
          Wa.Wasm.Instr.load{4}, Wa.Wasm.Instr.store{8},
          Wa.Wasm.Instr.br{1}]),
        Wa.Wasm.Instr.call{2}, Cir.i.set(4),
        Cir.i.get(4), Cir.i.const(0), Cir.i.op(Wa.Wasm.Op.ne{}), Wa.Wasm.Instr.br_if{0},
        Cir.i.const(0), Wa.Wasm.Instr.br{1}]),
      Cir.i.get(4), Cir.i.const(4), Cir.i.op(Wa.Wasm.Op.shl{}), Wa.Wasm.Instr.local_tee{5},
      Cir.i.get(0), Wa.Wasm.Instr.store{0},
      Cir.i.get(5), Cir.i.get(1), Wa.Wasm.Instr.store{4},
      Cir.i.get(5), Cir.i.get(2), Wa.Wasm.Instr.store{8},
      Cir.i.get(5), Cir.i.get(3), Wa.Wasm.Instr.store{12},
      Cir.i.get(4)]}]}

# func 4: $cell_release(c) — push c onto mem[8] free list as K.free (46)
def Cir.fn.release() -> Wa.Wasm.Func:
  Wa.Wasm.Func{4, 1n, [
    Cir.i.get(0), Cir.i.const(4), Cir.i.op(Wa.Wasm.Op.shl{}), Wa.Wasm.Instr.local_tee{1},
    Cir.i.const(46), Wa.Wasm.Instr.store{0},
    Cir.i.get(1), Cir.i.const(0), Wa.Wasm.Instr.load{8}, Wa.Wasm.Instr.store{4},
    Cir.i.const(0), Cir.i.get(0), Wa.Wasm.Instr.store{8}]}

# run(a, n) (see Host): initializes mem[8] = 0 (free) and mem[12] = first cell
# after the input, then runs prog; returns status
def Cir.run(prog: Cir.Stmt, regs: Nat, k: U32) -> Wa.Wasm.Func:
  Wa.Wasm.Func{1, 6n+regs, [
    Cir.i.const(2), Cir.i.set(Cir.l.status()),
    Cir.i.const(0), Cir.i.const(0), Wa.Wasm.Instr.store{8},
    Cir.i.get(0), Cir.i.get(1), Cir.i.op(Wa.Wasm.Op.add{}), Cir.i.const(15), Cir.i.op(Wa.Wasm.Op.add{}),
    Cir.i.const(4), Cir.i.op(Wa.Wasm.Op.shr_u{}), Cir.i.set(Cir.l.next()),
    Cir.i.const(0), Cir.i.get(Cir.l.next()), Wa.Wasm.Instr.store{12},
    Cir.i.block(Cir.code.stmt(8, [], prog, 0n, [])),
    Cir.i.get(Cir.l.status())]}

def Cir.func.blocktype(res_len: Nat, type_idx: U32) -> Wa.Wasm.Blocktype:
  match res_len:
    case 0n:
      Wa.Wasm.Blocktype.empty{}
    case 1n:
      Wa.Wasm.Blocktype.i32{}
    case _:
      Wa.Wasm.Blocktype.index{type_idx}

def Cir.func.types(fs: List<&2, Cir.Func>) -> List<&2, Wa.Wasm.Type>:
  match fs:
    case Nil{}:
      Nil{}
    case Con{Cir.Func{p, _, _, ret, _}, rest}:
      Con{Wa.Wasm.Type{p, List.length(&2, Cir.Expr, ret)}, Cir.func.types(rest)}

def Cir.func.block_types(fs: List<&2, Cir.Func>) -> List<&2, Wa.Wasm.Type>:
  match fs:
    case Nil{}:
      Nil{}
    case Con{Cir.Func{_, _, _, ret, _}, rest}:
      Con{Wa.Wasm.Type{0n, List.length(&2, Cir.Expr, ret)}, Cir.func.block_types(rest)}

def Cir.func.compile(f: Cir.Func, +ti: U32, +bti: U32) -> Wa.Wasm.Func:
  match f:
    case Cir.Func{+p, regs, body, +ret, oom}:
      +bt = Cir.func.blocktype(List.length(&2, Cir.Expr, ret), bti)
      Wa.Wasm.Func{ti, Nat.sub(regs, p), [
        Wa.Wasm.Instr.block{bt, Cir.code.stmt(0, oom, body, 0n, Cir.code.exprs(0, ret, []))}]}

def Cir.func.all(fs: List<&2, Cir.Func>, +ti: U32, +bti: U32) -> List<&2, Wa.Wasm.Func>:
  match fs:
    case Nil{}:
      Nil{}
    case Con{f, rest}:
      Con{Cir.func.compile(f, ti, bti), Cir.func.all(rest, U32.inc(ti), U32.inc(bti))}

# the pages that bytes 0 to b - 1 need, for b above 0
def Cir.pages(b: U32) -> U32:
  U32.inc(U32.shrn(U32.sub(b, 1), 16n))

# the bytes of the word w, the lowest first; then acc
def Cir.word.bytes(+w: U32, acc: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Con{Sd.Byte.from_u32(w), Con{Sd.Byte.from_u32(U32.shrn(w, 8n)), Con{Sd.Byte.from_u32(U32.shrn(w, 16n)),
    Con{Sd.Byte.from_u32(U32.shrn(w, 24n)), acc}}}}

def Cir.bytes.go(cs: List<&2, Cir.Cell>, acc: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match cs:
    case Nil{}:
      acc
    case Con{Cir.Cell{a, b, c, d}, rest}:
      Cir.bytes.go(rest, Cir.word.bytes(a, Cir.word.bytes(b, Cir.word.bytes(c, Cir.word.bytes(d, acc)))))

# the bytes of the cells, 16 for each: its 4 fields in order
def Cir.bytes(cs: List<&2, Cir.Cell>) -> List<&2, Word(8n)>:
  Cir.bytes.go(List.reverse(&2, Cir.Cell, cs), Nil{})

# the module of the program prog with regs registers, helper funcs, and image cells
def Cir.module.with(prog: Cir.Stmt, regs: Nat, +funcs: List<&2, Cir.Func>, +cells: List<&2, Cir.Cell>) -> Wa.Wasm.Module:
  +k = Wasm.encode.len(Cir.Cell, cells)
  +nf = Wasm.encode.len(Cir.Func, funcs)
  +ts = List.append(&2, Wa.Wasm.Type,
    [Wa.Wasm.Type{1n, 1n}, Wa.Wasm.Type{2n, 1n}, Wa.Wasm.Type{0n, 1n}, Wa.Wasm.Type{4n, 1n}, Wa.Wasm.Type{1n, 0n}],
    List.append(&2, Wa.Wasm.Type, Cir.func.types(funcs), Cir.func.block_types(funcs)))
  Wa.Wasm.Module{
    ts,
    Con{Cir.alloc(k), Con{Cir.run(prog, regs, k), Con{Cir.fn.alloc(), Con{Cir.fn.make(), Con{Cir.fn.release(),
      Cir.func.all(funcs, 5, U32.add(5, nf))}}}}},
    Some{Wa.Wasm.Limits{Cir.pages(Cir.input.at(k))}},
    [Wa.Wasm.Export.memory{Wa.Wasm.name.memory()}, Wa.Wasm.Export.func{Wa.Wasm.name.alloc(), 0},
     Wa.Wasm.Export.func{Wa.Wasm.name.run(), 1}],
    Some{Wa.Wasm.Segment{16, Cir.bytes(cells)}}}

def Cir.module(prog: Cir.Stmt, regs: Nat, +cells: List<&2, Cir.Cell>) -> Wa.Wasm.Module:
  Cir.module.with(prog, regs, [], cells)

# Runs
# ----
#
# Cir.result: what Cir says that a run of the module of Cir.module gives, as
# the host runs it (see Host): the memory of the module's minimum, when the host
# allows that many pages; the input after the cells, when alloc can make
# room for it; then the program, from the first cell after the input, until
# it halts: with 0, its bytes, when they fit in the memory; with 1, out of
# memory; with 2, no result.

# the cells cs, from the cell i on
def Cir.load(cs: List<&2, Cir.Cell>, +i: U32, m: Cir.Cells) -> Cir.Cells:
  match cs:
    case Nil{}:
      m
    case Con{c, rest}:
      Cir.load(rest, U32.inc(i), Cir.Cells.set(m, i, c))

# the output, as the host reads it (Wasm.run.output.if): its bytes when they
# fit in the memory, else a trap
def Cir.ended.output(fits: Bool, out: List<&2, Word(8n)>) -> Wa.Wasm.Outcome:
  match fits:
    case True{}:
      Wa.Wasm.Outcome.result{List.reverse(&2, Word(8n), out)}
    case False{}:
      Wa.Wasm.Outcome.trap{}

def Cir.ended.halt(zero: Bool, one: Bool, two: Bool, fits: Bool, out: List<&2, Word(8n)>) -> Wa.Wasm.Outcome:
  match zero one two:
    case True{} _ _:
      Cir.ended.output(fits, out)
    case False{} True{} _:
      Wa.Wasm.Outcome.out_of_memory{}
    case False{} False{} True{}:
      Wa.Wasm.Outcome.no_result{}
    case False{} False{} False{}:
      Wa.Wasm.Outcome.trap{}

# how a run ends, by how its program ended; past its end, run gives the
# status 2. At halt 0, the host checks that the output, its outn bytes at
# byte 20 × next, fits in the memory's pages (Wasm.run.output.n)
def Cir.ended(r: Cir.Out) -> Wa.Wasm.Outcome:
  match r:
    case Cir.Out.next{_}:
      Wa.Wasm.Outcome.no_result{}
    case Cir.Out.halt{+s, Cir.State{_, _, next, _, _, pages, _, _, out, outn}}:
      Cir.ended.halt(U32.is_eq(s, 0), U32.is_eq(s, 1), U32.is_eq(s, 2), Wa.Wasm.fits(pages, Cir.at(next), outn), out)
    case Cir.Out.out_of_memory{}:
      Wa.Wasm.Outcome.out_of_memory{}
    case Cir.Out.trap{}:
      Wa.Wasm.Outcome.trap{}
    case Cir.Out.not_done{}:
      Wa.Wasm.Outcome.not_done{}

# the first cell after the image's k cells whose first byte is past end:
# (end - 1) >> 4 + 1 is end / 16 rounded up, with no wrap, since end >= 16
def Cir.first(+k: U32, +end: U32) -> U32:
  Bool.pick(U32, U32.is_ge(Cir.at(U32.inc(k)), end), U32.inc(k), U32.inc(U32.shrn(U32.sub(end, 1), 4n)))

def Cir.alloc.grow(enough: Bool, can: Bool, p: U32, need: U32) -> Maybe<&2, U32>:
  match enough can:
    case True{} _:
      Some{p}
    case False{} True{}:
      Some{need}
    case False{} False{}:
      None{}

def Cir.alloc.end(bad: Bool, +end: U32, +p: U32, +lim: U32) -> Maybe<&2, U32>:
  match bad:
    case True{}:
      None{}
    case False{}:
      +need = Cir.pages(end)
      Cir.alloc.grow(U32.is_le(need, p), U32.is_le(need, lim), p, need)

# the pages of the memory after alloc(n) (Cir.alloc), when it holds p pages
# and may grow to lim: none when it gives -1
def Cir.alloc.pages(+k: U32, +n: U32, +p: U32, +lim: U32) -> Maybe<&2, U32>:
  +a = Cir.input.at(k)
  +end = U32.add(a, n)
  Cir.alloc.end(U32.is_lt(end, a) || U32.is_gt(end, 4294967280), end, p, lim)

def Cir.result.alloced(r: Maybe<&2, U32>, fuel: Nat, prog: Cir.Stmt, +regs: Nat, cells: List<&2, Cir.Cell>,
  +k: U32, +end: U32, +lim: U32, i: List<&2, Word(8n)>) -> Wa.Wasm.Outcome:
  match r:
    case None{}:
      Wa.Wasm.Outcome.out_of_memory{}
    case Some{p}:
      +first = Cir.first(k, end)
      Cir.ended(Cir.exec(fuel, prog, Cir.State{
        List.replicate(U32, regs, 0), Cir.load(cells, 1, Cir.Cells.none{}), first, first, k, p, lim, i, Nil{}, 0}))

def Cir.result.sized(n: Maybe<&2, U32>, fuel: Nat, prog: Cir.Stmt, +regs: Nat, cells: List<&2, Cir.Cell>,
  +k: U32, +p: U32, +lim: U32, +i: List<&2, Word(8n)>) -> Wa.Wasm.Outcome:
  match n:
    case None{}:
      Wa.Wasm.Outcome.out_of_memory{}
    case Some{+len}:
      Cir.result.alloced(Cir.alloc.pages(k, len, p, lim), fuel, prog, regs, cells, k,
        U32.add(Cir.input.at(k), len), lim, i)

def Cir.result.memory(ok: Bool, fuel: Nat, prog: Cir.Stmt, +regs: Nat, cells: List<&2, Cir.Cell>, +k: U32,
  +p: U32, +lim: U32, +i: List<&2, Word(8n)>) -> Wa.Wasm.Outcome:
  match ok:
    case False{}:
      Wa.Wasm.Outcome.out_of_memory{}
    case True{}:
      Cir.result.sized(Wa.Wasm.length32(i), fuel, prog, regs, cells, k, p, lim, i)

# what a run of the module of Cir.module(prog, regs, cells) on the input i
# with at most m pages gives, by Cir.exec with the fuel
def Cir.result(fuel: Nat, prog: Cir.Stmt, +regs: Nat, +cells: List<&2, Cir.Cell>, +i: List<&2, Word(8n)>, +m: U32) ->
  Wa.Wasm.Outcome:
  +k = Wasm.encode.len(Cir.Cell, cells)
  +p = Cir.pages(Cir.input.at(k))
  Cir.result.memory(U32.is_le(p, m), fuel, prog, regs, cells, k, p, Wa.Wasm.min(m, 65536), i)
