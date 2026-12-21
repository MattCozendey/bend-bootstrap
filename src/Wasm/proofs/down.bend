import Base
import ../../Shared/shared.bend as Sd
import ../shared/shared/syntax.bend as Sx
import ../shared/decode.bend as Dc
import ../i32/impl.bend as Old

# Down
# ====
#
# The module of the old model (Wasm/i32/impl.bend) that a module of the model
# (syntax.bend) stands for, when it is in the old model's subset; None when it
# is not. What the old syntax does not keep goes: a memarg's alignment, which
# must be at most the access's width, as the old decoder demands (spec 3.4.5),
# and the index of the one memory, which must be 0.

# Lists
# -----

# the item x, then the items xs
def cons(-A: Data, x: Maybe<&2, A>, xs: Maybe<&2, List<&2, A>>) -> Maybe<&2, List<&2, A>>:
  match x xs:
    case Some{y} Some{ys}:
      Some{Con{y, ys}}
    case _ _:
      None{}

# f of each item, when each is some
def each(~A: Data, ~B: Data, ~f: A -> Maybe<&2, B>, xs: List<&2, A>) -> Maybe<&2, List<&2, B>>:
  match xs:
    case Nil{}:
      Some{Nil{}}
    case Con{x, rest}:
      cons(B, f(x), each(~A, ~B, ~f, rest))

# x, when ok holds
def keep(-A: Data, ok: Bool, x: A) -> Maybe<&2, A>:
  match ok:
    case True{}:
      Some{x}
    case False{}:
      None{}

# Types
# -----

# the number of the types ts, when each is i32: a result type (spec 2.3.6) or
# the locals of a function
def results(ts: List<&2, Sx.Wasm.Valtype>) -> Maybe<&2, Nat>:
  match ts:
    case Nil{}:
      Some{0n}
    case Con{Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}, rest}:
      Maybe.map(&2, Nat, Nat, n => 1n+n, results(rest))
    case Con{_, _}:
      None{}

# a function type (spec 2.3.7), of i32 parameters and results
def functype(ft: Sx.Wasm.Functype) -> Maybe<&2, Old.Wasm.Type>:
  match ft:
    case Sx.Wasm.Functype{ps, rs}:
      Maybe.bind(&2, Nat, Old.Wasm.Type, results(ps), p =>
        Maybe.map(&2, Nat, Old.Wasm.Type, q => Old.Wasm.Type{p, q}, results(rs)))

# a block type (spec 2.4.8): of no values, of one i32 result, or of a type
# index
def blocktype(bt: Sx.Wasm.Blocktype) -> Maybe<&2, Old.Wasm.Blocktype>:
  match bt:
    case Sx.Wasm.Blocktype.empty{}:
      Some{Old.Wasm.Blocktype.empty{}}
    case Sx.Wasm.Blocktype.value{Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}}:
      Some{Old.Wasm.Blocktype.i32{}}
    case Sx.Wasm.Blocktype.index{x}:
      Some{Old.Wasm.Blocktype.index{x}}
    case _:
      None{}

# Instructions
# ------------

# a binary operator on i32 (spec 2.4.1), of those the old model has
def binop(op: Sx.Wasm.Binop) -> Maybe<&2, Old.Wasm.Op>:
  match op:
    case Sx.Wasm.Binop.add{}:
      Some{Old.Wasm.Op.add{}}
    case Sx.Wasm.Binop.sub{}:
      Some{Old.Wasm.Op.sub{}}
    case Sx.Wasm.Binop.and{}:
      Some{Old.Wasm.Op.and{}}
    case Sx.Wasm.Binop.or{}:
      Some{Old.Wasm.Op.or{}}
    case Sx.Wasm.Binop.shl{}:
      Some{Old.Wasm.Op.shl{}}
    case Sx.Wasm.Binop.shr{False{}}:
      Some{Old.Wasm.Op.shr_u{}}
    case _:
      None{}

# a comparison of i32 (spec 2.4.1), of those the old model has
def relop(op: Sx.Wasm.Relop) -> Maybe<&2, Old.Wasm.Op>:
  match op:
    case Sx.Wasm.Relop.eq{}:
      Some{Old.Wasm.Op.eq{}}
    case Sx.Wasm.Relop.ne{}:
      Some{Old.Wasm.Op.ne{}}
    case Sx.Wasm.Relop.lt{False{}}:
      Some{Old.Wasm.Op.lt_u{}}
    case Sx.Wasm.Relop.gt{False{}}:
      Some{Old.Wasm.Op.gt_u{}}
    case Sx.Wasm.Relop.le{False{}}:
      Some{Old.Wasm.Op.le_u{}}
    case Sx.Wasm.Relop.ge{False{}}:
      Some{Old.Wasm.Op.ge_u{}}
    case _:
      None{}

def offset(ok: Bool, w: Maybe<&2, Word(32n)>) -> Maybe<&2, U32>:
  match ok w:
    case True{} Some{v}:
      Some{U32{v}}
    case _ _:
      None{}

# the offset of a memarg (spec 2.4.6) of memory 0, of an alignment at most
# max, and of an offset below 2^32
def memarg(ma: Sx.Wasm.Memarg, +max: U32) -> Maybe<&2, U32>:
  match ma:
    case Sx.Wasm.Memarg{x, align, o}:
      offset(U32.is_zero(x) && U32.is_le(align, max), Dc.Wasm.word.fit(32n, 64n, o))

# i32.load and i32.load8_u (spec 2.4.6)
def load(pack: Maybe<&2, Sx.Wasm.Pack>, ma: Sx.Wasm.Memarg) -> Maybe<&2, Old.Wasm.Instr>:
  match pack:
    case None{}:
      Maybe.map(&2, U32, Old.Wasm.Instr, o => Old.Wasm.Instr.load{o}, memarg(ma, 2))
    case Some{Sx.Wasm.Pack{8n, False{}}}:
      Maybe.map(&2, U32, Old.Wasm.Instr, o => Old.Wasm.Instr.load8_u{o}, memarg(ma, 0))
    case Some{_}:
      None{}

# i32.store and i32.store8 (spec 2.4.6)
def store(bits: Maybe<&2, Nat>, ma: Sx.Wasm.Memarg) -> Maybe<&2, Old.Wasm.Instr>:
  match bits:
    case None{}:
      Maybe.map(&2, U32, Old.Wasm.Instr, o => Old.Wasm.Instr.store{o}, memarg(ma, 2))
    case Some{8n}:
      Maybe.map(&2, U32, Old.Wasm.Instr, o => Old.Wasm.Instr.store8{o}, memarg(ma, 0))
    case Some{_}:
      None{}

# an instruction that is not structured (spec 2.4)
def instr(i: Sx.Wasm.Instr) -> Maybe<&2, Old.Wasm.Instr>:
  match i:
    case Sx.Wasm.Instr.const{Sx.Wasm.Value.i32{n}}:
      Some{Old.Wasm.Instr.const{n}}
    case Sx.Wasm.Instr.local_get{x}:
      Some{Old.Wasm.Instr.local_get{x}}
    case Sx.Wasm.Instr.local_set{x}:
      Some{Old.Wasm.Instr.local_set{x}}
    case Sx.Wasm.Instr.local_tee{x}:
      Some{Old.Wasm.Instr.local_tee{x}}
    case Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, op}:
      Maybe.map(&2, Old.Wasm.Op, Old.Wasm.Instr, o => Old.Wasm.Instr.op{o}, binop(op))
    case Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i32{}, op}:
      Maybe.map(&2, Old.Wasm.Op, Old.Wasm.Instr, o => Old.Wasm.Instr.op{o}, relop(op))
    case Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i32{}}:
      Some{Old.Wasm.Instr.eqz{}}
    case Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i32{}, pack, ma}:
      load(pack, ma)
    case Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i32{}, bits, ma}:
      store(bits, ma)
    case Sx.Wasm.Instr.memory_size{+x}:
      keep(Old.Wasm.Instr, U32.is_zero(x), Old.Wasm.Instr.memory_size{})
    case Sx.Wasm.Instr.memory_grow{+x}:
      keep(Old.Wasm.Instr, U32.is_zero(x), Old.Wasm.Instr.memory_grow{})
    case Sx.Wasm.Instr.br{l}:
      Some{Old.Wasm.Instr.br{l}}
    case Sx.Wasm.Instr.br_if{l}:
      Some{Old.Wasm.Instr.br_if{l}}
    case Sx.Wasm.Instr.br_table{ls, d}:
      Some{Old.Wasm.Instr.br_table{ls, d}}
    case Sx.Wasm.Instr.call{x}:
      Some{Old.Wasm.Instr.call{x}}
    case _:
      None{}

# a block, or a loop when loop holds, of its block type and body
def block(loop: Bool, bt: Maybe<&2, Old.Wasm.Blocktype>, body: Maybe<&2, List<&2, Old.Wasm.Instr>>) -> Maybe<&2, Old.Wasm.Instr>:
  match bt body:
    case Some{t} Some{b}:
      Some{Old.Wasm.decode.closed(loop, t, b)}
    case _ _:
      None{}

# instructions (spec 2.4), with the bodies of their blocks and loops
def instrs(xs: List<&2, Sx.Wasm.Instr>) -> Maybe<&2, List<&2, Old.Wasm.Instr>>:
  match xs:
    case Nil{}:
      Some{Nil{}}
    case Con{Sx.Wasm.Instr.block{bt, body}, rest}:
      cons(Old.Wasm.Instr, block(False{}, blocktype(bt), instrs(body)), instrs(rest))
    case Con{Sx.Wasm.Instr.loop{bt, body}, rest}:
      cons(Old.Wasm.Instr, block(True{}, blocktype(bt), instrs(body)), instrs(rest))
    case Con{i, rest}:
      cons(Old.Wasm.Instr, instr(i), instrs(rest))

# Modules
# -------

# a function (spec 2.5.3) of i32 locals
def func(f: Sx.Wasm.Func) -> Maybe<&2, Old.Wasm.Func>:
  match f:
    case Sx.Wasm.Func{x, ls, body}:
      Maybe.bind(&2, Nat, Old.Wasm.Func, results(ls), n =>
        Maybe.map(&2, List<&2, Old.Wasm.Instr>, Old.Wasm.Func, b => Old.Wasm.Func{x, n, b}, instrs(body)))

# an export (spec 2.5.11) of a function, or of memory 0
def export(e: Sx.Wasm.Export) -> Maybe<&2, Old.Wasm.Export>:
  match e:
    case Sx.Wasm.Export{n, Sx.Wasm.Externidx.func{x}}:
      Some{Old.Wasm.Export.func{n, x}}
    case Sx.Wasm.Export{n, Sx.Wasm.Externidx.memory{+x}}:
      keep(Old.Wasm.Export, U32.is_zero(x), Old.Wasm.Export.memory{n})
    case _:
      None{}

def limits(w: Maybe<&2, Word(32n)>) -> Maybe<&2, Maybe<&2, Old.Wasm.Limits>>:
  match w:
    case Some{v}:
      Some{Some{Old.Wasm.Limits{U32{v}}}}
    case None{}:
      None{}

# the memories (spec 2.5.5): none, or one of 32-bit addresses, of a minimum
# below 2^32 and no maximum
def memory(ms: List<&2, Sx.Wasm.Memtype>) -> Maybe<&2, Maybe<&2, Old.Wasm.Limits>>:
  match ms:
    case Nil{}:
      Some{None{}}
    case Con{Sx.Wasm.Memtype{Sx.Wasm.Addrtype.i32{}, Sx.Wasm.Limits{min, None{}}}, Nil{}}:
      limits(Dc.Wasm.word.fit(32n, 64n, min))
    case _:
      None{}

# the data segments (spec 2.5.8): none, or one, active in memory 0 at the
# offset of the constant expression i32.const n
def data(ds: List<&2, Sx.Wasm.Data>) -> Maybe<&2, Maybe<&2, Old.Wasm.Segment>>:
  match ds:
    case Nil{}:
      Some{None{}}
    case Con{Sx.Wasm.Data{bs, Sx.Wasm.Mode.active{+x, [Sx.Wasm.Instr.const{Sx.Wasm.Value.i32{n}}]}}, Nil{}}:
      keep(Maybe<&2, Old.Wasm.Segment>, U32.is_zero(x), Some{Old.Wasm.Segment{n, bs}})
    case _:
      None{}

def module.of(
  ts: Maybe<&2, List<&2, Old.Wasm.Type>>,
  fs: Maybe<&2, List<&2, Old.Wasm.Func>>,
  mem: Maybe<&2, Maybe<&2, Old.Wasm.Limits>>,
  es: Maybe<&2, List<&2, Old.Wasm.Export>>,
  seg: Maybe<&2, Maybe<&2, Old.Wasm.Segment>>
) -> Maybe<&2, Old.Wasm.Module>:
  match ts fs mem es seg:
    case Some{ts} Some{fs} Some{mem} Some{es} Some{seg}:
      Some{Old.Wasm.Module{ts, fs, mem, es, seg}}
    case _ _ _ _ _:
      None{}

# a module (spec 2.5) of no tables, globals, tags, element segments or start
# function
def module(m: Sx.Wasm.Module) -> Maybe<&2, Old.Wasm.Module>:
  match m:
    case Sx.Wasm.Module{ts, fs, Nil{}, ms, Nil{}, Nil{}, Nil{}, ds, None{}, es}:
      module.of(each(~Sx.Wasm.Functype, ~Old.Wasm.Type, ~functype, ts), each(~Sx.Wasm.Func, ~Old.Wasm.Func, ~func, fs),
        memory(ms), each(~Sx.Wasm.Export, ~Old.Wasm.Export, ~export, es), data(ds))
    case _:
      None{}
