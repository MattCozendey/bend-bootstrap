import Base
import ../shared/shared/syntax.bend as Sx
import ../shared/shared/memory.bend as Mm
import ../shared/exec.bend as Ex
import ../i32/impl.bend as Old

# Run: the relation
# =================
#
# The state of the old model (Wasm/i32/impl.bend) that a state of the model
# (exec.bend) stands for. old.x gives it for every x; ok.x, a type, says
# that x is in the old model's subset, where the two models step alike: its
# values are i32s, its code is of the old model's instructions, of memory 0,
# and its store has one 32-bit memory of no maximum.

# a Bool that holds
def T(b: Bool) -> Data:
  match b:
    case True{}:
      Unit
    case False{}:
      Empty

# both facts hold (a pair that, as Data, a proof may use again)
def Both(-A: Data, -B: Data) -> Data:
  Sigma<&2, &2, A, _ => B>

# Values
# ------

def old.value(v: Sx.Wasm.Value) -> U32:
  match v:
    case Sx.Wasm.Value.i32{n}:
      n
    case _:
      0

def ok.value(v: Sx.Wasm.Value) -> Data:
  match v:
    case Sx.Wasm.Value.i32{_}:
      Unit
    case _:
      Empty

def old.values(vs: List<&2, Sx.Wasm.Value>) -> List<&2, U32>:
  match vs:
    case Nil{}:
      Nil{}
    case Con{v, rest}:
      Con{old.value(v), old.values(rest)}

def ok.values(vs: List<&2, Sx.Wasm.Value>) -> Data:
  match vs:
    case Nil{}:
      Unit
    case Con{v, rest}:
      Both(ok.value(v), ok.values(rest))

# the types are i32s
def ok.i32s(ts: List<&2, Sx.Wasm.Valtype>) -> Data:
  match ts:
    case Nil{}:
      Unit
    case Con{Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}, rest}:
      ok.i32s(rest)
    case Con{_, _}:
      Empty

# Code
# ----

def old.binop(op: Sx.Wasm.Binop) -> Old.Wasm.Op:
  match op:
    case Sx.Wasm.Binop.add{}:
      Old.Wasm.Op.add{}
    case Sx.Wasm.Binop.sub{}:
      Old.Wasm.Op.sub{}
    case Sx.Wasm.Binop.and{}:
      Old.Wasm.Op.and{}
    case Sx.Wasm.Binop.or{}:
      Old.Wasm.Op.or{}
    case Sx.Wasm.Binop.shl{}:
      Old.Wasm.Op.shl{}
    case Sx.Wasm.Binop.shr{_}:
      Old.Wasm.Op.shr_u{}
    case _:
      Old.Wasm.Op.add{}

def ok.binop(op: Sx.Wasm.Binop) -> Data:
  match op:
    case Sx.Wasm.Binop.add{}:
      Unit
    case Sx.Wasm.Binop.sub{}:
      Unit
    case Sx.Wasm.Binop.and{}:
      Unit
    case Sx.Wasm.Binop.or{}:
      Unit
    case Sx.Wasm.Binop.shl{}:
      Unit
    case Sx.Wasm.Binop.shr{s}:
      T(Bool.not(s))
    case _:
      Empty

def old.relop(op: Sx.Wasm.Relop) -> Old.Wasm.Op:
  match op:
    case Sx.Wasm.Relop.eq{}:
      Old.Wasm.Op.eq{}
    case Sx.Wasm.Relop.ne{}:
      Old.Wasm.Op.ne{}
    case Sx.Wasm.Relop.lt{_}:
      Old.Wasm.Op.lt_u{}
    case Sx.Wasm.Relop.gt{_}:
      Old.Wasm.Op.gt_u{}
    case Sx.Wasm.Relop.le{_}:
      Old.Wasm.Op.le_u{}
    case Sx.Wasm.Relop.ge{_}:
      Old.Wasm.Op.ge_u{}
    case _:
      Old.Wasm.Op.eq{}

def ok.relop(op: Sx.Wasm.Relop) -> Data:
  match op:
    case Sx.Wasm.Relop.eq{}:
      Unit
    case Sx.Wasm.Relop.ne{}:
      Unit
    case Sx.Wasm.Relop.lt{s}:
      T(Bool.not(s))
    case Sx.Wasm.Relop.gt{s}:
      T(Bool.not(s))
    case Sx.Wasm.Relop.le{s}:
      T(Bool.not(s))
    case Sx.Wasm.Relop.ge{s}:
      T(Bool.not(s))
    case _:
      Empty

def old.load(pack: Maybe<&2, Sx.Wasm.Pack>, o: U32) -> Old.Wasm.Instr:
  match pack:
    case None{}:
      Old.Wasm.Instr.load{o}
    case Some{_}:
      Old.Wasm.Instr.load8_u{o}

def ok.pack(pack: Maybe<&2, Sx.Wasm.Pack>) -> Data:
  match pack:
    case None{}:
      Unit
    case Some{Sx.Wasm.Pack{k, s}}:
      Both({k == 8n : Nat}, T(Bool.not(s)))

def old.store(bits: Maybe<&2, Nat>, o: U32) -> Old.Wasm.Instr:
  match bits:
    case None{}:
      Old.Wasm.Instr.store{o}
    case Some{_}:
      Old.Wasm.Instr.store8{o}

def ok.bits(bits: Maybe<&2, Nat>) -> Data:
  match bits:
    case None{}:
      Unit
    case Some{k}:
      {k == 8n : Nat}

# an instruction that is not a block or a loop
def old.instr(i: Sx.Wasm.Instr) -> Old.Wasm.Instr:
  match i:
    case Sx.Wasm.Instr.const{v}:
      Old.Wasm.Instr.const{old.value(v)}
    case Sx.Wasm.Instr.local_get{x}:
      Old.Wasm.Instr.local_get{x}
    case Sx.Wasm.Instr.local_set{x}:
      Old.Wasm.Instr.local_set{x}
    case Sx.Wasm.Instr.local_tee{x}:
      Old.Wasm.Instr.local_tee{x}
    case Sx.Wasm.Instr.binop{_, op}:
      Old.Wasm.Instr.op{old.binop(op)}
    case Sx.Wasm.Instr.relop{_, op}:
      Old.Wasm.Instr.op{old.relop(op)}
    case Sx.Wasm.Instr.eqz{_}:
      Old.Wasm.Instr.eqz{}
    case Sx.Wasm.Instr.load{_, pack, Sx.Wasm.Memarg{_, _, o}}:
      old.load(pack, Ex.Wasm.u32(o))
    case Sx.Wasm.Instr.store{_, bits, Sx.Wasm.Memarg{_, _, o}}:
      old.store(bits, Ex.Wasm.u32(o))
    case Sx.Wasm.Instr.memory_size{_}:
      Old.Wasm.Instr.memory_size{}
    case Sx.Wasm.Instr.memory_grow{_}:
      Old.Wasm.Instr.memory_grow{}
    case Sx.Wasm.Instr.br{l}:
      Old.Wasm.Instr.br{l}
    case Sx.Wasm.Instr.br_if{l}:
      Old.Wasm.Instr.br_if{l}
    case Sx.Wasm.Instr.br_table{ls, d}:
      Old.Wasm.Instr.br_table{ls, d}
    case Sx.Wasm.Instr.call{x}:
      Old.Wasm.Instr.call{x}
    case _:
      Old.Wasm.Instr.eqz{}

def ok.instr(i: Sx.Wasm.Instr) -> Data:
  match i:
    case Sx.Wasm.Instr.const{Sx.Wasm.Value.i32{_}}:
      Unit
    case Sx.Wasm.Instr.local_get{_}:
      Unit
    case Sx.Wasm.Instr.local_set{_}:
      Unit
    case Sx.Wasm.Instr.local_tee{_}:
      Unit
    case Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i32{}, op}:
      ok.binop(op)
    case Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i32{}, op}:
      ok.relop(op)
    case Sx.Wasm.Instr.eqz{Sx.Wasm.Numtype.i32{}}:
      Unit
    case Sx.Wasm.Instr.load{Sx.Wasm.Numtype.i32{}, pack, Sx.Wasm.Memarg{x, _, _}}:
      Both(ok.pack(pack), {x == 0 : U32})
    case Sx.Wasm.Instr.store{Sx.Wasm.Numtype.i32{}, bits, Sx.Wasm.Memarg{x, _, _}}:
      Both(ok.bits(bits), {x == 0 : U32})
    case Sx.Wasm.Instr.memory_size{x}:
      {x == 0 : U32}
    case Sx.Wasm.Instr.memory_grow{x}:
      {x == 0 : U32}
    case Sx.Wasm.Instr.br{_}:
      Unit
    case Sx.Wasm.Instr.br_if{_}:
      Unit
    case Sx.Wasm.Instr.br_table{_, _}:
      Unit
    case Sx.Wasm.Instr.call{_}:
      Unit
    case _:
      Empty

def old.blocktype(bt: Sx.Wasm.Blocktype) -> Old.Wasm.Blocktype:
  match bt:
    case Sx.Wasm.Blocktype.empty{}:
      Old.Wasm.Blocktype.empty{}
    case Sx.Wasm.Blocktype.value{_}:
      Old.Wasm.Blocktype.i32{}
    case Sx.Wasm.Blocktype.index{x}:
      Old.Wasm.Blocktype.index{x}

def ok.blocktype(bt: Sx.Wasm.Blocktype) -> Data:
  match bt:
    case Sx.Wasm.Blocktype.empty{}:
      Unit
    case Sx.Wasm.Blocktype.value{Sx.Wasm.Valtype.num{Sx.Wasm.Numtype.i32{}}}:
      Unit
    case Sx.Wasm.Blocktype.index{_}:
      Unit
    case _:
      Empty

def old.instrs(xs: List<&2, Sx.Wasm.Instr>) -> List<&2, Old.Wasm.Instr>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{Sx.Wasm.Instr.block{bt, body}, rest}:
      Con{Old.Wasm.Instr.block{old.blocktype(bt), old.instrs(body)}, old.instrs(rest)}
    case Con{Sx.Wasm.Instr.loop{bt, body}, rest}:
      Con{Old.Wasm.Instr.loop{old.blocktype(bt), old.instrs(body)}, old.instrs(rest)}
    case Con{i, rest}:
      Con{old.instr(i), old.instrs(rest)}

def ok.instrs(xs: List<&2, Sx.Wasm.Instr>) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{Sx.Wasm.Instr.block{bt, body}, rest}:
      Both(ok.blocktype(bt), Both(ok.instrs(body), ok.instrs(rest)))
    case Con{Sx.Wasm.Instr.loop{bt, body}, rest}:
      Both(ok.blocktype(bt), Both(ok.instrs(body), ok.instrs(rest)))
    case Con{i, rest}:
      Both(ok.instr(i), ok.instrs(rest))

# Frames
# ------

def old.loop(l: Maybe<&2, List<&2, Sx.Wasm.Instr>>) -> Maybe<&2, List<&2, Old.Wasm.Instr>>:
  match l:
    case None{}:
      None{}
    case Some{body}:
      Some{old.instrs(body)}

def ok.loop(l: Maybe<&2, List<&2, Sx.Wasm.Instr>>) -> Data:
  match l:
    case None{}:
      Unit
    case Some{body}:
      ok.instrs(body)

def old.label(l: Ex.Wasm.Label) -> Old.Wasm.Label:
  match l:
    case Ex.Wasm.Label{a, loop, rest, h, _}:
      Old.Wasm.Label{a, old.loop(loop), old.instrs(rest), h}

def ok.label(l: Ex.Wasm.Label) -> Data:
  match l:
    case Ex.Wasm.Label{_, loop, rest, _, _}:
      Both(ok.loop(loop), ok.instrs(rest))

def old.labels(ls: List<&2, Ex.Wasm.Label>) -> List<&2, Old.Wasm.Label>:
  match ls:
    case Nil{}:
      Nil{}
    case Con{l, rest}:
      Con{old.label(l), old.labels(rest)}

def ok.labels(ls: List<&2, Ex.Wasm.Label>) -> Data:
  match ls:
    case Nil{}:
      Unit
    case Con{l, rest}:
      Both(ok.label(l), ok.labels(rest))

def old.frame(f: Ex.Wasm.Frame) -> Old.Wasm.Frame:
  match f:
    case Ex.Wasm.Frame{code, labels, results, stack, locals}:
      Old.Wasm.Frame{old.instrs(code), old.labels(labels), results, old.values(stack), old.values(locals)}

def ok.frame(f: Ex.Wasm.Frame) -> Data:
  match f:
    case Ex.Wasm.Frame{code, labels, _, stack, locals}:
      Both(ok.instrs(code), Both(ok.labels(labels), Both(ok.values(stack), ok.values(locals))))

def old.frames(fs: List<&2, Ex.Wasm.Frame>) -> List<&2, Old.Wasm.Frame>:
  match fs:
    case Nil{}:
      Nil{}
    case Con{f, rest}:
      Con{old.frame(f), old.frames(rest)}

def ok.frames(fs: List<&2, Ex.Wasm.Frame>) -> Data:
  match fs:
    case Nil{}:
      Unit
    case Con{f, rest}:
      Both(ok.frame(f), ok.frames(rest))

# Memory
# ------

def old.bytes(m: Mm.Wasm.Bytes) -> Old.Wasm.Bytes:
  match m:
    case Mm.Wasm.Bytes.zero{}:
      Old.Wasm.Bytes.zero{}
    case Mm.Wasm.Bytes.byte{b}:
      Old.Wasm.Bytes.byte{b}
    case Mm.Wasm.Bytes.node{lo, hi}:
      Old.Wasm.Bytes.node{old.bytes(lo), old.bytes(hi)}

def old.mems(lim: U32, ms: List<&2, Mm.Wasm.Mem>, gs: List<&2, Bool>) -> Old.Wasm.Memory:
  match ms:
    case Con{Mm.Wasm.Mem{_, pages, _, bytes}, _}:
      Old.Wasm.Memory{Ex.Wasm.u32(pages), lim, gs, old.bytes(bytes)}
    case Nil{}:
      Old.Wasm.Memory{0, lim, gs, Old.Wasm.Bytes.zero{}}

# the old memory of the store, whose growth stops at lim pages
def old.mem(lim: U32, s: Ex.Wasm.Store) -> Old.Wasm.Memory:
  match s:
    case Ex.Wasm.Store{_, ms, _, _, _, _, gs, _}:
      old.mems(lim, ms, gs)

def ok.mems(ms: List<&2, Mm.Wasm.Mem>) -> Data:
  match ms:
    case Con{Mm.Wasm.Mem{False{}, _, None{}, _}, Nil{}}:
      Unit
    case _:
      Empty

def ok.store(s: Ex.Wasm.Store) -> Data:
  match s:
    case Ex.Wasm.Store{_, ms, _, _, _, _, _, _}:
      ok.mems(ms)

# the growth limit, in pages, of the memory of a run of fx
def lim(fx: Ex.Wasm.Fixed) -> U32:
  Ex.Wasm.limit32(Ex.Wasm.Fixed.pages(fx), None{})

# Steps
# -----

def old.step(lim: U32, st: Ex.Wasm.Step) -> Old.Wasm.Step:
  match st:
    case Ex.Wasm.Step.next{f, s}:
      Old.Wasm.Step.next{old.frame(f), old.mem(lim, s)}
    case Ex.Wasm.Step.call{callee, caller, s}:
      Old.Wasm.Step.call{old.frame(callee), old.frame(caller), old.mem(lim, s)}
    case Ex.Wasm.Step.tail{_, s}:
      Old.Wasm.Step.trap{old.mem(lim, s)}
    case Ex.Wasm.Step.done{rs, s}:
      Old.Wasm.Step.done{old.values(rs), old.mem(lim, s)}
    case Ex.Wasm.Step.trap{s}:
      Old.Wasm.Step.trap{old.mem(lim, s)}
    case Ex.Wasm.Step.throw{_, s}:
      Old.Wasm.Step.trap{old.mem(lim, s)}

def ok.step(st: Ex.Wasm.Step) -> Data:
  match st:
    case Ex.Wasm.Step.next{f, s}:
      Both(ok.frame(f), ok.store(s))
    case Ex.Wasm.Step.call{callee, caller, s}:
      Both(ok.frame(callee), Both(ok.frame(caller), ok.store(s)))
    case Ex.Wasm.Step.tail{_, _}:
      Empty
    case Ex.Wasm.Step.done{rs, s}:
      Both(ok.values(rs), ok.store(s))
    case Ex.Wasm.Step.trap{s}:
      ok.store(s)
    case Ex.Wasm.Step.throw{_, _}:
      Empty

# a step of the model that stands for the old step o
def sim.step(lim: U32, st: Ex.Wasm.Step, o: Old.Wasm.Step) -> Data:
  Both({old.step(lim, st) == o : Old.Wasm.Step}, ok.step(st))

# Modules
# -------

def old.functype(t: Sx.Wasm.Functype) -> Old.Wasm.Type:
  match t:
    case Sx.Wasm.Functype{ps, qs}:
      Old.Wasm.Type{List.length(&2, Sx.Wasm.Valtype, ps), List.length(&2, Sx.Wasm.Valtype, qs)}

def old.types(ts: List<&2, Sx.Wasm.Functype>) -> List<&2, Old.Wasm.Type>:
  match ts:
    case Nil{}:
      Nil{}
    case Con{t, rest}:
      Con{old.functype(t), old.types(rest)}

def old.func(f: Sx.Wasm.Func) -> Old.Wasm.Func:
  match f:
    case Sx.Wasm.Func{x, ls, body}:
      Old.Wasm.Func{x, List.length(&2, Sx.Wasm.Valtype, ls), old.instrs(body)}

def ok.func(f: Sx.Wasm.Func) -> Data:
  match f:
    case Sx.Wasm.Func{_, ls, body}:
      Both(ok.i32s(ls), ok.instrs(body))

def old.funcs(fs: List<&2, Sx.Wasm.Func>) -> List<&2, Old.Wasm.Func>:
  match fs:
    case Nil{}:
      Nil{}
    case Con{f, rest}:
      Con{old.func(f), old.funcs(rest)}

def ok.funcs(fs: List<&2, Sx.Wasm.Func>) -> Data:
  match fs:
    case Nil{}:
      Unit
    case Con{f, rest}:
      Both(ok.func(f), ok.funcs(rest))
