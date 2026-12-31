# Facts about Wasm: a step that does not see the engine's bits
# ============================================================
#
# Where an instruction on floats gives a NaN, the engine chooses its bits (exec.bend:
# Wasm.out). Our code gives each such NaN the bits 0x7fc00000 at once (Canon), so what it
# computes does not depend on them. Blind.step is a step of the model that leaves the
# engine's bits alone: an instruction on floats with Canon after it is one step to the
# end of Canon, then a nop for each instruction of Canon. The other instructions of our
# code do what they do in the model. blind_ok.bend: a run by these steps is a run of
# the model, for all bits.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/f32.bend as F32
import ../../Model/shared/shared/syntax.bend as Sx
import ../../Model/shared/exec.bend as Ex
import ../flo.bend as Fo
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/nums.bend as Nu

# The code after an instruction on floats
# ---------------------------------------

def Flo.instr(o: F32.Flo) -> Sx.Wasm.Instr:
  match o:
    case F32.Flo.add{}:
      Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.f32{}, Sx.Wasm.Binop.add{}}
    case F32.Flo.sub{}:
      Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.f32{}, Sx.Wasm.Binop.sub{}}
    case F32.Flo.mul{}:
      Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.f32{}, Sx.Wasm.Binop.mul{}}
    case F32.Flo.div{}:
      Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.f32{}, Sx.Wasm.Binop.fdiv{}}
    case F32.Flo.sqrt{}:
      Sx.Wasm.Instr.unop{Sx.Wasm.Numtype.f32{}, Sx.Wasm.Unop.sqrt{}}
    case F32.Flo.floor{}:
      Sx.Wasm.Instr.unop{Sx.Wasm.Numtype.f32{}, Sx.Wasm.Unop.floor{}}
    case F32.Flo.ceil{}:
      Sx.Wasm.Instr.unop{Sx.Wasm.Numtype.f32{}, Sx.Wasm.Unop.ceil{}}
    case F32.Flo.trunc{}:
      Sx.Wasm.Instr.unop{Sx.Wasm.Numtype.f32{}, Sx.Wasm.Unop.trunc{}}
    case F32.Flo.convert{}:
      Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.f32{}, Sx.Wasm.Cvtop.convert{False{}}, Sx.Wasm.Numtype.i32{}}

# with the local t
def Is.instr(i: Fo.Is, t: U32) -> Sx.Wasm.Instr:
  match i:
    case Fo.Is.op{o}:
      Flo.instr(o)
    case Fo.Is.wrap{}:
      Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Cvtop.wrap{}, Sx.Wasm.Numtype.i64{}}
    case Fo.Is.from{}:
      Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.f32{}, Sx.Wasm.Cvtop.reinterpret{}, Sx.Wasm.Numtype.i32{}}
    case Fo.Is.set{}:
      Sx.Wasm.Instr.local_set{t}
    case Fo.Is.bits{}:
      Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i32{}, Sx.Wasm.Cvtop.reinterpret{}, Sx.Wasm.Numtype.f32{}}
    case Fo.Is.wide{}:
      Sx.Wasm.Instr.cvtop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Cvtop.extend{False{}}, Sx.Wasm.Numtype.i32{}}
    case Fo.Is.tee{}:
      Sx.Wasm.Instr.local_tee{t}
    case Fo.Is.get{}:
      Sx.Wasm.Instr.local_get{t}
    case Fo.Is.num{hi, lo}:
      Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{H.W64(hi, lo)}}
    case Fo.Is.and{}:
      Sx.Wasm.Instr.binop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Binop.and{}}
    case Fo.Is.less{}:
      Sx.Wasm.Instr.relop{Sx.Wasm.Numtype.i64{}, Sx.Wasm.Relop.lt{False{}}}
    case Fo.Is.pick{}:
      Sx.Wasm.Instr.select{None{}}

def Is.code(js: List<&2, Fo.Is>, +t: U32, k: List<&2, Sx.Wasm.Instr>) -> List<&2, Sx.Wasm.Instr>:
  match js:
    case Nil{}:
      k
    case Con{i, rest}:
      Con{Is.instr(i, t), Is.code(rest, t, k)}

def Num.is_i32(t: Sx.Wasm.Numtype) -> Bool:
  match t:
    case Sx.Wasm.Numtype.i32{}:
      True{}
    case _:
      False{}

def Num.is_i64(t: Sx.Wasm.Numtype) -> Bool:
  match t:
    case Sx.Wasm.Numtype.i64{}:
      True{}
    case _:
      False{}

def Num.is_f32(t: Sx.Wasm.Numtype) -> Bool:
  match t:
    case Sx.Wasm.Numtype.f32{}:
      True{}
    case _:
      False{}

def Is.at_bits(x: Sx.Wasm.Instr) -> Bool:
  match x:
    case Sx.Wasm.Instr.cvtop{t, Sx.Wasm.Cvtop.reinterpret{}, u}:
      Bool.and(Num.is_i32(t), Num.is_f32(u))
    case _:
      False{}

def Is.at_wide(x: Sx.Wasm.Instr) -> Bool:
  match x:
    case Sx.Wasm.Instr.cvtop{t, Sx.Wasm.Cvtop.extend{False{}}, u}:
      Bool.and(Num.is_i64(t), Num.is_i32(u))
    case _:
      False{}

def Is.at_tee(x: Sx.Wasm.Instr, t: U32) -> Bool:
  match x:
    case Sx.Wasm.Instr.local_tee{u}:
      U32.is_eq(u, t)
    case _:
      False{}

def Is.at_get(x: Sx.Wasm.Instr, t: U32) -> Bool:
  match x:
    case Sx.Wasm.Instr.local_get{u}:
      U32.is_eq(u, t)
    case _:
      False{}

def Is.at_num(x: Sx.Wasm.Instr, hi: U32, lo: U32) -> Bool:
  match x:
    case Sx.Wasm.Instr.const{Sx.Wasm.Value.i64{w}}:
      Cmp.is_eq(Word.cmp(Nu.n64(), w, H.W64(hi, lo)))
    case _:
      False{}

def Is.at_and(x: Sx.Wasm.Instr) -> Bool:
  match x:
    case Sx.Wasm.Instr.binop{t, Sx.Wasm.Binop.and{}}:
      Num.is_i64(t)
    case _:
      False{}

def Is.at_less(x: Sx.Wasm.Instr) -> Bool:
  match x:
    case Sx.Wasm.Instr.relop{t, Sx.Wasm.Relop.lt{False{}}}:
      Num.is_i64(t)
    case _:
      False{}

def Is.at_pick(x: Sx.Wasm.Instr) -> Bool:
  match x:
    case Sx.Wasm.Instr.select{None{}}:
      True{}
    case _:
      False{}

# whether x is i
def Is.at(i: Fo.Is, t: U32, x: Sx.Wasm.Instr) -> Bool:
  match i:
    case Fo.Is.bits{}:
      Is.at_bits(x)
    case Fo.Is.wide{}:
      Is.at_wide(x)
    case Fo.Is.tee{}:
      Is.at_tee(x, t)
    case Fo.Is.get{}:
      Is.at_get(x, t)
    case Fo.Is.num{hi, lo}:
      Is.at_num(x, hi, lo)
    case Fo.Is.and{}:
      Is.at_and(x)
    case Fo.Is.less{}:
      Is.at_less(x)
    case Fo.Is.pick{}:
      Is.at_pick(x)
    # Canon has no other
    case _:
      False{}

def After.if(b: Bool, r: Maybe<&2, List<&2, Sx.Wasm.Instr>>) -> Maybe<&2, List<&2, Sx.Wasm.Instr>>:
  match b:
    case True{}:
      r
    case False{}:
      None{}

# the code after the instructions js
def After(js: List<&2, Fo.Is>, +t: U32, k: List<&2, Sx.Wasm.Instr>) -> Maybe<&2, List<&2, Sx.Wasm.Instr>>:
  match js k:
    case Nil{} k2:
      Some{k2}
    case Con{_, _} Nil{}:
      None{}
    case Con{i, js2} Con{x, k2}:
      After.if(Is.at(i, t, x), After(js2, t, k2))

# the local of the Canon that the code k begins with
def Canon.local(k: List<&2, Sx.Wasm.Instr>) -> U32:
  match k:
    case Con{_, Con{_, Con{Sx.Wasm.Instr.local_tee{t}, _}}}:
      t
    case _:
      0

# What an instruction is
# ----------------------

type How is Data:
  # one that does not depend on the engine's bits
  How.plain{}
  # one on floats, that gives w
  How.float{w: Word(32n), st: List<&2, Sx.Wasm.Value>}
  # one that our code does not have
  How.other{}

def How.unop(o: Sx.Wasm.Unop, st: List<&2, Sx.Wasm.Value>) -> How:
  match st:
    case Con{Sx.Wasm.Value.i64{_}, _}:
      How.plain{}
    case Con{Sx.Wasm.Value.i32{_}, _}:
      How.plain{}
    case Con{Sx.Wasm.Value.f32{x}, rest}:
      How.float{F32.Float32.out(Ex.Wasm.funop(Nu.n23(), 8n, o, x)), rest}
    case _:
      How.other{}

def How.binop(o: Sx.Wasm.Binop, st: List<&2, Sx.Wasm.Value>) -> How:
  match st:
    case Con{Sx.Wasm.Value.i64{_}, Con{Sx.Wasm.Value.i64{_}, _}}:
      How.plain{}
    case Con{Sx.Wasm.Value.i32{_}, Con{Sx.Wasm.Value.i32{_}, _}}:
      How.plain{}
    case Con{Sx.Wasm.Value.f32{y}, Con{Sx.Wasm.Value.f32{x}, rest}}:
      How.float{F32.Float32.out(Ex.Wasm.fbinop(Nu.n23(), 8n, o, x, y)), rest}
    case _:
      How.other{}

def How.cvtop(o: Sx.Wasm.Cvtop) -> How:
  match o:
    case Sx.Wasm.Cvtop.extend{_}:
      How.plain{}
    case Sx.Wasm.Cvtop.wrap{}:
      How.plain{}
    case Sx.Wasm.Cvtop.convert{_}:
      How.plain{}
    case Sx.Wasm.Cvtop.reinterpret{}:
      How.plain{}
    case _:
      How.other{}

def How.of(x: Sx.Wasm.Instr, st: List<&2, Sx.Wasm.Value>) -> How:
  match x:
    case Sx.Wasm.Instr.unop{_, o}:
      How.unop(o, st)
    case Sx.Wasm.Instr.binop{_, o}:
      How.binop(o, st)
    case Sx.Wasm.Instr.cvtop{_, o, _}:
      How.cvtop(o)
    case Sx.Wasm.Instr.const{_}:
      How.plain{}
    case Sx.Wasm.Instr.eqz{_}:
      How.plain{}
    case Sx.Wasm.Instr.relop{_, _}:
      How.plain{}
    case Sx.Wasm.Instr.nop{}:
      How.plain{}
    case Sx.Wasm.Instr.unreachable{}:
      How.plain{}
    case Sx.Wasm.Instr.drop{}:
      How.plain{}
    case Sx.Wasm.Instr.select{_}:
      How.plain{}
    case Sx.Wasm.Instr.local_get{_}:
      How.plain{}
    case Sx.Wasm.Instr.local_set{_}:
      How.plain{}
    case Sx.Wasm.Instr.local_tee{_}:
      How.plain{}
    case Sx.Wasm.Instr.global_get{_}:
      How.plain{}
    case Sx.Wasm.Instr.global_set{_}:
      How.plain{}
    case Sx.Wasm.Instr.load{_, _, _}:
      How.plain{}
    case Sx.Wasm.Instr.store{_, _, _}:
      How.plain{}
    case Sx.Wasm.Instr.memory_grow{_}:
      How.plain{}
    case Sx.Wasm.Instr.block{_, _}:
      How.plain{}
    case Sx.Wasm.Instr.loop{_, _}:
      How.plain{}
    case Sx.Wasm.Instr.if{_, _, _}:
      How.plain{}
    case Sx.Wasm.Instr.br{_}:
      How.plain{}
    case Sx.Wasm.Instr.return{}:
      How.plain{}
    case Sx.Wasm.Instr.call{_}:
      How.plain{}
    case Sx.Wasm.Instr.call_indirect{_, _}:
      How.plain{}
    case Sx.Wasm.Instr.return_call{_}:
      How.plain{}
    case Sx.Wasm.Instr.return_call_indirect{_, _}:
      How.plain{}
    case _:
      How.other{}

# The step
# --------

# n nops before the code k
def Nops(n: Nat, k: List<&2, Sx.Wasm.Instr>) -> List<&2, Sx.Wasm.Instr>:
  match n:
    case 0n:
      k
    case 1n+p:
      Con{Sx.Wasm.Instr.nop{}, Nops(p, k)}

# the word on the stack
def Canon.value(w: Word(Nu.n32())) -> Sx.Wasm.Value:
  Sx.Wasm.Value.i64{H.W64(0, U32{w})}

# a frame after a step; none when the code is not ours
def Blind.float(k: Maybe<&2, List<&2, Sx.Wasm.Instr>>, old: Maybe<&2, Sx.Wasm.Value>, t: U32, +w: Word(Nu.n32()), labels: List<&2, Ex.Wasm.Label>, results: Nat, st: List<&2, Sx.Wasm.Value>, ls: List<&2, Sx.Wasm.Value>, s: Ex.Wasm.Store) -> Maybe<&2, Ex.Wasm.Step>:
  match k old:
    case Some{rest} Some{_}:
      Some{Ex.Wasm.Step.next{Ex.Wasm.Frame{Nops(11n, rest), labels, results, Con{Canon.value(w), st}, Ex.Wasm.put(Sx.Wasm.Value, ls, t, Canon.value(w))}, s}}
    case _ _:
      None{}

def Blind.instr(d: How, +fx: Ex.Wasm.Fixed, x: Sx.Wasm.Instr, +rest: List<&2, Sx.Wasm.Instr>, labels: List<&2, Ex.Wasm.Label>, results: Nat, +st: List<&2, Sx.Wasm.Value>, +ls: List<&2, Sx.Wasm.Value>, s: Ex.Wasm.Store) -> Maybe<&2, Ex.Wasm.Step>:
  match d:
    case How.plain{}:
      Some{Ex.Wasm.step.instr(fx, x, rest, labels, results, st, ls, s)}
    case How.float{w, st2}:
      +t = Canon.local(rest)
      Blind.float(After(Fo.Canon(), t, rest), Ex.Wasm.at(Sx.Wasm.Value, ls, t), t, w, labels, results, st2, ls, s)
    case How.other{}:
      None{}

def Blind.step(+fx: Ex.Wasm.Fixed, f: Ex.Wasm.Frame, s: Ex.Wasm.Store) -> Maybe<&2, Ex.Wasm.Step>:
  match f:
    case Ex.Wasm.Frame{code, labels, results, +st, ls}:
      match code:
        case Nil{}:
          Some{Ex.Wasm.step.end(labels, results, st, ls, s)}
        case Con{+x, rest}:
          Blind.instr(How.of(x, st), fx, x, rest, labels, results, st, ls, s)
