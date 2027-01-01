# forms: a program that gives, whatever its input is, modules with every form of instruction,
# module part and encoding that the compiler writes (README 3.1), each after its length in 4
# bytes, the lowest first. src/Targets/Wasm/Model/scripts/WasmTests.lean checks that passing tests run each
# form. The modules are not meant to run.

import Base
import ../../Shared/shared.bend as Sd
import ../Native/impl.bend as Nt
import ../../Targets/Wasm/Emit/impl.bend as Em
import ../../Targets/Wasm/Object/impl.bend as Ob
import ../../Targets/Wasm/Link/impl.bend as Lk
import ../Build/impl.bend as Bd
import ../../Targets/Wasm/Build/impl.bend as Bui
import ../../Targets/shared/backend.bend as Be

# the opcode after o. A new opcode makes this match incomplete
def Opcode.next(o: Em.Opcode) -> Maybe<&2, Em.Opcode>:
  match o:
    case Em.Opcode.unreachable{}:
      Some{Em.Opcode.return{}}
    case Em.Opcode.return{}:
      Some{Em.Opcode.select{}}
    case Em.Opcode.select{}:
      Some{Em.Opcode.add{}}
    case Em.Opcode.add{}:
      Some{Em.Opcode.sub{}}
    case Em.Opcode.sub{}:
      Some{Em.Opcode.mul{}}
    case Em.Opcode.mul{}:
      Some{Em.Opcode.div{}}
    case Em.Opcode.div{}:
      Some{Em.Opcode.rem{}}
    case Em.Opcode.rem{}:
      Some{Em.Opcode.and{}}
    case Em.Opcode.and{}:
      Some{Em.Opcode.or{}}
    case Em.Opcode.or{}:
      Some{Em.Opcode.xor{}}
    case Em.Opcode.xor{}:
      Some{Em.Opcode.shl{}}
    case Em.Opcode.shl{}:
      Some{Em.Opcode.shr{}}
    case Em.Opcode.shr{}:
      Some{Em.Opcode.popcnt{}}
    case Em.Opcode.popcnt{}:
      Some{Em.Opcode.ctz{}}
    case Em.Opcode.ctz{}:
      Some{Em.Opcode.clz{}}
    case Em.Opcode.clz{}:
      Some{Em.Opcode.eq{}}
    case Em.Opcode.eq{}:
      Some{Em.Opcode.lt{}}
    case Em.Opcode.lt{}:
      Some{Em.Opcode.ge{}}
    case Em.Opcode.ge{}:
      Some{Em.Opcode.ge_s{}}
    case Em.Opcode.ge_s{}:
      Some{Em.Opcode.eqz{}}
    case Em.Opcode.eqz{}:
      Some{Em.Opcode.add32{}}
    case Em.Opcode.add32{}:
      Some{Em.Opcode.sub32{}}
    case Em.Opcode.sub32{}:
      Some{Em.Opcode.mul32{}}
    case Em.Opcode.mul32{}:
      Some{Em.Opcode.and32{}}
    case Em.Opcode.and32{}:
      Some{Em.Opcode.or32{}}
    case Em.Opcode.or32{}:
      Some{Em.Opcode.shl32{}}
    case Em.Opcode.shl32{}:
      Some{Em.Opcode.shr32{}}
    case Em.Opcode.shr32{}:
      Some{Em.Opcode.eqz32{}}
    case Em.Opcode.eqz32{}:
      Some{Em.Opcode.wrap{}}
    case Em.Opcode.wrap{}:
      Some{Em.Opcode.extend{}}
    case Em.Opcode.extend{}:
      Some{Em.Opcode.extend_s{}}
    case Em.Opcode.extend_s{}:
      None{}

# the instructions of o and of at most n opcodes after it, then r
def Opcodes(n: Nat, o: Maybe<&2, Em.Opcode>, r: List<&2, Em.Instr>) -> List<&2, Em.Instr>:
  match n o:
    case 1n+m Some{+x}:
      Con{Em.Instr.op{x}, Opcodes(m, Opcode.next(x), r)}
    case _ _:
      r

# a name for a label and for a def
def Name.x() -> List<&2, Word(8n)>:
  [Sd.Byte.from_u32(120)]

# numbers of 1 to 5 bytes in LEB128
def Numbers() -> List<&2, U32>:
  [1, 300, 40000, 3000000, 300000000]

# the instruction f of each of xs, then r
def Each(~f: U32 -> Em.Instr, xs: List<&2, U32>, r: List<&2, Em.Instr>) -> List<&2, Em.Instr>:
  match xs:
    case Nil{}:
      r
    case Con{+x, rest}:
      Con{f(x), Each(~f, rest, r)}

# constants of 1 to 10 bytes in signed LEB128, from their halves
def Constants(r: List<&2, Em.Instr>) -> List<&2, Em.Instr>:
  Each(~(x => Em.Instr.i64{0, x}), Numbers(), Each(~(x => Em.Instr.i64{x, 0}), [16, 2048, 262144, 33554432, 1073741824], r))

def Masks(r: List<&2, Em.Instr>) -> List<&2, Em.Instr>:
  Con{Em.Instr.mask{Em.Mask.none{}}, Con{Em.Instr.mask{Em.Mask.aligned{}}, Con{Em.Instr.mask{Em.Mask.high{}}, Con{Em.Instr.mask{Em.Mask.no_data{}}, r}}}}

# what names a label or a function, for each set of functions
def Names(r: List<&2, Em.Instr>) -> List<&2, Em.Instr>:
  +k = Name.x()
  List.append(&2, Em.Instr, [Em.Instr.ctor{k, 0, 0}, Em.Instr.kind{k}, Em.Instr.lab{k}, Em.Instr.ref{Em.Hi(Em.Kind.fun(), 0), Nt.Side.call{}, k, 0n},
    Em.Instr.call{8}, Em.Instr.jump{Nt.Fn.rt{8n}}, Em.Instr.jump{Nt.Fn.def{Nt.Side.call{}, k, 0n}}, Em.Instr.jump{Nt.Fn.def{Nt.Side.call{}, k, 1n}}, Em.Instr.goto{2}], r)

def Memory(r: List<&2, Em.Instr>) -> List<&2, Em.Instr>:
  Each(~(o => Em.Instr.load{o}), Numbers(), Each(~(o => Em.Instr.store{o}), Numbers(), Con{Em.Instr.load8{}, Con{Em.Instr.store8{}, Con{Em.Instr.grow{}, r}}}))

# the locals, the registers, and a constant of 32 bits
def Places(r: List<&2, Em.Instr>) -> List<&2, Em.Instr>:
  Each(~(i => Em.Instr.get{i}), Numbers(), Each(~(i => Em.Instr.set{i}), Numbers(), Each(~(i => Em.Instr.tee{i}), Numbers(),
    Each(~(i => Em.Instr.reg{i}), [0, 7], Each(~(i => Em.Instr.reg_set{i}), [0, 7], Con{Em.Instr.i32{1}, r})))))

# each instruction once, and two that hold others
def Instrs() -> List<&2, Em.Instr>:
  +all = Opcodes(32n, Some{Em.Opcode.unreachable{}}, Constants(Masks(Names(Memory(Places(Nil{}))))))
  Con{Em.Instr.if{all, [Em.Instr.i32{1}]}, Con{Em.Instr.when{[Em.Instr.i32{1}]}, all}}

# one function with locals and one without
def Forms.obj() -> Ob.Obj:
  Ob.Obj.add(Em.Body{2, Some{2}, Instrs()}, Ob.Obj.add(Em.Body{2, None{}, [Em.Instr.i64{0, 1}]}, Ob.Obj.empty()))

# the 4 bytes of x, then r
def Size.put(+x: U32, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Con{Sd.Byte.from_u32(x), Con{Sd.Byte.from_u32(U32.shrn(x, 8n)), Con{Sd.Byte.from_u32(U32.shrn(x, 16n)), Con{Sd.Byte.from_u32(U32.shrn(x, 24n)), r}}}}

# each module of ws after its length
def Modules.bytes(ws: List<&2, List<&2, Word(8n)>>) -> List<&2, Word(8n)>:
  match ws:
    case Nil{}:
      Nil{}
    case Con{+w, rest}:
      Size.put(U32.from_nat(List.length(&2, Word(8n), w)), List.append(&2, Word(8n), w, Modules.bytes(rest)))

# a module with them, and the one that only says a status, which has the runtime alone
def main(+i: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  +rt = Bui.Own.runtime(Bd.Own{})
  Modules.bytes([Lk.Linked.bytes(Lk.Step.linked(Lk.Linked.step(Lk.Linked.empty(), rt, [Be.Edit{Nt.Home.def{Nt.Side.call{}, Name.x()}, None{}, Some{Forms.obj()}}]))), Bui.Status.module(rt, Nt.Status.none())])
