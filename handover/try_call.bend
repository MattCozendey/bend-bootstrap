# scratch
import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../Pair/body.bend as B
import ../../../Pair/partner.bend as Pa
import ../../label.bend as Lb
import ../names.bend as Nm
import ../block.bend as Bl
import ../codec.bend as Cde
import ../worker.bend as Wk

def Row(ns: List<&2, U32>) -> List<&2, Word(8n)>:
  match ns:
    case Nil{}: Nil{}
    case Con{n, rest}: Con{Sd.Byte.from_u32(n), Row(rest)}

def G() -> Nt.Fn:
  Nt.Fn.rt{900n}

def F0() -> Nt.Fn:
  Nt.Fn.rt{800n}

def Ps() -> List<&2, Wk.Part>:
  [Wk.Part{70, Wk.Part.word(3n, G())}, Wk.Part{71, Wk.Part.word(1n, G())}, Wk.Part{72, Wk.Part.word(2n, G())}]

def Funs() -> List<&2, Nt.Fun>:
  Con{Rt.Def(Wk.Code.part(0n), 1n, Wk.Parts.tests(24n, 1, Ps())), Bl.Block.funs(100n, Nm.Names{Lb.Labels.none(), Lb.Labels.none(), Nil{}, Nil{}}, Wk.Read.call(0n))}

def Bn() -> B.Names:
  B.Names{Nil{}, [B.Func{70, F0()}, B.Func{71, F0()}, B.Func{72, F0()}, B.Func{73, F0()}]}

# the row at 40, the cells from 60 on, the stack from 60 + n on
def Take(ns: List<&2, U32>, +n: Nat) -> Nt.Res:
  Gc.Fn.run(60n, Nt.Fn.rt{104n}, [Nt.Wd.adr{40n}, Nt.Wd.num{0n}, Nt.Wd.num{Nat.mul(8n, n)}, Nt.Wd.adr{Nat.add(60n, n)}], Nt.State{Nt.Mem.put(Nt.Bytes.words(Row(ns)), Nil{}, 40n), [Nt.Wd.adr{60n}], 1n, 1n, Nil{}}, Funs())

def Word.is(w: Nt.Wd, v: Nt.Wd) -> Bool:
  match w v:
    case Nt.Wd.u32{a} Nt.Wd.u32{b}: U32.is_eq(U32{a}, U32{b})
    case Nt.Wd.opq{} Nt.Wd.opq{}: True{}
    case Nt.Wd.hdr{n, f} Nt.Wd.hdr{m, g}: Nat.is_eq(n, m) && Nt.Fn.is_eq(f, g)
    case Nt.Wd.fun{f} Nt.Wd.fun{g}: Nt.Fn.is_eq(f, g)
    case Nt.Wd.none{} Nt.Wd.none{}: True{}
    case _ _: False{}

def Words.are(ws: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +a: Nat) -> Bool:
  match ws:
    case Nil{}: True{}
    case Con{w, rest}: Word.is(Nt.Mem.get(m, a), w) && Words.are(rest, m, 1n+a)

# a function cell with the words ws, and hp right after it
def Is.cell(r: Nt.Res, ws: List<&2, Nt.Wd>, hp: Nat) -> Bool:
  match r:
    case Nt.Res.ret{Nt.Wd.ptr{Nt.Cell.fun{}, False{}, +a, False{}}, Nt.State{m, Con{Nt.Wd.adr{h}, _}, _, _, _}}: Nat.is_eq(h, hp) && Words.are(ws, m, a)
    case _: False{}

def Is.word(r: Nt.Res, v: Nt.Wd) -> Bool:
  match r:
    case Nt.Res.ret{w, _}: Word.is(w, v)
    case _: False{}

def Is.call(i: Maybe<&2, B.Item>, n: Nat) -> Bool:
  match i:
    case Some{B.Item.call{Pa.Offer{_, vs, _}}}: Nat.is_eq(n, Fl.Val.length(vs))
    case _: False{}

def Wu(v: U32) -> Nt.Wd:
  match v:
    case U32{w}: Nt.Wd.u32{w}

def Five() -> Nt.Wd:
  Wu(5)

# 1. a value and a hole under a frame of three
def R1() -> List<&2, U32>:
  [5,0,0,0, 8,0,0,0, 0,0,0,0, 18,0,0,0, 70,0,0,0, 15,2,0,0]
def t1.law() -> {Is.call(B.Body.is(Bn(), Nil{}, Row(R1())), 2n) == True{} : Bool}: {==}
def t1() -> {Is.cell(Take(R1(), 3n), [Nt.Wd.hdr{3n, G()}, Five(), Nt.Wd.opq{}], 65n) == True{} : Bool}: {==}

# 2. no values
def R2() -> List<&2, U32>:
  [71,0,0,0, 15,0,0,0]
def t2.law() -> {Is.call(B.Body.is(Bn(), Nil{}, Row(R2())), 0n) == True{} : Bool}: {==}
def t2() -> {Is.word(Take(R2(), 1n), Nt.Wd.fun{G()}) == True{} : Bool}: {==}

# 3. a frame with no cut
def R3() -> List<&2, U32>:
  [5,0,0,0, 8,0,0,0, 73,0,0,0, 15,1,0,0]
def t3.law() -> {Is.call(B.Body.is(Bn(), Nil{}, Row(R3())), 1n) == True{} : Bool}: {==}
def t3() -> {Is.word(Take(R3(), 2n), Nt.Wd.none{}) == True{} : Bool}: {==}

# 4. a count that is not the one of the frame: the law reads a call, the cell is wrong. So the length is a premise
def R4() -> List<&2, U32>:
  [5,0,0,0, 8,0,0,0, 70,0,0,0, 15,1,0,0]
def t4.law() -> {Is.call(B.Body.is(Bn(), Nil{}, Row(R4())), 1n) == True{} : Bool}: {==}
def t4() -> {Is.cell(Take(R4(), 2n), [Nt.Wd.hdr{3n, G()}, Five()], 63n) == True{} : Bool}: {==}

# 5. one value, all of it a hole
def R5() -> List<&2, U32>:
  [0,0,0,0, 18,0,0,0, 72,0,0,0, 15,1,0,0]
def t5() -> {Is.cell(Take(R5(), 2n), [Nt.Wd.hdr{2n, G()}, Nt.Wd.opq{}], 63n) == True{} : Bool}: {==}

# control: must be refused
def control() -> {Is.cell(Take(R1(), 3n), [Nt.Wd.hdr{3n, G()}, Five(), Five()], 65n) == True{} : Bool}: {==}

def Sort.of(r: Nt.Res) -> U32:
  match r:
    case Nt.Res.ret{Nt.Wd.ptr{Nt.Cell.fun{}, False{}, a, False{}}, _}: U32.add(100, U32.from_nat(a))
    case Nt.Res.ret{Nt.Wd.ptr{Nt.Cell.fun{}, _, _, _}, _}: 2
    case Nt.Res.ret{Nt.Wd.ptr{_, _, _, _}, _}: 3
    case Nt.Res.ret{Nt.Wd.none{}, _}: 4
    case Nt.Res.ret{_, _}: 5
    case Nt.Res.more{}: 6
    case _: 7
def Hp(r: Nt.Res) -> Nat:
  match r:
    case Nt.Res.ret{_, Nt.State{_, Con{Nt.Wd.adr{h}, _}, _, _, _}}: h
    case _: 0n
def Wat(r: Nt.Res, a: Nat) -> Nt.Wd:
  match r:
    case Nt.Res.ret{_, Nt.State{m, _, _, _, _}}: Nt.Mem.get(m, a)
    case _: Nt.Wd.none{}
def k162() -> {Sort.of(Take(R1(), 3n)) == 162 : U32}: {==}
def k2() -> {Sort.of(Take(R1(), 3n)) == 2 : U32}: {==}
def k3() -> {Sort.of(Take(R1(), 3n)) == 3 : U32}: {==}
def k4() -> {Sort.of(Take(R1(), 3n)) == 4 : U32}: {==}
def k5() -> {Sort.of(Take(R1(), 3n)) == 5 : U32}: {==}
def k7() -> {Sort.of(Take(R1(), 3n)) == 7 : U32}: {==}
def kh() -> {Hp(Take(R1(), 3n)) == 65n : Nat}: {==}
def ka() -> {Wat(Take(R1(), 3n), 62n) == Nt.Wd.hdr{3n, G()} : Nt.Wd}: {==}
def kb() -> {Wat(Take(R1(), 3n), 63n) == Five() : Nt.Wd}: {==}
def kc() -> {Wat(Take(R1(), 3n), 64n) == Nt.Wd.opq{} : Nt.Wd}: {==}

# the smallest cause
def c.head() -> {Nt.Test.run(Nt.Test.none{}, Nt.Wd.hdr{2n, G()}, Nt.Wd.none{}) == None{} : Maybe<&2, Bool>}: {==}
def c.trap() -> {Take(R5(), 2n) == Nt.Res.trap{} : Nt.Res}: {==}
def c.wrong() -> {Take(R5(), 2n) == Nt.Res.wrong{} : Nt.Res}: {==}

# a scratch copy of the code with another word for "no such frame": a pointer, which Test.ptr tells from a header
def Miss() -> Nt.Ins:
  Rt.Ret(Nt.Wd.ptr{Nt.Cell.frame{}, False{}, Rt.Bottom.frame(), False{}})

def Tests2(m: Nat, +bit: U32, ps: List<&2, Wk.Part>) -> Nt.Ins:
  match m ps:
    case _ Nil{}: Miss()
    case _ Con{Wk.Part{n, w}, Nil{}}: Rt.If.rel(Nt.Rel.eq{}, Rt.L(0n), Cde.Exp.u32(n), Rt.Ret(w), Miss())
    case 0n _: Miss()
    case 1n+(+p) +more:
      Rt.If.rel(Nt.Rel.eq{}, Cde.Exp.and(Rt.L(0n), Cde.Exp.u32(bit)), Cde.Exp.u32(0), Tests2(p, U32.shl(bit), Wk.Parts.with(more, bit, False{})), Tests2(p, U32.shl(bit), Wk.Parts.with(more, bit, True{})))

def Call2(+b: Nat) -> Nt.Ins:
  +n = Rt.Op1(Nt.Op.num{}, Rt.L(6n))
  +a = {Nt.Exp.op{Nt.Op.minus{}, Rt.L(3n), Wk.Exp.inc(n)} : Nt.Exp}
  Nt.Ins.call{Wk.Code.part(b), [Rt.L(4n)], Rt.If1(Nt.Test.ptr{}, Rt.L(7n), Bl.No(), Rt.Eq(n, Rt.N(0n), Nt.Ins.ret{Rt.L(7n)},
    Nt.Ins.let{a, Nt.Ins.store{Rt.L(8n), 0n, Rt.L(7n), Nt.Ins.set{Nt.Reg.hp(), Rt.L(3n), Nt.Ins.ret{Wk.Exp.cell(Nt.Cell.fun{}, Rt.L(8n))}}}}))}

def Funs2() -> List<&2, Nt.Fun>:
  Con{Rt.Def(Wk.Code.part(0n), 1n, Tests2(24n, 1, Ps())), Bl.Block.funs(100n, Nm.Names{Lb.Labels.none(), Lb.Labels.none(), Nil{}, Nil{}}, Call2(0n))}

def Take2(ns: List<&2, U32>, +n: Nat) -> Nt.Res:
  Gc.Fn.run(60n, Nt.Fn.rt{104n}, [Nt.Wd.adr{40n}, Nt.Wd.num{0n}, Nt.Wd.num{Nat.mul(8n, n)}, Nt.Wd.adr{Nat.add(60n, n)}], Nt.State{Nt.Mem.put(Nt.Bytes.words(Row(ns)), Nil{}, 40n), [Nt.Wd.adr{60n}], 1n, 1n, Nil{}}, Funs2())

def n1() -> {Is.cell(Take2(R1(), 3n), [Nt.Wd.hdr{3n, G()}, Five(), Nt.Wd.opq{}], 65n) == True{} : Bool}: {==}
def n2() -> {Is.word(Take2(R2(), 1n), Nt.Wd.fun{G()}) == True{} : Bool}: {==}
def n3() -> {Is.word(Take2(R3(), 2n), Nt.Wd.none{}) == True{} : Bool}: {==}
def n4() -> {Is.cell(Take2(R4(), 2n), [Nt.Wd.hdr{3n, G()}, Five()], 63n) == True{} : Bool}: {==}
def n5() -> {Is.cell(Take2(R5(), 2n), [Nt.Wd.hdr{2n, G()}, Nt.Wd.opq{}], 63n) == True{} : Bool}: {==}
def n.control() -> {Is.cell(Take2(R1(), 3n), [Nt.Wd.hdr{3n, G()}, Five(), Five()], 65n) == True{} : Bool}: {==}
