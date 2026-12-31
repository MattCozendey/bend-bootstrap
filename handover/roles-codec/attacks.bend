# ATTACKS: each one is a run or a read that Bend computes, and that the laws refuse

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Book/impl.bend as Bk
import ../../../../Compiler/Names/impl.bend as Nmm
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../Pair/Model/impl.bend as F
import ../../../Pair/body.bend as B
import ../../label.bend as Lb
import ../names.bend as Nm
import ../codec.bend as Cd
import ../block.bend as Bl
import ./field_spec.bend as Fd

def Byte(n: U32) -> Word(8n):
  Sd.Byte.from_u32(n)

def Row(ns: List<&2, U32>) -> List<&2, Word(8n)>:
  match ns:
    case Nil{}: Nil{}
    case Con{n, rest}: Con{Byte(n), Row(rest)}

# 1. a swapped field: 300 is 172, 2
def Is.field(f: Maybe<&2, F.Field>, n: Nat) -> Bool:
  match f:
    case Some{F.Field{m, Nil{}}}: Nat.is_eq(m, n)
    case _: False{}

def field.right() -> {Is.field(F.Field.read(Row([172, 2])), 300n) == True{} : Bool}:
  {==}

def field.swapped() -> {Is.field(F.Field.read(Row([2, 172])), 300n) == False{} : Bool}:
  {==}

# 2. the pair of 5 and 6 of the quantity Q1: its row; the row with one constructor more; the row cut in the middle of a word, and
# at the end of a word
def Names() -> B.Names:
  B.Names{[B.Label{70, Nt.Name.succ()}], Nil{}}

def Two.row() -> List<&2, U32>:
  [5,0,0,0, 8,0,0,0, 6,0,0,0, 8,0,0,0, 0,0,0,0, 4,0,0,0]

def Is.pair(i: Maybe<&2, B.Item>) -> Bool:
  match i:
    case Some{B.Item.val{Fl.Val.tup{Bk.Quan.Q1{}, Fl.Val.u32{a}, Fl.Val.u32{b}}}}: U32.is_eq(a, 5) && U32.is_eq(b, 6)
    case _: False{}

def pair.right() -> {Is.pair(B.Body.is(Names(), Nil{}, Row(Two.row()))) == True{} : Bool}:
  {==}

def pair.more() -> {Is.pair(B.Body.is(Names(), Nil{}, Row(List.append(&2, U32, Two.row(), [70,0,0,0, 6,1,0,0])))) == False{} : Bool}:
  {==}

def pair.cut() -> {B.Body.is(Names(), Nil{}, Row(List.take(&2, U32, Two.row(), 20n))) == None{} : Maybe<&2, B.Item>}:
  {==}

def pair.short() -> {Is.pair(B.Body.is(Names(), Nil{}, Row(List.take(&2, U32, Two.row(), 16n)))) == False{} : Bool}:
  {==}

# 3. a budget that is too small: the writer runs on this pair, at the address 40, with two words and with three
def None.names() -> Nm.Names:
  Nm.Names{Lb.Labels.none(), Lb.Labels.none(), Nil{}, Nil{}}

def Funs() -> List<&2, Nt.Fun>:
  Bl.Block.funs(0n, None.names())

def Mem(w: Nt.Wd, z: Nat) -> List<&2, Nt.Wd>:
  Nt.Mem.put([w, Nt.Wd.num{0n}], Nt.Mem.put([Fd.Wd.u32(5), Fd.Wd.u32(6)], Nil{}, 40n), z)

def Write(+n: Nat) -> Nt.Res:
  +z = Nat.add(51n, n)
  Gc.Fn.run(20n, Nt.Fn.rt{0n}, [Nt.Wd.adr{50n}, Nt.Wd.num{0n}, Nt.Wd.adr{2n+z}, Nt.Wd.adr{z}, Nt.Wd.num{n}], Nt.State{Mem(Nt.Wd.ptr{Nt.Cell.pair{Bk.Quan.Q1{}}, True{}, 40n, True{}}, z), [Nt.Wd.adr{100n}], 1n, 1n, Nil{}}, Funs())

# what the bytes that a run wrote from the word 50 on mean
def Read(r: Nt.Res) -> Maybe<&2, B.Item>:
  match r:
    case Nt.Res.ret{Nt.Wd.num{x}, Nt.State{m, _, _, _, _}}: Maybe.bind(&2, List<&2, Word(8n)>, B.Item, Nt.Mem.bytes(x, 0n, 50n, m, 1n), bs => B.Body.is(Names(), Nil{}, bs))
    case _: None{}

def Is.none(r: Nt.Res) -> Bool:
  match r:
    case Nt.Res.ret{Nt.Wd.none{}, _}: True{}
    case _: False{}

def budget.enough() -> {Is.pair(Read(Write(2n))) == True{} : Bool}:
  {==}

def budget.small() -> {Is.none(Write(1n)) == True{} : Bool}:
  {==}

# 4. a list with a list inside is no value of a program (Re.Val.is_good). The row of [5, nil] is read by the law, and the cells of
# the reader hold 5 only: so the law on the reader needs this premise
def List.row() -> List<&2, U32>:
  [5,0,0,0, 8,0,0,0, 0,0,0,0, 12,0,0,0, 0,0,0,0, 12,0,0,0, 0,0,0,0, 13,0,0,0, 0,0,0,0, 13,0,0,0]

def list.law() -> {B.Body.is(Names(), Nil{}, Row(List.row())) == Some{B.Item.val{Fl.Val.con{Fl.Val.u32{5}, Fl.Val.con{Fl.Val.nil{}, Fl.Val.nil{}}}}} : Maybe<&2, B.Item>}:
  {==}

def Take(ns: List<&2, U32>, +n: Nat) -> Nt.Res:
  Gc.Fn.run(60n, Nt.Fn.rt{4n}, [Nt.Wd.adr{50n}, Nt.Wd.num{0n}, Nt.Wd.num{n}, Nt.Wd.adr{80n}], Nt.State{Nt.Mem.put(Nt.Bytes.words(Row(ns)), Nil{}, 50n), [Nt.Wd.adr{100n}], 1n, 1n, Nil{}}, Funs())

def Is.five(r: Nt.Res) -> Bool:
  match r:
    case Nt.Res.ret{Nt.Wd.u32{w}, _}: U32.is_eq(U32{w}, 5)
    case _: False{}

def list.cells() -> {Is.five(Take(List.row(), 40n)) == True{} : Bool}:
  {==}
