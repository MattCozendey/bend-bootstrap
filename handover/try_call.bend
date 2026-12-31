# scratch: small rows that are a call. Copy it to src/Targets/shared/roles/proofs/zz_try.bend, then ask2.sh zz_try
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
  [Wk.Part{70, Wk.Part.word(3n, G())}, Wk.Part{71, Wk.Part.word(1n, G())}, Wk.Part{72, Wk.Part.word(2n, G())}, Wk.Part{16777215, Wk.Part.word(31n, G())}]

def Funs() -> List<&2, Nt.Fun>:
  Con{Rt.Def(Wk.Code.part(0n), 2n, Wk.Parts.tests(24n, 1, Ps())), Bl.Block.funs(100n, Nm.Names{Lb.Labels.none(), Lb.Labels.none(), Nil{}, Nil{}}, Wk.Read.call(0n))}

def Bn() -> B.Names:
  B.Names{Nil{}, [B.Func{70, F0()}, B.Func{71, F0()}, B.Func{72, F0()}, B.Func{73, F0()}, B.Func{16777215, F0()}]}

# the row at 40, the cells from 100 on, the stack from 100 + n on
def Take(ns: List<&2, U32>, +n: Nat) -> Nt.Res:
  Gc.Fn.run(200n, Nt.Fn.rt{104n}, [Nt.Wd.adr{40n}, Nt.Wd.num{0n}, Nt.Wd.num{Nat.mul(8n, n)}, Nt.Wd.adr{Nat.add(100n, n)}], Nt.State{Nt.Mem.put(Nt.Bytes.words(Row(ns)), Nil{}, 40n), [Nt.Wd.adr{100n}], 1n, 1n, Nil{}}, Funs())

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

def Holes(n: Nat) -> List<&2, Nt.Wd>:
  match n:
    case 0n: Nil{}
    case 1n+m: Con{Nt.Wd.opq{}, Holes(m)}

def Rows.holes(n: Nat, +r: List<&2, U32>) -> List<&2, U32>:
  match n:
    case 0n: r
    case 1n+m: List.append(&2, U32, [0,0,0,0, 18,0,0,0], Rows.holes(m, r))

def Offer(+n: U32, k: U32) -> List<&2, U32>:
  [U32.and(n, 255), U32.and(U32.shrn(n, 8n), 255), U32.shrn(n, 16n), 0, 15, k, 0, 0]

def V5() -> List<&2, U32>:
  [5,0,0,0, 8,0,0,0]

def Row2(a: List<&2, U32>, b: List<&2, U32>) -> List<&2, U32>:
  List.append(&2, U32, a, b)

def value.and.hole.law() -> {Is.call(B.Body.is(Bn(), Nil{}, Row(Row2(V5(), Rows.holes(1n, Offer(70, 2))))), 2n) == True{} : Bool}: {==}
def value.and.hole() -> {Is.cell(Take(Row2(V5(), Rows.holes(1n, Offer(70, 2))), 3n), [Nt.Wd.hdr{3n, G()}, Five(), Nt.Wd.opq{}], 105n) == True{} : Bool}: {==}

def hole.law() -> {Is.call(B.Body.is(Bn(), Nil{}, Row(Rows.holes(1n, Offer(72, 1)))), 1n) == True{} : Bool}: {==}
def hole() -> {Is.cell(Take(Rows.holes(1n, Offer(72, 1)), 2n), [Nt.Wd.hdr{2n, G()}, Nt.Wd.opq{}], 103n) == True{} : Bool}: {==}

def largest.law() -> {Is.call(B.Body.is(Bn(), Nil{}, Row(Row2(V5(), Rows.holes(29n, Offer(16777215, 30))))), 30n) == True{} : Bool}: {==}
def largest() -> {Is.cell(Take(Row2(V5(), Rows.holes(29n, Offer(16777215, 30))), 31n), Con{Nt.Wd.hdr{31n, G()}, Con{Five(), Holes(29n)}}, 161n) == True{} : Bool}: {==}

def empty() -> {Is.word(Take(Offer(71, 0), 1n), Nt.Wd.fun{G()}) == True{} : Bool}: {==}

def no.frame.law() -> {Is.call(B.Body.is(Bn(), Nil{}, Row(Row2(V5(), Offer(73, 1)))), 1n) == True{} : Bool}: {==}
def no.frame() -> {Is.word(Take(Row2(V5(), Offer(73, 1)), 2n), Nt.Wd.none{}) == True{} : Bool}: {==}

def few.law() -> {Is.call(B.Body.is(Bn(), Nil{}, Row(Row2(V5(), Offer(70, 1)))), 1n) == True{} : Bool}: {==}
def few() -> {Is.word(Take(Row2(V5(), Offer(70, 1)), 2n), Nt.Wd.none{}) == True{} : Bool}: {==}

def many.law() -> {Is.call(B.Body.is(Bn(), Nil{}, Row(Rows.holes(3n, Offer(70, 3)))), 3n) == True{} : Bool}: {==}
def many() -> {Is.word(Take(Rows.holes(3n, Offer(70, 3)), 4n), Nt.Wd.none{}) == True{} : Bool}: {==}

def few.none.law() -> {Is.call(B.Body.is(Bn(), Nil{}, Row(Offer(72, 0))), 0n) == True{} : Bool}: {==}
def few.none() -> {Is.word(Take(Offer(72, 0), 1n), Nt.Wd.none{}) == True{} : Bool}: {==}

def two.offers.law() -> {B.Body.is(Bn(), Nil{}, Row(Row2(Offer(71, 0), Offer(72, 1)))) == None{} : Maybe<&2, B.Item>}: {==}
# the law reads nothing there. The reader stops at the first offer: such a row never comes
def two.offers() -> {Is.word(Take(Row2(Offer(71, 0), Offer(72, 1)), 2n), Nt.Wd.fun{G()}) == True{} : Bool}: {==}

def two.apart.law() -> {B.Body.is(Bn(), Nil{}, Row(Row2(Rows.holes(1n, Offer(72, 1)), Rows.holes(1n, Offer(72, 1))))) == None{} : Maybe<&2, B.Item>}: {==}

# control: must be refused
def control() -> {Is.cell(Take(Row2(V5(), Rows.holes(1n, Offer(70, 2))), 3n), [Nt.Wd.hdr{3n, G()}, Five(), Five()], 105n) == True{} : Bool}: {==}
