# What the others read in the memory of a role
# ============================================
#
# LEMMA slice.is: the bytes that a role in the low language has at an address (Paged.look) are those that the host reads in the cells of its machine.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/numop.bend as Q
import ../../../Shared/proofs/nums.bend as Nms
import ../../../Shared/proofs/u32.bend as U321
import ../../../Shared/proofs/lin.bend as Li
import ../../../Shared/proofs/divide.bend as Dv
import ../../../Shared/proofs/u32_group.bend as Gr
import ../../../Compiler/Native/impl.bend as Nt
import ../../shared/target.bend as T
import ../Model/impl.bend as Sv
import ../Model/host.bend as Sh
import ../Model/shared/memory.bend as Mm
import ../Link/proofs/rel.bend as Re
import ../Link/proofs/state.bend as Sa
import ../Link/proofs/frames.bend as Fr
import ../Link/proofs/turn.bend as Tu
import ../Machine/proofs/writes.bend as W
import ../../../Shared/proofs/double.bend as Dou
import ../Link/proofs/writes.bend as Wr
import ../Machine/proofs/floats/numbers.bend as Nu

def MB() -> Data:
  Maybe<&2, T.Bytes()>

# n bytes from the byte s of the word ix on
def Cut(+s: Nat, +n: Nat, +ix: U32, +buf: Mm.Buffer) -> T.Bytes():
  List.drop(&2, Word(8n), List.take(&2, Word(8n), Sv.Spirv.bytes(Q.halved(2n, Nat.add(Nat.add(s, n), 3n)), ix, buf), Nat.add(s, n)), s)

# the bytes of the words after the one at w
def after(+len: Nat, +j: Nat, +r: T.Bytes(), +w: Nat, +ws: List<&2, Nt.Wd>, +pg: Nat, +n: Re.Nums, +m: Mm.Buffers, +buf: Mm.Buffer, +hat: {Mm.Buffers.at(m, 1) == Some{buf} : Maybe<&2, Mm.Buffer>}, +hw: Sa.Words(ws, n, m, 1, 0n), +ej: {j == 8n : Nat}, +e: {Nt.Mem.bytes(len, j, w, ws, pg) == Some{r} : MB()}) ->
  {List.take(&2, Word(8n), Sv.Spirv.bytes(Q.halved(2n, Nat.add(len, 3n)), U32.inc(U32.inc(Sa.At(w))), buf), len) == r : T.Bytes()}:
  +next = Equal.trans(MB(), Nt.Mem.bytes(len, 0n, 1n+w, ws, pg), Nt.Mem.bytes(len, 8n, w, ws, pg), Some{r},
    Equal.sym(MB(), Nt.Mem.bytes(len, 8n, w, ws, pg), Nt.Mem.bytes(len, 0n, 1n+w, ws, pg), Tu.mem.bytes.shift(len, 0n, w, ws, pg)),
    (%ej : {Nt.Mem.bytes(len, _, w, ws, pg) == Some{r} : MB()}; e))
  %Equal.sym(U32, U32.inc(U32.inc(Sa.At(w))), Sa.At(1n+w), Tu.at.inc2(w)) : {List.take(&2, Word(8n), Sv.Spirv.bytes(Q.halved(2n, Nat.add(len, 3n)), _, buf), len) == r : T.Bytes()}
  Tu.take.bytes.eq(len, 1n+w, ws, pg, r, n, m, buf, hat, hw, next)

def Ix(a: Nat, +w: Nat) -> U32:
  match a:
    case 0n: Sa.At(w)
    case 1n: Sa.At(w)
    case 2n: Sa.At(w)
    case 3n: Sa.At(w)
    case 4n: U32.inc(Sa.At(w))
    case 5n: U32.inc(Sa.At(w))
    case 6n: U32.inc(Sa.At(w))
    case 7n: U32.inc(Sa.At(w))
    case 8n+p: Ix(p, 1n+w)

def Skip(a: Nat) -> Nat:
  match a:
    case 0n: 0n
    case 1n: 1n
    case 2n: 2n
    case 3n: 3n
    case 4n+p: Skip(p)

def Four(a: Nat) -> Nat:
  match a:
    case 4n+p: 1n+Four(p)
    case _: 0n

def cut0(len: Nat, +w: Nat, +ws: List<&2, Nt.Wd>, +pg: Nat, +out: T.Bytes(), +n: Re.Nums, +m: Mm.Buffers, +buf: Mm.Buffer, +hat: {Mm.Buffers.at(m, 1) == Some{buf} : Maybe<&2, Mm.Buffer>}, +hw: Sa.Words(ws, n, m, 1, 0n), h: {Nt.Mem.bytes(len, 0n, w, ws, pg) == Some{out} : MB()}) -> {Cut(0n, len, Sa.At(w), buf) == out : T.Bytes()}:
  match len:
    case 0n: K.some.inj(T.Bytes(), Nil{}, out, h)
    case 1n: Tu.chunk.read(1n, 0n, 0n, Nil{}, w, ws, pg, out, n, m, buf, hat, hw, {==}, h, j => +r => _ => e => K.some.inj(T.Bytes(), Nil{}, r, e))
    case 2n: Tu.chunk.read(2n, 0n, 0n, Nil{}, w, ws, pg, out, n, m, buf, hat, hw, {==}, h, j => +r => _ => e => K.some.inj(T.Bytes(), Nil{}, r, e))
    case 3n: Tu.chunk.read(3n, 0n, 0n, Nil{}, w, ws, pg, out, n, m, buf, hat, hw, {==}, h, j => +r => _ => e => K.some.inj(T.Bytes(), Nil{}, r, e))
    case 4n: Tu.chunk.read(4n, 0n, 0n, Nil{}, w, ws, pg, out, n, m, buf, hat, hw, {==}, h, j => +r => _ => e => K.some.inj(T.Bytes(), Nil{}, r, e))
    case 5n: Tu.chunk.read(5n, 0n, 0n, Nil{}, w, ws, pg, out, n, m, buf, hat, hw, {==}, h, j => +r => _ => e => K.some.inj(T.Bytes(), Nil{}, r, e))
    case 6n: Tu.chunk.read(6n, 0n, 0n, Nil{}, w, ws, pg, out, n, m, buf, hat, hw, {==}, h, j => +r => _ => e => K.some.inj(T.Bytes(), Nil{}, r, e))
    case 7n: Tu.chunk.read(7n, 0n, 0n, Nil{}, w, ws, pg, out, n, m, buf, hat, hw, {==}, h, j => +r => _ => e => K.some.inj(T.Bytes(), Nil{}, r, e))
    case 8n++p:
      Tu.chunk.read(8n, 0n, p, List.take(&2, Word(8n), Sv.Spirv.bytes(Q.halved(2n, Nat.add(p, 3n)), U32.inc(U32.inc(Sa.At(w))), buf), p), w, ws, pg, out, n, m, buf, hat, hw, {==}, h,
        +j => +r => ej => e => after(p, j, r, w, ws, pg, n, m, buf, hat, hw, ej, e))

def cut1(len: Nat, +w: Nat, +ws: List<&2, Nt.Wd>, +pg: Nat, +out: T.Bytes(), +n: Re.Nums, +m: Mm.Buffers, +buf: Mm.Buffer, +hat: {Mm.Buffers.at(m, 1) == Some{buf} : Maybe<&2, Mm.Buffer>}, +hw: Sa.Words(ws, n, m, 1, 0n), h: {Nt.Mem.bytes(len, 1n, w, ws, pg) == Some{out} : MB()}) -> {Cut(1n, len, Sa.At(w), buf) == out : T.Bytes()}:
  match len:
    case 0n: K.some.inj(T.Bytes(), Nil{}, out, h)
    case 1n: Tu.chunk.read(1n, 1n, 0n, Nil{}, w, ws, pg, out, n, m, buf, hat, hw, {==}, h, j => +r => _ => e => K.some.inj(T.Bytes(), Nil{}, r, e))
    case 2n: Tu.chunk.read(2n, 1n, 0n, Nil{}, w, ws, pg, out, n, m, buf, hat, hw, {==}, h, j => +r => _ => e => K.some.inj(T.Bytes(), Nil{}, r, e))
    case 3n: Tu.chunk.read(3n, 1n, 0n, Nil{}, w, ws, pg, out, n, m, buf, hat, hw, {==}, h, j => +r => _ => e => K.some.inj(T.Bytes(), Nil{}, r, e))
    case 4n: Tu.chunk.read(4n, 1n, 0n, Nil{}, w, ws, pg, out, n, m, buf, hat, hw, {==}, h, j => +r => _ => e => K.some.inj(T.Bytes(), Nil{}, r, e))
    case 5n: Tu.chunk.read(5n, 1n, 0n, Nil{}, w, ws, pg, out, n, m, buf, hat, hw, {==}, h, j => +r => _ => e => K.some.inj(T.Bytes(), Nil{}, r, e))
    case 6n: Tu.chunk.read(6n, 1n, 0n, Nil{}, w, ws, pg, out, n, m, buf, hat, hw, {==}, h, j => +r => _ => e => K.some.inj(T.Bytes(), Nil{}, r, e))
    case 7n++p:
      Tu.chunk.read(7n, 1n, p, List.take(&2, Word(8n), Sv.Spirv.bytes(Q.halved(2n, Nat.add(p, 3n)), U32.inc(U32.inc(Sa.At(w))), buf), p), w, ws, pg, out, n, m, buf, hat, hw, {==}, h,
        +j => +r => ej => e => after(p, j, r, w, ws, pg, n, m, buf, hat, hw, ej, e))

def cut2(len: Nat, +w: Nat, +ws: List<&2, Nt.Wd>, +pg: Nat, +out: T.Bytes(), +n: Re.Nums, +m: Mm.Buffers, +buf: Mm.Buffer, +hat: {Mm.Buffers.at(m, 1) == Some{buf} : Maybe<&2, Mm.Buffer>}, +hw: Sa.Words(ws, n, m, 1, 0n), h: {Nt.Mem.bytes(len, 2n, w, ws, pg) == Some{out} : MB()}) -> {Cut(2n, len, Sa.At(w), buf) == out : T.Bytes()}:
  match len:
    case 0n: K.some.inj(T.Bytes(), Nil{}, out, h)
    case 1n: Tu.chunk.read(1n, 2n, 0n, Nil{}, w, ws, pg, out, n, m, buf, hat, hw, {==}, h, j => +r => _ => e => K.some.inj(T.Bytes(), Nil{}, r, e))
    case 2n: Tu.chunk.read(2n, 2n, 0n, Nil{}, w, ws, pg, out, n, m, buf, hat, hw, {==}, h, j => +r => _ => e => K.some.inj(T.Bytes(), Nil{}, r, e))
    case 3n: Tu.chunk.read(3n, 2n, 0n, Nil{}, w, ws, pg, out, n, m, buf, hat, hw, {==}, h, j => +r => _ => e => K.some.inj(T.Bytes(), Nil{}, r, e))
    case 4n: Tu.chunk.read(4n, 2n, 0n, Nil{}, w, ws, pg, out, n, m, buf, hat, hw, {==}, h, j => +r => _ => e => K.some.inj(T.Bytes(), Nil{}, r, e))
    case 5n: Tu.chunk.read(5n, 2n, 0n, Nil{}, w, ws, pg, out, n, m, buf, hat, hw, {==}, h, j => +r => _ => e => K.some.inj(T.Bytes(), Nil{}, r, e))
    case 6n++p:
      Tu.chunk.read(6n, 2n, p, List.take(&2, Word(8n), Sv.Spirv.bytes(Q.halved(2n, Nat.add(p, 3n)), U32.inc(U32.inc(Sa.At(w))), buf), p), w, ws, pg, out, n, m, buf, hat, hw, {==}, h,
        +j => +r => ej => e => after(p, j, r, w, ws, pg, n, m, buf, hat, hw, ej, e))

def cut3(len: Nat, +w: Nat, +ws: List<&2, Nt.Wd>, +pg: Nat, +out: T.Bytes(), +n: Re.Nums, +m: Mm.Buffers, +buf: Mm.Buffer, +hat: {Mm.Buffers.at(m, 1) == Some{buf} : Maybe<&2, Mm.Buffer>}, +hw: Sa.Words(ws, n, m, 1, 0n), h: {Nt.Mem.bytes(len, 3n, w, ws, pg) == Some{out} : MB()}) -> {Cut(3n, len, Sa.At(w), buf) == out : T.Bytes()}:
  match len:
    case 0n: K.some.inj(T.Bytes(), Nil{}, out, h)
    case 1n: Tu.chunk.read(1n, 3n, 0n, Nil{}, w, ws, pg, out, n, m, buf, hat, hw, {==}, h, j => +r => _ => e => K.some.inj(T.Bytes(), Nil{}, r, e))
    case 2n: Tu.chunk.read(2n, 3n, 0n, Nil{}, w, ws, pg, out, n, m, buf, hat, hw, {==}, h, j => +r => _ => e => K.some.inj(T.Bytes(), Nil{}, r, e))
    case 3n: Tu.chunk.read(3n, 3n, 0n, Nil{}, w, ws, pg, out, n, m, buf, hat, hw, {==}, h, j => +r => _ => e => K.some.inj(T.Bytes(), Nil{}, r, e))
    case 4n: Tu.chunk.read(4n, 3n, 0n, Nil{}, w, ws, pg, out, n, m, buf, hat, hw, {==}, h, j => +r => _ => e => K.some.inj(T.Bytes(), Nil{}, r, e))
    case 5n++p:
      Tu.chunk.read(5n, 3n, p, List.take(&2, Word(8n), Sv.Spirv.bytes(Q.halved(2n, Nat.add(p, 3n)), U32.inc(U32.inc(Sa.At(w))), buf), p), w, ws, pg, out, n, m, buf, hat, hw, {==}, h,
        +j => +r => ej => e => after(p, j, r, w, ws, pg, n, m, buf, hat, hw, ej, e))

def cut4(len: Nat, +w: Nat, +ws: List<&2, Nt.Wd>, +pg: Nat, +out: T.Bytes(), +n: Re.Nums, +m: Mm.Buffers, +buf: Mm.Buffer, +hat: {Mm.Buffers.at(m, 1) == Some{buf} : Maybe<&2, Mm.Buffer>}, +hw: Sa.Words(ws, n, m, 1, 0n), h: {Nt.Mem.bytes(len, 4n, w, ws, pg) == Some{out} : MB()}) -> {Cut(0n, len, U32.inc(Sa.At(w)), buf) == out : T.Bytes()}:
  match len:
    case 0n: K.some.inj(T.Bytes(), Nil{}, out, h)
    case 1n: Tu.chunk.read(1n, 4n, 0n, Nil{}, w, ws, pg, out, n, m, buf, hat, hw, {==}, h, j => +r => _ => e => K.some.inj(T.Bytes(), Nil{}, r, e))
    case 2n: Tu.chunk.read(2n, 4n, 0n, Nil{}, w, ws, pg, out, n, m, buf, hat, hw, {==}, h, j => +r => _ => e => K.some.inj(T.Bytes(), Nil{}, r, e))
    case 3n: Tu.chunk.read(3n, 4n, 0n, Nil{}, w, ws, pg, out, n, m, buf, hat, hw, {==}, h, j => +r => _ => e => K.some.inj(T.Bytes(), Nil{}, r, e))
    case 4n++p:
      Tu.chunk.read(4n, 4n, p, List.take(&2, Word(8n), Sv.Spirv.bytes(Q.halved(2n, Nat.add(p, 3n)), U32.inc(U32.inc(Sa.At(w))), buf), p), w, ws, pg, out, n, m, buf, hat, hw, {==}, h,
        +j => +r => ej => e => after(p, j, r, w, ws, pg, n, m, buf, hat, hw, ej, e))

def cut5(len: Nat, +w: Nat, +ws: List<&2, Nt.Wd>, +pg: Nat, +out: T.Bytes(), +n: Re.Nums, +m: Mm.Buffers, +buf: Mm.Buffer, +hat: {Mm.Buffers.at(m, 1) == Some{buf} : Maybe<&2, Mm.Buffer>}, +hw: Sa.Words(ws, n, m, 1, 0n), h: {Nt.Mem.bytes(len, 5n, w, ws, pg) == Some{out} : MB()}) -> {Cut(1n, len, U32.inc(Sa.At(w)), buf) == out : T.Bytes()}:
  match len:
    case 0n: K.some.inj(T.Bytes(), Nil{}, out, h)
    case 1n: Tu.chunk.read(1n, 5n, 0n, Nil{}, w, ws, pg, out, n, m, buf, hat, hw, {==}, h, j => +r => _ => e => K.some.inj(T.Bytes(), Nil{}, r, e))
    case 2n: Tu.chunk.read(2n, 5n, 0n, Nil{}, w, ws, pg, out, n, m, buf, hat, hw, {==}, h, j => +r => _ => e => K.some.inj(T.Bytes(), Nil{}, r, e))
    case 3n++p:
      Tu.chunk.read(3n, 5n, p, List.take(&2, Word(8n), Sv.Spirv.bytes(Q.halved(2n, Nat.add(p, 3n)), U32.inc(U32.inc(Sa.At(w))), buf), p), w, ws, pg, out, n, m, buf, hat, hw, {==}, h,
        +j => +r => ej => e => after(p, j, r, w, ws, pg, n, m, buf, hat, hw, ej, e))

def cut6(len: Nat, +w: Nat, +ws: List<&2, Nt.Wd>, +pg: Nat, +out: T.Bytes(), +n: Re.Nums, +m: Mm.Buffers, +buf: Mm.Buffer, +hat: {Mm.Buffers.at(m, 1) == Some{buf} : Maybe<&2, Mm.Buffer>}, +hw: Sa.Words(ws, n, m, 1, 0n), h: {Nt.Mem.bytes(len, 6n, w, ws, pg) == Some{out} : MB()}) -> {Cut(2n, len, U32.inc(Sa.At(w)), buf) == out : T.Bytes()}:
  match len:
    case 0n: K.some.inj(T.Bytes(), Nil{}, out, h)
    case 1n: Tu.chunk.read(1n, 6n, 0n, Nil{}, w, ws, pg, out, n, m, buf, hat, hw, {==}, h, j => +r => _ => e => K.some.inj(T.Bytes(), Nil{}, r, e))
    case 2n++p:
      Tu.chunk.read(2n, 6n, p, List.take(&2, Word(8n), Sv.Spirv.bytes(Q.halved(2n, Nat.add(p, 3n)), U32.inc(U32.inc(Sa.At(w))), buf), p), w, ws, pg, out, n, m, buf, hat, hw, {==}, h,
        +j => +r => ej => e => after(p, j, r, w, ws, pg, n, m, buf, hat, hw, ej, e))

def cut7(len: Nat, +w: Nat, +ws: List<&2, Nt.Wd>, +pg: Nat, +out: T.Bytes(), +n: Re.Nums, +m: Mm.Buffers, +buf: Mm.Buffer, +hat: {Mm.Buffers.at(m, 1) == Some{buf} : Maybe<&2, Mm.Buffer>}, +hw: Sa.Words(ws, n, m, 1, 0n), h: {Nt.Mem.bytes(len, 7n, w, ws, pg) == Some{out} : MB()}) -> {Cut(3n, len, U32.inc(Sa.At(w)), buf) == out : T.Bytes()}:
  match len:
    case 0n: K.some.inj(T.Bytes(), Nil{}, out, h)
    case 1n++p:
      Tu.chunk.read(1n, 7n, p, List.take(&2, Word(8n), Sv.Spirv.bytes(Q.halved(2n, Nat.add(p, 3n)), U32.inc(U32.inc(Sa.At(w))), buf), p), w, ws, pg, out, n, m, buf, hat, hw, {==}, h,
        +j => +r => ej => e => after(p, j, r, w, ws, pg, n, m, buf, hat, hw, ej, e))

def cut(a: Nat, +len: Nat, +w: Nat, +ws: List<&2, Nt.Wd>, +pg: Nat, +out: T.Bytes(), +n: Re.Nums, +m: Mm.Buffers, +buf: Mm.Buffer, +hat: {Mm.Buffers.at(m, 1) == Some{buf} : Maybe<&2, Mm.Buffer>}, +hw: Sa.Words(ws, n, m, 1, 0n), h: {Nt.Mem.bytes(len, a, w, ws, pg) == Some{out} : MB()}) -> {Cut(Skip(a), len, Ix(a, w), buf) == out : T.Bytes()}:
  match a:
    case 0n: cut0(len, w, ws, pg, out, n, m, buf, hat, hw, h)
    case 1n: cut1(len, w, ws, pg, out, n, m, buf, hat, hw, h)
    case 2n: cut2(len, w, ws, pg, out, n, m, buf, hat, hw, h)
    case 3n: cut3(len, w, ws, pg, out, n, m, buf, hat, hw, h)
    case 4n: cut4(len, w, ws, pg, out, n, m, buf, hat, hw, h)
    case 5n: cut5(len, w, ws, pg, out, n, m, buf, hat, hw, h)
    case 6n: cut6(len, w, ws, pg, out, n, m, buf, hat, hw, h)
    case 7n: cut7(len, w, ws, pg, out, n, m, buf, hat, hw, h)
    case 8n++p:
      cut(p, len, 1n+w, ws, pg, out, n, m, buf, hat, hw, (%Tu.mem.bytes.shift(len, p, w, ws, pg) : {_ == Some{out} : MB()}; h))

# Numbers
# -------

def two(w: Nat) -> {U32.from_nat(Nat.double(w)) == Sa.At(w) : U32}:
  match w:
    case 0n: {==}
    case 1n++p:
      Equal.trans(U32, U32.inc(U32.inc(U32.from_nat(Nat.double(p)))), U32.inc(U32.inc(Sa.At(p))), Sa.At(1n+p), Equal.cong(U32, U32, x => U32.inc(U32.inc(x)), U32.from_nat(Nat.double(p)), Sa.At(p), two(p)), Tu.at.inc2(p))

def ix(a: Nat, +w: Nat) -> {U32.from_nat(Nat.add(Four(a), Nat.double(w))) == Ix(a, w) : U32}:
  match a:
    case 0n: two(w)
    case 1n: two(w)
    case 2n: two(w)
    case 3n: two(w)
    case 4n: Equal.cong(U32, U32, x => U32.inc(x), U32.from_nat(Nat.double(w)), Sa.At(w), two(w))
    case 5n: Equal.cong(U32, U32, x => U32.inc(x), U32.from_nat(Nat.double(w)), Sa.At(w), two(w))
    case 6n: Equal.cong(U32, U32, x => U32.inc(x), U32.from_nat(Nat.double(w)), Sa.At(w), two(w))
    case 7n: Equal.cong(U32, U32, x => U32.inc(x), U32.from_nat(Nat.double(w)), Sa.At(w), two(w))
    case 8n++p:
      %Equal.trans(Nat, Nat.add(Four(p), 2n+Nat.double(w)), 1n+Nat.add(Four(p), 1n+Nat.double(w)), 2n+Nat.add(Four(p), Nat.double(w)), K.add.succ(Four(p), 1n+Nat.double(w)), Equal.cong(Nat, Nat, x => 1n+x, Nat.add(Four(p), 1n+Nat.double(w)), 1n+Nat.add(Four(p), Nat.double(w)), K.add.succ(Four(p), Nat.double(w)))) : {U32.from_nat(_) == Ix(p, 1n+w) : U32}
      ix(p, 1n+w)

def parts(a: Nat) -> {a == Nat.add(Nat.mul(Four(a), 4n), Skip(a)) : Nat}:
  match a:
    case 0n: {==}
    case 1n: {==}
    case 2n: {==}
    case 3n: {==}
    case 4n+p: Equal.cong(Nat, Nat, x => 4n+x, p, Nat.add(Nat.mul(Four(p), 4n), Skip(p)), parts(p))

def few(a: Nat) -> {Nat.is_le(Skip(a), 3n) == True{} : Bool}:
  match a:
    case 0n: {==}
    case 1n: {==}
    case 2n: {==}
    case 3n: {==}
    case 4n+p: few(p)

def halves(a: Nat) -> {Four(a) == Q.halved(2n, a) : Nat}:
  match a:
    case 0n: {==}
    case 1n: {==}
    case 2n: {==}
    case 3n: {==}
    case 4n+p: Equal.cong(Nat, Nat, x => 1n+x, Four(p), Q.halved(2n, p), halves(p))

def split(+a: Nat) -> K.P2({Nat.div(a, 4n) == Four(a) : Nat}, {Nat.mod(a, 4n) == Skip(a) : Nat}):
  Dv.divmod.two(a, Four(a), 3n, Skip(a), parts(a), few(a), Dv.divmod.is(a, 3n))

# The slice
# ---------

# what the host reads, with the place in words and bytes
def Piece(ok: Bool, +a: Nat, +skip: Nat, +ix: Nat, +n: Nat, +b: Mm.Buffer) -> MB():
  Bool.pick(Unit -> MB(), ok, _ => Some{List.drop(&2, Word(8n), List.take(&2, Word(8n), Sv.Spirv.bytes(Nat.div(3n+Nat.add(n, skip), 4n), U32.from_nat(ix), b), Nat.add(n, skip)), skip)}, _ => None{})(Unit{})

def Fits(+a: Nat, +n: Nat, +b: Mm.Buffer) -> Bool:
  Nat.is_le(Nat.add(a, n), Nat.mul(4n, U32.to_nat(Mm.Buffer.size(b)))) && Sv.Spirv.input.fits(Nat.sub(Nat.add(a, n), 1n))

def slice.of(+a: Nat, +n: Nat, +b: Mm.Buffer) -> {Sh.Spirv.slice(a, n, b) == Piece(Fits(a, n, b), a, Nat.mod(a, 4n), Nat.div(a, 4n), n, b) : MB()}:
  {==}

def count(+n: Nat, +s: Nat) -> {Nat.div(3n+Nat.add(n, s), 4n) == Q.halved(2n, Nat.add(Nat.add(s, n), 3n)) : Nat}:
  Equal.trans(Nat, Nat.div(3n+Nat.add(n, s), 4n), Q.halved(2n, 3n+Nat.add(n, s)), Q.halved(2n, Nat.add(Nat.add(s, n), 3n)),
    Equal.trans(Nat, Nat.div(3n+Nat.add(n, s), 4n), Four(3n+Nat.add(n, s)), Q.halved(2n, 3n+Nat.add(n, s)), K.p2.fst({Nat.div(3n+Nat.add(n, s), 4n) == Four(3n+Nat.add(n, s)) : Nat}, {Nat.mod(3n+Nat.add(n, s), 4n) == Skip(3n+Nat.add(n, s)) : Nat}, split(3n+Nat.add(n, s))), halves(3n+Nat.add(n, s))),
    Equal.cong(Nat, Nat, x => Q.halved(2n, x), 3n+Nat.add(n, s), Nat.add(Nat.add(s, n), 3n),
      Li.lineq([n, s], Li.Ex.add{Li.Ex.k{3n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{0n}}, Li.Ex.k{3n}}, {==})))

def piece.is(+a: Nat, +s: Nat, +i: Nat, +n: Nat, +b: Mm.Buffer, +out: T.Bytes(), h: {Cut(s, n, U32.from_nat(i), b) == out : T.Bytes()}) -> {Piece(True{}, a, s, i, n, b) == Some{out} : MB()}:
  %Equal.sym(Nat, Nat.div(3n+Nat.add(n, s), 4n), Q.halved(2n, Nat.add(Nat.add(s, n), 3n)), count(n, s)) : {Some{List.drop(&2, Word(8n), List.take(&2, Word(8n), Sv.Spirv.bytes(_, U32.from_nat(i), b), Nat.add(n, s)), s)} == Some{out} : MB()}
  %K.add.comm(s, n) : {Some{List.drop(&2, Word(8n), List.take(&2, Word(8n), Sv.Spirv.bytes(Q.halved(2n, Nat.add(Nat.add(s, n), 3n)), U32.from_nat(i), b), _), s)} == Some{out} : MB()}
  Equal.cong(T.Bytes(), MB(), x => Some{x}, Cut(s, n, U32.from_nat(i), b), out, h)

def u32.fits(+x: Nat, +h: {N.fits(Nms.n32(), x) == True{} : Bool}) -> {Sv.Spirv.input.fits(x) == True{} : Bool}:
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(x)), x, U321.to.from(x, h)) : {Nat.is_eq(_, x) == True{} : Bool}
  K.eq.refl(x)

def eight(+x: Nat) -> {Q.times2(3n, x) == Nat.mul(4n, Nat.add(x, x)) : Nat}:
  %Equal.sym(Nat, Nat.double(x), Nat.add(x, x), Q.twice(x)) : {Nat.double(Nat.double(_)) == Nat.mul(4n, Nat.add(x, x)) : Nat}
  %Equal.sym(Nat, Nat.double(Nat.add(x, x)), Nat.add(Nat.add(x, x), Nat.add(x, x)), Q.twice(Nat.add(x, x))) : {Nat.double(_) == Nat.mul(4n, Nat.add(x, x)) : Nat}
  %Equal.sym(Nat, Nat.double(Nat.add(Nat.add(x, x), Nat.add(x, x))), Nat.add(Nat.add(Nat.add(x, x), Nat.add(x, x)), Nat.add(Nat.add(x, x), Nat.add(x, x))), Q.twice(Nat.add(Nat.add(x, x), Nat.add(x, x)))) : {_ == Nat.mul(4n, Nat.add(x, x)) : Nat}
  +y = Nat.add(x, x)
  Li.lineq([y], Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}}}}, {==})

def fits(+a: Nat, +k: Nat, +pg: Nat, +q: Nat, +b: Mm.Buffer, +le: Li.Le(pg, q), +lt: {Nat.is_lt(q, Nms.n65536()) == True{} : Bool}, +hsz: {Mm.Buffer.size(b) == U32.mul(U32.from_nat(q), 16384) : U32},
  +h: {Nat.is_le(Nt.Byte.words(Nat.add(a, k)), Nat.mul(pg, Nt.Page.words())) == True{} : Bool}) -> {Fits(a, k, b) == True{} : Bool}:
  +x = Nat.add(a, k)
  +y = Q.times2(13n, q)
  +e1 = K.le.trans(Nt.Byte.words(x), Nat.mul(pg, Nt.Page.words()), Nat.mul(q, Nt.Page.words()), h, Fr.mul.le.l(pg, q, Nt.Page.words(), le))
  +e2 = {(%Tu.page.mul.eq(q) : Li.Le(Nt.Byte.words(x), _); e1) : Li.Le(Nt.Byte.words(x), y)}
  +e3 = {(%Fr.mul.times2(3n, Nt.Byte.words(x)) : Li.Le(_, Q.times2(3n, y)); %Fr.mul.times2(3n, y) : Li.Le(Nat.mul(Nt.Byte.words(x), 8n), _); Fr.mul.le.l(Nt.Byte.words(x), y, 8n, e2)) : Li.Le(Q.times2(3n, Nt.Byte.words(x)), Q.times2(3n, y))}
  +e4 = K.le.trans(x, Q.times2(3n, Nt.Byte.words(x)), Q.times2(3n, y), Tu.len.le.byte_words8(x), e3)
  +f8 = N.fits.le(Nms.n32(), Q.times2(3n, y), Nat.add(7n, Q.times2(3n, y)), K.le.right(7n, Q.times2(3n, y)), Tu.q.times8.fits(q, lt))
  +fx = N.fits.le(Nms.n32(), x, Q.times2(3n, y), e4, f8)
  +fq : {N.fits(Nms.n16(), q) == True{} : Bool} = Wr.lt.fits.of(Nms.n16(), q, K.lt.le(q, Q.times2(Nms.n16(), 1n), lt))
  +fs = Nu.small(Nms.n30(), Q.times2(14n, q), {==}, Dou.fits.times2(14n, Nms.n16(), q, fq))
  +size = Equal.trans(Nat, U32.to_nat(Mm.Buffer.size(b)), U32.to_nat(Gr.U(Q.times2(14n, q))), Q.times2(14n, q),
    Equal.cong(U32, Nat, u => U32.to_nat(u), Mm.Buffer.size(b), Gr.U(Q.times2(14n, q)), Equal.trans(U32, Mm.Buffer.size(b), U32.mul(U32.from_nat(q), 16384), Gr.U(Q.times2(14n, q)), hsz, Fr.u32.mul.page(q, fq))), Nu.to(Q.times2(14n, q), fs))
  +e14 = Equal.trans(Nat, Q.times2(14n, q), Nat.double(y), Nat.add(y, y), Equal.sym(Nat, Nat.double(y), Q.times2(14n, q), Q.times2.out(13n, q)), Q.twice(y))
  K.and.i(Nat.is_le(x, Nat.mul(4n, U32.to_nat(Mm.Buffer.size(b)))), Sv.Spirv.input.fits(Nat.sub(x, 1n)),
    (%Equal.sym(Nat, U32.to_nat(Mm.Buffer.size(b)), Nat.add(y, y), Equal.trans(Nat, U32.to_nat(Mm.Buffer.size(b)), Q.times2(14n, q), Nat.add(y, y), size, e14)) : {Nat.is_le(x, Nat.mul(4n, _)) == True{} : Bool}; %eight(y) : {Nat.is_le(x, _) == True{} : Bool}; e4),
    u32.fits(Nat.sub(x, 1n), N.fits.le(Nms.n32(), Nat.sub(x, 1n), x, K.sub.le(x, 1n), fx)))

def slice.at(+a: Nat, +k: Nat, +ws: List<&2, Nt.Wd>, +pg: Nat, +out: T.Bytes(), +n: Re.Nums, +m: Mm.Buffers, +q: Nat, +le: Li.Le(pg, q), +lt: {Nat.is_lt(q, Nms.n65536()) == True{} : Bool}, +hw: Sa.Words(ws, n, m, 1, 0n),
  +h: {Nat.is_le(Nt.Byte.words(Nat.add(a, k)), Nat.mul(pg, Nt.Page.words())) == True{} : Bool}, +e: {Nt.Mem.bytes(k, a, 0n, ws, pg) == Some{out} : MB()},
  s: Sigma<&2, &2, Mm.Buffer, b => K.P2({Mm.Buffers.at(m, 1) == Some{b} : Maybe<&2, Mm.Buffer>}, {Mm.Buffer.size(b) == U32.mul(U32.from_nat(q), 16384) : U32})>) ->
  {Maybe.bind(&2, Mm.Buffer, T.Bytes(), Mm.Buffers.at(m, 1), b => Sh.Spirv.slice(a, k, b)) == Some{out} : MB()}:
  (+b, (+hat, +hsz)) = s
  +sp = split(a)
  +c = {(%Equal.sym(U32, U32.from_nat(Nat.add(Four(a), 0n)), Ix(a, 0n), ix(a, 0n)) : {Cut(Skip(a), k, _, b) == out : T.Bytes()}; cut(a, k, 0n, ws, pg, out, n, m, b, hat, hw, e)) : {Cut(Skip(a), k, U32.from_nat(Nat.add(Four(a), 0n)), b) == out : T.Bytes()}}
  %Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m, 1), Some{b}, hat) : {Maybe.bind(&2, Mm.Buffer, T.Bytes(), _, d => Sh.Spirv.slice(a, k, d)) == Some{out} : MB()}
  Equal.trans(MB(), Sh.Spirv.slice(a, k, b), Piece(Fits(a, k, b), a, Nat.mod(a, 4n), Nat.div(a, 4n), k, b), Some{out}, slice.of(a, k, b),
    (%Equal.sym(Bool, Fits(a, k, b), True{}, fits(a, k, pg, q, b, le, lt, hsz, h)) : {Piece(_, a, Nat.mod(a, 4n), Nat.div(a, 4n), k, b) == Some{out} : MB()};
      %Equal.sym(Nat, Nat.mod(a, 4n), Skip(a), K.p2.snd({Nat.div(a, 4n) == Four(a) : Nat}, {Nat.mod(a, 4n) == Skip(a) : Nat}, sp)) : {Piece(True{}, a, _, Nat.div(a, 4n), k, b) == Some{out} : MB()};
      %Equal.sym(Nat, Nat.div(a, 4n), Four(a), K.p2.fst({Nat.div(a, 4n) == Four(a) : Nat}, {Nat.mod(a, 4n) == Skip(a) : Nat}, sp)) : {Piece(True{}, a, Skip(a), _, k, b) == Some{out} : MB()};
      piece.is(a, Skip(a), Four(a), k, b, out, (%K.add.zero(Four(a)) : {Cut(Skip(a), k, U32.from_nat(_), b) == out : T.Bytes()}; c))))

def look.of(ok: Bool, +bs: MB(), +out: T.Bytes(), h: {Nt.State.read.if(ok, bs) == Some{out} : MB()}) -> K.P2({ok == True{} : Bool}, {bs == Some{out} : MB()}):
  match ok:
    case True{}: ({==}, h)
    case False{}: K.none.some(T.Bytes(), K.P2({False{} == True{} : Bool}, {bs == Some{out} : MB()}), out, h)

# LEMMA
def slice.is(+a: Nat, +k: Nat, +ws: List<&2, Nt.Wd>, +pg: Nat, +out: T.Bytes(), +n: Re.Nums, +m: Mm.Buffers, +hw: Sa.Words(ws, n, m, 1, 0n), hc: Sa.Counts(Re.Nums.has_host(n), m, 1, Nms.n16(), pg),
  h: {Nt.State.read.if(Nat.is_le(Nt.Byte.words(Nat.add(a, k)), Nat.mul(pg, Nt.Page.words())), Nt.Mem.bytes(k, a, 0n, ws, pg)) == Some{out} : MB()}) ->
  {Maybe.bind(&2, Mm.Buffer, T.Bytes(), Mm.Buffers.at(m, 1), b => Sh.Spirv.slice(a, k, b)) == Some{out} : MB()}:
  (+q, (+le, (+lt, (+hsz, _)))) = hc
  +l = look.of(Nat.is_le(Nt.Byte.words(Nat.add(a, k)), Nat.mul(pg, Nt.Page.words())), Nt.Mem.bytes(k, a, 0n, ws, pg), out, h)
  slice.at(a, k, ws, pg, out, n, m, q, le, lt, hw, K.p2.fst({Nat.is_le(Nt.Byte.words(Nat.add(a, k)), Nat.mul(pg, Nt.Page.words())) == True{} : Bool}, {Nt.Mem.bytes(k, a, 0n, ws, pg) == Some{out} : MB()}, l),
    K.p2.snd({Nat.is_le(Nt.Byte.words(Nat.add(a, k)), Nat.mul(pg, Nt.Page.words())) == True{} : Bool}, {Nt.Mem.bytes(k, a, 0n, ws, pg) == Some{out} : MB()}, l), Tu.buf1.of.size(Mm.Buffers.at(m, 1), U32.mul(U32.from_nat(q), 16384), hsz))
