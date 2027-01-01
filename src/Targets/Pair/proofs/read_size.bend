# A read of n bytes gives n bytes
# ===============================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/divide.bend as Di
import ../../shared/target.bend as T
import ../../Wasm/Model/impl.bend as W
import ../../Wasm/Model/host.bend as Wh
import ../../Wasm/Model/shared/shared/memory.bend as Wm
import ../../Spirv/Model/impl.bend as S
import ../../Spirv/Model/host.bend as Sh
import ../../Spirv/Model/shared/memory.bend as Mm
import ../../Spirv/Model/shared/dispatch.bend as Ds
import ../../../Shared/shared.bend as Sd
import ../instances.bend as I

def B8() -> Data:
  Word(8n)

def size(xs: T.Bytes()) -> Nat:
  List.length(&2, B8(), xs)

def MB() -> Data:
  Maybe<&2, T.Bytes()>

# what the read gives has the size n
def Sized(m: MB(), +n: Nat) -> Data:
  match m:
    case Some{bs}: {size(bs) == n : Nat}
    case None{}: Unit

def sized.get(-m: MB(), +n: Nat, -bs: T.Bytes(), e: {m == Some{bs} : MB()}, h: Sized(m, n)) -> {size(bs) == n : Nat}:
  %e : Sized(_, n)
  h

def picked(b: Bool, +bs: T.Bytes(), +n: Nat, h: {size(bs) == n : Nat}) -> Sized(Bool.pick(Unit -> MB(), b, u => Some{bs}, u => None{})(Unit{}), n):
  match b:
    case True{}: h
    case False{}: Unit{}

# WASM
# ----

def wasm.bytes(n: Nat, +wide: Bool, +m: Wm.Wasm.Bytes(), +a: Word(64n)) -> {size(W.Wasm.mem.read_bytes(n, wide, m, a)) == n : Nat}:
  match n:
    case 0n: {==}
    case 1n+(+p): Equal.cong(Nat, Nat, z => 1n+z, size(W.Wasm.mem.read_bytes(p, wide, m, Word.inc(64n, a))), p, wasm.bytes(p, wide, m, Word.inc(64n, a)))

def wasm.slice(+a: Nat, +n: Nat, m: Wm.Wasm.Mem) -> Sized(Wh.Wasm.slice(a, n, m), n):
  match m:
    case Wm.Wasm.Mem{+wide, +pages, _, +bytes}:
      picked(Nat.is_le(Nat.add(a, n), Nat.min(Word.to_nat(80n, Wm.Wasm.Mem.size_bytes(pages)), Nat.mul(65536n, Word.to_nat(80n, Wm.Wasm.Mem.grow.limit(wide))))),
        W.Wasm.mem.read_bytes(n, wide, bytes, Sd.Word.from_nat(64n, a)), n, wasm.bytes(n, wide, bytes, Sd.Word.from_nat(64n, a)))

def wasm.mem(m: Maybe<&2, Wm.Wasm.Mem>, +a: Nat, +n: Nat) -> Sized(Maybe.bind(&2, Wm.Wasm.Mem, T.Bytes(), m, z => Wh.Wasm.slice(a, n, z)), n):
  match m:
    case Some{+z}: wasm.slice(a, n, z)
    case None{}: Unit{}

def wasm(x: Wh.Wasm.Resident, +a: Nat, +n: Nat) -> Sized(Wh.Wasm.read(x, a, n), n):
  match x:
    case Wh.Wasm.Resident.live{+inst}: wasm.mem(W.Wasm.run.mem(inst), a, n)
    case Wh.Wasm.Resident.new{_, _}: Unit{}
    case Wh.Wasm.Resident.closed{_}: Unit{}

# SPIR-V: whole words, cut to the bytes
# -------------------------------------

def len.words(n: Nat, +at: U32, +b: Mm.Buffer) -> {size(S.Spirv.bytes(n, at, b)) == Nat.mul(n, 4n) : Nat}:
  match n:
    case 0n: {==}
    case 1n+(+p): Equal.cong(Nat, Nat, z => 4n+z, size(S.Spirv.bytes(p, U32.inc(at), b)), Nat.mul(p, 4n), len.words(p, U32.inc(at), b))

def len.take(xs: T.Bytes(), n: Nat, h: {Nat.is_le(n, size(xs)) == True{} : Bool}) -> {size(List.take(&2, B8(), xs, n)) == n : Nat}:
  match xs n:
    case _ 0n: Equal.cong(T.Bytes(), Nat, z => size(z), List.take(&2, B8(), xs, 0n), Nil{}, K.take.zero(B8(), xs))
    case Nil{} 1n+(+p): K.ff({size(List.take(&2, B8(), Nil{}, 1n+p)) == 1n+p : Nat}, h)
    case Con{+x, +rest} 1n+(+p): Equal.cong(Nat, Nat, z => 1n+z, size(List.take(&2, B8(), rest, p)), p, len.take(rest, p, h))

def len.drop(k: Nat, xs: T.Bytes(), +n: Nat, h: {size(xs) == Nat.add(n, k) : Nat}) -> {size(List.drop(&2, B8(), xs, k)) == n : Nat}:
  match k xs:
    case 0n +xs: K.trans3(Nat, size(List.drop(&2, B8(), xs, 0n)), size(xs), Nat.add(n, 0n), n, Equal.cong(T.Bytes(), Nat, z => size(z), List.drop(&2, B8(), xs, 0n), xs, K.drop.zero(B8(), xs)), h, K.add.zero(n))
    case 1n+(+p) Nil{}: K.zero.succ({size(List.drop(&2, B8(), Nil{}, 1n+p)) == n : Nat}, Nat.add(n, p), Equal.trans(Nat, 0n, Nat.add(n, 1n+p), 1n+Nat.add(n, p), h, K.add.succ(n, p)))
    case 1n+(+p) Con{_, +rest}: len.drop(p, rest, n, K.succ.inj(size(rest), Nat.add(n, p), Equal.trans(Nat, 1n+size(rest), Nat.add(n, 1n+p), 1n+Nat.add(n, p), h, K.add.succ(n, p))))

# the words that hold s bytes have so many bytes
def whole(+s: Nat, h: Di.Is(Nat.add(3n, s), Nat.div(Nat.add(3n, s), 4n), 3n, Nat.mod(Nat.add(3n, s), 4n))) -> {Nat.is_le(s, Nat.mul(Nat.div(Nat.add(3n, s), 4n), 4n)) == True{} : Bool}:
  (e, le) = h
  +q: Nat = Nat.mul(Nat.div(Nat.add(3n, s), 4n), 4n)
  +r: Nat = Nat.mod(Nat.add(3n, s), 4n)
  %K.add.comm(q, 3n) : {Nat.is_le(3n+s, _) == True{} : Bool}
  %Equal.sym(Nat, Nat.add(3n, s), Nat.add(q, r), e) : {Nat.is_le(_, Nat.add(q, 3n)) == True{} : Bool}
  K.le.mono(q, r, 3n, le)

def spirv.slice(+a: Nat, +n: Nat, +b: Mm.Buffer) -> Sized(Sh.Spirv.slice(a, n, b), n):
  +skip: Nat = Nat.mod(a, 4n)
  +s: Nat = Nat.add(n, skip)
  +k: Nat = Nat.div(Nat.add(3n, s), 4n)
  +at: U32 = U32.from_nat(Nat.div(a, 4n))
  +xs: T.Bytes() = S.Spirv.bytes(k, at, b)
  picked(Nat.is_le(Nat.add(a, n), Nat.mul(4n, U32.to_nat(Mm.Buffer.size(b)))) && S.Spirv.input.fits(Nat.sub(Nat.add(a, n), 1n)),
    List.drop(&2, B8(), List.take(&2, B8(), xs, s), skip), n,
    len.drop(skip, List.take(&2, B8(), xs, s), n, len.take(xs, s, (%Equal.sym(Nat, size(xs), Nat.mul(k, 4n), len.words(k, at, b)) : {Nat.is_le(s, _) == True{} : Bool}; whole(s, Di.divmod.is(Nat.add(3n, s), 3n))))))

def spirv.buffer(m: Maybe<&2, Mm.Buffer>, +a: Nat, +n: Nat) -> Sized(Maybe.bind(&2, Mm.Buffer, T.Bytes(), m, b => Sh.Spirv.slice(a, n, b)), n):
  match m:
    case Some{+b}: spirv.slice(a, n, b)
    case None{}: Unit{}

def spirv(x: Sh.Spirv.Resident, +a: Nat, +n: Nat) -> Sized(Sh.Spirv.read(x, a, n), n):
  match x:
    case Sh.Spirv.Resident.live{_, S.Spirv.State{Ds.Run.on{_, bs}, _, _, _, _, _, _}}: spirv.buffer(Mm.Buffers.at(bs, 1), a, n)
    case Sh.Spirv.Resident.live{_, S.Spirv.State{Ds.Run.unsupported{}, _, _, _, _, _, _}}: Unit{}
    case Sh.Spirv.Resident.new{_, _}: Unit{}
    case Sh.Spirv.Resident.closed{_}: Unit{}

# Both machines
# -------------

def either(x: I.X, +a: Nat, +n: Nat) -> Sized(I.read(x, a, n), n):
  match x:
    case I.X.wasm{_, w}: wasm(w, a, n)
    case I.X.spirv{_, s}: spirv(s, a, n)

# LEMMA
def is_n(+x: I.X, +a: Nat, +n: Nat, -bs: T.Bytes(), e: {I.read(x, a, n) == Some{bs} : MB()}) -> {size(bs) == n : Nat}:
  sized.get(I.read(x, a, n), n, bs, e, either(x, a, n))
