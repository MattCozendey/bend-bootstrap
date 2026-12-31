# Each instruction that writes to a memory asks first
# ===================================================
#
# Wasm.access of the pair looks at the instruction and its operands. If it says True, the step leaves each byte of the shared memory that is not safe to write as it was.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/nat.bend as Nt
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/proofs/sums.bend as U
import ../../shared/proofs/access.bend as A
import ../../shared/proofs/mem.bend as M
import ../../shared/proofs/host.bend as Ho
import ../../../Pair/Model/host.bend as H
import ../shared/shared/syntax.bend as Sx
import ../shared/shared/memory.bend as Mm
import ../shared/shared/num/simd.bend as Sm
import ../shared/exec.bend as Ex
import ../host.bend as Wh
import ./keep.bend as Kp
import ./narrow.bend as Nr
import ./still.bend as St
import ./stores.bend as So

def Vs() -> Data:
  List<&2, Sx.Wasm.Value>

# Numbers
# -------

# an address of 32 bits, as one of 64
def wide.u32(a: U32) -> {N.to(64n, Ex.Wasm.w64(a)) == U32.to_nat(a) : Nat}:
  match a:
    case U32{+w}:
      +n = N.to(32n, w)
      +f = Dou.fits.to(32n, w)
      Equal.trans(Nat, N.to(64n, Sd.Word.pad(32n, 32n, w)), N.to(64n, N.from(64n, n)), n,
        Equal.cong(Word(64n), Nat, x => N.to(64n, x), Sd.Word.pad(32n, 32n, w), N.from(64n, n),
          (%Q.inc.to(32n, w) : {Sd.Word.pad(32n, 32n, _) == N.from(64n, n) : Word(64n)}; N.pad(n, 32n, 32n, f))),
        N.fits.eq(64n, n, N.fits.more(32n, 32n, n, f)))

def addr.u32(a: U32) -> {N.to(64n, Ex.Wasm.addr(Sx.Wasm.Value.i32{a})) == U32.to_nat(a) : Nat}:
  match a:
    case U32{+w}:
      wide.u32(U32{w})

# the pages of a memory of 32-bit addresses, as a number of 32 bits
def pages.u32(+p: Word(64n), +hp: Kp.Capped(16n, p)) -> {U32.to_nat(Ex.Wasm.u32(p)) == N.to(64n, p) : Nat}:
  +n = N.to(64n, p)
  +f: {N.fits(32n, n) == True{} : Bool} = N.fits.le(32n, n, Q.times2(16n, 1n), hp, Dou.fits.times2(16n, 16n, 1n, {==}))
  Equal.trans(Nat, N.to(32n, Sd.Word.low(32n, 32n, p)), N.to(32n, N.from(32n, n)), n,
    Equal.cong(Word(32n), Nat, x => N.to(32n, x), Sd.Word.low(32n, 32n, p), N.from(32n, n),
      (%Q.inc.to(64n, p) : {Sd.Word.low(32n, 32n, _) == N.from(32n, n) : Word(32n)}; N.low(n, 32n, 32n))),
    N.fits.eq(32n, n, f))

# The four bytes of an i32
# ------------------------

def set.narrow(+t: Nat, +b: Mm.Wasm.Bytes(), +v: Word(8n)) -> {Ex.Wasm.write8(b, U.U(t), v) == Mm.Wasm.Bytes.set(False{}, N.from(64n, t), b, v) : Mm.Wasm.Bytes()}:
  %Equal.sym(Mm.Wasm.Bytes(), Ex.Wasm.write8(b, U.U(t), v), M.Tree.set(32n, N.from(32n, t), b, v), Ho.write8(t, b, v)) : {_ == Mm.Wasm.Bytes.set(False{}, N.from(64n, t), b, v) : Mm.Wasm.Bytes()}
  %Equal.sym(Mm.Wasm.Bytes(), Mm.Wasm.Bytes.set.go(32n, 32n, N.from(64n, t), b, v), M.Tree.set(32n, Sd.Word.low(32n, 32n, N.from(64n, t)), b, v), M.set.eq(32n, 32n, N.from(64n, t), b, v)) : {M.Tree.set(32n, N.from(32n, t), b, v) == _ : Mm.Wasm.Bytes()}
  %Equal.sym(Word(32n), Sd.Word.low(32n, 32n, N.from(64n, t)), N.from(32n, t), N.low(t, 32n, 32n)) : {M.Tree.set(32n, N.from(32n, t), b, v) == M.Tree.set(32n, _, b, v) : Mm.Wasm.Bytes()}
  {==}

def one.narrow(+live: H.Live, +p: Word(64n), +b: Mm.Wasm.Bytes(), +t: Nat, +v: Word(8n), +hp: Kp.Capped(16n, p), +ht: {Nat.is_lt(t, Kp.Size(p)) == True{} : Bool}, +hs: {H.Live.safe(live, t, 1n) == True{} : Bool}) -> Kp.Same(live, False{}, p, b, Ex.Wasm.write8(b, U.U(t), v)):
  %Equal.sym(Mm.Wasm.Bytes(), Ex.Wasm.write8(b, U.U(t), v), Mm.Wasm.Bytes.set(False{}, N.from(64n, t), b, v), set.narrow(t, b, v)) : Kp.Same(live, False{}, p, b, _)
  Kp.one(live, False{}, p, b, t, v, hp, ht, hs)

# the bytes xs from t on
def list.narrow(xs: List<&2, Word(8n)>, n: Nat, +live: H.Live, +p: Word(64n), +b: Mm.Wasm.Bytes(), +t: Nat, +hp: Kp.Capped(16n, p), +hn: {List.length(&2, Word(8n), xs) == n : Nat}, +hb: {Nat.is_le(Nat.add(t, n), Kp.Size(p)) == True{} : Bool}, +hs: {H.Live.safe(live, t, n) == True{} : Bool}) ->
  Kp.Same(live, False{}, p, b, Ex.Wasm.write.bytes(xs, U.U(t), b)):
  match xs n:
    case Nil{} _:
      Kp.same.refl(live, False{}, p, b)
    case Con{+x, +rest} 0n:
      K.zero.succ(Kp.Same(live, False{}, p, b, Ex.Wasm.write.bytes(Con{x, rest}, U.U(t), b)), List.length(&2, Word(8n), rest), Equal.sym(Nat, 1n+List.length(&2, Word(8n), rest), 0n, hn))
    case Con{+x, +rest} 1n++q:
      +c = Ex.Wasm.write8(b, U.U(t), x)
      Kp.same.trans(live, False{}, p, b, c, Ex.Wasm.write.bytes(rest, U.U(1n+t), c), one.narrow(live, p, b, t, x, hp, Kp.first.in(t, q, Kp.Size(p), hb), Kp.first.safe(live, t, q, hs)),
        list.narrow(rest, q, live, p, c, 1n+t, hp, K.succ.inj(List.length(&2, Word(8n), rest), q, hn), Kp.rest.in(t, q, Kp.Size(p), hb), Kp.rest.safe(live, t, q, hs)))

def four(+v: U32) -> List<&2, Word(8n)>:
  [Sd.Byte.from_u32(v), Sd.Byte.from_u32(U32.shrn(v, 8n)), Sd.Byte.from_u32(U32.shrn(v, 16n)), Sd.Byte.from_u32(U32.shrn(v, 24n))]

def write32(+t: Nat, +b: Mm.Wasm.Bytes(), +v: U32) -> {Ex.Wasm.write32(b, U.U(t), v) == Ex.Wasm.write.bytes(four(v), U.U(t), b) : Mm.Wasm.Bytes()}:
  +b0 = Sd.Byte.from_u32(v)
  +b1 = Sd.Byte.from_u32(U32.shrn(v, 8n))
  +b2 = Sd.Byte.from_u32(U32.shrn(v, 16n))
  +b3 = Sd.Byte.from_u32(U32.shrn(v, 24n))
  %Equal.sym(U32, U32.add(U.U(t), 1), U.U(1n+t), Ho.next.u32(t, 1n)) : {Ex.Wasm.write8(Ex.Wasm.write8(Ex.Wasm.write8(Ex.Wasm.write8(b, U.U(t), b0), _, b1), U32.add(U.U(t), 2), b2), U32.add(U.U(t), 3), b3) == Ex.Wasm.write.bytes(four(v), U.U(t), b) : Mm.Wasm.Bytes()}
  %Equal.sym(U32, U32.add(U.U(t), 2), U.U(2n+t), Ho.next.u32(t, 2n)) : {Ex.Wasm.write8(Ex.Wasm.write8(Ex.Wasm.write8(Ex.Wasm.write8(b, U.U(t), b0), U.U(1n+t), b1), _, b2), U32.add(U.U(t), 3), b3) == Ex.Wasm.write.bytes(four(v), U.U(t), b) : Mm.Wasm.Bytes()}
  %Equal.sym(U32, U32.add(U.U(t), 3), U.U(3n+t), Ho.next.u32(t, 3n)) : {Ex.Wasm.write8(Ex.Wasm.write8(Ex.Wasm.write8(Ex.Wasm.write8(b, U.U(t), b0), U.U(1n+t), b1), U.U(2n+t), b2), _, b3) == Ex.Wasm.write.bytes(four(v), U.U(t), b) : Mm.Wasm.Bytes()}
  {==}

# the count of the bytes of Wasm.store.of
def Count(wide: Bool) -> Nat:
  match wide:
    case True{}:
      4n
    case False{}:
      1n

def store.of.nat(wide: Bool, +live: H.Live, +p: Word(64n), +b: Mm.Wasm.Bytes(), +t: Nat, +v: U32, +hp: Kp.Capped(16n, p), +hb: {Nat.is_le(Nat.add(t, Count(wide)), Kp.Size(p)) == True{} : Bool}, +hs: {H.Live.safe(live, t, Count(wide)) == True{} : Bool}) ->
  Kp.Same(live, False{}, p, b, Ex.Wasm.store.of(wide, b, U.U(t), v)):
  match wide:
    case True{}:
      %Equal.sym(Mm.Wasm.Bytes(), Ex.Wasm.write32(b, U.U(t), v), Ex.Wasm.write.bytes(four(v), U.U(t), b), write32(t, b, v)) : Kp.Same(live, False{}, p, b, _)
      list.narrow(four(v), 4n, live, p, b, t, hp, {==}, hb, hs)
    case False{}:
      one.narrow(live, p, b, t, Sd.Byte.from_u32(v), hp, Kp.first.in(t, 0n, Kp.Size(p), hb), hs)

def store.of(+wide: Bool, +live: H.Live, +p: Word(64n), +b: Mm.Wasm.Bytes(), +a: U32, +v: U32, +hp: Kp.Capped(16n, p), +hb: {Nat.is_le(Nat.add(U32.to_nat(a), Count(wide)), Kp.Size(p)) == True{} : Bool}, +hs: {H.Live.safe(live, U32.to_nat(a), Count(wide)) == True{} : Bool}) ->
  Kp.Same(live, False{}, p, b, Ex.Wasm.store.of(wide, b, a, v)):
  %Nt.from.to(a) : Kp.Same(live, False{}, p, b, Ex.Wasm.store.of(wide, b, _, v))
  store.of.nat(wide, live, p, b, U32.to_nat(a), v, hp, hb, hs)

# i32.store and i32.store8 of a memory of 32-bit addresses
# --------------------------------------------------------

# a step that may write needs the bytes only if it writes to the shared memory
def If(+ix: U32, +x: U32, +live: H.Live, +a: Nat, +n: Nat) -> Type:
  {U32.is_eq(ix, x) == True{} : Bool} -> {H.Live.safe(live, a, n) == True{} : Bool}

def Bytes4(wide: Bool) -> U32:
  match wide:
    case True{}:
      4
    case False{}:
      1

def narrow.same(+wide: Bool, +live: H.Live, +p: Word(64n), +x2: Maybe<&2, Word(64n)>, +b: Mm.Wasm.Bytes(), +a: U32, +c: U32, +v: U32, +hp: Kp.Capped(16n, p),
  +hi: K.P2({U32.to_nat(U32.add(a, c)) == Nat.add(U32.to_nat(a), U32.to_nat(c)) : Nat}, {Nat.is_le(Nat.add(U32.to_nat(U32.add(a, c)), Count(wide)), Q.times2(16n, U32.to_nat(Ex.Wasm.u32(p)))) == True{} : Bool}),
  +hs: {H.Live.safe(live, Nat.add(U32.to_nat(a), U32.to_nat(c)), Count(wide)) == True{} : Bool}) -> Kp.Kept(live, Mm.Wasm.Mem{False{}, p, x2, b}, Mm.Wasm.Mem{False{}, p, x2, Ex.Wasm.store.of(wide, b, U32.add(a, c), v)}):
  (+e, +l) = hi
  Kp.kept.of(live, False{}, p, x2, x2, b, Ex.Wasm.store.of(wide, b, U32.add(a, c), v), hp,
    store.of(wide, live, p, b, U32.add(a, c), v, hp,
      (%pages.u32(p, hp) : {Nat.is_le(Nat.add(U32.to_nat(U32.add(a, c)), Count(wide)), Q.times2(16n, _)) == True{} : Bool}; l),
      (%Equal.sym(Nat, U32.to_nat(U32.add(a, c)), Nat.add(U32.to_nat(a), U32.to_nat(c)), e) : {H.Live.safe(live, _, Count(wide)) == True{} : Bool}; hs)))

def inside4(+wide: Bool, +p: U32, +a: U32, +c: U32, +h: {Ex.Wasm.inside(p, a, c, Bytes4(wide)) == True{} : Bool}) ->
  K.P2({U32.to_nat(U32.add(a, c)) == Nat.add(U32.to_nat(a), U32.to_nat(c)) : Nat}, {Nat.is_le(Nat.add(U32.to_nat(U32.add(a, c)), Count(wide)), Q.times2(16n, U32.to_nat(p))) == True{} : Bool}):
  match wide:
    case True{}:
      Nr.inside(p, a, c, 4, h)
    case False{}:
      Nr.inside(p, a, c, 1, h)

def store32.if(ok: Bool, +wide: Bool, +live: H.Live, +ix: U32, +s: Ex.Wasm.Store, +x: U32, +p: Word(64n), +x2: Maybe<&2, Word(64n)>, +b: Mm.Wasm.Bytes(), +a: U32, +c: U32, +v: U32, +stack: Vs(), +z: Kp.Sized(Ex.Wasm.Store.mem(s, ix)),
  +h: {Ex.Wasm.Store.mem(s, x) == Some{Mm.Wasm.Mem{False{}, p, x2, b}} : So.MM()}, +e: {Ex.Wasm.inside(Ex.Wasm.u32(p), a, c, Bytes4(wide)) == ok : Bool}, g: If(ix, x, live, Nat.add(U32.to_nat(a), U32.to_nat(c)), Count(wide))) ->
  So.To.plain(live, ix, s, Ex.Wasm.store32.stored(ok, wide, U32.add(a, c), v, x, p, x2, b, stack, s)):
  match ok:
    case True{}:
      So.with(live, ix, s, x, Mm.Wasm.Mem{False{}, p, x2, b}, Mm.Wasm.Mem{False{}, p, x2, Ex.Wasm.store.of(wide, b, U32.add(a, c), v)}, z, h,
        +i => narrow.same(wide, live, p, x2, b, a, c, v, So.sized.at(ix, s, x, Mm.Wasm.Mem{False{}, p, x2, b}, z, h, i), inside4(wide, Ex.Wasm.u32(p), a, c, e), g(i)))
    case False{}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)

# The stores of the memory model
# ------------------------------

def stored(+k: Nat, +live: H.Live, +ix: U32, +s: Ex.Wasm.Store, +x: U32, +m: Mm.Wasm.Mem, +a: Word(64n), +c: Word(64n), +v: Word(Mm.Wasm.Bytes.bits(k)), +stack: Vs(), +hk: {N.fits(64n, k) == True{} : Bool}, +z: Kp.Sized(Ex.Wasm.Store.mem(s, ix)),
  +h: {Ex.Wasm.Store.mem(s, x) == Some{m} : So.MM()}, g: If(ix, x, live, Nat.add(N.to(64n, a), N.to(64n, c)), k)) -> So.To.plain(live, ix, s, Ex.Wasm.stored(Mm.Wasm.Mem.store(k, m, a, c, v), x, stack, s)):
  So.stored(Mm.Wasm.Mem.store(k, m, a, c, v), live, ix, s, x, m, stack, z, h, +i => So.store(k, live, m, a, c, v, hk, So.sized.at(ix, s, x, m, z, h, i), g(i)))

def store.at(+bits: Maybe<&2, Nat>, +v: Sx.Wasm.Value, +live: H.Live, +ix: U32, +s: Ex.Wasm.Store, +x: U32, +m: Mm.Wasm.Mem, +a: Word(64n), +c: Word(64n), +stack: Vs(), +z: Kp.Sized(Ex.Wasm.Store.mem(s, ix)), +h: {Ex.Wasm.Store.mem(s, x) == Some{m} : So.MM()},
  g: If(ix, x, live, Nat.add(N.to(64n, a), N.to(64n, c)), Wh.Wasm.width(bits, v))) -> So.To.plain(live, ix, s, Ex.Wasm.store.at(bits, v, Some{m}, x, a, c, stack, s)):
  match bits v:
    case None{} Sx.Wasm.Value.i32{U32{+w}}:
      stored(4n, live, ix, s, x, m, a, c, w, stack, {==}, z, h, g)
    case None{} Sx.Wasm.Value.i64{+w}:
      stored(8n, live, ix, s, x, m, a, c, w, stack, {==}, z, h, g)
    case None{} Sx.Wasm.Value.f32{+w}:
      stored(4n, live, ix, s, x, m, a, c, w, stack, {==}, z, h, g)
    case None{} Sx.Wasm.Value.f64{+w}:
      stored(8n, live, ix, s, x, m, a, c, w, stack, {==}, z, h, g)
    case None{} Sx.Wasm.Value.v128{_}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case None{} Sx.Wasm.Value.null{_}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case None{} Sx.Wasm.Value.func{_}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case None{} Sx.Wasm.Value.exn{_}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case None{} Sx.Wasm.Value.extern{_}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Some{8n} Sx.Wasm.Value.i32{U32{+w}}:
      stored(1n, live, ix, s, x, m, a, c, Sd.Word.low(8n, 24n, w), stack, {==}, z, h, g)
    case Some{8n} Sx.Wasm.Value.i64{+w}:
      stored(1n, live, ix, s, x, m, a, c, Sd.Word.low(8n, 56n, w), stack, {==}, z, h, g)
    case Some{8n} Sx.Wasm.Value.f32{_}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Some{8n} Sx.Wasm.Value.f64{_}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Some{8n} Sx.Wasm.Value.v128{_}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Some{8n} Sx.Wasm.Value.null{_}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Some{8n} Sx.Wasm.Value.func{_}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Some{8n} Sx.Wasm.Value.exn{_}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Some{8n} Sx.Wasm.Value.extern{_}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Some{16n} Sx.Wasm.Value.i32{U32{+w}}:
      stored(2n, live, ix, s, x, m, a, c, Sd.Word.low(16n, 16n, w), stack, {==}, z, h, g)
    case Some{16n} Sx.Wasm.Value.i64{+w}:
      stored(2n, live, ix, s, x, m, a, c, Sd.Word.low(16n, 48n, w), stack, {==}, z, h, g)
    case Some{16n} Sx.Wasm.Value.f32{_}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Some{16n} Sx.Wasm.Value.f64{_}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Some{16n} Sx.Wasm.Value.v128{_}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Some{16n} Sx.Wasm.Value.null{_}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Some{16n} Sx.Wasm.Value.func{_}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Some{16n} Sx.Wasm.Value.exn{_}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Some{16n} Sx.Wasm.Value.extern{_}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Some{32n} Sx.Wasm.Value.i32{_}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Some{32n} Sx.Wasm.Value.i64{+w}:
      stored(4n, live, ix, s, x, m, a, c, Sd.Word.low(32n, 32n, w), stack, {==}, z, h, g)
    case Some{32n} Sx.Wasm.Value.f32{_}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Some{32n} Sx.Wasm.Value.f64{_}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Some{32n} Sx.Wasm.Value.v128{_}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Some{32n} Sx.Wasm.Value.null{_}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Some{32n} Sx.Wasm.Value.func{_}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Some{32n} Sx.Wasm.Value.exn{_}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Some{32n} Sx.Wasm.Value.extern{_}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Some{0n} _:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Some{1n} _:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Some{2n} _:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Some{3n} _:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Some{4n} _:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Some{5n} _:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Some{6n} _:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Some{7n} _:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Some{9n} _:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Some{10n} _:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Some{11n} _:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Some{12n} _:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Some{13n} _:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Some{14n} _:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Some{15n} _:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Some{17n} _:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Some{18n} _:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Some{19n} _:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Some{20n} _:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Some{21n} _:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Some{22n} _:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Some{23n} _:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Some{24n} _:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Some{25n} _:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Some{26n} _:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Some{27n} _:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Some{28n} _:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Some{29n} _:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Some{30n} _:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Some{31n} _:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Some{33n+_} _:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)

# The window of the call
# ----------------------

# the window speaks of the address width of the memory that it guards
def Wide(+w: Bool, m: So.MM()) -> Data:
  match m:
    case None{}:
      Unit
    case Some{Mm.Wasm.Mem{+w2, _, _, _}}:
      {w == w2 : Bool}

def wide.at(+w: Bool, +ix: U32, +s: Ex.Wasm.Store, +x: U32, +m: Mm.Wasm.Mem, g: Wide(w, Ex.Wasm.Store.mem(s, ix)), h: {Ex.Wasm.Store.mem(s, x) == Some{m} : So.MM()}, e: {U32.is_eq(ix, x) == True{} : Bool}) -> Wide(w, Some{m}):
  %h : Wide(w, _)
  %Q.eq.of(ix, x, e) : Wide(w, Ex.Wasm.Store.mem(s, _))
  g

def allowed(+ix: U32, +w: Bool, +lo: Nat, +hi: Nat, +live: H.Live, +x: U32, +a: Nat, +n: Nat, +g: {Wh.Wasm.allows(Wh.Wasm.Window{ix, w, lo, hi, live}, x, a, n) == True{} : Bool}, e: {U32.is_eq(ix, x) == True{} : Bool}) -> {H.Live.safe(live, a, n) == True{} : Bool}:
  K.and.l(H.Live.safe(live, a, n), Nat.is_eq(n, 0n) || Nat.is_le(Nat.add(a, n), lo) || Nat.is_le(hi, a),
    (%e : {Bool.or(Bool.not(_), H.Live.safe(live, a, n) && (Nat.is_eq(n, 0n) || Nat.is_le(Nat.add(a, n), lo) || Nat.is_le(hi, a))) == True{} : Bool}; g))

# The bulk writes
# ---------------

def fill.of(m: So.MM(), +live: H.Live, +ix: U32, +s: Ex.Wasm.Store, +x: U32, +d: Word(64n), +v: Word(8n), +n: Word(64n), +stack: Vs(), +z: Kp.Sized(Ex.Wasm.Store.mem(s, ix)), +h: {Ex.Wasm.Store.mem(s, x) == m : So.MM()},
  g: If(ix, x, live, N.to(64n, d), N.to(64n, n))) -> So.To.plain(live, ix, s, Ex.Wasm.stored(Maybe.bind(&2, Mm.Wasm.Mem, Mm.Wasm.Mem, m, y => Mm.Wasm.Mem.fill(y, d, v, n)), x, stack, s)):
  match m:
    case None{}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Some{+y}:
      So.stored(Mm.Wasm.Mem.fill(y, d, v, n), live, ix, s, x, y, stack, z, h, +i => So.fill(live, y, d, v, n, So.sized.at(ix, s, x, y, z, h, i), g(i)))

def init.of(m: So.MM(), +live: H.Live, +ix: U32, +s: Ex.Wasm.Store, +x: U32, +d: Word(64n), +xs: List<&2, Word(8n)>, +j: Word(32n), +n: Word(32n), +stack: Vs(), +z: Kp.Sized(Ex.Wasm.Store.mem(s, ix)), +h: {Ex.Wasm.Store.mem(s, x) == m : So.MM()},
  g: If(ix, x, live, N.to(64n, d), N.to(64n, Sd.Word.pad(32n, 32n, n)))) -> So.To.plain(live, ix, s, Ex.Wasm.stored(Maybe.bind(&2, Mm.Wasm.Mem, Mm.Wasm.Mem, m, y => Mm.Wasm.Mem.init(y, d, xs, j, n)), x, stack, s)):
  match m:
    case None{}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Some{+y}:
      So.stored(Mm.Wasm.Mem.init(y, d, xs, j, n), live, ix, s, x, y, stack, z, h, +i => So.init(live, y, d, xs, j, n, So.sized.at(ix, s, x, y, z, h, i), g(i)))

def copy.of(m: So.MM(), src: So.MM(), +live: H.Live, +ix: U32, +s: Ex.Wasm.Store, +x: U32, +d: Word(64n), +c: Word(64n), +n: Word(64n), +stack: Vs(), +z: Kp.Sized(Ex.Wasm.Store.mem(s, ix)), +h: {Ex.Wasm.Store.mem(s, x) == m : So.MM()},
  g: If(ix, x, live, N.to(64n, d), N.to(64n, n))) -> So.To.plain(live, ix, s, Ex.Wasm.exec.memory_copy.of(m, src, x, d, c, n, stack, s)):
  match m src:
    case Some{+y} Some{+b}:
      So.stored(Mm.Wasm.Mem.copy(y, d, b, c, n), live, ix, s, x, y, stack, z, h, +i => So.copy(live, y, d, b, c, n, So.sized.at(ix, s, x, y, z, h, i), g(i)))
    case None{} _:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Some{_} None{}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
