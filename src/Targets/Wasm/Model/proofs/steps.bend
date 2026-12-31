# One step of a WASM machine and the shared memory
# ================================================
#
# If Wasm.access of the pair lets the next instruction run, the step changes no byte of the shared memory that is not safe to write, and the memory does not get shorter.
# This speaks of Wasm.step itself, so an instruction that writes and is not in the list of Wasm.access would make it false.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/nat.bend as Nt
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/proofs/sums.bend as U
import ../../shared/proofs/access.bend as A
import ../../shared/proofs/grow.bend as Gr
import ../../shared/proofs/host.bend as Ho
import ../../../Pair/Model/host.bend as H
import ../shared/shared/syntax.bend as Sx
import ../shared/shared/memory.bend as Mm
import ../shared/shared/num/simd.bend as Sm
import ../shared/exec.bend as Ex
import ../host.bend as Wh
import ./keep.bend as Kp
import ./still.bend as St
import ./stores.bend as So
import ./writes.bend as Wr

# Loads
# -----

def Peek.bytes(-A: Data, r: Ex.Wasm.Peek<A>) -> Mm.Wasm.Bytes():
  match r:
    case Ex.Wasm.Peek{_, m}:
      m

def value.bytes(r: Ex.Wasm.Peek<Word(8n)>) -> {Peek.bytes(U32, Ex.Wasm.peek.value(r)) == Peek.bytes(Word(8n), r) : Mm.Wasm.Bytes()}:
  match r:
    case Ex.Wasm.Peek{_, _}:
      {==}

# a read gives the bytes back as they were
def load.of.nat(wide: Bool, +b: Mm.Wasm.Bytes(), +a: Nat) -> {Peek.bytes(U32, Ex.Wasm.load.of(wide, b, U.U(a))) == b : Mm.Wasm.Bytes()}:
  match wide:
    case True{}:
      Equal.cong(Ex.Wasm.Peek<U32>, Mm.Wasm.Bytes(), r => Peek.bytes(U32, r), Ex.Wasm.read32(b, U.U(a)), Ho.Seen32(Ho.Quad(Ho.At(a, b), Ho.At(1n+a, b), Ho.At(2n+a, b), Ho.At(3n+a, b)), b), Ho.read32.of(a, b))
    case False{}:
      Equal.trans(Mm.Wasm.Bytes(), Peek.bytes(U32, Ex.Wasm.peek.value(Ex.Wasm.read8(b, U.U(a)))), Peek.bytes(Word(8n), Ex.Wasm.read8(b, U.U(a))), b, value.bytes(Ex.Wasm.read8(b, U.U(a))),
        Equal.cong(Ex.Wasm.Peek<Word(8n)>, Mm.Wasm.Bytes(), r => Peek.bytes(Word(8n), r), Ex.Wasm.read8(b, U.U(a)), Ho.Seen(Ho.At(a, b), b), Ho.read8(a, b)))

def load.of(+wide: Bool, +b: Mm.Wasm.Bytes(), +a: U32) -> {Peek.bytes(U32, Ex.Wasm.load.of(wide, b, a)) == b : Mm.Wasm.Bytes()}:
  %Nt.from.to(a) : {Peek.bytes(U32, Ex.Wasm.load.of(wide, b, _)) == b : Mm.Wasm.Bytes()}
  load.of.nat(wide, b, U32.to_nat(a))

def load32.peeked(r: Ex.Wasm.Peek<U32>, +live: H.Live, +ix: U32, +s: Ex.Wasm.Store, +x: U32, +p: Word(64n), +x2: Maybe<&2, Word(64n)>, +b: Mm.Wasm.Bytes(), +stack: Wr.Vs(), +z: Kp.Sized(Ex.Wasm.Store.mem(s, ix)),
  +h: {Ex.Wasm.Store.mem(s, x) == Some{Mm.Wasm.Mem{False{}, p, x2, b}} : So.MM()}, +e: {Peek.bytes(U32, r) == b : Mm.Wasm.Bytes()}) -> So.To.plain(live, ix, s, Ex.Wasm.load32.peeked(r, x, p, x2, stack, s)):
  match r:
    case Ex.Wasm.Peek{+v, +c}:
      So.with(live, ix, s, x, Mm.Wasm.Mem{False{}, p, x2, b}, Mm.Wasm.Mem{False{}, p, x2, c}, z, h,
        +i => (%Equal.sym(Mm.Wasm.Bytes(), c, b, e) : Kp.Kept(live, Mm.Wasm.Mem{False{}, p, x2, b}, Mm.Wasm.Mem{False{}, p, x2, _});
          Kp.kept.refl(live, Mm.Wasm.Mem{False{}, p, x2, b}, So.sized.at(ix, s, x, Mm.Wasm.Mem{False{}, p, x2, b}, z, h, i))))

def load32.loaded(ok: Bool, +wide: Bool, +ea: U32, +live: H.Live, +ix: U32, +s: Ex.Wasm.Store, +x: U32, +p: Word(64n), +x2: Maybe<&2, Word(64n)>, +b: Mm.Wasm.Bytes(), +stack: Wr.Vs(), +z: Kp.Sized(Ex.Wasm.Store.mem(s, ix)),
  +h: {Ex.Wasm.Store.mem(s, x) == Some{Mm.Wasm.Mem{False{}, p, x2, b}} : So.MM()}) -> So.To.plain(live, ix, s, Ex.Wasm.load32.loaded(ok, wide, ea, x, p, x2, b, stack, s)):
  match ok:
    case True{}:
      load32.peeked(Ex.Wasm.load.of(wide, b, ea), live, ix, s, x, p, x2, b, stack, z, h, load.of(wide, b, ea))
    case False{}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)

def load.int(+t: Sx.Wasm.Numtype, +k: Nat, +sx: Bool, +m: Mm.Wasm.Mem, +a: Word(64n), +c: Word(64n), +stack: Wr.Vs(), +s: Ex.Wasm.Store) -> {St.Plain.mems(Ex.Wasm.load.int(t, k, sx, m, a, c, stack, s)) == Ex.Wasm.Store.mems(s) : St.MS()}:
  match t k:
    case Sx.Wasm.Numtype.i32{} 0n:
      {==}
    case Sx.Wasm.Numtype.i32{} 1n:
      {==}
    case Sx.Wasm.Numtype.i32{} 2n:
      {==}
    case Sx.Wasm.Numtype.i32{} 3n:
      {==}
    case Sx.Wasm.Numtype.i32{} 4n:
      {==}
    case Sx.Wasm.Numtype.i32{} 5n:
      {==}
    case Sx.Wasm.Numtype.i32{} 6n:
      {==}
    case Sx.Wasm.Numtype.i32{} 7n:
      {==}
    case Sx.Wasm.Numtype.i32{} 8n:
      St.loaded(8n, Mm.Wasm.Mem.load(1n, m, a, c), w => Sx.Wasm.Value.i32{U32{Sd.Word.extend(8n, 24n, sx, w)}}, stack, s)
    case Sx.Wasm.Numtype.i32{} 9n:
      {==}
    case Sx.Wasm.Numtype.i32{} 10n:
      {==}
    case Sx.Wasm.Numtype.i32{} 11n:
      {==}
    case Sx.Wasm.Numtype.i32{} 12n:
      {==}
    case Sx.Wasm.Numtype.i32{} 13n:
      {==}
    case Sx.Wasm.Numtype.i32{} 14n:
      {==}
    case Sx.Wasm.Numtype.i32{} 15n:
      {==}
    case Sx.Wasm.Numtype.i32{} 16n:
      St.loaded(16n, Mm.Wasm.Mem.load(2n, m, a, c), w => Sx.Wasm.Value.i32{U32{Sd.Word.extend(16n, 16n, sx, w)}}, stack, s)
    case Sx.Wasm.Numtype.i32{} 17n+_:
      {==}
    case Sx.Wasm.Numtype.i64{} 0n:
      {==}
    case Sx.Wasm.Numtype.i64{} 1n:
      {==}
    case Sx.Wasm.Numtype.i64{} 2n:
      {==}
    case Sx.Wasm.Numtype.i64{} 3n:
      {==}
    case Sx.Wasm.Numtype.i64{} 4n:
      {==}
    case Sx.Wasm.Numtype.i64{} 5n:
      {==}
    case Sx.Wasm.Numtype.i64{} 6n:
      {==}
    case Sx.Wasm.Numtype.i64{} 7n:
      {==}
    case Sx.Wasm.Numtype.i64{} 8n:
      St.loaded(8n, Mm.Wasm.Mem.load(1n, m, a, c), w => Sx.Wasm.Value.i64{Sd.Word.extend(8n, 56n, sx, w)}, stack, s)
    case Sx.Wasm.Numtype.i64{} 9n:
      {==}
    case Sx.Wasm.Numtype.i64{} 10n:
      {==}
    case Sx.Wasm.Numtype.i64{} 11n:
      {==}
    case Sx.Wasm.Numtype.i64{} 12n:
      {==}
    case Sx.Wasm.Numtype.i64{} 13n:
      {==}
    case Sx.Wasm.Numtype.i64{} 14n:
      {==}
    case Sx.Wasm.Numtype.i64{} 15n:
      {==}
    case Sx.Wasm.Numtype.i64{} 16n:
      St.loaded(16n, Mm.Wasm.Mem.load(2n, m, a, c), w => Sx.Wasm.Value.i64{Sd.Word.extend(16n, 48n, sx, w)}, stack, s)
    case Sx.Wasm.Numtype.i64{} 17n:
      {==}
    case Sx.Wasm.Numtype.i64{} 18n:
      {==}
    case Sx.Wasm.Numtype.i64{} 19n:
      {==}
    case Sx.Wasm.Numtype.i64{} 20n:
      {==}
    case Sx.Wasm.Numtype.i64{} 21n:
      {==}
    case Sx.Wasm.Numtype.i64{} 22n:
      {==}
    case Sx.Wasm.Numtype.i64{} 23n:
      {==}
    case Sx.Wasm.Numtype.i64{} 24n:
      {==}
    case Sx.Wasm.Numtype.i64{} 25n:
      {==}
    case Sx.Wasm.Numtype.i64{} 26n:
      {==}
    case Sx.Wasm.Numtype.i64{} 27n:
      {==}
    case Sx.Wasm.Numtype.i64{} 28n:
      {==}
    case Sx.Wasm.Numtype.i64{} 29n:
      {==}
    case Sx.Wasm.Numtype.i64{} 30n:
      {==}
    case Sx.Wasm.Numtype.i64{} 31n:
      {==}
    case Sx.Wasm.Numtype.i64{} 32n:
      St.loaded(32n, Mm.Wasm.Mem.load(4n, m, a, c), w => Sx.Wasm.Value.i64{Sd.Word.extend(32n, 32n, sx, w)}, stack, s)
    case Sx.Wasm.Numtype.i64{} 33n+_:
      {==}
    case Sx.Wasm.Numtype.f32{} _:
      {==}
    case Sx.Wasm.Numtype.f64{} _:
      {==}

def load.at(+t: Sx.Wasm.Numtype, +pack: Maybe<&2, Sx.Wasm.Pack>, +m: Mm.Wasm.Mem, +a: Word(64n), +c: Word(64n), +stack: Wr.Vs(), +s: Ex.Wasm.Store) -> {St.Plain.mems(Ex.Wasm.load.at(Some{m}, t, pack, a, c, stack, s)) == Ex.Wasm.Store.mems(s) : St.MS()}:
  match t pack:
    case Sx.Wasm.Numtype.i32{} None{}:
      St.loaded(32n, Mm.Wasm.Mem.load(4n, m, a, c), w => Sx.Wasm.Value.i32{U32{w}}, stack, s)
    case Sx.Wasm.Numtype.i32{} Some{Sx.Wasm.Pack{+k, +sx}}:
      load.int(Sx.Wasm.Numtype.i32{}, k, sx, m, a, c, stack, s)
    case Sx.Wasm.Numtype.i64{} None{}:
      St.loaded(64n, Mm.Wasm.Mem.load(8n, m, a, c), w => Sx.Wasm.Value.i64{w}, stack, s)
    case Sx.Wasm.Numtype.i64{} Some{Sx.Wasm.Pack{+k, +sx}}:
      load.int(Sx.Wasm.Numtype.i64{}, k, sx, m, a, c, stack, s)
    case Sx.Wasm.Numtype.f32{} None{}:
      St.loaded(32n, Mm.Wasm.Mem.load(4n, m, a, c), w => Sx.Wasm.Value.f32{w}, stack, s)
    case Sx.Wasm.Numtype.f32{} Some{Sx.Wasm.Pack{+k, +sx}}:
      load.int(Sx.Wasm.Numtype.f32{}, k, sx, m, a, c, stack, s)
    case Sx.Wasm.Numtype.f64{} None{}:
      St.loaded(64n, Mm.Wasm.Mem.load(8n, m, a, c), w => Sx.Wasm.Value.f64{w}, stack, s)
    case Sx.Wasm.Numtype.f64{} Some{Sx.Wasm.Pack{+k, +sx}}:
      load.int(Sx.Wasm.Numtype.f64{}, k, sx, m, a, c, stack, s)

# a step that leaves the memories as they were
def still(p: Ex.Wasm.Plain, -live: H.Live, +ix: U32, +s: Ex.Wasm.Store, +z: Kp.Sized(Ex.Wasm.Store.mem(s, ix)), e: {St.Plain.mems(p) == Ex.Wasm.Store.mems(s) : St.MS()}) -> So.To.plain(live, ix, s, p):
  So.to.same(live, ix, s, St.Plain.store(p), z, e)

def load.by(k: Nat, a: Sx.Wasm.Value, +live: H.Live, +ix: U32, +s: Ex.Wasm.Store, +x: U32, +p: Word(64n), +x2: Maybe<&2, Word(64n)>, +b: Mm.Wasm.Bytes(), +t: Sx.Wasm.Numtype, +pack: Maybe<&2, Sx.Wasm.Pack>, +c: Word(64n), +stack: Wr.Vs(), +z: Kp.Sized(Ex.Wasm.Store.mem(s, ix)),
  +h: {Ex.Wasm.Store.mem(s, x) == Some{Mm.Wasm.Mem{False{}, p, x2, b}} : So.MM()}) -> So.To.plain(live, ix, s, Ex.Wasm.load.by(k, a, Mm.Wasm.Mem{False{}, p, x2, b}, x, t, pack, c, stack, s)):
  match k a:
    case 0n +av:
      still(Ex.Wasm.load.at(Some{Mm.Wasm.Mem{False{}, p, x2, b}}, t, pack, Ex.Wasm.addr(av), c, stack, s), live, ix, s, z, load.at(t, pack, Mm.Wasm.Mem{False{}, p, x2, b}, Ex.Wasm.addr(av), c, stack, s))
    case 1n Sx.Wasm.Value.i32{+av}:
      load32.loaded(Ex.Wasm.inside(Ex.Wasm.u32(p), av, Ex.Wasm.u32(c), 1), False{}, U32.add(av, Ex.Wasm.u32(c)), live, ix, s, x, p, x2, b, stack, z, h)
    case 1n Sx.Wasm.Value.i64{+av}:
      still(Ex.Wasm.load.at(Some{Mm.Wasm.Mem{False{}, p, x2, b}}, t, pack, Ex.Wasm.addr(Sx.Wasm.Value.i64{av}), c, stack, s), live, ix, s, z, load.at(t, pack, Mm.Wasm.Mem{False{}, p, x2, b}, Ex.Wasm.addr(Sx.Wasm.Value.i64{av}), c, stack, s))
    case 1n Sx.Wasm.Value.f32{+av}:
      still(Ex.Wasm.load.at(Some{Mm.Wasm.Mem{False{}, p, x2, b}}, t, pack, Ex.Wasm.addr(Sx.Wasm.Value.f32{av}), c, stack, s), live, ix, s, z, load.at(t, pack, Mm.Wasm.Mem{False{}, p, x2, b}, Ex.Wasm.addr(Sx.Wasm.Value.f32{av}), c, stack, s))
    case 1n Sx.Wasm.Value.f64{+av}:
      still(Ex.Wasm.load.at(Some{Mm.Wasm.Mem{False{}, p, x2, b}}, t, pack, Ex.Wasm.addr(Sx.Wasm.Value.f64{av}), c, stack, s), live, ix, s, z, load.at(t, pack, Mm.Wasm.Mem{False{}, p, x2, b}, Ex.Wasm.addr(Sx.Wasm.Value.f64{av}), c, stack, s))
    case 1n Sx.Wasm.Value.v128{+av}:
      still(Ex.Wasm.load.at(Some{Mm.Wasm.Mem{False{}, p, x2, b}}, t, pack, Ex.Wasm.addr(Sx.Wasm.Value.v128{av}), c, stack, s), live, ix, s, z, load.at(t, pack, Mm.Wasm.Mem{False{}, p, x2, b}, Ex.Wasm.addr(Sx.Wasm.Value.v128{av}), c, stack, s))
    case 1n Sx.Wasm.Value.null{+av}:
      still(Ex.Wasm.load.at(Some{Mm.Wasm.Mem{False{}, p, x2, b}}, t, pack, Ex.Wasm.addr(Sx.Wasm.Value.null{av}), c, stack, s), live, ix, s, z, load.at(t, pack, Mm.Wasm.Mem{False{}, p, x2, b}, Ex.Wasm.addr(Sx.Wasm.Value.null{av}), c, stack, s))
    case 1n Sx.Wasm.Value.func{+av}:
      still(Ex.Wasm.load.at(Some{Mm.Wasm.Mem{False{}, p, x2, b}}, t, pack, Ex.Wasm.addr(Sx.Wasm.Value.func{av}), c, stack, s), live, ix, s, z, load.at(t, pack, Mm.Wasm.Mem{False{}, p, x2, b}, Ex.Wasm.addr(Sx.Wasm.Value.func{av}), c, stack, s))
    case 1n Sx.Wasm.Value.exn{+av}:
      still(Ex.Wasm.load.at(Some{Mm.Wasm.Mem{False{}, p, x2, b}}, t, pack, Ex.Wasm.addr(Sx.Wasm.Value.exn{av}), c, stack, s), live, ix, s, z, load.at(t, pack, Mm.Wasm.Mem{False{}, p, x2, b}, Ex.Wasm.addr(Sx.Wasm.Value.exn{av}), c, stack, s))
    case 1n Sx.Wasm.Value.extern{+av}:
      still(Ex.Wasm.load.at(Some{Mm.Wasm.Mem{False{}, p, x2, b}}, t, pack, Ex.Wasm.addr(Sx.Wasm.Value.extern{av}), c, stack, s), live, ix, s, z, load.at(t, pack, Mm.Wasm.Mem{False{}, p, x2, b}, Ex.Wasm.addr(Sx.Wasm.Value.extern{av}), c, stack, s))
    case 2n +av:
      still(Ex.Wasm.load.at(Some{Mm.Wasm.Mem{False{}, p, x2, b}}, t, pack, Ex.Wasm.addr(av), c, stack, s), live, ix, s, z, load.at(t, pack, Mm.Wasm.Mem{False{}, p, x2, b}, Ex.Wasm.addr(av), c, stack, s))
    case 3n +av:
      still(Ex.Wasm.load.at(Some{Mm.Wasm.Mem{False{}, p, x2, b}}, t, pack, Ex.Wasm.addr(av), c, stack, s), live, ix, s, z, load.at(t, pack, Mm.Wasm.Mem{False{}, p, x2, b}, Ex.Wasm.addr(av), c, stack, s))
    case 4n Sx.Wasm.Value.i32{+av}:
      load32.loaded(Ex.Wasm.inside(Ex.Wasm.u32(p), av, Ex.Wasm.u32(c), 4), True{}, U32.add(av, Ex.Wasm.u32(c)), live, ix, s, x, p, x2, b, stack, z, h)
    case 4n Sx.Wasm.Value.i64{+av}:
      still(Ex.Wasm.load.at(Some{Mm.Wasm.Mem{False{}, p, x2, b}}, t, pack, Ex.Wasm.addr(Sx.Wasm.Value.i64{av}), c, stack, s), live, ix, s, z, load.at(t, pack, Mm.Wasm.Mem{False{}, p, x2, b}, Ex.Wasm.addr(Sx.Wasm.Value.i64{av}), c, stack, s))
    case 4n Sx.Wasm.Value.f32{+av}:
      still(Ex.Wasm.load.at(Some{Mm.Wasm.Mem{False{}, p, x2, b}}, t, pack, Ex.Wasm.addr(Sx.Wasm.Value.f32{av}), c, stack, s), live, ix, s, z, load.at(t, pack, Mm.Wasm.Mem{False{}, p, x2, b}, Ex.Wasm.addr(Sx.Wasm.Value.f32{av}), c, stack, s))
    case 4n Sx.Wasm.Value.f64{+av}:
      still(Ex.Wasm.load.at(Some{Mm.Wasm.Mem{False{}, p, x2, b}}, t, pack, Ex.Wasm.addr(Sx.Wasm.Value.f64{av}), c, stack, s), live, ix, s, z, load.at(t, pack, Mm.Wasm.Mem{False{}, p, x2, b}, Ex.Wasm.addr(Sx.Wasm.Value.f64{av}), c, stack, s))
    case 4n Sx.Wasm.Value.v128{+av}:
      still(Ex.Wasm.load.at(Some{Mm.Wasm.Mem{False{}, p, x2, b}}, t, pack, Ex.Wasm.addr(Sx.Wasm.Value.v128{av}), c, stack, s), live, ix, s, z, load.at(t, pack, Mm.Wasm.Mem{False{}, p, x2, b}, Ex.Wasm.addr(Sx.Wasm.Value.v128{av}), c, stack, s))
    case 4n Sx.Wasm.Value.null{+av}:
      still(Ex.Wasm.load.at(Some{Mm.Wasm.Mem{False{}, p, x2, b}}, t, pack, Ex.Wasm.addr(Sx.Wasm.Value.null{av}), c, stack, s), live, ix, s, z, load.at(t, pack, Mm.Wasm.Mem{False{}, p, x2, b}, Ex.Wasm.addr(Sx.Wasm.Value.null{av}), c, stack, s))
    case 4n Sx.Wasm.Value.func{+av}:
      still(Ex.Wasm.load.at(Some{Mm.Wasm.Mem{False{}, p, x2, b}}, t, pack, Ex.Wasm.addr(Sx.Wasm.Value.func{av}), c, stack, s), live, ix, s, z, load.at(t, pack, Mm.Wasm.Mem{False{}, p, x2, b}, Ex.Wasm.addr(Sx.Wasm.Value.func{av}), c, stack, s))
    case 4n Sx.Wasm.Value.exn{+av}:
      still(Ex.Wasm.load.at(Some{Mm.Wasm.Mem{False{}, p, x2, b}}, t, pack, Ex.Wasm.addr(Sx.Wasm.Value.exn{av}), c, stack, s), live, ix, s, z, load.at(t, pack, Mm.Wasm.Mem{False{}, p, x2, b}, Ex.Wasm.addr(Sx.Wasm.Value.exn{av}), c, stack, s))
    case 4n Sx.Wasm.Value.extern{+av}:
      still(Ex.Wasm.load.at(Some{Mm.Wasm.Mem{False{}, p, x2, b}}, t, pack, Ex.Wasm.addr(Sx.Wasm.Value.extern{av}), c, stack, s), live, ix, s, z, load.at(t, pack, Mm.Wasm.Mem{False{}, p, x2, b}, Ex.Wasm.addr(Sx.Wasm.Value.extern{av}), c, stack, s))
    case 5n+_ +av:
      still(Ex.Wasm.load.at(Some{Mm.Wasm.Mem{False{}, p, x2, b}}, t, pack, Ex.Wasm.addr(av), c, stack, s), live, ix, s, z, load.at(t, pack, Mm.Wasm.Mem{False{}, p, x2, b}, Ex.Wasm.addr(av), c, stack, s))

def load.mem(m: So.MM(), +live: H.Live, +ix: U32, +s: Ex.Wasm.Store, +x: U32, +t: Sx.Wasm.Numtype, +pack: Maybe<&2, Sx.Wasm.Pack>, +a: Sx.Wasm.Value, +c: Word(64n), +stack: Wr.Vs(), +z: Kp.Sized(Ex.Wasm.Store.mem(s, ix)), +h: {Ex.Wasm.Store.mem(s, x) == m : So.MM()}) ->
  So.To.plain(live, ix, s, Ex.Wasm.load.mem(m, x, t, pack, a, c, stack, s)):
  match m:
    case None{}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Some{Mm.Wasm.Mem{True{}, +p, +x2, +b}}:
      still(Ex.Wasm.load.at(Some{Mm.Wasm.Mem{True{}, p, x2, b}}, t, pack, Ex.Wasm.addr(a), c, stack, s), live, ix, s, z, load.at(t, pack, Mm.Wasm.Mem{True{}, p, x2, b}, Ex.Wasm.addr(a), c, stack, s))
    case Some{Mm.Wasm.Mem{False{}, +p, +x2, +b}}:
      load.by(Ex.Wasm.load.kind(t, pack), a, live, ix, s, x, p, x2, b, t, pack, c, stack, z, h)

def exec.load(+live: H.Live, +ix: U32, +s: Ex.Wasm.Store, +t: Sx.Wasm.Numtype, +pack: Maybe<&2, Sx.Wasm.Pack>, ma: Sx.Wasm.Memarg, stack: Wr.Vs(), +z: Kp.Sized(Ex.Wasm.Store.mem(s, ix))) -> So.To.plain(live, ix, s, Ex.Wasm.exec.load(t, pack, ma, stack, s)):
  match ma stack:
    case Sx.Wasm.Memarg{+x, _, +c} Con{+a, +rest}:
      load.mem(Ex.Wasm.Store.mem(s, x), live, ix, s, x, t, pack, a, c, rest, z, {==})
    case Sx.Wasm.Memarg{_, _, _} Nil{}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)

# Stores
# ------

# the bytes that the guard asked for are safe. w2 is the address width of the memory, and t the offset that it adds
def safe.at(+live: H.Live, +ix: U32, +w: Bool, +lo: Nat, +hi: Nat, +s: Ex.Wasm.Store, +x: U32, +w2: Bool, +a: Sx.Wasm.Value, +k: Nat, +c: Word(64n), +n: Nat, +t: Nat, +ew: {w == w2 : Bool}, +g: {Wh.Wasm.allows(Wh.Wasm.Window{ix, w, lo, hi, live}, x, Nat.add(Word.to_nat(64n, Ex.Wasm.addr(a)), Wh.Wasm.offset(Wh.Wasm.Window{ix, w, lo, hi, live}, a, k, c)), n) == True{} : Bool},
  +eo: {Wh.Wasm.offset(Wh.Wasm.Window{ix, w2, lo, hi, live}, a, k, c) == t : Nat}, +i: {U32.is_eq(ix, x) == True{} : Bool}) -> {H.Live.safe(live, Nat.add(N.to(64n, Ex.Wasm.addr(a)), t), n) == True{} : Bool}:
  %eo : {H.Live.safe(live, Nat.add(N.to(64n, Ex.Wasm.addr(a)), _), n) == True{} : Bool}
  %ew : {H.Live.safe(live, Nat.add(N.to(64n, Ex.Wasm.addr(a)), Wh.Wasm.offset(Wh.Wasm.Window{ix, _, lo, hi, live}, a, k, c)), n) == True{} : Bool}
  Wr.allowed(ix, w, lo, hi, live, x, Nat.add(N.to(64n, Ex.Wasm.addr(a)), Wh.Wasm.offset(Wh.Wasm.Window{ix, w, lo, hi, live}, a, k, c)), n, g, i)

def offset.zero(+live: H.Live, +ix: U32, w: Bool, +lo: Nat, +hi: Nat, a: Sx.Wasm.Value, +c: Word(64n)) -> {Wh.Wasm.offset(Wh.Wasm.Window{ix, w, lo, hi, live}, a, 0n, c) == N.to(64n, c) : Nat}:
  match w a:
    case False{} Sx.Wasm.Value.i32{_}:
      {==}
    case False{} Sx.Wasm.Value.i64{_}:
      {==}
    case False{} Sx.Wasm.Value.f32{_}:
      {==}
    case False{} Sx.Wasm.Value.f64{_}:
      {==}
    case False{} Sx.Wasm.Value.v128{_}:
      {==}
    case False{} Sx.Wasm.Value.null{_}:
      {==}
    case False{} Sx.Wasm.Value.func{_}:
      {==}
    case False{} Sx.Wasm.Value.exn{_}:
      {==}
    case False{} Sx.Wasm.Value.extern{_}:
      {==}
    case True{} _:
      {==}

# a store that the memory model runs
def store.full(+live: H.Live, +ix: U32, +w: Bool, +lo: Nat, +hi: Nat, +s: Ex.Wasm.Store, +x: U32, +w2: Bool, +p: Word(64n), +x2: Maybe<&2, Word(64n)>, +b: Mm.Wasm.Bytes(), +bits: Maybe<&2, Nat>, +v: Sx.Wasm.Value, +a: Sx.Wasm.Value, +c: Word(64n), +stack: Wr.Vs(), +z: Kp.Sized(Ex.Wasm.Store.mem(s, ix)),
  +h: {Ex.Wasm.Store.mem(s, x) == Some{Mm.Wasm.Mem{w2, p, x2, b}} : So.MM()}, +wd: Wr.Wide(w, Ex.Wasm.Store.mem(s, ix)), +g: {Wh.Wasm.allows(Wh.Wasm.Window{ix, w, lo, hi, live}, x, Nat.add(Word.to_nat(64n, Ex.Wasm.addr(a)), Wh.Wasm.offset(Wh.Wasm.Window{ix, w, lo, hi, live}, a, Ex.Wasm.store.kind(bits, v), c)), Wh.Wasm.width(bits, v)) == True{} : Bool},
  +eo: {Wh.Wasm.offset(Wh.Wasm.Window{ix, w2, lo, hi, live}, a, Ex.Wasm.store.kind(bits, v), c) == N.to(64n, c) : Nat}) -> So.To.plain(live, ix, s, Ex.Wasm.store.at(bits, v, Some{Mm.Wasm.Mem{w2, p, x2, b}}, x, Ex.Wasm.addr(a), c, stack, s)):
  Wr.store.at(bits, v, live, ix, s, x, Mm.Wasm.Mem{w2, p, x2, b}, Ex.Wasm.addr(a), c, stack, z, h,
    +i => safe.at(live, ix, w, lo, hi, s, x, w2, a, Ex.Wasm.store.kind(bits, v), c, Wh.Wasm.width(bits, v), N.to(64n, c), Wr.wide.at(w, ix, s, x, Mm.Wasm.Mem{w2, p, x2, b}, wd, h, i), g, eo, i))

# a store that the 32-bit executor runs, of 4 bytes or of 1
def store.short(+live: H.Live, +ix: U32, +w: Bool, +lo: Nat, +hi: Nat, +s: Ex.Wasm.Store, +x: U32, +wide: Bool, +p: Word(64n), +x2: Maybe<&2, Word(64n)>, +b: Mm.Wasm.Bytes(), +av: U32, +c: Word(64n), +vv: U32, +stack: Wr.Vs(), +z: Kp.Sized(Ex.Wasm.Store.mem(s, ix)),
  +h: {Ex.Wasm.Store.mem(s, x) == Some{Mm.Wasm.Mem{False{}, p, x2, b}} : So.MM()}, +wd: Wr.Wide(w, Ex.Wasm.Store.mem(s, ix)), +g: {Wh.Wasm.allows(Wh.Wasm.Window{ix, w, lo, hi, live}, x, Nat.add(Word.to_nat(64n, Ex.Wasm.addr(Sx.Wasm.Value.i32{av})), Wh.Wasm.offset(Wh.Wasm.Window{ix, w, lo, hi, live}, Sx.Wasm.Value.i32{av}, 1n, c)), Wr.Count(wide)) == True{} : Bool}) ->
  So.To.plain(live, ix, s, Ex.Wasm.store32.stored(Ex.Wasm.inside(Ex.Wasm.u32(p), av, Ex.Wasm.u32(c), Wr.Bytes4(wide)), wide, U32.add(av, Ex.Wasm.u32(c)), vv, x, p, x2, b, stack, s)):
  Wr.store32.if(Ex.Wasm.inside(Ex.Wasm.u32(p), av, Ex.Wasm.u32(c), Wr.Bytes4(wide)), wide, live, ix, s, x, p, x2, b, av, Ex.Wasm.u32(c), vv, stack, z, h, {==},
    +i => (%Wr.addr.u32(av) : {H.Live.safe(live, Nat.add(_, U32.to_nat(Ex.Wasm.u32(c))), Wr.Count(wide)) == True{} : Bool};
      safe.at(live, ix, w, lo, hi, s, x, False{}, Sx.Wasm.Value.i32{av}, 1n, c, Wr.Count(wide), U32.to_nat(Ex.Wasm.u32(c)), Wr.wide.at(w, ix, s, x, Mm.Wasm.Mem{False{}, p, x2, b}, wd, h, i), g, {==}, i)))

# the guard looks only at whether the kind is 0
def offset.kind(+live: H.Live, +ix: U32, w: Bool, +lo: Nat, +hi: Nat, +av: U32, +k: Nat, +c: Word(64n)) -> {Wh.Wasm.offset(Wh.Wasm.Window{ix, w, lo, hi, live}, Sx.Wasm.Value.i32{av}, 1n+k, c) == Wh.Wasm.offset(Wh.Wasm.Window{ix, w, lo, hi, live}, Sx.Wasm.Value.i32{av}, 1n, c) : Nat}:
  match w:
    case True{}:
      {==}
    case False{}:
      {==}

def store.narrow(bits: Maybe<&2, Nat>, v: Sx.Wasm.Value, a: Sx.Wasm.Value, +live: H.Live, +ix: U32, +w: Bool, +lo: Nat, +hi: Nat, +s: Ex.Wasm.Store, +x: U32, +p: Word(64n), +x2: Maybe<&2, Word(64n)>, +b: Mm.Wasm.Bytes(), +c: Word(64n), +stack: Wr.Vs(), +z: Kp.Sized(Ex.Wasm.Store.mem(s, ix)),
  +h: {Ex.Wasm.Store.mem(s, x) == Some{Mm.Wasm.Mem{False{}, p, x2, b}} : So.MM()}, +wd: Wr.Wide(w, Ex.Wasm.Store.mem(s, ix)), +g: {Wh.Wasm.allows(Wh.Wasm.Window{ix, w, lo, hi, live}, x, Nat.add(Word.to_nat(64n, Ex.Wasm.addr(a)), Wh.Wasm.offset(Wh.Wasm.Window{ix, w, lo, hi, live}, a, Ex.Wasm.store.kind(bits, v), c)), Wh.Wasm.width(bits, v)) == True{} : Bool}) ->
  So.To.plain(live, ix, s, Ex.Wasm.store.by(Ex.Wasm.store.kind(bits, v), v, a, Mm.Wasm.Mem{False{}, p, x2, b}, x, bits, c, stack, s)):
  match bits v a:
    case None{} Sx.Wasm.Value.i32{+vv} Sx.Wasm.Value.i32{+av}:
      store.short(live, ix, w, lo, hi, s, x, True{}, p, x2, b, av, c, vv, stack, z, h, wd, (%offset.kind(live, ix, w, lo, hi, av, 3n, c) : {Wh.Wasm.allows(Wh.Wasm.Window{ix, w, lo, hi, live}, x, Nat.add(Word.to_nat(64n, Ex.Wasm.addr(Sx.Wasm.Value.i32{av})), _), 4n) == True{} : Bool}; g))
    case None{} Sx.Wasm.Value.i32{+vv} Sx.Wasm.Value.i64{+av}:
      store.full(live, ix, w, lo, hi, s, x, False{}, p, x2, b, None{}, Sx.Wasm.Value.i32{vv}, Sx.Wasm.Value.i64{av}, c, stack, z, h, wd, g, {==})
    case None{} Sx.Wasm.Value.i32{+vv} Sx.Wasm.Value.f32{+av}:
      store.full(live, ix, w, lo, hi, s, x, False{}, p, x2, b, None{}, Sx.Wasm.Value.i32{vv}, Sx.Wasm.Value.f32{av}, c, stack, z, h, wd, g, {==})
    case None{} Sx.Wasm.Value.i32{+vv} Sx.Wasm.Value.f64{+av}:
      store.full(live, ix, w, lo, hi, s, x, False{}, p, x2, b, None{}, Sx.Wasm.Value.i32{vv}, Sx.Wasm.Value.f64{av}, c, stack, z, h, wd, g, {==})
    case None{} Sx.Wasm.Value.i32{+vv} Sx.Wasm.Value.v128{+av}:
      store.full(live, ix, w, lo, hi, s, x, False{}, p, x2, b, None{}, Sx.Wasm.Value.i32{vv}, Sx.Wasm.Value.v128{av}, c, stack, z, h, wd, g, {==})
    case None{} Sx.Wasm.Value.i32{+vv} Sx.Wasm.Value.null{+av}:
      store.full(live, ix, w, lo, hi, s, x, False{}, p, x2, b, None{}, Sx.Wasm.Value.i32{vv}, Sx.Wasm.Value.null{av}, c, stack, z, h, wd, g, {==})
    case None{} Sx.Wasm.Value.i32{+vv} Sx.Wasm.Value.func{+av}:
      store.full(live, ix, w, lo, hi, s, x, False{}, p, x2, b, None{}, Sx.Wasm.Value.i32{vv}, Sx.Wasm.Value.func{av}, c, stack, z, h, wd, g, {==})
    case None{} Sx.Wasm.Value.i32{+vv} Sx.Wasm.Value.exn{+av}:
      store.full(live, ix, w, lo, hi, s, x, False{}, p, x2, b, None{}, Sx.Wasm.Value.i32{vv}, Sx.Wasm.Value.exn{av}, c, stack, z, h, wd, g, {==})
    case None{} Sx.Wasm.Value.i32{+vv} Sx.Wasm.Value.extern{+av}:
      store.full(live, ix, w, lo, hi, s, x, False{}, p, x2, b, None{}, Sx.Wasm.Value.i32{vv}, Sx.Wasm.Value.extern{av}, c, stack, z, h, wd, g, {==})
    case None{} Sx.Wasm.Value.i64{+vv} +a2:
      store.full(live, ix, w, lo, hi, s, x, False{}, p, x2, b, None{}, Sx.Wasm.Value.i64{vv}, a2, c, stack, z, h, wd, g, offset.zero(live, ix, False{}, lo, hi, a2, c))
    case None{} Sx.Wasm.Value.f32{+vv} +a2:
      store.full(live, ix, w, lo, hi, s, x, False{}, p, x2, b, None{}, Sx.Wasm.Value.f32{vv}, a2, c, stack, z, h, wd, g, offset.zero(live, ix, False{}, lo, hi, a2, c))
    case None{} Sx.Wasm.Value.f64{+vv} +a2:
      store.full(live, ix, w, lo, hi, s, x, False{}, p, x2, b, None{}, Sx.Wasm.Value.f64{vv}, a2, c, stack, z, h, wd, g, offset.zero(live, ix, False{}, lo, hi, a2, c))
    case None{} Sx.Wasm.Value.v128{+vv} +a2:
      store.full(live, ix, w, lo, hi, s, x, False{}, p, x2, b, None{}, Sx.Wasm.Value.v128{vv}, a2, c, stack, z, h, wd, g, offset.zero(live, ix, False{}, lo, hi, a2, c))
    case None{} Sx.Wasm.Value.null{+vv} +a2:
      store.full(live, ix, w, lo, hi, s, x, False{}, p, x2, b, None{}, Sx.Wasm.Value.null{vv}, a2, c, stack, z, h, wd, g, offset.zero(live, ix, False{}, lo, hi, a2, c))
    case None{} Sx.Wasm.Value.func{+vv} +a2:
      store.full(live, ix, w, lo, hi, s, x, False{}, p, x2, b, None{}, Sx.Wasm.Value.func{vv}, a2, c, stack, z, h, wd, g, offset.zero(live, ix, False{}, lo, hi, a2, c))
    case None{} Sx.Wasm.Value.exn{+vv} +a2:
      store.full(live, ix, w, lo, hi, s, x, False{}, p, x2, b, None{}, Sx.Wasm.Value.exn{vv}, a2, c, stack, z, h, wd, g, offset.zero(live, ix, False{}, lo, hi, a2, c))
    case None{} Sx.Wasm.Value.extern{+vv} +a2:
      store.full(live, ix, w, lo, hi, s, x, False{}, p, x2, b, None{}, Sx.Wasm.Value.extern{vv}, a2, c, stack, z, h, wd, g, offset.zero(live, ix, False{}, lo, hi, a2, c))
    case Some{8n} Sx.Wasm.Value.i32{+vv} Sx.Wasm.Value.i32{+av}:
      store.short(live, ix, w, lo, hi, s, x, False{}, p, x2, b, av, c, vv, stack, z, h, wd, g)
    case Some{8n} Sx.Wasm.Value.i32{+vv} Sx.Wasm.Value.i64{+av}:
      store.full(live, ix, w, lo, hi, s, x, False{}, p, x2, b, Some{8n}, Sx.Wasm.Value.i32{vv}, Sx.Wasm.Value.i64{av}, c, stack, z, h, wd, g, {==})
    case Some{8n} Sx.Wasm.Value.i32{+vv} Sx.Wasm.Value.f32{+av}:
      store.full(live, ix, w, lo, hi, s, x, False{}, p, x2, b, Some{8n}, Sx.Wasm.Value.i32{vv}, Sx.Wasm.Value.f32{av}, c, stack, z, h, wd, g, {==})
    case Some{8n} Sx.Wasm.Value.i32{+vv} Sx.Wasm.Value.f64{+av}:
      store.full(live, ix, w, lo, hi, s, x, False{}, p, x2, b, Some{8n}, Sx.Wasm.Value.i32{vv}, Sx.Wasm.Value.f64{av}, c, stack, z, h, wd, g, {==})
    case Some{8n} Sx.Wasm.Value.i32{+vv} Sx.Wasm.Value.v128{+av}:
      store.full(live, ix, w, lo, hi, s, x, False{}, p, x2, b, Some{8n}, Sx.Wasm.Value.i32{vv}, Sx.Wasm.Value.v128{av}, c, stack, z, h, wd, g, {==})
    case Some{8n} Sx.Wasm.Value.i32{+vv} Sx.Wasm.Value.null{+av}:
      store.full(live, ix, w, lo, hi, s, x, False{}, p, x2, b, Some{8n}, Sx.Wasm.Value.i32{vv}, Sx.Wasm.Value.null{av}, c, stack, z, h, wd, g, {==})
    case Some{8n} Sx.Wasm.Value.i32{+vv} Sx.Wasm.Value.func{+av}:
      store.full(live, ix, w, lo, hi, s, x, False{}, p, x2, b, Some{8n}, Sx.Wasm.Value.i32{vv}, Sx.Wasm.Value.func{av}, c, stack, z, h, wd, g, {==})
    case Some{8n} Sx.Wasm.Value.i32{+vv} Sx.Wasm.Value.exn{+av}:
      store.full(live, ix, w, lo, hi, s, x, False{}, p, x2, b, Some{8n}, Sx.Wasm.Value.i32{vv}, Sx.Wasm.Value.exn{av}, c, stack, z, h, wd, g, {==})
    case Some{8n} Sx.Wasm.Value.i32{+vv} Sx.Wasm.Value.extern{+av}:
      store.full(live, ix, w, lo, hi, s, x, False{}, p, x2, b, Some{8n}, Sx.Wasm.Value.i32{vv}, Sx.Wasm.Value.extern{av}, c, stack, z, h, wd, g, {==})
    case Some{8n} Sx.Wasm.Value.i64{+vv} +a2:
      store.full(live, ix, w, lo, hi, s, x, False{}, p, x2, b, Some{8n}, Sx.Wasm.Value.i64{vv}, a2, c, stack, z, h, wd, g, offset.zero(live, ix, False{}, lo, hi, a2, c))
    case Some{8n} Sx.Wasm.Value.f32{+vv} +a2:
      store.full(live, ix, w, lo, hi, s, x, False{}, p, x2, b, Some{8n}, Sx.Wasm.Value.f32{vv}, a2, c, stack, z, h, wd, g, offset.zero(live, ix, False{}, lo, hi, a2, c))
    case Some{8n} Sx.Wasm.Value.f64{+vv} +a2:
      store.full(live, ix, w, lo, hi, s, x, False{}, p, x2, b, Some{8n}, Sx.Wasm.Value.f64{vv}, a2, c, stack, z, h, wd, g, offset.zero(live, ix, False{}, lo, hi, a2, c))
    case Some{8n} Sx.Wasm.Value.v128{+vv} +a2:
      store.full(live, ix, w, lo, hi, s, x, False{}, p, x2, b, Some{8n}, Sx.Wasm.Value.v128{vv}, a2, c, stack, z, h, wd, g, offset.zero(live, ix, False{}, lo, hi, a2, c))
    case Some{8n} Sx.Wasm.Value.null{+vv} +a2:
      store.full(live, ix, w, lo, hi, s, x, False{}, p, x2, b, Some{8n}, Sx.Wasm.Value.null{vv}, a2, c, stack, z, h, wd, g, offset.zero(live, ix, False{}, lo, hi, a2, c))
    case Some{8n} Sx.Wasm.Value.func{+vv} +a2:
      store.full(live, ix, w, lo, hi, s, x, False{}, p, x2, b, Some{8n}, Sx.Wasm.Value.func{vv}, a2, c, stack, z, h, wd, g, offset.zero(live, ix, False{}, lo, hi, a2, c))
    case Some{8n} Sx.Wasm.Value.exn{+vv} +a2:
      store.full(live, ix, w, lo, hi, s, x, False{}, p, x2, b, Some{8n}, Sx.Wasm.Value.exn{vv}, a2, c, stack, z, h, wd, g, offset.zero(live, ix, False{}, lo, hi, a2, c))
    case Some{8n} Sx.Wasm.Value.extern{+vv} +a2:
      store.full(live, ix, w, lo, hi, s, x, False{}, p, x2, b, Some{8n}, Sx.Wasm.Value.extern{vv}, a2, c, stack, z, h, wd, g, offset.zero(live, ix, False{}, lo, hi, a2, c))
    case Some{0n} +v2 +a2:
      store.full(live, ix, w, lo, hi, s, x, False{}, p, x2, b, Some{0n}, v2, a2, c, stack, z, h, wd, g, offset.zero(live, ix, False{}, lo, hi, a2, c))
    case Some{1n} +v2 +a2:
      store.full(live, ix, w, lo, hi, s, x, False{}, p, x2, b, Some{1n}, v2, a2, c, stack, z, h, wd, g, offset.zero(live, ix, False{}, lo, hi, a2, c))
    case Some{2n} +v2 +a2:
      store.full(live, ix, w, lo, hi, s, x, False{}, p, x2, b, Some{2n}, v2, a2, c, stack, z, h, wd, g, offset.zero(live, ix, False{}, lo, hi, a2, c))
    case Some{3n} +v2 +a2:
      store.full(live, ix, w, lo, hi, s, x, False{}, p, x2, b, Some{3n}, v2, a2, c, stack, z, h, wd, g, offset.zero(live, ix, False{}, lo, hi, a2, c))
    case Some{4n} +v2 +a2:
      store.full(live, ix, w, lo, hi, s, x, False{}, p, x2, b, Some{4n}, v2, a2, c, stack, z, h, wd, g, offset.zero(live, ix, False{}, lo, hi, a2, c))
    case Some{5n} +v2 +a2:
      store.full(live, ix, w, lo, hi, s, x, False{}, p, x2, b, Some{5n}, v2, a2, c, stack, z, h, wd, g, offset.zero(live, ix, False{}, lo, hi, a2, c))
    case Some{6n} +v2 +a2:
      store.full(live, ix, w, lo, hi, s, x, False{}, p, x2, b, Some{6n}, v2, a2, c, stack, z, h, wd, g, offset.zero(live, ix, False{}, lo, hi, a2, c))
    case Some{7n} +v2 +a2:
      store.full(live, ix, w, lo, hi, s, x, False{}, p, x2, b, Some{7n}, v2, a2, c, stack, z, h, wd, g, offset.zero(live, ix, False{}, lo, hi, a2, c))
    case Some{9n++k} +v2 +a2:
      store.full(live, ix, w, lo, hi, s, x, False{}, p, x2, b, Some{9n+k}, v2, a2, c, stack, z, h, wd, g, offset.zero(live, ix, False{}, lo, hi, a2, c))

def store.mem(m: So.MM(), +live: H.Live, +ix: U32, +w: Bool, +lo: Nat, +hi: Nat, +s: Ex.Wasm.Store, +x: U32, +bits: Maybe<&2, Nat>, +v: Sx.Wasm.Value, +a: Sx.Wasm.Value, +c: Word(64n), +stack: Wr.Vs(), +z: Kp.Sized(Ex.Wasm.Store.mem(s, ix)), +h: {Ex.Wasm.Store.mem(s, x) == m : So.MM()}, +wd: Wr.Wide(w, Ex.Wasm.Store.mem(s, ix)),
  +g: {Wh.Wasm.allows(Wh.Wasm.Window{ix, w, lo, hi, live}, x, Nat.add(Word.to_nat(64n, Ex.Wasm.addr(a)), Wh.Wasm.offset(Wh.Wasm.Window{ix, w, lo, hi, live}, a, Ex.Wasm.store.kind(bits, v), c)), Wh.Wasm.width(bits, v)) == True{} : Bool}) -> So.To.plain(live, ix, s, Ex.Wasm.store.mem(m, x, bits, v, a, c, stack, s)):
  match m:
    case None{}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Some{Mm.Wasm.Mem{True{}, +p, +x2, +b}}:
      store.full(live, ix, w, lo, hi, s, x, True{}, p, x2, b, bits, v, a, c, stack, z, h, wd, g, {==})
    case Some{Mm.Wasm.Mem{False{}, +p, +x2, +b}}:
      store.narrow(bits, v, a, live, ix, w, lo, hi, s, x, p, x2, b, c, stack, z, h, wd, g)

def exec.store(+live: H.Live, +ix: U32, +w: Bool, +lo: Nat, +hi: Nat, +s: Ex.Wasm.Store, +bits: Maybe<&2, Nat>, ma: Sx.Wasm.Memarg, stack: Wr.Vs(), +z: Kp.Sized(Ex.Wasm.Store.mem(s, ix)), +wd: Wr.Wide(w, Ex.Wasm.Store.mem(s, ix)), +g: {Wh.Wasm.store(Wh.Wasm.Window{ix, w, lo, hi, live}, ma, bits, stack) == True{} : Bool}) -> So.To.plain(live, ix, s, Ex.Wasm.exec.store(bits, ma, stack, s)):
  match ma stack:
    case Sx.Wasm.Memarg{+x, _, +c} Con{+v, Con{+a, +rest}}:
      store.mem(Ex.Wasm.Store.mem(s, x), live, ix, w, lo, hi, s, x, bits, v, a, c, rest, z, {==}, wd, g)
    case Sx.Wasm.Memarg{_, _, _} Nil{}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Sx.Wasm.Memarg{_, _, _} Con{_, Nil{}}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)

def vstore.of(m: So.MM(), +live: H.Live, +ix: U32, +w: Bool, +lo: Nat, +hi: Nat, +s: Ex.Wasm.Store, +x: U32, +a: Sx.Wasm.Value, +c: Word(64n), +v: Word(128n), +stack: Wr.Vs(), +z: Kp.Sized(Ex.Wasm.Store.mem(s, ix)), +h: {Ex.Wasm.Store.mem(s, x) == m : So.MM()}, +wd: Wr.Wide(w, Ex.Wasm.Store.mem(s, ix)),
  +g: {Wh.Wasm.allows(Wh.Wasm.Window{ix, w, lo, hi, live}, x, Nat.add(Word.to_nat(64n, Ex.Wasm.addr(a)), Wh.Wasm.offset(Wh.Wasm.Window{ix, w, lo, hi, live}, a, 0n, c)), 16n) == True{} : Bool}) -> So.To.plain(live, ix, s, Ex.Wasm.stored(Maybe.bind(&2, Mm.Wasm.Mem, Mm.Wasm.Mem, m, y => Mm.Wasm.Mem.store(16n, y, Ex.Wasm.addr(a), c, v)), x, stack, s)):
  match m:
    case None{}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Some{Mm.Wasm.Mem{+w2, +p, +x2, +b}}:
      So.stored(Mm.Wasm.Mem.store(16n, Mm.Wasm.Mem{w2, p, x2, b}, Ex.Wasm.addr(a), c, v), live, ix, s, x, Mm.Wasm.Mem{w2, p, x2, b}, stack, z, h,
        +i => So.store(16n, live, Mm.Wasm.Mem{w2, p, x2, b}, Ex.Wasm.addr(a), c, v, {==}, So.sized.at(ix, s, x, Mm.Wasm.Mem{w2, p, x2, b}, z, h, i), safe.at(live, ix, w, lo, hi, s, x, w2, a, 0n, c, 16n, N.to(64n, c), Wr.wide.at(w, ix, s, x, Mm.Wasm.Mem{w2, p, x2, b}, wd, h, i), g, offset.zero(live, ix, w2, lo, hi, a, c), i)))

def exec.vstore(+live: H.Live, +ix: U32, +w: Bool, +lo: Nat, +hi: Nat, +s: Ex.Wasm.Store, ma: Sx.Wasm.Memarg, stack: Wr.Vs(), +z: Kp.Sized(Ex.Wasm.Store.mem(s, ix)), +wd: Wr.Wide(w, Ex.Wasm.Store.mem(s, ix)), +g: {Wh.Wasm.store(Wh.Wasm.Window{ix, w, lo, hi, live}, ma, None{}, stack) == True{} : Bool}) -> So.To.plain(live, ix, s, Ex.Wasm.exec.vstore(ma, stack, s)):
  match ma stack:
    case Sx.Wasm.Memarg{+x, _, +c} Con{Sx.Wasm.Value.v128{+v}, Con{+a, +rest}}:
      vstore.of(Ex.Wasm.Store.mem(s, x), live, ix, w, lo, hi, s, x, a, c, v, rest, z, {==}, wd, g)
    case Sx.Wasm.Memarg{_, _, _} Con{Sx.Wasm.Value.v128{_}, Nil{}}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Sx.Wasm.Memarg{_, _, _} Con{Sx.Wasm.Value.i32{_}, _}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Sx.Wasm.Memarg{_, _, _} Con{Sx.Wasm.Value.i64{_}, _}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Sx.Wasm.Memarg{_, _, _} Con{Sx.Wasm.Value.f32{_}, _}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Sx.Wasm.Memarg{_, _, _} Con{Sx.Wasm.Value.f64{_}, _}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Sx.Wasm.Memarg{_, _, _} Con{Sx.Wasm.Value.null{_}, _}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Sx.Wasm.Memarg{_, _, _} Con{Sx.Wasm.Value.func{_}, _}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Sx.Wasm.Memarg{_, _, _} Con{Sx.Wasm.Value.exn{_}, _}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Sx.Wasm.Memarg{_, _, _} Con{Sx.Wasm.Value.extern{_}, _}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Sx.Wasm.Memarg{_, _, _} Nil{}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)

def lane.made(k: Nat, +live: H.Live, +m: Mm.Wasm.Mem, +a: Word(64n), +c: Word(64n), +j: Nat, +v: Word(128n), +hp: Kp.Mem.sized(m), +hs: {H.Live.safe(live, Nat.add(N.to(64n, a), N.to(64n, c)), Wh.Wasm.width(Some{k}, Sx.Wasm.Value.v128{v})) == True{} : Bool}) -> Kp.Made(live, m, Ex.Wasm.vstore_lane.of(k, m, a, c, j, v)):
  match k:
    case 0n:
      So.store(8n, live, m, a, c, Sm.V128.extract_lane(2n, 64n, v, j), {==}, hp, hs)
    case 1n:
      So.store(8n, live, m, a, c, Sm.V128.extract_lane(2n, 64n, v, j), {==}, hp, hs)
    case 2n:
      So.store(8n, live, m, a, c, Sm.V128.extract_lane(2n, 64n, v, j), {==}, hp, hs)
    case 3n:
      So.store(8n, live, m, a, c, Sm.V128.extract_lane(2n, 64n, v, j), {==}, hp, hs)
    case 4n:
      So.store(8n, live, m, a, c, Sm.V128.extract_lane(2n, 64n, v, j), {==}, hp, hs)
    case 5n:
      So.store(8n, live, m, a, c, Sm.V128.extract_lane(2n, 64n, v, j), {==}, hp, hs)
    case 6n:
      So.store(8n, live, m, a, c, Sm.V128.extract_lane(2n, 64n, v, j), {==}, hp, hs)
    case 7n:
      So.store(8n, live, m, a, c, Sm.V128.extract_lane(2n, 64n, v, j), {==}, hp, hs)
    case 8n:
      So.store(1n, live, m, a, c, Sm.V128.extract_lane(16n, 8n, v, j), {==}, hp, hs)
    case 9n:
      So.store(8n, live, m, a, c, Sm.V128.extract_lane(2n, 64n, v, j), {==}, hp, hs)
    case 10n:
      So.store(8n, live, m, a, c, Sm.V128.extract_lane(2n, 64n, v, j), {==}, hp, hs)
    case 11n:
      So.store(8n, live, m, a, c, Sm.V128.extract_lane(2n, 64n, v, j), {==}, hp, hs)
    case 12n:
      So.store(8n, live, m, a, c, Sm.V128.extract_lane(2n, 64n, v, j), {==}, hp, hs)
    case 13n:
      So.store(8n, live, m, a, c, Sm.V128.extract_lane(2n, 64n, v, j), {==}, hp, hs)
    case 14n:
      So.store(8n, live, m, a, c, Sm.V128.extract_lane(2n, 64n, v, j), {==}, hp, hs)
    case 15n:
      So.store(8n, live, m, a, c, Sm.V128.extract_lane(2n, 64n, v, j), {==}, hp, hs)
    case 16n:
      So.store(2n, live, m, a, c, Sm.V128.extract_lane(8n, 16n, v, j), {==}, hp, hs)
    case 17n:
      So.store(8n, live, m, a, c, Sm.V128.extract_lane(2n, 64n, v, j), {==}, hp, hs)
    case 18n:
      So.store(8n, live, m, a, c, Sm.V128.extract_lane(2n, 64n, v, j), {==}, hp, hs)
    case 19n:
      So.store(8n, live, m, a, c, Sm.V128.extract_lane(2n, 64n, v, j), {==}, hp, hs)
    case 20n:
      So.store(8n, live, m, a, c, Sm.V128.extract_lane(2n, 64n, v, j), {==}, hp, hs)
    case 21n:
      So.store(8n, live, m, a, c, Sm.V128.extract_lane(2n, 64n, v, j), {==}, hp, hs)
    case 22n:
      So.store(8n, live, m, a, c, Sm.V128.extract_lane(2n, 64n, v, j), {==}, hp, hs)
    case 23n:
      So.store(8n, live, m, a, c, Sm.V128.extract_lane(2n, 64n, v, j), {==}, hp, hs)
    case 24n:
      So.store(8n, live, m, a, c, Sm.V128.extract_lane(2n, 64n, v, j), {==}, hp, hs)
    case 25n:
      So.store(8n, live, m, a, c, Sm.V128.extract_lane(2n, 64n, v, j), {==}, hp, hs)
    case 26n:
      So.store(8n, live, m, a, c, Sm.V128.extract_lane(2n, 64n, v, j), {==}, hp, hs)
    case 27n:
      So.store(8n, live, m, a, c, Sm.V128.extract_lane(2n, 64n, v, j), {==}, hp, hs)
    case 28n:
      So.store(8n, live, m, a, c, Sm.V128.extract_lane(2n, 64n, v, j), {==}, hp, hs)
    case 29n:
      So.store(8n, live, m, a, c, Sm.V128.extract_lane(2n, 64n, v, j), {==}, hp, hs)
    case 30n:
      So.store(8n, live, m, a, c, Sm.V128.extract_lane(2n, 64n, v, j), {==}, hp, hs)
    case 31n:
      So.store(8n, live, m, a, c, Sm.V128.extract_lane(2n, 64n, v, j), {==}, hp, hs)
    case 32n:
      So.store(4n, live, m, a, c, Sm.V128.extract_lane(4n, 32n, v, j), {==}, hp, hs)
    case 33n+_:
      So.store(8n, live, m, a, c, Sm.V128.extract_lane(2n, 64n, v, j), {==}, hp, hs)

def lane.kind(k: Nat, +v: Word(128n)) -> {Ex.Wasm.store.kind(Some{k}, Sx.Wasm.Value.v128{v}) == 0n : Nat}:
  match k:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      {==}
    case 5n:
      {==}
    case 6n:
      {==}
    case 7n:
      {==}
    case 8n:
      {==}
    case 9n+_:
      {==}

def vstore_lane.of(m: So.MM(), +live: H.Live, +ix: U32, +w: Bool, +lo: Nat, +hi: Nat, +s: Ex.Wasm.Store, +x: U32, +k: Nat, +j: Nat, +a: Sx.Wasm.Value, +c: Word(64n), +v: Word(128n), +stack: Wr.Vs(), +z: Kp.Sized(Ex.Wasm.Store.mem(s, ix)), +h: {Ex.Wasm.Store.mem(s, x) == m : So.MM()}, +wd: Wr.Wide(w, Ex.Wasm.Store.mem(s, ix)),
  +g: {Wh.Wasm.allows(Wh.Wasm.Window{ix, w, lo, hi, live}, x, Nat.add(Word.to_nat(64n, Ex.Wasm.addr(a)), Wh.Wasm.offset(Wh.Wasm.Window{ix, w, lo, hi, live}, a, 0n, c)), Wh.Wasm.width(Some{k}, Sx.Wasm.Value.v128{v})) == True{} : Bool}) -> So.To.plain(live, ix, s, Ex.Wasm.stored(Maybe.bind(&2, Mm.Wasm.Mem, Mm.Wasm.Mem, m, y => Ex.Wasm.vstore_lane.of(k, y, Ex.Wasm.addr(a), c, j, v)), x, stack, s)):
  match m:
    case None{}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Some{Mm.Wasm.Mem{+w2, +p, +x2, +b}}:
      So.stored(Ex.Wasm.vstore_lane.of(k, Mm.Wasm.Mem{w2, p, x2, b}, Ex.Wasm.addr(a), c, j, v), live, ix, s, x, Mm.Wasm.Mem{w2, p, x2, b}, stack, z, h,
        +i => lane.made(k, live, Mm.Wasm.Mem{w2, p, x2, b}, Ex.Wasm.addr(a), c, j, v, So.sized.at(ix, s, x, Mm.Wasm.Mem{w2, p, x2, b}, z, h, i), safe.at(live, ix, w, lo, hi, s, x, w2, a, 0n, c, Wh.Wasm.width(Some{k}, Sx.Wasm.Value.v128{v}), N.to(64n, c), Wr.wide.at(w, ix, s, x, Mm.Wasm.Mem{w2, p, x2, b}, wd, h, i), g, offset.zero(live, ix, w2, lo, hi, a, c), i)))

def exec.vstore_lane(+live: H.Live, +ix: U32, +w: Bool, +lo: Nat, +hi: Nat, +s: Ex.Wasm.Store, +k: Nat, +j: Nat, ma: Sx.Wasm.Memarg, stack: Wr.Vs(), +z: Kp.Sized(Ex.Wasm.Store.mem(s, ix)), +wd: Wr.Wide(w, Ex.Wasm.Store.mem(s, ix)), +g: {Wh.Wasm.store(Wh.Wasm.Window{ix, w, lo, hi, live}, ma, Some{k}, stack) == True{} : Bool}) -> So.To.plain(live, ix, s, Ex.Wasm.exec.vstore_lane(k, ma, j, stack, s)):
  match ma stack:
    case Sx.Wasm.Memarg{+x, _, +c} Con{Sx.Wasm.Value.v128{+v}, Con{+a, +rest}}:
      vstore_lane.of(Ex.Wasm.Store.mem(s, x), live, ix, w, lo, hi, s, x, k, j, a, c, v, rest, z, {==}, wd,
        (%lane.kind(k, v) : {Wh.Wasm.allows(Wh.Wasm.Window{ix, w, lo, hi, live}, x, Nat.add(Word.to_nat(64n, Ex.Wasm.addr(a)), Wh.Wasm.offset(Wh.Wasm.Window{ix, w, lo, hi, live}, a, _, c)), Wh.Wasm.width(Some{k}, Sx.Wasm.Value.v128{v})) == True{} : Bool}; g))
    case Sx.Wasm.Memarg{_, _, _} Con{Sx.Wasm.Value.v128{_}, Nil{}}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Sx.Wasm.Memarg{_, _, _} Con{Sx.Wasm.Value.i32{_}, _}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Sx.Wasm.Memarg{_, _, _} Con{Sx.Wasm.Value.i64{_}, _}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Sx.Wasm.Memarg{_, _, _} Con{Sx.Wasm.Value.f32{_}, _}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Sx.Wasm.Memarg{_, _, _} Con{Sx.Wasm.Value.f64{_}, _}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Sx.Wasm.Memarg{_, _, _} Con{Sx.Wasm.Value.null{_}, _}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Sx.Wasm.Memarg{_, _, _} Con{Sx.Wasm.Value.func{_}, _}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Sx.Wasm.Memarg{_, _, _} Con{Sx.Wasm.Value.exn{_}, _}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Sx.Wasm.Memarg{_, _, _} Con{Sx.Wasm.Value.extern{_}, _}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Sx.Wasm.Memarg{_, _, _} Nil{}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)

# The bulk writes
# ---------------

def exec.memory_fill(+live: H.Live, +ix: U32, +w: Bool, +lo: Nat, +hi: Nat, +s: Ex.Wasm.Store, +x: U32, stack: Wr.Vs(), +z: Kp.Sized(Ex.Wasm.Store.mem(s, ix)), +g: {Wh.Wasm.bulk(Wh.Wasm.Window{ix, w, lo, hi, live}, x, stack) == True{} : Bool}) -> So.To.plain(live, ix, s, Ex.Wasm.exec.memory_fill(x, stack, s)):
  match stack:
    case Con{+n, Con{Sx.Wasm.Value.i32{U32{+b}}, Con{+d, +rest}}}:
      Wr.fill.of(Ex.Wasm.Store.mem(s, x), live, ix, s, x, Ex.Wasm.addr(d), Sd.Word.low(8n, 24n, b), Ex.Wasm.addr(n), rest, z, {==}, +i => Wr.allowed(ix, w, lo, hi, live, x, N.to(64n, Ex.Wasm.addr(d)), N.to(64n, Ex.Wasm.addr(n)), g, i))
    case Nil{}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Con{_, Nil{}}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Con{_, Con{Sx.Wasm.Value.i32{U32{_}}, Nil{}}}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Con{_, Con{Sx.Wasm.Value.i64{_}, _}}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Con{_, Con{Sx.Wasm.Value.f32{_}, _}}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Con{_, Con{Sx.Wasm.Value.f64{_}, _}}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Con{_, Con{Sx.Wasm.Value.v128{_}, _}}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Con{_, Con{Sx.Wasm.Value.null{_}, _}}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Con{_, Con{Sx.Wasm.Value.func{_}, _}}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Con{_, Con{Sx.Wasm.Value.exn{_}, _}}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Con{_, Con{Sx.Wasm.Value.extern{_}, _}}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)

def exec.memory_copy(+live: H.Live, +ix: U32, +w: Bool, +lo: Nat, +hi: Nat, +s: Ex.Wasm.Store, +x: U32, +y: U32, stack: Wr.Vs(), +z: Kp.Sized(Ex.Wasm.Store.mem(s, ix)), +g: {Wh.Wasm.bulk(Wh.Wasm.Window{ix, w, lo, hi, live}, x, stack) == True{} : Bool}) -> So.To.plain(live, ix, s, Ex.Wasm.exec.memory_copy(x, y, stack, s)):
  match stack:
    case Con{+n, Con{+c, Con{+d, +rest}}}:
      Wr.copy.of(Ex.Wasm.Store.mem(s, x), Ex.Wasm.Store.mem(s, y), live, ix, s, x, Ex.Wasm.addr(d), Ex.Wasm.addr(c), Ex.Wasm.addr(n), rest, z, {==}, +i => Wr.allowed(ix, w, lo, hi, live, x, N.to(64n, Ex.Wasm.addr(d)), N.to(64n, Ex.Wasm.addr(n)), g, i))
    case Nil{}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Con{_, Nil{}}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Con{_, Con{_, Nil{}}}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)

def exec.memory_init(+live: H.Live, +ix: U32, +w: Bool, +lo: Nat, +hi: Nat, +s: Ex.Wasm.Store, +x: U32, +e: U32, stack: Wr.Vs(), +z: Kp.Sized(Ex.Wasm.Store.mem(s, ix)), +g: {Wh.Wasm.bulk(Wh.Wasm.Window{ix, w, lo, hi, live}, x, stack) == True{} : Bool}) -> So.To.plain(live, ix, s, Ex.Wasm.exec.memory_init(x, e, stack, s)):
  match stack:
    case Con{Sx.Wasm.Value.i32{U32{+n}}, Con{Sx.Wasm.Value.i32{U32{+j}}, Con{+d, +rest}}}:
      Wr.init.of(Ex.Wasm.Store.mem(s, x), live, ix, s, x, Ex.Wasm.addr(d), Maybe.default(&2, List<&2, Word(8n)>, Ex.Wasm.at(List<&2, Word(8n)>, Ex.Wasm.Store.datas(s), e), Nil{}), j, n, rest, z, {==}, +i => Wr.allowed(ix, w, lo, hi, live, x, N.to(64n, Ex.Wasm.addr(d)), N.to(64n, Ex.Wasm.addr(Sx.Wasm.Value.i32{U32{n}})), g, i))
    case Nil{}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Con{Sx.Wasm.Value.i32{U32{_}}, Nil{}}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Con{Sx.Wasm.Value.i32{U32{_}}, Con{Sx.Wasm.Value.i32{U32{_}}, Nil{}}}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Con{Sx.Wasm.Value.i32{U32{_}}, Con{Sx.Wasm.Value.i64{_}, _}}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Con{Sx.Wasm.Value.i32{U32{_}}, Con{Sx.Wasm.Value.f32{_}, _}}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Con{Sx.Wasm.Value.i32{U32{_}}, Con{Sx.Wasm.Value.f64{_}, _}}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Con{Sx.Wasm.Value.i32{U32{_}}, Con{Sx.Wasm.Value.v128{_}, _}}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Con{Sx.Wasm.Value.i32{U32{_}}, Con{Sx.Wasm.Value.null{_}, _}}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Con{Sx.Wasm.Value.i32{U32{_}}, Con{Sx.Wasm.Value.func{_}, _}}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Con{Sx.Wasm.Value.i32{U32{_}}, Con{Sx.Wasm.Value.exn{_}, _}}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Con{Sx.Wasm.Value.i32{U32{_}}, Con{Sx.Wasm.Value.extern{_}, _}}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Con{Sx.Wasm.Value.i64{_}, _}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Con{Sx.Wasm.Value.f32{_}, _}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Con{Sx.Wasm.Value.f64{_}, _}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Con{Sx.Wasm.Value.v128{_}, _}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Con{Sx.Wasm.Value.null{_}, _}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Con{Sx.Wasm.Value.func{_}, _}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Con{Sx.Wasm.Value.exn{_}, _}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Con{Sx.Wasm.Value.extern{_}, _}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
