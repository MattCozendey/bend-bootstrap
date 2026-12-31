# The reader of an adapter gives each range inside of a range that it gives
# =========================================================================

import Base
import ../Model/proofs/host.bend as S
import ./subrange.bend as Sub
import ../../shared/target.bend as T
import ../../Wasm/Model/host.bend as W
import ../../Wasm/Model/impl.bend as Wi
import ../../Wasm/Model/shared/shared/memory.bend as Wm
import ../../Spirv/Model/host.bend as V
import ../../Spirv/Model/impl.bend as Vi
import ../../Spirv/Model/shared/memory.bend as Mm
import ../../Spirv/Model/shared/dispatch.bend as Ds
import ../instances.bend as I
import ../../../Shared/shared.bend as Sd
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/nums.bend as Nu

# LAW form: owed by read of each adapter
def Closed(-X: Data, -read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>) -> Type:
  @+x: X -> @+a: Nat -> @+n: Nat -> @+off: Nat -> @+size: Nat -> @+bs: T.Bytes() -> {read(x)(a)(n) == Some{bs} : Maybe<&2, T.Bytes()>} ->
    {Nat.is_le(Nat.add(off, size), n) == True{} : Bool} -> S.Ex(T.Bytes(), out => {read(x)(Nat.add(a, off))(size) == Some{out} : Maybe<&2, T.Bytes()>})

def none(-G: Data, -bs: T.Bytes(), h: {None{} == Some{bs} : Maybe<&2, T.Bytes()>}) -> G:
  K.none.some(T.Bytes(), G, bs, h)

# the numbers are written as Wasm.slice has them: under a name the kernel would compare 65536 with it one by one
def wasm.mem(m: Maybe<&2, Wm.Wasm.Mem>, +a: Nat, +n: Nat, +off: Nat, +size: Nat, +bs: T.Bytes(),
  h: {Maybe.bind(&2, Wm.Wasm.Mem, T.Bytes(), m, m => W.Wasm.slice(a, n, m)) == Some{bs} : Maybe<&2, T.Bytes()>}, fits: {Nat.is_le(Nat.add(off, size), n) == True{} : Bool}) ->
  S.Ex(T.Bytes(), out => {Maybe.bind(&2, Wm.Wasm.Mem, T.Bytes(), m, m => W.Wasm.slice(Nat.add(a, off), size, m)) == Some{out} : Maybe<&2, T.Bytes()>}):
  match m:
    case None{}:
      none(S.Ex(T.Bytes(), out => {None{} == Some{out} : Maybe<&2, T.Bytes()>}), bs, h)
    case Some{Wm.Wasm.Mem{+wide, +pages, _, +bytes}}:
      Sub.slice(a, n, off, size, Nat.min(Word.to_nat(80n, Wm.Wasm.Mem.size_bytes(pages)), Nat.mul(65536n, Word.to_nat(80n, Wm.Wasm.Mem.grow.limit(wide)))),
        Wi.Wasm.mem.read_bytes(n, wide, bytes, Sd.Word.from_nat(64n, a)), Wi.Wasm.mem.read_bytes(size, wide, bytes, Sd.Word.from_nat(64n, Nat.add(a, off))), bs, h, fits)

# LAW: Closed holds for the WASM reader
def wasm.closed(x: W.Wasm.Resident, +a: Nat, +n: Nat, +off: Nat, +size: Nat, +bs: T.Bytes(), h: {W.Wasm.read(x, a, n) == Some{bs} : Maybe<&2, T.Bytes()>},
  fits: {Nat.is_le(Nat.add(off, size), n) == True{} : Bool}) -> S.Ex(T.Bytes(), out => {W.Wasm.read(x, Nat.add(a, off), size) == Some{out} : Maybe<&2, T.Bytes()>}):
  match x:
    case W.Wasm.Resident.live{inst}:
      wasm.mem(Wi.Wasm.run.mem(inst), a, n, off, size, bs, h, fits)
    case W.Wasm.Resident.new{_, _}:
      none(S.Ex(T.Bytes(), out => {None{} == Some{out} : Maybe<&2, T.Bytes()>}), bs, h)
    case W.Wasm.Resident.closed{_}:
      none(S.Ex(T.Bytes(), out => {None{} == Some{out} : Maybe<&2, T.Bytes()>}), bs, h)

def fits.is(n: Nat) -> {Vi.Spirv.input.fits(n) == N.fits(Nu.n32(), n) : Bool}:
  +n = n
  %Equal.sym(U32, U32.from_nat(n), U32{N.from(Nu.n32(), n)}, N.u32.from(n)) : {Nat.is_eq(U32.to_nat(_), n) == N.fits(Nu.n32(), n) : Bool}
  {==}

def less(a: Nat, b: Nat, h: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.is_le(Nat.sub(a, 1n), Nat.sub(b, 1n)) == True{} : Bool}:
  match a b:
    case 0n +b:
      K.le.of_zero(Nat.sub(b, 1n))
    case 1n+_ 0n:
      K.ff({Nat.is_le(Nat.sub(a, 1n), Nat.sub(b, 1n)) == True{} : Bool}, h)
    case 1n+(+p) 1n+(+q):
      %Equal.sym(Nat, Nat.sub(p, 0n), p, K.sub.zero(p)) : {Nat.is_le(_, Nat.sub(q, 0n)) == True{} : Bool}
      %Equal.sym(Nat, Nat.sub(q, 0n), q, K.sub.zero(q)) : {Nat.is_le(p, _) == True{} : Bool}
      h

def fits.less(+a: Nat, +b: Nat, +e: {Nat.is_le(a, b) == True{} : Bool}, h: {Vi.Spirv.input.fits(Nat.sub(b, 1n)) == True{} : Bool}) -> {Vi.Spirv.input.fits(Nat.sub(a, 1n)) == True{} : Bool}:
  %Equal.sym(Bool, Vi.Spirv.input.fits(Nat.sub(a, 1n)), N.fits(Nu.n32(), Nat.sub(a, 1n)), fits.is(Nat.sub(a, 1n))) : {_ == True{} : Bool}
  N.fits.le(Nu.n32(), Nat.sub(a, 1n), Nat.sub(b, 1n), less(a, b, e),
    (%fits.is(Nat.sub(b, 1n)) : {_ == True{} : Bool}; h))

def done(ok: Bool, +xs: T.Bytes(), h: {ok == True{} : Bool}) -> S.Ex(T.Bytes(), out => {Bool.pick(Unit -> Maybe<&2, T.Bytes()>, ok, _ => Some{xs}, _ => None{})(Unit{}) == Some{out} : Maybe<&2, T.Bytes()>}):
  match ok:
    case True{}:
      Tuple{xs, {==}}
    case False{}:
      K.ff(S.Ex(T.Bytes(), out => {None{} == Some{out} : Maybe<&2, T.Bytes()>}), h)

def Spirv.part(+a: Nat, +n: Nat, +b: Mm.Buffer) -> T.Bytes():
  +skip = Nat.mod(a, 4n)
  +size = Nat.add(n, skip)
  List.drop(&2, Word(8n), List.take(&2, Word(8n), Vi.Spirv.bytes(Nat.div(3n+size, 4n), U32.from_nat(Nat.div(a, 4n)), b), size), skip)

def spirv.slice.closed(+a: Nat, +n: Nat, +off: Nat, +size: Nat, +b: Mm.Buffer, +bs: T.Bytes(), h: {V.Spirv.slice(a, n, b) == Some{bs} : Maybe<&2, T.Bytes()>},
  fits: {Nat.is_le(Nat.add(off, size), n) == True{} : Bool}) -> S.Ex(T.Bytes(), out => {V.Spirv.slice(Nat.add(a, off), size, b) == Some{out} : Maybe<&2, T.Bytes()>}):
  +limit = Nat.mul(4n, U32.to_nat(Mm.Buffer.size(b)))
  +old = Nat.add(a, n)
  +end = Nat.add(Nat.add(a, off), size)
  +inside = {(%Equal.sym(Nat, end, Nat.add(a, Nat.add(off, size)), K.add.assoc(a, off, size)) :
    {Nat.is_le(_, old) == True{} : Bool}; K.le.mono(a, Nat.add(off, size), n, fits)) : {Nat.is_le(end, old) == True{} : Bool}}
  +good = Sub.bound(Nat.is_le(old, limit) && Vi.Spirv.input.fits(Nat.sub(old, 1n)), Spirv.part(a, n, b), bs, h)
  done(Nat.is_le(end, limit) && Vi.Spirv.input.fits(Nat.sub(end, 1n)), Spirv.part(Nat.add(a, off), size, b),
    K.and.i(Nat.is_le(end, limit), Vi.Spirv.input.fits(Nat.sub(end, 1n)),
      K.le.trans(end, old, limit, inside, K.and.l(Nat.is_le(old, limit), Vi.Spirv.input.fits(Nat.sub(old, 1n)), good)),
      fits.less(end, old, inside, K.and.r(Nat.is_le(old, limit), Vi.Spirv.input.fits(Nat.sub(old, 1n)), good))))

def spirv.mem(m: Maybe<&2, Mm.Buffer>, +a: Nat, +n: Nat, +off: Nat, +size: Nat, +bs: T.Bytes(),
  h: {Maybe.bind(&2, Mm.Buffer, T.Bytes(), m, b => V.Spirv.slice(a, n, b)) == Some{bs} : Maybe<&2, T.Bytes()>}, fits: {Nat.is_le(Nat.add(off, size), n) == True{} : Bool}) ->
  S.Ex(T.Bytes(), out => {Maybe.bind(&2, Mm.Buffer, T.Bytes(), m, b => V.Spirv.slice(Nat.add(a, off), size, b)) == Some{out} : Maybe<&2, T.Bytes()>}):
  match m:
    case None{}:
      none(S.Ex(T.Bytes(), out => {None{} == Some{out} : Maybe<&2, T.Bytes()>}), bs, h)
    case Some{+b}:
      spirv.slice.closed(a, n, off, size, b, bs, h, fits)

# LAW: Closed holds for the SPIR-V reader
def spirv.closed(x: V.Spirv.Resident, +a: Nat, +n: Nat, +off: Nat, +size: Nat, +bs: T.Bytes(), h: {V.Spirv.read(x, a, n) == Some{bs} : Maybe<&2, T.Bytes()>},
  fits: {Nat.is_le(Nat.add(off, size), n) == True{} : Bool}) -> S.Ex(T.Bytes(), out => {V.Spirv.read(x, Nat.add(a, off), size) == Some{out} : Maybe<&2, T.Bytes()>}):
  match x:
    case V.Spirv.Resident.live{_, Vi.Spirv.State{Ds.Run.on{_, bufs}, _, _, _, _, _, _}}:
      spirv.mem(Mm.Buffers.at(bufs, 1), a, n, off, size, bs, h, fits)
    case V.Spirv.Resident.live{_, Vi.Spirv.State{Ds.Run.unsupported{}, _, _, _, _, _, _}}:
      none(S.Ex(T.Bytes(), out => {None{} == Some{out} : Maybe<&2, T.Bytes()>}), bs, h)
    case V.Spirv.Resident.new{_, _}:
      none(S.Ex(T.Bytes(), out => {None{} == Some{out} : Maybe<&2, T.Bytes()>}), bs, h)
    case V.Spirv.Resident.closed{_}:
      none(S.Ex(T.Bytes(), out => {None{} == Some{out} : Maybe<&2, T.Bytes()>}), bs, h)

def closed.at(x: I.X, +a: Nat, +n: Nat, +off: Nat, +size: Nat, +bs: T.Bytes(), h: {I.read(x, a, n) == Some{bs} : Maybe<&2, T.Bytes()>},
  fits: {Nat.is_le(Nat.add(off, size), n) == True{} : Bool}) -> S.Ex(T.Bytes(), out => {I.read(x, Nat.add(a, off), size) == Some{out} : Maybe<&2, T.Bytes()>}):
  match x:
    case I.X.wasm{_, w}:
      wasm.closed(w, a, n, off, size, bs, h, fits)
    case I.X.spirv{_, s}:
      spirv.closed(s, a, n, off, size, bs, h, fits)

# LAW: both readers are closed under smaller ranges
def closed() -> Closed(I.X, I.read):
  +x => +a => +n => +off => +size => +bs => h => fits => closed.at(x, a, n, off, size, bs, h, fits)
