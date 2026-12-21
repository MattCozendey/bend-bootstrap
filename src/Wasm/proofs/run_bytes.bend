import Base
import ../../Shared/shared.bend as Sd
import ../shared/shared/memory.bend as Mm
import ../shared/exec.bend as Ex
import ../i32/impl.bend as Old
import ./run_rel.bend as R

# Run: the bytes of a memory
# ==========================
#
# The model's 32-bit accesses (exec.bend: Wasm.read8, Wasm.write32, ...)
# are the old model's (Wasm/i32/impl.bend), on a trie of the same shape: old.bytes
# commutes with them.

# a read, of the old bytes
def old.peek(-A: Data, r: Ex.Wasm.Peek<A>) -> Old.Wasm.Peek<A>:
  match r:
    case Ex.Wasm.Peek{v, m}:
      Old.Wasm.Peek{v, R.old.bytes(m)}

def set.old(n: Nat, w: Word(n), m: Mm.Wasm.Bytes, +b: Word(8n)) ->
  {R.old.bytes(Ex.Wasm.Bytes.set(n, w, m, b)) == Old.Wasm.Bytes.set(n, w, R.old.bytes(m), b) : Old.Wasm.Bytes}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      match w:
        case WCon{bit, t}:
          match bit m:
            case False{} Mm.Wasm.Bytes.node{lo, hi}:
              %set.old(p, t, lo, b) :
                {Old.Wasm.Bytes.node{R.old.bytes(Ex.Wasm.Bytes.set(p, t, lo, b)), R.old.bytes(hi)} == Old.Wasm.Bytes.node{_, R.old.bytes(hi)} : Old.Wasm.Bytes}
              {==}
            case False{} Mm.Wasm.Bytes.zero{}:
              %set.old(p, t, Mm.Wasm.Bytes.zero{}, b) :
                {Old.Wasm.Bytes.node{R.old.bytes(Ex.Wasm.Bytes.set(p, t, Mm.Wasm.Bytes.zero{}, b)), Old.Wasm.Bytes.zero{}} == Old.Wasm.Bytes.node{_, Old.Wasm.Bytes.zero{}} : Old.Wasm.Bytes}
              {==}
            case False{} Mm.Wasm.Bytes.byte{x}:
              %set.old(p, t, Mm.Wasm.Bytes.zero{}, b) :
                {Old.Wasm.Bytes.node{R.old.bytes(Ex.Wasm.Bytes.set(p, t, Mm.Wasm.Bytes.zero{}, b)), Old.Wasm.Bytes.zero{}} == Old.Wasm.Bytes.node{_, Old.Wasm.Bytes.zero{}} : Old.Wasm.Bytes}
              {==}
            case True{} Mm.Wasm.Bytes.node{lo, hi}:
              %set.old(p, t, hi, b) :
                {Old.Wasm.Bytes.node{R.old.bytes(lo), R.old.bytes(Ex.Wasm.Bytes.set(p, t, hi, b))} == Old.Wasm.Bytes.node{R.old.bytes(lo), _} : Old.Wasm.Bytes}
              {==}
            case True{} Mm.Wasm.Bytes.zero{}:
              %set.old(p, t, Mm.Wasm.Bytes.zero{}, b) :
                {Old.Wasm.Bytes.node{Old.Wasm.Bytes.zero{}, R.old.bytes(Ex.Wasm.Bytes.set(p, t, Mm.Wasm.Bytes.zero{}, b))} == Old.Wasm.Bytes.node{Old.Wasm.Bytes.zero{}, _} : Old.Wasm.Bytes}
              {==}
            case True{} Mm.Wasm.Bytes.byte{x}:
              %set.old(p, t, Mm.Wasm.Bytes.zero{}, b) :
                {Old.Wasm.Bytes.node{Old.Wasm.Bytes.zero{}, R.old.bytes(Ex.Wasm.Bytes.set(p, t, Mm.Wasm.Bytes.zero{}, b))} == Old.Wasm.Bytes.node{Old.Wasm.Bytes.zero{}, _} : Old.Wasm.Bytes}
              {==}

def peek.lo.old(r: Ex.Wasm.Peek<Word(8n)>, hi: Mm.Wasm.Bytes) ->
  {old.peek(Word(8n), Ex.Wasm.Bytes.peek.lo(r, hi)) == Old.Wasm.Bytes.peek.lo(old.peek(Word(8n), r), R.old.bytes(hi)) : Old.Wasm.Peek<Word(8n)>}:
  match r:
    case Ex.Wasm.Peek{b, lo}:
      {==}

def peek.hi.old(lo: Mm.Wasm.Bytes, r: Ex.Wasm.Peek<Word(8n)>) ->
  {old.peek(Word(8n), Ex.Wasm.Bytes.peek.hi(lo, r)) == Old.Wasm.Bytes.peek.hi(R.old.bytes(lo), old.peek(Word(8n), r)) : Old.Wasm.Peek<Word(8n)>}:
  match r:
    case Ex.Wasm.Peek{b, hi}:
      {==}

def peek.old(n: Nat, w: Word(n), m: Mm.Wasm.Bytes) ->
  {old.peek(Word(8n), Ex.Wasm.Bytes.peek(n, w, m)) == Old.Wasm.Bytes.peek(n, w, R.old.bytes(m)) : Old.Wasm.Peek<Word(8n)>}:
  match n:
    case 0n:
      match m:
        case Mm.Wasm.Bytes.byte{b}:
          {==}
        case Mm.Wasm.Bytes.zero{}:
          {==}
        case Mm.Wasm.Bytes.node{lo, hi}:
          {==}
    case 1n+(+p):
      match w:
        case WCon{bit, +t}:
          match bit m:
            case False{} Mm.Wasm.Bytes.node{+lo, +hi}:
              %peek.old(p, t, lo) :
                {old.peek(Word(8n), Ex.Wasm.Bytes.peek.lo(Ex.Wasm.Bytes.peek(p, t, lo), hi)) == Old.Wasm.Bytes.peek.lo(_, R.old.bytes(hi)) : Old.Wasm.Peek<Word(8n)>}
              peek.lo.old(Ex.Wasm.Bytes.peek(p, t, lo), hi)
            case False{} Mm.Wasm.Bytes.zero{}:
              {==}
            case False{} Mm.Wasm.Bytes.byte{x}:
              {==}
            case True{} Mm.Wasm.Bytes.node{+lo, +hi}:
              %peek.old(p, t, hi) :
                {old.peek(Word(8n), Ex.Wasm.Bytes.peek.hi(lo, Ex.Wasm.Bytes.peek(p, t, hi))) == Old.Wasm.Bytes.peek.hi(R.old.bytes(lo), _) : Old.Wasm.Peek<Word(8n)>}
              peek.hi.old(lo, Ex.Wasm.Bytes.peek(p, t, hi))
            case True{} Mm.Wasm.Bytes.zero{}:
              {==}
            case True{} Mm.Wasm.Bytes.byte{x}:
              {==}

def read8.old(m: Mm.Wasm.Bytes, a: U32) ->
  {old.peek(Word(8n), Ex.Wasm.read8(m, a)) == Old.Wasm.read8(R.old.bytes(m), a) : Old.Wasm.Peek<Word(8n)>}:
  match a:
    case U32{w}:
      peek.old(32n, w, m)

def write8.old(m: Mm.Wasm.Bytes, a: U32, b: Word(8n)) ->
  {R.old.bytes(Ex.Wasm.write8(m, a, b)) == Old.Wasm.write8(R.old.bytes(m), a, b) : Old.Wasm.Bytes}:
  match a:
    case U32{w}:
      set.old(32n, w, m, b)

def value.old(r: Ex.Wasm.Peek<Word(8n)>) ->
  {old.peek(U32, Ex.Wasm.peek.value(r)) == Old.Wasm.peek.value(old.peek(Word(8n), r)) : Old.Wasm.Peek<U32>}:
  match r:
    case Ex.Wasm.Peek{b, m}:
      {==}

def b3.old(v: U32, r: Ex.Wasm.Peek<Word(8n)>) ->
  {old.peek(U32, Ex.Wasm.read32.b3(v, r)) == Old.Wasm.read32.b3(v, old.peek(Word(8n), r)) : Old.Wasm.Peek<U32>}:
  match r:
    case Ex.Wasm.Peek{b, m}:
      {==}

def b2.old(v: U32, r: Ex.Wasm.Peek<Word(8n)>, +a: U32) ->
  {old.peek(U32, Ex.Wasm.read32.b2(v, r, a)) == Old.Wasm.read32.b2(v, old.peek(Word(8n), r), a) : Old.Wasm.Peek<U32>}:
  match r:
    case Ex.Wasm.Peek{+b, +m}:
      +v2 = U32.or(v, U32.shln(Sd.Byte.to_u32(b), 16n))
      %read8.old(m, U32.add(a, 3)) : {old.peek(U32, Ex.Wasm.read32.b3(v2, Ex.Wasm.read8(m, U32.add(a, 3)))) == Old.Wasm.read32.b3(v2, _) : Old.Wasm.Peek<U32>}
      b3.old(v2, Ex.Wasm.read8(m, U32.add(a, 3)))

def b1.old(v: U32, r: Ex.Wasm.Peek<Word(8n)>, +a: U32) ->
  {old.peek(U32, Ex.Wasm.read32.b1(v, r, a)) == Old.Wasm.read32.b1(v, old.peek(Word(8n), r), a) : Old.Wasm.Peek<U32>}:
  match r:
    case Ex.Wasm.Peek{+b, +m}:
      +v2 = U32.or(v, U32.shln(Sd.Byte.to_u32(b), 8n))
      %read8.old(m, U32.add(a, 2)) : {old.peek(U32, Ex.Wasm.read32.b2(v2, Ex.Wasm.read8(m, U32.add(a, 2)), a)) == Old.Wasm.read32.b2(v2, _, a) : Old.Wasm.Peek<U32>}
      b2.old(v2, Ex.Wasm.read8(m, U32.add(a, 2)), a)

def b0.old(r: Ex.Wasm.Peek<Word(8n)>, +a: U32) ->
  {old.peek(U32, Ex.Wasm.read32.b0(r, a)) == Old.Wasm.read32.b0(old.peek(Word(8n), r), a) : Old.Wasm.Peek<U32>}:
  match r:
    case Ex.Wasm.Peek{+b, +m}:
      +v2 = Sd.Byte.to_u32(b)
      %read8.old(m, U32.add(a, 1)) : {old.peek(U32, Ex.Wasm.read32.b1(v2, Ex.Wasm.read8(m, U32.add(a, 1)), a)) == Old.Wasm.read32.b1(v2, _, a) : Old.Wasm.Peek<U32>}
      b1.old(v2, Ex.Wasm.read8(m, U32.add(a, 1)), a)

def read32.old(+m: Mm.Wasm.Bytes, +a: U32) ->
  {old.peek(U32, Ex.Wasm.read32(m, a)) == Old.Wasm.read32(R.old.bytes(m), a) : Old.Wasm.Peek<U32>}:
  %read8.old(m, a) : {old.peek(U32, Ex.Wasm.read32.b0(Ex.Wasm.read8(m, a), a)) == Old.Wasm.read32.b0(_, a) : Old.Wasm.Peek<U32>}
  b0.old(Ex.Wasm.read8(m, a), a)

def write32.old(+m: Mm.Wasm.Bytes, +a: U32, +v: U32) ->
  {R.old.bytes(Ex.Wasm.write32(m, a, v)) == Old.Wasm.write32(R.old.bytes(m), a, v) : Old.Wasm.Bytes}:
  +b0 = Sd.Byte.from_u32(v)
  +b1 = Sd.Byte.from_u32(U32.shrn(v, 8n))
  +b2 = Sd.Byte.from_u32(U32.shrn(v, 16n))
  +b3 = Sd.Byte.from_u32(U32.shrn(v, 24n))
  +m1 = Ex.Wasm.write8(m, a, b0)
  +m2 = Ex.Wasm.write8(m1, U32.add(a, 1), b1)
  +m3 = Ex.Wasm.write8(m2, U32.add(a, 2), b2)
  +o = Old.Wasm.write32(R.old.bytes(m), a, v)
  %Equal.sym(Old.Wasm.Bytes, R.old.bytes(Ex.Wasm.write8(m3, U32.add(a, 3), b3)), Old.Wasm.write8(R.old.bytes(m3), U32.add(a, 3), b3),
    write8.old(m3, U32.add(a, 3), b3)) : {_ == o : Old.Wasm.Bytes}
  %Equal.sym(Old.Wasm.Bytes, R.old.bytes(m3), Old.Wasm.write8(R.old.bytes(m2), U32.add(a, 2), b2),
    write8.old(m2, U32.add(a, 2), b2)) : {Old.Wasm.write8(_, U32.add(a, 3), b3) == o : Old.Wasm.Bytes}
  %Equal.sym(Old.Wasm.Bytes, R.old.bytes(m2), Old.Wasm.write8(R.old.bytes(m1), U32.add(a, 1), b1),
    write8.old(m1, U32.add(a, 1), b1)) : {Old.Wasm.write8(Old.Wasm.write8(_, U32.add(a, 2), b2), U32.add(a, 3), b3) == o : Old.Wasm.Bytes}
  %Equal.sym(Old.Wasm.Bytes, R.old.bytes(m1), Old.Wasm.write8(R.old.bytes(m), a, b0),
    write8.old(m, a, b0)) : {Old.Wasm.write8(Old.Wasm.write8(Old.Wasm.write8(_, U32.add(a, 1), b1), U32.add(a, 2), b2), U32.add(a, 3), b3) == o : Old.Wasm.Bytes}
  {==}

def read.bytes.of.old(
  r: Ex.Wasm.Peek<Word(8n)>, p: Nat, +a: U32,
  ih: @m2: Mm.Wasm.Bytes -> {Ex.Wasm.read.bytes(p, m2, U32.inc(a)) == Old.Wasm.read.bytes(p, R.old.bytes(m2), U32.inc(a)) : List<&2, Word(8n)>}
) -> {Ex.Wasm.read.bytes.of(r, m2 => Ex.Wasm.read.bytes(p, m2, U32.inc(a))) ==
      Old.Wasm.read.bytes.of(old.peek(Word(8n), r), m2 => Old.Wasm.read.bytes(p, m2, U32.inc(a))) : List<&2, Word(8n)>}:
  match r:
    case Ex.Wasm.Peek{b, m}:
      %ih(m) : {Con{b, Ex.Wasm.read.bytes(p, m, U32.inc(a))} == Con{b, _} : List<&2, Word(8n)>}
      {==}

def read.bytes.old(n: Nat, +m: Mm.Wasm.Bytes, +a: U32) ->
  {Ex.Wasm.read.bytes(n, m, a) == Old.Wasm.read.bytes(n, R.old.bytes(m), a) : List<&2, Word(8n)>}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      %read8.old(m, a) :
        {Ex.Wasm.read.bytes.of(Ex.Wasm.read8(m, a), m2 => Ex.Wasm.read.bytes(p, m2, U32.inc(a))) ==
          Old.Wasm.read.bytes.of(_, m2 => Old.Wasm.read.bytes(p, m2, U32.inc(a))) : List<&2, Word(8n)>}
      read.bytes.of.old(Ex.Wasm.read8(m, a), p, a, m2 => read.bytes.old(p, m2, U32.inc(a)))

def write.bytes.old(xs: List<&2, Word(8n)>, +a: U32, +m: Mm.Wasm.Bytes) ->
  {R.old.bytes(Ex.Wasm.write.bytes(xs, a, m)) == Old.Wasm.write.bytes(xs, a, R.old.bytes(m)) : Old.Wasm.Bytes}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, rest}:
      %write8.old(m, a, x) : {R.old.bytes(Ex.Wasm.write.bytes(rest, U32.inc(a), Ex.Wasm.write8(m, a, x))) ==
        Old.Wasm.write.bytes(rest, U32.inc(a), _) : Old.Wasm.Bytes}
      write.bytes.old(rest, U32.inc(a), Ex.Wasm.write8(m, a, x))

def load.of.old(wide: Bool, +m: Mm.Wasm.Bytes, +a: U32) ->
  {old.peek(U32, Ex.Wasm.load.of(wide, m, a)) == Old.Wasm.load.of(wide, R.old.bytes(m), a) : Old.Wasm.Peek<U32>}:
  match wide:
    case True{}:
      read32.old(m, a)
    case False{}:
      %read8.old(m, a) : {old.peek(U32, Ex.Wasm.peek.value(Ex.Wasm.read8(m, a))) == Old.Wasm.peek.value(_) : Old.Wasm.Peek<U32>}
      value.old(Ex.Wasm.read8(m, a))

def store.of.old(wide: Bool, +m: Mm.Wasm.Bytes, +a: U32, +v: U32) ->
  {R.old.bytes(Ex.Wasm.store.of(wide, m, a, v)) == Old.Wasm.store.of(wide, R.old.bytes(m), a, v) : Old.Wasm.Bytes}:
  match wide:
    case True{}:
      write32.old(m, a, v)
    case False{}:
      write8.old(m, a, Sd.Byte.from_u32(v))

def fits.end.old(wrap: Bool, +p: U32, +e: U32) -> {Ex.Wasm.fits.end(wrap, p, e) == Old.Wasm.fits.end(wrap, p, e) : Bool}:
  match wrap:
    case True{}:
      {==}
    case False{}:
      {==}

def fits.old(+p: U32, +s: U32, +l: U32) -> {Ex.Wasm.fits(p, s, l) == Old.Wasm.fits(p, s, l) : Bool}:
  +e = U32.add(s, l)
  fits.end.old(U32.is_lt(e, s), p, e)

def inside.old(+p: U32, +a: U32, +o: U32, +w: U32) -> {Ex.Wasm.inside(p, a, o, w) == Old.Wasm.inside(p, a, o, w) : Bool}:
  +ea = U32.add(a, o)
  %fits.old(p, ea, w) : {Bool.and(Bool.not(U32.is_lt(ea, a)), Ex.Wasm.fits(p, ea, w)) == Bool.and(Bool.not(U32.is_lt(ea, a)), _) : Bool}
  {==}
