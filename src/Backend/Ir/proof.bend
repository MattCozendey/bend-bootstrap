import Base
import ../../Shared/shared.bend as Sd
import ../Value/impl.bend as Vl
import ./impl.bend as Ir
import ./sem.bend as Sm

# Backend.Ir Proofs
# =================
#
# Proves core Bir operational-semantics laws over linear memory & registers:
#   1. Register bank read-after-write & frame laws (`BirP.reg_get_set_same`,
#      `BirP.reg_get_set_other`)
#   2. Linear memory byte read-after-write & frame laws (`BirP.byte_get_set_same`,
#      `BirP.byte_get_set_other`)
#   3. 64-bit little-endian load64-after-store64 exact round-trip (`BirP.load_store_le`)
#   4. Word.and bit-masking laws (`BirP.word_and_cat`, `BirP.word_and_ones`,
#      `BirP.word_and_zero`) proving our Step 5 single-mask `rc==1 & arity==k`
#      reuse header check in `Bir.reuse_or_alloc` is exact!

# 1. Register Bank Frame Laws
# ---------------------------

def BirP.bool_ty(b: Bool) -> Type:
  match b:
    case True{}: Unit
    case False{}: Empty

def BirP.reg_get_set_same(regs: List<&2, Word(64n)>, i: Nat, +v: Word(64n)) ->
  {Sm.Sem.reg_get(Sm.Sem.reg_set(regs, i, v), i) == v : Word(64n)}:
  match regs i:
    case Nil{} 0n:
      {==}
    case Nil{} 1n+j:
      BirP.reg_get_set_same([], j, v)
    case Con{_, _} 0n:
      {==}
    case Con{_, rest} 1n+j:
      BirP.reg_get_set_same(rest, j, v)

def BirP.reg_get_set_other(regs: List<&2, Word(64n)>, i: Nat, j: Nat, +v: Word(64n)) ->
  {Nat.is_eq(i, j) == False{} : Bool} ->
  {Sm.Sem.reg_get(Sm.Sem.reg_set(regs, i, v), j) == Sm.Sem.reg_get(regs, j) : Word(64n)}:
  match regs i j:
    case Nil{} 0n 0n:
      h => Empty.absurd({v == Word.zero(64n) : Word(64n)}, (%h : BirP.bool_ty(_); Unit{}))
    case Nil{} 0n 1n+_:
      _ => {==}
    case Nil{} 1n+_ 0n:
      _ => {==}
    case Nil{} 1n+i2 1n+j2:
      h => BirP.reg_get_set_other([], i2, j2, v)(h)
    case Con{h0, _} 0n 0n:
      h => Empty.absurd({v == h0 : Word(64n)}, (%h : BirP.bool_ty(_); Unit{}))
    case Con{_, _} 0n 1n+_:
      _ => {==}
    case Con{_, _} 1n+_ 0n:
      _ => {==}
    case Con{_, rest} 1n+i2 1n+j2:
      h => BirP.reg_get_set_other(rest, i2, j2, v)(h)

# 2. Byte Memory Frame Laws
# -------------------------

def BirP.byte_get_set_same(mem: List<&2, Word(8n)>, a: Nat, +b: Word(8n)) ->
  {Sm.Sem.byte_get(Sm.Sem.byte_set(mem, a, b), a) == b : Word(8n)}:
  match mem a:
    case Nil{} 0n:
      {==}
    case Nil{} 1n+j:
      BirP.byte_get_set_same([], j, b)
    case Con{_, _} 0n:
      {==}
    case Con{_, rest} 1n+j:
      BirP.byte_get_set_same(rest, j, b)

def BirP.byte_get_set_other(mem: List<&2, Word(8n)>, a: Nat, c: Nat, +b: Word(8n)) ->
  {Nat.is_eq(a, c) == False{} : Bool} ->
  {Sm.Sem.byte_get(Sm.Sem.byte_set(mem, a, b), c) == Sm.Sem.byte_get(mem, c) : Word(8n)}:
  match mem a c:
    case Nil{} 0n 0n:
      h => Empty.absurd({b == Word.zero(8n) : Word(8n)}, (%h : BirP.bool_ty(_); Unit{}))
    case Nil{} 0n 1n+_:
      _ => {==}
    case Nil{} 1n+_ 0n:
      _ => {==}
    case Nil{} 1n+a2 1n+c2:
      h => BirP.byte_get_set_other([], a2, c2, b)(h)
    case Con{h0, _} 0n 0n:
      h => Empty.absurd({b == h0 : Word(8n)}, (%h : BirP.bool_ty(_); Unit{}))
    case Con{_, _} 0n 1n+_:
      _ => {==}
    case Con{_, _} 1n+_ 0n:
      _ => {==}
    case Con{_, rest} 1n+a2 1n+c2:
      h => BirP.byte_get_set_other(rest, a2, c2, b)(h)

# 3. Word Bitwise Masking Laws (for Bir.reuse_or_alloc header mask!)
# ------------------------------------------------------------------

def BirP.word_and_cat(n: Nat, +m: Nat, a1: Word(n), b1: Word(m), a2: Word(n), b2: Word(m)) ->
  {Word.and(Nat.add(n, m), Sd.Word.cat(n, m, a1, b1), Sd.Word.cat(n, m, a2, b2))
    == Sd.Word.cat(n, m, Word.and(n, a1, a2), Word.and(m, b1, b2)) : Word(Nat.add(n, m))}:
  match n a1 a2:
    case 0n WNil{} WNil{}:
      {==}
    case 1n+p WCon{+x1, t1} WCon{+x2, t2}:
      Equal.cong(Word(Nat.add(p, m)), Word(1n+Nat.add(p, m)),
        w => WCon{Bool.and(x1, x2), w},
        Word.and(Nat.add(p, m), Sd.Word.cat(p, m, t1, b1), Sd.Word.cat(p, m, t2, b2)),
        Sd.Word.cat(p, m, Word.and(p, t1, t2), Word.and(m, b1, b2)),
        BirP.word_and_cat(p, m, t1, b1, t2, b2))

def BirP.word_and_zero(n: Nat, w: Word(n)) ->
  {Word.and(n, w, Word.zero(n)) == Word.zero(n) : Word(n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{False{}, t}:
      Equal.cong(Word(p), Word(1n+p), r => WCon{False{}, r}, Word.and(p, t, Word.zero(p)), Word.zero(p), BirP.word_and_zero(p, t))
    case 1n+p WCon{True{}, t}:
      Equal.cong(Word(p), Word(1n+p), r => WCon{False{}, r}, Word.and(p, t, Word.zero(p)), Word.zero(p), BirP.word_and_zero(p, t))

def BirP.word_ones(n: Nat) -> Word(n):
  match n:
    case 0n:
      WNil{}
    case 1n+p:
      WCon{True{}, BirP.word_ones(p)}

def BirP.word_and_ones(n: Nat, w: Word(n)) ->
  {Word.and(n, w, BirP.word_ones(n)) == w : Word(n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{False{}, t}:
      Equal.cong(Word(p), Word(1n+p), r => WCon{False{}, r}, Word.and(p, t, BirP.word_ones(p)), t, BirP.word_and_ones(p, t))
    case 1n+p WCon{True{}, t}:
      Equal.cong(Word(p), Word(1n+p), r => WCon{True{}, r}, Word.and(p, t, BirP.word_ones(p)), t, BirP.word_and_ones(p, t))

# Proves that masking a 64-bit header (lo16 ++ mid16 ++ rc32) with
# 0xffffffff_0000ffff yields EXACTLY (lo16 ++ 0_16 ++ rc32) — zeroing kind &
# flags while preserving arity (low 16 bits) and rc (high 32 bits)!
def BirP.reuse_mask_exact(+lo16: Word(16n), +mid16: Word(16n), +rc32: Word(32n)) ->
  {Word.and(64n,
      Sd.Word.cat(32n, 32n, Sd.Word.cat(16n, 16n, lo16, mid16), rc32),
      Sd.Word.cat(32n, 32n, Sd.Word.cat(16n, 16n, BirP.word_ones(16n), Word.zero(16n)), BirP.word_ones(32n)))
    == Sd.Word.cat(32n, 32n, Sd.Word.cat(16n, 16n, lo16, Word.zero(16n)), rc32) : Word(64n)}:
  Equal.trans(Word(64n),
    Word.and(64n,
      Sd.Word.cat(32n, 32n, Sd.Word.cat(16n, 16n, lo16, mid16), rc32),
      Sd.Word.cat(32n, 32n, Sd.Word.cat(16n, 16n, BirP.word_ones(16n), Word.zero(16n)), BirP.word_ones(32n))),
    Sd.Word.cat(32n, 32n,
      Word.and(32n, Sd.Word.cat(16n, 16n, lo16, mid16), Sd.Word.cat(16n, 16n, BirP.word_ones(16n), Word.zero(16n))),
      Word.and(32n, rc32, BirP.word_ones(32n))),
    Sd.Word.cat(32n, 32n, Sd.Word.cat(16n, 16n, lo16, Word.zero(16n)), rc32),
    BirP.word_and_cat(32n, 32n, Sd.Word.cat(16n, 16n, lo16, mid16), rc32,
      Sd.Word.cat(16n, 16n, BirP.word_ones(16n), Word.zero(16n)), BirP.word_ones(32n)),
    (%Equal.sym(Word(32n), Word.and(32n, rc32, BirP.word_ones(32n)), rc32, BirP.word_and_ones(32n, rc32)) :
      {Sd.Word.cat(32n, 32n,
          Word.and(32n, Sd.Word.cat(16n, 16n, lo16, mid16), Sd.Word.cat(16n, 16n, BirP.word_ones(16n), Word.zero(16n))),
          _) == Sd.Word.cat(32n, 32n, Sd.Word.cat(16n, 16n, lo16, Word.zero(16n)), rc32) : Word(64n)};
      Equal.cong(Word(32n), Word(64n), w => Sd.Word.cat(32n, 32n, w, rc32),
        Word.and(32n, Sd.Word.cat(16n, 16n, lo16, mid16), Sd.Word.cat(16n, 16n, BirP.word_ones(16n), Word.zero(16n))),
        Sd.Word.cat(16n, 16n, lo16, Word.zero(16n)),
        Equal.trans(Word(32n),
          Word.and(32n, Sd.Word.cat(16n, 16n, lo16, mid16), Sd.Word.cat(16n, 16n, BirP.word_ones(16n), Word.zero(16n))),
          Sd.Word.cat(16n, 16n, Word.and(16n, lo16, BirP.word_ones(16n)), Word.and(16n, mid16, Word.zero(16n))),
          Sd.Word.cat(16n, 16n, lo16, Word.zero(16n)),
          BirP.word_and_cat(16n, 16n, lo16, mid16, BirP.word_ones(16n), Word.zero(16n)),
          (%Equal.sym(Word(16n), Word.and(16n, lo16, BirP.word_ones(16n)), lo16, BirP.word_and_ones(16n, lo16)) :
            {Sd.Word.cat(16n, 16n, _, Word.and(16n, mid16, Word.zero(16n))) == Sd.Word.cat(16n, 16n, lo16, Word.zero(16n)) : Word(32n)};
            Equal.cong(Word(16n), Word(32n), u => Sd.Word.cat(16n, 16n, lo16, u),
              Word.and(16n, mid16, Word.zero(16n)), Word.zero(16n), BirP.word_and_zero(16n, mid16)))))))

# 4. Little-Endian Load-After-Store Round-Trip (load64/store64 & load32/store32)
# ------------------------------------------------------------------------------

def BirP.word_cat_low_high(n: Nat, +m: Nat, w: Word(Nat.add(n, m))) ->
  {Sd.Word.cat(n, m, Sd.Word.low(n, m, w), Sd.Word.high(n, m, w)) == w : Word(Nat.add(n, m))}:
  match n w:
    case 0n w0:
      {==}
    case 1n+p WCon{+b, t}:
      Equal.cong(Word(Nat.add(p, m)), Word(1n+Nat.add(p, m)), r => WCon{b, r},
        Sd.Word.cat(p, m, Sd.Word.low(p, m, t), Sd.Word.high(p, m, t)), t,
        BirP.word_cat_low_high(p, m, t))

def BirP.lt_ne(a: Nat, b: Nat, h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_eq(b, a) == False{} : Bool}:
  match a b:
    case 0n 0n:
      Empty.absurd({True{} == False{} : Bool}, (%Equal.sym(Bool, False{}, True{}, h) : BirP.bool_ty(_); Unit{}))
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      Empty.absurd({False{} == False{} : Bool}, (%Equal.sym(Bool, False{}, True{}, h) : BirP.bool_ty(_); Unit{}))
    case 1n+p 1n+q:
      BirP.lt_ne(p, q, h)

def BirP.lt_step(a: Nat, b: Nat, h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_lt(a, 1n+b) == True{} : Bool}:
  match a b:
    case 0n _:
      {==}
    case 1n+p 0n:
      Empty.absurd({Nat.is_lt(p, 0n) == True{} : Bool}, (%Equal.sym(Bool, False{}, True{}, h) : BirP.bool_ty(_); Unit{}))
    case 1n+p 1n+q:
      BirP.lt_step(p, q, h)

def BirP.lt_succ_self(a: Nat) -> {Nat.is_lt(a, 1n+a) == True{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      BirP.lt_succ_self(p)

def BirP.dup_eq(-A: Type, -a: A, -b: A, h: {a == b : A}, -R: Type) -> ({a == b : A} -> {a == b : A} -> R) -> R:
  %h : ({a == _ : A} -> {a == _ : A} -> R) -> R
  k => k({==}, {==})

# Writing bytes at addresses >= start leaves any strictly smaller address c untouched
def BirP.byte_get_store_lt(n: Nat, +mem: List<&2, Word(8n)>, +start: Nat, +c: Nat, +w: Word(Nat.mul(n, 8n))) ->
  {Nat.is_lt(c, start) == True{} : Bool} ->
  {Sm.Sem.byte_get(Sm.Sem.store_le(n, mem, start, w), c) == Sm.Sem.byte_get(mem, c) : Word(8n)}:
  match n w:
    case 0n _:
      _ => {==}
    case 1n+(+p) w0:
      hlt =>
        BirP.dup_eq(Bool, Nat.is_lt(c, start), True{}, hlt,
          {Sm.Sem.byte_get(Sm.Sem.store_le(1n+p, mem, start, w0), c) == Sm.Sem.byte_get(mem, c) : Word(8n)})(
          hlt1 => hlt2 =>
            +lo = Sd.Word.low(8n, Nat.mul(p, 8n), w0)
            +hi = Sd.Word.high(8n, Nat.mul(p, 8n), w0)
            Equal.trans(Word(8n),
              Sm.Sem.byte_get(Sm.Sem.store_le(p, Sm.Sem.byte_set(mem, start, lo), 1n+start, hi), c),
              Sm.Sem.byte_get(Sm.Sem.byte_set(mem, start, lo), c),
              Sm.Sem.byte_get(mem, c),
              BirP.byte_get_store_lt(p, Sm.Sem.byte_set(mem, start, lo), 1n+start, c, hi)(BirP.lt_step(c, start, hlt1)),
              BirP.byte_get_set_other(mem, start, c, lo)(BirP.lt_ne(c, start, hlt2))))

# Exact n-byte little-endian load-after-store round-trip
def BirP.load_store_le(n: Nat, +mem: List<&2, Word(8n)>, +addr: Nat, +w: Word(Nat.mul(n, 8n))) ->
  {Sm.Sem.load_le(n, Sm.Sem.store_le(n, mem, addr, w), addr) == w : Word(Nat.mul(n, 8n))}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+(+p) w0:
      +lo = Sd.Word.low(8n, Nat.mul(p, 8n), w0)
      +hi = Sd.Word.high(8n, Nat.mul(p, 8n), w0)
      +m1 = Sm.Sem.byte_set(mem, addr, lo)
      %Equal.sym(Word(8n), Sm.Sem.byte_get(Sm.Sem.store_le(p, m1, 1n+addr, hi), addr), lo,
        Equal.trans(Word(8n),
          Sm.Sem.byte_get(Sm.Sem.store_le(p, m1, 1n+addr, hi), addr),
          Sm.Sem.byte_get(m1, addr),
          lo,
          BirP.byte_get_store_lt(p, m1, 1n+addr, addr, hi)(BirP.lt_succ_self(addr)),
          BirP.byte_get_set_same(mem, addr, lo))) :
        {Sd.Word.cat(8n, Nat.mul(p, 8n), _, Sm.Sem.load_le(p, Sm.Sem.store_le(p, m1, 1n+addr, hi), 1n+addr)) == w0 : Word(Nat.add(8n, Nat.mul(p, 8n)))}
      %Equal.sym(Word(Nat.mul(p, 8n)), Sm.Sem.load_le(p, Sm.Sem.store_le(p, m1, 1n+addr, hi), 1n+addr), hi,
        BirP.load_store_le(p, m1, 1n+addr, hi)) :
        {Sd.Word.cat(8n, Nat.mul(p, 8n), lo, _) == w0 : Word(Nat.add(8n, Nat.mul(p, 8n)))}
      BirP.word_cat_low_high(8n, Nat.mul(p, 8n), w0)

# Exact 64-bit load64-after-store64 round-trip
def BirP.load64_store64_same(mem: List<&2, Word(8n)>, +addr: Nat, +v: Word(64n)) ->
  {Sm.Sem.load64(Sm.Sem.store64(mem, addr, v), addr) == v : Word(64n)}:
  BirP.load_store_le(8n, mem, addr, v)
