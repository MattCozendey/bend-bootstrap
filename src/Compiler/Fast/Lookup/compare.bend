import Base
import ../../Machine/shared.bend as K
import ../../../Shared/shared.bend as S
import ../../../Wasm/impl.bend as W
import ../../Cir/simulation_memory_bytes.bend as Y
import ../../Cir/simulation_numbers.bend as Z
import ../../Cir/simulation_relation.bend as Q
import ../../Cir/simulation_steps.bend as T
import ../../Cir/simulation_start_memory.bend as B
import ../../Cir/simulation_write_frame.bend as F
import ../../need_big.bend as N
import ../Packed/impl.bend as P
import ../Packed/proof.bend as PP
import ../Retrieval/spec.bend as R

# One successful i32.load comparison must cover all four bytes.
def octets(+v: U32) -> List<&2, Word(8n)>:
  [S.Byte.from_u32(v), S.Byte.from_u32(U32.shrn(v, 8n)),
    S.Byte.from_u32(U32.shrn(v, 16n)), S.Byte.from_u32(U32.shrn(v, 24n))]

def unpack(+a: Word(8n), +b: Word(8n), +c: Word(8n), +d: Word(8n)) ->
  {octets(Y.V4(a, b, c, d)) == [a, b, c, d] : List<&2, Word(8n)>}:
  match a b c d:
    case WCon{+v0, WCon{+v1, WCon{+v2, WCon{+v3, WCon{+v4, WCon{+v5, WCon{+v6, WCon{+v7, WNil{}}}}}}}}} WCon{+v8, WCon{+v9, WCon{+v10, WCon{+v11, WCon{+v12, WCon{+v13, WCon{+v14, WCon{+v15, WNil{}}}}}}}}} WCon{+v16, WCon{+v17, WCon{+v18, WCon{+v19, WCon{+v20, WCon{+v21, WCon{+v22, WCon{+v23, WNil{}}}}}}}}} WCon{+v24, WCon{+v25, WCon{+v26, WCon{+v27, WCon{+v28, WCon{+v29, WCon{+v30, WCon{+v31, WNil{}}}}}}}}}:
      +x : U32 = U32{WCon{v0, WCon{v1, WCon{v2, WCon{v3, WCon{v4, WCon{v5, WCon{v6, WCon{v7, WCon{v8, WCon{v9, WCon{v10, WCon{v11, WCon{v12, WCon{v13, WCon{v14, WCon{v15, WCon{v16, WCon{v17, WCon{v18, WCon{v19, WCon{v20, WCon{v21, WCon{v22, WCon{v23, WCon{v24, WCon{v25, WCon{v26, WCon{v27, WCon{v28, WCon{v29, WCon{v30, WCon{v31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}
      Equal.cong(U32, List<&2, Word(8n)>, v => octets(v), Y.recomp(x), x, Y.recomp.u32(x))

def addr(+i: Nat, +a: U32) -> {U32.add(a, U32.from_nat(i)) == Z.incn(i, a) : U32}:
  Equal.trans(U32, U32.add(a, U32.from_nat(i)), U32.add(U32.from_nat(i), a), Z.incn(i, a),
    U32.add_comm(a, U32.from_nat(i)), Equal.sym(U32, Z.incn(i, a), U32.add(U32.from_nat(i), a), Z.incn.add(i, a)))

def load(+m: W.Wasm.Bytes, +a: U32) ->
  {octets(P.load(m, a)) == Q.RB(4n, m, a) : List<&2, Word(8n)>}:
  %Equal.sym(U32, P.load(m, a), Y.V32(m, a), PP.value(m, a)) : {octets(_) == Q.RB(4n, m, a) : List<&2, Word(8n)>}
  %addr(1n, a) : {octets(Y.V32(m, a)) == [Y.R8(m, a), Y.R8(m, _), Y.R8(m, Z.incn(2n, a)), Y.R8(m, Z.incn(3n, a))] : List<&2, Word(8n)>}
  %addr(2n, a) : {octets(Y.V32(m, a)) == [Y.R8(m, a), Y.R8(m, U32.add(a, 1)), Y.R8(m, _), Y.R8(m, Z.incn(3n, a))] : List<&2, Word(8n)>}
  %addr(3n, a) : {octets(Y.V32(m, a)) == [Y.R8(m, a), Y.R8(m, U32.add(a, 1)), Y.R8(m, U32.add(a, 2)), Y.R8(m, _)] : List<&2, Word(8n)>}
  unpack(Y.R8(m, a), Y.R8(m, U32.add(a, 1)), Y.R8(m, U32.add(a, 2)), Y.R8(m, U32.add(a, 3)))

def low(+x: Word(8n)) -> {S.Byte.from_u32(S.Byte.to_u32(x)) == x : Word(8n)}:
  match x:
    case WCon{v0, WCon{v1, WCon{v2, WCon{v3, WCon{v4, WCon{v5, WCon{v6, WCon{v7, WNil{}}}}}}}}}: {==}

def eq(+x: U32, +y: U32, h: {U32.is_ne(x, y) == False{} : Bool}) -> {x == y : U32}:
  +t = U32.is_eq(x, y)
  Y.U32.eq(x, y, K.bool.case(t, {t == True{} : Bool}, e => e,
    e => Empty.absurd({t == True{} : Bool}, N.true_ne_false((%e : {Bool.not(_) == False{} : Bool}; h)))))

def byte(+m: W.Wasm.Bytes, +a: U32, +b: U32) -> Data:
  {U32.is_ne(S.Byte.to_u32(Y.R8(m, a)), S.Byte.to_u32(Y.R8(m, b))) == False{} : Bool}

def word(+m: W.Wasm.Bytes, +a: U32, +b: U32) -> Data:
  {U32.is_ne(P.load(m, a), P.load(m, b)) == False{} : Bool}

def same_byte(+m: W.Wasm.Bytes, +a: U32, +b: U32, h: byte(m, a, b)) ->
  {Y.R8(m, a) == Y.R8(m, b) : Word(8n)}:
  +x = Y.R8(m, a)
  +y = Y.R8(m, b)
  %low(x) : {_ == y : Word(8n)}
  %low(y) : {S.Byte.from_u32(S.Byte.to_u32(x)) == _ : Word(8n)}
  Equal.cong(U32, Word(8n), v => S.Byte.from_u32(v), S.Byte.to_u32(x), S.Byte.to_u32(y),
    eq(S.Byte.to_u32(x), S.Byte.to_u32(y), h))

def same_word(+m: W.Wasm.Bytes, +a: U32, +b: U32, h: word(m, a, b)) ->
  {Q.RB(4n, m, a) == Q.RB(4n, m, b) : List<&2, Word(8n)>}:
  %load(m, a) : {_ == Q.RB(4n, m, b) : List<&2, Word(8n)>}
  %load(m, b) : {octets(P.load(m, a)) == _ : List<&2, Word(8n)>}
  Equal.cong(U32, List<&2, Word(8n)>, v => octets(v), P.load(m, a), P.load(m, b), eq(P.load(m, a), P.load(m, b), h))

# Keys shorter than one word use unsigned byte loads. Longer keys
# compare consecutive whole words then one overlapping final word.
def tiny(n: Nat, +m: W.Wasm.Bytes, +a: U32, +b: U32) -> Data:
  match n:
    case 0n: Unit
    case 1n+k: T.P2(byte(m, a, b), tiny(k, m, U32.inc(a), U32.inc(b)))

def blocks(n: Nat, +m: W.Wasm.Bytes, +a: U32, +b: U32) -> Data:
  match n:
    case 0n: word(m, a, b)
    case 1n: T.P2(word(m, a, b), word(m, U32.add(a, 1), U32.add(b, 1)))
    case 2n: T.P2(word(m, a, b), word(m, U32.add(a, 2), U32.add(b, 2)))
    case 3n: T.P2(word(m, a, b), word(m, U32.add(a, 3), U32.add(b, 3)))
    case 4n+k: T.P2(word(m, a, b), blocks(k, m, U32.add(a, 4), U32.add(b, 4)))

def covered(n: Nat, m: W.Wasm.Bytes, a: U32, b: U32) -> Data:
  match n:
    case 0n: Unit
    case 1n: tiny(1n, m, a, b)
    case 2n: tiny(2n, m, a, b)
    case 3n: tiny(3n, m, a, b)
    case 4n+k: blocks(k, m, a, b)

def tiny_ok(+n: Nat, +m: W.Wasm.Bytes, +a: U32, +b: U32, h: tiny(n, m, a, b)) ->
  {Q.RB(n, m, a) == Q.RB(n, m, b) : List<&2, Word(8n)>}:
  match n:
    case 0n: {==}
    case 1n++k:
      (hd, tail) = h
      B.cons.cong(Word(8n), Y.R8(m, a), Y.R8(m, b), Q.RB(k, m, U32.inc(a)), Q.RB(k, m, U32.inc(b)),
        same_byte(m, a, b, hd), tiny_ok(k, m, U32.inc(a), U32.inc(b), tail))

def blocks_ok(+n: Nat, +m: W.Wasm.Bytes, +a: U32, +b: U32, h: blocks(n, m, a, b)) ->
  {Q.RB(4n+n, m, a) == Q.RB(4n+n, m, b) : List<&2, Word(8n)>}:
  match n:
    case 0n: same_word(m, a, b, h)
    case 1n:
      (first, tail) = h
      +rest = same_word(m, U32.add(a, 1), U32.add(b, 1), tail)
      +more : {Q.RB(4n, m, Z.incn(1n, a)) == Q.RB(4n, m, Z.incn(1n, b)) : List<&2, Word(8n)>} = (%addr(1n, a) : {Q.RB(4n, m, _) == Q.RB(4n, m, Z.incn(1n, b)) : List<&2, Word(8n)>}
        %addr(1n, b) : {Q.RB(4n, m, U32.add(a, 1)) == Q.RB(4n, m, _) : List<&2, Word(8n)>}
        rest)
      +p = Q.RB(4n, m, Z.incn(1n, a))
      +q = Q.RB(4n, m, Z.incn(1n, b))
      %more : {Q.RB(5n, m, a) == List.append(&2, Word(8n), Q.RB(1n, m, b), _) : List<&2, Word(8n)>}
      Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, xs => List.append(&2, Word(8n), List.take(&2, Word(8n), xs, 1n), p),
        Q.RB(4n, m, a), Q.RB(4n, m, b), same_word(m, a, b, first))
    case 2n:
      (first, tail) = h
      +rest = same_word(m, U32.add(a, 2), U32.add(b, 2), tail)
      +more : {Q.RB(4n, m, Z.incn(2n, a)) == Q.RB(4n, m, Z.incn(2n, b)) : List<&2, Word(8n)>} = (%addr(2n, a) : {Q.RB(4n, m, _) == Q.RB(4n, m, Z.incn(2n, b)) : List<&2, Word(8n)>}
        %addr(2n, b) : {Q.RB(4n, m, U32.add(a, 2)) == Q.RB(4n, m, _) : List<&2, Word(8n)>}
        rest)
      +p = Q.RB(4n, m, Z.incn(2n, a))
      +q = Q.RB(4n, m, Z.incn(2n, b))
      %more : {Q.RB(6n, m, a) == List.append(&2, Word(8n), Q.RB(2n, m, b), _) : List<&2, Word(8n)>}
      Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, xs => List.append(&2, Word(8n), List.take(&2, Word(8n), xs, 2n), p),
        Q.RB(4n, m, a), Q.RB(4n, m, b), same_word(m, a, b, first))
    case 3n:
      (first, tail) = h
      +rest = same_word(m, U32.add(a, 3), U32.add(b, 3), tail)
      +more : {Q.RB(4n, m, Z.incn(3n, a)) == Q.RB(4n, m, Z.incn(3n, b)) : List<&2, Word(8n)>} = (%addr(3n, a) : {Q.RB(4n, m, _) == Q.RB(4n, m, Z.incn(3n, b)) : List<&2, Word(8n)>}
        %addr(3n, b) : {Q.RB(4n, m, U32.add(a, 3)) == Q.RB(4n, m, _) : List<&2, Word(8n)>}
        rest)
      +p = Q.RB(4n, m, Z.incn(3n, a))
      +q = Q.RB(4n, m, Z.incn(3n, b))
      %more : {Q.RB(7n, m, a) == List.append(&2, Word(8n), Q.RB(3n, m, b), _) : List<&2, Word(8n)>}
      Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, xs => List.append(&2, Word(8n), List.take(&2, Word(8n), xs, 3n), p),
        Q.RB(4n, m, a), Q.RB(4n, m, b), same_word(m, a, b, first))
    case 4n++k:
      (first, tail) = h
      +rest = blocks_ok(k, m, U32.add(a, 4), U32.add(b, 4), tail)
      +more : {Q.RB(4n+k, m, Z.incn(4n, a)) == Q.RB(4n+k, m, Z.incn(4n, b)) : List<&2, Word(8n)>} = (%addr(4n, a) : {Q.RB(4n+k, m, _) == Q.RB(4n+k, m, Z.incn(4n, b)) : List<&2, Word(8n)>}
        %addr(4n, b) : {Q.RB(4n+k, m, U32.add(a, 4)) == Q.RB(4n+k, m, _) : List<&2, Word(8n)>}
        rest)
      +p = Q.RB(4n+k, m, Z.incn(4n, a))
      +q = Q.RB(4n+k, m, Z.incn(4n, b))
      %more : {Q.RB(8n+k, m, a) == List.append(&2, Word(8n), Q.RB(4n, m, b), _) : List<&2, Word(8n)>}
      Equal.cong(List<&2, Word(8n)>, List<&2, Word(8n)>, xs => List.append(&2, Word(8n), xs, p),
        Q.RB(4n, m, a), Q.RB(4n, m, b), same_word(m, a, b, first))

def compare(+n: Nat, +m: W.Wasm.Bytes, +a: U32, +b: U32, h: covered(n, m, a, b)) ->
  {Q.RB(n, m, a) == Q.RB(n, m, b) : List<&2, Word(8n)>}:
  match n:
    case 0n: {==}
    case 1n: tiny_ok(1n, m, a, b, h)
    case 2n: tiny_ok(2n, m, a, b, h)
    case 3n: tiny_ok(3n, m, a, b, h)
    case 4n+k: blocks_ok(k, m, a, b, h)

# Materializing the query in the caller's separate scratch span
# cannot change the name stored in the immutable spelling arena.
def intact(+n: Nat, +m: W.Wasm.Bytes, +a: U32, +k: List<&2, Word(8n)>, +s: U32,
  +w: Nat, +hw: {w == Z.H.W(32n) : Nat},
  +before: N.Le(Nat.add(n, U32.to_nat(a)), U32.to_nat(s)),
  +fits: N.Le(1n+Nat.add(List.length(&2, Word(8n), k), U32.to_nat(s)), w)) ->
  {Q.RB(n, W.Wasm.write.bytes(k, s, m), a) == Q.RB(n, m, a) : List<&2, Word(8n)>}:
  match n:
    case 0n: {==}
    case 1n++t:
      +x = U32.to_nat(a)
      +y = U32.to_nat(s)
      +v = W.Wasm.write.bytes(k, s, m)
      +q = List.length(&2, Word(8n), k)
      +small = N.le_trans(1n+x, 1n+Nat.add(t, x), y, N.le_add_l(t, x), before)
      +limit = N.le_trans(2n+x, 1n+y, w, small,
        N.le_trans(1n+y, 1n+Nat.add(q, y), w, N.le_add_l(q, y), fits))
      +inc = B.inc.eq(a, x, {==}, w, hw, limit)
      +tail = N.le_rw_l(1n+Nat.add(t, x), Nat.add(t, U32.to_nat(U32.inc(a))), y,
        Equal.sym(Nat, Nat.add(t, U32.to_nat(U32.inc(a))), 1n+Nat.add(t, x),
          Equal.trans(Nat, Nat.add(t, U32.to_nat(U32.inc(a))), Nat.add(t, 1n+x), 1n+Nat.add(t, x),
            Equal.cong(Nat, Nat, u => Nat.add(t, u), U32.to_nat(U32.inc(a)), 1n+x, inc), N.add_succ_r(t, x))), before)
      B.cons.cong(Word(8n), Y.R8(v, a), Y.R8(m, a), Q.RB(t, v, U32.inc(a)), Q.RB(t, m, U32.inc(a)),
        B.r8.wb(k, s, m, a, y, {==}, w, hw, small, fits), intact(t, m, U32.inc(a), k, s, w, hw, tail, fits))

def spelling(+im: R.Epoch, +id: U32, +k: List<&2, Word(8n)>, +s: U32,
  +w: Nat, +hw: {w == Z.H.W(32n) : Nat},
  len: {U32.to_nat(R.cell(im, 3, id)) == List.length(&2, Word(8n), k) : Nat},
  before: N.Le(Nat.add(List.length(&2, Word(8n), k), U32.to_nat(R.cell(im, 2, id))), U32.to_nat(s)),
  +fits: N.Le(1n+Nat.add(List.length(&2, Word(8n), k), U32.to_nat(s)), w),
  h: covered(List.length(&2, Word(8n), k), W.Wasm.write.bytes(k, s, R.bytes(im)), s, R.cell(im, 2, id))) ->
  {R.spelling(im, id) == k : List<&2, Word(8n)>}:
  +a = R.cell(im, 2, id)
  +n = List.length(&2, Word(8n), k)
  +m = R.bytes(im)
  +v = W.Wasm.write.bytes(k, s, m)
  +t = U32.to_nat(R.cell(im, 3, id))
  %Equal.sym(Nat, t, n, len) : {W.Wasm.read.bytes(_, m, a) == k : List<&2, Word(8n)>}
  %Equal.sym(List<&2, Word(8n)>, W.Wasm.read.bytes(n, m, a), Q.RB(n, m, a), F.rb.read(n, m, a)) :
    {_ == k : List<&2, Word(8n)>}
  %intact(n, m, a, k, s, w, hw, before, fits) : {_ == k : List<&2, Word(8n)>}
  %compare(n, v, s, a, h) : {_ == k : List<&2, Word(8n)>}
  B.rb.wb(k, s, m, U32.to_nat(s), {==}, w, hw, fits)
