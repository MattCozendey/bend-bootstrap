# compiler: numbers of the simulation
# ===================================
#
# U32.from_nat after U32.to_nat is the identity (from.to); inc^j(c), the
# address j bytes after c, is from_nat(j) + c (incn.add); the sum of two
# from_nat is the from_nat of the sum (add.from). The comparisons of U32s
# say how their numbers compare (le.of, lt.of, nz.of).

import Base
import ../../Wasm/i32/impl.bend as Wa
import ../need_big.bend as N
import ../img_small.bend as G
import ./simulation_memory_bytes.bend as Y
import ./instrs_round_trip.bend as I

# Word arithmetic kit
# -------------------

def H.bn(b: Bool) -> Nat:
  match b:
    case False{}:
      0n
    case True{}:
      1n

def H.W(n: Nat) -> Nat:
  N.D(n, H.bn(True{}))

def H.carry(a: Bool, +b: Bool, +c: Bool) -> Bool:
  match a:
    case False{}:
      Bool.and(b, c)
    case True{}:
      Bool.or(b, c)

def H.cout(n: Nat, a: Word(n), b: Word(n), c: Bool) -> Bool:
  match n:
    case 0n:
      c
    case 1n+p:
      match a b:
        case WCon{ab, at} WCon{bb, bt}:
          H.cout(p, at, bt, H.carry(ab, bb, c))

def H.dd(+x: Nat, +y: Nat) -> {Nat.add(Nat.double(x), Nat.double(y)) == Nat.double(Nat.add(x, y)) : Nat}:
  Equal.sym(Nat, Nat.double(Nat.add(x, y)), Nat.add(Nat.double(x), Nat.double(y)), N.double_add(x, y))

def H.add_bit(+x: Nat, b: Bool, +y: Nat) -> {Nat.add(x, Nat.add(H.bn(b), y)) == Nat.add(H.bn(b), Nat.add(x, y)) : Nat}:
  match b:
    case False{}:
      {==}
    case True{}:
      N.add_succ_r(x, y)

def H.adc.l(+s: Bool, +S: Nat, +Dp: Nat, +k: Bool, +A: Nat, +B: Nat,
  ih: {Nat.add(S, Dp) == Nat.add(H.bn(k), Nat.add(A, B)) : Nat}) ->
  {Nat.add(H.bn(s), Nat.add(Nat.double(S), Nat.double(Dp))) == Nat.add(H.bn(s), Nat.double(Nat.add(H.bn(k), Nat.add(A, B)))) : Nat}:
  %ih : {Nat.add(H.bn(s), Nat.add(Nat.double(S), Nat.double(Dp))) == Nat.add(H.bn(s), Nat.double(_)) : Nat}
  Equal.cong(Nat, Nat, z => Nat.add(H.bn(s), z), Nat.add(Nat.double(S), Nat.double(Dp)), Nat.double(Nat.add(S, Dp)), H.dd(S, Dp))

def H.adc.r(+c: Bool, +ab: Bool, +bb: Bool, +A: Nat, +B: Nat) ->
  {Nat.add(H.bn(c), Nat.add(H.bn(ab), Nat.add(Nat.double(A), Nat.add(H.bn(bb), Nat.double(B))))) ==
    Nat.add(H.bn(c), Nat.add(H.bn(ab), Nat.add(H.bn(bb), Nat.double(Nat.add(A, B))))) : Nat}:
  %H.dd(A, B) : {Nat.add(H.bn(c), Nat.add(H.bn(ab), Nat.add(Nat.double(A), Nat.add(H.bn(bb), Nat.double(B))))) ==
    Nat.add(H.bn(c), Nat.add(H.bn(ab), Nat.add(H.bn(bb), _))) : Nat}
  Equal.cong(Nat, Nat, z => Nat.add(H.bn(c), Nat.add(H.bn(ab), z)),
    Nat.add(Nat.double(A), Nat.add(H.bn(bb), Nat.double(B))), Nat.add(H.bn(bb), Nat.add(Nat.double(A), Nat.double(B))),
    H.add_bit(Nat.double(A), bb, Nat.double(B)))

def H.adc.fin(+s: Bool, +k: Bool, +c: Bool, +ab: Bool, +bb: Bool, +S: Nat, +Dp: Nat, +A: Nat, +B: Nat,
  ih: {Nat.add(S, Dp) == Nat.add(H.bn(k), Nat.add(A, B)) : Nat},
  mid: {Nat.add(H.bn(s), Nat.double(Nat.add(H.bn(k), Nat.add(A, B)))) ==
    Nat.add(H.bn(c), Nat.add(H.bn(ab), Nat.add(H.bn(bb), Nat.double(Nat.add(A, B))))) : Nat}) ->
  {Nat.add(H.bn(s), Nat.add(Nat.double(S), Nat.double(Dp))) ==
    Nat.add(H.bn(c), Nat.add(H.bn(ab), Nat.add(Nat.double(A), Nat.add(H.bn(bb), Nat.double(B))))) : Nat}:
  Equal.trans(Nat, Nat.add(H.bn(s), Nat.add(Nat.double(S), Nat.double(Dp))),
    Nat.add(H.bn(s), Nat.double(Nat.add(H.bn(k), Nat.add(A, B)))),
    Nat.add(H.bn(c), Nat.add(H.bn(ab), Nat.add(Nat.double(A), Nat.add(H.bn(bb), Nat.double(B))))),
    H.adc.l(s, S, Dp, k, A, B, ih),
    Equal.trans(Nat, Nat.add(H.bn(s), Nat.double(Nat.add(H.bn(k), Nat.add(A, B)))),
      Nat.add(H.bn(c), Nat.add(H.bn(ab), Nat.add(H.bn(bb), Nat.double(Nat.add(A, B))))),
      Nat.add(H.bn(c), Nat.add(H.bn(ab), Nat.add(Nat.double(A), Nat.add(H.bn(bb), Nat.double(B))))),
      mid, Equal.sym(Nat, Nat.add(H.bn(c), Nat.add(H.bn(ab), Nat.add(Nat.double(A), Nat.add(H.bn(bb), Nat.double(B))))),
        Nat.add(H.bn(c), Nat.add(H.bn(ab), Nat.add(H.bn(bb), Nat.double(Nat.add(A, B))))), H.adc.r(c, ab, bb, A, B))))

def H.adc(+n: Nat, +a: Word(n), +b: Word(n), +c: Bool) ->
  {Nat.add(Word.to_nat(n, Word.adc(n, a, b, False{}, c)), N.D(n, H.bn(H.cout(n, a, b, c)))) ==
    Nat.add(H.bn(c), Nat.add(Word.to_nat(n, a), Word.to_nat(n, b))) : Nat}:
  match n:
    case 0n:
      match c:
        case False{}:
          {==}
        case True{}:
          {==}
    case 1n+p:
      match a b c:
        case WCon{False{}, +at} WCon{False{}, +bt} False{}:
          H.adc.fin(False{}, False{}, False{}, False{}, False{}, Word.to_nat(p, Word.adc(p, at, bt, False{}, False{})),
            N.D(p, H.bn(H.cout(p, at, bt, False{}))), Word.to_nat(p, at), Word.to_nat(p, bt), H.adc(p, at, bt, False{}), {==})
        case WCon{False{}, +at} WCon{False{}, +bt} True{}:
          H.adc.fin(True{}, False{}, True{}, False{}, False{}, Word.to_nat(p, Word.adc(p, at, bt, False{}, False{})),
            N.D(p, H.bn(H.cout(p, at, bt, False{}))), Word.to_nat(p, at), Word.to_nat(p, bt), H.adc(p, at, bt, False{}), {==})
        case WCon{False{}, +at} WCon{True{}, +bt} False{}:
          H.adc.fin(True{}, False{}, False{}, False{}, True{}, Word.to_nat(p, Word.adc(p, at, bt, False{}, False{})),
            N.D(p, H.bn(H.cout(p, at, bt, False{}))), Word.to_nat(p, at), Word.to_nat(p, bt), H.adc(p, at, bt, False{}), {==})
        case WCon{False{}, +at} WCon{True{}, +bt} True{}:
          H.adc.fin(False{}, True{}, True{}, False{}, True{}, Word.to_nat(p, Word.adc(p, at, bt, False{}, True{})),
            N.D(p, H.bn(H.cout(p, at, bt, True{}))), Word.to_nat(p, at), Word.to_nat(p, bt), H.adc(p, at, bt, True{}), {==})
        case WCon{True{}, +at} WCon{False{}, +bt} False{}:
          H.adc.fin(True{}, False{}, False{}, True{}, False{}, Word.to_nat(p, Word.adc(p, at, bt, False{}, False{})),
            N.D(p, H.bn(H.cout(p, at, bt, False{}))), Word.to_nat(p, at), Word.to_nat(p, bt), H.adc(p, at, bt, False{}), {==})
        case WCon{True{}, +at} WCon{False{}, +bt} True{}:
          H.adc.fin(False{}, True{}, True{}, True{}, False{}, Word.to_nat(p, Word.adc(p, at, bt, False{}, True{})),
            N.D(p, H.bn(H.cout(p, at, bt, True{}))), Word.to_nat(p, at), Word.to_nat(p, bt), H.adc(p, at, bt, True{}), {==})
        case WCon{True{}, +at} WCon{True{}, +bt} False{}:
          H.adc.fin(False{}, True{}, False{}, True{}, True{}, Word.to_nat(p, Word.adc(p, at, bt, False{}, True{})),
            N.D(p, H.bn(H.cout(p, at, bt, True{}))), Word.to_nat(p, at), Word.to_nat(p, bt), H.adc(p, at, bt, True{}), {==})
        case WCon{True{}, +at} WCon{True{}, +bt} True{}:
          H.adc.fin(True{}, True{}, True{}, True{}, True{}, Word.to_nat(p, Word.adc(p, at, bt, False{}, True{})),
            N.D(p, H.bn(H.cout(p, at, bt, True{}))), Word.to_nat(p, at), Word.to_nat(p, bt), H.adc(p, at, bt, True{}), {==})

def H.D0(n: Nat) -> {N.D(n, 0n) == 0n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      %H.D0(p) : {Nat.double(N.D(p, 0n)) == Nat.double(_) : Nat}
      {==}

def H.noc.z(+n: Nat, +V: Nat) -> {V == Nat.add(V, N.D(n, 0n)) : Nat}:
  %Equal.sym(Nat, N.D(n, 0n), 0n, H.D0(n)) : {V == Nat.add(V, _) : Nat}
  Equal.sym(Nat, Nat.add(V, 0n), V, N.add_zero(V))

def H.noc(o: Bool, +n: Nat, +V: Nat, +X: Nat, e: {Nat.add(V, N.D(n, H.bn(o))) == X : Nat}, h: N.Le(1n+X, H.W(n))) ->
  {V == X : Nat}:
  match o:
    case False{}:
      Equal.trans(Nat, V, Nat.add(V, N.D(n, 0n)), X, H.noc.z(n, V), e)
    case True{}:
      +W = H.W(n)
      Empty.absurd({V == X : Nat}, N.not_succ_le(W,
        N.le_trans(1n+W, 1n+Nat.add(V, W), W, N.le_add_l(V, W),
          N.le_rw_l(1n+X, 1n+Nat.add(V, W), W, Equal.sym(Nat, 1n+Nat.add(V, W), 1n+X,
            Equal.cong(Nat, Nat, z => 1n+z, Nat.add(V, W), X, e)), h))))

def H.add_ex(+n: Nat, +a: Word(n), +b: Word(n), h: N.Le(1n+Nat.add(Word.to_nat(n, a), Word.to_nat(n, b)), H.W(n))) ->
  {Word.to_nat(n, Word.add(n, a, b)) == Nat.add(Word.to_nat(n, a), Word.to_nat(n, b)) : Nat}:
  H.noc(H.cout(n, a, b, False{}), n, Word.to_nat(n, Word.add(n, a, b)), Nat.add(Word.to_nat(n, a), Word.to_nat(n, b)),
    H.adc(n, a, b, False{}), h)

def H.s1(+n: Nat, +t: Word(n)) -> {Word.adc(n, t, Word.zero(n), True{}, True{}) == t : Word(n)}:
  match n:
    case 0n:
      match t:
        case WNil{}:
          {==}
    case 1n+p:
      match t:
        case WCon{False{}, +r}:
          %Equal.sym(Word(p), Word.adc(p, r, Word.zero(p), True{}, True{}), r, H.s1(p, r)) : {WCon{False{}, _} == WCon{False{}, r} : Word(1n+p)}
          {==}
        case WCon{True{}, +r}:
          %Equal.sym(Word(p), Word.adc(p, r, Word.zero(p), True{}, True{}), r, H.s1(p, r)) : {WCon{True{}, _} == WCon{True{}, r} : Word(1n+p)}
          {==}

def adc.carry(+n: Nat, a: Word(n), b: Word(n)) ->
  {Word.adc(n, a, b, False{}, True{}) == Word.inc(n, Word.adc(n, a, b, False{}, False{})) : Word(n)}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n+p:
      match a b:
        case WCon{False{}, at} WCon{False{}, bt}:
          {==}
        case WCon{False{}, +at} WCon{True{}, +bt}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{False{}, w}, Word.adc(p, at, bt, False{}, True{}),
            Word.inc(p, Word.adc(p, at, bt, False{}, False{})), adc.carry(p, at, bt))
        case WCon{True{}, +at} WCon{False{}, +bt}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{False{}, w}, Word.adc(p, at, bt, False{}, True{}),
            Word.inc(p, Word.adc(p, at, bt, False{}, False{})), adc.carry(p, at, bt))
        case WCon{True{}, at} WCon{True{}, bt}:
          {==}

def adc.inc(+n: Nat, a: Word(n), b: Word(n), c: Bool) ->
  {Word.adc(n, a, Word.inc(n, b), False{}, c) == Word.inc(n, Word.adc(n, a, b, False{}, c)) : Word(n)}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n+p:
      match a b c:
        case WCon{False{}, at} WCon{False{}, bt} False{}:
          {==}
        case WCon{False{}, +at} WCon{False{}, +bt} True{}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{False{}, w}, Word.adc(p, at, bt, False{}, True{}),
            Word.inc(p, Word.adc(p, at, bt, False{}, False{})), adc.carry(p, at, bt))
        case WCon{True{}, +at} WCon{False{}, +bt} False{}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{False{}, w}, Word.adc(p, at, bt, False{}, True{}),
            Word.inc(p, Word.adc(p, at, bt, False{}, False{})), adc.carry(p, at, bt))
        case WCon{True{}, at} WCon{False{}, bt} True{}:
          {==}
        case WCon{False{}, +at} WCon{True{}, +bt} False{}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{False{}, w}, Word.adc(p, at, Word.inc(p, bt), False{}, False{}),
            Word.inc(p, Word.adc(p, at, bt, False{}, False{})), adc.inc(p, at, bt, False{}))
        case WCon{False{}, +at} WCon{True{}, +bt} True{}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{True{}, w}, Word.adc(p, at, Word.inc(p, bt), False{}, False{}),
            Word.adc(p, at, bt, False{}, True{}),
            Equal.trans(Word(p), Word.adc(p, at, Word.inc(p, bt), False{}, False{}), Word.inc(p, Word.adc(p, at, bt, False{}, False{})),
              Word.adc(p, at, bt, False{}, True{}), adc.inc(p, at, bt, False{}),
              Equal.sym(Word(p), Word.adc(p, at, bt, False{}, True{}), Word.inc(p, Word.adc(p, at, bt, False{}, False{})), adc.carry(p, at, bt))))
        case WCon{True{}, +at} WCon{True{}, +bt} False{}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{True{}, w}, Word.adc(p, at, Word.inc(p, bt), False{}, False{}),
            Word.adc(p, at, bt, False{}, True{}),
            Equal.trans(Word(p), Word.adc(p, at, Word.inc(p, bt), False{}, False{}), Word.inc(p, Word.adc(p, at, bt, False{}, False{})),
              Word.adc(p, at, bt, False{}, True{}), adc.inc(p, at, bt, False{}),
              Equal.sym(Word(p), Word.adc(p, at, bt, False{}, True{}), Word.inc(p, Word.adc(p, at, bt, False{}, False{})), adc.carry(p, at, bt))))
        case WCon{True{}, +at} WCon{True{}, +bt} True{}:
          Equal.cong(Word(p), Word(1n+p), w => WCon{False{}, w}, Word.adc(p, at, Word.inc(p, bt), False{}, True{}),
            Word.inc(p, Word.adc(p, at, bt, False{}, True{})), adc.inc(p, at, bt, True{}))

def add.inc(a: U32, b: U32) -> {U32.add(a, U32.inc(b)) == U32.inc(U32.add(a, b)) : U32}:
  match a b:
    case U32{x} U32{y}:
      Equal.cong(Word(32n), U32, w => U32{w}, Word.adc(32n, x, Word.inc(32n, y), False{}, False{}),
        Word.inc(32n, Word.adc(32n, x, y, False{}, False{})), adc.inc(32n, x, y, False{}))

def pad.val(+p: Nat, t: Word(p)) -> {Word.to_nat(1n+p, Word.shr.pad(p, t)) == Word.to_nat(p, t) : Nat}:
  match p:
    case 0n:
      match t:
        case WNil{}:
          {==}
    case 1n+q:
      match t:
        case WCon{False{}, +r}:
          Equal.cong(Nat, Nat, v => Nat.double(v), Word.to_nat(1n+q, Word.shr.pad(q, r)), Word.to_nat(q, r), pad.val(q, r))
        case WCon{True{}, +r}:
          Equal.cong(Nat, Nat, v => 1n+Nat.double(v), Word.to_nat(1n+q, Word.shr.pad(q, r)), Word.to_nat(q, r), pad.val(q, r))

def shr.le(x: U32) -> N.Le(Nat.double(U32.to_nat(U32.shr(x))), U32.to_nat(x)):
  match x:
    case U32{w}:
      match w:
        case WCon{False{}, +t}:
          +a = Nat.double(Word.to_nat(31n, t))
          N.le_rw_l(a, Nat.double(Word.to_nat(32n, Word.shr.pad(31n, t))), a,
            Equal.cong(Nat, Nat, v => Nat.double(v), Word.to_nat(31n, t), Word.to_nat(32n, Word.shr.pad(31n, t)),
              Equal.sym(Nat, Word.to_nat(32n, Word.shr.pad(31n, t)), Word.to_nat(31n, t), pad.val(31n, t))),
            N.le_refl(a))
        case WCon{True{}, +t}:
          +a = Nat.double(Word.to_nat(31n, t))
          N.le_rw_l(a, Nat.double(Word.to_nat(32n, Word.shr.pad(31n, t))), 1n+a,
            Equal.cong(Nat, Nat, v => Nat.double(v), Word.to_nat(31n, t), Word.to_nat(32n, Word.shr.pad(31n, t)),
              Equal.sym(Nat, Word.to_nat(32n, Word.shr.pad(31n, t)), Word.to_nat(31n, t), pad.val(31n, t))),
            N.le_succ(a, a, N.le_refl(a)))

def shrn.succ(+x: U32, q: Nat) -> {U32.shrn(x, 1n+q) == U32.shrn(U32.shr(x), q) : U32}:
  match q:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(U32, U32, y => U32.shr(y), U32.shrn(x, 1n+p), U32.shrn(U32.shr(x), p), shrn.succ(x, p))

def shrn.le(+k: Nat, +x: U32) -> N.Le(N.D(k, U32.to_nat(U32.shrn(x, k))), U32.to_nat(x)):
  match k:
    case 0n:
      N.le_refl(U32.to_nat(x))
    case 1n+q:
      +y = U32.shr(x)
      +a = Nat.double(N.D(q, U32.to_nat(U32.shrn(y, q))))
      +h = N.le_trans(a, Nat.double(U32.to_nat(y)), U32.to_nat(x),
        N.double_mono(N.D(q, U32.to_nat(U32.shrn(y, q))), U32.to_nat(y), shrn.le(q, y)), shr.le(x))
      N.le_rw_l(a, Nat.double(N.D(q, U32.to_nat(U32.shrn(x, 1n+q)))), U32.to_nat(x),
        Equal.cong(U32, Nat, z => Nat.double(N.D(q, U32.to_nat(z))), U32.shrn(y, q), U32.shrn(x, 1n+q),
          Equal.sym(U32, U32.shrn(x, 1n+q), U32.shrn(y, q), shrn.succ(x, q))), h)

def word.lt(+n: Nat, w: Word(n)) -> N.Le(1n+Word.to_nat(n, w), N.D(n, 1n)):
  match n:
    case 0n:
      match w:
        case WNil{}:
          Unit{}
    case 1n+p:
      match w:
        case WCon{False{}, +t}:
          N.lt_dd(Word.to_nat(p, t), N.D(p, 1n), word.lt(p, t))
        case WCon{True{}, +t}:
          N.double_mono(1n+Word.to_nat(p, t), N.D(p, 1n), word.lt(p, t))

def u32.lt(x: U32) -> N.Le(1n+U32.to_nat(x), N.D(32n, 1n)):
  match x:
    case U32{+w}:
      N.le_rw_l(1n+Word.to_nat(32n, w), 1n+U32.to_nat(U32{w}), N.D(32n, 1n),
        Equal.cong(Nat, Nat, v => 1n+v, Word.to_nat(32n, w), U32.to_nat(U32{w}), Equal.sym(Nat, U32.to_nat(U32{w}), Word.to_nat(32n, w), N.u32_to_nat(w))),
        word.lt(32n, w))

def dlt(+k: Nat, +a: Nat, +b: Nat, h: N.Le(1n+N.D(k, a), N.D(k, b))) -> N.Le(1n+a, b):
  match k:
    case 0n:
      h
    case 1n+q:
      dlt(q, a, b, G.half_lt(N.D(q, a), N.D(q, b), h))

# From Nat to words
# -----------------

# the word of n bits of k (mod 2^n)
def W.fromn(+n: Nat, k: Nat) -> Word(n):
  match k:
    case 0n:
      Word.zero(n)
    case 1n+j:
      Word.inc(n, W.fromn(n, j))

def fromn.double(+p: Nat, +k: Nat) -> {W.fromn(1n+p, Nat.double(k)) == WCon{False{}, W.fromn(p, k)} : Word(1n+p)}:
  match k:
    case 0n:
      {==}
    case 1n+j:
      Equal.cong(Word(1n+p), Word(1n+p), z => Word.inc(1n+p, Word.inc(1n+p, z)), W.fromn(1n+p, Nat.double(j)),
        WCon{False{}, W.fromn(p, j)}, fromn.double(p, j))

def fromn.odd(+p: Nat, +k: Nat) -> {W.fromn(1n+p, 1n+Nat.double(k)) == WCon{True{}, W.fromn(p, k)} : Word(1n+p)}:
  Equal.cong(Word(1n+p), Word(1n+p), z => Word.inc(1n+p, z), W.fromn(1n+p, Nat.double(k)),
    WCon{False{}, W.fromn(p, k)}, fromn.double(p, k))

# the word of the number of w is w
def fromn.to(+n: Nat, +w: Word(n)) -> {W.fromn(n, Word.to_nat(n, w)) == w : Word(n)}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+p:
      match w:
        case WCon{False{}, +t}:
          Equal.trans(Word(1n+p), W.fromn(1n+p, Nat.double(Word.to_nat(p, t))), WCon{False{}, W.fromn(p, Word.to_nat(p, t))}, WCon{False{}, t},
            fromn.double(p, Word.to_nat(p, t)),
            Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, W.fromn(p, Word.to_nat(p, t)), t, fromn.to(p, t)))
        case WCon{True{}, +t}:
          Equal.trans(Word(1n+p), W.fromn(1n+p, 1n+Nat.double(Word.to_nat(p, t))), WCon{True{}, W.fromn(p, Word.to_nat(p, t))}, WCon{True{}, t},
            fromn.odd(p, Word.to_nat(p, t)),
            Equal.cong(Word(p), Word(1n+p), z => WCon{True{}, z}, W.fromn(p, Word.to_nat(p, t)), t, fromn.to(p, t)))

def from.w(+k: Nat) -> {U32.from_nat(k) == U32{W.fromn(32n, k)} : U32}:
  match k:
    case 0n:
      {==}
    case 1n+j:
      Equal.cong(U32, U32, z => U32.inc(z), U32.from_nat(j), U32{W.fromn(32n, j)}, from.w(j))

# from_nat(to_nat(x)) = x
def from.to(+x: U32) -> {U32.from_nat(U32.to_nat(x)) == x : U32}:
  match x:
    case U32{+w}:
      Equal.trans(U32, U32.from_nat(Word.to_nat(32n, w)), U32{W.fromn(32n, Word.to_nat(32n, w))}, U32{w},
        from.w(Word.to_nat(32n, w)),
        Equal.cong(Word(32n), U32, z => U32{z}, W.fromn(32n, Word.to_nat(32n, w)), w, fromn.to(32n, w)))

# Sums
# ----

# 0 + c = c
def zero.add(+c: U32) -> {U32.add(0, c) == c : U32}:
  Equal.trans(U32, U32.add(0, c), U32.add(c, 0), c, U32.add_comm(0, c), Y.U32.add_zero(c))

# (x + 1) + c = (x + c) + 1
def inc.add(+x: U32, +c: U32) -> {U32.add(U32.inc(x), c) == U32.inc(U32.add(x, c)) : U32}:
  Equal.trans(U32, U32.add(U32.inc(x), c), U32.add(c, U32.inc(x)), U32.inc(U32.add(x, c)), U32.add_comm(U32.inc(x), c),
    Equal.trans(U32, U32.add(c, U32.inc(x)), U32.inc(U32.add(c, x)), U32.inc(U32.add(x, c)), add.inc(c, x),
      Equal.cong(U32, U32, z => U32.inc(z), U32.add(c, x), U32.add(x, c), U32.add_comm(c, x))))

# j steps after c
def incn(j: Nat, +c: U32) -> U32:
  match j:
    case 0n:
      c
    case 1n+p:
      incn(p, U32.inc(c))

# j steps after c is j + c
def incn.add(+j: Nat, +c: U32) -> {incn(j, c) == U32.add(U32.from_nat(j), c) : U32}:
  match j:
    case 0n:
      Equal.sym(U32, U32.add(0, c), c, zero.add(c))
    case 1n+p:
      Equal.trans(U32, incn(p, U32.inc(c)), U32.add(U32.from_nat(p), U32.inc(c)), U32.add(U32.inc(U32.from_nat(p)), c),
        incn.add(p, U32.inc(c)),
        Equal.trans(U32, U32.add(U32.from_nat(p), U32.inc(c)), U32.inc(U32.add(U32.from_nat(p), c)), U32.add(U32.inc(U32.from_nat(p)), c),
          add.inc(U32.from_nat(p), c), Equal.sym(U32, U32.add(U32.inc(U32.from_nat(p)), c), U32.inc(U32.add(U32.from_nat(p), c)),
            inc.add(U32.from_nat(p), c))))

# from_nat(x) + from_nat(y) = from_nat(x + y)
def add.from(+x: Nat, +y: Nat) -> {U32.add(U32.from_nat(x), U32.from_nat(y)) == U32.from_nat(Nat.add(x, y)) : U32}:
  match x:
    case 0n:
      zero.add(U32.from_nat(y))
    case 1n+p:
      Equal.trans(U32, U32.add(U32.inc(U32.from_nat(p)), U32.from_nat(y)), U32.inc(U32.add(U32.from_nat(p), U32.from_nat(y))),
        U32.inc(U32.from_nat(Nat.add(p, y))), inc.add(U32.from_nat(p), U32.from_nat(y)),
        Equal.cong(U32, U32, z => U32.inc(z), U32.add(U32.from_nat(p), U32.from_nat(y)), U32.from_nat(Nat.add(p, y)), add.from(p, y)))

# (x - f) + f = x, for f <= x
def sub.add(+x: Nat, +f: Nat, h: N.Le(f, x)) -> {Nat.add(Nat.sub(x, f), f) == x : Nat}:
  match x f:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      Empty.absurd({Nat.add(Nat.sub(0n, 1n+q), 1n+q) == 0n : Nat}, h)
    case 1n+p 0n:
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(p, 0n), p, N.add_zero(p))
    case 1n+p 1n+q:
      Equal.trans(Nat, Nat.add(Nat.sub(p, q), 1n+q), 1n+Nat.add(Nat.sub(p, q), q), 1n+p, N.add_succ_r(Nat.sub(p, q), q),
        Equal.cong(Nat, Nat, z => 1n+z, Nat.add(Nat.sub(p, q), q), p, sub.add(p, q, h)))

# the cell i, as i - f steps after f, for f <= i
def incn.sub(+i: U32, +f: U32, h: N.Le(U32.to_nat(f), U32.to_nat(i))) ->
  {incn(Nat.sub(U32.to_nat(i), U32.to_nat(f)), f) == i : U32}:
  +J = Nat.sub(U32.to_nat(i), U32.to_nat(f))
  Equal.trans(U32, incn(J, f), U32.add(U32.from_nat(J), f), i, incn.add(J, f),
    Equal.trans(U32, U32.add(U32.from_nat(J), f), U32.add(U32.from_nat(J), U32.from_nat(U32.to_nat(f))), i,
      Equal.cong(U32, U32, z => U32.add(U32.from_nat(J), z), f, U32.from_nat(U32.to_nat(f)), Equal.sym(U32, U32.from_nat(U32.to_nat(f)), f, from.to(f))),
      Equal.trans(U32, U32.add(U32.from_nat(J), U32.from_nat(U32.to_nat(f))), U32.from_nat(Nat.add(J, U32.to_nat(f))), i,
        add.from(J, U32.to_nat(f)),
        Equal.trans(U32, U32.from_nat(Nat.add(J, U32.to_nat(f))), U32.from_nat(U32.to_nat(i)), i,
          Equal.cong(Nat, U32, z => U32.from_nat(z), Nat.add(J, U32.to_nat(f)), U32.to_nat(i), sub.add(U32.to_nat(i), U32.to_nat(f), h)),
          from.to(i)))))

# the cell i, as i - 1 steps after 1, for 1 <= i
def incn.one(+i: U32, h: N.Le(1n, U32.to_nat(i))) -> {incn(Nat.sub(U32.to_nat(i), 1n), 1) == i : U32}:
  incn.sub(i, 1, h)

# Comparisons
# -----------

def rel.le(+c: Cmp, +x: Nat, +y: Nat, h: N.Rel(c, x, y), e: {Cmp.is_le(c) == True{} : Bool}) -> N.Le(x, y):
  N.rel_le(c, x, y, h, N.toT(Cmp.is_le(c), e))

def rel.lt(c: Cmp, +x: Nat, +y: Nat, h: N.Rel(c, x, y), e: {Cmp.is_lt(c) == True{} : Bool}) -> N.Le(1n+x, y):
  match c:
    case LT{}:
      h
    case EQ{}:
      Empty.absurd(N.Le(1n+x, y), N.false_ne_true(e))
    case GT{}:
      Empty.absurd(N.Le(1n+x, y), N.false_ne_true(e))

def rel.ne0(c: Cmp, +x: Nat, h: N.Rel(c, x, 0n), e: {Cmp.is_eq(c) == False{} : Bool}) -> N.Le(1n, x):
  match c:
    case LT{}:
      Empty.absurd(N.Le(1n, x), h)
    case EQ{}:
      Empty.absurd(N.Le(1n, x), N.true_ne_false(e))
    case GT{}:
      h

# a <= b on U32 is a <= b on their numbers
def le.of(+a: U32, +b: U32, e: {U32.is_le(a, b) == True{} : Bool}) -> N.Le(U32.to_nat(a), U32.to_nat(b)):
  rel.le(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), e)

def lt.of(+a: U32, +b: U32, e: {U32.is_lt(a, b) == True{} : Bool}) -> N.Le(1n+U32.to_nat(a), U32.to_nat(b)):
  rel.lt(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), e)

# a U32 that is not 0 is at least 1
def nz.of(+a: U32, e: {U32.is_zero(a) == False{} : Bool}) -> N.Le(1n, U32.to_nat(a)):
  rel.ne0(U32.cmp(a, 0), U32.to_nat(a), N.U32.rel(a, 0), e)

# Bool
# ----

def not.t(b: Bool, e: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, N.false_ne_true(e))

def or.r(b: Bool, +c: Bool, e: {Bool.or(b, c) == True{} : Bool}, n: {b == False{} : Bool}) -> {c == True{} : Bool}:
  match b:
    case False{}:
      e
    case True{}:
      Empty.absurd({c == True{} : Bool}, N.true_ne_false(n))

# Nat algebra
# -----------

def add.comm(+a: Nat, +b: Nat) -> {Nat.add(a, b) == Nat.add(b, a) : Nat}:
  match a:
    case 0n:
      Equal.sym(Nat, Nat.add(b, 0n), b, N.add_zero(b))
    case 1n+p:
      Equal.trans(Nat, 1n+Nat.add(p, b), 1n+Nat.add(b, p), Nat.add(b, 1n+p),
        Equal.cong(Nat, Nat, z => 1n+z, Nat.add(p, b), Nat.add(b, p), add.comm(p, b)),
        Equal.sym(Nat, Nat.add(b, 1n+p), 1n+Nat.add(b, p), N.add_succ_r(b, p)))

def add.assoc(+a: Nat, +b: Nat, +c: Nat) -> {Nat.add(Nat.add(a, b), c) == Nat.add(a, Nat.add(b, c)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(Nat.add(p, b), c), Nat.add(p, Nat.add(b, c)), add.assoc(p, b, c))

# a <= b gives a + c <= b + c
def le.add_r(+a: Nat, +b: Nat, +c: Nat, h: N.Le(a, b)) -> N.Le(Nat.add(a, c), Nat.add(b, c)):
  N.add_mono(a, b, c, c, h, N.le_refl(c))

# 1 + 2^k p <= 2^k (1 + p)
def D.succ(+k: Nat, +p: Nat) -> N.Le(1n+N.D(k, p), N.D(k, 1n+p)):
  match k:
    case 0n:
      N.le_refl(1n+p)
    case 1n+q:
      N.le_trans(1n+Nat.double(N.D(q, p)), Nat.double(1n+N.D(q, p)), Nat.double(N.D(q, 1n+p)),
        N.le_succ(1n+Nat.double(N.D(q, p)), 1n+Nat.double(N.D(q, p)), N.le_refl(1n+Nat.double(N.D(q, p)))),
        N.double_mono(1n+N.D(q, p), N.D(q, 1n+p), D.succ(q, p)))

# Exact sums of U32
# -----------------

# a sum below 2^32 (W, kept a variable) is exact
def u32.add_ex(+x: U32, +y: U32, +W: Nat, +hW: {W == H.W(32n) : Nat},
  h: N.Le(1n+Nat.add(U32.to_nat(x), U32.to_nat(y)), W)) ->
  {U32.to_nat(U32.add(x, y)) == Nat.add(U32.to_nat(x), U32.to_nat(y)) : Nat}:
  match x y:
    case U32{+xw} U32{+yw}:
      H.add_ex(32n, xw, yw, N.le_rw_r(1n+Nat.add(Word.to_nat(32n, xw), Word.to_nat(32n, yw)), W, H.W(32n), hW, h))

def nlt.rel(c: Cmp, +x: Nat, +y: Nat, r: N.Rel(c, x, y), h: N.Le(y, x)) -> {Cmp.is_lt(c) == False{} : Bool}:
  match c:
    case LT{}:
      Empty.absurd({True{} == False{} : Bool}, N.not_succ_le(x, N.le_trans(1n+x, y, x, r, h)))
    case EQ{}:
      {==}
    case GT{}:
      {==}

# a < b is false when b <= a
def nlt.of(+a: U32, +b: U32, h: N.Le(U32.to_nat(b), U32.to_nat(a))) -> {U32.is_lt(a, b) == False{} : Bool}:
  nlt.rel(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), h)

def lt.rel(c: Cmp, +x: Nat, +y: Nat, r: N.Rel(c, x, y), h: N.Le(1n+x, y)) -> {Cmp.is_lt(c) == True{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      Empty.absurd({False{} == True{} : Bool}, N.not_succ_le(y, (%r : N.Le(1n+_, y); h)))
    case GT{}:
      Empty.absurd({False{} == True{} : Bool}, N.not_succ_le(y, N.le_trans(1n+y, x, y, r, N.weaken(x, y, h))))

# a < b when the numbers say so
def lt.to(+a: U32, +b: U32, h: N.Le(1n+U32.to_nat(a), U32.to_nat(b))) -> {U32.is_lt(a, b) == True{} : Bool}:
  lt.rel(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), h)

def or.true(b: Bool) -> {Bool.or(b, True{}) == True{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      {==}

# (x - 1) + 1 = x, on words
def W.dec_inc(+n: Nat, +t: Word(n)) -> {Word.inc(n, Word.adc(n, t, Word.zero(n), True{}, False{})) == t : Word(n)}:
  match n:
    case 0n:
      match t:
        case WNil{}:
          {==}
    case 1n+p:
      match t:
        case WCon{False{}, +r}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.inc(p, Word.adc(p, r, Word.zero(p), True{}, False{})), r, W.dec_inc(p, r))
        case WCon{True{}, +r}:
          Equal.cong(Word(p), Word(1n+p), z => WCon{True{}, z}, Word.adc(p, r, Word.zero(p), True{}, True{}), r, H.s1(p, r))

def u32.dec_inc(+x: U32) -> {U32.inc(U32.sub(x, 1)) == x : U32}:
  match x:
    case U32{+w}:
      match w:
        case WCon{False{}, +r}:
          Equal.cong(Word(31n), U32, z => U32{WCon{False{}, z}}, Word.inc(31n, Word.adc(31n, r, Word.zero(31n), True{}, False{})), r, W.dec_inc(31n, r))
        case WCon{True{}, +r}:
          Equal.cong(Word(31n), U32, z => U32{WCon{True{}, z}}, Word.adc(31n, r, Word.zero(31n), True{}, True{}), r, H.s1(31n, r))

def nz.rel(c: Cmp, +x: Nat, r: N.Rel(c, x, 0n), h: N.Le(1n, x)) -> {Cmp.is_eq(c) == False{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      Empty.absurd({True{} == False{} : Bool}, (%r : N.Le(1n, _); h))
    case GT{}:
      {==}

# a U32 whose number is at least 1 is not 0
def nz.to(+a: U32, h: N.Le(1n, U32.to_nat(a))) -> {U32.is_zero(a) == False{} : Bool}:
  nz.rel(U32.cmp(a, 0), U32.to_nat(a), N.U32.rel(a, 0), h)

# The memory's accesses
# ---------------------

# x - 1 is one less than x, for x not 0
def dec.nat(+x: U32, h: N.Le(1n, U32.to_nat(x))) -> {1n+U32.to_nat(U32.sub(x, 1)) == U32.to_nat(x) : Nat}:
  +d = U32.sub(x, 1)
  +ez = Equal.trans(Bool, False{}, U32.is_zero(x), U32.is_zero(U32.inc(d)), Equal.sym(Bool, U32.is_zero(x), False{}, nz.to(x, h)),
    Equal.cong(U32, Bool, z => U32.is_zero(z), x, U32.inc(d), Equal.sym(U32, U32.inc(d), x, u32.dec_inc(x))))
  Equal.trans(Nat, 1n+U32.to_nat(d), U32.to_nat(U32.inc(d)), U32.to_nat(x),
    Equal.sym(Nat, U32.to_nat(U32.inc(d)), 1n+U32.to_nat(d), I.U32.inc_nat(d, ez)),
    Equal.cong(U32, Nat, z => U32.to_nat(z), U32.inc(d), x, u32.dec_inc(x)))

# an access of w bytes at x + o that ends within the memory of p pages, and
# below W = 2^32, is inside it
def inside.lt(+p: U32, +x: U32, +o: U32, +w: U32, +W: Nat, +hW: {W == H.W(32n) : Nat},
  +hw: N.Le(1n, U32.to_nat(w)),
  +h: N.Le(Nat.add(Nat.add(U32.to_nat(x), U32.to_nat(o)), U32.to_nat(w)), N.D(16n, U32.to_nat(p))),
  +hS1: N.Le(1n+Nat.add(Nat.add(U32.to_nat(x), U32.to_nat(o)), U32.to_nat(w)), W)) -> {Wa.Wasm.inside(p, x, o, w) == True{} : Bool}:
  +X = U32.to_nat(x)
  +O = U32.to_nat(o)
  +Wn = U32.to_nat(w)
  +XO = Nat.add(X, O)
  +Sm = Nat.add(XO, Wn)
  +PBn = N.D(16n, U32.to_nat(p))
  +hXS = N.le_trans(1n+XO, Nat.add(XO, 1n), Sm, N.le_succ_add(XO), N.add_mono(XO, XO, 1n, Wn, N.le_refl(XO), hw))
  +hXO = N.le_trans(1n+XO, Sm, W, hXS, N.weaken(Sm, W, hS1))
  +ea = U32.add(x, o)
  +eao = u32.add_ex(x, o, W, hW, hXO)
  +E = U32.add(ea, w)
  +hEa = N.le_rw_l(1n+Sm, 1n+Nat.add(U32.to_nat(ea), Wn), W,
    Equal.cong(Nat, Nat, z => 1n+Nat.add(z, Wn), XO, U32.to_nat(ea), Equal.sym(Nat, U32.to_nat(ea), XO, eao)), hS1)
  +eE = Equal.trans(Nat, U32.to_nat(E), Nat.add(U32.to_nat(ea), Wn), Sm, u32.add_ex(ea, w, W, hW, hEa),
    Equal.cong(Nat, Nat, z => Nat.add(z, Wn), U32.to_nat(ea), XO, eao))
  +c1 = nlt.of(ea, x, N.le_rw_r(X, XO, U32.to_nat(ea), Equal.sym(Nat, U32.to_nat(ea), XO, eao), N.le_add_r(X, O)))
  +c2 = nlt.of(E, ea, N.le_rw_r(U32.to_nat(ea), Sm, U32.to_nat(E), Equal.sym(Nat, U32.to_nat(E), Sm, eE),
    N.le_rw_l(XO, U32.to_nat(ea), Sm, Equal.sym(Nat, U32.to_nat(ea), XO, eao), N.le_add_r(XO, Wn))))
  +hE1 = N.le_rw_r(1n, Sm, U32.to_nat(E), Equal.sym(Nat, U32.to_nat(E), Sm, eE), N.le_trans(1n, Wn, Sm, hw, N.le_add_l(XO, Wn)))
  +d = U32.sub(E, 1)
  +sh = U32.shrn(d, 16n)
  +ed = Equal.trans(Nat, 1n+U32.to_nat(d), U32.to_nat(E), Sm, dec.nat(E, hE1), eE)
  +h4 = N.le_trans(1n+N.D(16n, U32.to_nat(sh)), 1n+U32.to_nat(d), PBn, shrn.le(16n, d),
    N.le_rw_l(Sm, 1n+U32.to_nat(d), PBn, Equal.sym(Nat, 1n+U32.to_nat(d), Sm, ed), h))
  +c3 = lt.to(sh, p, dlt(16n, U32.to_nat(sh), U32.to_nat(p), h4))
  %Equal.sym(Bool, U32.is_lt(ea, x), False{}, c1) : {Bool.and(Bool.not(_), Wa.Wasm.fits(p, ea, w)) == True{} : Bool}
  %Equal.sym(Bool, U32.is_lt(E, ea), False{}, c2) : {Wa.Wasm.fits.end(_, p, E) == True{} : Bool}
  %Equal.sym(Bool, U32.is_lt(sh, p), True{}, c3) : {Bool.or(U32.is_zero(E), _) == True{} : Bool}
  or.true(U32.is_zero(E))

# a <= b: a < b, or a = b
def le.split.up(+p: Nat, +q: Nat, r: Either<&2, &2, N.Le(1n+p, q), {p == q : Nat}>) ->
  Either<&2, &2, N.Le(2n+p, 1n+q), {1n+p == 1n+q : Nat}>:
  match r:
    case Inl{l}:
      Inl{l}
    case Inr{e}:
      Inr{Equal.cong(Nat, Nat, z => 1n+z, p, q, e)}

def le.split(a: Nat, b: Nat, h: N.Le(a, b)) -> Either<&2, &2, N.Le(1n+a, b), {a == b : Nat}>:
  match a b:
    case 0n 0n:
      Inr{{==}}
    case 0n 1n+q:
      Inl{N.le_zero(q)}
    case 1n+p 0n:
      Empty.absurd(Either<&2, &2, N.Le(2n+p, 0n), {1n+p == 0n : Nat}>, h)
    case 1n+(+p) 1n+(+q):
      le.split.up(p, q, le.split(p, q, h))

# c + a <= c + b gives a <= b
def le.cancel_l(c: Nat, +a: Nat, +b: Nat, h: N.Le(Nat.add(c, a), Nat.add(c, b))) -> N.Le(a, b):
  match c:
    case 0n:
      h
    case 1n+d:
      le.cancel_l(d, a, b, h)

# 2a <= 2b gives a <= b
def half.le(a: Nat, b: Nat, h: N.Le(Nat.double(a), Nat.double(b))) -> N.Le(a, b):
  match a b:
    case 0n _:
      N.le_zero(b)
    case 1n+p 0n:
      Empty.absurd(N.Le(1n+p, 0n), h)
    case 1n+p 1n+q:
      half.le(p, q, h)

# 2^k a <= 2^k b gives a <= b
def dle(k: Nat, +a: Nat, +b: Nat, h: N.Le(N.D(k, a), N.D(k, b))) -> N.Le(a, b):
  match k:
    case 0n:
      h
    case 1n+(+q):
      dle(q, a, b, half.le(N.D(q, a), N.D(q, b), h))

# a <= b on numbers gives a <= b on U32
def le.rel(c: Cmp, +x: Nat, +y: Nat, r: N.Rel(c, x, y), h: N.Le(x, y)) -> {Cmp.is_le(c) == True{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      Empty.absurd({False{} == True{} : Bool}, N.not_succ_le(y, N.le_trans(1n+y, x, y, r, h)))

def le.to(+a: U32, +b: U32, h: N.Le(U32.to_nat(a), U32.to_nat(b))) -> {U32.is_le(a, b) == True{} : Bool}:
  le.rel(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), h)

# a U32 of the number 0 is 0
def z.to(+a: U32, e: {U32.to_nat(a) == 0n : Nat}) -> {U32.is_zero(a) == True{} : Bool}:
  +ea = Equal.trans(U32, a, U32.from_nat(U32.to_nat(a)), U32.from_nat(0n), Equal.sym(U32, U32.from_nat(U32.to_nat(a)), a, from.to(a)),
    Equal.cong(Nat, U32, z => U32.from_nat(z), U32.to_nat(a), 0n, e))
  %Equal.sym(U32, a, U32.from_nat(0n), ea) : {U32.is_zero(_) == True{} : Bool}
  {==}

# 2^n, as H.W and as D
def w.d(+n: Nat) -> {H.W(n) == N.D(n, H.bn(True{})) : Nat}:
  {==}

# 2^32 is W, with no number of 32 bits computed
def d32.w(+W: Nat, +hW: {W == H.W(32n) : Nat}) -> {N.D(32n, 1n) == W : Nat}:
  Equal.trans(Nat, N.D(32n, 1n), N.D(32n, H.bn(True{})), W, Equal.cong(Nat, Nat, z => N.D(32n, z), 1n, H.bn(True{}), {==}),
    Equal.trans(Nat, N.D(32n, H.bn(True{})), H.W(32n), W, Equal.sym(Nat, H.W(32n), N.D(32n, H.bn(True{})), w.d(32n)),
      Equal.sym(Nat, W, H.W(32n), hW)))

# a U32 is below W = 2^32
def u32.w(+x: U32, +W: Nat, +hW: {W == H.W(32n) : Nat}) -> N.Le(1n+U32.to_nat(x), W):
  N.le_rw_r(1n+U32.to_nat(x), N.D(32n, 1n), W, d32.w(W, hW), u32.lt(x))

# V + W = W gives V = 0
def add.w0(V: Nat, +W: Nat, e: {Nat.add(V, W) == W : Nat}) -> {V == 0n : Nat}:
  match V:
    case 0n:
      {==}
    case 1n+v:
      Empty.absurd({1n+v == 0n : Nat}, N.not_succ_le(W, N.le_rw_r(1n+W, 1n+Nat.add(v, W), W, e, N.le_add_l(v, W))))

# the value of a sum of exactly 2^32, with its carry o
def top.go(o: Bool, +V: Nat, +W: Nat, +hW: {W == H.W(32n) : Nat}, e: {Nat.add(V, N.D(32n, H.bn(o))) == W : Nat},
  hV: N.Le(1n+V, W)) -> {V == 0n : Nat}:
  match o:
    case False{}:
      Empty.absurd({V == 0n : Nat}, N.not_succ_le(W, N.le_rw_l(1n+V, 1n+W, W,
        Equal.cong(Nat, Nat, z => 1n+z, V, W, Equal.trans(Nat, V, Nat.add(V, N.D(32n, 0n)), W, H.noc.z(32n, V), e)), hV)))
    case True{}:
      add.w0(V, W, Equal.trans(Nat, Nat.add(V, W), Nat.add(V, N.D(32n, H.bn(True{}))), W,
        Equal.cong(Nat, Nat, z => Nat.add(V, z), W, N.D(32n, H.bn(True{})),
          Equal.trans(Nat, W, H.W(32n), N.D(32n, H.bn(True{})), hW, w.d(32n))), e))

# a sum of exactly W = 2^32 wraps to 0
def u32.add_top(+x: U32, +y: U32, +W: Nat, +hW: {W == H.W(32n) : Nat},
  e: {Nat.add(U32.to_nat(x), U32.to_nat(y)) == W : Nat}) -> {U32.to_nat(U32.add(x, y)) == 0n : Nat}:
  match x y:
    case U32{+xw} U32{+yw}:
      +V = Word.to_nat(32n, Word.add(32n, xw, yw))
      top.go(H.cout(32n, xw, yw, False{}), V, W, hW, Equal.trans(Nat, Nat.add(V, N.D(32n, H.bn(H.cout(32n, xw, yw, False{})))),
        Nat.add(Word.to_nat(32n, xw), Word.to_nat(32n, yw)), W, H.adc(32n, xw, yw, False{}), e),
        u32.w(U32{Word.add(32n, xw, yw)}, W, hW))

# an access of w bytes at x + o that ends at W = 2^32 exactly, in p pages:
# its end wraps to 0, and the memory is all of 2^16 pages
def inside.top(+p: U32, +x: U32, +o: U32, +w: U32, +W: Nat, +hW: {W == H.W(32n) : Nat},
  +hw: N.Le(1n, U32.to_nat(w)),
  +h: N.Le(Nat.add(Nat.add(U32.to_nat(x), U32.to_nat(o)), U32.to_nat(w)), N.D(16n, U32.to_nat(p))),
  +eS: {Nat.add(Nat.add(U32.to_nat(x), U32.to_nat(o)), U32.to_nat(w)) == W : Nat}) -> {Wa.Wasm.inside(p, x, o, w) == True{} : Bool}:
  +X = U32.to_nat(x)
  +O = U32.to_nat(o)
  +Wn = U32.to_nat(w)
  +XO = Nat.add(X, O)
  +Sm = Nat.add(XO, Wn)
  +hXS = N.le_trans(1n+XO, Nat.add(XO, 1n), Sm, N.le_succ_add(XO), N.add_mono(XO, XO, 1n, Wn, N.le_refl(XO), hw))
  +hXO = N.le_rw_r(1n+XO, Sm, W, eS, hXS)
  +ea = U32.add(x, o)
  +eao = u32.add_ex(x, o, W, hW, hXO)
  +E = U32.add(ea, w)
  +eW = Equal.trans(Nat, Nat.add(U32.to_nat(ea), Wn), Sm, W, Equal.cong(Nat, Nat, z => Nat.add(z, Wn), U32.to_nat(ea), XO, eao), eS)
  +eE = u32.add_top(ea, w, W, hW, eW)
  +c1 = nlt.of(ea, x, N.le_rw_r(X, XO, U32.to_nat(ea), Equal.sym(Nat, U32.to_nat(ea), XO, eao), N.le_add_r(X, O)))
  # w is below 2^32, so x + o is at least 1
  +h1w = N.le_rw_r(1n+Wn, W, Nat.add(U32.to_nat(ea), Wn), Equal.sym(Nat, Nat.add(U32.to_nat(ea), Wn), W, eW), u32.w(w, W, hW))
  +h1ea = le.cancel_l(Wn, 1n, U32.to_nat(ea),
    N.le_rw_l(1n+Wn, Nat.add(Wn, 1n), Nat.add(Wn, U32.to_nat(ea)), add.comm(1n, Wn),
      N.le_rw_r(1n+Wn, Nat.add(U32.to_nat(ea), Wn), Nat.add(Wn, U32.to_nat(ea)), add.comm(U32.to_nat(ea), Wn), h1w)))
  +c2 = lt.to(E, ea, N.le_rw_l(1n, 1n+U32.to_nat(E), U32.to_nat(ea),
    Equal.cong(Nat, Nat, z => 1n+z, 0n, U32.to_nat(E), Equal.sym(Nat, U32.to_nat(E), 0n, eE)), h1ea))
  +ez = z.to(E, eE)
  # 2^32 <= 2^16 p, so 2^16 <= p
  +eW16 = Equal.trans(Nat, W, N.D(32n, 1n), N.D(16n, N.D(16n, 1n)), Equal.sym(Nat, N.D(32n, 1n), W, d32.w(W, hW)),
    Equal.sym(Nat, N.D(16n, N.D(16n, 1n)), N.D(32n, 1n), N.D_add(16n, 16n, 32n, 1n, {==})))
  +hPB = N.le_rw_l(Sm, N.D(16n, N.D(16n, 1n)), N.D(16n, U32.to_nat(p)), Equal.trans(Nat, Sm, W, N.D(16n, N.D(16n, 1n)), eS, eW16), h)
  +h65 = N.le_rw_l(N.D(16n, 1n), U32.to_nat(65536), U32.to_nat(p), Equal.sym(Nat, U32.to_nat(65536), N.D(16n, 1n), N.val_65536()),
    dle(16n, N.D(16n, 1n), U32.to_nat(p), hPB))
  +hp = le.to(65536, p, h65)
  %Equal.sym(Bool, U32.is_lt(ea, x), False{}, c1) : {Bool.and(Bool.not(_), Wa.Wasm.fits(p, ea, w)) == True{} : Bool}
  %Equal.sym(Bool, U32.is_lt(E, ea), True{}, c2) : {Wa.Wasm.fits.end(_, p, E) == True{} : Bool}
  %Equal.sym(Bool, U32.is_zero(E), True{}, ez) : {Bool.and(_, U32.is_le(65536, p)) == True{} : Bool}
  hp

def inside.of(+p: U32, +x: U32, +o: U32, +w: U32, +W: Nat, +hW: {W == H.W(32n) : Nat}, +hw: N.Le(1n, U32.to_nat(w)),
  +h: N.Le(Nat.add(Nat.add(U32.to_nat(x), U32.to_nat(o)), U32.to_nat(w)), N.D(16n, U32.to_nat(p))),
  s: Either<&2, &2, N.Le(1n+Nat.add(Nat.add(U32.to_nat(x), U32.to_nat(o)), U32.to_nat(w)), W),
    {Nat.add(Nat.add(U32.to_nat(x), U32.to_nat(o)), U32.to_nat(w)) == W : Nat}>) ->
  {Wa.Wasm.inside(p, x, o, w) == True{} : Bool}:
  match s:
    case Inl{hS1}:
      inside.lt(p, x, o, w, W, hW, hw, h, hS1)
    case Inr{eS}:
      inside.top(p, x, o, w, W, hW, hw, h, eS)

# an access of w bytes at x + o is inside the memory of p pages when it ends
# within them, and the memory is at most W = 2^32
def inside.le(+p: U32, +x: U32, +o: U32, +w: U32, +W: Nat, +hW: {W == H.W(32n) : Nat},
  +hw: N.Le(1n, U32.to_nat(w)),
  +h: N.Le(Nat.add(Nat.add(U32.to_nat(x), U32.to_nat(o)), U32.to_nat(w)), N.D(16n, U32.to_nat(p))),
  hb: N.Le(N.D(16n, U32.to_nat(p)), W)) -> {Wa.Wasm.inside(p, x, o, w) == True{} : Bool}:
  +Sm = Nat.add(Nat.add(U32.to_nat(x), U32.to_nat(o)), U32.to_nat(w))
  inside.of(p, x, o, w, W, hW, hw, h, le.split(Sm, W, N.le_trans(Sm, N.D(16n, U32.to_nat(p)), W, h, hb)))

# a >= b: b <= a as numbers
def ge.le(c: Cmp, +x: Nat, +y: Nat, r: N.Rel(c, x, y), e: {Cmp.is_ge(c) == True{} : Bool}) -> N.Le(y, x):
  match c:
    case LT{}:
      Empty.absurd(N.Le(y, x), N.false_ne_true(e))
    case EQ{}:
      %r : N.Le(_, x)
      N.le_refl(x)
    case GT{}:
      N.weaken(y, x, r)

def ge.to(+a: U32, +b: U32, e: {U32.is_ge(a, b) == True{} : Bool}) -> N.Le(U32.to_nat(b), U32.to_nat(a)):
  ge.le(U32.cmp(a, b), U32.to_nat(a), U32.to_nat(b), N.U32.rel(a, b), e)

# the value V of a sum X + Y, with its carry o, when Y <= V and X < W = 2^32:
# no carry, so V = X + Y
def ge.go(o: Bool, +V: Nat, +X: Nat, +Y: Nat, +W: Nat, +hW: {W == H.W(32n) : Nat},
  e: {Nat.add(V, N.D(32n, H.bn(o))) == Nat.add(X, Y) : Nat}, hY: N.Le(Y, V), hX: N.Le(1n+X, W)) -> {V == Nat.add(X, Y) : Nat}:
  match o:
    case False{}:
      Equal.trans(Nat, V, Nat.add(V, N.D(32n, 0n)), Nat.add(X, Y), H.noc.z(32n, V), e)
    case True{}:
      # V + W = X + Y, so Y + W <= V + W = Y + X: W <= X
      +eW = Equal.trans(Nat, Nat.add(V, W), Nat.add(V, N.D(32n, H.bn(True{}))), Nat.add(X, Y),
        Equal.cong(Nat, Nat, z => Nat.add(V, z), W, N.D(32n, H.bn(True{})), Equal.trans(Nat, W, H.W(32n), N.D(32n, H.bn(True{})), hW, w.d(32n))), e)
      +h1 = N.le_rw_r(Nat.add(Y, W), Nat.add(V, W), Nat.add(Y, X), Equal.trans(Nat, Nat.add(V, W), Nat.add(X, Y), Nat.add(Y, X), eW, add.comm(X, Y)),
        N.add_mono(Y, V, W, W, hY, N.le_refl(W)))
      Empty.absurd({V == Nat.add(X, Y) : Nat}, N.not_succ_le(X, N.le_trans(1n+X, W, X, hX, le.cancel_l(Y, W, X, h1))))

# a sum x + y that is at least y does not wrap: it is exact
def ge.add_ex(+x: U32, +y: U32, +W: Nat, +hW: {W == H.W(32n) : Nat}, e: {U32.is_ge(U32.add(x, y), y) == True{} : Bool}) ->
  {U32.to_nat(U32.add(x, y)) == Nat.add(U32.to_nat(x), U32.to_nat(y)) : Nat}:
  match x y:
    case U32{+xw} U32{+yw}:
      ge.go(H.cout(32n, xw, yw, False{}), Word.to_nat(32n, Word.add(32n, xw, yw)), Word.to_nat(32n, xw), Word.to_nat(32n, yw), W, hW,
        H.adc(32n, xw, yw, False{}), ge.to(U32{Word.add(32n, xw, yw)}, U32{yw}, e), u32.w(U32{xw}, W, hW))
