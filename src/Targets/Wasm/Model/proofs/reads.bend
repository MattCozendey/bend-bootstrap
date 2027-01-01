# The reader of a WASM machine sees the bytes that a slice kept
# =============================================================
#
# LEMMA slice.keeps: if m2 is m after writes to safe bytes and grows (Kept of keep.bend), then a range of m whose bytes are not safe to write reads the same in m2.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/double.bend as Dou
import ../../shared/proofs/access.bend as A
import ../../../Pair/Model/host.bend as H
import ../shared/shared/memory.bend as Mm
import ../impl.bend as W
import ../host.bend as Wh
import ./keep.bend as Kp
import ../../../Pair/Model/proofs/host.bend as S

def Bs() -> Data:
  List<&2, Word(8n)>

def MB() -> Data:
  Maybe<&2, Bs()>

# The end of the memory
# ---------------------

def min.le(a: Nat, b: Nat) -> {Nat.is_le(Nat.min(a, b), a) == True{} : Bool}:
  match a b:
    case 0n _:
      {==}
    case 1n+x 0n:
      K.le.of_zero(1n+x)
    case 1n+x 1n+y:
      min.le(x, y)

def le.min(x: Nat, a: Nat, b: Nat, ha: {Nat.is_le(x, a) == True{} : Bool}, hb: {Nat.is_le(x, b) == True{} : Bool}) -> {Nat.is_le(x, Nat.min(a, b)) == True{} : Bool}:
  match x a b:
    case 0n +a2 +b2:
      K.le.of_zero(Nat.min(a2, b2))
    case 1n++y 0n _:
      K.ff({Nat.is_le(1n+y, 0n) == True{} : Bool}, ha)
    case 1n++y 1n++c 0n:
      K.ff({Nat.is_le(1n+y, 0n) == True{} : Bool}, hb)
    case 1n+y 1n+c 1n+d:
      le.min(y, c, d, ha, hb)

# k is a variable that equals Bits(w): a checker that knows it counts to 2^48
def most.of(+w: Bool, +k: Nat, +r: Nat, +e: {k == Kp.Bits(w) : Nat}, +f: {N.fits(r, 1n) == True{} : Bool}, +p: Word(64n), +hp: Kp.Capped(Kp.Bits(w), p), +lim: Word(Nat.add(k, r)), +el: {lim == Sd.Word.cat(k, r, Word.zero(k), N.from(r, 1n)) : Word(Nat.add(k, r))},
  +m: Nat, +em: {m == Q.times2(16n, 1n) : Nat}) -> {Nat.is_le(Kp.Size(p), Nat.mul(m, N.to(Nat.add(k, r), lim))) == True{} : Bool}:
  +back = Equal.sym(Nat, k, Kp.Bits(w), e)
  %Equal.sym(Word(Nat.add(k, r)), lim, Sd.Word.cat(k, r, Word.zero(k), N.from(r, 1n)), el) : {Nat.is_le(Kp.Size(p), Nat.mul(m, N.to(Nat.add(k, r), _))) == True{} : Bool}
  %Equal.sym(Word(Nat.add(k, r)), Sd.Word.cat(k, r, Word.zero(k), N.from(r, 1n)), N.from(Nat.add(k, r), Q.times2(k, 1n)), A.zeros(k, r, 1n)) : {Nat.is_le(Kp.Size(p), Nat.mul(m, N.to(Nat.add(k, r), _))) == True{} : Bool}
  %Equal.sym(Nat, N.to(Nat.add(k, r), N.from(Nat.add(k, r), Q.times2(k, 1n))), Q.times2(k, 1n), N.fits.eq(Nat.add(k, r), Q.times2(k, 1n), Dou.fits.times2(k, r, 1n, f))) : {Nat.is_le(Kp.Size(p), Nat.mul(m, _)) == True{} : Bool}
  %Equal.sym(Nat, Nat.mul(m, Q.times2(k, 1n)), Q.times2(k, m), A.mul.times2(k, m)) : {Nat.is_le(Kp.Size(p), _) == True{} : Bool}
  %Equal.sym(Nat, m, Q.times2(16n, 1n), em) : {Nat.is_le(Kp.Size(p), Q.times2(k, _)) == True{} : Bool}
  %A.times2.twice(16n, k, 1n) : {Nat.is_le(Kp.Size(p), _) == True{} : Bool}
  %K.add.comm(k, 16n) : {Nat.is_le(Kp.Size(p), Q.times2(_, 1n)) == True{} : Bool}
  %Equal.sym(Nat, Q.times2(Nat.add(k, 16n), 1n), Q.times2(16n, Q.times2(k, 1n)), A.times2.twice(k, 16n, 1n)) : {Nat.is_le(Kp.Size(p), _) == True{} : Bool}
  Dou.times2.le(16n, N.to(64n, p), Q.times2(k, 1n), (%back : {Nat.is_le(N.to(64n, p), Q.times2(_, 1n)) == True{} : Bool}; hp))

def number() -> {Nu.n65536() == Q.times2(16n, 1n) : Nat}:
  Equal.trans(Nat, Nu.n65536(), U32.to_nat(65536), Q.times2(16n, 1n), Equal.sym(Nat, U32.to_nat(65536), Nu.n65536(), K.most.number()), A.most())

# the same number with the size of its word in another spelling. All are variables: a checker that knows them counts to 2^64
def most.to(+n: Nat, +w: Word(n), +s: Nat, +m: Nat, h: {Nat.is_le(s, Nat.mul(m, N.to(n, w))) == True{} : Bool}) -> {Nat.is_le(s, Nat.mul(m, Word.to_nat(n, w))) == True{} : Bool}:
  h

def most.cast(+a: Nat, +n: Nat, +w: Word(a), +v: Word(n), +ev: {Sd.Word.resize(a, n, w) == v : Word(n)}, le: {Nat.is_le(a, n) == True{} : Bool}, +s: Nat, +m: Nat, h: {Nat.is_le(s, Nat.mul(m, N.to(a, w))) == True{} : Bool}) ->
  {Nat.is_le(s, Nat.mul(m, Word.to_nat(n, v))) == True{} : Bool}:
  %ev : {Nat.is_le(s, Nat.mul(m, Word.to_nat(n, _))) == True{} : Bool}
  most.to(n, Sd.Word.resize(a, n, w), s, m,
    (%Equal.sym(Nat, N.to(n, Sd.Word.resize(a, n, w)), N.to(a, w), Q.resize(a, n, w, le)) : {Nat.is_le(s, Nat.mul(m, _)) == True{} : Bool}; h))

# the size of a memory is under the bound of the reader
def most(w: Bool, +p: Word(64n), +hp: Kp.Capped(Kp.Bits(w), p)) -> {Nat.is_le(Kp.Size(p), Nat.mul(Nu.n65536(), Word.to_nat(80n, Mm.Wasm.Mem.grow.limit(w)))) == True{} : Bool}:
  match w:
    case True{}:
      most.cast(Nat.add(48n, 32n), 80n, Mm.Wasm.Mem.grow.limit(True{}), Mm.Wasm.Mem.grow.limit(True{}), {==}, {==}, Kp.Size(p), Nu.n65536(),
        most.of(True{}, 48n, 32n, {==}, {==}, p, hp, Mm.Wasm.Mem.grow.limit(True{}), {==}, Nu.n65536(), number()))
    case False{}:
      most.cast(Nat.add(16n, 64n), 80n, Mm.Wasm.Mem.grow.limit(False{}), Mm.Wasm.Mem.grow.limit(False{}), {==}, {==}, Kp.Size(p), Nu.n65536(),
        most.of(False{}, 16n, 64n, {==}, {==}, p, hp, Mm.Wasm.Mem.grow.limit(False{}), {==}, Nu.n65536(), number()))

def End(+w: Bool, +p: Word(64n)) -> Nat:
  Nat.min(Word.to_nat(80n, Mm.Wasm.Mem.size_bytes(p)), Nat.mul(Nu.n65536(), Word.to_nat(80n, Mm.Wasm.Mem.grow.limit(w))))

def end.in(+w: Bool, +p: Word(64n), +x: Nat, h: {Nat.is_le(x, End(w, p)) == True{} : Bool}) -> {Nat.is_le(x, Kp.Size(p)) == True{} : Bool}:
  %Kp.size.word(p) : {Nat.is_le(x, _) == True{} : Bool}
  K.le.trans(x, End(w, p), Word.to_nat(80n, Mm.Wasm.Mem.size_bytes(p)), h, min.le(Word.to_nat(80n, Mm.Wasm.Mem.size_bytes(p)), Nat.mul(Nu.n65536(), Word.to_nat(80n, Mm.Wasm.Mem.grow.limit(w)))))

def in.end(+w: Bool, +p: Word(64n), +x: Nat, +hp: Kp.Capped(Kp.Bits(w), p), +h: {Nat.is_le(x, Kp.Size(p)) == True{} : Bool}) -> {Nat.is_le(x, End(w, p)) == True{} : Bool}:
  le.min(x, Word.to_nat(80n, Mm.Wasm.Mem.size_bytes(p)), Nat.mul(Nu.n65536(), Word.to_nat(80n, Mm.Wasm.Mem.grow.limit(w))),
    (%Equal.sym(Nat, Word.to_nat(80n, Mm.Wasm.Mem.size_bytes(p)), Kp.Size(p), Kp.size.word(p)) : {Nat.is_le(x, _) == True{} : Bool}; h),
    K.le.trans(x, Kp.Size(p), Nat.mul(Nu.n65536(), Word.to_nat(80n, Mm.Wasm.Mem.grow.limit(w))), h, most(w, p, hp)))

# The bytes
# ---------

# no byte of the n from a is safe to write
def Fixed(-live: H.Live, -a: Nat, -n: Nat) -> Type:
  @+j: Nat -> {Nat.is_lt(j, n) == True{} : Bool} -> {H.Live.safe(live, Nat.add(a, j), 1n) == False{} : Bool}

def Part(n: Nat, +w: Bool, +b: Mm.Wasm.Bytes(), +t: Nat) -> Bs():
  W.Wasm.mem.read_bytes(n, w, b, N.from(64n, t))

# the byte j of the n from t is not the same in the two memories
def Differs(+n: Nat, +w: Bool, +b: Mm.Wasm.Bytes(), +b2: Mm.Wasm.Bytes(), +t: Nat, +j: Nat) -> Data:
  K.P2({Nat.is_lt(j, n) == True{} : Bool}, {Nat.is_eq(N.to(8n, Mm.Wasm.Bytes.get(w, N.from(64n, Nat.add(t, j)), b2)), N.to(8n, Mm.Wasm.Bytes.get(w, N.from(64n, Nat.add(t, j)), b))) == False{} : Bool})

# Same and Fixed are functions, which are used once. So the search for a byte that differs goes first, without them
def Found(+n: Nat, +w: Bool, +b: Mm.Wasm.Bytes(), +b2: Mm.Wasm.Bytes(), +t: Nat) -> Data:
  S.Any({Part(n, w, b2, t) == Part(n, w, b, t) : Bs()}, S.Ex(Nat, j => Differs(n, w, b, b2, t, j)))

def byte.eq(+x: Word(8n), +y: Word(8n), h: {Nat.is_eq(N.to(8n, x), N.to(8n, y)) == True{} : Bool}) -> {x == y : Word(8n)}:
  %Q.inc.to(8n, x) : {_ == y : Word(8n)}
  %Q.inc.to(8n, y) : {N.from(8n, N.to(8n, x)) == _ : Word(8n)}
  Equal.cong(Nat, Word(8n), k => N.from(8n, k), N.to(8n, x), N.to(8n, y), K.eq.nat(N.to(8n, x), N.to(8n, y), h))

def found.rest(+p: Nat, +w: Bool, +b: Mm.Wasm.Bytes(), +b2: Mm.Wasm.Bytes(), +t: Nat, e: {Mm.Wasm.Bytes.get(w, N.from(64n, t), b2) == Mm.Wasm.Bytes.get(w, N.from(64n, t), b) : Word(8n)}, r: Found(p, w, b, b2, 1n+t)) -> Found(1n+p, w, b, b2, t):
  match r:
    case Inl{h}:
      Inl{(%e : {Part(1n+p, w, b2, t) == Con{_, Part(p, w, b, 1n+t)} : Bs()}; %h : {Part(1n+p, w, b2, t) == Con{Mm.Wasm.Bytes.get(w, N.from(64n, t), b2), _} : Bs()}; {==})}
    case Inr{(+j, (+l, +ne))}:
      Inr{(1n+j, (l, (%Equal.sym(Nat, Nat.add(t, 1n+j), 1n+Nat.add(t, j), K.add.succ(t, j)) : {Nat.is_eq(N.to(8n, Mm.Wasm.Bytes.get(w, N.from(64n, _), b2)), N.to(8n, Mm.Wasm.Bytes.get(w, N.from(64n, _), b))) == False{} : Bool}; ne)))}

def found.if(ok: Bool, +p: Nat, +w: Bool, +b: Mm.Wasm.Bytes(), +b2: Mm.Wasm.Bytes(), +t: Nat, +e: {Nat.is_eq(N.to(8n, Mm.Wasm.Bytes.get(w, N.from(64n, t), b2)), N.to(8n, Mm.Wasm.Bytes.get(w, N.from(64n, t), b))) == ok : Bool}, r: Found(p, w, b, b2, 1n+t)) ->
  Found(1n+p, w, b, b2, t):
  match ok:
    case True{}:
      found.rest(p, w, b, b2, t, byte.eq(Mm.Wasm.Bytes.get(w, N.from(64n, t), b2), Mm.Wasm.Bytes.get(w, N.from(64n, t), b), e), r)
    case False{}:
      Inr{(0n, (K.le.lt(0n, 1n+p, K.le.of_zero(p)), (%Equal.sym(Nat, Nat.add(t, 0n), t, K.add.zero(t)) : {Nat.is_eq(N.to(8n, Mm.Wasm.Bytes.get(w, N.from(64n, _), b2)), N.to(8n, Mm.Wasm.Bytes.get(w, N.from(64n, _), b))) == False{} : Bool}; e)))}

def found(n: Nat, +w: Bool, +b: Mm.Wasm.Bytes(), +b2: Mm.Wasm.Bytes(), +t: Nat) -> Found(n, w, b, b2, t):
  match n:
    case 0n:
      Inl{{==}}
    case 1n++p:
      found.if(Nat.is_eq(N.to(8n, Mm.Wasm.Bytes.get(w, N.from(64n, t), b2)), N.to(8n, Mm.Wasm.Bytes.get(w, N.from(64n, t), b))), p, w, b, b2, t, {==}, found(p, w, b, b2, 1n+t))

def in.range(+a: Nat, +j: Nat, +n: Nat, +s: Nat, l: {Nat.is_lt(j, n) == True{} : Bool}, h: {Nat.is_le(Nat.add(a, n), s) == True{} : Bool}) -> {Nat.is_lt(Nat.add(a, j), s) == True{} : Bool}:
  K.le.lt(Nat.add(a, j), s, K.le.trans(1n+Nat.add(a, j), Nat.add(a, n), s, (%K.add.succ(a, j) : {Nat.is_le(_, Nat.add(a, n)) == True{} : Bool}; K.le.mono(a, 1n+j, n, K.lt.le(j, n, l))), h))

def B() -> Data:
  Word(8n)

def differs.no(+x: B(), +y: B(), +e: {x == y : B()}, ne: {Nat.is_eq(N.to(8n, x), N.to(8n, y)) == False{} : Bool}) -> Empty:
  K.ft(Empty, Equal.trans(Bool, True{}, Nat.is_eq(N.to(8n, x), N.to(8n, x)), False{}, Equal.sym(Bool, Nat.is_eq(N.to(8n, x), N.to(8n, x)), True{}, K.eq.refl(N.to(8n, x))),
    (%Equal.sym(B(), x, y, e) : {Nat.is_eq(N.to(8n, x), N.to(8n, _)) == False{} : Bool}; ne)))

def part.of(+live: H.Live, +w: Bool, +p: Word(64n), +b: Mm.Wasm.Bytes(), +b2: Mm.Wasm.Bytes(), +a: Nat, +n: Nat, r: Found(n, w, b, b2, a), h: Kp.Same(live, w, p, b, b2), no: Fixed(live, a, n), +le: {Nat.is_le(Nat.add(a, n), Kp.Size(p)) == True{} : Bool}) ->
  {Part(n, w, b2, a) == Part(n, w, b, a) : Bs()}:
  match r:
    case Inl{e}:
      e
    case Inr{(+j, (+l, +ne))}:
      Empty.absurd({Part(n, w, b2, a) == Part(n, w, b, a) : Bs()}, differs.no(Mm.Wasm.Bytes.get(w, N.from(64n, Nat.add(a, j)), b2), Mm.Wasm.Bytes.get(w, N.from(64n, Nat.add(a, j)), b), h(Nat.add(a, j))(in.range(a, j, n, Kp.Size(p), l, le))(no(j)(l)), ne))

# The reader
# ----------

def Cut(ok: Bool, xs: Bs()) -> MB():
  Bool.pick(Unit -> MB(), ok, _ => Some{xs}, _ => None{})(Unit{})

def cut.is(ok: Bool, -xs: Bs(), -bs: Bs(), e: {Cut(ok, xs) == Some{bs} : MB()}) -> {ok == True{} : Bool}:
  match ok:
    case True{}:
      {==}
    case False{}:
      K.none.some(Bs(), {False{} == True{} : Bool}, bs, e)

def slice.of(+live: H.Live, +w: Bool, +p: Word(64n), +p2: Word(64n), +b: Mm.Wasm.Bytes(), +b2: Mm.Wasm.Bytes(), +a: Nat, +n: Nat, +bs: Bs(), +l: {Nat.is_le(N.to(64n, p), N.to(64n, p2)) == True{} : Bool}, +c: Kp.Capped(Kp.Bits(w), p2), h: Kp.Same(live, w, p, b, b2), no: Fixed(live, a, n),
  +e: {Cut(Nat.is_le(Nat.add(a, n), End(w, p)), Part(n, w, b, a)) == Some{bs} : MB()}) -> {Cut(Nat.is_le(Nat.add(a, n), End(w, p2)), Part(n, w, b2, a)) == Some{bs} : MB()}:
  +o = {cut.is(Nat.is_le(Nat.add(a, n), End(w, p)), Part(n, w, b, a), bs, e) : {Nat.is_le(Nat.add(a, n), End(w, p)) == True{} : Bool}}
  +i = {end.in(w, p, Nat.add(a, n), o) : {Nat.is_le(Nat.add(a, n), Kp.Size(p)) == True{} : Bool}}
  %Equal.sym(Bool, Nat.is_le(Nat.add(a, n), End(w, p2)), True{}, in.end(w, p2, Nat.add(a, n), c, K.le.trans(Nat.add(a, n), Kp.Size(p), Kp.Size(p2), i, Dou.times2.le(16n, N.to(64n, p), N.to(64n, p2), l)))) : {Cut(_, Part(n, w, b2, a)) == Some{bs} : MB()}
  %Equal.sym(Bs(), Part(n, w, b2, a), Part(n, w, b, a), part.of(live, w, p, b, b2, a, n, found(n, w, b, b2, a), h, no, i)) : {Some{_} == Some{bs} : MB()}
  (%o : {Cut(_, Part(n, w, b, a)) == Some{bs} : MB()}; e)

# LEMMA
def slice.keeps(+live: H.Live, m: Mm.Wasm.Mem, m2: Mm.Wasm.Mem, +a: Nat, +n: Nat, +bs: Bs(), h: Kp.Kept(live, m, m2), no: Fixed(live, a, n), +e: {Wh.Wasm.slice(a, n, m) == Some{bs} : MB()}) -> {Wh.Wasm.slice(a, n, m2) == Some{bs} : MB()}:
  match m m2:
    case Mm.Wasm.Mem{+w, +p, _, +b} Mm.Wasm.Mem{+w2, +p2, _, +b2}:
      ((+ew, (+l, +c)), same) = h
      (%ew : {Cut(Nat.is_le(Nat.add(a, n), End(_, p2)), Part(n, _, b2, a)) == Some{bs} : MB()}; slice.of(live, w, p, p2, b, b2, a, n, bs, l, c, same, no, e))
