# What a write leaves of a memory
# ===============================
#
# A write goes only to bytes that are safe to write. So each byte that is not safe is as it was, and the memory does not get shorter.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/bittree.bend as Bt
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/proofs/sums.bend as U
import ../../../../Shared/proofs/bittree.bend as BtP
import ../../../../Shared/proofs/times.bend as Tm
import ../../shared/proofs/access.bend as A
import ../../../Pair/Model/host.bend as H
import ../../../Pair/proofs/parts.bend as Pt
import ../shared/shared/memory.bend as Mm

# The size
# --------

# the number of the bytes of a memory of p pages
def Size(p: Word(64n)) -> Nat:
  Q.times2(16n, N.to(64n, p))

# a memory has at most 2^16 pages, or 2^48 when its addresses have 64 bits
def Bits(w: Bool) -> Nat:
  match w:
    case True{}:
      48n
    case False{}:
      16n

def Capped(+k: Nat, +p: Word(64n)) -> Data:
  {Nat.is_le(N.to(64n, p), Q.times2(k, 1n)) == True{} : Bool}

def Mem.sized(m: Mm.Wasm.Mem) -> Data:
  match m:
    case Mm.Wasm.Mem{w, +p, _, _}:
      Capped(Bits(w), p)

def size.word(+p: Word(64n)) -> {N.to(80n, Mm.Wasm.Mem.size_bytes(p)) == Size(p) : Nat}:
  +n = N.to(64n, p)
  %Q.inc.to(64n, p) : {N.to(80n, Mm.Wasm.Mem.size_bytes(_)) == Q.times2(16n, n) : Nat}
  %Equal.sym(Word(80n), Mm.Wasm.Mem.size_bytes(N.from(64n, n)), N.from(80n, Q.times2(16n, n)), A.zeros(16n, 64n, n)) : {N.to(80n, _) == Q.times2(16n, n) : Nat}
  N.fits.eq(80n, Q.times2(16n, n), Dou.fits.times2(16n, 64n, n, Dou.fits.to(64n, p)))

# an address in the memory has k + 16 bits
def near(+k: Nat, +j: Nat, +p: Word(64n), +hp: Capped(k, p), +hj: {Nat.is_lt(j, Size(p)) == True{} : Bool}) -> {N.fits(Nat.add(k, 16n), j) == True{} : Bool}:
  A.fits.lt(Nat.add(k, 16n), j, K.lt.le.lt(j, Size(p), Q.times2(Nat.add(k, 16n), 1n), hj,
    (%Equal.sym(Nat, Q.times2(Nat.add(k, 16n), 1n), Q.times2(16n, Q.times2(k, 1n)), A.times2.twice(k, 16n, 1n)) : {Nat.is_le(Size(p), _) == True{} : Bool};
     Dou.times2.le(16n, N.to(64n, p), Q.times2(k, 1n), hp))))

def number(+n: Nat, +hn: {N.fits(64n, n) == True{} : Bool}) -> {Mm.Wasm.Mem.wide(N.from(64n, n)) == N.from(80n, n) : Word(80n)}:
  N.pad(n, 64n, 16n, hn)

# what the model's bounds check says, as numbers
def room.of(+p: Word(64n), +s: Nat, +n: Nat, +hs: {N.fits(79n, s) == True{} : Bool}, +hn: {N.fits(64n, n) == True{} : Bool}, h: {Mm.Wasm.Mem.fits(p, N.from(80n, s), N.from(64n, n)) == True{} : Bool}) -> {Nat.is_le(Nat.add(s, n), Size(p)) == True{} : Bool}:
  +e: {Word.add(80n, N.from(80n, s), Mm.Wasm.Mem.wide(N.from(64n, n))) == N.from(80n, Nat.add(s, n)) : Word(80n)} =
    (%Equal.sym(Word(80n), Mm.Wasm.Mem.wide(N.from(64n, n)), N.from(80n, n), number(n, hn)) : {Word.add(80n, N.from(80n, s), _) == N.from(80n, Nat.add(s, n)) : Word(80n)}; N.add(s, n, 80n))
  +f = N.fits.eq(80n, Nat.add(s, n), U.fits.sum(s, n, 79n, hs, N.fits.more(64n, 15n, n, hn)))
  %size.word(p) : {Nat.is_le(Nat.add(s, n), _) == True{} : Bool}
  %f : {Nat.is_le(_, N.to(80n, Mm.Wasm.Mem.size_bytes(p))) == True{} : Bool}
  %e : {Nat.is_le(N.to(80n, _), N.to(80n, Mm.Wasm.Mem.size_bytes(p))) == True{} : Bool}
  %Q.cmp.to(80n, Word.add(80n, N.from(80n, s), Mm.Wasm.Mem.wide(N.from(64n, n))), Mm.Wasm.Mem.size_bytes(p)) : {Cmp.is_le(_) == True{} : Bool}
  h

# of n bytes from the address a
def room(+p: Word(64n), +a: Word(64n), +n: Word(64n), h: {Mm.Wasm.Mem.fits(p, Mm.Wasm.Mem.wide(a), n) == True{} : Bool}) -> {Nat.is_le(Nat.add(N.to(64n, a), N.to(64n, n)), Size(p)) == True{} : Bool}:
  +x = N.to(64n, a)
  +y = N.to(64n, n)
  +fx = Dou.fits.to(64n, a)
  room.of(p, x, y, N.fits.more(64n, 15n, x, fx), Dou.fits.to(64n, n),
    (%number(x, fx) : {Mm.Wasm.Mem.fits(p, _, N.from(64n, y)) == True{} : Bool};
     %Equal.sym(Word(64n), N.from(64n, x), a, Q.inc.to(64n, a)) : {Mm.Wasm.Mem.fits(p, Mm.Wasm.Mem.wide(_), N.from(64n, y)) == True{} : Bool};
     %Equal.sym(Word(64n), N.from(64n, y), n, Q.inc.to(64n, n)) : {Mm.Wasm.Mem.fits(p, Mm.Wasm.Mem.wide(a), _) == True{} : Bool};
     h))

# of k bytes from the address a and the offset o
def room.at(+p: Word(64n), +a: Word(64n), +o: Word(64n), +k: Nat, +hk: {N.fits(64n, k) == True{} : Bool}, h: {Mm.Wasm.Mem.fits(p, Word.add(80n, Mm.Wasm.Mem.wide(a), Mm.Wasm.Mem.wide(o)), N.from(64n, k)) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(Nat.add(N.to(64n, a), N.to(64n, o)), k), Size(p)) == True{} : Bool}:
  +x = N.to(64n, a)
  +y = N.to(64n, o)
  +fx = Dou.fits.to(64n, a)
  +fy = Dou.fits.to(64n, o)
  room.of(p, Nat.add(x, y), k, N.fits.more(65n, 14n, Nat.add(x, y), U.fits.sum(x, y, 64n, fx, fy)), hk,
    (%N.add(x, y, 80n) : {Mm.Wasm.Mem.fits(p, _, N.from(64n, k)) == True{} : Bool};
     %number(x, fx) : {Mm.Wasm.Mem.fits(p, Word.add(80n, _, N.from(80n, y)), N.from(64n, k)) == True{} : Bool};
     %number(y, fy) : {Mm.Wasm.Mem.fits(p, Word.add(80n, Mm.Wasm.Mem.wide(N.from(64n, x)), _), N.from(64n, k)) == True{} : Bool};
     %Equal.sym(Word(64n), N.from(64n, x), a, Q.inc.to(64n, a)) : {Mm.Wasm.Mem.fits(p, Word.add(80n, Mm.Wasm.Mem.wide(_), Mm.Wasm.Mem.wide(N.from(64n, y))), N.from(64n, k)) == True{} : Bool};
     %Equal.sym(Word(64n), N.from(64n, y), o, Q.inc.to(64n, o)) : {Mm.Wasm.Mem.fits(p, Word.add(80n, Mm.Wasm.Mem.wide(a), Mm.Wasm.Mem.wide(_)), N.from(64n, k)) == True{} : Bool};
     h))

def sum(+a: Word(64n), +o: Word(64n)) -> {Word.add(64n, a, o) == N.from(64n, Nat.add(N.to(64n, a), N.to(64n, o))) : Word(64n)}:
  %N.add(N.to(64n, a), N.to(64n, o), 64n) : {Word.add(64n, a, o) == _ : Word(64n)}
  %Equal.sym(Word(64n), N.from(64n, N.to(64n, a)), a, Q.inc.to(64n, a)) : {Word.add(64n, a, o) == Word.add(64n, _, N.from(64n, N.to(64n, o))) : Word(64n)}
  %Equal.sym(Word(64n), N.from(64n, N.to(64n, o)), o, Q.inc.to(64n, o)) : {Word.add(64n, a, o) == Word.add(64n, a, _) : Word(64n)}
  {==}

# One byte
# --------

def B() -> Data:
  Word(8n)

def other.go(+d: Nat, +k: Nat, +j: Nat, +t: Nat, +m: Mm.Wasm.Bytes(), +v: B(), +hj: {N.fits(d, j) == True{} : Bool}, +ht: {N.fits(d, t) == True{} : Bool}, +h: {Nat.is_eq(j, t) == False{} : Bool}) ->
  {Mm.Wasm.Bytes.get.go(d, k, N.from(Nat.add(d, k), j), Mm.Wasm.Bytes.set.go(d, k, N.from(Nat.add(d, k), t), m, v)) == Mm.Wasm.Bytes.get.go(d, k, N.from(Nat.add(d, k), j), m) : B()}:
  +wj = N.from(Nat.add(d, k), j)
  +wt = N.from(Nat.add(d, k), t)
  %Equal.sym(Mm.Wasm.Bytes(), Bt.BitTree.set_low(B(), d, k, wt, v, m), Bt.BitTree.set(B(), d, Sd.Word.low(d, k, wt), v, m), BtP.set_low.eq(B(), d, k, wt, v, m)) :
    {Bt.BitTree.get_low_or(~B(), ~Word.zero(8n), d, k, wj, _) == Bt.BitTree.get_low_or(~B(), ~Word.zero(8n), d, k, wj, m) : B()}
  %Equal.sym(Word(d), Sd.Word.low(d, k, wt), N.from(d, t), N.low(t, d, k)) :
    {Bt.BitTree.get_low_or(~B(), ~Word.zero(8n), d, k, wj, Bt.BitTree.set(B(), d, _, v, m)) == Bt.BitTree.get_low_or(~B(), ~Word.zero(8n), d, k, wj, m) : B()}
  %Equal.sym(B(), Bt.BitTree.get_low_or(~B(), ~Word.zero(8n), d, k, wj, Bt.BitTree.set(B(), d, N.from(d, t), v, m)), Bt.BitTree.get_or(~B(), ~Word.zero(8n), d, Sd.Word.low(d, k, wj), Bt.BitTree.set(B(), d, N.from(d, t), v, m)),
    BtP.get_low_or.eq(~B(), ~Word.zero(8n), d, k, wj, Bt.BitTree.set(B(), d, N.from(d, t), v, m))) : {_ == Bt.BitTree.get_low_or(~B(), ~Word.zero(8n), d, k, wj, m) : B()}
  %Equal.sym(B(), Bt.BitTree.get_low_or(~B(), ~Word.zero(8n), d, k, wj, m), Bt.BitTree.get_or(~B(), ~Word.zero(8n), d, Sd.Word.low(d, k, wj), m), BtP.get_low_or.eq(~B(), ~Word.zero(8n), d, k, wj, m)) :
    {Bt.BitTree.get_or(~B(), ~Word.zero(8n), d, Sd.Word.low(d, k, wj), Bt.BitTree.set(B(), d, N.from(d, t), v, m)) == _ : B()}
  %Equal.sym(Word(d), Sd.Word.low(d, k, wj), N.from(d, j), N.low(j, d, k)) : {Bt.BitTree.get_or(~B(), ~Word.zero(8n), d, _, Bt.BitTree.set(B(), d, N.from(d, t), v, m)) == Bt.BitTree.get_or(~B(), ~Word.zero(8n), d, _, m) : B()}
  BtP.get_or.other(~B(), ~Word.zero(8n), d, N.from(d, j), N.from(d, t), v, m,
    (%Equal.sym(Cmp, Word.cmp(d, N.from(d, j), N.from(d, t)), Nat.cmp(j, t), Q.cmp(d, j, t, hj, ht)) : {Cmp.is_eq(_) == False{} : Bool}; h))

def other.fit(w: Bool, +j: Nat, +t: Nat, +m: Mm.Wasm.Bytes(), +v: B(), +hj: {N.fits(Nat.add(Bits(w), 16n), j) == True{} : Bool}, +ht: {N.fits(Nat.add(Bits(w), 16n), t) == True{} : Bool}, +h: {Nat.is_eq(j, t) == False{} : Bool}) ->
  {Mm.Wasm.Bytes.get(w, N.from(64n, j), Mm.Wasm.Bytes.set(w, N.from(64n, t), m, v)) == Mm.Wasm.Bytes.get(w, N.from(64n, j), m) : B()}:
  match w:
    case True{}:
      other.go(64n, 0n, j, t, m, v, hj, ht, h)
    case False{}:
      other.go(32n, 32n, j, t, m, v, hj, ht, h)

# w stays a variable here: a checker that knows it counts to 2^48
def other(+w: Bool, +j: Nat, +t: Nat, +p: Word(64n), +m: Mm.Wasm.Bytes(), +v: B(), +hp: Capped(Bits(w), p), +hj: {Nat.is_lt(j, Size(p)) == True{} : Bool}, +ht: {Nat.is_lt(t, Size(p)) == True{} : Bool}, +h: {Nat.is_eq(j, t) == False{} : Bool}) ->
  {Mm.Wasm.Bytes.get(w, N.from(64n, j), Mm.Wasm.Bytes.set(w, N.from(64n, t), m, v)) == Mm.Wasm.Bytes.get(w, N.from(64n, j), m) : B()}:
  other.fit(w, j, t, m, v, near(Bits(w), j, p, hp, hj), near(Bits(w), t, p, hp, ht), h)

# The bytes
# ---------

# each byte of the p pages that is not safe to write is in b2 as it is in b
def Same(+live: H.Live, +w: Bool, +p: Word(64n), +b: Mm.Wasm.Bytes(), +b2: Mm.Wasm.Bytes()) -> Type:
  @+j: Nat -> @+hj: {Nat.is_lt(j, Size(p)) == True{} : Bool} -> @+no: {H.Live.safe(live, j, 1n) == False{} : Bool} -> {Mm.Wasm.Bytes.get(w, N.from(64n, j), b2) == Mm.Wasm.Bytes.get(w, N.from(64n, j), b) : B()}

def same.refl(-live: H.Live, -w: Bool, -p: Word(64n), -b: Mm.Wasm.Bytes()) -> Same(live, w, p, b, b):
  j => hj => no => {==}

def same.trans(-live: H.Live, -w: Bool, -p: Word(64n), -a: Mm.Wasm.Bytes(), -b: Mm.Wasm.Bytes(), -c: Mm.Wasm.Bytes(), f: Same(live, w, p, a, b), g: Same(live, w, p, b, c)) -> Same(live, w, p, a, c):
  +j => +hj => +no => Equal.trans(B(), Mm.Wasm.Bytes.get(w, N.from(64n, j), c), Mm.Wasm.Bytes.get(w, N.from(64n, j), b), Mm.Wasm.Bytes.get(w, N.from(64n, j), a), g(j)(hj)(no), f(j)(hj)(no))

def one(+live: H.Live, +w: Bool, +p: Word(64n), +b: Mm.Wasm.Bytes(), +t: Nat, +v: B(), +hp: Capped(Bits(w), p), +ht: {Nat.is_lt(t, Size(p)) == True{} : Bool}, +hs: {H.Live.safe(live, t, 1n) == True{} : Bool}) ->
  Same(live, w, p, b, Mm.Wasm.Bytes.set(w, N.from(64n, t), b, v)):
  +j => +hj => +no => other(w, j, t, p, b, v, hp, hj, ht, Pt.apart(live, j, t, no, hs))

# the first of 1 + q bytes from t, and the rest
def first.in(+t: Nat, +q: Nat, +s: Nat, h: {Nat.is_le(Nat.add(t, 1n+q), s) == True{} : Bool}) -> {Nat.is_lt(t, s) == True{} : Bool}:
  K.le.lt(t, s, K.le.trans(1n+t, 1n+Nat.add(t, q), s, K.le.add(t, q), (%K.add.succ(t, q) : {Nat.is_le(_, s) == True{} : Bool}; h)))

def rest.in(+t: Nat, +q: Nat, +s: Nat, h: {Nat.is_le(Nat.add(t, 1n+q), s) == True{} : Bool}) -> {Nat.is_le(Nat.add(1n+t, q), s) == True{} : Bool}:
  %K.add.succ(t, q) : {Nat.is_le(_, s) == True{} : Bool}
  h

def first.safe(+live: H.Live, +t: Nat, +q: Nat, h: {H.Live.safe(live, t, 1n+q) == True{} : Bool}) -> {H.Live.safe(live, t, 1n) == True{} : Bool}:
  %K.add.zero(t) : {H.Live.safe(live, _, 1n) == True{} : Bool}
  Pt.part(live, t, 1n+q, 0n, 1n, K.le.of_zero(q), h)

def rest.safe(+live: H.Live, +t: Nat, +q: Nat, h: {H.Live.safe(live, t, 1n+q) == True{} : Bool}) -> {H.Live.safe(live, 1n+t, q) == True{} : Bool}:
  %K.add.zero(t) : {H.Live.safe(live, 1n+_, q) == True{} : Bool}
  %K.add.succ(t, 0n) : {H.Live.safe(live, _, q) == True{} : Bool}
  Pt.part(live, t, 1n+q, 1n, q, K.le.refl(q), h)

def bytes(k: Nat, +live: H.Live, +w: Bool, +p: Word(64n), +b: Mm.Wasm.Bytes(), +t: Nat, v: Word(Mm.Wasm.Bytes.bits(k)), +hp: Capped(Bits(w), p), +hb: {Nat.is_le(Nat.add(t, k), Size(p)) == True{} : Bool}, +hs: {H.Live.safe(live, t, k) == True{} : Bool}) ->
  Same(live, w, p, b, Mm.Wasm.Bytes.write(k, w, N.from(64n, t), b, v)):
  match k:
    case 0n:
      same.refl(live, w, p, b)
    case 1n++q:
      match v:
        case WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, WCon{+b7, +hi}}}}}}}}:
          +x: B() = WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}}
          same.trans(live, w, p, b, Mm.Wasm.Bytes.set(w, N.from(64n, t), b, x), Mm.Wasm.Bytes.write(q, w, N.from(64n, 1n+t), Mm.Wasm.Bytes.set(w, N.from(64n, t), b, x), hi),
            one(live, w, p, b, t, x, hp, first.in(t, q, Size(p), hb), first.safe(live, t, q, hs)),
            bytes(q, live, w, p, Mm.Wasm.Bytes.set(w, N.from(64n, t), b, x), 1n+t, hi, hp, rest.in(t, q, Size(p), hb), rest.safe(live, t, q, hs)))

# A bulk write
# ------------

def MR() -> Data:
  Maybe<&2, Mm.Wasm.Mem.Run>

def Iter(n: Nat, r: MR()) -> MR():
  Tm.iter(~Mm.Wasm.Mem.Run, ~Mm.Wasm.Mem.Run.step, n, r)

def Ran(+live: H.Live, +w: Bool, +p: Word(64n), +b: Mm.Wasm.Bytes(), r: MR()) -> Type:
  match r:
    case None{}:
      Unit
    case Some{Mm.Wasm.Mem.Run{+w2, _, +b2, _}}:
      {w == w2 : Bool} & Same(live, w, p, b, b2)

def ran.trans(r: MR(), -live: H.Live, -w: Bool, -p: Word(64n), -b: Mm.Wasm.Bytes(), -c: Mm.Wasm.Bytes(), f: Same(live, w, p, b, c), g: Ran(live, w, p, c, r)) -> Ran(live, w, p, b, r):
  match r:
    case None{}:
      Unit{}
    case Some{Mm.Wasm.Mem.Run{+w2, _, +b2, _}}:
      (e, h) = g
      (e, same.trans(live, w, p, b, c, b2, f, h))

def ran(n: Nat, +live: H.Live, +w: Bool, +p: Word(64n), +b: Mm.Wasm.Bytes(), +t: Nat, s: Mm.Wasm.Mem.Src, +hp: Capped(Bits(w), p), +hb: {Nat.is_le(Nat.add(t, n), Size(p)) == True{} : Bool}, +hs: {H.Live.safe(live, t, n) == True{} : Bool}) ->
  Ran(live, w, p, b, Iter(n, Some{Mm.Wasm.Mem.Run{w, N.from(64n, t), b, s}})):
  match n s:
    case 0n _:
      ({==}, same.refl(live, w, p, b))
    case 1n++q Mm.Wasm.Mem.Src.byte{+x}:
      +c = Mm.Wasm.Bytes.set(w, N.from(64n, t), b, x)
      +s2: Mm.Wasm.Mem.Src = Mm.Wasm.Mem.Src.byte{x}
      ran.trans(Iter(q, Some{Mm.Wasm.Mem.Run{w, N.from(64n, 1n+t), c, s2}}), live, w, p, b, c, one(live, w, p, b, t, x, hp, first.in(t, q, Size(p), hb), first.safe(live, t, q, hs)),
        ran(q, live, w, p, c, 1n+t, s2, hp, rest.in(t, q, Size(p), hb), rest.safe(live, t, q, hs)))
    case 1n++q Mm.Wasm.Mem.Src.bytes{+sw, +sa, +sm}:
      +x = Mm.Wasm.Bytes.get(sw, sa, sm)
      +c = Mm.Wasm.Bytes.set(w, N.from(64n, t), b, x)
      +s2: Mm.Wasm.Mem.Src = Mm.Wasm.Mem.Src.bytes{sw, Word.inc(64n, sa), sm}
      ran.trans(Iter(q, Some{Mm.Wasm.Mem.Run{w, N.from(64n, 1n+t), c, s2}}), live, w, p, b, c, one(live, w, p, b, t, x, hp, first.in(t, q, Size(p), hb), first.safe(live, t, q, hs)),
        ran(q, live, w, p, c, 1n+t, s2, hp, rest.in(t, q, Size(p), hb), rest.safe(live, t, q, hs)))
    case 1n++q Mm.Wasm.Mem.Src.list{Nil{}}:
      %Equal.sym(MR(), Iter(q, None{}), None{}, Tm.iter.none(~Mm.Wasm.Mem.Run, ~Mm.Wasm.Mem.Run.step, q)) : Ran(live, w, p, b, _)
      Unit{}
    case 1n++q Mm.Wasm.Mem.Src.list{Con{+x, +xs}}:
      +c = Mm.Wasm.Bytes.set(w, N.from(64n, t), b, x)
      +s2: Mm.Wasm.Mem.Src = Mm.Wasm.Mem.Src.list{xs}
      ran.trans(Iter(q, Some{Mm.Wasm.Mem.Run{w, N.from(64n, 1n+t), c, s2}}), live, w, p, b, c, one(live, w, p, b, t, x, hp, first.in(t, q, Size(p), hb), first.safe(live, t, q, hs)),
        ran(q, live, w, p, c, 1n+t, s2, hp, rest.in(t, q, Size(p), hb), rest.safe(live, t, q, hs)))

# Two memories
# ------------

# m2 is m after some writes to safe bytes and some grows
def Kept(+live: H.Live, m: Mm.Wasm.Mem, m2: Mm.Wasm.Mem) -> Type:
  match m m2:
    case Mm.Wasm.Mem{+w, +p, _, +b} Mm.Wasm.Mem{+w2, +p2, _, +b2}:
      K.P2({w == w2 : Bool}, K.P2({Nat.is_le(N.to(64n, p), N.to(64n, p2)) == True{} : Bool}, Capped(Bits(w), p2))) & Same(live, w, p, b, b2)

# the same, of a memory that may not be there
def Keeps(+live: H.Live, m: Maybe<&2, Mm.Wasm.Mem>, m2: Maybe<&2, Mm.Wasm.Mem>) -> Type:
  match m m2:
    case None{} None{}:
      Unit
    case Some{a} Some{b}:
      Kept(live, a, b)
    case _ _:
      Empty

def Sized(m: Maybe<&2, Mm.Wasm.Mem>) -> Data:
  match m:
    case None{}:
      Unit
    case Some{x}:
      Mem.sized(x)

# the result of a write, if there is one
def Made(+live: H.Live, +m: Mm.Wasm.Mem, r: Maybe<&2, Mm.Wasm.Mem>) -> Type:
  match r:
    case None{}:
      Unit
    case Some{m2}:
      Kept(live, m, m2)

def kept.of(-live: H.Live, +w: Bool, +p: Word(64n), -x: Maybe<&2, Word(64n)>, -x2: Maybe<&2, Word(64n)>, -b: Mm.Wasm.Bytes(), -b2: Mm.Wasm.Bytes(), +hp: Capped(Bits(w), p), h: Same(live, w, p, b, b2)) -> Kept(live, Mm.Wasm.Mem{w, p, x, b}, Mm.Wasm.Mem{w, p, x2, b2}):
  (({==}, (K.le.refl(N.to(64n, p)), hp)), h)

def kept.refl(-live: H.Live, m: Mm.Wasm.Mem, h: Mem.sized(m)) -> Kept(live, m, m):
  match m:
    case Mm.Wasm.Mem{+w, +p, +x, +b}:
      kept.of(live, w, p, x, x, b, b, h, same.refl(live, w, p, b))

def lt.size(+j: Nat, +p: Word(64n), +p2: Word(64n), hj: {Nat.is_lt(j, Size(p)) == True{} : Bool}, +l: {Nat.is_le(N.to(64n, p), N.to(64n, p2)) == True{} : Bool}) -> {Nat.is_lt(j, Size(p2)) == True{} : Bool}:
  K.lt.le.lt(j, Size(p), Size(p2), hj, Dou.times2.le(16n, N.to(64n, p), N.to(64n, p2), l))

def kept.join(-live: H.Live, -w: Bool, -w1: Bool, -w2: Bool, +p: Word(64n), +p1: Word(64n), +p2: Word(64n), -x: Mm.Wasm.Bytes(), -x1: Mm.Wasm.Bytes(), -x2: Mm.Wasm.Bytes(), +e: {w == w1 : Bool}, +l: {Nat.is_le(N.to(64n, p), N.to(64n, p1)) == True{} : Bool}, h: Same(live, w, p, x, x1),
  d: K.P2({w1 == w2 : Bool}, K.P2({Nat.is_le(N.to(64n, p1), N.to(64n, p2)) == True{} : Bool}, Capped(Bits(w1), p2))), k: Same(live, w1, p1, x1, x2)) ->
  K.P2({w == w2 : Bool}, K.P2({Nat.is_le(N.to(64n, p), N.to(64n, p2)) == True{} : Bool}, Capped(Bits(w), p2))) & Same(live, w, p, x, x2):
  (e2, (l2, c)) = d
  +back = Equal.sym(Bool, w, w1, e)
  ((Equal.trans(Bool, w, w1, w2, e, e2), (K.le.trans(N.to(64n, p), N.to(64n, p1), N.to(64n, p2), l, l2), (%back : Capped(Bits(_), p2); c))),
    +j => +hj => +no => Equal.trans(B(), Mm.Wasm.Bytes.get(w, N.from(64n, j), x2), Mm.Wasm.Bytes.get(w, N.from(64n, j), x1), Mm.Wasm.Bytes.get(w, N.from(64n, j), x),
      (%back : {Mm.Wasm.Bytes.get(_, N.from(64n, j), x2) == Mm.Wasm.Bytes.get(_, N.from(64n, j), x1) : B()}; k(j)(lt.size(j, p, p1, hj, l))(no)), h(j)(hj)(no)))

def kept.trans(-live: H.Live, a: Mm.Wasm.Mem, b: Mm.Wasm.Mem, c: Mm.Wasm.Mem, f: Kept(live, a, b), g: Kept(live, b, c)) -> Kept(live, a, c):
  match a b c:
    case Mm.Wasm.Mem{+w, +p, _, +x} Mm.Wasm.Mem{+w1, +p1, _, +x1} Mm.Wasm.Mem{+w2, +p2, _, +x2}:
      ((e, (+l, _)), h) = f
      (d, k) = g
      kept.join(live, w, w1, w2, p, p1, p2, x, x1, x2, e, l, h, d, k)

def keeps.trans(-live: H.Live, a: Maybe<&2, Mm.Wasm.Mem>, b: Maybe<&2, Mm.Wasm.Mem>, c: Maybe<&2, Mm.Wasm.Mem>, f: Keeps(live, a, b), g: Keeps(live, b, c)) -> Keeps(live, a, c):
  match a b c:
    case None{} None{} None{}:
      Unit{}
    case Some{+x} Some{+y} Some{+z}:
      kept.trans(live, x, y, z, f, g)
    case None{} None{} Some{_}:
      g
    case None{} Some{_} None{}:
      Unit{}
    case None{} Some{_} Some{_}:
      Empty.absurd(Empty, f)
    case Some{_} None{} None{}:
      f
    case Some{x} None{} Some{z}:
      Empty.absurd(Kept(live, x, z), f)
    case Some{_} Some{_} None{}:
      g

def keeps.refl(-live: H.Live, m: Maybe<&2, Mm.Wasm.Mem>, h: Sized(m)) -> Keeps(live, m, m):
  match m:
    case None{}:
      Unit{}
    case Some{+x}:
      kept.refl(live, x, h)

def keeps.sized(-live: H.Live, m: Maybe<&2, Mm.Wasm.Mem>, m2: Maybe<&2, Mm.Wasm.Mem>, h: Keeps(live, m, m2)) -> Sized(m2):
  match m m2:
    case None{} None{}:
      Unit{}
    case Some{Mm.Wasm.Mem{+w, +p, _, +b}} Some{Mm.Wasm.Mem{+w2, +p2, _, +b2}}:
      ((e, (_, c)), _) = h
      %e : Capped(Bits(_), p2)
      c
    case None{} Some{x}:
      Empty.absurd(Mem.sized(x), h)
    case Some{_} None{}:
      Unit{}
