# The host writes the input of a slice only to safe bytes
# =======================================================
#
# Wasm.project of the pair writes the input, and Wasm.unmap writes zeros over it. Both go to the bytes that Live.safe was asked for.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/nat.bend as Nt
import ../../../../Shared/proofs/u32.bend as U32p
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/proofs/sums.bend as U
import ../../../Pair/Model/host.bend as H
import ../../Link/proofs/turn_size.bend as Ts
import ../shared/shared/memory.bend as Mm
import ../shared/exec.bend as Ex
import ../impl.bend as W
import ../host.bend as Wh
import ./keep.bend as Kp
import ./narrow.bend as Nr
import ./writes.bend as Wr

def Bs() -> Data:
  List<&2, Word(8n)>

def Len(xs: Bs()) -> Nat:
  List.length(&2, Word(8n), xs)

# Lengths
# -------

def clear.length(xs: Bs()) -> {Len(H.InputImage.clear(xs)) == Len(xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, n => 1n+n, Len(H.InputImage.clear(rest)), Len(rest), clear.length(rest))

def length.of(ok: Bool, +m: Nat, +n: U32, +f: {N.fits(32n, m) == ok : Bool}, e: {Ts.Number(ok, m) == Some{n} : Maybe<&2, U32>}) -> {m == U32.to_nat(n) : Nat}:
  match ok:
    case True{}:
      %K.some.inj(U32, U.U(m), n, e) : {m == U32.to_nat(_) : Nat}
      Equal.sym(Nat, U32.to_nat(U.U(m)), m, U32p.to.from(m, f))
    case False{}:
      K.none.some(U32, {m == U32.to_nat(n) : Nat}, n, e)

def length(+xs: Bs(), +n: U32, +e: {W.Wasm.length32(xs) == Some{n} : Maybe<&2, U32>}) -> {Len(xs) == U32.to_nat(n) : Nat}:
  length.of(N.fits(32n, Len(xs)), Len(xs), n, {==}, (%Ts.length(xs) : {_ == Some{n} : Maybe<&2, U32>}; e))

# One less
# --------

def Pred(+n: Nat, +w: Word(n), r: Maybe<&2, Word(n)>) -> Data:
  match r:
    case None{}:
      {N.to(n, w) == 0n : Nat}
    case Some{+v}:
      {N.to(n, w) == 1n+N.to(n, v) : Nat}

def pred.low(+p: Nat, +t: Word(p), r: Maybe<&2, Word(p)>, +h: Pred(p, t, r)) -> Pred(1n+p, WCon{False{}, t}, Mm.Word.pred.of(p, r)):
  match r:
    case None{}:
      %Equal.sym(Nat, N.to(p, t), 0n, h) : {Nat.double(_) == 0n : Nat}
      {==}
    case Some{+v}:
      %Equal.sym(Nat, N.to(p, t), 1n+N.to(p, v), h) : {Nat.double(_) == 2n+Nat.double(N.to(p, v)) : Nat}
      {==}

def pred.to(n: Nat, w: Word(n)) -> Pred(n, w, Mm.Word.pred(n, w)):
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+_ WCon{True{}, _}:
      {==}
    case 1n++p WCon{False{}, +t}:
      pred.low(p, t, Mm.Word.pred(p, t), pred.to(p, t))

# Bytes with a room
# -----------------

# the room that is left from t to the end of p pages
def Room(+p: Word(64n), +t: Nat, r: Maybe<&2, Word(80n)>) -> Data:
  match r:
    case None{}:
      Unit
    case Some{+v}:
      {Nat.add(t, N.to(80n, v)) == Kp.Size(p) : Nat}

def Got(+live: H.Live, +w: Bool, +p: Word(64n), +b: Mm.Wasm.Bytes(), r: Maybe<&2, Mm.Wasm.Bytes()>) -> Type:
  match r:
    case None{}:
      Unit
    case Some{+b2}:
      Kp.Same(live, w, p, b, b2)

def got.trans(r: Maybe<&2, Mm.Wasm.Bytes()>, -live: H.Live, -w: Bool, -p: Word(64n), -b: Mm.Wasm.Bytes(), -c: Mm.Wasm.Bytes(), f: Kp.Same(live, w, p, b, c), g: Got(live, w, p, c, r)) -> Got(live, w, p, b, r):
  match r:
    case None{}:
      Unit{}
    case Some{+b2}:
      Kp.same.trans(live, w, p, b, c, b2, f, g)

def write.rest(r2: Maybe<&2, Word(80n)>, rest: Bs(), +live: H.Live, +w: Bool, +p: Word(64n), +t: Nat, +b: Mm.Wasm.Bytes(), +x: Word(8n), +r: Word(80n), +hp: Kp.Capped(Kp.Bits(w), p), +hr: {Nat.add(t, N.to(80n, r)) == Kp.Size(p) : Nat}, +hd: Pred(80n, r, r2),
  +hs: {H.Live.safe(live, t, 1n) == True{} : Bool}, ih: Room(p, 1n+t, r2) -> Got(live, w, p, Mm.Wasm.Bytes.set(w, N.from(64n, t), b, x), Mm.Wasm.Mem.write.go(rest, r2, w, N.from(64n, 1n+t), Mm.Wasm.Bytes.set(w, N.from(64n, t), b, x)))) ->
  Got(live, w, p, b, Mm.Wasm.Mem.write.go(rest, r2, w, N.from(64n, 1n+t), Mm.Wasm.Bytes.set(w, N.from(64n, t), b, x))):
  match r2 rest:
    case None{} Nil{}:
      Unit{}
    case None{} Con{_, _}:
      Unit{}
    case Some{+v} +rest2:
      +c = Mm.Wasm.Bytes.set(w, N.from(64n, t), b, x)
      +e: {Nat.add(t, 1n+N.to(80n, v)) == Kp.Size(p) : Nat} = (%hd : {Nat.add(t, _) == Kp.Size(p) : Nat}; hr)
      got.trans(Mm.Wasm.Mem.write.go(rest2, Some{v}, w, N.from(64n, 1n+t), c), live, w, p, b, c,
        Kp.one(live, w, p, b, t, x, hp, Kp.first.in(t, N.to(80n, v), Kp.Size(p), (%Equal.sym(Nat, Nat.add(t, 1n+N.to(80n, v)), Kp.Size(p), e) : {Nat.is_le(_, Kp.Size(p)) == True{} : Bool}; K.le.refl(Kp.Size(p)))), hs),
        ih((%K.add.succ(t, N.to(80n, v)) : {_ == Kp.Size(p) : Nat}; e)))

def write.go(xs: Bs(), r: Maybe<&2, Word(80n)>, +live: H.Live, +w: Bool, +p: Word(64n), +t: Nat, +b: Mm.Wasm.Bytes(), +hp: Kp.Capped(Kp.Bits(w), p), +hr: Room(p, t, r), +hs: {H.Live.safe(live, t, Len(xs)) == True{} : Bool}) ->
  Got(live, w, p, b, Mm.Wasm.Mem.write.go(xs, r, w, N.from(64n, t), b)):
  match xs r:
    case Nil{} None{}:
      Unit{}
    case Nil{} Some{_}:
      Kp.same.refl(live, w, p, b)
    case Con{_, _} None{}:
      Unit{}
    case Con{+x, +rest} Some{+v}:
      write.rest(Mm.Word.pred(80n, v), rest, live, w, p, t, b, x, v, hp, hr, pred.to(80n, v), Kp.first.safe(live, t, Len(rest), hs),
        +h => write.go(rest, Mm.Word.pred(80n, v), live, w, p, 1n+t, Mm.Wasm.Bytes.set(w, N.from(64n, t), b, x), hp, h, Kp.rest.safe(live, t, Len(rest), hs)))

def wide.from(+a: Word(64n)) -> {Mm.Wasm.Mem.wide(a) == N.from(80n, N.to(64n, a)) : Word(80n)}:
  %Q.inc.to(64n, a) : {Mm.Wasm.Mem.wide(_) == N.from(80n, N.to(64n, a)) : Word(80n)}
  Kp.number(N.to(64n, a), Dou.fits.to(64n, a))

def size.from(+p: Word(64n)) -> {Mm.Wasm.Mem.size_bytes(p) == N.from(80n, Kp.Size(p)) : Word(80n)}:
  %Kp.size.word(p) : {Mm.Wasm.Mem.size_bytes(p) == N.from(80n, _) : Word(80n)}
  Equal.sym(Word(80n), N.from(80n, N.to(80n, Mm.Wasm.Mem.size_bytes(p))), Mm.Wasm.Mem.size_bytes(p), Q.inc.to(80n, Mm.Wasm.Mem.size_bytes(p)))

def before.end(+p: Word(64n), +a: Word(64n), +e: {Cmp.is_le(Word.cmp(80n, Mm.Wasm.Mem.wide(a), Mm.Wasm.Mem.size_bytes(p))) == True{} : Bool}) -> {Nat.is_le(N.to(64n, a), Kp.Size(p)) == True{} : Bool}:
  %Kp.size.word(p) : {Nat.is_le(N.to(64n, a), _) == True{} : Bool}
  %N.to.pad(64n, 16n, a) : {Nat.is_le(_, N.to(80n, Mm.Wasm.Mem.size_bytes(p))) == True{} : Bool}
  %Q.cmp.to(80n, Mm.Wasm.Mem.wide(a), Mm.Wasm.Mem.size_bytes(p)) : {Cmp.is_le(_) == True{} : Bool}
  e

def room.of(ok: Bool, +p: Word(64n), +a: Word(64n), +e: {Cmp.is_le(Word.cmp(80n, Mm.Wasm.Mem.wide(a), Mm.Wasm.Mem.size_bytes(p))) == ok : Bool}) -> Room(p, N.to(64n, a), Mm.Wasm.Mem.write.room(ok, Mm.Wasm.Mem.size_bytes(p), Mm.Wasm.Mem.wide(a))):
  match ok:
    case True{}:
      +t = N.to(64n, a)
      +s = Kp.Size(p)
      +l = before.end(p, a, e)
      %Equal.sym(Word(80n), Mm.Wasm.Mem.size_bytes(p), N.from(80n, s), size.from(p)) : {Nat.add(t, N.to(80n, Word.sub(80n, _, Mm.Wasm.Mem.wide(a)))) == s : Nat}
      %Equal.sym(Word(80n), Mm.Wasm.Mem.wide(a), N.from(80n, t), wide.from(a)) : {Nat.add(t, N.to(80n, Word.sub(80n, N.from(80n, s), _))) == s : Nat}
      %Equal.sym(Word(80n), Word.sub(80n, N.from(80n, s), N.from(80n, t)), N.from(80n, Nat.sub(s, t)), N.sub.le(s, t, 80n, l)) : {Nat.add(t, N.to(80n, _)) == s : Nat}
      +f: {N.fits(80n, s) == True{} : Bool} = (%Kp.size.word(p) : {N.fits(80n, _) == True{} : Bool}; Dou.fits.to(80n, Mm.Wasm.Mem.size_bytes(p)))
      %Equal.sym(Nat, N.to(80n, N.from(80n, Nat.sub(s, t))), Nat.sub(s, t), N.fits.eq(80n, Nat.sub(s, t), N.fits.le(80n, Nat.sub(s, t), s, K.sub.le(s, t), f))) : {Nat.add(t, _) == s : Nat}
      K.le.sub(t, s, l)
    case False{}:
      Unit{}

def done.made(r: Maybe<&2, Mm.Wasm.Bytes()>, -live: H.Live, +w: Bool, +p: Word(64n), -x: Maybe<&2, Word(64n)>, -b: Mm.Wasm.Bytes(), +hp: Kp.Capped(Kp.Bits(w), p), h: Got(live, w, p, b, r)) -> Kp.Made(live, Mm.Wasm.Mem{w, p, x, b}, Mm.Wasm.Mem.write.done(w, p, x, r)):
  match r:
    case None{}:
      Unit{}
    case Some{+b2}:
      Kp.kept.of(live, w, p, x, x, b, b2, hp, h)

# LEMMA: a write of a list of bytes
def mem.write(+live: H.Live, m: Mm.Wasm.Mem, +a: Word(64n), +xs: Bs(), +hp: Kp.Mem.sized(m), +hs: {H.Live.safe(live, N.to(64n, a), Len(xs)) == True{} : Bool}) -> Kp.Made(live, m, Mm.Wasm.Mem.write(m, a, xs)):
  match m:
    case Mm.Wasm.Mem{+w, +p, +x, +b}:
      +r: Maybe<&2, Word(80n)> = Mm.Wasm.Mem.write.room(Cmp.is_le(Word.cmp(80n, Mm.Wasm.Mem.wide(a), Mm.Wasm.Mem.size_bytes(p))), Mm.Wasm.Mem.size_bytes(p), Mm.Wasm.Mem.wide(a))
      done.made(Mm.Wasm.Mem.write.go(xs, r, w, a, b), live, w, p, x, b, hp,
        (%Q.inc.to(64n, a) : Got(live, w, p, b, Mm.Wasm.Mem.write.go(xs, r, w, _, b));
         write.go(xs, r, live, w, p, N.to(64n, a), b, hp, room.of(Cmp.is_le(Word.cmp(80n, Mm.Wasm.Mem.wide(a), Mm.Wasm.Mem.size_bytes(p))), p, a, {==}), hs)))

# The input
# ---------

def wide.safe(+live: H.Live, +a: U32, +n: Nat, h: {H.Live.safe(live, U32.to_nat(a), n) == True{} : Bool}) -> {H.Live.safe(live, N.to(64n, Ex.Wasm.w64(a)), n) == True{} : Bool}:
  %Equal.sym(Nat, N.to(64n, Ex.Wasm.w64(a)), U32.to_nat(a), Wr.wide.u32(a)) : {H.Live.safe(live, _, n) == True{} : Bool}
  h

def project.if(ok: Bool, +live: H.Live, +p: Word(64n), +x: Maybe<&2, Word(64n)>, +b: Mm.Wasm.Bytes(), +a: U32, +n: U32, +xs: Bs(), +hp: Kp.Capped(16n, p), +hn: {Len(xs) == U32.to_nat(n) : Nat}, +hs: {H.Live.safe(live, U32.to_nat(a), U32.to_nat(n)) == True{} : Bool},
  +e: {Ex.Wasm.fits(Ex.Wasm.u32(p), a, n) == ok : Bool}) ->
  Kp.Made(live, Mm.Wasm.Mem{False{}, p, x, b}, Bool.pick(Maybe<&2, Mm.Wasm.Mem>, ok, Some{Mm.Wasm.Mem{False{}, p, x, Ex.Wasm.write.bytes(xs, a, b)}}, None{})):
  match ok:
    case True{}:
      Kp.kept.of(live, False{}, p, x, x, b, Ex.Wasm.write.bytes(xs, a, b), hp,
        (%Nt.from.to(a) : Kp.Same(live, False{}, p, b, Ex.Wasm.write.bytes(xs, _, b));
         Wr.list.narrow(xs, U32.to_nat(n), live, p, b, U32.to_nat(a), hp, hn, (%Wr.pages.u32(p, hp) : {Nat.is_le(Nat.add(U32.to_nat(a), U32.to_nat(n)), Q.times2(16n, _)) == True{} : Bool}; Nr.fits(Ex.Wasm.u32(p), a, n, e)), hs)))
    case False{}:
      Unit{}

# LEMMA
def project(+live: H.Live, m: Mm.Wasm.Mem, +a: U32, +n: U32, +xs: Bs(), +hp: Kp.Mem.sized(m), +hn: {Len(xs) == U32.to_nat(n) : Nat}, +hs: {H.Live.safe(live, U32.to_nat(a), U32.to_nat(n)) == True{} : Bool}) -> Kp.Made(live, m, Wh.Wasm.project(Some{m}, a, n, xs)):
  match m:
    case Mm.Wasm.Mem{False{}, +p, +x, +b}:
      project.if(Ex.Wasm.fits(Ex.Wasm.u32(p), a, n), live, p, x, b, a, n, xs, hp, hn, hs, {==})
    case Mm.Wasm.Mem{True{}, +p, +x, +b}:
      mem.write(live, Mm.Wasm.Mem{True{}, p, x, b}, Ex.Wasm.w64(a), xs, hp, wide.safe(live, a, Len(xs), (%Equal.sym(Nat, Len(xs), U32.to_nat(n), hn) : {H.Live.safe(live, U32.to_nat(a), _) == True{} : Bool}; hs)))

# LEMMA: the zeros that go over the input
def cleared(+live: H.Live, +m: Mm.Wasm.Mem, +a: U32, +xs: Bs(), +hp: Kp.Mem.sized(m), +hs: {H.Live.safe(live, U32.to_nat(a), Len(xs)) == True{} : Bool}) -> Kp.Made(live, m, Mm.Wasm.Mem.write(m, Ex.Wasm.w64(a), H.InputImage.clear(xs))):
  mem.write(live, m, Ex.Wasm.w64(a), H.InputImage.clear(xs), hp, wide.safe(live, a, Len(H.InputImage.clear(xs)), (%Equal.sym(Nat, Len(H.InputImage.clear(xs)), Len(xs), clear.length(xs)) : {H.Live.safe(live, U32.to_nat(a), _) == True{} : Bool}; hs)))
