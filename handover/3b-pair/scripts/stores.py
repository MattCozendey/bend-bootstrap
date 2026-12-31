head=r'''# A store writes only bytes that are safe to write
# ===============================================
#
# The guard Wasm.access of the pair asks for the bytes of each store, fill, copy and init. This is what it buys: the memory that the pair shares keeps every other byte.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/nat.bend as Nt
import ../../../../Shared/proofs/half.bend as Hf
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/proofs/sums.bend as U
import ../../../../Shared/proofs/word.bend as W
import ../../../../Shared/proofs/times.bend as Tm
import ../../shared/proofs/mem.bend as M
import ../../shared/proofs/host.bend as Ho
import ../../../Pair/Model/host.bend as H
import ../../../Pair/proofs/parts.bend as Pt
import ../shared/shared/syntax.bend as Sx
import ../shared/shared/memory.bend as Mm
import ../shared/exec.bend as Ex
import ../host.bend as Wh
import ./keep.bend as Kp
import ./narrow.bend as Nr
import ./still.bend as St

def MM() -> Data:
  Maybe<&2, Mm.Wasm.Mem>

# The list of the memories
# ------------------------

def sub.back(+i: U32, +j: U32, +h: {U32.sub(i, 1) == U32.sub(j, 1) : U32}) -> {i == j : U32}:
  match i j:
    case U32{+a} U32{+b}:
      +o = N.from(32n, 1n)
      +e: {Word.sub(32n, a, o) == Word.sub(32n, b, o) : Word(32n)} = Equal.cong(U32, Word(32n), u => Hf.bits(u), U32.sub(U32{a}, 1), U32.sub(U32{b}, 1), h)
      Equal.cong(Word(32n), U32, w => U32{w}, a, b,
        (%N.sub.add(32n, a, o, True{}) : {_ == b : Word(32n)};
         %N.sub.add(32n, b, o, True{}) : {Word.adc(32n, Word.sub(32n, a, o), o, False{}, False{}) == _ : Word(32n)};
         %e : {Word.adc(32n, Word.sub(32n, a, o), o, False{}, False{}) == Word.adc(32n, _, o, False{}, False{}) : Word(32n)};
         {==}))

def sub.other.of(b: Bool, +i: U32, +j: U32, +h: {U32.is_eq(i, j) == False{} : Bool}, +e: {U32.is_eq(U32.sub(i, 1), U32.sub(j, 1)) == b : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      Equal.trans(Bool, True{}, U32.is_eq(i, j), False{},
        (%sub.back(i, j, Q.eq.of(U32.sub(i, 1), U32.sub(j, 1), e)) : {True{} == U32.is_eq(i, _) : Bool}; Equal.sym(Bool, U32.is_eq(i, i), True{}, Q.eq.same(i))), h)

def sub.other(+i: U32, +j: U32, +h: {U32.is_eq(i, j) == False{} : Bool}) -> {U32.is_eq(U32.sub(i, 1), U32.sub(j, 1)) == False{} : Bool}:
  sub.other.of(U32.is_eq(U32.sub(i, 1), U32.sub(j, 1)), i, j, h, {==})

def same.if(b: Bool, +i: U32, +x: Mm.Wasm.Mem, +y: Mm.Wasm.Mem, +m: Mm.Wasm.Mem, +rest: St.MS(), +e: {U32.is_zero(i) == b : Bool},
  h: {Ex.Wasm.at.if(Mm.Wasm.Mem, b, x, u => Ex.Wasm.at(Mm.Wasm.Mem, rest, U32.sub(i, 1))) == Some{m} : MM()},
  g: {Ex.Wasm.at(Mm.Wasm.Mem, rest, U32.sub(i, 1)) == Some{m} : MM()} -> {Ex.Wasm.at(Mm.Wasm.Mem, Ex.Wasm.put(Mm.Wasm.Mem, rest, U32.sub(i, 1), y), U32.sub(i, 1)) == Some{y} : MM()}) ->
  {Ex.Wasm.at(Mm.Wasm.Mem, Ex.Wasm.put.if(Mm.Wasm.Mem, b, x, y, rest, u => Ex.Wasm.put(Mm.Wasm.Mem, rest, U32.sub(i, 1), y)), i) == Some{y} : MM()}:
  match b:
    case True{}:
      %Equal.sym(Bool, U32.is_zero(i), True{}, e) : {Ex.Wasm.at.if(Mm.Wasm.Mem, _, y, u => Ex.Wasm.at(Mm.Wasm.Mem, rest, U32.sub(i, 1))) == Some{y} : MM()}
      {==}
    case False{}:
      %Equal.sym(Bool, U32.is_zero(i), False{}, e) : {Ex.Wasm.at.if(Mm.Wasm.Mem, _, x, u => Ex.Wasm.at(Mm.Wasm.Mem, Ex.Wasm.put(Mm.Wasm.Mem, rest, U32.sub(i, 1), y), U32.sub(i, 1))) == Some{y} : MM()}
      g(h)

def at.same(xs: St.MS(), +i: U32, +m: Mm.Wasm.Mem, +y: Mm.Wasm.Mem, h: {Ex.Wasm.at(Mm.Wasm.Mem, xs, i) == Some{m} : MM()}) -> {Ex.Wasm.at(Mm.Wasm.Mem, Ex.Wasm.put(Mm.Wasm.Mem, xs, i, y), i) == Some{y} : MM()}:
  match xs:
    case Nil{}:
      K.none.some(Mm.Wasm.Mem, {None{} == Some{y} : MM()}, m, h)
    case Con{+x, +rest}:
      same.if(U32.is_zero(i), i, x, y, m, rest, {==}, h, g => at.same(rest, U32.sub(i, 1), m, y, g))

def both.zero(+i: U32, +j: U32, -G: Data, hi: {U32.is_zero(i) == True{} : Bool}, hj: {U32.is_zero(j) == True{} : Bool}, h: {U32.is_eq(i, j) == False{} : Bool}) -> G:
  K.ft(G, (%Equal.sym(U32, i, 0, U.zero.eq(i, hi)) : {True{} == U32.is_eq(_, j) : Bool} ; {==}))

def other.if(b: Bool, c: Bool, +i: U32, +j: U32, +x: Mm.Wasm.Mem, +y: Mm.Wasm.Mem, +rest: St.MS(), +eb: {U32.is_zero(i) == b : Bool}, +ec: {U32.is_zero(j) == c : Bool}, +h: {U32.is_eq(i, j) == False{} : Bool},
  g: {Ex.Wasm.at(Mm.Wasm.Mem, Ex.Wasm.put(Mm.Wasm.Mem, rest, U32.sub(i, 1), y), U32.sub(j, 1)) == Ex.Wasm.at(Mm.Wasm.Mem, rest, U32.sub(j, 1)) : MM()}) ->
  {Ex.Wasm.at(Mm.Wasm.Mem, Ex.Wasm.put.if(Mm.Wasm.Mem, b, x, y, rest, u => Ex.Wasm.put(Mm.Wasm.Mem, rest, U32.sub(i, 1), y)), j) == Ex.Wasm.at.if(Mm.Wasm.Mem, c, x, u => Ex.Wasm.at(Mm.Wasm.Mem, rest, U32.sub(j, 1))) : MM()}:
  match b c:
    case True{} True{}:
      K.ft({Ex.Wasm.at(Mm.Wasm.Mem, Con{y, rest}, j) == Some{x} : MM()}, Equal.trans(Bool, True{}, U32.is_eq(i, j), False{}, zeros.eq(i, j, eb, ec), h))
    case True{} False{}:
      %Equal.sym(Bool, U32.is_zero(j), False{}, ec) : {Ex.Wasm.at.if(Mm.Wasm.Mem, _, y, u => Ex.Wasm.at(Mm.Wasm.Mem, rest, U32.sub(j, 1))) == Ex.Wasm.at(Mm.Wasm.Mem, rest, U32.sub(j, 1)) : MM()}
      {==}
    case False{} True{}:
      %Equal.sym(Bool, U32.is_zero(j), True{}, ec) : {Ex.Wasm.at.if(Mm.Wasm.Mem, _, x, u => Ex.Wasm.at(Mm.Wasm.Mem, Ex.Wasm.put(Mm.Wasm.Mem, rest, U32.sub(i, 1), y), U32.sub(j, 1))) == Some{x} : MM()}
      {==}
    case False{} False{}:
      %Equal.sym(Bool, U32.is_zero(j), False{}, ec) : {Ex.Wasm.at.if(Mm.Wasm.Mem, _, x, u => Ex.Wasm.at(Mm.Wasm.Mem, Ex.Wasm.put(Mm.Wasm.Mem, rest, U32.sub(i, 1), y), U32.sub(j, 1))) == Ex.Wasm.at(Mm.Wasm.Mem, rest, U32.sub(j, 1)) : MM()}
      g

def at.other(xs: St.MS(), +i: U32, +j: U32, +y: Mm.Wasm.Mem, +h: {U32.is_eq(i, j) == False{} : Bool}) -> {Ex.Wasm.at(Mm.Wasm.Mem, Ex.Wasm.put(Mm.Wasm.Mem, xs, i, y), j) == Ex.Wasm.at(Mm.Wasm.Mem, xs, j) : MM()}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      other.if(U32.is_zero(i), U32.is_zero(j), i, j, x, y, rest, {==}, {==}, h, at.other(rest, U32.sub(i, 1), U32.sub(j, 1), y, sub.other(i, j, h)))

# The store with a memory
# -----------------------

def mems.with(+s: Ex.Wasm.Store, +x: U32, +m: Mm.Wasm.Mem) -> {Ex.Wasm.Store.mems(Ex.Wasm.Store.with_mem(s, x, m)) == Ex.Wasm.put(Mm.Wasm.Mem, Ex.Wasm.Store.mems(s), x, m) : St.MS()}:
  match s:
    case Ex.Wasm.Store{_, _, _, _, _, _, _, _}:
      {==}

def mem.same(+s: Ex.Wasm.Store, +x: U32, +m: Mm.Wasm.Mem, +y: Mm.Wasm.Mem, h: {Ex.Wasm.Store.mem(s, x) == Some{m} : MM()}) -> {Ex.Wasm.Store.mem(Ex.Wasm.Store.with_mem(s, x, y), x) == Some{y} : MM()}:
  %Equal.sym(St.MS(), Ex.Wasm.Store.mems(Ex.Wasm.Store.with_mem(s, x, y)), Ex.Wasm.put(Mm.Wasm.Mem, Ex.Wasm.Store.mems(s), x, y), mems.with(s, x, y)) : {Ex.Wasm.at(Mm.Wasm.Mem, _, x) == Some{y} : MM()}
  at.same(Ex.Wasm.Store.mems(s), x, m, y, h)

def mem.other(+s: Ex.Wasm.Store, +x: U32, +ix: U32, +y: Mm.Wasm.Mem, h: {U32.is_eq(x, ix) == False{} : Bool}) -> {Ex.Wasm.Store.mem(Ex.Wasm.Store.with_mem(s, x, y), ix) == Ex.Wasm.Store.mem(s, ix) : MM()}:
  %Equal.sym(St.MS(), Ex.Wasm.Store.mems(Ex.Wasm.Store.with_mem(s, x, y)), Ex.Wasm.put(Mm.Wasm.Mem, Ex.Wasm.Store.mems(s), x, y), mems.with(s, x, y)) : {Ex.Wasm.at(Mm.Wasm.Mem, _, ix) == Ex.Wasm.Store.mem(s, ix) : MM()}
  at.other(Ex.Wasm.Store.mems(s), x, ix, y, h)

# what a step does to the shared memory, the one of the index ix
def To(+live: H.Live, +ix: U32, +s: Ex.Wasm.Store, +s2: Ex.Wasm.Store) -> Type:
  Kp.Keeps(live, Ex.Wasm.Store.mem(s, ix), Ex.Wasm.Store.mem(s2, ix))

def to.same(-live: H.Live, +ix: U32, +s: Ex.Wasm.Store, +s2: Ex.Wasm.Store, +z: Kp.Sized(Ex.Wasm.Store.mem(s, ix)), e: {Ex.Wasm.Store.mems(s2) == Ex.Wasm.Store.mems(s) : St.MS()}) -> To(live, ix, s, s2):
  %Equal.sym(St.MS(), Ex.Wasm.Store.mems(s2), Ex.Wasm.Store.mems(s), e) : Kp.Keeps(live, Ex.Wasm.Store.mem(s, ix), Ex.Wasm.at(Mm.Wasm.Mem, _, ix))
  Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)

def with.if(b: Bool, -live: H.Live, +ix: U32, +s: Ex.Wasm.Store, +x: U32, +m: Mm.Wasm.Mem, +y: Mm.Wasm.Mem, +z: Kp.Sized(Ex.Wasm.Store.mem(s, ix)), +h: {Ex.Wasm.Store.mem(s, x) == Some{m} : MM()}, +e: {U32.is_eq(ix, x) == b : Bool},
  k: {b == True{} : Bool} -> Kp.Kept(live, m, y)) -> To(live, ix, s, Ex.Wasm.Store.with_mem(s, x, y)):
  match b:
    case True{}:
      %Equal.sym(U32, ix, x, Q.eq.of(ix, x, e)) : Kp.Keeps(live, Ex.Wasm.Store.mem(s, _), Ex.Wasm.Store.mem(Ex.Wasm.Store.with_mem(s, x, y), _))
      %Equal.sym(MM(), Ex.Wasm.Store.mem(s, x), Some{m}, h) : Kp.Keeps(live, _, Ex.Wasm.Store.mem(Ex.Wasm.Store.with_mem(s, x, y), x))
      %Equal.sym(MM(), Ex.Wasm.Store.mem(Ex.Wasm.Store.with_mem(s, x, y), x), Some{y}, mem.same(s, x, m, y, h)) : Kp.Keeps(live, Some{m}, _)
      k({==})
    case False{}:
      %Equal.sym(MM(), Ex.Wasm.Store.mem(Ex.Wasm.Store.with_mem(s, x, y), ix), Ex.Wasm.Store.mem(s, ix), mem.other(s, x, ix, y, Q.eq.sym(ix, x, False{}, e))) : Kp.Keeps(live, Ex.Wasm.Store.mem(s, ix), _)
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)

# the store with y in the place of m, which is a write to the shared memory if x is its index
def with(-live: H.Live, +ix: U32, +s: Ex.Wasm.Store, +x: U32, +m: Mm.Wasm.Mem, +y: Mm.Wasm.Mem, +z: Kp.Sized(Ex.Wasm.Store.mem(s, ix)), +h: {Ex.Wasm.Store.mem(s, x) == Some{m} : MM()}, k: {U32.is_eq(ix, x) == True{} : Bool} -> Kp.Kept(live, m, y)) ->
  To(live, ix, s, Ex.Wasm.Store.with_mem(s, x, y)):
  with.if(U32.is_eq(ix, x), live, ix, s, x, m, y, z, h, {==}, k)

def To.plain(+live: H.Live, +ix: U32, +s: Ex.Wasm.Store, p: Ex.Wasm.Plain) -> Type:
  To(live, ix, s, St.Plain.store(p))

def stored(r: MM(), -live: H.Live, +ix: U32, +s: Ex.Wasm.Store, +x: U32, +m: Mm.Wasm.Mem, -stack: List<&2, Sx.Wasm.Value>, +z: Kp.Sized(Ex.Wasm.Store.mem(s, ix)), +h: {Ex.Wasm.Store.mem(s, x) == Some{m} : MM()}, k: {U32.is_eq(ix, x) == True{} : Bool} -> Kp.Made(live, m, r)) ->
  To.plain(live, ix, s, Ex.Wasm.stored(r, x, stack, s)):
  match r:
    case None{}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Some{+y}:
      with(live, ix, s, x, m, y, z, h, k)

# One write
# ---------

# the shared memory has a size that it can have
def sized.at(+ix: U32, +s: Ex.Wasm.Store, +x: U32, +m: Mm.Wasm.Mem, z: Kp.Sized(Ex.Wasm.Store.mem(s, ix)), h: {Ex.Wasm.Store.mem(s, x) == Some{m} : MM()}, e: {U32.is_eq(ix, x) == True{} : Bool}) -> Kp.Mem.sized(m):
  %h : Kp.Sized(_)
  %Q.eq.of(ix, x, e) : Kp.Sized(Ex.Wasm.Store.mem(s, _))
  z

def store.if(+ok: Bool, +k: Nat, +live: H.Live, +w: Bool, +p: Word(64n), +x: Maybe<&2, Word(64n)>, +b: Mm.Wasm.Bytes(), +a: Word(64n), +o: Word(64n), +v: Word(Mm.Wasm.Bytes.bits(k)), +hk: {N.fits(64n, k) == True{} : Bool}, +hp: Kp.Capped(Kp.Bits(w), p),
  +hs: {H.Live.safe(live, Nat.add(N.to(64n, a), N.to(64n, o)), k) == True{} : Bool}, +e: {Mm.Wasm.Mem.fits(p, Word.add(80n, Mm.Wasm.Mem.wide(a), Mm.Wasm.Mem.wide(o)), N.from(64n, k)) == ok : Bool}) ->
  Kp.Made(live, Mm.Wasm.Mem{w, p, x, b}, Mm.Wasm.Mem.store.if(ok, k, w, p, x, b, Word.add(64n, a, o), v)):
  match ok:
    case True{}:
      %Equal.sym(Word(64n), Word.add(64n, a, o), N.from(64n, Nat.add(N.to(64n, a), N.to(64n, o))), Kp.sum(a, o)) : Kp.Made(live, Mm.Wasm.Mem{w, p, x, b}, Some{Mm.Wasm.Mem{w, p, x, Mm.Wasm.Bytes.write(k, w, _, b, v)}})
      Kp.kept.of(live, w, p, x, x, b, Mm.Wasm.Bytes.write(k, w, N.from(64n, Nat.add(N.to(64n, a), N.to(64n, o))), b, v), hp,
        Kp.bytes(k, live, w, p, b, Nat.add(N.to(64n, a), N.to(64n, o)), v, hp, Kp.room.at(p, a, o, k, hk, e), hs))
    case False{}:
      Unit{}

def store(+k: Nat, +live: H.Live, m: Mm.Wasm.Mem, +a: Word(64n), +o: Word(64n), +v: Word(Mm.Wasm.Bytes.bits(k)), +hk: {N.fits(64n, k) == True{} : Bool}, +hp: Kp.Mem.sized(m), +hs: {H.Live.safe(live, Nat.add(N.to(64n, a), N.to(64n, o)), k) == True{} : Bool}) ->
  Kp.Made(live, m, Mm.Wasm.Mem.store(k, m, a, o, v)):
  match m:
    case Mm.Wasm.Mem{+w, +p, +x, +b}:
      store.if(Mm.Wasm.Mem.fits(p, Word.add(80n, Mm.Wasm.Mem.wide(a), Mm.Wasm.Mem.wide(o)), N.from(64n, k)), k, live, w, p, x, b, a, o, v, hk, hp, hs, {==})

def ran.made(r: Kp.MR(), -live: H.Live, +w: Bool, +p: Word(64n), +x: Maybe<&2, Word(64n)>, +b: Mm.Wasm.Bytes(), +hp: Kp.Capped(Kp.Bits(w), p), h: Kp.Ran(live, w, p, b, r)) -> Kp.Made(live, Mm.Wasm.Mem{w, p, x, b}, Mm.Wasm.Mem.run.done(p, x, r)):
  match r:
    case None{}:
      Unit{}
    case Some{Mm.Wasm.Mem.Run{+w2, _, +b2, _}}:
      (e, g) = h
      (%e : K.P2({w == _ : Bool}, K.P2({Nat.is_le(N.to(64n, p), N.to(64n, p)) == True{} : Bool}, Kp.Capped(Kp.Bits(w), p))); ({==}, (K.le.refl(N.to(64n, p)), hp)), g)

# a bulk write
def run(ok: Bool, +live: H.Live, +w: Bool, +p: Word(64n), +x: Maybe<&2, Word(64n)>, +b: Mm.Wasm.Bytes(), +a: Word(64n), +s: Mm.Wasm.Mem.Src, +n: Word(64n), +hp: Kp.Capped(Kp.Bits(w), p),
  hb: {ok == True{} : Bool} -> {Nat.is_le(Nat.add(N.to(64n, a), N.to(64n, n)), Kp.Size(p)) == True{} : Bool}, +hs: {H.Live.safe(live, N.to(64n, a), N.to(64n, n)) == True{} : Bool}) ->
  Kp.Made(live, Mm.Wasm.Mem{w, p, x, b}, Mm.Wasm.Mem.run(ok, w, p, x, b, a, s, n)):
  match ok:
    case True{}:
      +r: Kp.MR() = Some{Mm.Wasm.Mem.Run{w, a, b, s}}
      %Equal.sym(Kp.MR(), Sd.Word.times(~Mm.Wasm.Mem.Run, ~Mm.Wasm.Mem.Run.step, 64n, n, r), Kp.Iter(N.to(64n, n), r), Tm.times(~Mm.Wasm.Mem.Run, ~Mm.Wasm.Mem.Run.step, 64n, n, r)) : Kp.Made(live, Mm.Wasm.Mem{w, p, x, b}, Mm.Wasm.Mem.run.done(p, x, _))
      ran.made(Kp.Iter(N.to(64n, n), r), live, w, p, x, b, hp,
        (%Q.inc.to(64n, a) : Kp.Ran(live, w, p, b, Kp.Iter(N.to(64n, n), Some{Mm.Wasm.Mem.Run{w, _, b, s}})); Kp.ran(N.to(64n, n), live, w, p, b, N.to(64n, a), s, hp, hb({==}), hs)))
    case False{}:
      Unit{}

def fill(+live: H.Live, m: Mm.Wasm.Mem, +a: Word(64n), +v: Word(8n), +n: Word(64n), +hp: Kp.Mem.sized(m), +hs: {H.Live.safe(live, N.to(64n, a), N.to(64n, n)) == True{} : Bool}) -> Kp.Made(live, m, Mm.Wasm.Mem.fill(m, a, v, n)):
  match m:
    case Mm.Wasm.Mem{+w, +p, +x, +b}:
      run(Mm.Wasm.Mem.fits(p, Mm.Wasm.Mem.wide(a), n), live, w, p, x, b, a, Mm.Wasm.Mem.Src.byte{v}, n, hp, e => Kp.room(p, a, n, e), hs)

def copy(+live: H.Live, m: Mm.Wasm.Mem, +a: Word(64n), src: Mm.Wasm.Mem, +c: Word(64n), +n: Word(64n), +hp: Kp.Mem.sized(m), +hs: {H.Live.safe(live, N.to(64n, a), N.to(64n, n)) == True{} : Bool}) -> Kp.Made(live, m, Mm.Wasm.Mem.copy(m, a, src, c, n)):
  match m src:
    case Mm.Wasm.Mem{+w, +p, +x, +b} Mm.Wasm.Mem{+w2, +p2, _, +b2}:
      run(Mm.Wasm.Mem.fits(p, Mm.Wasm.Mem.wide(a), n) && Mm.Wasm.Mem.fits(p2, Mm.Wasm.Mem.wide(c), n), live, w, p, x, b, a, Mm.Wasm.Mem.Src.bytes{w2, c, b2}, n, hp,
        e => Kp.room(p, a, n, K.and.l(Mm.Wasm.Mem.fits(p, Mm.Wasm.Mem.wide(a), n), Mm.Wasm.Mem.fits(p2, Mm.Wasm.Mem.wide(c), n), e)), hs)

def init.of(xs: Maybe<&2, List<&2, Word(8n)>>, +live: H.Live, +w: Bool, +p: Word(64n), +x: Maybe<&2, Word(64n)>, +b: Mm.Wasm.Bytes(), +a: Word(64n), +n: Word(64n), +hp: Kp.Capped(Kp.Bits(w), p), +hs: {H.Live.safe(live, N.to(64n, a), N.to(64n, n)) == True{} : Bool}) ->
  Kp.Made(live, Mm.Wasm.Mem{w, p, x, b}, Mm.Wasm.Mem.init.of(Mm.Wasm.Mem.fits(p, Mm.Wasm.Mem.wide(a), n), w, p, x, b, a, xs, n)):
  match xs:
    case None{}:
      Unit{}
    case Some{+rest}:
      run(Mm.Wasm.Mem.fits(p, Mm.Wasm.Mem.wide(a), n), live, w, p, x, b, a, Mm.Wasm.Mem.Src.list{rest}, n, hp, e => Kp.room(p, a, n, e), hs)

def init(+live: H.Live, m: Mm.Wasm.Mem, +a: Word(64n), +xs: List<&2, Word(8n)>, +j: Word(32n), +n: Word(32n), +hp: Kp.Mem.sized(m), +hs: {H.Live.safe(live, N.to(64n, a), N.to(64n, Sd.Word.pad(32n, 32n, n))) == True{} : Bool}) -> Kp.Made(live, m, Mm.Wasm.Mem.init(m, a, xs, j, n)):
  match m:
    case Mm.Wasm.Mem{+w, +p, +x, +b}:
      init.of(Sd.Word.times(~List<&2, Word(8n)>, ~Mm.Wasm.Mem.drop.one, 32n, j, Some{xs}), live, w, p, x, b, a, Sd.Word.pad(32n, 32n, n), hp, hs)
'''
head=head.replace('''def both.zero(+i: U32, +j: U32, -G: Data, hi: {U32.is_zero(i) == True{} : Bool}, hj: {U32.is_zero(j) == True{} : Bool}, h: {U32.is_eq(i, j) == False{} : Bool}) -> G:
  K.ft(G, (%Equal.sym(U32, i, 0, U.zero.eq(i, hi)) : {True{} == U32.is_eq(_, j) : Bool} ; {==}))
''','''def zeros.eq(+i: U32, +j: U32, hi: {U32.is_zero(i) == True{} : Bool}, hj: {U32.is_zero(j) == True{} : Bool}) -> {True{} == U32.is_eq(i, j) : Bool}:
  %Equal.sym(U32, i, 0, U.zero.eq(i, hi)) : {True{} == U32.is_eq(_, j) : Bool}
  %Equal.sym(U32, j, 0, U.zero.eq(j, hj)) : {True{} == U32.is_eq(0, _) : Bool}
  {==}
''')
open('src/Targets/Wasm/Model/proofs/stores.bend','w',encoding='utf-8',newline='\n').write(head)
