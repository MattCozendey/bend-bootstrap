# memory.grow keeps the bytes and never makes the memory shorter
# ==============================================================
#
# A grow asks no guard, since it writes no byte that was there. This holds for a memory of a size that it can have (Mem.sized of keep.bend).

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/nat.bend as Nt
import ../../../../Shared/proofs/half.bend as Hf
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/proofs/sums.bend as U
import ../../shared/proofs/access.bend as A
import ../../shared/proofs/grow.bend as Gr
import ../../../Pair/Model/host.bend as H
import ../shared/shared/syntax.bend as Sx
import ../shared/shared/memory.bend as Mm
import ../shared/exec.bend as Ex
import ./keep.bend as Kp
import ./still.bend as St
import ./stores.bend as So
import ./writes.bend as Wr

# The same bytes on more pages
# ----------------------------

def more(-live: H.Live, +w: Bool, +p: Word(64n), +p2: Word(64n), -x: Maybe<&2, Word(64n)>, -x2: Maybe<&2, Word(64n)>, -b: Mm.Wasm.Bytes(), +l: {Nat.is_le(N.to(64n, p), N.to(64n, p2)) == True{} : Bool}, +hp: Kp.Capped(Kp.Bits(w), p2)) ->
  Kp.Kept(live, Mm.Wasm.Mem{w, p, x, b}, Mm.Wasm.Mem{w, p2, x2, b}):
  (({==}, (l, hp)), Kp.same.refl(live, w, p, b))

# a write into the store s2, which has the memories of s
def through(-live: H.Live, +ix: U32, +s: Ex.Wasm.Store, +s2: Ex.Wasm.Store, +x: U32, +m: Mm.Wasm.Mem, +y: Mm.Wasm.Mem, +z: Kp.Sized(Ex.Wasm.Store.mem(s, ix)), +h: {Ex.Wasm.Store.mem(s, x) == Some{m} : So.MM()},
  +e: {Ex.Wasm.Store.mems(s2) == Ex.Wasm.Store.mems(s) : St.MS()}, k: {U32.is_eq(ix, x) == True{} : Bool} -> Kp.Kept(live, m, y)) -> So.To(live, ix, s, Ex.Wasm.Store.with_mem(s2, x, y)):
  +back = Equal.sym(St.MS(), Ex.Wasm.Store.mems(s2), Ex.Wasm.Store.mems(s), e)
  Kp.keeps.trans(live, Ex.Wasm.Store.mem(s, ix), Ex.Wasm.Store.mem(s2, ix), Ex.Wasm.Store.mem(Ex.Wasm.Store.with_mem(s2, x, y), ix), So.to.same(live, ix, s, s2, z, e),
    So.with(live, ix, s2, x, m, y, (%back : Kp.Sized(Ex.Wasm.at(Mm.Wasm.Mem, _, ix)); z), (%back : {Ex.Wasm.at(Mm.Wasm.Mem, _, x) == Some{m} : So.MM()}; h), k))

# A memory of 32-bit addresses that grows by an i32
# -------------------------------------------------

def min.if(le: Bool, +a: U32, +b: U32, +t: Nat, ha: {Nat.is_le(U32.to_nat(a), t) == True{} : Bool}, hb: {Nat.is_le(U32.to_nat(b), t) == True{} : Bool}) -> {Nat.is_le(U32.to_nat(Ex.Wasm.min.if(le, a, b)), t) == True{} : Bool}:
  match le:
    case True{}:
      ha
    case False{}:
      hb

def limit32.le(+lim: Word(64n), max: Maybe<&2, Word(64n)>) -> {Nat.is_le(U32.to_nat(Ex.Wasm.limit32(lim, max)), U32.to_nat(65536)) == True{} : Bool}:
  match max:
    case None{}:
      Gr.pick.le(Cmp.is_le(Word.cmp(64n, lim, Ex.Wasm.w64(65536))), lim, 65536, {==})
    case Some{+m}:
      +a = Bool.pick(U32, Cmp.is_le(Word.cmp(64n, lim, Ex.Wasm.w64(65536))), Ex.Wasm.u32(lim), 65536)
      +b = Bool.pick(U32, Cmp.is_le(Word.cmp(64n, m, Ex.Wasm.w64(65536))), Ex.Wasm.u32(m), 65536)
      min.if(U32.is_le(a, b), a, b, U32.to_nat(65536), Gr.pick.le(Cmp.is_le(Word.cmp(64n, lim, Ex.Wasm.w64(65536))), lim, 65536, {==}), Gr.pick.le(Cmp.is_le(Word.cmp(64n, m, Ex.Wasm.w64(65536))), m, 65536, {==}))

def ge.nat(+a: U32, +b: U32, +h: {U32.is_ge(a, b) == True{} : Bool}) -> {Nat.is_le(U32.to_nat(b), U32.to_nat(a)) == True{} : Bool}:
  K.lt.not(U32.to_nat(a), U32.to_nat(b),
    (%Nt.lt.to(a, b) : {_ == False{} : Bool};
     %Equal.sym(Bool, Cmp.is_lt(U32.cmp(a, b)), Bool.not(Cmp.is_ge(U32.cmp(a, b))), Hf.lt.ge(U32.cmp(a, b))) : {_ == False{} : Bool};
     %Equal.sym(Bool, U32.is_ge(a, b), True{}, h) : {Bool.not(_) == False{} : Bool};
     {==}))

# the pages n that a grow gives, in 64 bits
def capped32(+n: U32, +l: U32, +hl: {Nat.is_le(U32.to_nat(l), U32.to_nat(65536)) == True{} : Bool}, +h: {U32.is_le(n, l) == True{} : Bool}) -> Kp.Capped(16n, Ex.Wasm.w64(n)):
  %Equal.sym(Nat, N.to(64n, Ex.Wasm.w64(n)), U32.to_nat(n), Wr.wide.u32(n)) : {Nat.is_le(_, Q.times2(16n, 1n)) == True{} : Bool}
  %A.most() : {Nat.is_le(U32.to_nat(n), _) == True{} : Bool}
  K.le.trans(U32.to_nat(n), U32.to_nat(l), U32.to_nat(65536), Q.le.nat(n, l, h), hl)

def grown32(-live: H.Live, +p: Word(64n), +x2: Maybe<&2, Word(64n)>, +b: Mm.Wasm.Bytes(), +n: U32, +l: U32, +hp: Kp.Capped(16n, p), +hl: {Nat.is_le(U32.to_nat(l), U32.to_nat(65536)) == True{} : Bool},
  +h: {(U32.is_ge(n, Ex.Wasm.u32(p)) && U32.is_le(n, l)) == True{} : Bool}) -> Kp.Kept(live, Mm.Wasm.Mem{False{}, p, x2, b}, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(n), x2, b}):
  more(live, False{}, p, Ex.Wasm.w64(n), x2, x2, b,
    (%Equal.sym(Nat, N.to(64n, Ex.Wasm.w64(n)), U32.to_nat(n), Wr.wide.u32(n)) : {Nat.is_le(N.to(64n, p), _) == True{} : Bool};
     %Wr.pages.u32(p, hp) : {Nat.is_le(_, U32.to_nat(n)) == True{} : Bool};
     ge.nat(n, Ex.Wasm.u32(p), K.and.l(U32.is_ge(n, Ex.Wasm.u32(p)), U32.is_le(n, l), h))),
    capped32(n, l, hl, K.and.r(U32.is_ge(n, Ex.Wasm.u32(p)), U32.is_le(n, l), h)))

# the pages that a refused grow writes back
def refused32(-live: H.Live, +p: Word(64n), +x2: Maybe<&2, Word(64n)>, +b: Mm.Wasm.Bytes(), +hp: Kp.Capped(16n, p)) -> Kp.Kept(live, Mm.Wasm.Mem{False{}, p, x2, b}, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(Ex.Wasm.u32(p)), x2, b}):
  +e: {N.to(64n, Ex.Wasm.w64(Ex.Wasm.u32(p))) == N.to(64n, p) : Nat} = Equal.trans(Nat, N.to(64n, Ex.Wasm.w64(Ex.Wasm.u32(p))), U32.to_nat(Ex.Wasm.u32(p)), N.to(64n, p), Wr.wide.u32(Ex.Wasm.u32(p)), Wr.pages.u32(p, hp))
  +back = Equal.sym(Nat, N.to(64n, Ex.Wasm.w64(Ex.Wasm.u32(p))), N.to(64n, p), e)
  more(live, False{}, p, Ex.Wasm.w64(Ex.Wasm.u32(p)), x2, x2, b, (%back : {Nat.is_le(N.to(64n, p), _) == True{} : Bool}; K.le.refl(N.to(64n, p))), (%back : {Nat.is_le(_, Q.times2(16n, 1n)) == True{} : Bool}; hp))

def grow32.done(ok: Bool, +live: H.Live, +ix: U32, +s: Ex.Wasm.Store, +s2: Ex.Wasm.Store, +x: U32, +p: Word(64n), +n: U32, +x2: Maybe<&2, Word(64n)>, +b: Mm.Wasm.Bytes(), +stack: Wr.Vs(), +z: Kp.Sized(Ex.Wasm.Store.mem(s, ix)),
  +h: {Ex.Wasm.Store.mem(s, x) == Some{Mm.Wasm.Mem{False{}, p, x2, b}} : So.MM()}, +e: {Ex.Wasm.Store.mems(s2) == Ex.Wasm.Store.mems(s) : St.MS()},
  k: {ok == True{} : Bool} -> {U32.is_eq(ix, x) == True{} : Bool} -> Kp.Kept(live, Mm.Wasm.Mem{False{}, p, x2, b}, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(n), x2, b})) ->
  So.To.plain(live, ix, s, Ex.Wasm.grow32.done((ok, s2), x, Ex.Wasm.u32(p), n, x2, b, stack)):
  match ok:
    case True{}:
      through(live, ix, s, s2, x, Mm.Wasm.Mem{False{}, p, x2, b}, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(n), x2, b}, z, h, e, k({==}))
    case False{}:
      through(live, ix, s, s2, x, Mm.Wasm.Mem{False{}, p, x2, b}, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(Ex.Wasm.u32(p)), x2, b}, z, h, e, +i => refused32(live, p, x2, b, So.sized.at(ix, s, x, Mm.Wasm.Mem{False{}, p, x2, b}, z, h, i)))

def grow32.if(c: Bool, +live: H.Live, +ix: U32, +s: Ex.Wasm.Store, +x: U32, +p: Word(64n), +n: U32, +l: U32, +x2: Maybe<&2, Word(64n)>, +b: Mm.Wasm.Bytes(), +stack: Wr.Vs(), +z: Kp.Sized(Ex.Wasm.Store.mem(s, ix)),
  +h: {Ex.Wasm.Store.mem(s, x) == Some{Mm.Wasm.Mem{False{}, p, x2, b}} : So.MM()}, +hl: {Nat.is_le(U32.to_nat(l), U32.to_nat(65536)) == True{} : Bool}, +e: {(U32.is_ge(n, Ex.Wasm.u32(p)) && U32.is_le(n, l)) == c : Bool}) ->
  So.To.plain(live, ix, s, Ex.Wasm.grow32.done(Ex.Wasm.Store.grow(c, s), x, Ex.Wasm.u32(p), n, x2, b, stack)):
  match c:
    case True{}:
      grow32.done(Ex.Wasm.grants(Ex.Wasm.Store.grows(s)), live, ix, s, Ex.Wasm.Store.with_grows(s, List.drop(&2, Bool, Ex.Wasm.Store.grows(s), 1n)), x, p, n, x2, b, stack, z, h,
        St.Store.with_grows(s, List.drop(&2, Bool, Ex.Wasm.Store.grows(s), 1n)), _ => +i => grown32(live, p, x2, b, n, l, So.sized.at(ix, s, x, Mm.Wasm.Mem{False{}, p, x2, b}, z, h, i), hl, e))
    case False{}:
      grow32.done(False{}, live, ix, s, s, x, p, n, x2, b, stack, z, h, {==}, f => _ => K.ff(Kp.Kept(live, Mm.Wasm.Mem{False{}, p, x2, b}, Mm.Wasm.Mem{False{}, Ex.Wasm.w64(n), x2, b}), f))

# The grow of the memory model
# ----------------------------

# k is a variable that equals Bits(w), here and below: a checker that knows it counts to 2^48
def limit.le(+w: Bool, +k: Nat, +r: Nat, +e: {k == Kp.Bits(w) : Nat}, +f: {N.fits(r, 1n) == True{} : Bool}, +new: Word(Nat.add(k, r)), +t: Nat, +en: {N.to(Nat.add(k, r), new) == t : Nat}, +lim: Word(Nat.add(k, r)),
  +el: {lim == Sd.Word.cat(k, r, Word.zero(k), N.from(r, 1n)) : Word(Nat.add(k, r))}, h: {Cmp.is_le(Word.cmp(Nat.add(k, r), new, lim)) == True{} : Bool}) -> {Nat.is_le(t, Q.times2(Kp.Bits(w), 1n)) == True{} : Bool}:
  +n: {N.to(Nat.add(k, r), lim) == Q.times2(k, 1n) : Nat} =
    (%Equal.sym(Word(Nat.add(k, r)), lim, Sd.Word.cat(k, r, Word.zero(k), N.from(r, 1n)), el) : {N.to(Nat.add(k, r), _) == Q.times2(k, 1n) : Nat};
     %Equal.sym(Word(Nat.add(k, r)), Sd.Word.cat(k, r, Word.zero(k), N.from(r, 1n)), N.from(Nat.add(k, r), Q.times2(k, 1n)), A.zeros(k, r, 1n)) : {N.to(Nat.add(k, r), _) == Q.times2(k, 1n) : Nat};
     N.fits.eq(Nat.add(k, r), Q.times2(k, 1n), Dou.fits.times2(k, r, 1n, f)))
  %e : {Nat.is_le(t, Q.times2(_, 1n)) == True{} : Bool}
  %n : {Nat.is_le(t, _) == True{} : Bool}
  %en : {Nat.is_le(_, N.to(Nat.add(k, r), lim)) == True{} : Bool}
  %Q.cmp.to(Nat.add(k, r), new, lim) : {Cmp.is_le(_) == True{} : Bool}
  h

def under.of(+w: Bool, +k: Nat, +r: Nat, +e: {k == Kp.Bits(w) : Nat}, +f: {N.fits(r, 1n) == True{} : Bool}, +t: Nat, +l: {Nat.is_le(t, Q.times2(Kp.Bits(w), 1n)) == True{} : Bool}) -> {N.fits(Nat.add(k, r), t) == True{} : Bool}:
  +back = Equal.sym(Nat, k, Kp.Bits(w), e)
  N.fits.le(Nat.add(k, r), t, Q.times2(k, 1n), (%back : {Nat.is_le(t, Q.times2(_, 1n)) == True{} : Bool}; l), Dou.fits.times2(k, r, 1n, f))

# a number of pages within the limit has 64 bits
def under(w: Bool, +t: Nat, +l: {Nat.is_le(t, Q.times2(Kp.Bits(w), 1n)) == True{} : Bool}) -> {N.fits(64n, t) == True{} : Bool}:
  match w:
    case True{}:
      under.of(True{}, 48n, 16n, {==}, {==}, t, l)
    case False{}:
      under.of(False{}, 16n, 48n, {==}, {==}, t, l)

def sum80(+p: Word(64n), +n: Word(64n)) -> {N.to(80n, Word.add(80n, Mm.Wasm.Mem.wide(p), Mm.Wasm.Mem.wide(n))) == Nat.add(N.to(64n, p), N.to(64n, n)) : Nat}:
  +x = N.to(64n, p)
  +y = N.to(64n, n)
  +fx = Dou.fits.to(64n, p)
  +fy = Dou.fits.to(64n, n)
  %Q.inc.to(64n, p) : {N.to(80n, Word.add(80n, Mm.Wasm.Mem.wide(_), Mm.Wasm.Mem.wide(n))) == Nat.add(x, y) : Nat}
  %Q.inc.to(64n, n) : {N.to(80n, Word.add(80n, Mm.Wasm.Mem.wide(N.from(64n, x)), Mm.Wasm.Mem.wide(_))) == Nat.add(x, y) : Nat}
  %Equal.sym(Word(80n), Mm.Wasm.Mem.wide(N.from(64n, x)), N.from(80n, x), Kp.number(x, fx)) : {N.to(80n, Word.add(80n, _, Mm.Wasm.Mem.wide(N.from(64n, y)))) == Nat.add(x, y) : Nat}
  %Equal.sym(Word(80n), Mm.Wasm.Mem.wide(N.from(64n, y)), N.from(80n, y), Kp.number(y, fy)) : {N.to(80n, Word.add(80n, N.from(80n, x), _)) == Nat.add(x, y) : Nat}
  %Equal.sym(Word(80n), Word.add(80n, N.from(80n, x), N.from(80n, y)), N.from(80n, Nat.add(x, y)), N.add(x, y, 80n)) : {N.to(80n, _) == Nat.add(x, y) : Nat}
  N.fits.eq(80n, Nat.add(x, y), N.fits.more(65n, 15n, Nat.add(x, y), U.fits.sum(x, y, 64n, fx, fy)))

def within(w: Bool, +p: Word(64n), +n: Word(64n), +h: {Cmp.is_le(Word.cmp(80n, Word.add(80n, Mm.Wasm.Mem.wide(p), Mm.Wasm.Mem.wide(n)), Mm.Wasm.Mem.grow.limit(w))) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(N.to(64n, p), N.to(64n, n)), Q.times2(Kp.Bits(w), 1n)) == True{} : Bool}:
  match w:
    case True{}:
      limit.le(True{}, 48n, 32n, {==}, {==}, Word.add(80n, Mm.Wasm.Mem.wide(p), Mm.Wasm.Mem.wide(n)), Nat.add(N.to(64n, p), N.to(64n, n)), sum80(p, n), Mm.Wasm.Mem.grow.limit(True{}), {==}, h)
    case False{}:
      limit.le(False{}, 16n, 64n, {==}, {==}, Word.add(80n, Mm.Wasm.Mem.wide(p), Mm.Wasm.Mem.wide(n)), Nat.add(N.to(64n, p), N.to(64n, n)), sum80(p, n), Mm.Wasm.Mem.grow.limit(False{}), {==}, h)

def sum64(+w: Bool, +p: Word(64n), +n: Word(64n), +l: {Nat.is_le(Nat.add(N.to(64n, p), N.to(64n, n)), Q.times2(Kp.Bits(w), 1n)) == True{} : Bool}) -> {N.to(64n, Word.add(64n, p, n)) == Nat.add(N.to(64n, p), N.to(64n, n)) : Nat}:
  %Equal.sym(Word(64n), Word.add(64n, p, n), N.from(64n, Nat.add(N.to(64n, p), N.to(64n, n))), Kp.sum(p, n)) : {N.to(64n, _) == Nat.add(N.to(64n, p), N.to(64n, n)) : Nat}
  N.fits.eq(64n, Nat.add(N.to(64n, p), N.to(64n, n)), under(w, Nat.add(N.to(64n, p), N.to(64n, n)), l))

def grown(-live: H.Live, +w: Bool, +p: Word(64n), +x2: Maybe<&2, Word(64n)>, +b: Mm.Wasm.Bytes(), +n: Word(64n), +l: {Nat.is_le(Nat.add(N.to(64n, p), N.to(64n, n)), Q.times2(Kp.Bits(w), 1n)) == True{} : Bool}) ->
  Kp.Kept(live, Mm.Wasm.Mem{w, p, x2, b}, Mm.Wasm.Mem{w, Word.add(64n, p, n), x2, b}):
  +back = Equal.sym(Nat, N.to(64n, Word.add(64n, p, n)), Nat.add(N.to(64n, p), N.to(64n, n)), sum64(w, p, n, l))
  more(live, w, p, Word.add(64n, p, n), x2, x2, b, (%back : {Nat.is_le(N.to(64n, p), _) == True{} : Bool}; K.le.add(N.to(64n, p), N.to(64n, n))), (%back : {Nat.is_le(_, Q.times2(Kp.Bits(w), 1n)) == True{} : Bool}; l))

def grown.if(c: Bool, +live: H.Live, +ix: U32, +s: Ex.Wasm.Store, +s2: Ex.Wasm.Store, +x: U32, +w: Bool, +p: Word(64n), +x2: Maybe<&2, Word(64n)>, +b: Mm.Wasm.Bytes(), +n: Word(64n), +stack: Wr.Vs(), +z: Kp.Sized(Ex.Wasm.Store.mem(s, ix)),
  +h: {Ex.Wasm.Store.mem(s, x) == Some{Mm.Wasm.Mem{w, p, x2, b}} : So.MM()}, +e: {Ex.Wasm.Store.mems(s2) == Ex.Wasm.Store.mems(s) : St.MS()},
  k: {c == True{} : Bool} -> {Cmp.is_le(Word.cmp(80n, Word.add(80n, Mm.Wasm.Mem.wide(p), Mm.Wasm.Mem.wide(n)), Mm.Wasm.Mem.grow.limit(w))) == True{} : Bool}) ->
  So.To.plain(live, ix, s, Ex.Wasm.exec.memory_grow.grown(Mm.Wasm.Mem.grow.if(c, w, p, x2, b, n), x, w, stack, s2)):
  match c:
    case True{}:
      +l = within(w, p, n, k({==}))
      through(live, ix, s, s2, x, Mm.Wasm.Mem{w, p, x2, b}, Mm.Wasm.Mem{w, Word.add(64n, p, n), x2, b}, z, h, e, _ => grown(live, w, p, x2, b, n, l))
    case False{}:
      through(live, ix, s, s2, x, Mm.Wasm.Mem{w, p, x2, b}, Mm.Wasm.Mem{w, p, x2, b}, z, h, e, +i => Kp.kept.refl(live, Mm.Wasm.Mem{w, p, x2, b}, So.sized.at(ix, s, x, Mm.Wasm.Mem{w, p, x2, b}, z, h, i)))

def grow.done(r: Bool & Ex.Wasm.Store, +live: H.Live, +ix: U32, +s: Ex.Wasm.Store, +x: U32, +w: Bool, +p: Word(64n), +x2: Maybe<&2, Word(64n)>, +b: Mm.Wasm.Bytes(), +n: Word(64n), +stack: Wr.Vs(), +z: Kp.Sized(Ex.Wasm.Store.mem(s, ix)),
  +h: {Ex.Wasm.Store.mem(s, x) == Some{Mm.Wasm.Mem{w, p, x2, b}} : So.MM()}, +e: {Ex.Wasm.Store.mems(St.granted(r)) == Ex.Wasm.Store.mems(s) : St.MS()}) ->
  So.To.plain(live, ix, s, Ex.Wasm.exec.memory_grow.done(r, x, Mm.Wasm.Mem{w, p, x2, b}, w, n, stack)):
  (+ok, +s2) = r
  +new = Word.add(80n, Mm.Wasm.Mem.wide(p), Mm.Wasm.Mem.wide(n))
  +l: Bool = Cmp.is_le(Word.cmp(80n, new, Mm.Wasm.Mem.grow.limit(w)))
  +m: Bool = Mm.Wasm.Mem.grow.max(new, x2)
  grown.if(ok && l && m, live, ix, s, s2, x, w, p, x2, b, n, stack, z, h, e, +c => K.and.r(ok, l, K.and.l(ok && l, m, c)))

def grow.of(+live: H.Live, +ix: U32, +s: Ex.Wasm.Store, +x: U32, +lim: Word(64n), +w: Bool, +p: Word(64n), +x2: Maybe<&2, Word(64n)>, +b: Mm.Wasm.Bytes(), +n: Word(64n), +stack: Wr.Vs(), +z: Kp.Sized(Ex.Wasm.Store.mem(s, ix)),
  +h: {Ex.Wasm.Store.mem(s, x) == Some{Mm.Wasm.Mem{w, p, x2, b}} : So.MM()}) -> So.To.plain(live, ix, s, Ex.Wasm.exec.memory_grow.of(Some{Mm.Wasm.Mem{w, p, x2, b}}, x, lim, n, stack, s)):
  +new = Word.add(80n, Mm.Wasm.Mem.wide(p), Mm.Wasm.Mem.wide(n))
  +c: Bool = Mm.Wasm.Mem.grow.max(new, x2) && Cmp.is_le(Word.cmp(80n, new, Mm.Wasm.Mem.grow.limit(w))) && Cmp.is_le(Word.cmp(80n, new, Mm.Wasm.Mem.wide(lim)))
  grow.done(Ex.Wasm.Store.grow(c, s), live, ix, s, x, w, p, x2, b, n, stack, z, h, St.Store.grow(c, s))

def grow.by(m: So.MM(), n: Sx.Wasm.Value, +live: H.Live, +ix: U32, +s: Ex.Wasm.Store, +x: U32, +lim: Word(64n), +stack: Wr.Vs(), +z: Kp.Sized(Ex.Wasm.Store.mem(s, ix)), +h: {Ex.Wasm.Store.mem(s, x) == m : So.MM()}) ->
  So.To.plain(live, ix, s, Ex.Wasm.exec.memory_grow.by(m, n, x, lim, stack, s)):
  match m n:
    case None{} _:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
    case Some{Mm.Wasm.Mem{True{}, +p, +x2, +b}} +n2:
      grow.of(live, ix, s, x, lim, True{}, p, x2, b, Ex.Wasm.addr(n2), stack, z, h)
    case Some{Mm.Wasm.Mem{False{}, +p, +x2, +b}} Sx.Wasm.Value.i32{+d}:
      +n2 = U32.add(Ex.Wasm.u32(p), d)
      +l = Ex.Wasm.limit32(lim, x2)
      grow32.if(U32.is_ge(n2, Ex.Wasm.u32(p)) && U32.is_le(n2, l), live, ix, s, x, p, n2, l, x2, b, stack, z, h, limit32.le(lim, x2), {==})
    case Some{Mm.Wasm.Mem{False{}, +p, +x2, +b}} Sx.Wasm.Value.i64{+y}:
      grow.of(live, ix, s, x, lim, False{}, p, x2, b, Ex.Wasm.addr(Sx.Wasm.Value.i64{y}), stack, z, h)
    case Some{Mm.Wasm.Mem{False{}, +p, +x2, +b}} Sx.Wasm.Value.f32{+y}:
      grow.of(live, ix, s, x, lim, False{}, p, x2, b, Ex.Wasm.addr(Sx.Wasm.Value.f32{y}), stack, z, h)
    case Some{Mm.Wasm.Mem{False{}, +p, +x2, +b}} Sx.Wasm.Value.f64{+y}:
      grow.of(live, ix, s, x, lim, False{}, p, x2, b, Ex.Wasm.addr(Sx.Wasm.Value.f64{y}), stack, z, h)
    case Some{Mm.Wasm.Mem{False{}, +p, +x2, +b}} Sx.Wasm.Value.v128{+y}:
      grow.of(live, ix, s, x, lim, False{}, p, x2, b, Ex.Wasm.addr(Sx.Wasm.Value.v128{y}), stack, z, h)
    case Some{Mm.Wasm.Mem{False{}, +p, +x2, +b}} Sx.Wasm.Value.null{+y}:
      grow.of(live, ix, s, x, lim, False{}, p, x2, b, Ex.Wasm.addr(Sx.Wasm.Value.null{y}), stack, z, h)
    case Some{Mm.Wasm.Mem{False{}, +p, +x2, +b}} Sx.Wasm.Value.func{+y}:
      grow.of(live, ix, s, x, lim, False{}, p, x2, b, Ex.Wasm.addr(Sx.Wasm.Value.func{y}), stack, z, h)
    case Some{Mm.Wasm.Mem{False{}, +p, +x2, +b}} Sx.Wasm.Value.exn{+y}:
      grow.of(live, ix, s, x, lim, False{}, p, x2, b, Ex.Wasm.addr(Sx.Wasm.Value.exn{y}), stack, z, h)
    case Some{Mm.Wasm.Mem{False{}, +p, +x2, +b}} Sx.Wasm.Value.extern{+y}:
      grow.of(live, ix, s, x, lim, False{}, p, x2, b, Ex.Wasm.addr(Sx.Wasm.Value.extern{y}), stack, z, h)

def exec.memory_grow(+live: H.Live, +ix: U32, +s: Ex.Wasm.Store, +lim: Word(64n), +x: U32, stack: Wr.Vs(), +z: Kp.Sized(Ex.Wasm.Store.mem(s, ix))) -> So.To.plain(live, ix, s, Ex.Wasm.exec.memory_grow(lim, x, stack, s)):
  match stack:
    case Con{+n, +rest}:
      grow.by(Ex.Wasm.Store.mem(s, x), n, live, ix, s, x, lim, rest, z, {==})
    case Nil{}:
      Kp.keeps.refl(live, Ex.Wasm.Store.mem(s, ix), z)
