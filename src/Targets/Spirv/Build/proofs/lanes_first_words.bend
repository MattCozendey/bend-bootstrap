# The words of the first slice that the first lane leaves as they are when it decides
# ===================================================================================
#
# From the list of the places that it writes (./lanes_owner_writes.bend). Whether a word is none of them is computed (Misses), so a user gives the number of the word and {==}.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/bulk_slide.bend as Bs
import ../../Machine/proofs/known_law.bend as Kl
import ../../Link/proofs/turn_mem.bend as Tm
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/known.bend as Kn
import ../../Machine/proofs/known_facts.bend as Kf
import ../../Machine/proofs/known_writes.bend as Kw
import ./lanes_owner_writes.bend as Lw
import ./lanes_owner_steps.bend as Os
import ./lanes_first_writes.bend as Fa

def Us() -> Data:
  List<&2, U32>

# a word of control before the registers' end, by its number; or a link, by its number
type Spot is Data:
  Spot.low{j: U32}
  Spot.link{q: U32}

def Addr(w: Spot, +two: Nat) -> U32:
  match w:
    case Spot.low{j}:
      j
    case Spot.link{q}:
      U32.add(Lw.Rel(two), q)

def Syms(w: Spot) -> Us():
  match w:
    case Spot.low{_}:
      Nil{}
    case Spot.link{_}:
      [0]

def Num(w: Spot) -> U32:
  match w:
    case Spot.low{j}:
      j
    case Spot.link{q}:
      q

def Low(w: Spot) -> Bool:
  match w:
    case Spot.low{_}:
      True{}
    case Spot.link{_}:
      False{}

# w is none of the words ds behind ks. A number before the links is less than 64
def Off(+ks: Us(), +ds: Us(), +w: Spot) -> Bool:
  Bool.pick(Bool, Kn.Equals(ks, Syms(w)), Bool.not(Kn.Among(ds, Num(w))), Bool.pick(Bool, Low(w), Bool.and(U32.is_lt(Num(w), 64), Bool.and(Kn.Equals(ks, [0]), Kn.All.below(ds, 128))), Bool.and(U32.is_lt(Num(w), 128), Bool.and(Kn.Equals(ks, Nil{}), Kn.All.below(ds, 64)))))

def Misses(zs: Kw.Places(), +w: Spot) -> Bool:
  match zs:
    case Nil{}:
      True{}
    case Con{Kw.Place{+b, +ks, +ds}, rest}:
      Bool.and(Bool.or(Bool.not(U32.is_eq(0, b)), Off(ks, ds, w)), Misses(rest, w))

# Words before the links, and links
# ---------------------------------

def high(+two: Nat, +q: U32, +h: {U32.is_lt(q, 128) == True{} : Bool}, +sm: Sw.Small(two)) -> {U32.is_le(64, U32.add(U32.add(Lw.Rel(two), 0), q)) == True{} : Bool}:
  %Na.from.to(q) : {U32.is_le(64, U32.add(U32.add(Lw.Rel(two), 0), _)) == True{} : Bool}
  %Equal.sym(U32, U32.from_nat(U32.to_nat(q)), Gr.U(U32.to_nat(q)), Nu.u32.from(U32.to_nat(q))) : {U32.is_le(64, U32.add(U32.add(Lw.Rel(two), 0), _)) == True{} : Bool}
  Os.high(two, U32.to_nat(q), Fa.less(q, h), sm)

def not.le.if(q: Bool, +k: U32, +e: {U32.is_le(64, k) == q : Bool}, +h: {U32.is_lt(k, 64) == True{} : Bool}) -> {q == False{} : Bool}:
  match q:
    case True{}:
      K.ft(({True{} == False{} : Bool}), Equal.trans(Bool, True{}, U32.is_lt(k, 64), False{}, Equal.sym(Bool, U32.is_lt(k, 64), True{}, h), Q.le.not(64, k, e)))
    case False{}:
      {==}

def lt.not.le(+k: U32, +h: {U32.is_lt(k, 64) == True{} : Bool}) -> {U32.is_le(64, k) == False{} : Bool}:
  not.le.if(U32.is_le(64, k), k, {==}, h)

def ne.of(b: Bool, h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      K.ff(({True{} == False{} : Bool}), h)
    case False{}:
      {==}

# x is a link, d a word before them
def low.high(+d: U32, +x: U32, +hd: {U32.is_lt(d, 64) == True{} : Bool}, +hx: {U32.is_le(64, x) == True{} : Bool}) -> {U32.is_eq(d, x) == False{} : Bool}:
  ne.of(U32.is_eq(d, x), Os.ne.if(U32.is_eq(d, x), d, x, {==}, lt.not.le(d, hd), hx))

def link.lows(ds: Us(), +two: Nat, +a: U32, +q: U32, +hq: {U32.is_lt(q, 128) == True{} : Bool}, +sm: Sw.Small(two), +h: {Kn.All.below(ds, 64) == True{} : Bool}) -> Kl.Never(Nil{}, ds, [0], q, Lw.Symbols(Lw.Rel(two), a)):
  match ds:
    case Nil{}:
      Unit{}
    case Con{+d, +rest}:
      +x = U32.add(U32.add(Lw.Rel(two), 0), q)
      ((%Equal.sym(U32, U32.add(0, d), d, Gr.zero.l(d)) : {U32.is_eq(x, _) == False{} : Bool}; Bs.eq.flip(U32.is_eq(x, d), d, x, {==}, low.high(d, x, K.and.l(U32.is_lt(d, 64), Kn.All.below(rest, 64), h), high(two, q, hq, sm)))),
        link.lows(rest, two, a, q, hq, sm, K.and.r(U32.is_lt(d, 64), Kn.All.below(rest, 64), h)))

def low.links(ds: Us(), +two: Nat, +a: U32, +j: U32, +hj: {U32.is_lt(j, 64) == True{} : Bool}, +sm: Sw.Small(two), +h: {Kn.All.below(ds, 128) == True{} : Bool}) -> Kl.Never([0], ds, Nil{}, j, Lw.Symbols(Lw.Rel(two), a)):
  match ds:
    case Nil{}:
      Unit{}
    case Con{+d, +rest}:
      ((%Equal.sym(U32, U32.add(0, j), j, Gr.zero.l(j)) : {U32.is_eq(_, U32.add(U32.add(Lw.Rel(two), 0), d)) == False{} : Bool}; low.high(j, U32.add(U32.add(Lw.Rel(two), 0), d), hj, high(two, d, K.and.l(U32.is_lt(d, 128), Kn.All.below(rest, 128), h), sm))),
        low.links(rest, two, a, j, hj, sm, K.and.r(U32.is_lt(d, 128), Kn.All.below(rest, 128), h)))

def Nevers(+ks: Us(), +ds: Us(), +w: Spot, +two: Nat, +a: U32) -> Data:
  Kl.Never(ks, ds, Syms(w), Num(w), Lw.Symbols(Lw.Rel(two), a))

def other.low(+j: U32, +ks: Us(), +ds: Us(), +two: Nat, +a: U32, +sm: Sw.Small(two), +h: {Bool.and(U32.is_lt(j, 64), Bool.and(Kn.Equals(ks, [0]), Kn.All.below(ds, 128))) == True{} : Bool}) -> Nevers(ks, ds, Spot.low{j}, two, a):
  +g = K.and.r(U32.is_lt(j, 64), Bool.and(Kn.Equals(ks, [0]), Kn.All.below(ds, 128)), h)
  %Equal.sym(Us(), ks, [0], Kf.equals(ks, [0], K.and.l(Kn.Equals(ks, [0]), Kn.All.below(ds, 128), g))) : Kl.Never(_, ds, Nil{}, j, Lw.Symbols(Lw.Rel(two), a))
  low.links(ds, two, a, j, K.and.l(U32.is_lt(j, 64), Bool.and(Kn.Equals(ks, [0]), Kn.All.below(ds, 128)), h), sm, K.and.r(Kn.Equals(ks, [0]), Kn.All.below(ds, 128), g))

def other.link(+q: U32, +ks: Us(), +ds: Us(), +two: Nat, +a: U32, +sm: Sw.Small(two), +h: {Bool.and(U32.is_lt(q, 128), Bool.and(Kn.Equals(ks, Nil{}), Kn.All.below(ds, 64))) == True{} : Bool}) -> Nevers(ks, ds, Spot.link{q}, two, a):
  +g = K.and.r(U32.is_lt(q, 128), Bool.and(Kn.Equals(ks, Nil{}), Kn.All.below(ds, 64)), h)
  %Equal.sym(Us(), ks, Nil{}, Kf.equals(ks, Nil{}, K.and.l(Kn.Equals(ks, Nil{}), Kn.All.below(ds, 64), g))) : Kl.Never(_, ds, [0], q, Lw.Symbols(Lw.Rel(two), a))
  link.lows(ds, two, a, q, K.and.l(U32.is_lt(q, 128), Bool.and(Kn.Equals(ks, Nil{}), Kn.All.below(ds, 64)), h), sm, K.and.r(Kn.Equals(ks, Nil{}), Kn.All.below(ds, 64), g))

def others(w: Spot, +ks: Us(), +ds: Us(), +two: Nat, +a: U32, +sm: Sw.Small(two), h: {Bool.pick(Bool, Low(w), Bool.and(U32.is_lt(Num(w), 64), Bool.and(Kn.Equals(ks, [0]), Kn.All.below(ds, 128))), Bool.and(U32.is_lt(Num(w), 128), Bool.and(Kn.Equals(ks, Nil{}), Kn.All.below(ds, 64)))) == True{} : Bool}) -> Nevers(ks, ds, w, two, a):
  match w:
    case Spot.low{+j}:
      other.low(j, ks, ds, two, a, sm, h)
    case Spot.link{+q}:
      other.link(q, ks, ds, two, a, sm, h)

def nevers(q: Bool, +ks: Us(), +ds: Us(), +w: Spot, +two: Nat, +a: U32, +sm: Sw.Small(two), +e: {Kn.Equals(ks, Syms(w)) == q : Bool}, h: {Bool.pick(Bool, q, Bool.not(Kn.Among(ds, Num(w))), Bool.pick(Bool, Low(w), Bool.and(U32.is_lt(Num(w), 64), Bool.and(Kn.Equals(ks, [0]), Kn.All.below(ds, 128))), Bool.and(U32.is_lt(Num(w), 128), Bool.and(Kn.Equals(ks, Nil{}), Kn.All.below(ds, 64))))) == True{} : Bool}) -> Nevers(ks, ds, w, two, a):
  match q:
    case True{}:
      Kl.never.same(ds, ks, Syms(w), Num(w), Lw.Symbols(Lw.Rel(two), a), e, ne.of(Kn.Among(ds, Num(w)), h))
    case False{}:
      others(w, ks, ds, two, a, sm, h)

# One word
# --------

def addr(w: Spot, +two: Nat, +a: U32) -> {U32.add(Kn.Sum(Syms(w), Lw.Symbols(Lw.Rel(two), a)), Num(w)) == Addr(w, two) : U32}:
  match w:
    case Spot.low{+j}:
      Gr.zero.l(j)
    case Spot.link{+q}:
      Equal.cong(U32, U32, z => U32.add(z, q), U32.add(Lw.Rel(two), 0), Lw.Rel(two), Gr.zero(Lw.Rel(two)))

def apart.of(o: Bool, +ks: Us(), +ds: Us(), +b: U32, +c: U32, +i: U32, +w: Spot, +two: Nat, +a: U32, +sm: Sw.Small(two), +e: {b == c : U32}, +g: Kn.Has(ds, i, Kn.Sum(ks, Lw.Symbols(Lw.Rel(two), a))), +q: {U32.is_eq(0, c) == o : Bool}, h: {Bool.or(Bool.not(o), Off(ks, ds, w)) == True{} : Bool}) -> {W.Apart(b, i, 0, Addr(w, two)) == True{} : Bool}:
  match o:
    case False{}:
      %Equal.sym(U32, b, c, e) : {W.Apart(_, i, 0, Addr(w, two)) == True{} : Bool}
      %Equal.sym(Bool, U32.is_eq(0, c), False{}, q) : {Bool.or(Bool.not(_), Bool.not(U32.is_eq(Addr(w, two), i))) == True{} : Bool}
      {==}
    case True{}:
      %addr(w, two, a) : {Bool.or(Bool.not(U32.is_eq(0, b)), Bool.not(U32.is_eq(_, i))) == True{} : Bool}
      %Equal.sym(Bool, U32.is_eq(U32.add(Kn.Sum(Syms(w), Lw.Symbols(Lw.Rel(two), a)), Num(w)), i), False{}, Kl.never.has(ds, ks, Syms(w), Num(w), Lw.Symbols(Lw.Rel(two), a), i, nevers(Kn.Equals(ks, Syms(w)), ks, ds, w, two, a, sm, {==}, h), g)) : {Bool.or(Bool.not(U32.is_eq(0, b)), Bool.not(_)) == True{} : Bool}
      K.or.t(Bool.not(U32.is_eq(0, b)))

def apart(zs: Kw.Places(), +w: Spot, +two: Nat, +a: U32, +b: U32, +i: U32, +sm: Sw.Small(two), +m: {Misses(zs, w) == True{} : Bool}, h: Kw.At(zs, b, i, Lw.Symbols(Lw.Rel(two), a))) -> {W.Apart(b, i, 0, Addr(w, two)) == True{} : Bool}:
  match zs h:
    case Nil{} n:
      Empty.absurd({W.Apart(b, i, 0, Addr(w, two)) == True{} : Bool}, n)
    case Con{Kw.Place{+c, +ks, +ds}, +rest} Inl{(+e, +g)}:
      apart.of(U32.is_eq(0, c), ks, ds, b, c, i, w, two, a, sm, e, g, {==}, K.and.l(Bool.or(Bool.not(U32.is_eq(0, c)), Off(ks, ds, w)), Misses(rest, w), m))
    case Con{Kw.Place{+c, +ks, +ds}, +rest} Inr{g}:
      apart(rest, w, two, a, b, i, sm, K.and.r(Bool.or(Bool.not(U32.is_eq(0, c)), Off(ks, ds, w)), Misses(rest, w), m), g)

# Lists
# -----

def Same(+m: Mm.Buffers, +u: Mm.Buffers, +c: U32, +j: U32) -> Data:
  {Me.Read(u, c, j) == Me.Read(m, c, j) : Maybe<&2, U32>}

def same.of(n: Maybe<&2, Mm.Buffers>, +b: U32, +i: U32, +x: U32, +rest: List<&2, Kw.Put>, +m: Mm.Buffers, +u: Mm.Buffers, +c: U32, +j: U32, +w: {Me.Write(m, b, i, x) == n : Maybe<&2, Mm.Buffers>}, +o: {W.Apart(b, i, c, j) == True{} : Bool}, h: {Maybe.bind(&2, Mm.Buffers, Mm.Buffers, n, z => Kw.Puts(rest, z)) == Some{u} : Maybe<&2, Mm.Buffers>},
    next: @+z: Mm.Buffers -> {Kw.Puts(rest, z) == Some{u} : Maybe<&2, Mm.Buffers>} -> Same(z, u, c, j)) -> Same(m, u, c, j):
  match n:
    case None{}:
      K.none.some(Mm.Buffers, Same(m, u, c, j), u, h)
    case Some{+z}:
      Equal.trans(Maybe<&2, U32>, Me.Read(u, c, j), Me.Read(z, c, j), Me.Read(m, c, j), next(z)(h), W.other(m, b, i, x, z, c, j, w, o))

def words(ps: List<&2, Kw.Put>, +zs: Kw.Places(), +w: Spot, +two: Nat, +a: U32, +m: Mm.Buffers, +u: Mm.Buffers, +sm: Sw.Small(two), +k: {Misses(zs, w) == True{} : Bool}, e: {Kw.Puts(ps, m) == Some{u} : Maybe<&2, Mm.Buffers>}, h: Kw.Puts.in(ps, zs, Lw.Symbols(Lw.Rel(two), a))) -> Same(m, u, 0, Addr(w, two)):
  match ps h:
    case Nil{} _:
      %K.some.inj(Mm.Buffers, m, u, e) : Same(m, _, 0, Addr(w, two))
      {==}
    case Con{Kw.Put{+b, +i, +x}, +rest} Tuple{p, +r}:
      same.of(Me.Write(m, b, i, x), b, i, x, rest, m, u, 0, Addr(w, two), {==}, apart(zs, w, two, a, b, i, sm, k, p), e, +z => q => words(rest, zs, w, two, a, z, u, sm, k, q, r))

# LAW
def same(+zs: Kw.Places(), +w: Spot, +two: Nat, +a: U32, +m: Mm.Buffers, +u: Mm.Buffers, +sm: Sw.Small(two), +k: {Misses(zs, w) == True{} : Bool}, h: Kw.Wrote(zs, Lw.Symbols(Lw.Rel(two), a), m, u)) -> Same(m, u, 0, Addr(w, two)):
  match h:
    case (+ps, (e, i)):
      words(ps, zs, w, two, a, m, u, sm, k, e, i)

# Whole buffers
# -------------

def No.buffer(zs: Kw.Places(), +c: U32) -> Bool:
  match zs:
    case Nil{}:
      True{}
    case Con{Kw.Place{b, _, _}, rest}:
      Bool.and(Bool.not(U32.is_eq(b, c)), No.buffer(rest, c))

def buffer.at(zs: Kw.Places(), +c: U32, +b: U32, +i: U32, +ss: Us(), +k: {No.buffer(zs, c) == True{} : Bool}, h: Kw.At(zs, b, i, ss)) -> {U32.is_eq(b, c) == False{} : Bool}:
  match zs h:
    case Nil{} n:
      Empty.absurd({U32.is_eq(b, c) == False{} : Bool}, n)
    case Con{Kw.Place{+d, _, _}, +rest} Inl{(+e, _)}:
      %Equal.sym(U32, b, d, e) : {U32.is_eq(_, c) == False{} : Bool}
      ne.of(U32.is_eq(d, c), K.and.l(Bool.not(U32.is_eq(d, c)), No.buffer(rest, c), k))
    case Con{Kw.Place{+d, _, _}, +rest} Inr{g}:
      buffer.at(rest, c, b, i, ss, K.and.r(Bool.not(U32.is_eq(d, c)), No.buffer(rest, c), k), g)

def buffer.of(n: Maybe<&2, Mm.Buffers>, +b: U32, +i: U32, +x: U32, +rest: List<&2, Kw.Put>, +m: Mm.Buffers, +u: Mm.Buffers, +c: U32, +w: {Me.Write(m, b, i, x) == n : Maybe<&2, Mm.Buffers>}, +o: {U32.is_eq(b, c) == False{} : Bool}, h: {Maybe.bind(&2, Mm.Buffers, Mm.Buffers, n, z => Kw.Puts(rest, z)) == Some{u} : Maybe<&2, Mm.Buffers>},
    next: @+z: Mm.Buffers -> {Kw.Puts(rest, z) == Some{u} : Maybe<&2, Mm.Buffers>} -> Sc.Buffer.same(u, z, c)) -> Sc.Buffer.same(u, m, c):
  match n:
    case None{}:
      K.none.some(Mm.Buffers, Sc.Buffer.same(u, m, c), u, h)
    case Some{+z}:
      Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(u, c), Mm.Buffers.at(z, c), Mm.Buffers.at(m, c), next(z)(h), Tm.same.write(m, b, i, x, z, c, Bs.eq.flip(U32.is_eq(c, b), b, c, {==}, o), w))

def buffers(ps: List<&2, Kw.Put>, +zs: Kw.Places(), +ss: Us(), +m: Mm.Buffers, +u: Mm.Buffers, +c: U32, +k: {No.buffer(zs, c) == True{} : Bool}, e: {Kw.Puts(ps, m) == Some{u} : Maybe<&2, Mm.Buffers>}, h: Kw.Puts.in(ps, zs, ss)) -> Sc.Buffer.same(u, m, c):
  match ps h:
    case Nil{} _:
      %K.some.inj(Mm.Buffers, m, u, e) : Sc.Buffer.same(_, m, c)
      {==}
    case Con{Kw.Put{+b, +i, +x}, +rest} Tuple{p, +r}:
      buffer.of(Me.Write(m, b, i, x), b, i, x, rest, m, u, c, {==}, buffer.at(zs, c, b, i, ss, k, p), e, +z => q => buffers(rest, zs, ss, z, u, c, k, q, r))

# LAW. The arrays (c is 2) and the program (3)
def whole(+zs: Kw.Places(), +ss: Us(), +m: Mm.Buffers, +u: Mm.Buffers, +c: U32, +k: {No.buffer(zs, c) == True{} : Bool}, h: Kw.Wrote(zs, ss, m, u)) -> Sc.Buffer.same(u, m, c):
  match h:
    case (+ps, (e, i)):
      buffers(ps, zs, ss, m, u, c, k, e, i)

# What the pass and Save.code leave: some words that the state names
# ------------------------------------------------------------------

# the turns of a call; the epoch, the banks, the pieces, the place where the lane parks, a stop, and what it has to tell
def lefts() -> Gc.And({Misses(Lw.Places(), Spot.low{2}) == True{} : Bool}, Gc.And({Misses(Lw.Places(), Spot.link{47}) == True{} : Bool}, Gc.And({Misses(Lw.Places(), Spot.link{124}) == True{} : Bool}, Gc.And({Misses(Lw.Places(), Spot.link{17}) == True{} : Bool}, {No.buffer(Lw.Places(), 3) == True{} : Bool})))):
  ({==}, ({==}, ({==}, ({==}, {==}))))
