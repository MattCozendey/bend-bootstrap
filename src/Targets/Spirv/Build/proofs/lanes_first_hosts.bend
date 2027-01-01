# The words for the host, written last
# ====================================
#
# ./lanes_owner_steps.bend puts the words 0, 3 and 4 of control behind all others that the first lane writes when it decides. Here: when only these are written, Near of ./lanes_still.bend holds from the buffers before to those after,
# for the lane 0. So all clauses that ./lanes_still_state.bend carries over stay.

import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/u32.bend as Qu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/known_writes.bend as Kw
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/writes_split.bend as Ws
import ./lanes_first_writes.bend as Fa
import ./lanes_state.bend as S
import ./lanes_still.bend as Q

def Puts() -> Data:
  List<&2, Kw.Put>

def Mb() -> Data:
  Maybe<&2, Mm.Buffers>

def No(b: Bool) -> Data:
  {b == False{} : Bool}

# Each other word
# ---------------

# the word j is none of the three
def Free(+j: U32) -> Data:
  Gc.And(No(U32.is_eq(j, 0)), Gc.And(No(U32.is_eq(j, 3)), No(U32.is_eq(j, 4))))

def apart.of(p: Bool, q: Bool, h: No(q)) -> {Bool.or(p, Bool.not(q)) == True{} : Bool}:
  match p q:
    case True{} _:
      {==}
    case False{} False{}:
      {==}
    case False{} True{}:
      K.ft({Bool.or(False{}, Bool.not(True{})) == True{} : Bool}, h)

def apart(+b: U32, +i: U32, +j: U32, h: Ws.Host(b, i), f: Free(j)) -> {W.Apart(b, i, 0, j) == True{} : Bool}:
  match h f:
    case Tuple{_, Inl{+e}} Tuple{n0, _}:
      apart.of(Bool.not(U32.is_eq(0, b)), U32.is_eq(j, i), (%Equal.sym(U32, i, 0, e) : No(U32.is_eq(j, _)); n0))
    case Tuple{_, Inr{Inl{+e}}} Tuple{_, Tuple{n3, _}}:
      apart.of(Bool.not(U32.is_eq(0, b)), U32.is_eq(j, i), (%Equal.sym(U32, i, 3, e) : No(U32.is_eq(j, _)); n3))
    case Tuple{_, Inr{Inr{+e}}} Tuple{_, Tuple{_, n4}}:
      apart.of(Bool.not(U32.is_eq(0, b)), U32.is_eq(j, i), (%Equal.sym(U32, i, 4, e) : No(U32.is_eq(j, _)); n4))

def Same(+k: Mm.Buffers, +u: Mm.Buffers, +j: U32) -> Data:
  {Me.Read(u, 0, j) == Me.Read(k, 0, j) : Maybe<&2, U32>}

def kept.of(n: Mb(), +b: U32, +i: U32, +x: U32, +rest: Puts(), +k: Mm.Buffers, +u: Mm.Buffers, +j: U32, +w: {Me.Write(k, b, i, x) == n : Mb()}, +a: {W.Apart(b, i, 0, j) == True{} : Bool}, h: {Maybe.bind(&2, Mm.Buffers, Mm.Buffers, n, z => Kw.Puts(rest, z)) == Some{u} : Mb()}, f: @+z: Mm.Buffers -> {Kw.Puts(rest, z) == Some{u} : Mb()} -> Same(z, u, j)) -> Same(k, u, j):
  match n:
    case None{}:
      K.none.some(Mm.Buffers, Same(k, u, j), u, h)
    case Some{+z}:
      Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, j), Me.Read(z, 0, j), Me.Read(k, 0, j), f(z)(h), W.other(k, b, i, x, z, 0, j, w, a))

def kept(hs: Puts(), +k: Mm.Buffers, +u: Mm.Buffers, +j: U32, +f: Free(j), o: Ws.All.host(hs), h: {Kw.Puts(hs, k) == Some{u} : Mb()}) -> Same(k, u, j):
  match hs o:
    case Nil{} _:
      %K.some.inj(Mm.Buffers, k, u, h) : Same(k, _, j)
      {==}
    case Con{Kw.Put{+b, +i, +x}, +rest} Tuple{+a, +more}:
      kept.of(Me.Write(k, b, i, x), b, i, x, rest, k, u, j, {==}, apart(b, i, j, a, f), h, +z => e => kept(rest, z, u, j, f, more, e))

# The other buffers, and the size
# -------------------------------

def buffer.of(n: Mb(), +b: U32, +i: U32, +x: U32, +rest: Puts(), +k: Mm.Buffers, +u: Mm.Buffers, +c: U32, +w: {Me.Write(k, b, i, x) == n : Mb()}, +a: No(U32.is_eq(c, b)), h: {Maybe.bind(&2, Mm.Buffers, Mm.Buffers, n, z => Kw.Puts(rest, z)) == Some{u} : Mb()}, f: @+z: Mm.Buffers -> {Kw.Puts(rest, z) == Some{u} : Mb()} -> Sc.Buffer.same(u, z, c)) -> Sc.Buffer.same(u, k, c):
  match n:
    case None{}:
      K.none.some(Mm.Buffers, Sc.Buffer.same(u, k, c), u, h)
    case Some{+z}:
      Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(u, c), Mm.Buffers.at(z, c), Mm.Buffers.at(k, c), f(z)(h), Sc.buffer.keep(k, b, i, x, z, c, a, w))

def host.zero(+b: U32, +i: U32, h: Ws.Host(b, i)) -> {b == 0 : U32}:
  match h:
    case (e, _):
      e

def buffer(hs: Puts(), +k: Mm.Buffers, +u: Mm.Buffers, +c: U32, +n: No(U32.is_eq(c, 0)), o: Ws.All.host(hs), h: {Kw.Puts(hs, k) == Some{u} : Mb()}) -> Sc.Buffer.same(u, k, c):
  match hs o:
    case Nil{} _:
      %K.some.inj(Mm.Buffers, k, u, h) : Sc.Buffer.same(_, k, c)
      {==}
    case Con{Kw.Put{+b, +i, +x}, +rest} Tuple{+a, +more}:
      buffer.of(Me.Write(k, b, i, x), b, i, x, rest, k, u, c, {==}, (%Equal.sym(U32, b, 0, host.zero(b, i, a)) : No(U32.is_eq(c, _)); n), h, +z => e => buffer(rest, z, u, c, n, more, e))

def size.of(n: Mb(), +b: U32, +i: U32, +x: U32, +rest: Puts(), +k: Mm.Buffers, +u: Mm.Buffers, +w: {Me.Write(k, b, i, x) == n : Mb()}, h: {Maybe.bind(&2, Mm.Buffers, Mm.Buffers, n, z => Kw.Puts(rest, z)) == Some{u} : Mb()}, f: @+z: Mm.Buffers -> {Kw.Puts(rest, z) == Some{u} : Mb()} -> {W.Size(u, 0) == W.Size(z, 0) : Maybe<&2, U32>}) -> {W.Size(u, 0) == W.Size(k, 0) : Maybe<&2, U32>}:
  match n:
    case None{}:
      K.none.some(Mm.Buffers, ({W.Size(u, 0) == W.Size(k, 0) : Maybe<&2, U32>}), u, h)
    case Some{+z}:
      Equal.trans(Maybe<&2, U32>, W.Size(u, 0), W.Size(z, 0), W.Size(k, 0), f(z)(h), W.size(k, b, i, x, z, 0, w))

def size(hs: Puts(), +k: Mm.Buffers, +u: Mm.Buffers, h: {Kw.Puts(hs, k) == Some{u} : Mb()}) -> {W.Size(u, 0) == W.Size(k, 0) : Maybe<&2, U32>}:
  match hs:
    case Nil{}:
      %K.some.inj(Mm.Buffers, k, u, h) : {W.Size(_, 0) == W.Size(k, 0) : Maybe<&2, U32>}
      {==}
    case Con{Kw.Put{+b, +i, +x}, +rest}:
      size.of(Me.Write(k, b, i, x), b, i, x, rest, k, u, {==}, h, +z => e => size(rest, z, u, e))

# In the slice of the first lane
# ------------------------------

def or.l(a: Bool, b: Bool, h: No(a || b)) -> No(a):
  match a:
    case True{}:
      h
    case False{}:
      {==}

def or.r(a: Bool, b: Bool, h: No(a || b)) -> No(b):
  match a:
    case True{}:
      K.ft(No(b), h)
    case False{}:
      h

def small(+two: Nat, +p: Nat, +hp: Gc.Le(1n+p, Sl.Slice.size(two)), sm: Sw.Small(two)) -> {Nu.fits(Nm.n32(), p) == True{} : Bool}:
  match sm:
    case (+f, _):
      Nu.fits.le(Nm.n32(), p, Sl.Slice.size(two), K.le.trans(p, 1n+p, Sl.Slice.size(two), K.le.right(1n, p), hp), f)

# n: the word, m: one of the three
def ne(+p: Nat, +m: Nat, +fp: {Nu.fits(Nm.n32(), p) == True{} : Bool}, +fm: {Nu.fits(Nm.n32(), m) == True{} : Bool}, h: No(Nat.is_eq(p, m))) -> No(U32.is_eq(Gr.U(p), Gr.U(m))):
  %Nu.u32.from(p) : No(U32.is_eq(_, Gr.U(m)))
  %Nu.u32.from(m) : No(U32.is_eq(U32.from_nat(p), _))
  Equal.trans(Bool, U32.is_eq(U32.from_nat(p), U32.from_nat(m)), Nat.is_eq(p, m), False{}, Qu.u32.eq.nat(p, m, fp, fm), h)

def free.first(+p: Nat, +fp: {Nu.fits(Nm.n32(), p) == True{} : Bool}, +h: No(Q.Is.host(p))) -> Free(Gr.U(p)):
  +h1 = {or.r(Nat.is_eq(p, 0n), Q.Has([3n, 4n, 5n, 13n, 14n, 15n], p), h) : No(Q.Has([3n, 4n, 5n, 13n, 14n, 15n], p))}
  +h2 = {or.r(Nat.is_eq(p, 3n), Q.Has([4n, 5n, 13n, 14n, 15n], p), h1) : No(Q.Has([4n, 5n, 13n, 14n, 15n], p))}
  (ne(p, 0n, fp, {==}, or.l(Nat.is_eq(p, 0n), Q.Has([3n, 4n, 5n, 13n, 14n, 15n], p), h)), (ne(p, 3n, fp, {==}, or.l(Nat.is_eq(p, 3n), Q.Has([4n, 5n, 13n, 14n, 15n], p), h1)), ne(p, 4n, fp, {==}, or.l(Nat.is_eq(p, 4n), Q.Has([5n, 13n, 14n, 15n], p), h2))))

def Loose(+b: Bool, +r: Bool, +links: Nat, +start: U32, +k: Mm.Buffers, +u: Mm.Buffers, +p: Nat) -> Data:
  Gc.Alt(S.Yes(b && Q.Is.loose(r, links, p)), {Me.Read(u, 0, U32.add(start, Gr.U(p))) == Me.Read(k, 0, U32.add(start, Gr.U(p))) : Maybe<&2, U32>})

def yes.or(q: Bool, +c: Bool, +a: Bool, +e: {a == q : Bool}, +h: {q == True{} : Bool}) -> {a || c == True{} : Bool}:
  %Equal.sym(Bool, a, True{}, Equal.trans(Bool, a, q, True{}, e, h)) : {_ || c == True{} : Bool}
  {==}

def first.if(q: Bool, +r: Bool, +two: Nat, +k: Mm.Buffers, +u: Mm.Buffers, +hs: Puts(), +p: Nat, +fp: {Nu.fits(Nm.n32(), p) == True{} : Bool}, +e: {Q.Is.host(p) == q : Bool}, +o: Ws.All.host(hs), +h: {Kw.Puts(hs, k) == Some{u} : Mb()}) -> Loose(True{}, r, Sl.Slice.links(two), Sw.At(0n, two), k, u, p):
  match q:
    case True{}:
      Inl{yes.or(True{}, Q.Is.link(r, Nat.sub(p, Sl.Slice.links(two))), Q.Is.host(p), e, {==})}
    case False{}:
      Inr{(%Equal.sym(U32, U32.add(0, Gr.U(p)), Gr.U(p), Gr.zero.l(Gr.U(p))) : Same(k, u, _); kept(hs, k, u, Gr.U(p), free.first(p, fp, e), o, h))}

# In the slices of the others
# ---------------------------

def other(+i: Nat, +two: Nat, +p: Nat, +f: Fa.Fit(two), +hi: Gc.Le(2n+i, 64n), +hp: Gc.Le(1n+p, Sl.Slice.size(two))) -> Free(Gr.U(Nat.add(Nat.mul(1n+i, Sl.Slice.size(two)), p))):
  (Fa.apart(two, 1n+i, 0n, p, f, K.le.of_zero(i), hi, {==}, hp), (Fa.apart(two, 1n+i, 3n, p, f, K.le.of_zero(i), hi, {==}, hp), Fa.apart(two, 1n+i, 4n, p, f, K.le.of_zero(i), hi, {==}, hp)))

def word(i: Nat, +r: Bool, +two: Nat, +k: Mm.Buffers, +u: Mm.Buffers, +hs: Puts(), +p: Nat, +sm: Sw.Small(two), +f: Fa.Fit(two), +hi: Gc.Le(1n+i, 64n), +hp: Gc.Le(1n+p, Sl.Slice.size(two)), +o: Ws.All.host(hs), +h: {Kw.Puts(hs, k) == Some{u} : Mb()}) -> Loose(Nat.is_eq(i, 0n), r, Sl.Slice.links(two), Sw.At(i, two), k, u, p):
  match i:
    case 0n:
      first.if(Q.Is.host(p), r, two, k, u, hs, p, small(two, p, hp, sm), {==}, o, h)
    case 1n+(+i):
      Inr{(%Gr.nat(Nat.mul(1n+i, Sl.Slice.size(two)), p) : Same(k, u, _); kept(hs, k, u, Gr.U(Nat.add(Nat.mul(1n+i, Sl.Slice.size(two)), p)), other(i, two, p, f, hi, hp), o, h))}

def words(n: Nat, +i: Nat, +r: Bool, +two: Nat, +k: Mm.Buffers, +u: Mm.Buffers, +hs: Puts(), +sm: Sw.Small(two), +f: Fa.Fit(two), +hi: Gc.Le(1n+i, 64n), +hn: Gc.Le(n, Sl.Slice.size(two)), +o: Ws.All.host(hs), +h: {Kw.Puts(hs, k) == Some{u} : Mb()}) -> Q.Raw.sim(n, Nat.is_eq(i, 0n), r, Sl.Slice.links(two), Sw.At(i, two), k, u):
  match n:
    case 0n:
      Unit{}
    case 1n+(+p):
      (word(i, r, two, k, u, hs, p, sm, f, hi, hn, o, h), words(p, i, r, two, k, u, hs, sm, f, hi, K.le.trans(p, 1n+p, Sl.Slice.size(two), K.le.right(1n, p), hn), o, h))

# The status
# ----------

def both(n: Nat, +i: Nat, +two: Nat, +k: Mm.Buffers, +u: Mm.Buffers, +hs: Puts(), +f: Fa.Fit(two), +hi: Gc.Le(2n+i, 64n), +hn: Gc.Le(n, Sl.Slice.size(two)), +o: Ws.All.host(hs), +h: {Kw.Puts(hs, k) == Some{u} : Mb()}) -> S.Words.both(n, u, 0, Nat.mul(1n+i, Sl.Slice.size(two)), k, 0, Nat.mul(1n+i, Sl.Slice.size(two))):
  match n:
    case 0n:
      Unit{}
    case 1n+(+p):
      (kept(hs, k, u, Gr.U(Nat.add(Nat.mul(1n+i, Sl.Slice.size(two)), p)), other(i, two, p, f, hi, hn), o, h), both(p, i, two, k, u, hs, f, hi, K.le.trans(p, 1n+p, Sl.Slice.size(two), K.le.right(1n, p), hn), o, h))

def status(i: Nat, +two: Nat, +k: Mm.Buffers, +u: Mm.Buffers, +hs: Puts(), +f: Fa.Fit(two), +hi: Gc.Le(1n+i, 64n), +o: Ws.All.host(hs), +h: {Kw.Puts(hs, k) == Some{u} : Mb()}, +st: Q.Status(k, u, 0n)) -> Q.Status.of(i, k, u, Nat.mul(i, Sl.Slice.size(two))):
  match i:
    case 0n:
      st
    case 1n+(+i):
      both(5n, i, two, k, u, hs, f, hi, {==}, o, h)

def slices(n: Nat, +r: Bool, +two: Nat, +k: Mm.Buffers, +u: Mm.Buffers, +hs: Puts(), +sm: Sw.Small(two), +f: Fa.Fit(two), +hn: Gc.Le(n, 64n), +o: Ws.All.host(hs), +h: {Kw.Puts(hs, k) == Some{u} : Mb()}, +st: Q.Status(k, u, 0n)) -> Q.Slices.sim(n, 0n, r, two, k, u):
  match n:
    case 0n:
      Unit{}
    case 1n+(+i):
      ((words(Sl.Slice.size(two), i, r, two, k, u, hs, sm, f, hn, K.le.refl(Sl.Slice.size(two)), o, h), status(i, two, k, u, hs, f, hn, o, h, st)), slices(i, r, two, k, u, hs, sm, f, K.le.trans(i, 1n+i, 64n, K.le.right(1n, i), hn), o, h, st))

# the host does not write At.short
def wish(+hs: Puts(), +two: Nat, +k: Mm.Buffers, +u: Mm.Buffers, +f: Free(Gr.U(Nat.add(Sl.Slice.links(two), 89n))), +o: Ws.All.host(hs), +h: {Kw.Puts(hs, k) == Some{u} : Mb()}) -> Q.Wish(two, k, u):
  Inl{(%Gr.nat(Sl.Slice.links(two), 89n) : {Me.Read(u, 0, _) == Me.Read(k, 0, _) : Maybe<&2, U32>}; kept(hs, k, u, Gr.U(Nat.add(Sl.Slice.links(two), 89n)), f, o, h))}

# LAW. st: the words of the question are as they were, or nothing was asked for, and perhaps the lane asks now
def near(+hs: Puts(), +r: Bool, +two: Nat, +k: Mm.Buffers, +u: Mm.Buffers, +sm: Sw.Small(two), +f: Fa.Fit(two), +o: Ws.All.host(hs), +h: {Kw.Puts(hs, k) == Some{u} : Mb()}, +st: Q.Status(k, u, 0n)) -> Q.Near(0n, r, two, k, u):
  (size(hs, k, u, h), ((buffer(hs, k, u, 1, {==}, o, h), (buffer(hs, k, u, 2, {==}, o, h), buffer(hs, k, u, 3, {==}, o, h))), (slices(64n, r, two, k, u, hs, sm, f, {==}, o, h, st), wish(hs, two, k, u, free.first(Nat.add(Sl.Slice.links(two), 89n), small(two, Nat.add(Sl.Slice.links(two), 89n), Sl.link.word(two, 89n, {==}), sm), Q.host.no(two, 89n)), o, h))))
