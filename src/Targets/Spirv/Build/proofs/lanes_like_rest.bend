import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nat.bend as Nt
import ../../../../Shared/proofs/num.bend as Nb
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/floats/numbers.bend as Fn
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/like_same.bend as Sa
import ../../Machine/proofs/host/low.bend as Lo
import ../../Machine/proofs/host/model.bend as Md
import ./lanes_boots_host.bend as Bh
import ./lanes_lists.bend as Ll
import ./lanes_scans.bend as Sn
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_follow.bend as F
import ./lanes_like.bend as L

import ../../Link/proofs/boot_line.bend as Bt
import ./lanes_like_host.bend as Lh
import ./lanes_like_free.bend as Lf
import ./lanes_like_words.bend as Lw
import ./lanes_walk_reads.bend as Wr

# More memory on the way, and no question
# =======================================
#
# The model has enough already, so it makes no step. LEMMA rest

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

def val(+w: Mm.Buffers, +i: U32, +x: U32, +y: U32, a: S.Control.is(w, i, x), b: S.Control.is(w, i, y)) -> {x == y : U32}:
  K.some.inj(U32, x, y, Equal.trans(Mu(), Some{x}, Me.Read(w, 0, i), Some{y}, Equal.sym(Mu(), Me.Read(w, 0, i), Some{x}, a), b))

def asked.is(+v: Mm.Buffers, +x: U32, h: S.Control.is(v, 0, x)) -> {F.Asked(v) == U32.is_eq(x, 4) : Bool}:
  %Equal.sym(U32, Sv.Spirv.control(v, 0), x, Lo.control(v, 0, x, h)) : {U32.is_eq(_, 4) == U32.is_eq(x, 4) : Bool}
  {==}

def pages.same(+v: Mm.Buffers, +b: U32, +p: U32, +q: U32, h: F.Pages(v, b, p), g: F.Pages(v, b, q)) -> {p == q : U32}:
  (lp, ep) = h
  (lq, eq) = g
  Sn.pages.one(p, q, Bt.pages.back(p, lp), Bt.pages.back(q, lq), K.some.inj(U32, U32.mul(p, 16384), U32.mul(q, 16384), Equal.trans(Mu(), Some{U32.mul(p, 16384)}, W.Size(v, b), Some{U32.mul(q, 16384)}, Equal.sym(Mu(), W.Size(v, b), Some{U32.mul(p, 16384)}, ep), eq)))

def pages.move(+v: Mm.Buffers, +w: Mm.Buffers, +b: U32, +p: U32, h: F.Pages(v, b, p), e: F.Size.same(v, w, b)) -> F.Pages(w, b, p):
  (lp, ep) = h
  (lp, Equal.trans(Mu(), W.Size(w, b), W.Size(v, b), Some{U32.mul(p, 16384)}, e, ep))

# The memory
# ----------

def first.of(x: Mu(), y: Mu(), +f: Mu(), +z: Mu(), a: Sa.Opt(Sa.Else(x, Sa.Else(y, f)), z), e: @+k: U32 -> @+e: {x == Some{k} : Mu()} -> {y == Some{k} : Mu()}) -> Sa.Opt(Sa.Else(y, f), z):
  match x y:
    case None{} _:
      a
    case Some{+k} y:
      %Equal.sym(Mu(), y, Some{k}, e(k)({==})) : Sa.Opt(Sa.Else(_, f), z)
      a

def later.one(+m: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +hs: L.Hs(), +i: U32, +g: N.Longer(v, w, 1), a: Sa.Mem(Sa.Late{Con{w, hs}, m, v}, i)) -> Sa.Mem(Sa.Late{hs, m, w}, i):
  first.of(Me.Read(v, 1, i), Me.Read(w, 1, i), Sa.Fst(hs, i), Sa.Raw(m, 1, i), a, +k => +e => Equal.trans(Mu(), Me.Read(w, 1, i), Me.Read(v, 1, i), Some{k}, Lh.turned(v, w, 1, i, Lh.longer.at(v, w, 1, i, g, Lh.in.of.read(v, 1, i, k, e))), e))

def later(n: Nat, +m: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +hs: L.Hs(), +g: N.Longer(v, w, 1), a: L.Mems(n, Con{w, hs}, m, v)) -> L.Mems(n, hs, m, w):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      (x, y) = a
      (later.one(m, v, w, hs, Gr.U(p), g, x), later(p, m, v, w, hs, g, y))

# The arrays
# ----------

def words.all(a: Maybe<&2, Mm.Buffer>, b: Maybe<&2, Mm.Buffer>, h: {N.Buffer.all(a) == N.Buffer.all(b) : Sa.Ws()}) -> {Sa.Words.of(a) == Sa.Words.of(b) : Sa.Ws()}:
  match a b:
    case None{} None{}:
      {==}
    case None{} Some{Mm.Buffer{_, _, _}}:
      h
    case Some{Mm.Buffer{_, _, _}} None{}:
      h
    case Some{Mm.Buffer{_, _, _}} Some{Mm.Buffer{_, _, _}}:
      h

# Control is as long
# ------------------

def far.at(+v: Mm.Buffers, +w: Mm.Buffers, +n: Nat, +i: U32, +h: S.Words.both(Nat.sub(n, 39n), v, 0, 39n, w, 0, 39n), +lo: Gc.Le(39n, U32.to_nat(i)), +l: Gc.Le(1n+U32.to_nat(i), n)) -> Lh.Is(v, w, 0, i):
  +x = {Nat.sub(U32.to_nat(i), 39n) : Nat}
  +e = {K.le.sub(39n, U32.to_nat(i), lo) : {Nat.add(39n, x) == U32.to_nat(i) : Nat}}
  %Ar.as.nat(i) : Lh.Is(v, w, 0, _)
  %e : Lh.Is(v, w, 0, Gr.U(_))
  Bh.both.at(Nat.sub(n, 39n), x, v, 0, 39n, w, K.le.lt(x, Nat.sub(n, 39n), Wr.down(39n, 1n+x, n, (%Equal.sym(Nat, Nat.add(39n, x), U32.to_nat(i), e) : Gc.Le(1n+_, n); l))), h)

def last.far(+p: U32, +i: U32, +b: Yes(U32.is_lt(127, p)), h: Lh.Last(p, i)) -> Gc.Le(39n, U32.to_nat(i)):
  match h:
    case Inl{e}:
      K.le.trans(39n, 127n, U32.to_nat(i), {==}, {(%Equal.sym(Nat, 1n+U32.to_nat(i), U32.to_nat(p), e) : Gc.Le(128n, _); K.lt.le(127n, U32.to_nat(p), Q.lt.nat(127, p, b))) : Gc.Le(128n, 1n+U32.to_nat(i))})
    case Inr{e}:
      %Equal.sym(U32, i, 1073741823, e) : Gc.Le(39n, U32.to_nat(_))
      Q.le.nat(39, 1073741823, {==})

def less.zero(+two: Nat, +m: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +es: {W.Size(m, 0) == Some{Gr.U(Sl.Slice.size(two))} : Mu()}, bg: Lo.Big(m), h: Sa.Less(m, v, 0), +r: S.Words.both(Nat.sub(Sl.Slice.size(two), 39n), v, 0, 39n, w, 0, 39n)) -> Sa.Less(m, w, 0):
  (+n, bg1) = bg
  (en, +ln) = bg1
  (+p, h1) = h
  (+ep, l) = h1
  +q = {K.some.inj(U32, p, Gr.U(Sl.Slice.size(two)), Equal.trans(Mu(), Some{p}, W.Size(m, 0), Some{Gr.U(Sl.Slice.size(two))}, Equal.sym(Mu(), W.Size(m, 0), Some{p}, ep), es)) : {p == Gr.U(Sl.Slice.size(two)) : U32}}
  +k = {K.some.inj(U32, n, p, Equal.trans(Mu(), Some{n}, W.Size(m, 0), Some{p}, Equal.sym(Mu(), W.Size(m, 0), Some{n}, en), ep)) : {n == p : U32}}
  +b = {(%k : Yes(U32.is_lt(127, _)); ln) : Yes(U32.is_lt(127, p))}
  +f = {(%Equal.sym(U32, p, Gr.U(Sl.Slice.size(two)), q) : Gc.Le(U32.to_nat(_), Sl.Slice.size(two)); Ll.number.le(Sl.Slice.size(two))) : Gc.Le(U32.to_nat(p), Sl.Slice.size(two))}
  (p, (ep, Lh.less.of(U32.to_nat(p), v, w, 0, p, {==}, l, +i => +la => lt => _ => far.at(v, w, Sl.Slice.size(two), i, r, last.far(p, i, b, la), K.le.trans(1n+U32.to_nat(i), U32.to_nat(p), Sl.Slice.size(two), K.lt.le(U32.to_nat(i), U32.to_nat(p), lt), f)))))

# The counts of the pages
# -----------------------

def two.move(+m: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +s: F.Size.same(v, w, 2), +e: F.Word.same(v, w, 38), h: Gc.Alt(F.Word.same(m, v, 38), Hp.Ex(U32, x => Gc.And(F.Pages(v, 2, x), S.Control.is(v, 38, x))))) -> Gc.Alt(F.Word.same(m, w, 38), Hp.Ex(U32, x => Gc.And(F.Pages(w, 2, x), S.Control.is(w, 38, x)))):
  match h:
    case Inl{a}:
      Inl{Equal.trans(Mu(), Me.Read(w, 0, 38), Me.Read(v, 0, 38), Me.Read(m, 0, 38), e, a)}
    case Inr{Tuple{+x, Tuple{a, b}}}:
      Inr{(x, (pages.move(v, w, 2, x, a, s), Equal.trans(Mu(), Me.Read(w, 0, 38), Me.Read(v, 0, 38), Some{x}, e, b)))}

# what the word 34 may be
def Thirty(+m: Mm.Buffers, +v: Mm.Buffers, +p: U32, +q: U32) -> Data:
  Gc.Alt(F.Word.same(m, v, 34), Gc.Alt(F.Wants(v), Hp.Ex(U32, z => Gc.And(S.Control.is(v, 34, z), Gc.And({U32.is_le(p, z) == True{} : Bool}, {U32.is_le(z, q) == True{} : Bool})))))

def le.same(+p: U32) -> Yes(U32.is_le(p, p)):
  Lh.le.of.nat(p, p, K.le.refl(U32.to_nat(p)))

def thirty.as(+m: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +p: U32, +q: U32, nw: F.Wants(v) -> Empty, e: F.Word.same(v, w, 34), h: Thirty(m, v, p, q)) -> Thirty(m, w, p, q):
  match h:
    case Inl{a}:
      Inl{Equal.trans(Mu(), Me.Read(w, 0, 34), Me.Read(v, 0, 34), Me.Read(m, 0, 34), e, a)}
    case Inr{Inl{a}}:
      Empty.absurd(Thirty(m, w, p, q), nw(a))
    case Inr{Inr{Tuple{+z, Tuple{a, b}}}}:
      Inr{Inr{(z, (Equal.trans(Mu(), Me.Read(w, 0, 34), Me.Read(v, 0, 34), Some{z}, e, a), b))}}

def thirty.now(+m: Mm.Buffers, +w: Mm.Buffers, +p: U32, +q: U32, +l: Yes(U32.is_le(p, q)), a: S.Control.is(w, 34, q)) -> Thirty(m, w, p, q):
  Inr{Inr{(q, (a, (l, le.same(q))))}}

# the pages of the lane are more now, or as many. p: those of the model
def one.move(+m: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +most: U32, +p: U32, +q: U32, nw: F.Wants(v) -> Empty, +l: Yes(U32.is_le(p, q)), pm: F.Pages(m, 1, p), +pv: F.Pages(v, 1, q), t: Thirty(m, v, p, q),
  h: Hp.Ex(U32, a => Hp.Ex(U32, b => Gc.And(Gc.And(F.Pages(v, 1, a), F.Pages(w, 1, b)), Gc.Alt(Gc.And({a == b : U32}, Gc.Alt(F.Word.same(v, w, 34), S.Control.is(w, 34, b))), Gc.And(S.Control.is(w, 34, b), Gc.And({U32.is_le(a, b) == True{} : Bool}, {U32.is_le(b, Md.Cap(most)) == True{} : Bool}))))))) ->
  Hp.Ex(U32, a => Hp.Ex(U32, b => Gc.And({U32.is_le(a, b) == True{} : Bool}, Gc.And(Gc.And(F.Pages(m, 1, a), F.Pages(w, 1, b)), Thirty(m, w, a, b))))):
  (+a, h1) = h
  (+b, h2) = h1
  (h3, h4) = h2
  (pa, pb) = h3
  +e = {pages.same(v, 1, q, a, pv, pa) : {q == a : U32}}
  match h4:
    case Inl{Tuple{+f, Inl{c}}}:
      (p, (q, (l, ((pm, (%Equal.sym(U32, q, b, Equal.trans(U32, q, a, b, e, f)) : F.Pages(w, 1, _); pb)), thirty.as(m, v, w, p, q, nw, c, t)))))
    case Inl{Tuple{+f, Inr{c}}}:
      (p, (q, (l, ((pm, (%Equal.sym(U32, q, b, Equal.trans(U32, q, a, b, e, f)) : F.Pages(w, 1, _); pb)), thirty.now(m, w, p, q, l, (%Equal.sym(U32, q, b, Equal.trans(U32, q, a, b, e, f)) : S.Control.is(w, 34, _); c))))))
    case Inr{Tuple{c, Tuple{+d, _}}}:
      +k = {Lh.le.both(p, q, b, l, (%Equal.sym(U32, q, a, e) : Yes(U32.is_le(_, b)); d)) : Yes(U32.is_le(p, b))}
      (p, (b, (k, ((pm, pb), thirty.now(m, w, p, b, k, c)))))
