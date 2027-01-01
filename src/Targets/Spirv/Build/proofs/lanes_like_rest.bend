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
def Two(+m: Mm.Buffers, +v: Mm.Buffers) -> Data:
  Gc.Alt(F.Word.same(m, v, 38), Gc.Alt(Hp.Ex(U32, x => Gc.And(F.Pages(v, 2, x), S.Control.is(v, 38, x))), F.Untold(m, 38)))

def two.move(+m: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +s: F.Size.same(v, w, 2), +e: F.Word.same(v, w, 38), h: Two(m, v)) -> Two(m, w):
  match h:
    case Inl{a}:
      Inl{Equal.trans(Mu(), Me.Read(w, 0, 38), Me.Read(v, 0, 38), Me.Read(m, 0, 38), e, a)}
    case Inr{Inl{Tuple{+x, Tuple{a, b}}}}:
      Inr{Inl{(x, (pages.move(v, w, 2, x, a, s), Equal.trans(Mu(), Me.Read(w, 0, 38), Me.Read(v, 0, 38), Some{x}, e, b)))}}
    case Inr{Inr{a}}:
      Inr{Inr{a}}

# what the word 34 may be
def Thirty(+m: Mm.Buffers, +v: Mm.Buffers, +p: U32, +q: U32) -> Data:
  Gc.Alt(F.Word.same(m, v, 34), Gc.Alt(F.Wants(v), Gc.Alt(Hp.Ex(U32, z => Gc.And(S.Control.is(v, 34, z), Gc.And({U32.is_le(p, z) == True{} : Bool}, {U32.is_le(z, q) == True{} : Bool}))), F.Untold(m, 34))))

def le.same(+p: U32) -> Yes(U32.is_le(p, p)):
  Lh.le.of.nat(p, p, K.le.refl(U32.to_nat(p)))

def thirty.as(+m: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +p: U32, +q: U32, nw: F.Wants(v) -> Empty, e: F.Word.same(v, w, 34), h: Thirty(m, v, p, q)) -> Thirty(m, w, p, q):
  match h:
    case Inl{a}:
      Inl{Equal.trans(Mu(), Me.Read(w, 0, 34), Me.Read(v, 0, 34), Me.Read(m, 0, 34), e, a)}
    case Inr{Inl{a}}:
      Empty.absurd(Thirty(m, w, p, q), nw(a))
    case Inr{Inr{Inl{Tuple{+z, Tuple{a, b}}}}}:
      Inr{Inr{Inl{(z, (Equal.trans(Mu(), Me.Read(w, 0, 34), Me.Read(v, 0, 34), Some{z}, e, a), b))}}}
    case Inr{Inr{Inr{a}}}:
      Inr{Inr{Inr{a}}}

def thirty.now(+m: Mm.Buffers, +w: Mm.Buffers, +p: U32, +q: U32, +l: Yes(U32.is_le(p, q)), a: S.Control.is(w, 34, q)) -> Thirty(m, w, p, q):
  Inr{Inr{Inl{(q, (a, (l, le.same(q))))}}}

# how the memory of the lane got longer
def Grew(+v: Mm.Buffers, +w: Mm.Buffers, +most: U32, +a: U32, +b: U32) -> Data:
  Gc.Alt(Gc.And({a == b : U32}, Gc.Alt(F.Word.same(v, w, 34), S.Control.is(w, 34, b))), Gc.And(Gc.Alt(S.Control.is(w, 34, b), Gc.And(F.Wants(v), F.Word.same(v, w, 34))), Gc.And({U32.is_le(a, b) == True{} : Bool}, {U32.is_le(b, Md.Cap(most)) == True{} : Bool})))

def One(+m: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Hp.Ex(U32, a => Hp.Ex(U32, b => Gc.And({U32.is_le(a, b) == True{} : Bool}, Gc.And(Gc.And(F.Pages(m, 1, a), F.Pages(w, 1, b)), Thirty(m, w, a, b)))))

def grew(+m: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +most: U32, +p: U32, +q: U32, +b: U32, nw: F.Wants(v) -> Empty, +l: Yes(U32.is_le(p, q)), pm: F.Pages(m, 1, p), +pb: F.Pages(w, 1, b), t: Thirty(m, v, p, q), h: Grew(v, w, most, q, b)) -> One(m, w):
  match h:
    case Inl{Tuple{+f, Inl{c}}}:
      (p, (q, (l, ((pm, (%Equal.sym(U32, q, b, f) : F.Pages(w, 1, _); pb)), thirty.as(m, v, w, p, q, nw, c, t)))))
    case Inl{Tuple{+f, Inr{c}}}:
      (p, (q, (l, ((pm, (%Equal.sym(U32, q, b, f) : F.Pages(w, 1, _); pb)), thirty.now(m, w, p, q, l, (%Equal.sym(U32, q, b, f) : S.Control.is(w, 34, _); c))))))
    case Inr{Tuple{Inl{c}, Tuple{+d, _}}}:
      +k = {Lh.le.both(p, q, b, l, d) : Yes(U32.is_le(p, b))}
      (p, (b, (k, ((pm, pb), thirty.now(m, w, p, b, k, c)))))
    case Inr{Tuple{Inr{Tuple{c, _}}, _}}:
      Empty.absurd(One(m, w), nw(c))

# the pages of the lane are more now, or as many. p: those of the model
def one.move(+m: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +most: U32, +p: U32, +q: U32, nw: F.Wants(v) -> Empty, +l: Yes(U32.is_le(p, q)), pm: F.Pages(m, 1, p), +pv: F.Pages(v, 1, q), t: Thirty(m, v, p, q),
  h: Hp.Ex(U32, a => Hp.Ex(U32, b => Gc.And(Gc.And(F.Pages(v, 1, a), F.Pages(w, 1, b)), Grew(v, w, most, a, b))))) -> One(m, w):
  (+a, h1) = h
  (+b, h2) = h1
  (h3, h4) = h2
  (pa, pb) = h3
  grew(m, v, w, most, p, q, b, nw, l, pm, pb, t, (%Equal.sym(U32, q, a, pages.same(v, 1, q, a, pv, pa)) : Grew(v, w, most, _, b); h4))

def one.of(+m: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +most: U32, nw: F.Wants(v) -> Empty, o: One(m, v), h: Hp.Ex(U32, a => Hp.Ex(U32, b => Gc.And(Gc.And(F.Pages(v, 1, a), F.Pages(w, 1, b)), Grew(v, w, most, a, b))))) -> One(m, w):
  (+p, o1) = o
  (+q, o2) = o1
  (+l, o3) = o2
  (o4, t) = o3
  (pm, pv) = o4
  one.move(m, v, w, most, p, q, nw, l, pm, pv, t, h)

# the machine asked nothing
def not.four(-G: Type, +v: Mm.Buffers, +z: S.Control.is(v, 0, 0), h: S.Control.is(v, 0, 4)) -> G:
  K.ft(G, Equal.cong(Mu(), Bool, x => U32.is_eq(Maybe.default(&2, U32, x, 0), 0), Some{0}, Some{4}, Equal.trans(Mu(), Some{0}, Me.Read(v, 0, 0), Some{4}, Equal.sym(Mu(), Me.Read(v, 0, 0), Some{0}, z), h)))

def no.wants(+v: Mm.Buffers, +z: S.Control.is(v, 0, 0), h: F.Wants(v)) -> Empty:
  (a, _) = h
  not.four(Empty, v, z, a)

def arrays.same(+v: Mm.Buffers, +w: Mm.Buffers, +z: S.Control.is(v, 0, 0), h: Gc.Alt(Gc.And(S.Control.is(v, 0, 4), S.Control.is(v, 3, 2)), Gc.And(F.Size.same(v, w, 2), F.Word.same(v, w, 38)))) -> K.P2(F.Size.same(v, w, 2), F.Word.same(v, w, 38)):
  match h:
    case Inl{Tuple{a, _}}:
      not.four(K.P2(F.Size.same(v, w, 2), F.Word.same(v, w, 38)), v, z, a)
    case Inr{Tuple{a, b}}:
      (a, b)

def arrays.move(+m: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +e: F.Size.same(m, v, 2), +t: Two(m, v), h: K.P2(F.Size.same(v, w, 2), F.Word.same(v, w, 38))) -> Gc.And(F.Size.same(m, w, 2), Two(m, w)):
  (+a, +b) = h
  (Equal.trans(Mu(), W.Size(w, 2), W.Size(v, 2), W.Size(m, 2), a, e), two.move(m, v, w, a, b, t))

def word.move(+m: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +i: U32, a: F.Word.same(m, v, i), b: F.Word.same(v, w, i)) -> F.Word.same(m, w, i):
  Equal.trans(Mu(), Me.Read(w, 0, i), Me.Read(v, 0, i), Me.Read(m, 0, i), b, a)

def pages.like(host: Bool, +most: U32, +m: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +z: S.Control.is(v, 0, 0), p: F.Pages.like(host, m, v), a: F.Answers(host, most, v, w)) -> F.Pages.like(host, m, w):
  match host p a:
    case True{} Tuple{Tuple{e, t}, o} Tuple{_, Tuple{x, y}}:
      (arrays.move(m, v, w, e, t, arrays.same(v, w, z, x)), one.of(m, v, w, most, no.wants(v, z), o, y))
    case False{} Tuple{e, t} Tuple{_, Tuple{x, Tuple{y, _}}}:
      (word.move(m, v, w, 34, e, x), word.move(m, v, w, 38, t, y))

# Control
# -------
def keep.all(k: Nat, +m: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +a: Bool, +b: Bool, +c: Bool, +d: Bool) -> Sa.All(~Lw.Four, ~Lw.Keep, Lw.Four{m, v, m, w, a, b, c, d}, k):
  match k:
    case 0n:
      Unit{}
    case 1n++p:
      (Inr{Inr{{==}}}, keep.all(p, m, v, w, a, b, c, d))

def olds(k: Nat, +m: Mm.Buffers, +v: Mm.Buffers, +z: Mm.Buffers, +w: Mm.Buffers, +a: Bool, +b: Bool, +c: Bool, +d: Bool, h: Sa.All(~L.Pt, ~L.Wd, L.Pt{m, v, a, b}, k)) -> Sa.All(~Lw.Four, ~Lw.Old, Lw.Four{m, v, z, w, a, b, c, d}, k):
  match k:
    case 0n:
      Unit{}
    case 1n++p:
      (x, y) = h
      (x, olds(p, m, v, z, w, a, b, c, d, y))

def news(k: Nat, +m: Mm.Buffers, +v: Mm.Buffers, +z: Mm.Buffers, +w: Mm.Buffers, +a: Bool, +b: Bool, +c: Bool, +d: Bool, h: Sa.All(~Lw.Four, ~Lw.New, Lw.Four{m, v, z, w, a, b, c, d}, k)) -> Sa.All(~L.Pt, ~L.Wd, L.Pt{z, w, c, d}, k):
  match k:
    case 0n:
      Unit{}
    case 1n++p:
      (x, y) = h
      (x, news(p, m, v, z, w, a, b, c, d, y))

# the word i, of which the program reads the answer
def held(+f: Bool, +m: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +i: U32, e: {f == False{} : Bool}, h: Sa.Alt(Yes(f), Sa.Is(m, v, 0, i)), g: {Me.Read(v, 0, i) == Me.Read(w, 0, i) : Mu()}) -> Sa.Is(m, w, 0, i):
  Equal.trans(Mu(), Me.Read(m, 0, i), Me.Read(v, 0, i), Me.Read(w, 0, i), L.word.fixed(f, m, v, i, e, h), g)

def answer(waits: Bool, +m: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +o4: L.Wd(L.Pt{m, v, False{}, waits}, 4), +o5: L.Wd(L.Pt{m, v, False{}, waits}, 5), u: N.Unread(waits, v, w)) -> K.P2(L.Wd(L.Pt{m, w, False{}, waits}, 4), L.Wd(L.Pt{m, w, False{}, waits}, 5)):
  match waits o4 o5 u:
    case False{} _ _ _:
      (Inl{{==}}, Inl{{==}})
    case True{} x4 x5 Inl{e}:
      K.ft(K.P2(L.Wd(L.Pt{m, w, False{}, True{}}, 4), L.Wd(L.Pt{m, w, False{}, True{}}, 5)), e)
    case True{} x4 x5 Inr{Tuple{Tuple{a, Tuple{b, _}}, _}}:
      (Inr{held(False{}, m, v, w, 4, {==}, x4, b)}, Inr{held(False{}, m, v, w, 5, {==}, x5, a)})

def talks(+waits: Bool, +m: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +o0: L.Wd(L.Pt{m, v, False{}, waits}, 0), +z: S.Control.is(v, 0, 0), +y: S.Control.is(w, 0, 0), a: K.P2(L.Wd(L.Pt{m, w, False{}, waits}, 4), L.Wd(L.Pt{m, w, False{}, waits}, 5))) -> Lw.Talks(Lw.Four{m, v, m, w, False{}, waits, False{}, waits}):
  (Inr{held(False{}, m, v, w, 0, {==}, o0, Equal.trans(Mu(), Me.Read(v, 0, 0), Some{0}, Me.Read(w, 0, 0), z, Equal.sym(Mu(), Me.Read(w, 0, 0), Some{0}, y)))}, (Inl{{==}}, a))

def control(+two: Nat, +waits: Bool, +m: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +z: S.Control.is(v, 0, 0), +y: S.Control.is(w, 0, 0), +o: L.Words(two, False{}, waits, m, v), u: N.Unread(waits, v, w), a: S.Words.both(23n, v, 0, 11n, w, 0, 11n), b: S.Words.both(3n, v, 0, 35n, w, 0, 35n),
  c: S.Words.both(Nat.sub(Sl.Slice.size(two), 39n), v, 0, 39n, w, 0, 39n)) -> L.Words(two, False{}, waits, m, w):
  +p = {Lw.Four{m, v, m, w, False{}, waits, False{}, waits} : Lw.Four}
  +n = Sl.Slice.size(two)
  +q = {olds(n, m, v, m, w, False{}, waits, False{}, waits, o) : Sa.All(~Lw.Four, ~Lw.Old, p, n)}
  news(n, m, v, m, w, False{}, waits, False{}, waits, Lw.words(p, two, talks(waits, m, v, w, Lw.old.at(p, n, 0n, q, {==}), z, y, answer(waits, m, v, w, Lw.old.at(p, n, 4n, q, {==}), Lw.old.at(p, n, 5n, q, {==}), u)), keep.all(n, m, v, w, False{}, waits, False{}, waits), q, a, b, c))

# All of it
# ---------
def lesses(+two: Nat, +m: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +es: {W.Size(m, 0) == Some{Gr.U(Sl.Slice.size(two))} : Mu()}, bg: Lo.Big(m), h: Sa.Lesses(m, v), +r: S.Words.both(Nat.sub(Sl.Slice.size(two), 39n), v, 0, 39n, w, 0, 39n), +g1: N.Longer(v, w, 1), +g2: N.Longer(v, w, 2)) -> Sa.Lesses(m, w):
  (a, h1) = h
  (b, c) = h1
  (less.zero(two, m, v, w, es, bg, a, r), (Lh.less(m, v, w, 1, b, g1), Lh.less(m, v, w, 2, c, g2)))

def mats(+two: Nat, +n: Nat, +hs: L.Hs(), +m: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +es: {W.Size(m, 0) == Some{Gr.U(Sl.Slice.size(two))} : Mu()}, bg: Lo.Big(m), h: L.Mats(n, Con{w, hs}, m, v), +r: S.Words.both(Nat.sub(Sl.Slice.size(two), 39n), v, 0, 39n, w, 0, 39n), +g1: N.Longer(v, w, 1), +g2: N.Longer(v, w, 2),
  st: N.Arrays.stay(v, w)) -> L.Mats(n, hs, m, w):
  (a, h1) = h
  (b, c) = h1
  (later(n, m, v, w, hs, g1, a), (Equal.trans(Sa.Ws(), Sa.Words.of(Mm.Buffers.at(m, 2)), Sa.Words.of(Mm.Buffers.at(v, 2)), Sa.Words.of(Mm.Buffers.at(w, 2)), b, Equal.sym(Sa.Ws(), Sa.Words.of(Mm.Buffers.at(w, 2)), Sa.Words.of(Mm.Buffers.at(v, 2)), words.all(Mm.Buffers.at(w, 2), Mm.Buffers.at(v, 2), st))),
    lesses(two, m, v, w, es, bg, c, r, g1, g2)))

# what no step changes, for another lane with the same code
def fixed(+two: Nat, +n: Nat, +m: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, e: {Mm.Buffers.at(w, 3) == Mm.Buffers.at(v, 3) : Maybe<&2, Mm.Buffer>}, h: L.Fixed(two, n, m, v)) -> L.Fixed(two, n, m, w):
  (a, h1) = h
  (b, c) = h1
  (a, (Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m, 3), Mm.Buffers.at(v, 3), Mm.Buffers.at(w, 3), b, Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(w, 3), Mm.Buffers.at(v, 3), e)), c))

def fixed.size(+two: Nat, +n: Nat, +m: Mm.Buffers, +v: Mm.Buffers, h: L.Fixed(two, n, m, v)) -> {W.Size(m, 0) == Some{Gr.U(Sl.Slice.size(two))} : Mu()}:
  (a, _) = h
  a

def fixed.big(+two: Nat, +n: Nat, +m: Mm.Buffers, +v: Mm.Buffers, h: L.Fixed(two, n, m, v)) -> Lo.Big(m):
  (_, h1) = h
  (_, h2) = h1
  (_, h3) = h2
  (_, h4) = h3
  (a, _) = h4
  a

def even.no(host: Bool, +m: Mm.Buffers, +w: Mm.Buffers, e: {F.Asked(w) == False{} : Bool}) -> L.Even(host, m, w):
  match host:
    case True{}:
      Inr{(%Equal.sym(Bool, F.Asked(w), False{}, e) : {(_ && U32.is_eq(Sv.Spirv.control(w, 3), 1)) == False{} : Bool}; {==})}
    case False{}:
      Unit{}

# LEMMA. The model makes no step
def rest(+host: Bool, +most: U32, +two: Nat, +n: Nat, +waits: Bool, +hs: L.Hs(), +m: Mm.Buffers, +v: Mm.Buffers, +w: Mm.Buffers, +z: S.Control.is(v, 0, 0), u: N.Unread(waits, v, w), p: N.Break.puts(v, w, two), a: F.Answers(host, most, v, w), h: L.Sim(host, two, n, waits, Con{w, hs}, m, v)) ->
  L.Sim(host, two, n, waits, hs, m, w):
  (p0, sq) = p
  (+y, p1) = p0
  (w1, p2) = p1
  (_, p3) = p2
  (_, p4) = p3
  (w2, p5) = p4
  (+w3, p6) = p5
  (_, p7) = p6
  (_, p8) = p7
  (+g1, p9) = p8
  (+g2, b3) = p9
  (st, _) = sq
  (ws, h1) = h
  (pe, h2) = h1
  (pg, _) = pe
  (mt, +fx) = h2
  +ew = {asked.is(w, 0, y) : {F.Asked(w) == False{} : Bool}}
  ((%Equal.sym(Bool, F.Asked(w), False{}, ew) : L.Words(two, _, waits, m, w); control(two, waits, m, v, w, z, y, (%asked.is(v, 0, z) : L.Words(two, _, waits, m, v); ws), u, w1, w2, w3)),
    ((pages.like(host, most, m, v, w, z, pg, a), even.no(host, m, w, ew)), (mats(two, n, hs, m, v, w, fixed.size(two, n, m, v, fx), fixed.big(two, n, m, v, fx), mt, w3, g1, g2, st), fixed(two, n, m, v, w, b3, fx))))
