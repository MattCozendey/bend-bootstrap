import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/like_same.bend as Sa
import ../../Machine/proofs/host/low.bend as Lo
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_follow.bend as F
import ./lanes_like.bend as L
import ./lanes_like_free.bend as Lf
import ./lanes_like_words.bend as Lw
import ./lanes_like_rest.bend as Lr
import ./lanes_follow_same.bend as Fs
import ./lanes_follow_end.bend as Fe

# The buffers of the model behind an answer of the host
# =====================================================

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

def Mbu() -> Data:
  Maybe<&2, Mm.Buffer>

def Wrote(+m: Mm.Buffers, +i: U32, +x: U32, +z: Mm.Buffers) -> Data:
  {Me.Write(m, 0, i, x) == Some{z} : Maybe<&2, Mm.Buffers>}

# The words of control that stay
# ------------------------------
type Pr is Data:
  Pr{m: Mm.Buffers, z: Mm.Buffers}

def Ke(p: Pr, +i: U32) -> Data:
  match p:
    case Pr{+m, +z}:
      Gc.Alt(Yes(F.Free(i, False{}, False{})), Gc.Alt(Yes(U32.is_eq(i, 0)), {Me.Read(z, 0, i) == Me.Read(m, 0, i) : Mu()}))

def Keep(+n: Nat, +m: Mm.Buffers, +z: Mm.Buffers) -> Data:
  Sa.All(~Pr, ~Ke, Pr{m, z}, n)

def both.one(-i: U32, -m: Mm.Buffers, -d: Mm.Buffers, -z: Mm.Buffers, a: Ke(Pr{m, d}, i), b: Ke(Pr{d, z}, i)) -> Ke(Pr{m, z}, i):
  match a b:
    case Inl{f} _:
      Inl{f}
    case Inr{Inl{f}} _:
      Inr{Inl{f}}
    case Inr{Inr{_}} Inl{f}:
      Inl{f}
    case Inr{Inr{_}} Inr{Inl{f}}:
      Inr{Inl{f}}
    case Inr{Inr{x}} Inr{Inr{y}}:
      Inr{Inr{Equal.trans(Mu(), Me.Read(z, 0, i), Me.Read(d, 0, i), Me.Read(m, 0, i), y, x)}}

def both(n: Nat, +m: Mm.Buffers, +d: Mm.Buffers, +z: Mm.Buffers, a: Keep(n, m, d), b: Keep(n, d, z)) -> Keep(n, m, z):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      (a0, a1) = a
      (b0, b1) = b
      (both.one(Gr.U(p), m, d, z, a0, b0), both(p, m, d, z, a1, b1))

def lows.one(f: Bool, o: Bool, +ws: List<&2, Lo.Low>, +m: Mm.Buffers, +z: Mm.Buffers, +i: U32, h: Lo.Lows(ws, m, z), ok: Fs.Ok(ws, False{}, False{}), +ef: {F.Free(i, False{}, False{}) == f : Bool}, +eo: {U32.is_eq(i, 0) == o : Bool}) -> Ke(Pr{m, z}, i):
  match f o:
    case True{} _:
      Inl{ef}
    case False{} True{}:
      Inr{Inl{eo}}
    case False{} False{}:
      Inr{Inr{Fs.lows.keep(ws, m, z, i, False{}, False{}, h, ok, ef, eo)}}

def lows(n: Nat, +ws: List<&2, Lo.Low>, +m: Mm.Buffers, +z: Mm.Buffers, +h: Lo.Lows(ws, m, z), +ok: Fs.Ok(ws, False{}, False{})) -> Keep(n, m, z):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      (lows.one(F.Free(Gr.U(p), False{}, False{}), U32.is_eq(Gr.U(p), 0), ws, m, z, Gr.U(p), h, ok, {==}, {==}), lows(p, ws, m, z, h, ok))

def at.keep(n: Nat, +m: Mm.Buffers, +z: Mm.Buffers, +e: {Mm.Buffers.at(z, 0) == Mm.Buffers.at(m, 0) : Mbu()}) -> Keep(n, m, z):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      (Inr{Inr{Equal.cong(Mbu(), Mu(), a => W.Read.at(a, Gr.U(p)), Mm.Buffers.at(z, 0), Mm.Buffers.at(m, 0), e)}}, at.keep(p, m, z, e))

# The count of the pages that no turn may read, and the word behind it, written as it was
# ---------------------------------------------------------------------------------------
def Stale(+z: Mm.Buffers, +a: U32, +b: U32) -> Mm.Buffers:
  Sv.Spirv.with_control(Sv.Spirv.with_control(z, a, 65536), b, Sv.Spirv.control(z, b))

def first(+z: Mm.Buffers, +a: U32, +g: Lo.Big(z), +la: Yes(U32.is_lt(a, 127))) -> Wrote(z, a, 65536, Sv.Spirv.with_control(z, a, 65536)):
  Lo.wrote(z, a, 65536, g, la)

def second(+z: Mm.Buffers, +a: U32, +b: U32, +g: Lo.Big(z), +la: Yes(U32.is_lt(a, 127)), +lb: Yes(U32.is_lt(b, 127))) -> Wrote(Sv.Spirv.with_control(z, a, 65536), b, Sv.Spirv.control(z, b), Stale(z, a, b)):
  +z1 = Sv.Spirv.with_control(z, a, 65536)
  Lo.wrote(z1, b, Sv.Spirv.control(z, b), Lo.big.move(z, z1, g, W.size(z, 0, a, 65536, z1, 0, first(z, a, g, la))), lb)

def apart(+i: U32, +j: U32, e: {U32.is_eq(j, i) == False{} : Bool}) -> Yes(W.Apart(0, i, 0, j)):
  %Equal.sym(Bool, U32.is_eq(j, i), False{}, e) : Yes(Bool.not(_))
  {==}

def stale.there(+z: Mm.Buffers, +b: U32, x: Sigma<&2, &2, U32, x => S.Control.is(z, b, x)>) -> {Me.Read(z, 0, b) == Some{Sv.Spirv.control(z, b)} : Mu()}:
  (+x, +r) = x
  %Equal.sym(U32, Sv.Spirv.control(z, b), x, Lo.control(z, b, x, r)) : {Me.Read(z, 0, b) == Some{_} : Mu()}
  r

def stale.at(e: Bool, +z: Mm.Buffers, +a: U32, +b: U32, +g: Lo.Big(z), +la: Yes(U32.is_lt(a, 127)), +lb: Yes(U32.is_lt(b, 127)), +j: U32, +ja: {U32.is_eq(j, a) == False{} : Bool}, +he: {U32.is_eq(j, b) == e : Bool}) -> F.Word.same(z, Stale(z, a, b), j):
  match e:
    case True{}:
      +x = Sv.Spirv.control(z, b)
      %Equal.sym(U32, j, b, Q.eq.of(j, b, he)) : F.Word.same(z, Stale(z, a, b), _)
      Equal.trans(Mu(), Me.Read(Stale(z, a, b), 0, b), Some{x}, Me.Read(z, 0, b), W.there(Sv.Spirv.with_control(z, a, 65536), 0, b, x, Stale(z, a, b), second(z, a, b, g, la, lb)), Equal.sym(Mu(), Me.Read(z, 0, b), Some{x}, stale.there(z, b, Fe.has(z, b, g, lb))))
    case False{}:
      +z1 = Sv.Spirv.with_control(z, a, 65536)
      Equal.trans(Mu(), Me.Read(Stale(z, a, b), 0, j), Me.Read(z1, 0, j), Me.Read(z, 0, j), W.other(z1, 0, b, Sv.Spirv.control(z, b), Stale(z, a, b), 0, j, second(z, a, b, g, la, lb), apart(b, j, he)), W.other(z, 0, a, 65536, z1, 0, j, first(z, a, g, la), apart(a, j, ja)))

def stale.word(+z: Mm.Buffers, +a: U32, +b: U32, +g: Lo.Big(z), +la: Yes(U32.is_lt(a, 127)), +lb: Yes(U32.is_lt(b, 127)), +j: U32, +ja: {U32.is_eq(j, a) == False{} : Bool}) -> F.Word.same(z, Stale(z, a, b), j):
  stale.at(U32.is_eq(j, b), z, a, b, g, la, lb, j, ja, {==})

def stale.told(+z: Mm.Buffers, +a: U32, +b: U32, +g: Lo.Big(z), +la: Yes(U32.is_lt(a, 127)), +lb: Yes(U32.is_lt(b, 127)), +ab: {U32.is_eq(a, b) == False{} : Bool}) -> F.Untold(Stale(z, a, b), a):
  +z1 = Sv.Spirv.with_control(z, a, 65536)
  Equal.trans(Mu(), Me.Read(Stale(z, a, b), 0, a), Me.Read(z1, 0, a), Some{65536}, W.other(z1, 0, b, Sv.Spirv.control(z, b), Stale(z, a, b), 0, a, second(z, a, b, g, la, lb), apart(b, a, ab)), W.there(z, 0, a, 65536, z1, first(z, a, g, la)))

def stale.size(+z: Mm.Buffers, +a: U32, +b: U32, +g: Lo.Big(z), +la: Yes(U32.is_lt(a, 127)), +lb: Yes(U32.is_lt(b, 127)), +c: U32) -> F.Size.same(z, Stale(z, a, b), c):
  +z1 = Sv.Spirv.with_control(z, a, 65536)
  Equal.trans(Mu(), W.Size(Stale(z, a, b), c), W.Size(z1, c), W.Size(z, c), W.size(z1, 0, b, Sv.Spirv.control(z, b), Stale(z, a, b), c, second(z, a, b, g, la, lb)), W.size(z, 0, a, 65536, z1, c, first(z, a, g, la)))

def stale.buffer(+z: Mm.Buffers, +a: U32, +b: U32, +g: Lo.Big(z), +la: Yes(U32.is_lt(a, 127)), +lb: Yes(U32.is_lt(b, 127)), +c: U32, +h: {U32.is_eq(c, 0) == False{} : Bool}) -> {Mm.Buffers.at(Stale(z, a, b), c) == Mm.Buffers.at(z, c) : Mbu()}:
  +z1 = Sv.Spirv.with_control(z, a, 65536)
  Equal.trans(Mbu(), Mm.Buffers.at(Stale(z, a, b), c), Mm.Buffers.at(z1, c), Mm.Buffers.at(z, c), Sa.at.stays(z1, 0, b, Sv.Spirv.control(z, b), Stale(z, a, b), c, second(z, a, b, g, la, lb), h), Sa.at.stays(z, 0, a, 65536, z1, c, first(z, a, g, la), h))

def not.free(e: Bool, +i: U32, +a: U32, +he: {U32.is_eq(i, a) == e : Bool}, fa: Yes(F.Free(a, False{}, False{})), +f: {F.Free(i, False{}, False{}) == False{} : Bool}) -> {e == False{} : Bool}:
  match e:
    case False{}:
      {==}
    case True{}:
      K.ft({True{} == False{} : Bool}, Equal.trans(Bool, True{}, F.Free(i, False{}, False{}), False{}, (%Equal.sym(U32, i, a, Q.eq.of(i, a, he)) : {True{} == F.Free(_, False{}, False{}) : Bool}; Equal.sym(Bool, F.Free(a, False{}, False{}), True{}, fa)), f))

def stale.one(f: Bool, +z: Mm.Buffers, +a: U32, +b: U32, +g: Lo.Big(z), +la: Yes(U32.is_lt(a, 127)), +lb: Yes(U32.is_lt(b, 127)), +fa: Yes(F.Free(a, False{}, False{})), +i: U32, +ef: {F.Free(i, False{}, False{}) == f : Bool}) -> Ke(Pr{z, Stale(z, a, b)}, i):
  match f:
    case True{}:
      Inl{ef}
    case False{}:
      Inr{Inr{stale.word(z, a, b, g, la, lb, i, not.free(U32.is_eq(i, a), i, a, {==}, fa, ef))}}

def stale.keep(n: Nat, +z: Mm.Buffers, +a: U32, +b: U32, +g: Lo.Big(z), +la: Yes(U32.is_lt(a, 127)), +lb: Yes(U32.is_lt(b, 127)), +fa: Yes(F.Free(a, False{}, False{}))) -> Keep(n, z, Stale(z, a, b)):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      (stale.one(F.Free(Gr.U(p), False{}, False{}), z, a, b, g, la, lb, fa, Gr.U(p), {==}), stale.keep(p, z, a, b, g, la, lb, fa))

# The two sides behind the answer
# -------------------------------
def talk.zero(+i: U32, e: Yes(U32.is_eq(i, 0))) -> Yes(Lf.Talk(i)):
  %Equal.sym(Bool, U32.is_eq(i, 0), True{}, e) : Yes(_ || (U32.is_eq(i, 3) || (U32.is_eq(i, 4) || U32.is_eq(i, 5))))
  {==}

def keep.to.one(+i: U32, -m: Mm.Buffers, -z: Mm.Buffers, a: Ke(Pr{m, z}, i)) -> Gc.Alt(Yes(Lf.Talk(i)), Gc.Alt(Yes(F.Free(i, False{}, False{})), Lw.Is(z, m, i))):
  match a:
    case Inl{f}:
      Inr{Inl{f}}
    case Inr{Inl{e}}:
      Inl{talk.zero(i, e)}
    case Inr{Inr{x}}:
      Inr{Inr{x}}

def keep.to(n: Nat, +m: Mm.Buffers, +v: Mm.Buffers, +z: Mm.Buffers, +w: Mm.Buffers, +a: Bool, +b: Bool, +c: Bool, +d: Bool, k: Keep(n, m, z)) -> Sa.All(~Lw.Four, ~Lw.Keep, Lw.Four{m, v, z, w, a, b, c, d}, n):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      (x, y) = k
      (keep.to.one(Gr.U(p), m, z, x), keep.to(p, m, v, z, w, a, b, c, d, y))

def eq.of(+z: Mm.Buffers, +w: Mm.Buffers, +i: U32, +x: U32, a: S.Control.is(z, i, x), b: S.Control.is(w, i, x)) -> Lw.Is(z, w, i):
  Equal.trans(Mu(), Me.Read(z, 0, i), Some{x}, Me.Read(w, 0, i), a, Equal.sym(Mu(), Me.Read(w, 0, i), Some{x}, b))

def control(+two: Nat, +x: U32, +m: Mm.Buffers, +v: Mm.Buffers, +z: Mm.Buffers, +w: Mm.Buffers, k: Keep(Sl.Slice.size(two), m, z), z0: S.Control.is(z, 0, 0), z4: S.Control.is(z, 4, x), z5: S.Control.is(z, 5, 0), w0: S.Control.is(w, 0, 0), w4: S.Control.is(w, 4, x), w5: S.Control.is(w, 5, 0),
  +o: L.Words(two, True{}, False{}, m, v), a: S.Words.both(23n, v, 0, 11n, w, 0, 11n), b: S.Words.both(3n, v, 0, 35n, w, 0, 35n), c: S.Words.both(Nat.sub(Sl.Slice.size(two), 39n), v, 0, 39n, w, 0, 39n)) -> L.Words(two, False{}, True{}, z, w):
  +p = {Lw.Four{m, v, z, w, True{}, False{}, False{}, True{}} : Lw.Four}
  +n = Sl.Slice.size(two)
  Lr.news(n, m, v, z, w, True{}, False{}, False{}, True{}, Lw.words(p, two, (Inr{eq.of(z, w, 0, 0, z0, w0)}, (Inl{{==}}, (Inr{eq.of(z, w, 4, x, z4, w4)}, Inr{eq.of(z, w, 5, 0, z5, w5)}))), keep.to(n, m, v, z, w, True{}, False{}, False{}, True{}, k), Lr.olds(n, m, v, z, w, True{}, False{}, False{}, True{}, o), a, b, c))

def mems(n: Nat, +hs: L.Hs(), +m: Mm.Buffers, +z: Mm.Buffers, +v: Mm.Buffers, +e: {Sa.Words.of(Mm.Buffers.at(z, 1)) == Sa.Words.of(Mm.Buffers.at(m, 1)) : Sa.Ws()}, h: L.Mems(n, hs, m, v)) -> L.Mems(n, hs, z, v):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      (x, y) = h
      ((%Equal.sym(Mu(), Sa.Raw(z, 1, Gr.U(p)), Sa.Raw(m, 1, Gr.U(p)), Sa.words.raw(z, m, 1, Gr.U(p), e)) : Sa.Opt(Sa.Else(Me.Read(v, 1, Gr.U(p)), Sa.Fst(hs, Gr.U(p))), _); x), mems(p, hs, m, z, v, e, y))

def mats(+two: Nat, +n: Nat, +hs: L.Hs(), +m: Mm.Buffers, +z: Mm.Buffers, +w: Mm.Buffers, +s0: F.Size.same(m, z, 0), +t1: {Sa.Words.of(Mm.Buffers.at(z, 1)) == Sa.Words.of(Mm.Buffers.at(m, 1)) : Sa.Ws()},
  t2: {Sa.Words.of(Mm.Buffers.at(z, 2)) == Sa.Words.of(Mm.Buffers.at(m, 2)) : Sa.Ws()}, l1: Sa.Less(z, w, 1), l2: Sa.Less(z, w, 2), h: L.Mats(n, hs, m, w)) -> L.Mats(n, hs, z, w):
  (ms, mt1) = h
  (wd, ls) = mt1
  (l0, _) = ls
  (mems(n, hs, m, z, w, t1, ms), (Equal.trans(Sa.Ws(), Sa.Words.of(Mm.Buffers.at(z, 2)), Sa.Words.of(Mm.Buffers.at(m, 2)), Sa.Words.of(Mm.Buffers.at(w, 2)), t2, wd), (Fs.less(m, z, w, 0, s0, l0), (l1, l2))))

# LEMMA
def sim(+host: Bool, +two: Nat, +n: Nat, +hs: L.Hs(), +x: U32, +m: Mm.Buffers, +v: Mm.Buffers, +z: Mm.Buffers, +w: Mm.Buffers, +as: {F.Asked(v) == True{} : Bool}, k: Keep(Sl.Slice.size(two), m, z), z0: S.Control.is(z, 0, 0), z4: S.Control.is(z, 4, x), z5: S.Control.is(z, 5, 0),
  w4: S.Control.is(w, 4, x), w5: S.Control.is(w, 5, 0), e1: F.Word.same(m, z, 1), +s0: F.Size.same(m, z, 0), a3: {Mm.Buffers.at(z, 3) == Mm.Buffers.at(m, 3) : Mbu()}, t1: {Sa.Words.of(Mm.Buffers.at(z, 1)) == Sa.Words.of(Mm.Buffers.at(m, 1)) : Sa.Ws()},
  t2: {Sa.Words.of(Mm.Buffers.at(z, 2)) == Sa.Words.of(Mm.Buffers.at(m, 2)) : Sa.Ws()}, pg: F.Pages.like(host, z, w), l1: Sa.Less(z, w, 1), l2: Sa.Less(z, w, 2), p: N.Break.puts(v, w, two), h: L.Sim(host, two, n, False{}, Con{w, hs}, m, v)) -> L.Sim(host, two, n, True{}, hs, z, w):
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
  (_, h2) = h1
  (mt, +fx) = h2
  +ew = {Lr.asked.is(w, 0, y) : {F.Asked(w) == False{} : Bool}}
  ((%Equal.sym(Bool, F.Asked(w), False{}, ew) : L.Words(two, _, True{}, z, w); control(two, x, m, v, z, w, k, z0, z4, z5, y, w4, w5, (%as : L.Words(two, _, False{}, m, v); ws), w1, w2, w3)),
    ((pg, Lr.even.no(host, z, w, ew)), (mats(two, n, hs, m, z, w, s0, t1, t2, l1, l2, Lr.mats(two, n, hs, m, v, w, Lr.fixed.size(two, n, m, v, fx), Lr.fixed.big(two, n, m, v, fx), mt, w3, g1, g2, st)), Fs.fixed(two, n, m, z, w, a3, s0, e1, Lr.fixed(two, n, m, v, w, b3, fx)))))
