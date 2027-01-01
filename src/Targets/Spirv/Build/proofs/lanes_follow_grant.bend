import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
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
import ../../Machine/proofs/host/model.bend as Md
import ../../Machine/proofs/host/over.bend as Ov
import ../../Machine/proofs/host/sure.bend as Su
import ../../Link/proofs/boot_line.bend as Bt
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_follow.bend as F
import ./lanes_like.bend as L
import ./lanes_like_host.bend as Lh
import ./lanes_like_rest.bend as Lr
import ./lanes_follow_same.bend as Fs
import ./lanes_follow_end.bend as Fe
import ./lanes_follow_gift.bend as Fg
import ./lanes_follow_gave.bend as Fv

# What the host of the model makes of a question for pages, and the lane with it
# ==============================================================================

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

def Mbu() -> Data:
  Maybe<&2, Mm.Buffer>

def Mbs() -> Data:
  Maybe<&2, Mm.Buffers>

def N(+two: Nat) -> Nat:
  Sl.Slice.size(two)

# The buffer with more pages
# --------------------------
def Given(+m: Mm.Buffers, +b: U32, +q: U32, d: Mm.Buffer) -> Mm.Buffers:
  match d:
    case Mm.Buffer{_, +ws, +cs}:
      Mm.Buffers.with(m, b, Mm.Buffer{U32.mul(q, 16384), ws, cs})

def given.other(d: Mm.Buffer, +m: Mm.Buffers, +b: U32, +q: U32, +c: U32, +h: {U32.is_eq(c, b) == False{} : Bool}) -> {Mm.Buffers.at(Given(m, b, q, d), c) == Mm.Buffers.at(m, c) : Mbu()}:
  match d:
    case Mm.Buffer{_, +ws, +cs}:
      W.with.other(m, b, Mm.Buffer{U32.mul(q, 16384), ws, cs}, c, h)

def given.size(d: Mm.Buffer, +m: Mm.Buffers, +b: U32, +q: U32) -> {W.Size(Given(m, b, q, d), b) == Some{U32.mul(q, 16384)} : Mu()}:
  match d:
    case Mm.Buffer{_, +ws, +cs}:
      Equal.cong(Mbu(), Mu(), a => W.Size.of(a), Mm.Buffers.at(Mm.Buffers.with(m, b, Mm.Buffer{U32.mul(q, 16384), ws, cs}), b), Some{Mm.Buffer{U32.mul(q, 16384), ws, cs}}, W.with.same(m, b, Mm.Buffer{U32.mul(q, 16384), ws, cs}))

def given.words(d: Mm.Buffer, +m: Mm.Buffers, +b: U32, +q: U32, +e: {Mm.Buffers.at(m, b) == Some{d} : Mbu()}) -> {Sa.Words.of(Mm.Buffers.at(Given(m, b, q, d), b)) == Sa.Words.of(Mm.Buffers.at(m, b)) : Sa.Ws()}:
  match d:
    case Mm.Buffer{+s, +ws, +cs}:
      %Equal.sym(Mbu(), Mm.Buffers.at(m, b), Some{Mm.Buffer{s, ws, cs}}, e) : {Sa.Words.of(Mm.Buffers.at(Mm.Buffers.with(m, b, Mm.Buffer{U32.mul(q, 16384), ws, cs}), b)) == Sa.Words.of(_) : Sa.Ws()}
      Equal.cong(Mbu(), Sa.Ws(), a => Sa.Words.of(a), Mm.Buffers.at(Mm.Buffers.with(m, b, Mm.Buffer{U32.mul(q, 16384), ws, cs}), b), Some{Mm.Buffer{U32.mul(q, 16384), ws, cs}}, W.with.same(m, b, Mm.Buffer{U32.mul(q, 16384), ws, cs}))

def grow.made(d: Mm.Buffer, +m: Mm.Buffers, +b: U32, +q: U32) -> {Sv.Spirv.with_pages(m, b, d, q) == Sv.Spirv.with_control(Given(m, b, q, d), 4, q) : Mm.Buffers}:
  match d:
    case Mm.Buffer{_, _, _}:
      {==}

def grow(+d: Mm.Buffer, +m: Mm.Buffers, +b: U32, +p: U32, +y: U32, +q: U32, +x: Maybe<&2, Nat>, +cap: U32, +lb: Yes(U32.is_lt(b, 3)), +e: {Mm.Buffers.at(m, b) == Some{d} : Mbu()}, +ep: {Sv.Spirv.pages(d) == p : U32}, +eq: {Sv.Spirv.grown(x, p, y, cap) == q : U32}) -> {Sv.Spirv.grow(m, b, y, x, cap) == Some{Sv.Spirv.with_control(Given(m, b, q, d), 4, q)} : Mbs()}:
  %Equal.sym(Bool, U32.is_lt(b, 3), True{}, lb) : {Bool.pick(Mbs(), _, Maybe.map(&2, Mm.Buffer, Mm.Buffers, +c => Sv.Spirv.with_pages(m, b, c, Sv.Spirv.grown(x, Sv.Spirv.pages(c), y, cap)), Mm.Buffers.at(m, b)), None{}) == Some{Sv.Spirv.with_control(Given(m, b, q, d), 4, q)} : Mbs()}
  %Equal.sym(Mbu(), Mm.Buffers.at(m, b), Some{d}, e) : {Maybe.map(&2, Mm.Buffer, Mm.Buffers, +c => Sv.Spirv.with_pages(m, b, c, Sv.Spirv.grown(x, Sv.Spirv.pages(c), y, cap)), _) == Some{Sv.Spirv.with_control(Given(m, b, q, d), 4, q)} : Mbs()}
  %Equal.sym(U32, Sv.Spirv.pages(d), p, ep) : {Some{Sv.Spirv.with_pages(m, b, d, Sv.Spirv.grown(x, _, y, cap))} == Some{Sv.Spirv.with_control(Given(m, b, q, d), 4, q)} : Mbs()}
  %Equal.sym(U32, Sv.Spirv.grown(x, p, y, cap), q, eq) : {Some{Sv.Spirv.with_pages(m, b, d, _)} == Some{Sv.Spirv.with_control(Given(m, b, q, d), 4, q)} : Mbs()}
  Equal.cong(Mm.Buffers, Mbs(), z => Some{z}, Sv.Spirv.with_pages(m, b, d, q), Sv.Spirv.with_control(Given(m, b, q, d), 4, q), grow.made(d, m, b, q))

def There(+m: Mm.Buffers, +b: U32, +p: U32) -> Data:
  Sigma<&2, &2, Mm.Buffer, d => K.P2({Mm.Buffers.at(m, b) == Some{d} : Mbu()}, {Sv.Spirv.pages(d) == p : U32})>

def there.of(a: Mbu(), +m: Mm.Buffers, +b: U32, +p: U32, +l: Yes(U32.is_lt(p, 65536)), +e: {Mm.Buffers.at(m, b) == a : Mbu()}, h: {W.Size.of(a) == Some{U32.mul(p, 16384)} : Mu()}) -> There(m, b, p):
  match a:
    case None{}:
      K.none.some(U32, There(m, b, p), U32.mul(p, 16384), h)
    case Some{+d}:
      (d, (e, (%Equal.sym(U32, Mm.Buffer.size(d), U32.mul(p, 16384), K.some.inj(U32, Mm.Buffer.size(d), U32.mul(p, 16384), h)) : {U32.div(_, 16384) == p : U32}; Bt.pages.back(p, l))))

def there(+m: Mm.Buffers, +b: U32, +p: U32, h: F.Pages(m, b, p)) -> There(m, b, p):
  (l, e) = h
  there.of(Mm.Buffers.at(m, b), m, b, p, l, {==}, e)

# The buffers of the next dispatch
# --------------------------------
def Ready(+b: Mm.Buffers, +x: U32) -> Mm.Buffers:
  Md.Ready(Sv.Spirv.with_control(b, 4, x), 0n)

def Puts(+x: U32) -> List<&2, Lo.Low>:
  Con{Lo.Low{4, x}, Ov.Given(0n)}

def put.big(+b: Mm.Buffers, +x: U32, +g: Lo.Big(b)) -> Lo.Big(Sv.Spirv.with_control(b, 4, x)):
  Lo.big.move(b, Sv.Spirv.with_control(b, 4, x), g, W.size(b, 0, 4, x, Sv.Spirv.with_control(b, 4, x), 0, Lo.wrote(b, 4, x, g, {==})))

def puts(+b: Mm.Buffers, +x: U32, +g: Lo.Big(b)) -> Lo.Lows(Puts(x), b, Ready(b, x)):
  (Sv.Spirv.with_control(b, 4, x), ({==}, (Lo.wrote(b, 4, x, g, {==}), Ov.ready(Sv.Spirv.with_control(b, 4, x), 0n, put.big(b, x, g)))))

# control and the code of the buffers g are those of m, and the other two have the same words
def Like(+m: Mm.Buffers, +g: Mm.Buffers) -> Data:
  K.P2({Mm.Buffers.at(g, 0) == Mm.Buffers.at(m, 0) : Mbu()}, K.P2({Mm.Buffers.at(g, 3) == Mm.Buffers.at(m, 3) : Mbu()},
    K.P2({Sa.Words.of(Mm.Buffers.at(g, 1)) == Sa.Words.of(Mm.Buffers.at(m, 1)) : Sa.Ws()}, {Sa.Words.of(Mm.Buffers.at(g, 2)) == Sa.Words.of(Mm.Buffers.at(m, 2)) : Sa.Ws()})))

def like.big(+m: Mm.Buffers, +g: Mm.Buffers, +b: Lo.Big(m), h: Like(m, g)) -> Lo.Big(g):
  (a, _) = h
  Lo.big.move(m, g, b, Equal.cong(Mbu(), Mu(), x => W.Size.of(x), Mm.Buffers.at(g, 0), Mm.Buffers.at(m, 0), a))

def like.zero(+m: Mm.Buffers, +g: Mm.Buffers, h: Like(m, g)) -> {Mm.Buffers.at(g, 0) == Mm.Buffers.at(m, 0) : Mbu()}:
  (a, _) = h
  a

def like.three(+m: Mm.Buffers, +g: Mm.Buffers, h: Like(m, g)) -> {Mm.Buffers.at(g, 3) == Mm.Buffers.at(m, 3) : Mbu()}:
  (_, h1) = h
  (a, _) = h1
  a

# what the two sides need to know of z, the buffers of the model: m behind the answer x
def Now(+n: Nat, +x: U32, +m: Mm.Buffers, +z: Mm.Buffers) -> Data:
  K.P2(K.P2(Fv.Keep(n, m, z), K.P2(S.Control.is(z, 0, 0), K.P2(S.Control.is(z, 4, x), S.Control.is(z, 5, 0)))), K.P2(K.P2(F.Word.same(m, z, 1), F.Size.same(m, z, 0)), K.P2({Mm.Buffers.at(z, 3) == Mm.Buffers.at(m, 3) : Mbu()},
    K.P2({Sa.Words.of(Mm.Buffers.at(z, 1)) == Sa.Words.of(Mm.Buffers.at(m, 1)) : Sa.Ws()}, {Sa.Words.of(Mm.Buffers.at(z, 2)) == Sa.Words.of(Mm.Buffers.at(m, 2)) : Sa.Ws()}))))

def Keeps(+pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32) -> List<&2, Lo.Low>:
  Ov.Keeps(pc, fp, alt, sp, acc)

def word(+m: Mm.Buffers, +g: Mm.Buffers, +j: U32, e: {Mm.Buffers.at(g, 0) == Mm.Buffers.at(m, 0) : Mbu()}) -> F.Word.same(m, g, j):
  Equal.cong(Mbu(), Mu(), a => W.Read.at(a, j), Mm.Buffers.at(g, 0), Mm.Buffers.at(m, 0), e)

# a word that nobody writes
def way(+ws: List<&2, Lo.Low>, +m: Mm.Buffers, +m5: Mm.Buffers, +g: Mm.Buffers, +x: U32, +l: Lo.Lows(ws, m, m5), +bg: Lo.Big(g), +e: {Mm.Buffers.at(g, 0) == Mm.Buffers.at(m5, 0) : Mbu()}, +j: U32, o: Fs.Off(ws, j), q: Fs.Off(Puts(x), j)) -> F.Word.same(m, Ready(g, x), j):
  K.trans3(Mu(), Me.Read(Ready(g, x), 0, j), Me.Read(g, 0, j), Me.Read(m5, 0, j), Me.Read(m, 0, j), Fs.lows.off(Puts(x), g, Ready(g, x), j, puts(g, x, bg), q), word(m5, g, j, e), Fs.lows.off(ws, m, m5, j, l, o))

def buffer(+ws: List<&2, Lo.Low>, +m: Mm.Buffers, +m5: Mm.Buffers, +g: Mm.Buffers, +x: U32, +l: Lo.Lows(ws, m, m5), +bg: Lo.Big(g), +c: U32, +h: {U32.is_eq(c, 0) == False{} : Bool}, e: {Mm.Buffers.at(g, c) == Mm.Buffers.at(m5, c) : Mbu()}) -> {Mm.Buffers.at(Ready(g, x), c) == Mm.Buffers.at(m, c) : Mbu()}:
  K.trans3(Mbu(), Mm.Buffers.at(Ready(g, x), c), Mm.Buffers.at(g, c), Mm.Buffers.at(m5, c), Mm.Buffers.at(m, c), Fs.lows.at(Puts(x), g, Ready(g, x), c, puts(g, x, bg), h), e, Fs.lows.at(ws, m, m5, c, l, h))

def words.of(+ws: List<&2, Lo.Low>, +m: Mm.Buffers, +m5: Mm.Buffers, +g: Mm.Buffers, +x: U32, +l: Lo.Lows(ws, m, m5), +bg: Lo.Big(g), +c: U32, +h: {U32.is_eq(c, 0) == False{} : Bool}, e: {Sa.Words.of(Mm.Buffers.at(g, c)) == Sa.Words.of(Mm.Buffers.at(m5, c)) : Sa.Ws()}) -> {Sa.Words.of(Mm.Buffers.at(Ready(g, x), c)) == Sa.Words.of(Mm.Buffers.at(m, c)) : Sa.Ws()}:
  K.trans3(Sa.Ws(), Sa.Words.of(Mm.Buffers.at(Ready(g, x), c)), Sa.Words.of(Mm.Buffers.at(g, c)), Sa.Words.of(Mm.Buffers.at(m5, c)), Sa.Words.of(Mm.Buffers.at(m, c)), Equal.cong(Mbu(), Sa.Ws(), a => Sa.Words.of(a), Mm.Buffers.at(Ready(g, x), c), Mm.Buffers.at(g, c), Fs.lows.at(Puts(x), g, Ready(g, x), c, puts(g, x, bg), h)), e,
    Equal.cong(Mbu(), Sa.Ws(), a => Sa.Words.of(a), Mm.Buffers.at(m5, c), Mm.Buffers.at(m, c), Fs.lows.at(ws, m, m5, c, l, h)))

def four(+g: Mm.Buffers, +x: U32, +bg: Lo.Big(g)) -> S.Control.is(Ready(g, x), 4, x):
  +g4 = Sv.Spirv.with_control(g, 4, x)
  Equal.trans(Mu(), Me.Read(Ready(g, x), 0, 4), Me.Read(g4, 0, 4), Some{x}, Fs.lows.off(Ov.Given(0n), g4, Ready(g, x), 4, Ov.ready(g4, 0n, put.big(g, x, bg)), ({==}, ({==}, Unit{}))), W.there(g, 0, 4, x, g4, Lo.wrote(g, 4, x, bg, {==})))

def now(+n: Nat, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +m5: Mm.Buffers, +g: Mm.Buffers, +x: U32, +l: Lo.Lows(Ov.Keeps(pc, fp, alt, sp, acc), m, m5), +bg: Lo.Big(g), h: Like(m5, g), +f5: S.Control.is(m, 5, 0)) -> Now(n, x, m, Ready(g, x)):
  (+e0, h1) = h
  (e3, h2) = h1
  (t1, t2) = h2
  +ws = {Ov.Keeps(pc, fp, alt, sp, acc) : List<&2, Lo.Low>}
  +z = Ready(g, x)
  ((Fv.both(n, m, m5, z, Fv.lows(n, ws, m, m5, l, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, Unit{})))))), Fv.both(n, m5, g, z, Fv.at.keep(n, m5, g, e0), Fv.lows(n, Puts(x), g, z, puts(g, x, bg), (Inl{{==}}, (Inr{{==}}, (Inl{{==}}, Unit{})))))),
      (Fe.zero.after(Sv.Spirv.with_control(g, 4, x), put.big(g, x, bg)), (four(g, x, bg), Equal.trans(Mu(), Me.Read(z, 0, 5), Me.Read(m, 0, 5), Some{0}, way(ws, m, m5, g, x, l, bg, e0, 5, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))), ({==}, ({==}, ({==}, Unit{})))), f5)))),
    ((way(ws, m, m5, g, x, l, bg, e0, 1, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))), ({==}, ({==}, ({==}, Unit{})))),
      K.trans3(Mu(), W.Size(z, 0), W.Size(g, 0), W.Size(m5, 0), W.Size(m, 0), Lo.size(Puts(x), g, z, 0, puts(g, x, bg)), Equal.cong(Mbu(), Mu(), a => W.Size.of(a), Mm.Buffers.at(g, 0), Mm.Buffers.at(m5, 0), e0), Lo.size(ws, m, m5, 0, l))),
     (buffer(ws, m, m5, g, x, l, bg, 3, {==}, e3), (words.of(ws, m, m5, g, x, l, bg, 1, {==}, t1), words.of(ws, m, m5, g, x, l, bg, 2, {==}, t2)))))

def Apart5(+a: U32) -> Data:
  K.P2({U32.is_eq(0, a) == False{} : Bool}, K.P2({U32.is_eq(4, a) == False{} : Bool}, K.P2({U32.is_eq(5, a) == False{} : Bool}, {U32.is_eq(1, a) == False{} : Bool})))

def now.stale(+n: Nat, +x: U32, +m: Mm.Buffers, +z: Mm.Buffers, +a: U32, +b: U32, +g: Lo.Big(z), +la: Yes(U32.is_lt(a, 127)), +lb: Yes(U32.is_lt(b, 127)), +fa: Yes(F.Free(a, False{}, False{})), ap: Apart5(a), h: Now(n, x, m, z)) -> Now(n, x, m, Fv.Stale(z, a, b)):
  (n0, ap1) = ap
  (n4, ap2) = ap1
  (n5, n1) = ap2
  (p, q) = h
  (k, p1) = p
  (z0, p2) = p1
  (z4, z5) = p2
  (q0, q1) = q
  (e1, s0) = q0
  (a3, q2) = q1
  (t1, t2) = q2
  +y = Fv.Stale(z, a, b)
  ((Fv.both(n, m, z, y, k, Fv.stale.keep(n, z, a, b, g, la, lb, fa)), (Equal.trans(Mu(), Me.Read(y, 0, 0), Me.Read(z, 0, 0), Some{0}, Fv.stale.word(z, a, b, g, la, lb, 0, n0), z0), (Equal.trans(Mu(), Me.Read(y, 0, 4), Me.Read(z, 0, 4), Some{x}, Fv.stale.word(z, a, b, g, la, lb, 4, n4), z4), Equal.trans(Mu(), Me.Read(y, 0, 5), Me.Read(z, 0, 5), Some{0}, Fv.stale.word(z, a, b, g, la, lb, 5, n5), z5)))),
    ((Equal.trans(Mu(), Me.Read(y, 0, 1), Me.Read(z, 0, 1), Me.Read(m, 0, 1), Fv.stale.word(z, a, b, g, la, lb, 1, n1), e1), Equal.trans(Mu(), W.Size(y, 0), W.Size(z, 0), W.Size(m, 0), Fv.stale.size(z, a, b, g, la, lb, 0), s0)),
      (Equal.trans(Mbu(), Mm.Buffers.at(y, 3), Mm.Buffers.at(z, 3), Mm.Buffers.at(m, 3), Fv.stale.buffer(z, a, b, g, la, lb, 3, {==}), a3),
        (Equal.trans(Sa.Ws(), Sa.Words.of(Mm.Buffers.at(y, 1)), Sa.Words.of(Mm.Buffers.at(z, 1)), Sa.Words.of(Mm.Buffers.at(m, 1)), Equal.cong(Mbu(), Sa.Ws(), c => Sa.Words.of(c), Mm.Buffers.at(y, 1), Mm.Buffers.at(z, 1), Fv.stale.buffer(z, a, b, g, la, lb, 1, {==})), t1),
          Equal.trans(Sa.Ws(), Sa.Words.of(Mm.Buffers.at(y, 2)), Sa.Words.of(Mm.Buffers.at(z, 2)), Sa.Words.of(Mm.Buffers.at(m, 2)), Equal.cong(Mbu(), Sa.Ws(), c => Sa.Words.of(c), Mm.Buffers.at(y, 2), Mm.Buffers.at(z, 2), Fv.stale.buffer(z, a, b, g, la, lb, 2, {==})), t2)))))

def sim.now(+host: Bool, +two: Nat, +n: Nat, +hs: L.Hs(), +x: U32, +m: Mm.Buffers, +v: Mm.Buffers, +z: Mm.Buffers, +w: Mm.Buffers, +as: {F.Asked(v) == True{} : Bool}, h: Now(N(two), x, m, z), w4: S.Control.is(w, 4, x), w5: S.Control.is(w, 5, 0), pg: F.Pages.like(host, z, w), l1: Sa.Less(z, w, 1), l2: Sa.Less(z, w, 2),
  p: N.Break.puts(v, w, two), s: L.Sim(host, two, n, False{}, Con{w, hs}, m, v)) -> L.Sim(host, two, n, True{}, hs, z, w):
  (p0, q) = h
  (k, p1) = p0
  (z0, p2) = p1
  (z4, z5) = p2
  (q0, q1) = q
  (e1, s0) = q0
  (a3, q2) = q1
  (t1, t2) = q2
  Fv.sim(host, two, n, hs, x, m, v, z, w, as, k, z0, z4, z5, w4, w5, e1, s0, a3, t1, t2, pg, l1, l2, p, s)
