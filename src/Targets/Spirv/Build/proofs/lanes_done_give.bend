import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/host/low.bend as Lo
import ../../Machine/proofs/host/model.bend as Md
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_host.bend as H
import ./lanes_boots.bend as B
import ./lanes_boots_host.bend as Bh
import ./lanes_solo_answer.bend as Sa
import ./lanes_solo_grown.bend as Gw
import ./lanes_follow.bend as F
import ./lanes_follow_answer.bend as An
import ./lanes_follow_grant.bend as Fr
import ./lanes_like_host.bend as Lh
import ../../../../Shared/proofs/nat.bend as Nt
import ../../../shared/proofs/word.bend as Wp
import ./lanes_ways.bend as Wy
import ./lanes_done_like.bend as Dl
import ./lanes_done_near.bend as Ne
import ./lanes_done_put.bend as Pt
import ./lanes_done_told.bend as Td

# The answer of the host to a question for pages
# ==============================================
#
# The real host answers u, with q pages for the buffer c. On the way the host then gives m the same pages, with the words of the real buffer, and Bond holds again

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

def MB() -> Data:
  Maybe<&2, Mm.Buffer>

# what the way puts, and what the real host puts
def Ps(+q: U32) -> Pt.Puts():
  [Pt.Put{2, U32.from_nat(0n)}, Pt.Put{0, 0}, Pt.Put{4, q}, Pt.Put{5, 0}]

def Qs(+q: U32) -> Pt.Puts():
  [Pt.Put{0, 0}, Pt.Put{4, q}]

def Way(+m: Mm.Buffers, +c: U32, +q: U32, +d: Mm.Buffer) -> Mm.Buffers:
  Pt.Do(Ps(q), Fr.Given(m, c, q, d))

def Real(+u: Mm.Buffers, +c: U32, +q: U32, +d: Mm.Buffer) -> Mm.Buffers:
  Pt.Do(Qs(q), Fr.Given(u, c, q, d))

def has.at(+m: Mm.Buffers, +i: U32, h: Sigma<&2, &2, Mm.Buffer, d => K.P2({Mm.Buffers.at(m, 0) == Some{d} : MB()}, {Me.Has(d, i) == True{} : Bool})>) -> H.Has(m, i):
  (d, (e, y)) = h
  (d, (e, y))

def has.in(+m: Mm.Buffers, +i: U32, h: W.In(m, 0, i)) -> H.Has(m, i):
  (+n, (a, g)) = h
  has.at(m, i, W.in.of(Mm.Buffers.at(m, 0), i, n, a, g))

def has(+m: Mm.Buffers, +i: U32, h: Lo.Big(m), +l: Yes(U32.is_lt(i, 127))) -> H.Has(m, i):
  has.in(m, i, Lo.big.in(m, i, h, l))

def size.cong(+a: Mm.Buffers, +b: Mm.Buffers, +c: U32, +e: {Mm.Buffers.at(a, c) == Mm.Buffers.at(b, c) : MB()}) -> {W.Size(a, c) == W.Size(b, c) : Mu()}:
  Equal.cong(MB(), Mu(), x => W.Size.of(x), Mm.Buffers.at(a, c), Mm.Buffers.at(b, c), e)

# the memories of both are others with the same words
def longer.same(+m: Mm.Buffers, +u: Mm.Buffers, +m2: Mm.Buffers, +u2: Mm.Buffers, +e: {Mm.Buffers.at(m2, 1) == Mm.Buffers.at(m, 1) : MB()}, +g: {Mm.Buffers.at(u2, 1) == Mm.Buffers.at(u, 1) : MB()}, h: N.Longer(m, u, 1)) -> N.Longer(m2, u2, 1):
  (+n, (+s, w)) = h
  (n, (Equal.trans(Mu(), W.Size(m2, 1), W.Size(m, 1), Some{n}, size.cong(m2, m, 1, e), s),
    Ne.both.trans1(U32.to_nat(n), m2, m, u2, Ne.words.same(U32.to_nat(n), m2, m, 1, e), Ne.both.trans1(U32.to_nat(n), m, u, u2, w, Ne.words.same(U32.to_nat(n), u, u2, 1, Equal.sym(MB(), Mm.Buffers.at(u2, 1), Mm.Buffers.at(u, 1), g))))))

def longer.eq(+m: Mm.Buffers, +u: Mm.Buffers, +n: U32, +s: {W.Size(m, 1) == Some{n} : Mu()}, +e: {Mm.Buffers.at(m, 1) == Mm.Buffers.at(u, 1) : MB()}) -> N.Longer(m, u, 1):
  (n, (s, Ne.words.same(U32.to_nat(n), m, u, 1, e)))

# Control
# -------
# the words that the answer has, on both sides
def word(+ps: Pt.Puts(), +g: Mm.Buffers, +i: U32, +x: U32, +b: Lo.Big(g), +l: Yes(U32.is_lt(i, 127)), +e: {Pt.Pick(ps, i, Me.Read(g, 0, i)) == Some{x} : Mu()}) -> {Me.Read(Pt.Do(ps, g), 0, i) == Some{x} : Mu()}:
  Equal.trans(Mu(), Me.Read(Pt.Do(ps, g), 0, i), Pt.Pick(ps, i, Me.Read(g, 0, i)), Some{x}, Pt.do.read(ps, g, i, has(g, i, b, l)), e)

def eq.of(+m: Mm.Buffers, +u: Mm.Buffers, +i: U32, +x: U32, +e: S.Control.is(m, i, x), +g: S.Control.is(u, i, x)) -> {Me.Read(m, 0, i) == Me.Read(u, 0, i) : Mu()}:
  Equal.trans(Mu(), Me.Read(m, 0, i), Some{x}, Me.Read(u, 0, i), e, Equal.sym(Mu(), Me.Read(u, 0, i), Some{x}, g))

# the word i, which no answer has
def still(+qs: Pt.Puts(), +h: Mm.Buffers, +u: Mm.Buffers, +i: U32, +e: {Mm.Buffers.at(h, 0) == Mm.Buffers.at(u, 0) : MB()}, +o: Yes(Pt.Out(qs, i))) -> {Me.Read(u, 0, i) == Me.Read(Pt.Do(qs, h), 0, i) : Mu()}:
  Equal.sym(Mu(), Me.Read(Pt.Do(qs, h), 0, i), Me.Read(u, 0, i), Pt.out(qs, h, u, i, e, o))

# the word i, which no answer has, is the same in both again
def moves(+ps: Pt.Puts(), +qs: Pt.Puts(), +g: Mm.Buffers, +h: Mm.Buffers, +m: Mm.Buffers, +u: Mm.Buffers, +i: U32, +eg: {Mm.Buffers.at(g, 0) == Mm.Buffers.at(m, 0) : MB()}, +eh: {Mm.Buffers.at(h, 0) == Mm.Buffers.at(u, 0) : MB()}, +o: Yes(Pt.Out(ps, i)), +k: Yes(Pt.Out(qs, i)), +e: {Me.Read(m, 0, i) == Me.Read(u, 0, i) : Mu()}) -> {Me.Read(Pt.Do(ps, g), 0, i) == Me.Read(Pt.Do(qs, h), 0, i) : Mu()}:
  Equal.trans(Mu(), Me.Read(Pt.Do(ps, g), 0, i), Me.Read(m, 0, i), Me.Read(Pt.Do(qs, h), 0, i), Pt.out(ps, g, m, i, eg, o), Equal.trans(Mu(), Me.Read(m, 0, i), Me.Read(u, 0, i), Me.Read(Pt.Do(qs, h), 0, i), e, still(qs, h, u, i, eh, k)))

def tail.of(+two: Nat, +m: Mm.Buffers, +u: Mm.Buffers, +last: Bool, h: Ne.Alls(Ne.Kept(two, last), m, u)) -> Ne.Alls(Pt.Tail(two), m, u):
  match last h:
    case True{} Tuple{_, Tuple{_, a}}:
      a
    case False{} Tuple{_, a}:
      a

def control(+two: Nat, +last: Bool, +m: Mm.Buffers, +u: Mm.Buffers, +g: Mm.Buffers, +h: Mm.Buffers, +q: U32, +f: Pt.Fits(two), +bg: Lo.Big(g), +bh: Lo.Big(h), +eg: {Mm.Buffers.at(g, 0) == Mm.Buffers.at(m, 0) : MB()}, +eh: {Mm.Buffers.at(h, 0) == Mm.Buffers.at(u, 0) : MB()}, +u5: S.Control.is(u, 5, 0), a: Ne.Alls(Ne.Kept(two, last), m, u)) -> Ne.Alls(Ne.Kept(two, True{}), Pt.Do(Ps(q), g), Pt.Do(Qs(q), h)):
  +x = Pt.Do(Ps(q), g)
  +y = Pt.Do(Qs(q), h)
  ((eq.of(x, y, 5, 0, word(Ps(q), g, 5, 0, bg, {==}, {==}), Equal.trans(Mu(), Me.Read(y, 0, 5), Me.Read(u, 0, 5), Some{0}, Pt.out(Qs(q), h, u, 5, eh, {==}), u5)), (eq.of(x, y, 4, q, word(Ps(q), g, 4, q, bg, {==}, {==}), word(Qs(q), h, 4, q, bh, {==}, {==})), Unit{})),
    ((eq.of(x, y, 0, 0, word(Ps(q), g, 0, 0, bg, {==}, {==}), word(Qs(q), h, 0, 0, bh, {==}, {==})), Unit{}),
      Pt.tail(two, Ps(q), Qs(q), g, h, m, u, f, eg, eh, {==}, {==}, tail.of(two, m, u, last, a))))

# The buffers
# -----------
def at.same(+ps: Pt.Puts(), +m: Mm.Buffers, +c: U32, +q: U32, +d: Mm.Buffer, +k: U32, +n0: {U32.is_eq(k, 0) == False{} : Bool}, +nc: {U32.is_eq(k, c) == False{} : Bool}) -> {Mm.Buffers.at(Pt.Do(ps, Fr.Given(m, c, q, d)), k) == Mm.Buffers.at(m, k) : MB()}:
  Equal.trans(MB(), Mm.Buffers.at(Pt.Do(ps, Fr.Given(m, c, q, d)), k), Mm.Buffers.at(Fr.Given(m, c, q, d), k), Mm.Buffers.at(m, k), Pt.do.at(ps, Fr.Given(m, c, q, d), k, n0), Fr.given.other(d, m, c, q, k, nc))

def at.new(+ps: Pt.Puts(), +m: Mm.Buffers, +c: U32, +q: U32, +d: Mm.Buffer, +n0: {U32.is_eq(c, 0) == False{} : Bool}) -> {Mm.Buffers.at(Pt.Do(ps, Fr.Given(m, c, q, d)), c) == Some{Bh.Page(d, q)} : MB()}:
  Equal.trans(MB(), Mm.Buffers.at(Pt.Do(ps, Fr.Given(m, c, q, d)), c), Mm.Buffers.at(Fr.Given(m, c, q, d), c), Some{Bh.Page(d, q)}, Pt.do.at(ps, Fr.Given(m, c, q, d), c, n0), An.page.at(d, m, c, q))

def both.new(+m: Mm.Buffers, +u: Mm.Buffers, +c: U32, +q: U32, +d: Mm.Buffer, +n0: {U32.is_eq(c, 0) == False{} : Bool}) -> {Mm.Buffers.at(Way(m, c, q, d), c) == Mm.Buffers.at(Real(u, c, q, d), c) : MB()}:
  Equal.trans(MB(), Mm.Buffers.at(Way(m, c, q, d), c), Some{Bh.Page(d, q)}, Mm.Buffers.at(Real(u, c, q, d), c), at.new(Ps(q), m, c, q, d, n0), Equal.sym(MB(), Mm.Buffers.at(Real(u, c, q, d), c), Some{Bh.Page(d, q)}, at.new(Qs(q), u, c, q, d, n0)))

def both.same(+m: Mm.Buffers, +u: Mm.Buffers, +c: U32, +q: U32, +d: Mm.Buffer, +k: U32, +n0: {U32.is_eq(k, 0) == False{} : Bool}, +nc: {U32.is_eq(k, c) == False{} : Bool}, +e: {Mm.Buffers.at(m, k) == Mm.Buffers.at(u, k) : MB()}) -> {Mm.Buffers.at(Way(m, c, q, d), k) == Mm.Buffers.at(Real(u, c, q, d), k) : MB()}:
  Equal.trans(MB(), Mm.Buffers.at(Way(m, c, q, d), k), Mm.Buffers.at(m, k), Mm.Buffers.at(Real(u, c, q, d), k), at.same(Ps(q), m, c, q, d, k, n0, nc), Equal.trans(MB(), Mm.Buffers.at(m, k), Mm.Buffers.at(u, k), Mm.Buffers.at(Real(u, c, q, d), k), e, Equal.sym(MB(), Mm.Buffers.at(Real(u, c, q, d), k), Mm.Buffers.at(u, k), at.same(Qs(q), u, c, q, d, k, n0, nc))))

def new.size(+ps: Pt.Puts(), +m: Mm.Buffers, +c: U32, +q: U32, +d: Mm.Buffer, +n0: {U32.is_eq(c, 0) == False{} : Bool}) -> {W.Size(Pt.Do(ps, Fr.Given(m, c, q, d)), c) == Some{U32.mul(q, 16384)} : Mu()}:
  Equal.trans(Mu(), W.Size(Pt.Do(ps, Fr.Given(m, c, q, d)), c), W.Size(Fr.Given(m, c, q, d), c), Some{U32.mul(q, 16384)}, size.cong(Pt.Do(ps, Fr.Given(m, c, q, d)), Fr.Given(m, c, q, d), c, Pt.do.at(ps, Fr.Given(m, c, q, d), c, n0)), Fr.given.size(d, m, c, q))

# Bond, from its parts
# --------------------
def own.with(+two: Nat, +b: U32, +y: Mm.Buffers, o: Gc.And(S.Control.is(y, G.Reg.base(), b), Gc.And(Ne.Top(Sl.Slice.links(two), y), Ne.Capped(two, b, y))), h: Ne.Halves(True{}, True{}, y)) -> Ne.Own(two, b, True{}, True{}, y):
  (eb, (t, c)) = o
  (eb, (t, (c, h)))

def bond.of(+two: Nat, +b: U32, +last: Bool, +m: Mm.Buffers, +u: Mm.Buffers, +g: Mm.Buffers, +h: Mm.Buffers, +q: U32, +f: Pt.Fits(two), +bg: Lo.Big(g), +bh: Lo.Big(h), +eg: {Mm.Buffers.at(g, 0) == Mm.Buffers.at(m, 0) : MB()}, +eh: {Mm.Buffers.at(h, 0) == Mm.Buffers.at(u, 0) : MB()}, +u5: S.Control.is(u, 5, 0),
  +a: Ne.Alls(Ne.Kept(two, last), m, u), +co: Ne.Counts(Pt.Do(Ps(q), g), Pt.Do(Qs(q), h)), +bu: Ne.Buffers(Pt.Do(Ps(q), g), Pt.Do(Qs(q), h)), +sz: B.Same.size(Pt.Do(Ps(q), g), Pt.Do(Qs(q), h), 1), ak: S.Words.both(2n, m, 0, 3n, u, 0, 3n), +lo: N.Longer(u, Pt.Do(Qs(q), h), 1), ow: Ne.Own(two, b, True{}, last, u)) ->
  Ne.Bond(two, b, True{}, True{}, Pt.Do(Ps(q), g), Pt.Do(Qs(q), h)):
  (_, (+e3, _)) = ak
  (+eb, (+t, (+cp, _))) = ow
  +x = Pt.Do(Ps(q), g)
  +y = Pt.Do(Qs(q), h)
  +al = {control(two, last, m, u, g, h, q, f, bg, bh, eg, eh, u5, a) : Ne.Alls(Ne.Kept(two, True{}), x, y)}
  +e5 = {Equal.trans(Mu(), Me.Read(y, 0, 5), Me.Read(u, 0, 5), Some{0}, Pt.out(Qs(q), h, u, 5, eh, {==}), u5) : S.Control.is(y, 5, 0)}
  +ak2 = {(eq.of(x, y, 4, q, word(Ps(q), g, 4, q, bg, {==}, {==}), word(Qs(q), h, 4, q, bh, {==}, {==})), (moves(Ps(q), Qs(q), g, h, m, u, 3, eg, eh, {==}, {==}, e3), Unit{})) : S.Words.both(2n, x, 0, 3n, y, 0, 3n)}
  +own = {Pt.own(two, b, Qs(q), h, u, f, eh, {==}, lo, eb, t, cp) : Gc.And(S.Control.is(y, G.Reg.base(), b), Gc.And(Ne.Top(Sl.Slice.links(two), y), Ne.Capped(two, b, y)))}
  ((al, co), ((bu, sz), (Inr{ak2}, own.with(two, b, y, own, Inr{({==}, e5)}))))

# More pages for the memory
# -------------------------
def big(+two: Nat, +v: Mm.Buffers, +g: Mm.Buffers, +e: {Mm.Buffers.at(g, 0) == Mm.Buffers.at(v, 0) : MB()}, +b: Lo.Big(v)) -> Lo.Big(g):
  Lo.big.move(v, g, b, size.cong(g, v, 0, e))

# the real memory got longer
def real.longer(+u: Mm.Buffers, +p: U32, +q: U32, +d: Mm.Buffer, +pu: F.Pages(u, 1, p), +lq: Yes(U32.is_lt(q, 65536)), +le: Yes(U32.is_le(p, q)), +ed: {Mm.Buffers.at(u, 1) == Some{d} : MB()}) -> N.Longer(u, Fr.Given(u, 1, q, d), 1):
  (+lp, +s) = pu
  Sa.grown(u, Fr.Given(u, 1, q, d), 1, U32.mul(p, 16384), s, An.longer(u, 1, p, q, d, ed, lp, lq, le, s))

def memory.longer(+m: Mm.Buffers, +u: Mm.Buffers, +q: U32, +d: Mm.Buffer, +sz: B.Same.size(m, u, 1), bu: N.Longer(m, u, 1), lo: N.Longer(u, Fr.Given(u, 1, q, d), 1)) -> N.Longer(m, Way(m, 1, q, d), 1):
  +h = Fr.Given(u, 1, q, d)
  longer.same(m, h, m, Way(m, 1, q, d), {==}, Equal.trans(MB(), Mm.Buffers.at(Way(m, 1, q, d), 1), Some{Bh.Page(d, q)}, Mm.Buffers.at(h, 1), at.new(Ps(q), m, 1, q, d, {==}), Equal.sym(MB(), Mm.Buffers.at(h, 1), Some{Bh.Page(d, q)}, An.page.at(d, u, 1, q))), Ne.longer.trans(m, u, h, sz, bu, lo))

# a count of pages that stays, with a buffer that stays
def near.two(+ps: Pt.Puts(), +qs: Pt.Puts(), +g: Mm.Buffers, +h: Mm.Buffers, +m: Mm.Buffers, +u: Mm.Buffers, +i: U32, +c: U32, +eg: {Mm.Buffers.at(g, 0) == Mm.Buffers.at(m, 0) : MB()}, +eh: {Mm.Buffers.at(h, 0) == Mm.Buffers.at(u, 0) : MB()}, +o: Yes(Pt.Out(ps, i)), +k: Yes(Pt.Out(qs, i)), +s: B.Same.size(u, Pt.Do(qs, h), c), n: B.Pages.near(m, u, i, c)) -> B.Pages.near(Pt.Do(ps, g), Pt.Do(qs, h), i, c):
  match n:
    case Inl{e}:
      Inl{moves(ps, qs, g, h, m, u, i, eg, eh, o, k, e)}
    case Inr{a}:
      Inr{Ne.all.move(u, Pt.Do(qs, h), i, c, s, still(qs, h, u, i, eh, k), a)}

def memory.counts(+m: Mm.Buffers, +u: Mm.Buffers, +p: U32, +q: U32, +d: Mm.Buffer, +pm: F.Pages(m, 1, p), +pu: F.Pages(u, 1, p), +lq: Yes(U32.is_lt(q, 65536)), +le: Yes(U32.is_le(p, q)), t: Ne.Told(m), h: Ne.Counts(m, u)) -> Ne.Counts(Way(m, 1, q, d), Real(u, 1, q, d)):
  (s, n) = h
  +x = Way(m, 1, q, d)
  +y = Real(u, 1, q, d)
  +eg = {Fr.given.other(d, m, 1, q, 0, {==}) : {Mm.Buffers.at(Fr.Given(m, 1, q, d), 0) == Mm.Buffers.at(m, 0) : MB()}}
  +eh = {Fr.given.other(d, u, 1, q, 0, {==}) : {Mm.Buffers.at(Fr.Given(u, 1, q, d), 0) == Mm.Buffers.at(u, 0) : MB()}}
  (Td.more(m, u, x, y, p, q, pm, pu, (lq, new.size(Ps(q), m, 1, q, d, {==})), (lq, new.size(Qs(q), u, 1, q, d, {==})), le, still(Ps(q), Fr.Given(m, 1, q, d), m, 34, eg, {==}), still(Qs(q), Fr.Given(u, 1, q, d), u, 34, eh, {==}), t, s),
    near.two(Ps(q), Qs(q), Fr.Given(m, 1, q, d), Fr.Given(u, 1, q, d), m, u, 38, 2, eg, eh, {==}, {==}, size.cong(y, u, 2, at.same(Qs(q), u, 1, q, d, 2, {==}, {==})), n))

# LEMMA
def memory.bond(+two: Nat, +b: U32, +last: Bool, +m: Mm.Buffers, +u: Mm.Buffers, +p: U32, +q: U32, +d: Mm.Buffer, +f: Pt.Fits(two), +bm: Lo.Big(m), +bu: Lo.Big(u), +u5: S.Control.is(u, 5, 0), +pm: F.Pages(m, 1, p), +pu: F.Pages(u, 1, p), +lq: Yes(U32.is_lt(q, 65536)), +le: Yes(U32.is_le(p, q)), +ed: {Mm.Buffers.at(u, 1) == Some{d} : MB()}, t: Ne.Told(m),
  ak: S.Words.both(2n, m, 0, 3n, u, 0, 3n), h: Ne.Bond(two, b, True{}, last, m, u)) -> Ne.Bond(two, b, True{}, True{}, Way(m, 1, q, d), Real(u, 1, q, d)):
  ((al, co), (((_, (+w2, +w3)), _), (_, +ow))) = h
  +x = Way(m, 1, q, d)
  +y = Real(u, 1, q, d)
  +eg = {Fr.given.other(d, m, 1, q, 0, {==}) : {Mm.Buffers.at(Fr.Given(m, 1, q, d), 0) == Mm.Buffers.at(m, 0) : MB()}}
  +eh = {Fr.given.other(d, u, 1, q, 0, {==}) : {Mm.Buffers.at(Fr.Given(u, 1, q, d), 0) == Mm.Buffers.at(u, 0) : MB()}}
  +n = {both.new(m, u, 1, q, d, {==}) : {Mm.Buffers.at(x, 1) == Mm.Buffers.at(y, 1) : MB()}}
  bond.of(two, b, last, m, u, Fr.Given(m, 1, q, d), Fr.Given(u, 1, q, d), q, f, big(two, m, Fr.Given(m, 1, q, d), eg, bm), big(two, u, Fr.Given(u, 1, q, d), eh, bu), eg, eh, u5, al, memory.counts(m, u, p, q, d, pm, pu, lq, le, t, co),
    (longer.eq(x, y, U32.mul(q, 16384), new.size(Ps(q), m, 1, q, d, {==}), n), (both.same(m, u, 1, q, d, 2, {==}, {==}, w2), both.same(m, u, 1, q, d, 3, {==}, {==}, w3))), Equal.sym(Mu(), W.Size(x, 1), W.Size(y, 1), size.cong(x, y, 1, n)), ak,
    longer.same(u, Fr.Given(u, 1, q, d), u, y, {==}, Pt.do.at(Qs(q), Fr.Given(u, 1, q, d), 1, {==}), real.longer(u, p, q, d, pu, lq, le, ed)), ow)

# More pages for the arrays
# -------------------------
def less.same(+v: Mm.Buffers, +u: Mm.Buffers, +s: B.Same.size(v, u, 1), +e: {Me.Read(v, 0, 34) == Me.Read(u, 0, 34) : Mu()}, a: Ne.Less(v)) -> Ne.Less(u):
  (x, (p, (h, ((l, z), le)))) = a
  (x, (p, ((%e : {_ == Some{x} : Mu()}; h), ((l, Equal.trans(Mu(), W.Size(u, 1), W.Size(v, 1), Some{U32.mul(p, 16384)}, s, z)), le))))

def said.same(+m: Mm.Buffers, +u: Mm.Buffers, +x: Mm.Buffers, +y: Mm.Buffers, +sm: B.Same.size(m, x, 1), +su: B.Same.size(u, y, 1), +em: {Me.Read(m, 0, 34) == Me.Read(x, 0, 34) : Mu()}, +eu: {Me.Read(u, 0, 34) == Me.Read(y, 0, 34) : Mu()}, h: Ne.Memory.said(m, u)) -> Ne.Memory.said(x, y):
  match h:
    case Inl{e}:
      Inl{(%em : {_ == Me.Read(y, 0, 34) : Mu()}; (%eu : {Me.Read(m, 0, 34) == _ : Mu()}; e))}
    case Inr{Inl{a}}:
      Inr{Inl{Ne.all.move(u, y, 34, 1, su, eu, a)}}
    case Inr{Inr{Tuple{l, t}}}:
      Inr{Inr{(less.same(m, x, sm, em, l), Ne.told.move(u, y, su, eu, t))}}

# LEMMA
def arrays.bond(+two: Nat, +b: U32, +last: Bool, +m: Mm.Buffers, +u: Mm.Buffers, +n: U32, +q: U32, +d: Mm.Buffer, +f: Pt.Fits(two), +bm: Lo.Big(m), +bu: Lo.Big(u), +u5: S.Control.is(u, 5, 0), +s1: {W.Size(m, 1) == Some{n} : Mu()}, ct: Wy.Count.true(m, 38, 2),
  ak: S.Words.both(2n, m, 0, 3n, u, 0, 3n), h: Ne.Bond(two, b, True{}, last, m, u)) -> Ne.Bond(two, b, True{}, True{}, Way(m, 2, q, d), Real(u, 2, q, d)):
  ((al, (sd, near)), (((+lo, (+w2, +w3)), +sz), (_, +ow))) = h
  +x = Way(m, 2, q, d)
  +y = Real(u, 2, q, d)
  +eg = {Fr.given.other(d, m, 2, q, 0, {==}) : {Mm.Buffers.at(Fr.Given(m, 2, q, d), 0) == Mm.Buffers.at(m, 0) : MB()}}
  +eh = {Fr.given.other(d, u, 2, q, 0, {==}) : {Mm.Buffers.at(Fr.Given(u, 2, q, d), 0) == Mm.Buffers.at(u, 0) : MB()}}
  +m1 = {at.same(Ps(q), m, 2, q, d, 1, {==}, {==}) : {Mm.Buffers.at(x, 1) == Mm.Buffers.at(m, 1) : MB()}}
  +u1 = {at.same(Qs(q), u, 2, q, d, 1, {==}, {==}) : {Mm.Buffers.at(y, 1) == Mm.Buffers.at(u, 1) : MB()}}
  +sm = {size.cong(x, m, 1, m1) : B.Same.size(m, x, 1)}
  +su = {size.cong(y, u, 1, u1) : B.Same.size(u, y, 1)}
  +sx = {Equal.trans(Mu(), W.Size(y, 1), W.Size(u, 1), W.Size(x, 1), su, Equal.trans(Mu(), W.Size(u, 1), W.Size(m, 1), W.Size(x, 1), sz, Equal.sym(Mu(), W.Size(x, 1), W.Size(m, 1), sm))) : B.Same.size(x, y, 1)}
  bond.of(two, b, last, m, u, Fr.Given(m, 2, q, d), Fr.Given(u, 2, q, d), q, f, big(two, m, Fr.Given(m, 2, q, d), eg, bm), big(two, u, Fr.Given(u, 2, q, d), eh, bu), eg, eh, u5, al,
    (said.same(m, u, x, y, sm, su, still(Ps(q), Fr.Given(m, 2, q, d), m, 34, eg, {==}), still(Qs(q), Fr.Given(u, 2, q, d), u, 34, eh, {==}), sd),
      Inl{moves(Ps(q), Qs(q), Fr.Given(m, 2, q, d), Fr.Given(u, 2, q, d), m, u, 38, eg, eh, {==}, {==}, Td.eight(m, u, ct, Ne.whole.size(m, u, 2, w2), near))}),
    (longer.same(m, u, x, y, m1, u1, lo), (both.new(m, u, 2, q, d, {==}), both.same(m, u, 2, q, d, 3, {==}, {==}, w3))), sx, ak,
    longer.eq(u, y, n, Equal.trans(Mu(), W.Size(u, 1), W.Size(m, 1), Some{n}, sz, s1), Equal.sym(MB(), Mm.Buffers.at(y, 1), Mm.Buffers.at(u, 1), u1)), ow)

# The step of the host on the way
# -------------------------------
def le.of(+p: U32, +y: U32, +q: U32, h: Gw.Enough(p, y, q)) -> Yes(U32.is_le(p, q)):
  match h:
    case Inl{e}:
      %e : Yes(U32.is_le(p, _))
      Lh.le.of.nat(p, p, K.le.refl(U32.to_nat(p)))
    case Inr{l}:
      Lh.le.of.nat(p, q, K.le.trans(U32.to_nat(p), Nat.add(U32.to_nat(p), U32.to_nat(y)), U32.to_nat(q), K.le.add(U32.to_nat(p), U32.to_nat(y)), l))

def Host(+two: Nat, +cap: U32, +m: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.And(Gc.And(N.Break.puts(m, w, two), N.Served.low(m, w)), F.Answers(True{}, cap, m, w))

# LEMMA
def memory.host(+two: Nat, +cap: U32, +m: Mm.Buffers, +d: Mm.Buffer, +y: U32, +p: U32, +n2: U32, +q: U32, +gv: {Md.Gives(cap) == True{} : Bool}, +f: {Nm.fits(Nu.n32(), An.Size(two)) == True{} : Bool}, +bm: Lo.Big(m), +st: S.Control.is(m, 0, 4), +v3: S.Control.is(m, 3, 1), +v4: S.Control.is(m, 4, y),
  +pm: F.Pages(m, 1, p), +s2: {W.Size(m, 2) == Some{n2} : Mu()}, +sq: Yes(U32.is_lt(q, 65536)), +lo: N.Longer(m, Way(m, 1, q, d), 1), +en: Gw.Enough(p, y, q)) -> Host(two, cap, m, Way(m, 1, q, d)):
  (+lp, +s1) = pm
  +g = Fr.Given(m, 1, q, d)
  +w = Way(m, 1, q, d)
  +l = {le.of(p, y, q, en) : Yes(U32.is_le(p, q))}
  +lq = {An.below(q, cap, gv, sq) : Yes(U32.is_le(q, Md.Cap(cap)))}
  +nr = {An.near.of(m, 1, q, d, {==}, {==}, An.other(m, 1, q, d, 2, {==})) : An.Near(m, g)}
  +b = {An.near.big(m, g, bm, nr) : Lo.Big(g)}
  +pw = {An.has.pages(m, g, q, b, 1, {==}, q, sq, Fr.given.size(d, m, 1, q)) : F.Pages(w, 1, q)}
  +w4 = {An.four(g, q, b) : S.Control.is(w, 4, q)}
  +w5 = {An.five(g, q, b) : S.Control.is(w, 5, 0)}
  +e1 = {An.off(m, g, q, b, nr, 1, ({==}, ({==}, ({==}, ({==}, Unit{}))))) : F.Word.same(m, w, 1)}
  +e4 = {An.off(m, g, q, b, nr, 34, ({==}, ({==}, ({==}, ({==}, Unit{}))))) : F.Word.same(m, w, 34)}
  +e8 = {An.off(m, g, q, b, nr, 38, ({==}, ({==}, ({==}, ({==}, Unit{}))))) : F.Word.same(m, w, 38)}
  +sm = {size.cong(w, m, 2, at.same(Ps(q), m, 1, q, d, 2, {==}, {==})) : F.Size.same(m, w, 2)}
  ((An.puts(two, m, g, q, U32.mul(p, 16384), n2, f, bm, st, nr, s1, s2, lo, An.more(m, w, 1, y, p, q, Inl{{==}}, v3, v4, pm, pw, w4, w5, en), (p, (q, ((pm, pw), (l, Inr{Inr{Inr{((st, v3), e4)}}}))))), (e1, w5)),
    (Inr{An.granted(cap, m, w, 1, y, p, q, Inl{{==}}, v3, v4, pm, pw, w4, w5, e4, lq, en)}, (Inr{(sm, e8)}, (p, (q, ((pm, pw), Inr{(Inr{((st, v3), e4)}, (l, lq))}))))))

# LEMMA
def arrays.host(+two: Nat, +cap: U32, +m: Mm.Buffers, +d: Mm.Buffer, +y: U32, +p: U32, +p1: U32, +q: U32, +gv: {Md.Gives(cap) == True{} : Bool}, +f: {Nm.fits(Nu.n32(), An.Size(two)) == True{} : Bool}, +bm: Lo.Big(m), +st: S.Control.is(m, 0, 4), +v3: S.Control.is(m, 3, 2), +v4: S.Control.is(m, 4, y),
  +pm: F.Pages(m, 2, p), +po: F.Pages(m, 1, p1), +e: {Mm.Buffers.at(m, 2) == Some{d} : MB()}, +sq: Yes(U32.is_lt(q, 65536)), +en: Gw.Enough(p, y, q)) -> Host(two, cap, m, Way(m, 2, q, d)):
  (+lp, +s2) = pm
  (+l1, +s1) = po
  +g = Fr.Given(m, 2, q, d)
  +w = Way(m, 2, q, d)
  +l = {le.of(p, y, q, en) : Yes(U32.is_le(p, q))}
  +lq = {An.below(q, cap, gv, sq) : Yes(U32.is_le(q, Md.Cap(cap)))}
  +nr = {An.near.of(m, 2, q, d, {==}, {==}, An.longer(m, 2, p, q, d, e, lp, sq, l, s2)) : An.Near(m, g)}
  +b = {An.near.big(m, g, bm, nr) : Lo.Big(g)}
  +pw = {An.has.pages(m, g, q, b, 2, {==}, q, sq, Fr.given.size(d, m, 2, q)) : F.Pages(w, 2, q)}
  +w4 = {An.four(g, q, b) : S.Control.is(w, 4, q)}
  +w5 = {An.five(g, q, b) : S.Control.is(w, 5, 0)}
  +e1 = {An.off(m, g, q, b, nr, 1, ({==}, ({==}, ({==}, ({==}, Unit{}))))) : F.Word.same(m, w, 1)}
  +e4 = {An.off(m, g, q, b, nr, 34, ({==}, ({==}, ({==}, ({==}, Unit{}))))) : F.Word.same(m, w, 34)}
  +e8 = {An.off(m, g, q, b, nr, 38, ({==}, ({==}, ({==}, ({==}, Unit{}))))) : F.Word.same(m, w, 38)}
  +m1 = {at.same(Ps(q), m, 2, q, d, 1, {==}, {==}) : {Mm.Buffers.at(w, 1) == Mm.Buffers.at(m, 1) : MB()}}
  +pn = {(l1, Equal.trans(Mu(), W.Size(w, 1), W.Size(m, 1), Some{U32.mul(p1, 16384)}, size.cong(w, m, 1, m1), s1)) : F.Pages(w, 1, p1)}
  ((An.puts(two, m, g, q, U32.mul(p1, 16384), U32.mul(p, 16384), f, bm, st, nr, s1, s2, longer.eq(m, w, U32.mul(p1, 16384), s1, Equal.sym(MB(), Mm.Buffers.at(w, 1), Mm.Buffers.at(m, 1), m1)), An.more(m, w, 2, y, p, q, Inr{{==}}, v3, v4, pm, pw, w4, w5, en), (p1, (p1, ((po, pn), (Lh.le.of.nat(p1, p1, K.le.refl(U32.to_nat(p1))), Inl{{==}}))))), (e1, w5)),
    (Inr{An.granted(cap, m, w, 2, y, p, q, Inr{{==}}, v3, v4, pm, pw, w4, w5, e8, lq, en)}, (Inl{(st, v3)}, (p1, (p1, ((po, pn), Inl{({==}, Inl{e4})}))))))

# A free driver gives all that it has
# -----------------------------------
def past.of(a: Nat, b: Nat, h: {Nat.is_le(a, b) == False{} : Bool}) -> Gc.Le(1n+b, a):
  match a b:
    case 0n 0n:
      K.ft(Gc.Le(1n, 0n), h)
    case 0n 1n+q:
      K.ft(Gc.Le(2n+q, 0n), h)
    case 1n+0n 0n:
      {==}
    case 2n+p 0n:
      {==}
    case 1n+p 1n+q:
      past.of(p, q, h)

def past(+most: U32, +p: U32, +e: {U32.is_le(p, most) == False{} : Bool}) -> Gc.Le(1n+U32.to_nat(most), U32.to_nat(p)):
  past.of(U32.to_nat(p), U32.to_nat(most), (%Nt.le.to(p, most) : {_ == False{} : Bool}; e))

def over(+p: U32, +y: U32, +most: U32, +ho: {U32.is_le(p, most) == True{} : Bool}, +hn: {U32.is_lt(U32.sub(most, p), y) == True{} : Bool}) -> Gc.Lt(U32.to_nat(most), Nat.add(U32.to_nat(p), U32.to_nat(y))):
  +r = Nat.sub(U32.to_nat(most), U32.to_nat(p))
  +l = {(%Wp.u32.sub.to_nat(most, p, ho) : Gc.Le(1n+_, U32.to_nat(y)); K.lt.le(U32.to_nat(U32.sub(most, p)), U32.to_nat(y), Q.lt.nat(U32.sub(most, p), y, hn))) : Gc.Le(1n+r, U32.to_nat(y))}
  K.le.lt(U32.to_nat(most), Nat.add(U32.to_nat(p), U32.to_nat(y)), (%K.le.sub(U32.to_nat(p), U32.to_nat(most), Q.le.nat(p, most, ho)) : Gc.Le(1n+_, Nat.add(U32.to_nat(p), U32.to_nat(y))); (%K.add.succ(U32.to_nat(p), r) : Gc.Le(_, Nat.add(U32.to_nat(p), U32.to_nat(y))); K.le.mono(U32.to_nat(p), 1n+r, U32.to_nat(y), l))))

def fills.if(a: Bool, b: Bool, +k: Nat, +p: U32, +y: U32, +most: U32, +ea: {U32.is_le(p, most) == a : Bool}, +eb: {U32.is_lt(U32.sub(most, p), y) == b : Bool}) -> Gc.Alt(Gc.Lt(U32.to_nat(most), Nat.add(U32.to_nat(p), U32.to_nat(y))), Gc.Le(Nat.add(U32.to_nat(p), U32.to_nat(y)), U32.to_nat(Sv.Spirv.grown(Some{k}, p, y, most)))):
  match a b:
    case True{} False{}:
      Inr{Gw.given(k, p, y, most, ea, eb)}
    case True{} True{}:
      Inl{over(p, y, most, ea, eb)}
    case False{} _:
      Inl{K.le.lt(U32.to_nat(most), Nat.add(U32.to_nat(p), U32.to_nat(y)), K.le.trans(1n+U32.to_nat(most), U32.to_nat(p), Nat.add(U32.to_nat(p), U32.to_nat(y)), past(most, p, ea), K.le.add(U32.to_nat(p), U32.to_nat(y))))}

# LEMMA
def fills(+k: Nat, +most: U32, +c: U32, +y: U32, +p: U32, +q: U32, +m: Mm.Buffers, +w: Mm.Buffers, +v3: S.Control.is(m, 3, c), +v4: S.Control.is(m, 4, y), +pm: F.Pages(m, c, p), +pw: F.Pages(w, c, q), +e: {Sv.Spirv.grown(Some{k}, p, y, most) == q : U32}) -> Wy.Fills(most, m, w):
  Inr{(c, (y, (p, (q, ((v3, v4), ((pm, pw), (%e : Gc.Alt(Gc.Lt(U32.to_nat(most), Nat.add(U32.to_nat(p), U32.to_nat(y))), Gc.Le(Nat.add(U32.to_nat(p), U32.to_nat(y)), U32.to_nat(_))); fills.if(U32.is_le(p, most), U32.is_lt(U32.sub(most, p), y), k, p, y, most, {==}, {==}))))))))}
