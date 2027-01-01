# The bond at the start of a dispatch
# ===================================
#
# For Done.law. The real lane had v, and now it has u: another dispatch may have been between them (So.Near of ./lanes_solo.bend). LEMMA begin: the bond holds for u as it did for v, or the memory got longer, and then the host gives the way the same pages first.
# Only a lane that waits for no answer finds more pages: with a question the memory is as it was.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/host/low.bend as Lo
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_boots.bend as B
import ./lanes_boots_act.bend as Ac
import ./lanes_solo.bend as So
import ./lanes_follow.bend as Fo
import ./lanes_says.bend as Sy
import ./lanes_done_near.bend as Ne
import ./lanes_done_told.bend as Td
import ./lanes_done_give.bend as Gi
import ./lanes_done_grow.bend as Gw

def Mu() -> Data:
  Maybe<&2, U32>

def MB() -> Data:
  Maybe<&2, Mm.Buffer>

def Most() -> U32:
  Gr.U(N.Pages.most())

# what the way knows of its counts. keep: the lane asks the host, or has an answer of it. last: an answer waits
def Calm(keep: Bool, last: Bool, +m: Mm.Buffers) -> Data:
  match keep last:
    case True{} _:
      Unit
    case False{} True{}:
      Empty
    case False{} False{}:
      Gc.And(N.Counted(m), S.Control.is(m, 0, 0))

# the buffers of the way in front of the next step
def Front(+two: Nat, +m: Mm.Buffers, +p: U32, +n: U32) -> Data:
  Gc.And(Lo.Big(m), Gc.And(N.Pages.are(m, 1, p), {W.Size(m, 2) == Some{n} : Mu()}))

# the host gave the way w the pages that the real memory has
def More(+two: Nat, +b: U32, +m: Mm.Buffers, +u: Mm.Buffers, +y: U32, +d: Mm.Buffer) -> Data:
  Gc.And({U32.is_lt(y, 65536) == True{} : Bool}, Gc.And(Ne.Bond(two, b, False{}, False{}, Gw.Way(m, y, d), u), Gc.And(Gi.Host(two, Most(), m, Gw.Way(m, y, d)), N.Break.next(False{}, m, Gw.Way(m, y, d), False{}))))

def Begun(+two: Nat, +b: U32, +keep: Bool, +last: Bool, +m: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Gc.Alt(Ne.Bond(two, b, keep, last, m, u), Gc.And(Gc.And({keep == False{} : Bool}, {last == False{} : Bool}), Hp.Ex(U32, y => Hp.Ex(Mm.Buffer, d => More(two, b, m, u, y, d)))))

# The most pages
# --------------
#
# ./lanes_done_give.bend has it for a host with no bound (Md.Unasked). A road asks for the most pages that there can be. Both say less than 65536

def Top() -> U32:
  131072

def granted(+m: Mm.Buffers, +w: Mm.Buffers, h: Fo.Granted(Top(), m, w)) -> Fo.Granted(Most(), m, w):
  (+b, (+y, (+p, (+q, (a, ((+pv, (+lq, sq)), (c, (_, e)))))))) = h
  (b, (y, (p, (q, (a, ((pv, (lq, sq)), (c, (Sy.cap(q, lq), e))))))))

def asked(+m: Mm.Buffers, +w: Mm.Buffers, h: Gc.Alt(S.Control.is(m, 0, 0), Fo.Granted(Top(), m, w))) -> Gc.Alt(S.Control.is(m, 0, 0), Fo.Granted(Most(), m, w)):
  match h:
    case Inl{x}:
      Inl{x}
    case Inr{x}:
      Inr{granted(m, w, x)}

def hosts(+two: Nat, +m: Mm.Buffers, +w: Mm.Buffers, h: Gi.Host(two, Top(), m, w)) -> Gi.Host(two, Most(), m, w):
  match h:
    case Tuple{s, Tuple{a, Tuple{b, Tuple{+p, Tuple{+q, Tuple{Tuple{x, Tuple{+lq, y}}, Inl{c}}}}}}}:
      (s, (asked(m, w, a), (b, (p, (q, ((x, (lq, y)), Inl{c}))))))
    case Tuple{s, Tuple{a, Tuple{b, Tuple{+p, Tuple{+q, Tuple{Tuple{x, Tuple{+lq, y}}, Inr{Tuple{c, Tuple{d, _}}}}}}}}}:
      (s, (asked(m, w, a), (b, (p, (q, ((x, (lq, y)), Inr{(c, (d, Sy.cap(q, lq)))}))))))

def served(+two: Nat, +m: Mm.Buffers, +w: Mm.Buffers, h: Gc.And(Gi.Host(two, Top(), m, w), N.Break.next(False{}, m, w, False{}))) -> Gc.And(Gi.Host(two, Most(), m, w), N.Break.next(False{}, m, w, False{})):
  (a, b) = h
  (hosts(two, m, w, a), b)

# The memory got longer
# ---------------------

def both.end(n: Nat, +m: Mm.Buffers, +u: Mm.Buffers, +x: Mm.Buffers, +e: {Mm.Buffers.at(x, 1) == Mm.Buffers.at(u, 1) : MB()}, w: S.Words.both(n, m, 1, 0n, u, 1, 0n)) -> S.Words.both(n, m, 1, 0n, x, 1, 0n):
  match n w:
    case 0n _:
      Unit{}
    case 1n++p Tuple{a, rest}:
      (Equal.trans(Mu(), Me.Read(m, 1, Gr.U(p)), Me.Read(u, 1, Gr.U(p)), Me.Read(x, 1, Gr.U(p)), a, (%e : {W.Read.at(_, Gr.U(p)) == Me.Read(x, 1, Gr.U(p)) : Mu()}; {==})), both.end(p, m, u, x, e, rest))

def longer.end(+m: Mm.Buffers, +u: Mm.Buffers, +x: Mm.Buffers, +e: {Mm.Buffers.at(x, 1) == Mm.Buffers.at(u, 1) : MB()}, h: N.Longer(m, u, 1)) -> N.Longer(m, x, 1):
  (+n, (+s, w)) = h
  (n, (s, both.end(U32.to_nat(n), m, u, x, e, w)))

def buffer.at(x: MB(), +v: Mm.Buffers, +b: U32, +n: U32, +ex: {Mm.Buffers.at(v, b) == x : MB()}, +s: {W.Size(v, b) == Some{n} : Mu()}) -> Hp.Ex(Mm.Buffer, d => {Mm.Buffers.at(v, b) == Some{d} : MB()}):
  match x:
    case Some{+d}:
      (d, ex)
    case None{}:
      K.none.some(U32, Hp.Ex(Mm.Buffer, d => {Mm.Buffers.at(v, b) == Some{d} : MB()}), n, (%ex : {W.Size.of(_) == Some{n} : Mu()}; s))

def grown.to(+two: Nat, +b: U32, +m: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +n2: U32, +p: U32, +y: U32, d: Hp.Ex(Mm.Buffer, d => {Mm.Buffers.at(u, 1) == Some{d} : MB()}), +f: Ac.Fits(two), +bm: Lo.Big(m), +st: S.Control.is(m, 0, 0), +s2: {W.Size(m, 2) == Some{n2} : Mu()}, +pm: N.Pages.are(m, 1, p), +pu: N.Pages.are(u, 1, y), +lt: {U32.is_lt(p, y) == True{} : Bool}, +ey: S.Control.is(u, 34, y),
  +al: Ne.Alls(Ne.Kept(two, False{}), m, u), +near: B.Pages.near(m, u, 38, 2), bu: Ne.Buffers(m, u), +ow: Ne.Own(two, b, False{}, False{}, u)) -> Hp.Ex(U32, y => Hp.Ex(Mm.Buffer, d => More(two, b, m, u, y, d))):
  (+x, +ed) = d
  (+ly, _) = pu
  (+lo, (+w2, +w3)) = bu
  (y, (x, (ly, (Gw.bond(two, b, m, u, y, x, Ac.link.fits(100n, two, f, {==}), ed, pu, ey, al, near, w2, w3, ow), served(two, m, Gw.Way(m, y, x), Gw.host(two, Top(), m, y, x, p, n2, {==}, Ac.size.fits(two, f), bm, st, pm, s2, ly, lt, longer.end(m, u, Gw.Way(m, y, x), Gw.same.one(m, u, y, x, ed, pu), lo)))))))

# what holds of the way and u, as far as the memory is not asked
def grown(+two: Nat, +b: U32, +m: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +n2: U32, +f: Ac.Fits(two), +bm: Lo.Big(m), +st: S.Control.is(m, 0, 0), +s2: {W.Size(m, 2) == Some{n2} : Mu()}, +bv: Ne.Buffers(v, u), h: Ne.Bond(two, b, False{}, False{}, m, v), +n: So.Near(False{}, two, v, u), +nr: B.Pages.near(m, u, 38, 2), g: Gw.Grown(v, u)) -> Hp.Ex(U32, y => Hp.Ex(Mm.Buffer, d => More(two, b, m, u, y, d))):
  ((+al, _), ((+bu, +sz), (_, +ow))) = h
  (+p, (+y, (((+lp, +sv), (+ly, +su)), (+lt, +ey)))) = g
  grown.to(two, b, m, v, u, n2, p, y, buffer.at(Mm.Buffers.at(u, 1), u, 1, U32.mul(y, 16384), {==}, su), f, bm, st, s2, (lp, Equal.trans(Mu(), W.Size(m, 1), W.Size(v, 1), Some{U32.mul(p, 16384)}, Equal.sym(Mu(), W.Size(v, 1), W.Size(m, 1), sz), sv)), (ly, su), lt, ey,
    Ne.alls.trans(Ne.Kept(two, False{}), m, v, u, al, Ne.near.alls(False{}, False{}, two, v, u, Ne.own.half(two, b, False{}, False{}, v, ow), n)), nr, Ne.buffers.trans(m, v, u, sz, bu, bv), Ne.near.own(False{}, False{}, two, b, v, u, Ne.buffers.longer(v, u, bv), ow, n))

# The start of the dispatch
# -------------------------

def size.keep(+v: Mm.Buffers, +u: Mm.Buffers, a: Gc.Alt({True{} == False{} : Bool}, Gc.And(S.Words.both(2n, v, 0, 3n, u, 0, 3n), Gc.And(S.Control.is(u, 5, 0), B.Same.size(v, u, 1))))) -> B.Same.size(v, u, 1):
  match a:
    case Inl{e}:
      K.ft(B.Same.size(v, u, 1), e)
    case Inr{Tuple{_, Tuple{_, s}}}:
      s

def near.size(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, n: So.Near(True{}, two, v, u)) -> B.Same.size(v, u, 1):
  (_, (a, _)) = n
  size.keep(v, u, a)

def near.pages(+keep: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, n: So.Near(keep, two, v, u)) -> B.Memory.pages(Unit, v, u):
  (_, (_, (_, ((p, _), _)))) = n
  p

def near.eight(+keep: Bool, +two: Nat, +m: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +h: B.Pages.near(m, v, 38, 2), n: So.Near(keep, two, v, u)) -> B.Pages.near(m, u, 38, 2):
  (_, (_, (_, ((_, p), (_, (_, (+ar, _))))))) = n
  Ne.count.near(m, v, u, 38, 2, Ne.whole.size(v, u, 2, ar), p, h)

def quiet.of(+two: Nat, +b: U32, +m: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +n2: U32, +f: Ac.Fits(two), +bm: Lo.Big(m), +st: S.Control.is(m, 0, 0), +s2: {W.Size(m, 2) == Some{n2} : Mu()}, +bv: Ne.Buffers(v, u), +h: Ne.Bond(two, b, False{}, False{}, m, v), +n: So.Near(False{}, two, v, u), +nr: B.Pages.near(m, v, 38, 2), g: Gc.Alt(B.Same.size(v, u, 1), Gw.Grown(v, u))) -> Begun(two, b, False{}, False{}, m, u):
  match g:
    case Inl{s}:
      Inl{Ne.bond.near(two, b, False{}, False{}, m, v, u, h, n, s)}
    case Inr{x}:
      Inr{(({==}, {==}), grown(two, b, m, v, u, n2, f, bm, st, s2, bv, h, n, near.eight(False{}, two, m, v, u, nr, n), x))}

def quiet(+two: Nat, +b: U32, +m: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +p: U32, +n2: U32, +f: Ac.Fits(two), +bm: Lo.Big(m), +pm: N.Pages.are(m, 1, p), +s2: {W.Size(m, 2) == Some{n2} : Mu()}, +ct: N.Counted(m), +st: S.Control.is(m, 0, 0), +h: Ne.Bond(two, b, False{}, False{}, m, v), +n: So.Near(False{}, two, v, u)) -> Begun(two, b, False{}, False{}, m, u):
  ((_, (+sd, +nr)), ((+bu, +sz), (_, +ow))) = h
  +bv = {Ne.near.buffers(False{}, two, v, u, b, Ne.own.base(two, b, False{}, False{}, v, ow), Ne.own.cap(two, b, False{}, False{}, v, ow), Ne.buffers.size(m, v, bu, sz), n) : Ne.Buffers(v, u)}
  quiet.of(two, b, m, v, u, n2, f, bm, st, s2, bv, h, n, nr, Gw.size.of(v, u, Ne.buffers.longer(v, u, bv), Gw.told.real(m, v, sz, Td.told.of(m, p, pm, ct), sd), near.pages(False{}, two, v, u, n)))

# LEMMA
def begin(keep: Bool, last: Bool, +two: Nat, +b: U32, +m: Mm.Buffers, +v: Mm.Buffers, +u: Mm.Buffers, +p: U32, +n2: U32, c: Calm(keep, last, m), +f: Ac.Fits(two), fr: Front(two, m, p, n2), +h: Ne.Bond(two, b, keep, last, m, v), +n: So.Near(keep, two, v, u)) -> Begun(two, b, keep, last, m, u):
  match keep last c fr:
    case True{} +l _ _:
      Inl{Ne.bond.near(two, b, True{}, l, m, v, u, h, n, near.size(two, v, u, n))}
    case False{} True{} c0 _:
      Empty.absurd(Begun(two, b, False{}, True{}, m, u), c0)
    case False{} False{} Tuple{+ct, +st} Tuple{+bm, Tuple{+pm, +s2}}:
      quiet(two, b, m, v, u, p, n2, f, bm, pm, s2, ct, st, h, n)
