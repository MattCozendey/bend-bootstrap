# The first work of a lane in an epoch gives it its memory
# ========================================================
#
# `first` of ./lanes_begin.bend says what the registers are after Fresh and Clean. Here: the piece of the lane was a note, and now the state has this lane with no cell in that piece (Has of ./lanes_enter.bend).
# Fresh writes 0 into the high halves of the two words that count, before the first and after the last watched frame, so they are numbers then: Top writes only their low halves.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/double.bend as D0
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../tuning.bend as Tune
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/operand.bend as O
import ../../Code/impl.bend as Cd
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/refs.bend as Rf
import ../../Link/proofs/cells.bend as Ce
import ../../Link/proofs/grow.bend as Gw
import ./lanes_apart.bend as Ap
import ./lanes_holds.bend as H
import ./lanes_pieces.bend as P
import ./lanes_words.bend as Lw
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_show.bend as Sh
import ./lanes_watch.bend as Wa
import ./lanes_jumps.bend as J
import ./lanes_enter.bend as E
import ./lanes_enter_again.bend as Ea
import ./lanes_clean.bend as Cl
import ./lanes_clean_code.bend as Cc
import ./lanes_fresh_code.bend as Fc
import ./lanes_begin.bend as Be
import ./lanes_topped.bend as Td2
import ./lanes_told.bend as Td
import ./lanes_atop.bend as At
import ./lanes_note_law.bend as Nl
import ./lanes_enter_counted.bend as Ec

def Lanes() -> Data:
  List<&2, S.Lane>

# The places
# ----------

def le.both(+a: Nat, +c: Nat, +b: Nat, h: Gc.Le(a, c)) -> Gc.Le(Nat.add(a, b), Nat.add(c, b)):
  Li.le([a, c, b], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}], Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}, (h, Unit{}), {==})

# LEMMA: the memory of the lane is in its piece
def inside(+y: Rt.Layout, +k: Nat, +h: Nat, +b: Nat, +j: Nat, +next: Nt.Wd, +ws: Gc.Le(S.Watch.words(), Rt.Layout.start(y)), +sh: Gc.Le(Rt.Layout.spare(y), h), +hj: Gc.Le(Nat.add(h, Rt.Layout.start(y)), j)) -> Ap.Within(S.Space.spans(y, Cl.Piece.space(y, k, h, b, j, next)), b, Nat.add(j, b)):
  +base = Cl.Piece.base(y, b)
  +old = Cl.Piece.old(y, h, b)
  +end = Nat.add(j, b)
  +lim = Nat.sub(old, Rt.Layout.spare(y))
  +wt = Cl.watch.start(Rt.Layout.start(y), b, ws)
  +bw = {(%Equal.sym(Nat, Nat.add(S.Watch.words(), Nat.sub(base, S.Watch.words())), base, K.le.sub(S.Watch.words(), base, wt)) : Gc.Le(_, base); K.le.refl(base)) : Gc.Le(Nat.add(S.Watch.words(), Nat.sub(base, S.Watch.words())), base)}
  +low = {Cl.le.cancel(S.Watch.words(), b, base, le.both(S.Watch.words(), Rt.Layout.start(y), b, ws)) : Gc.Le(b, Nat.sub(base, S.Watch.words()))}
  +bo = K.le.right(h, base)
  +so = K.le.trans(Rt.Layout.spare(y), h, old, sh, K.le.add(h, base))
  +oe = Cl.piece.end(h, Rt.Layout.start(y), b, j, hj)
  +nr = {K.le.sub(Rt.Layout.spare(y), old, so) : {Sh.Near(y, lim) == old : Nat}}
  +be = K.le.trans(base, old, end, bo, oe)
  +bb = K.le.right(Rt.Layout.start(y), b)
  %Equal.sym(Nat, Sh.Near(y, lim), old, nr) : Ap.Within([Sh.Watch(base), Sh.Sub(base, _), Sh.Sub(old, end)], b, end)
  ((low, K.le.trans(Nat.add(S.Watch.words(), Nat.sub(base, S.Watch.words())), base, end, bw, be)), ((bb, K.le.trans(Nat.add(Nat.sub(old, base), base), old, end, Sh.sub.end(base, old, bo), oe)),
    ((K.le.trans(b, base, old, bb, bo), Sh.sub.end(old, end, oe)), Unit{})))

def below.within(ps: H.Spots(), +lo: Nat, +hi: Nat, +a: Nat, +le: Gc.Le(hi, a), h: Ap.Within(ps, lo, hi)) -> S.Spots.below(ps, a):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+b, +n}, +rest} Tuple{Tuple{_, r}, t}:
      ((%K.add.comm(n, b) : Gc.Le(_, a); K.le.trans(Nat.add(n, b), hi, a, r, le)), below.within(rest, lo, hi, a, le, t))

def below.app(xs: H.Spots(), +ys: H.Spots(), +a: Nat, h: S.Spots.below(xs, a), g: S.Spots.below(ys, a)) -> S.Spots.below(Ap.app(xs, ys), a):
  match xs h:
    case Nil{} _:
      g
    case Con{Gc.Spot{_, _}, +rest} Tuple{e, t}:
      (e, below.app(rest, ys, a, t, g))

def below.right(xs: H.Spots(), +ys: H.Spots(), +a: Nat, h: S.Spots.below(Ap.app(xs, ys), a)) -> S.Spots.below(ys, a):
  match xs h:
    case Nil{} g:
      g
    case Con{Gc.Spot{_, _}, +rest} Tuple{_, t}:
      below.right(rest, ys, a, t)

def below.left(xs: H.Spots(), +ys: H.Spots(), +a: Nat, h: S.Spots.below(Ap.app(xs, ys), a)) -> S.Spots.below(xs, a):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{_, _}, +rest} Tuple{e, t}:
      (e, below.left(rest, ys, a, t))

def below.drop(xs: H.Spots(), +b: Nat, +j: Nat, +ys: H.Spots(), +a: Nat, h: S.Spots.below(Ap.app(xs, Con{Gc.Spot{b, j}, ys}), a)) -> S.Spots.below(Ap.app(xs, ys), a):
  match xs h:
    case Nil{} Tuple{_, t}:
      t
    case Con{Gc.Spot{_, _}, +rest} Tuple{e, t}:
      (e, below.drop(rest, b, j, ys, a, t))

def below.it(xs: H.Spots(), +b: Nat, +j: Nat, +ys: H.Spots(), +a: Nat, h: S.Spots.below(Ap.app(xs, Con{Gc.Spot{b, j}, ys}), a)) -> Gc.Le(Nat.add(j, b), a):
  match xs h:
    case Nil{} Tuple{e, _}:
      %K.add.comm(b, j) : Gc.Le(_, a)
      e
    case Con{Gc.Spot{_, _}, +rest} Tuple{_, t}:
      below.it(rest, b, j, ys, a, t)

def put.if(q: Bool, +y: Rt.Layout, +k: Nat, +l: Nat, +u: S.Space, +s: S.Space, +rest: Lanes(), +a: Nat, h: S.Spots.below(S.Space.spans(y, s), a), g: S.Spots.below(S.Space.spans(y, u), a), t: S.Spots.below(S.Spaces.spans(rest, y), a), i: S.Spots.below(S.Spaces.spans(P.Lanes.put(rest, l, s), y), a)) ->
  S.Spots.below(S.Spaces.spans(Bool.pick(Lanes(), q, Con{S.Lane{l, s}, rest}, Con{S.Lane{k, u}, P.Lanes.put(rest, l, s)}), y), a):
  match q:
    case True{}:
      below.app(S.Space.spans(y, s), S.Spaces.spans(rest, y), a, h, t)
    case False{}:
      below.app(S.Space.spans(y, u), S.Spaces.spans(P.Lanes.put(rest, l, s), y), a, g, i)

def below.put(ss: Lanes(), +y: Rt.Layout, +l: Nat, +s: S.Space, +a: Nat, +h: S.Spots.below(S.Space.spans(y, s), a), +g: S.Spots.below(S.Spaces.spans(ss, y), a)) -> S.Spots.below(S.Spaces.spans(P.Lanes.put(ss, l, s), y), a):
  match ss:
    case Nil{}:
      below.app(S.Space.spans(y, s), Nil{}, a, h, Unit{})
    case Con{S.Lane{+k, +u}, +rest}:
      +t = below.right(S.Space.spans(y, u), S.Spaces.spans(rest, y), a, g)
      put.if(Nat.is_eq(k, l), y, k, l, u, s, rest, a, h, below.left(S.Space.spans(y, u), S.Spaces.spans(rest, y), a, g), t, below.put(rest, y, l, s, a, h, t))

def late(+y: Rt.Layout, +shown: H.Spots(), +xs: H.Spots(), +b: Nat, +j: Nat, +ys: H.Spots(), +k: Nat, +l: Nat, u: S.Space, +s: S.Space, +rest: Lanes(), d: S.Cells.last(y, shown, Ap.app(xs, Con{Gc.Spot{b, j}, ys}), Con{S.Lane{1n+k, u}, rest})) ->
  S.Cells.last(y, shown, Ap.app(xs, ys), P.Lanes.put(Con{S.Lane{1n+k, u}, rest}, 1n+l, s)):
  match u d:
    case S.Space{+a, +c, +e, +o, +r, +i} Tuple{z, _}:
      K.zero.succ(S.Cells.last(y, shown, Ap.app(xs, ys), P.Lanes.put(Con{S.Lane{1n+k, S.Space{a, c, e, o, r, i}}, rest}, 1n+l, s)), k, Equal.sym(Nat, 1n+k, 0n, z))

# LEMMA: the first lane still has the end of the memory
def last(ss: Lanes(), +y: Rt.Layout, +shown: H.Spots(), +xs: H.Spots(), +b: Nat, +j: Nat, +ys: H.Spots(), +l: Nat, +s: S.Space, +w: Ap.Within(S.Space.spans(y, s), b, Nat.add(j, b)), d: S.Cells.last(y, shown, Ap.app(xs, Con{Gc.Spot{b, j}, ys}), ss)) ->
  S.Cells.last(y, shown, Ap.app(xs, ys), P.Lanes.put(ss, 1n+l, s)):
  match ss d:
    case Nil{} z:
      Empty.absurd(S.Cells.last(y, shown, Ap.app(xs, ys), [S.Lane{1n+l, s}]), z)
    case Con{S.Lane{0n, S.Space{_, _, _, +old, _, _}}, +rest} Tuple{z, Tuple{a, Tuple{+c, r}}}:
      (z, (a, (below.drop(xs, b, j, ys, old, c), below.put(rest, y, 1n+l, s, old, below.within(S.Space.spans(y, s), b, Nat.add(j, b), old, below.it(xs, b, j, ys, old, c), w), r))))
    case Con{S.Lane{1n+(+k), +u}, +rest} z:
      late(y, shown, xs, b, j, ys, k, l, u, s, rest, z)

def of.if(q: Bool, +k: Nat, +l: Nat, +s: S.Space, +u: S.Space, +rest: Lanes(), +e: {Nat.is_eq(k, l) == q : Bool}, i: Ap.Of(P.Lanes.put(rest, l, s), l, s)) -> Ap.Of(Bool.pick(Lanes(), q, Con{S.Lane{l, s}, rest}, Con{S.Lane{k, u}, P.Lanes.put(rest, l, s)}), l, s):
  match q:
    case True{}:
      %Equal.sym(Bool, Nat.is_eq(l, l), True{}, K.eq.refl(l)) : {Bool.pick(Maybe<&2, S.Space>, _, Some{s}, S.Spaces.of(rest, l)) == Some{s} : Maybe<&2, S.Space>}
      {==}
    case False{}:
      %Equal.sym(Bool, Nat.is_eq(k, l), False{}, e) : {Bool.pick(Maybe<&2, S.Space>, _, Some{u}, S.Spaces.of(P.Lanes.put(rest, l, s), l)) == Some{s} : Maybe<&2, S.Space>}
      i

# the lane has the memory that it got
def of(ss: Lanes(), +l: Nat, +s: S.Space) -> Ap.Of(P.Lanes.put(ss, l, s), l, s):
  match ss:
    case Nil{}:
      %Equal.sym(Bool, Nat.is_eq(l, l), True{}, K.eq.refl(l)) : {Bool.pick(Maybe<&2, S.Space>, _, Some{s}, None{}) == Some{s} : Maybe<&2, S.Space>}
      {==}
    case Con{S.Lane{+k, +u}, +rest}:
      of.if(Nat.is_eq(k, l), k, l, s, u, rest, {==}, of(rest, l, s))

# The two words
# -------------

def Page.words(+q: Nat) -> Nat:
  Q.times2(13n, q)

def zero.of(+m: H.Mem(), +k: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +v: Mm.Buffers, +q: Nat, +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +le: Gc.Le(1n+k, Page.words(q)), +t: St.There([St.Store{1, U32.add(Ls.At(k), 1), 0}], v), +ne: {U32.is_eq(Ls.At(k), U32.add(Ls.At(k), 1)) == False{} : Bool}, r: Lw.Has(n, ms, Nt.Wd.raw{Nil{}}, v, 1, k), h: Lw.Words(m, n, ms, v, 1, 0n)) ->
  Hp.Ex(Nat, x => Lw.Words(Nt.Wds.set(m, k, Nt.Wd.num{x}), n, ms, St.After([St.Store{1, U32.add(Ls.At(k), 1), 0}], v), 1, 0n)):
  (+lo, (+hi, (_, (+r1, _)))) = r
  +j = Ls.At(k)
  +i = U32.add(j, 1)
  +cs = {[St.Store{1, i, 0}] : St.Stores()}
  +x = U32.to_nat(lo)
  +ni = Q.eq.sym(j, i, False{}, ne)
  (x, Wa.put(m, k, n, ms, cs, v, q, Nt.Wd.num{x}, t, fq, pg, (({==}, Inr{{==}}), Unit{}), le,
    (lo, (0, ((%Na.from.to(lo) : Lw.Is(n, ms, Nt.Wd.num{x}, _, 0); Gw.num.is(Lw.Marked(n, ms), x, Na.to.fits(lo))),
      (Equal.trans(Maybe<&2, U32>, Me.Read(St.After(cs, v), 1, j), St.Get(cs, v, 1, j), Some{lo}, St.get(cs, v, 1, j, t), (%Equal.sym(Bool, U32.is_eq(i, j), False{}, ni) : {Bool.pick(Maybe<&2, U32>, Bool.and(True{}, _), Some{0}, Me.Read(v, 1, j)) == Some{lo} : Maybe<&2, U32>}; r1)),
        Equal.trans(Maybe<&2, U32>, Me.Read(St.After(cs, v), 1, i), St.Get(cs, v, 1, i), Some{0}, St.get(cs, v, 1, i, t), (%Equal.sym(Bool, U32.is_eq(i, i), True{}, Q.eq.same(i)) : {Bool.pick(Maybe<&2, U32>, Bool.and(True{}, _), Some{0}, Me.Read(v, 1, i)) == Some{0} : Maybe<&2, U32>}; {==})))))), h))

def Zeroed(+m: H.Mem(), +k: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +v: Mm.Buffers, +i: U32) -> Data:
  Hp.Ex(Nat, x => Lw.Words(Nt.Wds.set(m, k, Nt.Wd.num{x}), n, ms, St.After([St.Store{1, i, 0}], v), 1, 0n))

# LEMMA: a word whose high half gets 0 is a number
def zero(+m: H.Mem(), +k: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +v: Mm.Buffers, +q: Nat, +i: U32, +e: {i == U32.add(Ls.At(k), 1) : U32}, +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +le: Gc.Le(1n+k, Page.words(q)), h: Lw.Words(m, n, ms, v, 1, 0n)) -> Zeroed(m, k, n, ms, v, i):
  %Equal.sym(U32, i, U32.add(Ls.At(k), 1), e) : Zeroed(m, k, n, ms, v, _)
  zero.of(m, k, n, ms, v, q, fq, pg, le, (K.p2.snd(W.In(v, 1, Ls.At(k)), W.In(v, 1, U32.add(Ls.At(k), 1)), Rf.buf.in.slot(v, 1, q, k, pg, fq, le)), Unit{}), Ls.at.ne.next(k, Wa.fits31(k, q, fq, Wa.before(k, Page.words(q), le))), Wa.blank(n, ms, v, q, k, fq, pg, le), h)

# Fresh in the memory
# -------------------

# where the words that count are, when the piece starts at the word b
def Head(+b: Nat) -> Nat:
  64n+b

def base.at(+b: Nat, +f: {Nu.fits(Nms.n32(), Q.times2(3n, Nat.add(960n, Head(b)))) == True{} : Bool}) -> {O.Right(U32.add(Cd.Low8(b), G.Start.bytes()), 2n) == Gr.U(Nat.double(Nat.add(960n, Head(b)))) : U32}:
  +a = Nat.add(960n, Head(b))
  %Equal.sym(U32, U32.add(Cd.Low8(b), G.Start.bytes()), Cd.Low8(a), Ce.low8.add(b, U32.to_nat(1024))) : {O.Right(_, 2n) == Gr.U(Nat.double(a)) : U32}
  Equal.trans(U32, O.Right(Cd.Low8(a), 2n), Ls.At(a), Gr.U(Nat.double(a)), Rf.low8.right2(a, f), Ls.at.u(a))

def count.at(+b: Nat, +f: {Nu.fits(Nms.n32(), Q.times2(3n, Nat.add(960n, Head(b)))) == True{} : Bool}) -> {Fc.Count.place(Cd.Low8(b)) == U32.add(Ls.At(Head(b)), 1) : U32}:
  %Equal.sym(U32, O.Right(U32.add(Cd.Low8(b), G.Start.bytes()), 2n), Gr.U(Nat.double(Nat.add(960n, Head(b)))), base.at(b, f)) : {U32.sub(_, 1919) == U32.add(Ls.At(Head(b)), 1) : U32}
  %Equal.sym(U32, Ls.At(Head(b)), Gr.U(Nat.double(Head(b))), Ls.at.u(Head(b))) : {U32.sub(Gr.U(Nat.double(Nat.add(960n, Head(b)))), 1919) == U32.add(_, 1) : U32}
  Gr.eq([Head(b)], [], Gr.G.s{Gr.G.n{Li.E.d{Li.E.a{Li.E.k{960n}, Li.E.v{0n}}}}, Gr.G.k{1919}}, Gr.G.a{Gr.G.n{Li.E.d{Li.E.v{0n}}}, Gr.G.k{1}}, {==})

def bells.at(+b: Nat, +f: {Nu.fits(Nms.n32(), Q.times2(3n, Nat.add(960n, Head(b)))) == True{} : Bool}) -> {Fc.Bells.place(Cd.Low8(b)) == U32.add(Ls.At(Td2.Late(Head(b))), 1) : U32}:
  %Equal.sym(U32, O.Right(U32.add(Cd.Low8(b), G.Start.bytes()), 2n), Gr.U(Nat.double(Nat.add(960n, Head(b)))), base.at(b, f)) : {U32.sub(_, 1) == U32.add(Ls.At(Td2.Late(Head(b))), 1) : U32}
  %Equal.sym(U32, Ls.At(Td2.Late(Head(b))), Gr.U(Nat.double(Td2.Late(Head(b)))), Ls.at.u(Td2.Late(Head(b)))) : {U32.sub(Gr.U(Nat.double(Nat.add(960n, Head(b)))), 1) == U32.add(_, 1) : U32}
  Gr.eq([Head(b)], [], Gr.G.s{Gr.G.n{Li.E.d{Li.E.a{Li.E.k{960n}, Li.E.v{0n}}}}, Gr.G.k{1}}, Gr.G.a{Gr.G.n{Li.E.d{Li.E.a{Li.E.k{959n}, Li.E.v{0n}}}}, Gr.G.k{1}}, {==})

def low.fits(+a: Nat, +q: Nat, +fq: Wa.Fits16(q), +le: Gc.Le(a, Page.words(q))) -> {Nu.fits(Nms.n32(), Q.times2(3n, a)) == True{} : Bool}:
  D0.fits.times2(3n, Nms.n29(), a, Nu.fits.le(Nms.n29(), a, Page.words(q), le, D0.fits.times2(13n, Nms.n16(), q, fq)))

# the registers that come before the two words, and those after them
def Early(+lo: U32, +rel: U32, +e: U32) -> St.Stores():
  Con{St.Store{0, 54, U32.add(lo, G.Start.bytes())}, Con{St.Store{0, 40, U32.add(lo, G.Start.bytes())}, Fc.Marked(rel, e)}}

def Count1(+lo: U32) -> St.Stores():
  [St.Store{1, Fc.Count.place(lo), 0}]

def Bells1(+lo: U32) -> St.Stores():
  [St.Store{1, Fc.Bells.place(lo), 0}]

def Later(+lo: U32, +pc: U32) -> St.Stores():
  [St.Store{0, 28, U32.add(lo, O.Left(pc, 16n))}, St.Store{0, 50, U32.add(lo, U32.sub(G.Helper.old(), 512))}, St.Store{0, 42, U32.add(lo, G.Helper.old())}]

def Two(+m: H.Mem(), +b: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +u: Mm.Buffers) -> Data:
  Hp.Ex(Nat, x => Hp.Ex(Nat, z => Lw.Words(Td2.Mem(m, Head(b), x, z), n, ms, u, 1, 0n)))

def two.last(+m: H.Mem(), +b: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +v3: Mm.Buffers, +cs: St.Stores(), +x: Nat, +t: St.There(cs, v3), +o: {Ea.Off(cs, 1) == True{} : Bool}, h: Hp.Ex(Nat, z => Lw.Words(Nt.Wds.set(Nt.Wds.set(m, Head(b), Nt.Wd.num{x}), Td2.Late(Head(b)), Nt.Wd.num{z}), n, ms, v3, 1, 0n))) -> Two(m, b, n, ms, St.After(cs, v3)):
  (+z, w) = h
  (x, (z, Ea.words(Td2.Mem(m, Head(b), x, z), Lw.Marked(n, ms), cs, v3, 1, 0n, t, o, w)))

def two.mid(+m: H.Mem(), +b: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +v1: Mm.Buffers, +pc: U32, +q: Nat, +fq: Wa.Fits16(q), +pg: Wa.Pages(v1, q), +le: Td2.Long(Head(b), q), +ct: St.There(Count1(Cd.Low8(b)), v1), +t: St.There(Later(Cd.Low8(b), pc), St.After(Bells1(Cd.Low8(b)), St.After(Count1(Cd.Low8(b)), v1))), h: Zeroed(m, Head(b), n, ms, v1, Fc.Count.place(Cd.Low8(b)))) ->
  Two(m, b, n, ms, St.After(Later(Cd.Low8(b), pc), St.After(Bells1(Cd.Low8(b)), St.After(Count1(Cd.Low8(b)), v1)))):
  (+x, w) = h
  +lo = Cd.Low8(b)
  +v2 = St.After(Count1(lo), v1)
  +f = {low.fits(Nat.add(960n, Head(b)), q, fq, le) : {Nu.fits(Nms.n32(), Q.times2(3n, Nat.add(960n, Head(b)))) == True{} : Bool}}
  two.last(m, b, n, ms, St.After(Bells1(lo), v2), Later(lo, pc), x, t, {==},
    zero(Nt.Wds.set(m, Head(b), Nt.Wd.num{x}), Td2.Late(Head(b)), n, ms, v2, q, Fc.Bells.place(lo), bells.at(b, f), fq, Td.pages(Count1(lo), v1, q, ct, pg), le, w))

# LEMMA: after Fresh the two words are numbers, and all others are as before
def fresh(+m: H.Mem(), +b: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +bs: Mm.Buffers, +pc: U32, +rel: U32, +e: U32, +q: Nat, +fq: Wa.Fits16(q), +pg: Wa.Pages(bs, q), +le: Td2.Long(Head(b), q), t: St.There(Fc.Freshed(Cd.Low8(b), pc, rel, e), bs), h: Lw.Words(m, n, ms, bs, 1, 0n)) ->
  Two(m, b, n, ms, Be.Placed(b, pc, rel, e, bs)):
  (+d1, (+d2, (+d3, (+bl, (+ct, (+a1, (+a2, (+a3, _)))))))) = t
  +lo = Cd.Low8(b)
  +c1 = Early(lo, rel, e)
  +t1 = {(a1, (a2, (a3, Unit{}))) : St.There(c1, bs)}
  +v1 = St.After(c1, bs)
  +c2 = {Con{St.Store{1, Fc.Count.place(lo), 0}, c1} : St.Stores()}
  +c3 = {Con{St.Store{1, Fc.Bells.place(lo), 0}, c2} : St.Stores()}
  +t3 = {(bl, (ct, t1)) : St.There(c3, bs)}
  +p1 = Td.pages(c1, bs, q, t1, pg)
  +f = {low.fits(Nat.add(960n, Head(b)), q, fq, le) : {Nu.fits(Nms.n32(), Q.times2(3n, Nat.add(960n, Head(b)))) == True{} : Bool}}
  two.mid(m, b, n, ms, v1, pc, q, fq, p1, le, (St.after.in(c1, bs, 1, Fc.Count.place(lo), t1, ct), Unit{}), (St.after.in(c3, bs, 0, 28, t3, d1), (St.after.in(c3, bs, 0, 50, t3, d2), (St.after.in(c3, bs, 0, 42, t3, d3), Unit{}))),
    zero(m, Head(b), n, ms, v1, q, Fc.Count.place(lo), count.at(b, f), fq, p1, Td2.long.low(Head(b), q, le), Ea.words(m, Lw.Marked(n, ms), c1, bs, 1, 0n, t1, {==}, h)))

# The lane
# --------

# the memory that the lane 1 + l gets: a piece of j words from the word b on, with a nursery of h words
def Mine(+k: Nat, +h: Nat, +b: Nat, +j: Nat, +next: Nt.Wd) -> S.Space:
  Cl.Piece.space(Tune.layout(), k, h, b, j, next)

# the cells after it. x, z: what the two words count
def Got(+m: H.Mem(), +shown: H.Spots(), +xs: H.Spots(), +ys: H.Spots(), +ss: Lanes(), +l: Nat, +b: Nat, +s: S.Space, +x: Nat, +z: Nat) -> S.Cells:
  S.Cells{Td2.Mem(m, Head(b), x, z), shown, Ap.app(xs, ys), P.Lanes.put(ss, 1n+l, s)}

def Out(+n: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +shown: H.Spots(), +xs: H.Spots(), +ys: H.Spots(), +ss: Lanes(), +l: Nat, +b: Nat, +s: S.Space, +u: Mm.Buffers) -> Data:
  Hp.Ex(Nat, x => Hp.Ex(Nat, z => Gc.And(Ec.Numbers(Td2.Mem(m, Head(b), x, z), s), E.Has(n, ms, 1n+l, Got(m, shown, xs, ys, ss, l, b, s, x, z), s, u))))

def out(+n: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +shown: H.Spots(), +xs: H.Spots(), +ys: H.Spots(), +ss: Lanes(), +l: Nat, +b: Nat, +s: S.Space, +cs: St.Stores(), +v: Mm.Buffers, +t: St.There(cs, v), +o: {Ea.Off(cs, 1) == True{} : Bool}, +f: S.Cells.fine(Tune.layout(), S.Cells{m, shown, Ap.app(xs, ys), P.Lanes.put(ss, 1n+l, s)}),
  r: J.Reaches(St.After(cs, v), S.Space.watch(s, 958n)), a: S.Space.at(n, St.After(cs, v), s), +y: {S.Space.lay(s) == S.Lay{Nil{}, Nil{}} : S.Lay}, nu: @+x: Nat -> @+z: Nat -> Ec.Numbers(Td2.Mem(m, Head(b), x, z), s), h: Two(m, b, n, ms, v)) -> Out(n, ms, m, shown, xs, ys, ss, l, b, s, St.After(cs, v)):
  (+x, (+z, w)) = h
  (x, (z, (nu(x)(z), ((f, (of(ss, 1n+l, s), r)), (y, (a, Ea.words(Td2.Mem(m, Head(b), x, z), Lw.Marked(n, ms), cs, v, 1, 0n, t, o, w)))))))

def numbers(+m: H.Mem(), +k: Nat, +h: Nat, +b: Nat, +j: Nat, +next: Nt.Wd, +x: Nat, +z: Nat) -> Ec.Numbers(Td2.Mem(m, Head(b), x, z), Mine(k, h, b, j, next)):
  %Equal.sym(Nat, Nat.sub(Nl.Spot(Head(b), 0n), 1n), Head(b), At.spot.count(Head(b))) : Hp.Ex(Nat, i => Hp.Ex(Nat, y => Gc.And({Nt.Mem.get(Td2.Mem(m, Head(b), x, z), _) == Nt.Wd.num{i} : Nt.Wd}, {Nt.Mem.get(Td2.Mem(m, Head(b), x, z), Nl.Spot(Head(b), 958n)) == Nt.Wd.num{y} : Nt.Wd})))
  %Equal.sym(Nat, Nl.Spot(Head(b), 958n), Td2.Late(Head(b)), At.spot.late(Head(b))) : Hp.Ex(Nat, i => Hp.Ex(Nat, y => Gc.And({Nt.Mem.get(Td2.Mem(m, Head(b), x, z), Head(b)) == Nt.Wd.num{i} : Nt.Wd}, {Nt.Mem.get(Td2.Mem(m, Head(b), x, z), _) == Nt.Wd.num{y} : Nt.Wd})))
  (x, (z, Td2.found(m, Head(b), x, z)))

def pages.two(+cs: St.Stores(), +v: Mm.Buffers, +q: Nat, +t: St.There(cs, v), +fq: Wa.Fits16(q), +pg: Wa.Pages(v, q), +a: Nat, le: Gc.Le(1n+a, Page.words(q))) -> J.Reaches(St.After(cs, v), a):
  (q, (fq, (Td.pages(cs, v, q, t, pg), le)))

def last.of(+m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), h: S.Cells.fine(Tune.layout(), S.Cells{m, shown, notes, ss})) -> S.Cells.last(Tune.layout(), shown, notes, ss):
  (_, (a, _)) = h
  a

# LEMMA: a lane whose piece was a note has it after Fresh and Clean. a: what `first` gives. q: the pages of the memory
def first(+n: Lr.Nums, +ms: Lw.Marks(), +m: H.Mem(), +shown: H.Spots(), +xs: H.Spots(), +ys: H.Spots(), +ss: Lanes(), +l: Nat, +k: Nat, +h: Nat, +b: Nat, +j: Nat, +d: Nat, +next: Nt.Wd, +pc: U32, +rel: U32, +e: U32, +bs: Mm.Buffers, +q: Nat, +fq: Wa.Fits16(q), +pg: Wa.Pages(bs, q), +le: Td2.Long(Head(b), q),
  +t: St.There(Fc.Freshed(Cd.Low8(b), pc, rel, e), bs), +u: St.There(Be.Cleaned(Nat.add(Rt.Layout.start(Tune.layout()), b), Nat.add(d, b), Nat.add(Nat.add(h, Rt.Layout.start(Tune.layout())), b), rel), Be.Placed(b, pc, rel, e, bs)),
  +fine: S.Cells.fine(Tune.layout(), S.Cells{m, shown, Ap.app(xs, Con{Gc.Spot{b, j}, ys}), ss}), +sh: Gc.Le(Rt.Layout.spare(Tune.layout()), h), +hj: Gc.Le(Nat.add(h, Rt.Layout.start(Tune.layout())), j), w: Lw.Words(m, n, ms, bs, 1, 0n),
  a: S.Space.at(n, Be.Begun(Tune.layout(), h, d, b, pc, rel, e, bs), Mine(k, h, b, j, next))) -> Out(n, ms, m, shown, xs, ys, ss, l, b, Mine(k, h, b, j, next), Be.Begun(Tune.layout(), h, d, b, pc, rel, e, bs)):
  +y = Tune.layout()
  +s = Mine(k, h, b, j, next)
  +v = Be.Placed(b, pc, rel, e, bs)
  +cs = Be.Cleaned(Nat.add(Rt.Layout.start(y), b), Nat.add(d, b), Nat.add(Nat.add(h, Rt.Layout.start(y)), b), rel)
  +la = {last(ss, y, shown, xs, b, j, ys, l, s, inside(y, k, h, b, j, next, {==}, sh, hj), last.of(m, shown, Ap.app(xs, Con{Gc.Spot{b, j}, ys}), ss, fine)) : S.Cells.last(y, shown, Ap.app(xs, ys), P.Lanes.put(ss, 1n+l, s))}
  out(n, ms, m, shown, xs, ys, ss, l, b, s, cs, v, u, {==}, Cl.fresh.fine(y, k, m, shown, xs, ys, ss, 1n+l, h, b, j, next, fine, {==}, sh, hj, la),
    pages.two(cs, v, q, u, fq, Td.pages(Fc.Freshed(Cd.Low8(b), pc, rel, e), bs, q, t, pg), S.Space.watch(s, 958n), (%Equal.sym(Nat, S.Space.watch(s, 958n), Td2.Late(Head(b)), At.spot.late(Head(b))) : Gc.Le(1n+_, Page.words(q)); le)), a, {==}, x => z => numbers(m, k, h, b, j, next, x, z),
    fresh(m, b, n, ms, bs, pc, rel, e, q, fq, pg, le, t, w))
