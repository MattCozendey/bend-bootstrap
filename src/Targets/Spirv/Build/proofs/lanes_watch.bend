# The watched frames of a lane
# ============================
#
# A lane writes pointers to its forks in words that no cell has (S.Space.watch). So all that it holds stays.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/double.bend as D
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_keep.bend as Kp
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/writes.bend as W
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/frames.bend as Fr
import ../../Link/proofs/refs.bend as Rf
import ../../Link/proofs/turn.bend as Tu
import ../../Machine/proofs/floats/numbers.bend as Fn
import ./lanes_state.bend as S
import ./lanes_holds.bend as H
import ./lanes_apart.bend as A
import ./lanes_jumps.bend as J
import ./lanes_steps.bend as T

# Where they are
# --------------

# the place of the watched frames of s
def Area(s: S.Space) -> H.Spots():
  match s:
    case S.Space{_, _, +base, _, _, _}:
      [Gc.Spot{Nat.sub(base, S.Watch.words()), S.Watch.words()}]

def fst(-A: Data, -B: Data, h: Gc.And(A, B)) -> A:
  (a, _) = h
  a

def snd(-A: Data, -B: Data, h: Gc.And(A, B)) -> B:
  (_, b) = h
  b

def Apart.spans(+y: Rt.Layout, +s: S.Space) -> Data:
  S.Yes(S.Spots.are_apart(S.Space.spans(y, s)))

# the first lane of the list, or one of the rest
def pick(-P: S.Space -> Data, b: Bool, +rest: List<&2, S.Lane>, +l: Nat, +s0: S.Space, +s: S.Space, e: A.Next(rest, l, s0, s, b), a: P(s0), ih: A.Of(rest, l, s) -> P(s)) -> P(s):
  match b:
    case True{}:
      %K.some.inj(S.Space, s0, s, e) : P(_)
      a
    case False{}:
      ih(e)

def left.miss(xs: H.Spots(), +ys: H.Spots(), +a: Gc.Spot, +h: S.Yes(S.Spots.miss(A.app(xs, ys), a))) -> S.Yes(S.Spots.miss(xs, a)):
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      K.and.i(S.Spot.is_apart(a, x), S.Spots.miss(rest, a), K.and.l(S.Spot.is_apart(a, x), S.Spots.miss(A.app(rest, ys), a), h), left.miss(rest, ys, a, K.and.r(S.Spot.is_apart(a, x), S.Spots.miss(A.app(rest, ys), a), h)))

def left.are(xs: H.Spots(), +ys: H.Spots(), +h: S.Yes(S.Spots.are_apart(A.app(xs, ys)))) -> S.Yes(S.Spots.are_apart(xs)):
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      K.and.i(S.Spots.miss(rest, x), S.Spots.are_apart(rest), left.miss(rest, ys, x, K.and.l(S.Spots.miss(A.app(rest, ys), x), S.Spots.are_apart(A.app(rest, ys)), h)), left.are(rest, ys, K.and.r(S.Spots.miss(A.app(rest, ys), x), S.Spots.are_apart(A.app(rest, ys)), h)))

# the three places of one lane are apart from each other
def own(ss: List<&2, S.Lane>, +y: Rt.Layout, +l: Nat, +s: S.Space, e: A.Of(ss, l, s), +h: S.Yes(S.Spots.are_apart(S.Spaces.spans(ss, y)))) -> Apart.spans(y, s):
  match ss:
    case Nil{}:
      K.none.some(S.Space, Apart.spans(y, s), s, e)
    case Con{S.Lane{+k, +s0}, +rest}:
      pick(x => Apart.spans(y, x), Nat.is_eq(k, l), rest, l, s0, s, e, left.are(S.Space.spans(y, s0), S.Spaces.spans(rest, y), h),
        e0 => own(rest, y, l, s, e0, fst(S.Yes(S.Spots.are_apart(S.Spaces.spans(rest, y))), A.Apart(S.Space.spans(y, s0), S.Spaces.spans(rest, y)), A.are.app(S.Space.spans(y, s0), S.Spaces.spans(rest, y), h))))

# the other two places of a lane
def Room(+y: Rt.Layout, s: S.Space) -> H.Spots():
  match s:
    case S.Space{+start, +lim, +base, +old, r, _}:
      [Gc.Spot{start, Nat.sub(Nat.add(Rt.Layout.spare(y), lim), start)}, Gc.Spot{old, Nat.sub(Gc.Regs.end(r), old)}]

def room(+y: Rt.Layout, s: S.Space, +h: Apart.spans(y, s)) -> A.Apart(Room(y, s), Area(s)):
  match s h:
    case S.Space{+start, +lim, +base, +old, +r, +c} h0:
      +ls = Room(y, S.Space{start, lim, base, old, r, c})
      +a = Nat.sub(base, S.Watch.words())
      A.apart.sym([Gc.Spot{a, S.Watch.words()}], ls, (A.miss.apart(ls, a, S.Watch.words(), K.and.l(S.Spots.miss(ls, Gc.Spot{a, S.Watch.words()}), S.Spots.are_apart(ls), h0)), Unit{}))

def cells(+y: Rt.Layout, s: S.Space, fit: S.Space.fit(y, s), h: A.Apart(Room(y, s), Area(s))) -> Gc.And(A.Apart(A.Lay.new(S.Space.lay(s)), Area(s)), A.Apart(A.Lay.old(S.Space.lay(s)), Area(s))):
  match s fit h:
    case S.Space{+start, +lim, +base, +old, +r, +c} fit0 Tuple{a, Tuple{b, _}}:
      +s0 = {S.Space{start, lim, base, old, r, c} : S.Space}
      +i = A.inside(y, s0, fit0)
      +N = {A.Lay.new(c) : H.Spots()}
      +O = {A.Lay.old(c) : H.Spots()}
      (A.apart.within(N, start, A.Space.near(y, s0), Nat.sub(A.Space.near(y, s0), start), Area(s0), A.end.up(start, A.Space.near(y, s0)), a, fst(A.Within(N, start, A.Space.near(y, s0)), A.Within(O, old, A.Space.end(s0)), i)),
        A.apart.within(O, old, A.Space.end(s0), Nat.sub(A.Space.end(s0), old), Area(s0), A.end.up(old, A.Space.end(s0)), b, snd(A.Within(N, start, A.Space.near(y, s0)), A.Within(O, old, A.Space.end(s0)), i)))

# what is apart from all places of a lane is apart from its watched frames
def first(+y: Rt.Layout, +ps: H.Spots(), s: S.Space, h: A.Apart(ps, S.Space.spans(y, s))) -> A.Apart(ps, Area(s)):
  match s h:
    case S.Space{+start, +lim, +base, +old, +r, +c} h0:
      +s0 = {S.Space{start, lim, base, old, r, c} : S.Space}
      fst(A.Apart(ps, Area(s0)), A.Apart(ps, Room(y, s0)), A.apart.right(ps, Area(s0), Room(y, s0), h0))

def fits(ss: List<&2, S.Lane>, +y: Rt.Layout, +l: Nat, +s: S.Space, e: A.Of(ss, l, s), h: S.Spaces.fit(ss, y)) -> S.Space.fit(y, s):
  match ss h:
    case Nil{} _:
      K.none.some(S.Space, S.Space.fit(y, s), s, e)
    case Con{S.Lane{+k, +s0}, +rest} Tuple{a, b}:
      pick(x => S.Space.fit(y, x), Nat.is_eq(k, l), rest, l, s0, s, e, a, e0 => fits(rest, y, l, s, e0, b))

# the place is behind the word 4 of the memory, where the arrays and the bottom frame are
def behind(+y: Rt.Layout, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +l: Nat, +s: S.Space, e: A.Of(ss, l, s), fine: S.Cells.fine(y, S.Cells{m, shown, notes, ss})) -> Hp.Spots.apart(Area(s), 0n, 4n):
  +all = S.Spaces.spans(ss, y)
  +a = A.places.low(y, m, shown, notes, ss, fine)
  +b = snd(Hp.Spots.apart(shown, 0n, 4n), Hp.Spots.apart(A.app(notes, all), 0n, 4n), A.apart.app(shown, A.app(notes, all), 0n, 4n, a))
  +c = snd(Hp.Spots.apart(notes, 0n, 4n), Hp.Spots.apart(all, 0n, 4n), A.apart.app(notes, all, 0n, 4n, b))
  fst(Hp.Spots.apart(Area(s), 0n, 4n), Unit, first(y, [Gc.Spot{0n, 4n}], s, A.spans.of(ss, y, l, s, [Gc.Spot{0n, 4n}], e, (c, Unit{}))))

# LEMMA: what the lane writes at its watched frames changes no word that it holds
def keeps(+y: Rt.Layout, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +l: Nat, +s: S.Space, +e: A.Of(ss, l, s), +fine: S.Cells.fine(y, S.Cells{m, shown, notes, ss}), +vs: List<&2, S.Put>, +g: S.Puts.in(vs, Area(s))) ->
  H.Keeps(m, S.Space.lay(s), shown, S.Puts.on(vs, m), S.Space.lay(s), shown):
  +all = S.Spaces.spans(ss, y)
  +are = A.places.are(y, m, shown, notes, ss, fine)
  +r = A.are.app(shown, A.app(notes, all), are)
  +q = A.are.app(notes, all, fst(S.Yes(S.Spots.are_apart(A.app(notes, all))), A.Apart(shown, A.app(notes, all)), r))
  +ba = snd(A.Apart(shown, notes), A.Apart(shown, all), A.apart.right(shown, notes, all, snd(S.Yes(S.Spots.are_apart(A.app(notes, all))), A.Apart(shown, A.app(notes, all)), r)))
  A.keeps.of(m, S.Space.lay(s), shown, shown, Area(s),
    cells(y, s, fits(ss, y, l, s, e, fst(S.Spaces.fit(ss, y), Gc.And(S.Cells.last(y, shown, notes, ss), S.Yes(S.Spots.are_apart(Con{S.Low.words(), A.app(shown, A.app(notes, all))}))), fine)), room(y, s, own(ss, y, l, s, e, fst(S.Yes(S.Spots.are_apart(all)), A.Apart(notes, all), q)))),
    first(y, shown, s, A.spans.of(ss, y, l, s, shown, e, ba)), A.one.within(0n, 4n, 4n, Rt.Bottom.frame(), 2n, Area(s), {==}, {==}, {==}, behind(y, m, shown, notes, ss, l, s, e, fine)), Kp.more.refl(shown), vs, g)

# The words of the memory
# -----------------------
# The buffer of the cells has q pages: P words of 64 bits.

def Pages(+v: Mm.Buffers, +q: Nat) -> Data:
  {W.Size(v, 1) == Some{U32.mul(U32.from_nat(q), 16384)} : Maybe<&2, U32>}

def Fits16(+q: Nat) -> Data:
  {N.fits(Nu.n16(), q) == True{} : Bool}

def here(ws: H.Mem(), k: Nat, +n: Lr.Nums, +v: Mm.Buffers, +i: Nat, h: Ls.Words(ws, n, v, 1, i), le: Gc.Le(1n+k, Nv.Wds.length(ws))) -> J.Read.some(v, 1, Ls.At(Nat.add(k, i))):
  match ws k h:
    case Nil{} k0 _:
      K.ff(J.Read.some(v, 1, Ls.At(Nat.add(k0, i))), le)
    case Con{_, _} 0n Tuple{Tuple{+lo, Tuple{_, Tuple{_, Tuple{r, _}}}}, _}:
      (lo, r)
    case Con{_, +rest} 1n++j Tuple{_, more}:
      %K.add.succ(j, i) : J.Read.some(v, 1, Ls.At(_))
      here(rest, j, n, v, 1n+i, more, le)

def past(+p: Nat, +v: Mm.Buffers, +f: {N.fits(Nu.n32(), Nat.double(p)) == True{} : Bool}, +e: {W.Size(v, 1) == Some{Gr.U(Nat.double(p))} : Maybe<&2, U32>}, h: W.In(v, 1, Ls.At(p))) -> {False{} == True{} : Bool}:
  (+z, (+a, +b)) = h
  %Fn.lt.no(Nat.double(p), Nat.double(p), f, f, K.le.refl(Nat.double(p))) : {_ == True{} : Bool}
  %Ls.at.u(p) : {U32.is_lt(_, Gr.U(Nat.double(p))) == True{} : Bool}
  %K.some.inj(U32, z, Gr.U(Nat.double(p)), Equal.trans(Maybe<&2, U32>, Some{z}, W.Size(v, 1), Some{Gr.U(Nat.double(p))}, Equal.sym(Maybe<&2, U32>, W.Size(v, 1), Some{z}, a), e)) : {U32.is_lt(Ls.At(p), _) == True{} : Bool}
  K.and.r(U32.is_lt(Ls.At(p), 1073741824), U32.is_lt(Ls.At(p), z), b)

def long.if(+ws: H.Mem(), +n: Lr.Nums, +v: Mm.Buffers, +p: Nat, +f: {N.fits(Nu.n32(), Nat.double(p)) == True{} : Bool}, +e: {W.Size(v, 1) == Some{Gr.U(Nat.double(p))} : Maybe<&2, U32>}, h: Ls.Words(ws, n, v, 1, 0n), o: Gc.Alt(Gc.Le(Nv.Wds.length(ws), p), Gc.Le(1n+p, Nv.Wds.length(ws)))) -> Gc.Le(Nv.Wds.length(ws), p):
  match o:
    case Inl{a}:
      a
    case Inr{b}:
      K.ff(Gc.Le(Nv.Wds.length(ws), p), past(p, v, f, e, T.in.some(v, 1, Ls.At(p), (%K.add.zero(p) : J.Read.some(v, 1, Ls.At(_)); here(ws, p, n, v, 0n, h, b)))))

# LEMMA: the memory is not longer than its buffer
def long(+ws: H.Mem(), +n: Lr.Nums, +v: Mm.Buffers, +q: Nat, +fq: Fits16(q), +e: Pages(v, q), h: Ls.Words(ws, n, v, 1, 0n)) -> Gc.Le(Nv.Wds.length(ws), Q.times2(13n, q)):
  +p = Q.times2(13n, q)
  +f30 = D.fits.times2(14n, Nu.n16(), q, fq)
  long.if(ws, n, v, p, (%Equal.sym(Nat, Nat.double(p), Q.times2(14n, q), Q.times2.out(13n, q)) : {N.fits(Nu.n32(), _) == True{} : Bool}; Fn.small(Nu.n30(), Q.times2(14n, q), {==}, f30)),
    (%Equal.sym(Nat, Nat.double(p), Q.times2(14n, q), Q.times2.out(13n, q)) : {W.Size(v, 1) == Some{Gr.U(_)} : Maybe<&2, U32>};
      Equal.trans(Maybe<&2, U32>, W.Size(v, 1), Some{U32.mul(U32.from_nat(q), 16384)}, Some{Gr.U(Q.times2(14n, q))}, e, Equal.cong(U32, Maybe<&2, U32>, x => Some{x}, U32.mul(U32.from_nat(q), 16384), Gr.U(Q.times2(14n, q)), Fr.u32.mul.page(q, fq)))),
    h, M.le.or(Nv.Wds.length(ws), p))

def fits31(+a: Nat, +q: Nat, fq: Fits16(q), le: Gc.Le(a, Q.times2(13n, q))) -> {N.fits(Nu.n31(), a) == True{} : Bool}:
  N.fits.le(Nu.n31(), a, Q.times2(13n, q), le, N.fits.more(Nu.n29(), 2n, Q.times2(13n, q), D.fits.times2(13n, Nu.n16(), q, fq)))

def zero.in(+a: Nat, +f: {N.fits(Nu.n31(), a) == True{} : Bool}) -> {N.fits(Nu.n31(), Nat.add(a, 0n)) == True{} : Bool}:
  %Equal.sym(Nat, Nat.add(a, 0n), a, K.add.zero(a)) : {N.fits(Nu.n31(), _) == True{} : Bool}
  f

def before(+k: Nat, +p: Nat, h: Gc.Le(1n+k, p)) -> Gc.Le(k, p):
  K.le.trans(k, 1n+k, p, K.le.succ(k, k, K.le.refl(k)), h)

# LEMMA: two words of 32 bits are written, which are the word w
def both(+ws: H.Mem(), +k: Nat, +n: Lr.Nums, +v: Mm.Buffers, +u: Mm.Buffers, +q: Nat, +w: Nt.Wd, +l: U32, +h: U32, +fq: Fits16(q), +e: Pages(v, q), +le: Gc.Le(1n+k, Q.times2(13n, q)), +p: W.Put(v, 1, Ls.At(k), l, h, u), r: Lr.Is(n, w, l, h), +x: Ls.Words(ws, n, v, 1, 0n)) ->
  Ls.Words(Nt.Wds.set(ws, k, w), n, u, 1, 0n):
  Rf.words.put.set(ws, k, v, 1, q, l, h, u, n, w, 0n, (%Equal.sym(Nat, Nat.add(k, 0n), k, K.add.zero(k)) : W.Put(v, 1, Ls.At(_), l, h, u); p),
    Equal.trans(Maybe<&2, U32>, W.Size(u, 1), W.Size(v, 1), Some{U32.mul(U32.from_nat(q), 16384)}, W.puts.size(v, 1, Ls.At(k), l, h, u, 1, p), e), fq,
    (%Equal.sym(Nat, Nat.add(k, 0n), k, K.add.zero(k)) : Li.Le(1n+_, Q.times2(13n, q)); le), zero.in(Nv.Wds.length(ws), fits31(Nv.Wds.length(ws), q, fq, long(ws, n, v, q, fq, e, x))), r, x)

def low.of(+ws: H.Mem(), +k: Nat, +n: Lr.Nums, +v: Mm.Buffers, +u: Mm.Buffers, +q: Nat, +l: U32, +fq: Fits16(q), +e: Pages(v, q), +le: Gc.Le(1n+k, Q.times2(13n, q)), +p: {Me.Write(v, 1, Ls.At(k), l) == Some{u} : Maybe<&2, Mm.Buffers>}, +x: Ls.Words(ws, n, v, 1, 0n),
  g: Ls.Has(n, Nt.Wd.raw{Nil{}}, v, 1, k)) -> Ls.Words(Nt.Wds.set(ws, k, Nt.Wd.raw{Nil{}}), n, u, 1, 0n):
  (_, (+h, (_, (_, +r)))) = g
  +z = K.add.zero(k)
  +zk = Equal.sym(Nat, Nat.add(k, 0n), k, z)
  Tu.words.write1.set.go(ws, k, v, 1, q, l, h, u, n, Nt.Wd.raw{Nil{}}, 0n, (%zk : Tu.Wrote(v, 1, Ls.At(_), l, u); p), (%zk : {Me.Read(v, 1, U32.add(Ls.At(_), 1)) == Some{h} : Maybe<&2, U32>}; r),
    Equal.trans(Maybe<&2, U32>, W.Size(u, 1), W.Size(v, 1), Some{U32.mul(U32.from_nat(q), 16384)}, W.size(v, 1, Ls.At(k), l, u, 1, p), e), fq, fits31(Q.times2(13n, q), q, fq, K.le.refl(Q.times2(13n, q))),
    zero.in(k, fits31(k, q, fq, before(k, Q.times2(13n, q), le))), (%zk : Li.Le(1n+_, Q.times2(13n, q)); le), zero.in(Nv.Wds.length(ws), fits31(Nv.Wds.length(ws), q, fq, long(ws, n, v, q, fq, e, x))), Unit{}, x)

# LEMMA: the low half of a word is written, and nobody asks what the word is
def low(+ws: H.Mem(), +k: Nat, +n: Lr.Nums, +v: Mm.Buffers, +u: Mm.Buffers, +q: Nat, +l: U32, +fq: Fits16(q), +e: Pages(v, q), +le: Gc.Le(1n+k, Q.times2(13n, q)), +p: {Me.Write(v, 1, Ls.At(k), l) == Some{u} : Maybe<&2, Mm.Buffers>}, +x: Ls.Words(ws, n, v, 1, 0n)) ->
  Ls.Words(Nt.Wds.set(ws, k, Nt.Wd.raw{Nil{}}), n, u, 1, 0n):
  low.of(ws, k, n, v, u, q, l, fq, e, le, p, x, Rf.raw.nil.in(n, v, 1, k, Rf.buf.in.slot(v, 1, q, k, e, fq, le)))

# The watched frames in the memory
# --------------------------------

# no write is to the word b
def Miss(vs: List<&2, S.Put>, +b: Nat) -> Data:
  match vs:
    case Nil{}:
      Unit
    case Con{S.Put{a, _}, rest}:
      Gc.And({Nat.is_eq(a, b) == False{} : Bool}, Miss(rest, b))

# nor to one of the n words from a on
def Misses(n: Nat, +vs: List<&2, S.Put>, +a: Nat) -> Data:
  match n:
    case 0n:
      Unit
    case 1n+p:
      Gc.And(Miss(vs, a), Misses(p, vs, 1n+a))

def get.other(vs: List<&2, S.Put>, +m: H.Mem(), +b: Nat, h: Miss(vs, b)) -> {Nt.Mem.get(S.Puts.on(vs, m), b) == Nt.Mem.get(m, b) : Nt.Wd}:
  match vs h:
    case Nil{} _:
      {==}
    case Con{S.Put{+a, +w}, +rest} Tuple{ne, more}:
      Equal.trans(Nt.Wd, Nt.Mem.get(S.Puts.on(rest, Nt.Wds.set(m, a, w)), b), Nt.Mem.get(Nt.Wds.set(m, a, w), b), Nt.Mem.get(m, b), get.other(rest, Nt.Wds.set(m, a, w), b, more), M.get.other(m, a, b, w, ne))

# LEMMA: the frames that were watched still are, when no write is to one of their words
def stay(xs: List<&2, S.Frames()>, +m: H.Mem(), +y: S.Lay, +shown: H.Spots(), +vs: List<&2, S.Put>, +a: Nat, +k: H.Keeps(m, y, shown, S.Puts.on(vs, m), y, shown), +g: Ah.Grows(m, S.Puts.on(vs, m)), +ne: Misses(List.length(&2, S.Frames(), xs), vs, a), h: S.Watched.at(xs, m, y, shown, a)) ->
  S.Watched.at(xs, S.Puts.on(vs, m), y, shown, a):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{+fs, +rest} Tuple{x, more}:
      ((%Equal.sym(Nt.Wd, Nt.Mem.get(S.Puts.on(vs, m), a), Nt.Mem.get(m, a), get.other(vs, m, a, fst(Miss(vs, a), Misses(List.length(&2, S.Frames(), rest), vs, 1n+a), ne))) : S.Holds(S.Puts.on(vs, m), y, shown, Re.Frames.tree(fs), _);
        H.keep(m, y, shown, S.Puts.on(vs, m), y, shown, Re.Frames.tree(fs), Nt.Mem.get(m, a), k, g, x)),
        stay(rest, m, y, shown, vs, 1n+a, k, g, snd(Miss(vs, a), Misses(List.length(&2, S.Frames(), rest), vs, 1n+a), ne), more))

# LEMMA: one more is watched at the end
def more(xs: List<&2, S.Frames()>, +fs: S.Frames(), +m: H.Mem(), +y: S.Lay, +shown: H.Spots(), +a: Nat, h: S.Watched.at(xs, m, y, shown, a), x: S.Holds(m, y, shown, Re.Frames.tree(fs), Nt.Mem.get(m, Nat.add(List.length(&2, S.Frames(), xs), a)))) ->
  S.Watched.at(List.append(&2, S.Frames(), xs, [fs]), m, y, shown, a):
  match xs h:
    case Nil{} _:
      (x, Unit{})
    case Con{_, +rest} Tuple{z, r}:
      (z, more(rest, fs, m, y, shown, 1n+a, r, (%Equal.sym(Nat, Nat.add(List.length(&2, S.Frames(), rest), 1n+a), 1n+Nat.add(List.length(&2, S.Frames(), rest), a), K.add.succ(List.length(&2, S.Frames(), rest), a)) : S.Holds(m, y, shown, Re.Frames.tree(fs), Nt.Mem.get(m, _)); x)))
